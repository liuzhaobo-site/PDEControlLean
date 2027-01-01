module
public import PDEControl.Duality.ConditionalTests
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Filter
open scoped RealInnerProductSpace MeasureTheory
variable {Ω H : Type*} {m m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {X Y : Ω → H}

/-- The conditional second moment of a real inner product space valued signal. -/
def conditionalEnergy (μ : @Measure Ω m₀) (m : MeasurableSpace Ω) (X : Ω → H) : Ω → ℝ :=
  μ[fun ω => ‖X ω‖ ^ 2 | m]

/-- Conditional cross moment for two real inner product space valued signals. -/
def conditionalPairing (μ : @Measure Ω m₀) (m : MeasurableSpace Ω) (X Y : Ω → H) : Ω → ℝ :=
  μ[fun ω => ⟪X ω, Y ω⟫ | m]

/-- Recover the conditional inner product from the three conditional energies. -/
theorem conditional_polarization (m : MeasurableSpace Ω) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    conditionalPairing μ m X Y =ᵐ[μ] fun ω =>
      (conditionalEnergy μ m (X+Y) ω - conditionalEnergy μ m X ω - conditionalEnergy μ m Y ω) / 2 := by
  let q (U : Ω → H) := fun ω => ‖U ω‖ ^ 2
  have iq (U : Ω → H) (h : MemLp U 2 μ) : Integrable (q U) μ :=
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  let p := fun ω => ⟪X ω, Y ω⟫
  have id : (2 : ℝ) • p = q (X+Y) - q X - q Y := by
    funext ω
    simp only [p, q, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply, norm_add_sq_real]
    ring
  have hs := condExp_smul (μ := μ) (2 : ℝ) p m
  rw [id] at hs
  have i := iq _ (hx.add hy)
  filter_upwards [hs, condExp_sub (i.sub (iq X hx)) (iq Y hy) m,
    condExp_sub i (iq X hx) m] with ω he h₁ h₂
  change μ[p | m] ω = (μ[q (X+Y) | m] ω - μ[q X | m] ω - μ[q Y | m] ω) / 2
  rw [h₁, Pi.sub_apply, h₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he
  linarith only [he]

/-- A prescribed triple of conditional square moments determines the conditional cross moment. -/
theorem conditional_pairing_from_moments (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    {A B C : Ω → ℝ} (hs : conditionalEnergy μ m (X+Y) =ᵐ[μ] A)
    (ha : conditionalEnergy μ m X =ᵐ[μ] B) (hb : conditionalEnergy μ m Y =ᵐ[μ] C) :
    conditionalPairing μ m X Y =ᵐ[μ] fun ω => (A ω - B ω - C ω) / 2 := by
  filter_upwards [conditional_polarization m hx hy, hs, ha, hb] with ω e s a b
  rw [e, s, a, b]

/-- The energy of a sum splits into two diagonal terms and the conditional interaction. -/
theorem conditional_energy_add (m : MeasurableSpace Ω) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    conditionalEnergy μ m (X+Y) =ᵐ[μ] fun ω =>
      conditionalEnergy μ m X ω + conditionalEnergy μ m Y ω + 2 * conditionalPairing μ m X Y ω := by
  filter_upwards [conditional_polarization m hx hy] with ω h
  rw [h]
  ring

/-- Conditional Pythagoras is equivalent to vanishing of the conditional inner product. -/
theorem conditional_pythagoras_iff (m : MeasurableSpace Ω) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    conditionalEnergy μ m (X+Y) =ᵐ[μ] conditionalEnergy μ m X + conditionalEnergy μ m Y ↔
    conditionalPairing μ m X Y =ᵐ[μ] 0 := by
  constructor
  · intro h
    filter_upwards [h, conditional_polarization m hx hy] with ω e r
    rw [r, e, Pi.add_apply, Pi.zero_apply]
    ring
  · intro h
    filter_upwards [h, conditional_energy_add m hx hy] with ω e r
    rw [r, e, Pi.zero_apply, Pi.add_apply, mul_zero, add_zero]

omit [InnerProductSpace ℝ H] in
/-- Conditional energy can be tested by integration over finite past events. -/
theorem conditional_energy_iff_events (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hx : MemLp X 2 μ) {A : Ω → ℝ} (ha : Integrable A μ) (hp : AEStronglyMeasurable[m] A μ) :
    A =ᵐ[μ] conditionalEnergy μ m X ↔ ∀ s : Set Ω, MeasurableSet[m] s → μ s < ⊤ →
      ∫ ω in s, A ω ∂μ = ∫ ω in s, ‖X ω‖ ^ 2 ∂μ :=
  conditional_mean_iff_events hm ((memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx) ha hp

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Matching three conditional energies in two spaces transfers their cross moment. -/
theorem conditional_cross_transfer {U V : Ω → G}
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hu : MemLp U 2 μ) (hv : MemLp V 2 μ)
    (hs : conditionalEnergy μ m (X+Y) =ᵐ[μ] conditionalEnergy μ m (U+V))
    (ha : conditionalEnergy μ m X =ᵐ[μ] conditionalEnergy μ m U)
    (hb : conditionalEnergy μ m Y =ᵐ[μ] conditionalEnergy μ m V) :
    conditionalPairing μ m X Y =ᵐ[μ] conditionalPairing μ m U V :=
  (conditional_pairing_from_moments hx hy hs ha hb).trans (conditional_polarization m hu hv).symm

/-- A deterministic control map moves across the conditional pairing by its Hilbert adjoint. -/
theorem conditional_adjoint [CompleteSpace H] [CompleteSpace G]
    (m : MeasurableSpace Ω) (μ : @Measure Ω m₀) (K : H →L[ℝ] G) (U : Ω → H) (Z : Ω → G) :
    conditionalPairing μ m (K ∘ U) Z = conditionalPairing μ m U (K.adjoint ∘ Z) := by
  unfold conditionalPairing
  simp only [Function.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Conditional orthogonality is preserved when the available information is reduced. -/
theorem conditional_orthogonal_restrict {n : MeasurableSpace Ω} (hn : n ≤ m)
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (ho : conditionalPairing μ m X Y =ᵐ[μ] 0) :
    conditionalPairing μ n X Y =ᵐ[μ] 0 := by
  unfold conditionalPairing at *
  have h := condExp_congr_ae (m := n) ho
  rw [condExp_zero] at h
  exact (condExp_condExp_of_le hn hm).symm.trans h
end PDEControl.Duality
