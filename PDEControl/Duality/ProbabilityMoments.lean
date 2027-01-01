module
public import PDEControl.Duality.Innovation

@[expose] public section
namespace PDEControl.Duality
open MeasureTheory Filter
open scoped MeasureTheory RealInnerProductSpace
variable {Ω H : Type*} {m m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {X Y : Ω → H}

/-- Conditional polarization on a probability space with a subordinate information field. -/
theorem probability_polarization [IsProbabilityMeasure μ] (_hm : m ≤ m₀)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    conditionalPairing μ m X Y =ᵐ[μ] fun ω =>
      (conditionalEnergy μ m (X+Y) ω - conditionalEnergy μ m X ω - conditionalEnergy μ m Y ω) / 2 :=
  conditional_polarization m hx hy

/-- Conditional Pythagoras for square-integrable random vectors given a sub-sigma-algebra. -/
theorem probability_pythagoras_iff [IsProbabilityMeasure μ] (_hm : m ≤ m₀)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    conditionalEnergy μ m (X+Y) =ᵐ[μ] conditionalEnergy μ m X + conditionalEnergy μ m Y ↔
      conditionalPairing μ m X Y =ᵐ[μ] 0 :=
  conditional_pythagoras_iff m hx hy

omit [InnerProductSpace ℝ H] in
/-- Conditional energy integrates to the unconditional second moment on each past event. -/
theorem probability_energy_event [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    (hx : MemLp X 2 μ) {s : Set Ω} (hs : MeasurableSet[m] s) :
    (∫ ω in s, conditionalEnergy μ m X ω ∂μ) = ∫ ω in s, ‖X ω‖ ^ 2 ∂μ :=
  setIntegral_condExp hm ((memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx) hs

/-- The conditional pairing represents the inner product on every past event. -/
theorem probability_pairing_event [IsProbabilityMeasure μ] [CompleteSpace H] (hm : m ≤ m₀)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) {s : Set Ω} (hs : MeasurableSet[m] s) :
    (∫ ω in s, conditionalPairing μ m X Y ω ∂μ) = ∫ ω in s, ⟪X ω, Y ω⟫ ∂μ := by
  apply setIntegral_condExp hm _ hs
  refine (L2.integrable_inner (𝕜 := ℝ) (hx.toLp X) (hy.toLp Y)).congr ?_
  filter_upwards [hx.coeFn_toLp, hy.coeFn_toLp] with ω e f
  simp only [e,f]

/-- Conditional orthogonality is equivalent to zero integrated inner product on all past events. -/
theorem probability_orthogonal_iff_events [IsProbabilityMeasure μ] [CompleteSpace H]
    (hm : m ≤ m₀) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    conditionalPairing μ m X Y =ᵐ[μ] 0 ↔
      ∀ s : Set Ω, MeasurableSet[m] s → (∫ ω in s, ⟪X ω, Y ω⟫ ∂μ) = 0 := by
  constructor
  · intro h s hs
    rw [← probability_pairing_event hm hx hy hs, integral_congr_ae (ae_restrict_of_ae h)]
    simp
  · intro h
    have hi : Integrable (fun ω => ⟪X ω,Y ω⟫) μ := by
      refine (L2.integrable_inner (𝕜 := ℝ) (hx.toLp X) (hy.toLp Y)).congr ?_
      filter_upwards [hx.coeFn_toLp, hy.coeFn_toLp] with ω e f
      simp only [e,f]
    symm
    apply (conditional_mean_iff_events hm hi (integrable_zero _ _ _)
      aestronglyMeasurable_zero).mpr
    intro s hs _
    rw [h s hs]
    simp

/-- An adapted Banach-valued candidate equals the conditional mean iff it agrees on every past event. -/
theorem probability_mean_iff_events {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [IsProbabilityMeasure μ] (hm : m ≤ m₀) {U W : Ω → E}
    (hu : Integrable U μ) (hw : Integrable W μ) (hp : AEStronglyMeasurable[m] W μ) :
    W =ᵐ[μ] μ[U | m] ↔ ∀ s : Set Ω, MeasurableSet[m] s →
      ∫ ω in s, W ω ∂μ = ∫ ω in s, U ω ∂μ := by
  rw [conditional_mean_iff_events hm hu hw hp]
  exact ⟨fun h s hs => h s hs (measure_lt_top μ s), fun h s hs _ => h s hs⟩
end PDEControl.Duality
