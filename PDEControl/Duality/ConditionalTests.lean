module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
namespace PDEControl.Duality
open MeasureTheory Filter
open scoped MeasureTheory RealInnerProductSpace
variable {Ω E F : Type*} {m m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A past-measurable candidate is the conditional mean exactly when it passes all finite past event tests. -/
theorem conditional_mean_iff_events (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {X Y : Ω → E} (hx : Integrable X μ) (hy : Integrable Y μ)
    (hp : AEStronglyMeasurable[m] Y μ) :
    Y =ᵐ[μ] μ[X | m] ↔ ∀ s : Set Ω, MeasurableSet[m] s → μ s < ⊤ →
      ∫ ω in s, Y ω ∂μ = ∫ ω in s, X ω ∂μ := by
  constructor
  · intro h s hs _
    exact (integral_congr_ae (ae_restrict_of_ae h)).trans (setIntegral_condExp hm hx hs)
  · intro h
    exact ae_eq_condExp_of_forall_setIntegral_eq hm hx (fun _ _ _ => hy.integrableOn) h hp

/-- Two integrable signals have the same conditional mean iff their past event integrals agree. -/
theorem conditional_equal_iff_events (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    {X Y : Ω → E} (hx : Integrable X μ) (hy : Integrable Y μ) :
    μ[X | m] =ᵐ[μ] μ[Y | m] ↔ ∀ s : Set Ω, MeasurableSet[m] s → μ s < ⊤ →
      ∫ ω in s, X ω ∂μ = ∫ ω in s, Y ω ∂μ := by
  rw [conditional_mean_iff_events hm hy integrable_condExp
    stronglyMeasurable_condExp.aestronglyMeasurable]
  exact forall_congr' fun s => forall_congr' fun hs => by rw [setIntegral_condExp hm hx hs]

/-- Conditional equality descends to a smaller information set. -/
theorem conditional_restrict {n : MeasurableSpace Ω} (hn : n ≤ m)
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)] {X Y : Ω → E}
    (h : μ[X | m] =ᵐ[μ] μ[Y | m]) : μ[X | n] =ᵐ[μ] μ[Y | n] :=
  (condExp_condExp_of_le hn hm).symm.trans
    ((condExp_congr_ae h).trans (condExp_condExp_of_le hn hm))

/-- A bounded linear observation preserves conditional equality. -/
theorem conditional_observation (T : E →L[ℝ] F) {X Y : Ω → E}
    (hx : Integrable X μ) (hy : Integrable Y μ) (h : μ[X | m] =ᵐ[μ] μ[Y | m]) :
    μ[T ∘ X | m] =ᵐ[μ] μ[T ∘ Y | m] := by
  refine (T.comp_condExp_comm hx).symm.trans (EventuallyEq.trans ?_ (T.comp_condExp_comm hy))
  exact h.mono fun _ e => congrArg T e

/-- Finite superpositions preserve the conditional equality of integrable signals. -/
theorem conditional_superposition {ι : Type*} (s : Finset ι) (X Y : ι → Ω → E)
    (hx : ∀ i ∈ s, Integrable (X i) μ) (hy : ∀ i ∈ s, Integrable (Y i) μ)
    (h : ∀ i ∈ s, μ[X i | m] =ᵐ[μ] μ[Y i | m]) :
    μ[∑ i ∈ s, X i | m] =ᵐ[μ] μ[∑ i ∈ s, Y i | m] := by
  refine (condExp_finsetSum hx m).trans (EventuallyEq.trans ?_ (condExp_finsetSum hy m).symm)
  filter_upwards [(eventually_all_finset s).mpr h] with ω hω
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl hω
end PDEControl.Duality
