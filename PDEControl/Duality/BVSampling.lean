module
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace PDEControl.Duality
open MeasureTheory Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a b : ℝ} {f : ℝ → E}

/-- Consistent sampling inside an open interval recovers BV data almost everywhere. -/
theorem bv_samples_ae (hf : BoundedVariationOn f (Ioo a b))
    (p : ℕ → ℝ → ℝ) (hp : ∀ x ∈ Ioo a b, Tendsto (fun n => p n x) atTop (𝓝 x)) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), Tendsto (fun n => f (p n x)) atTop (𝓝 (f x)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    hf.locallyBoundedVariationOn.ae_differentiableWithinAt measurableSet_Ioo] with x hx h
  exact (h.continuousWithinAt.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto.comp (hp x hx)

/-- L1 convergence for arbitrary consistent samplers with measurable sampled values. -/
theorem bv_samples_L1 (hf : BoundedVariationOn f (Ioo a b))
    (p : ℕ → ℝ → ℝ) (hm : ∀ n, MapsTo (p n) (Ioo a b) (Ioo a b))
    (hp : ∀ x ∈ Ioo a b, Tendsto (fun n => p n x) atTop (𝓝 x))
    (hs : ∀ n, AEStronglyMeasurable (f ∘ p n) (volume.restrict (Ioo a b))) :
    Tendsto (fun n => ∫ x in Ioo a b, dist (f (p n x)) (f x)) atTop (𝓝 0) := by
  have h := bv_samples_ae hf p hp
  have m := aestronglyMeasurable_of_tendsto_ae atTop hs h
  have conv : ∀ᵐ x ∂volume.restrict (Ioo a b),
      Tendsto (fun n => dist (f (p n x)) (f x)) atTop (𝓝 0) :=
    h.mono fun _ hx => tendsto_iff_dist_tendsto_zero.mp hx
  rw [← integral_zero (α := ℝ) (G := ℝ) (μ := volume.restrict (Ioo a b))]
  refine tendsto_integral_of_dominated_convergence
    (fun _ => (eVariationOn f (Ioo a b)).toReal)
    (fun n => (hs n).dist m) (integrable_const _) ?_ conv
  intro n
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hf.dist_le (hm n hx) hx

/-- Countably indexed measurable cells suffice even without a global measurability hypothesis on f. -/
theorem bv_cell_approximation (hf : BoundedVariationOn f (Ioo a b))
    (cell : ℕ → ℝ → ℕ) (point : ℕ → ℕ → ℝ) (hc : ∀ n, Measurable (cell n))
    (hmem : ∀ n, MapsTo (point n ∘ cell n) (Ioo a b) (Ioo a b))
    (ht : ∀ x ∈ Ioo a b, Tendsto (fun n => point n (cell n x)) atTop (𝓝 x)) :
    Tendsto (fun n => ∫ x in Ioo a b, dist (f (point n (cell n x))) (f x)) atTop (𝓝 0) := by
  apply bv_samples_L1 hf (fun n => point n ∘ cell n) hmem ht
  intro n
  have h : StronglyMeasurable (f ∘ point n) := StronglyMeasurable.of_discrete
  exact (h.comp_measurable (hc n)).aestronglyMeasurable
end PDEControl.Duality
