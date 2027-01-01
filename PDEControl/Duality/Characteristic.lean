module
public import PDEControl.Duality.WeakTransport

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E × ℝ → E} {γ : ℝ → E × ℝ} {a b : ℝ}

/-- Continuity of the material derivative for continuous velocity and C¹ tests. -/
theorem material_continuous (hv : Continuous V) {φ : E × ℝ → ℝ} (hp : ContDiff ℝ 1 φ) :
    Continuous (materialDerivative V φ) :=
  (hp.continuous_fderiv (by simp)).clm_apply (hv.prodMk continuous_const)

/-- The material derivative integrates to the endpoint difference along a characteristic. -/
theorem characteristic_balance (hv : Continuous V) (hc : Continuous γ)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt γ (V (γ t), (1:ℝ)) t)
    {φ : E × ℝ → ℝ} (hp : ContDiff ℝ 1 φ) :
    (∫ t in a..b, materialDerivative V φ (γ t)) = φ (γ b) - φ (γ a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := φ ∘ γ) _
    (((material_continuous hv hp).comp hc).intervalIntegrable a b)
  exact fun t ht => (hp.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hd t ht)

/-- The occupation measure of a characteristic solves homogeneous conservative transport away from its endpoints. -/
theorem characteristic_transport [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {D : Set (E × ℝ)} (hab : a ≤ b) (hv : Continuous V) (hc : Continuous γ)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt γ (V (γ t), (1:ℝ)) t)
    (ha : γ a ∉ D) (hb : γ b ∉ D) :
    WeakTransport ((volume.restrict (Ioc a b)).map γ) D V 1 0 := by
  intro φ hp _ hs
  simp only [Pi.one_apply, Pi.zero_apply, one_mul, zero_mul, add_zero]
  have c := material_continuous hv hp
  constructor
  · rw [integrable_map_measure c.aestronglyMeasurable hc.aemeasurable]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      ((c.comp hc).intervalIntegrable a b)
  · rw [integral_map hc.aemeasurable c.aestronglyMeasurable,
      ← intervalIntegral.integral_of_le hab, characteristic_balance hv hc hd hp,
      image_eq_zero_of_notMem_tsupport (fun h => hb (hs h)),
      image_eq_zero_of_notMem_tsupport (fun h => ha (hs h)), sub_zero]
end PDEControl.Duality
