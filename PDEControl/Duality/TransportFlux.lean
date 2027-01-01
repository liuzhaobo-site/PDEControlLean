module
public import PDEControl.Duality.WeakTransport
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section
namespace PDEControl.Duality
open Set MeasureTheory

/-- A compactly supported test absorbs both terms of the directional integration by parts identity. -/
theorem flux_test_balance {u φ : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hp : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (v : ℝ × ℝ) :
    let r := fun z => u z * fderiv ℝ φ z v + fderiv ℝ u z v * φ z
    Integrable r volume ∧ (∫ z, r z) = 0 := by
  have hi : Integrable (fun z => fderiv ℝ u z v * φ z) volume :=
    (((hu.continuous_fderiv (by simp)).clm_apply continuous_const).mul hp.continuous).integrable_of_hasCompactSupport
      hk.mul_left
  have hj : Integrable (fun z => u z * fderiv ℝ φ z v) volume :=
    (hu.continuous.mul ((hp.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hk.fderiv_apply ℝ v).mul_left
  let : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hj
    ((hu.continuous.mul hp.continuous).integrable_of_hasCompactSupport hk.mul_left)
    (fun x _ => hu.differentiable (by simp) x) (fun x _ => hp.differentiable (by simp) x)
  exact ⟨hj.add hi,(integral_add hj hi).trans (by rw [h, neg_add_cancel])⟩

/-- A C¹ density and C¹ flux solving the conservative balance law in a region give a Lebesgue weak solution there. -/
theorem transport_of_flux {V u f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 (u*V))
    (he : ∀ z ∈ D, f z = fderiv ℝ u z (0,1) + fderiv ℝ (u*V) z (1,0)) :
    WeakTransport volume D V u f := by
  intro φ hp hk hs
  obtain ⟨hi,h₁⟩ := flux_test_balance hu hp hk (0,1)
  obtain ⟨hj,h₂⟩ := flux_test_balance hv hp hk (1,0)
  have e : (fun z => u z * materialDerivative V φ z + f z * φ z) =
      (fun z => u z * fderiv ℝ φ z (0,1) + fderiv ℝ u z (0,1) * φ z) +
      (fun z => (u*V) z * fderiv ℝ φ z (1,0) + fderiv ℝ (u*V) z (1,0) * φ z) := by
    funext z
    have hf : f z * φ z = (fderiv ℝ u z (0,1) + fderiv ℝ (u*V) z (1,0)) * φ z := by
      by_cases hz : z ∈ tsupport φ
      · rw [he z (hs hz)]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
    have hvz : (V z, (1:ℝ)) = ((0,1) : ℝ × ℝ) + V z • ((1,0) : ℝ × ℝ) := by ext <;> simp
    simp only [Pi.add_apply, materialDerivative, hf, hvz, map_add, map_smul, smul_eq_mul, Pi.mul_apply]
    ring
  rw [e]
  exact ⟨hi.add hj,(integral_add hi hj).trans (by rw [h₁,h₂,add_zero])⟩
end PDEControl.Duality
