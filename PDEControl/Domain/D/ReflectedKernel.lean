/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.WeakSol

@[expose] public section

/-! Reflection preserves the scalar test class. The derivative with respect
to the integration variable has the minus sign needed for convolution. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter MeasureTheory
open scoped ContDiff
variable {d : ℕ} {f : Space d → Space d} {φ : Space d → ℝ}

def reflect (x : Space d) : Space d ≃ₜ Space d where
  toFun y := x - y
  invFun y := x - y
  left_inv y := sub_sub_cancel x y
  right_inv y := sub_sub_cancel x y
  continuous_toFun := continuous_const.sub continuous_id
  continuous_invFun := continuous_const.sub continuous_id

theorem reflected_test (h : ScalarTest φ) (x : Space d) :
    ScalarTest (fun y => φ (x - y)) :=
  ⟨h.1.comp (contDiff_const.sub contDiff_id),h.2.comp_homeomorph (reflect x)⟩

theorem reflected_deriv (h : ScalarTest φ) (x y v : Space d) :
    fderiv ℝ (fun z => φ (x-z)) y v = -fderiv ℝ φ (x-y) v := by
  have e : HasFDerivAt (fun z => x-z) (-ContinuousLinearMap.id ℝ (Space d)) y := by
    simpa only [zero_sub] using!
      ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id y))
  have hy := ((h.1.differentiable (by simp) (x-y)).hasFDerivAt.comp y e).fderiv
  rw [Function.comp_def] at hy
  rw [hy]
  simp

theorem reflected_zero (h : ScalarTest φ) (hf : Weak univ f) (x : Space d) :
    (∫ y, fderiv ℝ φ (x-y) (f y)) = 0 := by
  have hz := hf _ (reflected_test h x)
  simp only [setIntegral_univ,reflected_deriv h,integral_neg,neg_eq_zero] at hz
  exact hz

end
end NoSlip.Push
