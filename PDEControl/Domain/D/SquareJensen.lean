/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The quadratic integral inequality in a form that accepts only
integrability of the weighted quantities. It also works in a Banach space. -/
namespace NoSlip.Push
noncomputable section
open MeasureTheory
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : Measure X} {a : X → ℝ} {f : X → E}

theorem square_jensen (ha : Integrable a μ) (hp : ∀ y, 0 ≤ a y) (hm : ∫ y, a y ∂μ = 1)
    (hf : Integrable (fun y => a y • f y) μ)
    (hs : Integrable (fun y => a y * ‖f y‖^2) μ) :
    ‖∫ y, a y • f y ∂μ‖^2 ≤ ∫ y, a y * ‖f y‖^2 ∂μ := by
  let c := ‖∫ y, a y • f y ∂μ‖
  have hc : 0 ≤ c := norm_nonneg _
  have h : ∫ y, (2*c)*‖a y • f y‖ ∂μ ≤ ∫ y, a y*‖f y‖^2 + a y*c^2 ∂μ := by
    refine integral_mono (hf.norm.const_mul (2*c)) (hs.add (ha.mul_const (c^2))) (fun y => ?_)
    change (2*c)*‖a y • f y‖ ≤ a y*‖f y‖^2 + a y*c^2
    rw [norm_smul,Real.norm_of_nonneg (hp y)]
    nlinarith only [mul_nonneg (hp y) (sq_nonneg (‖f y‖ - c))]
  rw [integral_const_mul,integral_add hs (ha.mul_const _),integral_mul_const,hm,one_mul] at h
  have h1 : c ≤ ∫ y, ‖a y • f y‖ ∂μ := norm_integral_le_integral_norm _
  change c^2 ≤ _
  nlinarith only [h,mul_le_mul_of_nonneg_left h1 hc]

end
end NoSlip.Push
