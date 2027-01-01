/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.NS.ClassicalSlice
public import PDEControl.Domain.D.SquareJensen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! A segment estimate with the full square of the displacement.
It will be integrated over the original bounded domain. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS Set MeasureTheory Filter
open scoped ContDiff
variable {d : ℕ}

def density (f : Space d → Space d) (x : Space d) : ℝ :=
  ∑ i : Fin d, ‖fderiv ℝ f x (axis i)‖^2

theorem density_nonneg (f : Space d → Space d) (x : Space d) : 0 ≤ density f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem density_cont {f : Space d → Space d} (hf : ContDiff ℝ ∞ f) :
    Continuous (density f) :=
  continuous_finsetSum _ fun _ _ => ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2

theorem linear_bound (a : Space d →L[ℝ] Space d) (h : Space d) :
    ‖a h‖^2 ≤ ‖h‖^2 * ∑ i : Fin d, ‖a (axis i)‖^2 := by
  have he := congrArg a (axis_expansion h)
  simp only [map_sum,map_smul] at he
  have hn := norm_sum_le (Finset.univ : Finset (Fin d)) (fun i => h i • a (axis i))
  rw [he] at hn
  simp only [norm_smul] at hn
  rw [EuclideanSpace.norm_sq_eq h]
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

def line (x h : Space d) (t : ℝ) := x + t • h

theorem segment_integral {f : Space d → Space d} (hf : ContDiff ℝ ∞ f) (x h : Space d) :
    (∫ t in Icc (0:ℝ) 1, fderiv ℝ f (line x h t) h) = f (x+h) - f x := by
  have hc : Continuous (fun t => fderiv ℝ f (line x h t) h) :=
    ((hf.continuous_fderiv (by simp)).comp (continuous_const.add
      (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (f ∘ line x h) (fderiv ℝ f (line x h t) h) t := by
    have hl : HasDerivAt (line x h) h t := by
      simpa only [line, id_eq, one_smul] using! (((hasDerivAt_id t).smul_const h).const_add x)
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  rw [integral_Icc_eq_integral_Ioc]
  simpa [line] using he

end
end NoSlip.Form
