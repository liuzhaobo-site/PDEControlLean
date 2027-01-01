/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.Motions

@[expose] public section

/-! Pointwise convergence of the inverse motion and of the Piola matrices. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Filter Set
open scoped Topology ContDiff
variable {d : ℕ} {D : Set (Space d)} {G : Space d → Space d}
variable {M : ℕ → Motion D G}

theorem inverse_limit (hg : Continuous G) (hc : HasCompactSupport G)
    (ht : Tendsto (fun n => (M n).t) atTop (𝓝 0)) (x : Space d) :
    Tendsto (fun n => (M n).e.symm x) atTop (𝓝 x) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg
  have hb : Tendsto (fun n => ‖(M n).t‖ * C) atTop (𝓝 0) := by
    simpa using ht.norm.mul_const C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
  let y := (M n).e.symm x
  have he := congrFun (M n).formula y
  have hx : x = y + (M n).t • G y := ((M n).e.apply_symm_apply x).symm.trans he
  change ‖y - x‖ ≤ _
  rw [norm_sub_rev,show x - y = (M n).t • G y from sub_eq_iff_eq_add'.mpr hx,norm_smul]
  exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)

theorem matrix_limit (hg : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (ht : Tendsto (fun n => (M n).t) atTop (𝓝 0)) (x : Space d) :
    Tendsto (fun n => differential G (M n).t ((M n).e.symm x)) atTop
      (𝓝 (ContinuousLinearMap.id ℝ (Space d))) := by
  have h := (differential_continuous hg).continuousAt.tendsto.comp
    (ht.prodMk_nhds (inverse_limit hg.continuous hc ht x))
  simpa only [Function.comp_def,differential_zero] using h

end
end NoSlip.Push
