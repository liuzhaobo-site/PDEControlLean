/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! One-sided directional tests for crossing a defining function. -/
namespace NoSlip.Charts
open Set Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x v : E} {ρ : E → ℝ} {L : E →L[ℝ] ℝ}

theorem ray_limit (x v : E) : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
  have h : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

theorem ray_neg (h : HasFDerivAt ρ L x) (hz : ρ x = 0) (hv : L v < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ρ (x + t • v) < 0 := by
  have hd : HasDerivAt (fun t : ℝ => ρ (x + t • v)) (L v) 0 := h.hasLineDerivAt v
  have ht := hd.tendsto_slope_zero_right
  simp only [zero_add,zero_smul,add_zero,hz,sub_zero,smul_eq_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hv),self_mem_nhdsWithin] with t hf hp
  by_contra! hn
  exact hf.not_ge (mul_nonneg (inv_nonneg.mpr (le_of_lt hp)) hn)

theorem ray_pos (h : HasFDerivAt ρ L x) (hz : ρ x = 0) (hv : 0 < L v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < ρ (x + t • v) := by
  have hn : (-L) v < 0 := by simpa using hv
  simpa using ray_neg h.neg (by simp [hz]) hn

end NoSlip.Charts
