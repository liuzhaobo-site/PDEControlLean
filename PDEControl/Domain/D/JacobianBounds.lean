/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.SmallDiffeo
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! Orientation and uniform control of the Piola factor. -/
namespace NoSlip.Push
noncomputable section
open Set Filter
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : E → E}

def Controlled (A : E →L[ℝ] E) : Prop :=
  1 / 2 < A.det ∧ A.det < 2 ∧ ‖A‖ < 2

theorem det_identity : (ContinuousLinearMap.id ℝ E).det = 1 :=
  LinearMap.det_id

theorem controlled_identity : Controlled (ContinuousLinearMap.id ℝ E) := by
  refine ⟨?_,?_,lt_of_le_of_lt ContinuousLinearMap.norm_id_le one_lt_two⟩
  · rw [det_identity]; norm_num
  · rw [det_identity]; norm_num

theorem controlled_near : ∀ᶠ A : E →L[ℝ] E in 𝓝 (ContinuousLinearMap.id ℝ E), Controlled A := by
  have hd := (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := E)).tendsto
    (ContinuousLinearMap.id ℝ E)
  have h := controlled_identity (E := E)
  exact (hd.eventually (lt_mem_nhds h.1)).and ((hd.eventually (gt_mem_nhds h.2.1)).and
    (continuous_norm.continuousAt.eventually (gt_mem_nhds h.2.2)))

theorem uniform_control (hg : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x, Controlled (differential G t x) := by
  have hk : IsCompact (tsupport (fderiv ℝ G)) := hc.fderiv ℝ
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ tsupport (fderiv ℝ G),
      Controlled (differential G t x) := by
    apply hk.eventually_forall_of_forall_eventually
    intro x _
    apply ((differential_continuous hg).tendsto (0,x)).eventually
    change ∀ᶠ A in 𝓝 (differential G 0 x), Controlled A
    rw [differential_zero]
    exact controlled_near
  filter_upwards [h] with t ht x
  by_cases hx : x ∈ tsupport (fderiv ℝ G)
  · exact ht x hx
  · rw [differential,image_eq_zero_of_notMem_tsupport hx,smul_zero,add_zero]
    exact controlled_identity

end
end NoSlip.Push
