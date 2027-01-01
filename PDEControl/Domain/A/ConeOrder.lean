/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.Flatten
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Two nonzero differentials defining the same inward directions
agree up to a strictly positive multiplier. -/
namespace NoSlip.Charts
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L M : E →L[ℝ] ℝ}

theorem kernel_inclusion (hl : L ≠ 0) (h : ∀ w, M w < 0 → L w ≤ 0)
    {z : E} (hz : L z = 0) : M z = 0 := by
  obtain ⟨v,hv⟩ := transverse_vector hl
  by_contra hn
  let w := v - ((M v + 1) / M z) • z
  have hw : M w < 0 := by
    unfold w
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]
    linarith
  have hp := h w hw
  unfold w at hp
  rw [map_sub,map_smul,hz,smul_zero,sub_zero,hv] at hp
  exact one_pos.not_ge hp

theorem cone_orientation (hl : L ≠ 0) (hm : M ≠ 0) (h : ∀ w, M w < 0 → L w ≤ 0) :
    ∃ a : ℝ, 0 < a ∧ M = a • L := by
  obtain ⟨v,hv⟩ := transverse_vector hl
  have he : M = M v • L := by
    apply ContinuousLinearMap.ext
    intro z
    have hp : L (z - L z • v) = 0 := by rw [map_sub,map_smul,smul_eq_mul,hv,mul_one,sub_self]
    have hs := kernel_inclusion hl h hp
    rw [map_sub,map_smul,smul_eq_mul] at hs
    change M z = M v * L z
    rw [mul_comm]
    exact sub_eq_zero.mp hs
  refine ⟨M v,?_,he⟩
  have hv' : 0 ≤ M v := le_of_not_gt fun h' => one_pos.not_ge (hv ▸ h v h')
  exact lt_of_le_of_ne hv' (fun hh => hm (by rwa [← hh,zero_smul] at he))

end NoSlip.Charts
