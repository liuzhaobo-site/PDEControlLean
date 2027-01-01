/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.LevelGeometry
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public section

/-! The Riesz representative of a defining differential normalizes
to a smooth unit normal. The overlap law holds on the wall itself. -/
namespace NoSlip.Charts
noncomputable section
open NoSlip.NS Set Filter NormedSpace InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)} {x : Space d}

def sharp (d : ℕ) : (Space d →L[ℝ] ℝ) →L[ℝ] Space d where
  toFun := (toDual ℝ (Space d)).symm
  map_add' := map_add _
  map_smul' := by intros; simp
  cont := (toDual ℝ (Space d)).symm.continuous

theorem sharp_inner (L : Space d →L[ℝ] ℝ) (v : Space d) :
    ⟪sharp d L,v⟫ = L v := toDual_symm_apply

theorem sharp_ne {L : Space d →L[ℝ] ℝ} (h : L ≠ 0) : sharp d L ≠ 0 := by
  intro he
  apply h
  apply ContinuousLinearMap.ext
  intro v
  rw [← sharp_inner,he,inner_zero_left]
  rfl

namespace WallChart
variable (c : WallChart D)
def gradient (x : Space d) : Space d := sharp d (fderiv ℝ c.ρ x)
def normal (x : Space d) : Space d := NormedSpace.normalize (c.gradient x)

theorem gradient_ne (hx : x ∈ c.e.source) : c.gradient x ≠ 0 :=
  sharp_ne (c.submersion x hx)

theorem normal_unit (hx : x ∈ c.e.source) : ‖c.normal x‖ = 1 :=
  norm_normalize (c.gradient_ne hx)

theorem normal_smooth : ContDiffOn ℝ ∞ c.normal c.e.source := by
  have h : ContDiffOn ℝ ∞ c.gradient c.e.source :=
    (sharp d).contDiff.comp_contDiffOn
      (c.smooth.fderiv_of_isOpen c.e.open_source (by simp))
  have hn := h.norm ℝ (fun _ hx => c.gradient_ne hx)
  exact (hn.inv (fun _ hx => norm_ne_zero_iff.mpr (c.gradient_ne hx))).smul h

theorem normal_agrees (b : WallChart D) (hd : IsOpen D) (hw : x ∈ frontier D)
    (hc : x ∈ c.e.source) (hb : x ∈ b.e.source) : b.normal x = c.normal x := by
  obtain ⟨a,ha,he⟩ := c.same_direction b hd hw hc hb
  unfold normal gradient
  rw [he,map_smul,normalize_smul_of_pos ha]

theorem normal_pair (v : Space d) :
    fderiv ℝ c.ρ x v = ‖c.gradient x‖ * ⟪c.normal x,v⟫ := by
  rw [← real_inner_smul_left,normal,norm_smul_normalize,gradient,sharp_inner]

theorem outward (hx : x ∈ c.e.source) :
    0 < fderiv ℝ c.ρ x (c.normal x) := by
  rw [c.normal_pair,real_inner_self_eq_norm_sq,c.normal_unit hx,one_pow,mul_one]
  exact norm_pos_iff.mpr (c.gradient_ne hx)

end WallChart
end
end NoSlip.Charts
