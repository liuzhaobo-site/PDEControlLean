/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.InversePatch
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A rank-one change of variables sends the defining function
to an actual linear coordinate. Its derivative at the centre is I. -/
namespace NoSlip.Charts
noncomputable section
open Set Filter
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem transverse_vector {L : E →L[ℝ] ℝ} (h : L ≠ 0) : ∃ v, L v = 1 := by
  have he : ∃ v, L v ≠ 0 := by
    by_contra! hh
    exact h (ContinuousLinearMap.ext fun v => hh v)
  obtain ⟨v,hv⟩ := he
  exact ⟨(L v)⁻¹ • v,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]⟩

def flatten (x v : E) (L : E →L[ℝ] ℝ) (ρ : E → ℝ) (y : E) :=
  y + (ρ y - L y) • v - (x - L x • v)

theorem flatten_center {x v : E} {L : E →L[ℝ] ℝ} {ρ : E → ℝ} (hz : ρ x = 0) :
    flatten x v L ρ x = 0 := by
  simp [flatten,hz,sub_eq_add_neg]

theorem flatten_coord (x : E) {v : E} {L : E →L[ℝ] ℝ} (hv : L v = 1) (ρ : E → ℝ) (y : E) :
    L (flatten x v L ρ y) = ρ y := by
  simp [flatten,map_sub,map_add,hv]

theorem flatten_smooth {U : Set E} (x v : E) (L : E →L[ℝ] ℝ) {ρ : E → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ U) : ContDiffOn ℝ ∞ (flatten x v L ρ) U :=
  (contDiffOn_id.add ((hρ.sub L.contDiff.contDiffOn).smul contDiffOn_const)).sub
    contDiffOn_const

theorem flatten_deriv {x : E} (v : E) {L : E →L[ℝ] ℝ} {ρ : E → ℝ}
    (h : HasFDerivAt ρ L x) : HasFDerivAt (flatten x v L ρ) (ContinuousLinearMap.id ℝ E) x := by
  have hz : HasFDerivAt (ρ - ⇑L) (0 : E →L[ℝ] ℝ) x := by
    simpa using h.sub L.hasFDerivAt
  have hs : HasFDerivAt (fun y => (ρ y - L y) • v) (0 : E →L[ℝ] E) x := by
    simpa using hz.smul_const v
  have hh : HasFDerivAt (fun y => y + (ρ y - L y) • v) (ContinuousLinearMap.id ℝ E) x := by
    have hsum := (hasFDerivAt_id x).add hs
    rw [add_zero] at hsum
    exact hsum
  exact hh.sub_const (x - L x • v)

end
end NoSlip.Charts
