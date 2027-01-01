/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.StokesForm
public import PDEControl.Domain.A.Coordinates

@[expose] public section

/-! Transfer the velocity eigenbasis to the Hilbert space V with
gradient norm. The inverse of J is not treated as a bounded map. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)}

theorem state_smul_left (x y : State D) (r : ℝ) : ⟪r • x,y⟫ = r * ⟪x,y⟫ :=
  real_inner_smul_left x y r

theorem state_smul_right (x y : State D) (r : ℝ) : ⟪x,r • y⟫ = r * ⟪x,y⟫ :=
  real_inner_smul_right x y r

theorem energy_smul_left (x y : Energy D) (r : ℝ) : ⟪r • x,y⟫ = r * ⟪x,y⟫ :=
  real_inner_smul_left x y r

namespace Spectrum
variable [NeZero d] (s : Spectrum D) (hd : Regular D)

def mode (i : s.Index) : Energy D := Real.sqrt (s.rate i) • solve hd (s.basis i)

theorem mode_coeff (i : s.Index) (x : Energy D) :
    ⟪s.mode hd i,x⟫ = Real.sqrt (s.rate i) * ⟪s.basis i,inclusion hd x⟫ := by
  rw [mode,energy_smul_left,solve_test]

theorem mode_orthonormal : Orthonormal ℝ (s.mode hd) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [mode_coeff,mode,map_smul]
  change Real.sqrt (s.rate i) *
    ⟪s.basis i,Real.sqrt (s.rate j) • inverse hd (s.basis j)⟫ = _
  rw [s.resolvent,state_smul_right,state_smul_right,
    orthonormal_iff_ite.mp s.basis.orthonormal i j]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,mul_one,← mul_assoc,← sq,Real.sq_sqrt (s.positive i).le,
      mul_inv_cancel₀ (s.positive i).ne']
  · simp [h]

theorem mode_total : (Submodule.span ℝ (range (s.mode hd)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  apply inclusion_injective hd
  rw [map_zero]
  apply eq_of_coeff s.basis
  intro i
  have hm := (Submodule.mem_orthogonal _ _).mp hx (s.mode hd i)
    (Submodule.subset_span (mem_range_self i))
  rw [mode_coeff] at hm
  rw [inner_zero_right]
  exact (mul_eq_zero.mp hm).resolve_left (Real.sqrt_pos.mpr (s.positive i)).ne'

def energyBasis : HilbertBasis s.Index ℝ (Energy D) :=
  letI := energy_complete hd
  HilbertBasis.mkOfOrthogonalEqBot (s.mode_orthonormal hd) (s.mode_total hd)

theorem energy_coeff (i : s.Index) (x : Energy D) :
    ⟪s.energyBasis hd i,x⟫ = Real.sqrt (s.rate i) * ⟪s.basis i,inclusion hd x⟫ := by
  let _ := energy_complete hd
  unfold energyBasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact s.mode_coeff hd i x

end Spectrum

end
end NoSlip.Form
