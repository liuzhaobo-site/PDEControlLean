/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.SpectralMultiplier
public import PDEControl.Domain.A.SquareRoot
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! TeX 157–169. The actual self-adjoint Stokes heat semigroup on H.
The parameter is viscosity times time. We use the identity for t < 0
only as a convention making the Lean function total. -/
namespace NoSlip.Form.Spectrum
noncomputable section
open NoSlip.NS Set
open scoped RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)} (s : Spectrum D)

theorem heat_factor (t : ℝ) (i : s.Index) :
    |Real.exp (-(max t 0 * s.rate i))| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg (le_max_right _ _) (s.positive i).le)

def heat (t : ℝ) : State D →L[ℝ] State D :=
  multiplier s.basis s.basis zero_le_one (s.heat_factor t)

theorem heat_coeff {t : ℝ} (ht : 0 ≤ t) (x : State D) (i : s.Index) :
    ⟪s.basis i,s.heat t x⟫ = Real.exp (-(t * s.rate i)) * ⟪s.basis i,x⟫ := by
  rw [heat,multiplier_coeff,max_eq_left ht]

theorem heat_norm (t : ℝ) (x : State D) : ‖s.heat t x‖ ≤ ‖x‖ :=
  (multiplier_norm s.basis s.basis zero_le_one (s.heat_factor t) x).trans_eq (one_mul _)

theorem heat_zero (x : State D) : s.heat 0 x = x := by
  apply eq_of_coeff s.basis
  intro i
  rw [s.heat_coeff le_rfl,zero_mul,neg_zero,Real.exp_zero,one_mul]

theorem heat_add {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (x : State D) :
    s.heat (t+r) x = s.heat t (s.heat r x) := by
  apply eq_of_coeff s.basis
  intro i
  rw [s.heat_coeff (add_nonneg ht hr),s.heat_coeff ht,s.heat_coeff hr,
    add_mul,neg_add,Real.exp_add,mul_assoc]

theorem heat_symmetric {t : ℝ} (ht : 0 ≤ t) (x y : State D) :
    ⟪s.heat t x,y⟫ = ⟪x,s.heat t y⟫ := by
  rw [← s.basis.tsum_inner_mul_inner (s.heat t x) y,← s.basis.tsum_inner_mul_inner x (s.heat t y)]
  apply tsum_congr
  intro i
  rw [real_inner_comm (s.basis i) (s.heat t x),s.heat_coeff ht,s.heat_coeff ht,real_inner_comm (s.basis i) x]
  ring

end
end NoSlip.Form.Spectrum
