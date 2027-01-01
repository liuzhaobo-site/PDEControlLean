/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section

namespace PDEControl.NS.Energy

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Affine supporting functional for the square of the Hilbert norm. -/
theorem d13_affine_support (x y : H) :
    2 * inner ℝ x y - ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h := sq_nonneg ‖y - x‖
  rw [norm_sub_sq_real, real_inner_comm x y] at h
  linarith

theorem d13_affine_support_eq (x : H) :
    2 * inner ℝ x x - ‖x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [real_inner_self_eq_norm_sq]
  ring

/-- Test-vector expansion of the difference of two squared distances. -/
theorem d13_distanceSq_sub (x y w : H) :
    ‖x - w‖ ^ 2 - ‖y - w‖ ^ 2 =
      inner ℝ x (x - y) + inner ℝ y (x - y) -
        2 * inner ℝ w (x - y) := by
  rw [norm_sub_sq_real, norm_sub_sq_real]
  simp only [inner_sub_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm x y, real_inner_comm x w, real_inner_comm y w]
  ring

omit [InnerProductSpace ℝ H] in
theorem d13_distanceSq_pair_bound (x y w : H) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x - w‖ ^ 2 + 2 * ‖y - w‖ ^ 2 := by
  have hsplit : x - y = (x - w) - (y - w) := by
    abel
  have htri : ‖x - y‖ ≤ ‖x - w‖ + ‖y - w‖ := by
    rw [hsplit]
    exact norm_sub_le _ _
  have hs :
      ‖x - y‖ ^ 2 ≤ (‖x - w‖ + ‖y - w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  calc
    ‖x - y‖ ^ 2 ≤ (‖x - w‖ + ‖y - w‖) ^ 2 := hs
    _ ≤ 2 * ‖x - w‖ ^ 2 + 2 * ‖y - w‖ ^ 2 := by
      nlinarith only [sq_nonneg (‖x - w‖ - ‖y - w‖)]

end PDEControl.NS.Energy
