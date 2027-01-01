/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.Energy

set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Expand the increment of the square of the norm about a single
    arbitrary anchor. In the application the anchor is an actual u(r). -/
theorem d19_sq_norm_increment (x y w : H) :
    ‖x‖ ^ 2 - ‖y‖ ^ 2 =
      2 * inner ℝ w (x - y) +
        (‖x - w‖ ^ 2 - ‖y - w‖ ^ 2) := by
  rw [norm_sub_sq_real x w, norm_sub_sq_real y w, inner_sub_right,
    real_inner_comm x w, real_inner_comm y w]; ring

/-- Absolute increment controlled by one pairing and two squared
    distances. No continuity or measurability is needed here. -/
theorem d19_sq_norm_increment_bound (x y w : H) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤
      2 * |inner ℝ w (x - y)| +
        (‖x - w‖ ^ 2 + ‖y - w‖ ^ 2) := by
  rw [d19_sq_norm_increment x y w]
  apply abs_le.mpr
  constructor
  · linarith only [neg_le_abs (inner ℝ w (x - y)), sq_nonneg ‖x - w‖]
  · linarith only [le_abs_self (inner ℝ w (x - y)), sq_nonneg ‖y - w‖]

end PDEControl.NS.Energy
