/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.Energy

/-- Equally spaced grid, without any division by the number of cells. -/
noncomputable def d11Grid (a h : ℝ) (k : ℕ) : ℝ :=
  a + (k : ℝ) * h

@[simp]
theorem d11_grid_zero (a h : ℝ) :
    d11Grid a h 0 = a := by
  simp [d11Grid]

theorem d11_grid_succ (a h : ℝ) (k : ℕ) :
    d11Grid a h (k + 1) = d11Grid a h k + h := by
  simp only [d11Grid, Nat.cast_add, Nat.cast_one]
  ring

theorem d11_grid_monotone (a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Monotone (d11Grid a h) := by
  intro k l hkl
  unfold d11Grid
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) hh) a

theorem d11_grid_last {a b h : ℝ} {n : ℕ}
    (hlen : (n : ℝ) * h = b - a) :
    d11Grid a h n = b := by
  unfold d11Grid
  rw [hlen]
  ring

/-- Each cell of a finite exact partition lies inside the original interval. -/
theorem d11_grid_cell_bounds
    {a b h : ℝ} {k n : ℕ}
    (hh : 0 ≤ h)
    (hlen : (n : ℝ) * h = b - a)
    (hk : k < n) :
    a ≤ d11Grid a h k ∧ d11Grid a h k + h ≤ b := by
  constructor
  · calc
      a = d11Grid a h 0 := (d11_grid_zero a h).symm
      _ ≤ d11Grid a h k := d11_grid_monotone a hh (Nat.zero_le k)
  · rw [← d11_grid_succ a h k]
    calc
      d11Grid a h (k + 1) ≤ d11Grid a h n :=
        d11_grid_monotone a hh (Nat.succ_le_of_lt hk)
      _ = b := d11_grid_last hlen

end PDEControl.NS.Energy
