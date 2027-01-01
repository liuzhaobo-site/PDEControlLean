/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D202_GridIntegralSum
public import PDEControl.NS.Energy.D203_WindowOscillation
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set
open scoped BigOperators

/-- Sum the equal-window comparisons over the exact n-cell partition.
    The resulting upper bound holds for ANY admissible window of that length,
    not just the grid cells. -/
theorem d11_equal_window_bound
    {E : ℝ → ℝ} {a b M h s : ℝ} {n : ℕ}
    (hab : a ≤ b) (hn : 0 < n) (hh : 0 < h)
    (hlen : (n : ℝ) * h = b - a)
    (hE : IntegrableOn E (Ioc a b))
    (havg : (∫ r in Ioc a b, E r) ≤ (b - a) * M)
    (hosc : d11WindowOscillation E a b M)
    (has : a ≤ s) (hsb : s + h ≤ b) :
    d11WindowIntegral E s h ≤ h * (2 * M) := by
  let J : ℝ := d11WindowIntegral E s h
  have hlower : ∀ k ∈ Finset.range n,
      J - h * M ≤ d11WindowIntegral E (d11Grid a h k) h := by
    intro k hk
    obtain ⟨hak, hkb⟩ :=
      d11_grid_cell_bounds hh.le hlen (Finset.mem_range.mp hk)
    exact d11_window_lower_from_comparison hosc hh has hsb hak hkb
  have hsum :
      (n : ℝ) * (J - h * M) ≤
        ∑ k ∈ Finset.range n, d11WindowIntegral E (d11Grid a h k) h := by
    calc
      (n : ℝ) * (J - h * M) =
          ∑ _k ∈ Finset.range n, (J - h * M) := by
        simp [nsmul_eq_mul, mul_sub]
      _ ≤ ∑ k ∈ Finset.range n, d11WindowIntegral E (d11Grid a h k) h :=
        Finset.sum_le_sum hlower
  have hI : (n : ℝ) * (J - h * M) ≤ (b - a) * M := by
    rw [d11_sum_grid_integrals hab hh.le hlen hE] at hsum
    exact hsum.trans havg
  have hscaled : (n : ℝ) * J ≤ (n : ℝ) * (h * (2 * M)) := by
    calc
      (n : ℝ) * J =
          (n : ℝ) * (J - h * M) + (n : ℝ) * h * M := by ring
      _ ≤ (b - a) * M + (n : ℝ) * h * M :=
        add_le_add_left hI _
      _ = (n : ℝ) * (h * (2 * M)) := by
        rw [← hlen]
        ring
  have hnreal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  exact le_of_mul_le_mul_left hscaled hnreal

end PDEControl.NS.Energy
