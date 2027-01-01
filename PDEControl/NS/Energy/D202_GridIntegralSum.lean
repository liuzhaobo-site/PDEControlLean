/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D200_WindowIntegral
public import PDEControl.NS.Energy.D201_EqualGrid

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set
open scoped BigOperators

/-- Exact sum of integrals over all n adjacent cells.
    Every cell's interval integrability follows from the given L¹ input. -/
theorem d11_sum_grid_integrals
    {E : ℝ → ℝ} {a b h : ℝ} {n : ℕ}
    (hab : a ≤ b) (hh : 0 ≤ h)
    (hlen : (n : ℝ) * h = b - a)
    (hE : IntegrableOn E (Ioc a b)) :
    (∑ k ∈ Finset.range n, d11WindowIntegral E (d11Grid a h k) h) =
      ∫ r in Ioc a b, E r := by
  have hcells : ∀ k < n,
      IntervalIntegrable E volume (d11Grid a h k) (d11Grid a h (k + 1)) := by
    intro k hk
    obtain ⟨hak, hkb⟩ := d11_grid_cell_bounds hh hlen hk
    rw [d11_grid_succ]
    exact d11_intervalIntegrable_subinterval hE hak
      (le_add_of_nonneg_right hh) hkb
  calc
    (∑ k ∈ Finset.range n, d11WindowIntegral E (d11Grid a h k) h) =
        ∑ k ∈ Finset.range n,
          (∫ r in (d11Grid a h k)..(d11Grid a h (k + 1)), E r) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [d11_grid_succ]
      exact d11_window_eq_intervalIntegral E (d11Grid a h k) h hh
    _ = ∫ r in (d11Grid a h 0)..(d11Grid a h n), E r :=
      intervalIntegral.sum_integral_adjacent_intervals hcells
    _ = ∫ r in Ioc a b, E r := by
      rw [d11_grid_zero, d11_grid_last hlen, intervalIntegral.integral_of_le hab]

end PDEControl.NS.Energy
