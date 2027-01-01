/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.Energy

/-- Given a prescribed positive neighborhood radius, produce a positive
    exact step (b-a)/n strictly smaller than that radius.
    The extra length bound is convenient for the endpoint windows. -/
theorem d11_choose_equal_step
    {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ (n : ℕ) (h : ℝ),
      0 < n ∧ 0 < h ∧ h < δ ∧ h ≤ b - a ∧
      (n : ℝ) * h = b - a := by
  have hL : 0 < b - a := sub_pos.mpr hab
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hnreal : 0 < (n : ℝ) := (div_pos hL hδ).trans hn
  have hnpos : 0 < n := Nat.cast_pos.mp hnreal
  let h : ℝ := (b - a) / (n : ℝ)
  have hh : 0 < h := div_pos hL hnreal
  have hlen : (n : ℝ) * h = b - a := by
    dsimp [h]
    field_simp [ne_of_gt hnreal]
  have hsmall : h < δ := by
    change (b - a) / (n : ℝ) < δ
    apply (div_lt_iff₀ hnreal).2
    have hmul : b - a < (n : ℝ) * δ := (div_lt_iff₀ hδ).1 hn
    simpa only [mul_comm] using hmul
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have hnat : 1 ≤ n := Nat.succ_le_of_lt hnpos
    have hcast : ((1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnat
    simpa only [Nat.cast_one] using hcast
  have hle : h ≤ b - a := by
    calc
      h = 1 * h := (one_mul h).symm
      _ ≤ (n : ℝ) * h := mul_le_mul_of_nonneg_right hn1 hh.le
      _ = b - a := hlen
  exact ⟨n, h, hnpos, hh, hsmall, hle, hlen⟩

end PDEControl.NS.Energy
