/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D220_IntervalRestriction
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
open scoped Interval

set_option autoImplicit false

noncomputable def d12Primitive (a : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ r in a..x, q r

/-- Primitive increment, including degenerate intervals. -/
theorem d12_primitive_increment
    {a b x y : ℝ} {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioc a b) volume)
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    d12Primitive a q y - d12Primitive a q x = ∫ r in x..y, q r := by
  have hi1 := d12_interval_integrable_sub hq (le_refl a) hax (hxy.trans hyb)
  have hi2 := d12_interval_integrable_sub hq hax hxy hyb
  have hsum := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  unfold d12Primitive
  linarith

/-- The primitive is monotone on the closed time interval. -/
theorem d12_primitive_monotone
    {a b : ℝ} {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioc a b) volume)
    (hn : ∀ r, 0 ≤ q r) :
    MonotoneOn (d12Primitive a q) (Icc a b) := by
  intro x hx y hy hxy
  have he := d12_primitive_increment hq hx.1 hxy hy.2
  have hn' : 0 ≤ ∫ r in x..y, q r := d12_integral_nonneg hxy hn
  linarith

/-- Actual integrability of the primitive; this follows from monotonicity
on the compact interval, and does not require a primitive to be postulated. -/
theorem d12_primitive_integrable
    {a b : ℝ} {q : ℝ → ℝ}
    (hab : a ≤ b)
    (hq : IntegrableOn q (Ioc a b) volume)
    (hn : ∀ r, 0 ≤ q r) :
    IntegrableOn (d12Primitive a q) (Ioc a b) volume := by
  have hm : MonotoneOn (d12Primitive a q) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact d12_primitive_monotone hq hn
  have hi : IntervalIntegrable (d12Primitive a q) volume a b :=
    hm.intervalIntegrable
  exact hi.1

end PDEControl.NS.Energy
