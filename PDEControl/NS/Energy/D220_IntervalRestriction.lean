/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
open scoped Interval

set_option autoImplicit false

/-- Restrict a genuine integrable function on `(a,b]` to an ordered interval. -/
theorem d12_interval_integrable_sub
    {a b s t : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a b) volume)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    IntervalIntegrable f volume s t := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
  exact hf.mono_set (Ioc_subset_Ioc has htb)

theorem d12_integral_nonneg
    {s t : ℝ} {f : ℝ → ℝ}
    (hst : s ≤ t) (hf : ∀ r, 0 ≤ f r) :
    0 ≤ ∫ r in s..t, f r :=
  intervalIntegral.integral_nonneg_of_forall hst hf

/-- Monotonicity under interval inclusion for a nonnegative integrand. -/
theorem d12_integral_subinterval_le
    {a b s t : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a b) volume)
    (hn : ∀ r, 0 ≤ f r)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    (∫ r in s..t, f r) ≤ ∫ r in a..b, f r := by
  have hab : a ≤ b := has.trans (hst.trans htb)
  have hfi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hf
  exact intervalIntegral.integral_mono_interval has hst htb
    (ae_of_all _ hn) hfi

end PDEControl.NS.Energy
