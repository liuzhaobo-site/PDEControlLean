/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D221_Translate
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
open scoped Interval

set_option autoImplicit false

/-- The difference of the two equal-length windows.  This remains valid
when the windows overlap, and when s=t. -/
theorem d12_window_difference
    {a b s t h : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a b) volume)
    (has : a ≤ s) (hst : s ≤ t) (htb : t+h ≤ b)
    (hh : 0 ≤ h) :
    (∫ r in t..t+h, f r) - (∫ r in s..s+h, f r) =
      ∫ r in s..t, f (r+h) - f r := by
  have hstb : t ≤ b := by linarith
  have hss : s ≤ s+h := by linarith
  have htt : t ≤ t+h := by linarith
  have hshth : s+h ≤ t+h := by linarith
  have hi0 := d12_interval_integrable_sub hf has hst hstb
  have hi1 := d12_interval_integrable_sub hf (has.trans hst) htt htb
  have hi2 := d12_interval_integrable_sub hf has hss (hshth.trans htb)
  have hi3 := d12_interval_integrable_sub hf (has.trans hss) hshth htb
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals hi0 hi1
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals hi2 hi3
  rw [intervalIntegral.integral_sub (d12_translate_integrable hi3) hi0,
      d12_integral_translate]
  linarith

end PDEControl.NS.Energy
