/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D220_IntervalRestriction

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
open scoped Interval

set_option autoImplicit false

/-- Translation preserves interval integrability on the translated interval.
The statement concerns arbitrary representatives, not only measurable ones. -/
theorem d12_translate_integrable
    {s t h : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (s+h) (t+h)) :
    IntervalIntegrable (fun r => f (r+h)) volume s t := by
  exact (IntervalIntegrable.comp_add_right_iff (c := h)).mpr hf

/-- Lebesgue change of variables, with no smoothness requirement on f. -/
theorem d12_integral_translate
    (f : ℝ → ℝ) (s t h : ℝ) :
    (∫ r in s..t, f (r+h)) = ∫ r in s+h..t+h, f r :=
  intervalIntegral.integral_comp_add_right f h

theorem d12_translate_integrable_local
    {a b s t h : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a b) volume)
    (has : a ≤ s) (hst : s ≤ t) (htb : t+h ≤ b)
    (hh : 0 ≤ h) :
    IntervalIntegrable (fun r => f (r+h)) volume s t := by
  apply d12_translate_integrable
  exact d12_interval_integrable_sub hf (by linarith)
    (by linarith) htb

end PDEControl.NS.Energy
