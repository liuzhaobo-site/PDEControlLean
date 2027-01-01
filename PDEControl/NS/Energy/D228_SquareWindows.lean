/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D221_Translate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
open scoped Interval

set_option autoImplicit false

/-- The original and shifted F² windows are both included in (s,t+h].
The two integrals need not be over disjoint sets. -/
theorem d12_two_square_windows
    {a b s t h : ℝ} {F : ℝ → ℝ}
    (hF2 : IntegrableOn (fun r => F r ^ 2) (Ioc a b) volume)
    (has : a ≤ s) (hst : s ≤ t) (htb : t+h ≤ b)
    (hh : 0 ≤ h) :
    (∫ r in s..t, h*(F r^2 + F (r+h)^2)) ≤
      h*(2*(∫ r in s..t+h, F r^2)) := by
  have hsub : IntegrableOn (fun r => F r^2) (Ioc s (t+h)) volume :=
    hF2.mono_set (Ioc_subset_Ioc has htb)
  have hi : IntervalIntegrable (fun r => F r^2) volume s t :=
    d12_interval_integrable_sub hF2 has hst (by linarith)
  have hih : IntervalIntegrable (fun r => F (r+h)^2) volume s t :=
    d12_translate_integrable_local hF2 has hst htb hh
  have h1 := d12_integral_subinterval_le hsub
    (fun r => sq_nonneg (F r)) (le_refl s) hst
    (by linarith : t ≤ t+h)
  have h2 := d12_integral_subinterval_le hsub
    (fun r => sq_nonneg (F r)) (by linarith : s ≤ s+h)
    (by linarith : s+h ≤ t+h) (le_refl (t+h))
  calc
    (∫ r in s..t, h*(F r^2+F (r+h)^2)) =
        h*((∫ r in s..t, F r^2)+(∫ r in s+h..t+h, F r^2)) := by
      rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add hi hih, d12_integral_translate (fun r => F r ^ 2) s t h]
    _ ≤ h*(2*(∫ r in s..t+h, F r^2)) := by
      apply mul_le_mul_of_nonneg_left _ hh
      linarith

end PDEControl.NS.Energy
