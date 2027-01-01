/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory

/-- The integral over a window, with the original half-open interval convention. -/
noncomputable def d11WindowIntegral (E : ℝ → ℝ) (s h : ℝ) : ℝ :=
  ∫ r in Ioc s (s + h), E r

/-- Restrict integrability to an arbitrary subinterval of the original interval. -/
theorem d11_integrableOn_subinterval
    {E : ℝ → ℝ} {a b s t : ℝ}
    (hE : IntegrableOn E (Ioc a b))
    (has : a ≤ s) (htb : t ≤ b) :
    IntegrableOn E (Ioc s t) :=
  hE.mono_set (Ioc_subset_Ioc has htb)

theorem d11_intervalIntegrable_subinterval
    {E : ℝ → ℝ} {a b s t : ℝ}
    (hE : IntegrableOn E (Ioc a b))
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    IntervalIntegrable E volume s t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
    (d11_integrableOn_subinterval hE has htb)

/-- For nonnegative window length the oriented and half-open integrals agree. -/
theorem d11_window_eq_intervalIntegral
    (E : ℝ → ℝ) (s h : ℝ) (hh : 0 ≤ h) :
    d11WindowIntegral E s h = (∫ r in s..(s + h), E r) := by
  exact (intervalIntegral.integral_of_le
    (show s ≤ s + h from le_add_of_nonneg_right hh)).symm

/-- Integrate a pointwise constant lower bound. In particular, this does not
    invoke any default value of a nonintegrable Bochner integral. -/
theorem d11_window_integral_lower
    {E : ℝ → ℝ} {a b s h c : ℝ}
    (hE : IntegrableOn E (Ioc a b))
    (hh : 0 ≤ h) (has : a ≤ s) (hsb : s + h ≤ b)
    (hlower : ∀ r ∈ Icc s (s + h), c ≤ E r) :
    h * c ≤ d11WindowIntegral E s h := by
  have hst : s ≤ s + h := le_add_of_nonneg_right hh
  have hEi : IntervalIntegrable E volume s (s + h) :=
    d11_intervalIntegrable_subinterval hE has hst hsb
  have hci : IntervalIntegrable (fun _ : ℝ => c) volume s (s + h) :=
    intervalIntegrable_const
  have hi := intervalIntegral.integral_mono_on hst hci hEi hlower
  have hlen : s + h - s = h := by ring
  rw [intervalIntegral.integral_const, hlen,
    intervalIntegral.integral_of_le hst] at hi
  simpa only [d11WindowIntegral, smul_eq_mul] using hi

end PDEControl.NS.Energy
