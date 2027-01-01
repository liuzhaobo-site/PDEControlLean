/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.NS.Energy.D248_IntervalMeasure

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory
open scoped Interval
set_option autoImplicit false

/-- Integrated scalar Young inequality. Neither the constant c nor G
    needs to be nonnegative for this lemma. -/
theorem d19_twice_mul_integral_le
    {s t : ℝ} (hst : s ≤ t) (c : ℝ) {G : ℝ → ℝ}
    (hG : IntegrableOn G (Ioc s t) volume)
    (hG2 : IntegrableOn (fun x => G x ^ 2) (Ioc s t) volume) :
    2 * c * (∫ x in Ioc s t, G x) ≤
      (t - s) * c ^ 2 + ∫ x in Ioc s t, G x ^ 2 := by
  have hleft : IntegrableOn (fun x => (2 * c) * G x)
      (Ioc s t) volume := hG.const_mul (2 * c)
  have hc := d13_Ioc_const_integrable hst (c ^ 2)
  have hright : IntegrableOn (fun x => c ^ 2 + G x ^ 2)
      (Ioc s t) volume := hc.add hG2
  have hpoint : ∀ x : ℝ, (2 * c) * G x ≤ c ^ 2 + G x ^ 2 := by
    intro x
    nlinarith only [sq_nonneg (c - G x)]
  have hi :
      (∫ x in Ioc s t, (2 * c) * G x) ≤
        ∫ x in Ioc s t, c ^ 2 + G x ^ 2 :=
    integral_mono hleft hright hpoint
  rw [integral_const_mul, integral_add hc hG2,
    d13_Ioc_const_integral hst (c ^ 2)] at hi
  exact hi

end PDEControl.NS.Energy
