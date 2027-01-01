/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D220_IntervalRestriction
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
open scoped Interval

set_option autoImplicit false

/-- Pointwise Young.  The slightly wasteful coefficient 1 in front of g²
avoids any division by a norm. -/
theorem d12_young_two (A B g : ℝ) :
    (A+B)*g ≤ (A^2+B^2)+g^2 := by
  nlinarith [sq_nonneg (A-g/2), sq_nonneg (B-g/2), sq_nonneg g]

/-- Integrate the pointwise Young inequality on a real window. -/
theorem d12_young_window
    {r h : ℝ} (A B : ℝ) {G : ℝ → ℝ}
    (hh : 0 ≤ h)
    (hG : IntervalIntegrable G volume r (r+h))
    (hG2 : IntervalIntegrable (fun z => G z ^ 2) volume r (r+h)) :
    (A+B)*(∫ z in r..r+h, G z) ≤
      h*(A^2+B^2)+(∫ z in r..r+h, G z ^ 2) := by
  have hle : r ≤ r+h := by linarith
  have hc : IntervalIntegrable (fun _ : ℝ => A^2+B^2)
      volume r (r+h) := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hle
      (hG.const_mul (A+B)) (hc.add hG2)
      (fun z _ => d12_young_two A B (G z))
  calc
    (A+B)*(∫ z in r..r+h, G z) =
        ∫ z in r..r+h, (A+B)*G z :=
      (intervalIntegral.integral_const_mul (A+B) G).symm
    _ ≤ ∫ z in r..r+h, (A^2+B^2)+G z ^ 2 := hmono
    _ = h*(A^2+B^2)+(∫ z in r..r+h, G z ^ 2) := by
      rw [intervalIntegral.integral_add hc hG2,
          intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring

end PDEControl.NS.Energy
