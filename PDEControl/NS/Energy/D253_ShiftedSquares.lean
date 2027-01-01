/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D248_IntervalMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
set_option autoImplicit false

/-- Integrability is established before applying any integral comparison. -/
theorem d13_shifted_square_integrable
    {a b c : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (hF : IntegrableOn F (Ioc a b) volume)
    (hF2 : IntegrableOn (fun x => F x ^ 2) (Ioc a b) volume) :
    IntegrableOn (fun x => (F x+c)^2) (Ioc a b) volume := by
  have hc := d13_Ioc_const_integrable hab (c^2)
  have hlin : IntegrableOn (fun x => 2*c*F x) (Ioc a b) volume :=
    hF.const_mul (2*c)
  have hpoly : IntegrableOn (fun x => F x ^ 2 + 2*c*F x+c^2)
      (Ioc a b) volume := (hF2.add hlin).add hc
  have heq : (fun x => (F x+c)^2) =
      fun x => F x ^ 2 + 2*c*F x+c^2 := by
    funext x
    ring
  rw [heq]
  exact hpoly

theorem d13_shifted_budget_bound
    {a b c : ℝ} (hab : a ≤ b) {F G : ℝ → ℝ}
    (hF : IntegrableOn F (Ioc a b) volume)
    (hF2 : IntegrableOn (fun x => F x ^ 2) (Ioc a b) volume)
    (hG2 : IntegrableOn (fun x => G x ^ 2) (Ioc a b) volume)
    (hcgood : (b-a)*c^2 ≤ ∫ x in Ioc a b, F x ^ 2) :
    (∫ x in Ioc a b, 2*(F x+c)^2+G x ^ 2) ≤
      8 * (∫ x in Ioc a b, F x ^ 2+G x ^ 2) := by
  have hs := d13_shifted_square_integrable (c := c) hab hF hF2
  have hleft : IntegrableOn (fun x => 2*(F x+c)^2+G x ^ 2)
      (Ioc a b) volume := (hs.const_mul 2).add hG2
  have hc := d13_Ioc_const_integrable hab (4*c^2)
  have h4F : IntegrableOn (fun x => 4*F x ^ 2) (Ioc a b) volume :=
    hF2.const_mul 4
  have hsum : IntegrableOn (fun x => 4*F x ^ 2+4*c^2)
      (Ioc a b) volume := h4F.add hc
  have hright : IntegrableOn (fun x => 4*F x ^ 2+4*c^2+G x ^ 2)
      (Ioc a b) volume := hsum.add hG2
  have hpoint : ∀ x : ℝ,
      2*(F x+c)^2+G x ^ 2 ≤ 4*F x ^ 2+4*c^2+G x ^ 2 := by
    intro x
    nlinarith only [sq_nonneg (F x-c)]
  have hmono := integral_mono hleft hright hpoint
  have hB : 0 ≤ ∫ x in Ioc a b, G x ^ 2 :=
    integral_nonneg (fun x => sq_nonneg (G x))
  have hA : 0 ≤ ∫ x in Ioc a b, F x ^ 2 :=
    integral_nonneg (fun x => sq_nonneg (F x))
  calc
    _ ≤ ∫ x in Ioc a b, 4*F x ^ 2+4*c^2+G x ^ 2 := hmono
    _ = 4*(∫ x in Ioc a b, F x ^ 2) + (b-a)*(4*c^2) +
          (∫ x in Ioc a b, G x ^ 2) := by
      rw [integral_add hsum hG2, integral_add h4F hc,
        integral_const_mul, d13_Ioc_const_integral hab]
    _ ≤ 8*(∫ x in Ioc a b, F x ^ 2+G x ^ 2) := by
      rw [integral_add hF2 hG2]
      nlinarith only [hcgood, hA, hB]

end PDEControl.NS.Energy
