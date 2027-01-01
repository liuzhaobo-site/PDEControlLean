/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D229_IntegrateDifference
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
open scoped Interval

set_option autoImplicit false

/-- A useful directly D11-compatible consequence: all equally long windows
in (a,b] have oscillation at most h times the total squared-energy budget.
The window starts can be given in either order. -/
theorem d12_uniform_window_amplitude
    {a b : ℝ} {E F G : ℝ → ℝ} {P : ℝ → Prop}
    (hE : IntegrableOn E (Ioc a b) volume)
    (hF2 : IntegrableOn (fun r => F r^2) (Ioc a b) volume)
    (hG2 : IntegrableOn (fun r => G r^2) (Ioc a b) volume)
    (hG : IntegrableOn G (Ioc a b) volume)
    (hP : ∀ᵐ r ∂(volume.restrict (Ioc a b)), P r)
    (henergy : ∀ x y : ℝ, P x → P y → a ≤ x → x ≤ y → y ≤ b →
      |E y-E x| ≤ (F x+F y)*(∫ z in Ioc x y, G z))
    {M : ℝ}
    (hM : (∫ r in Ioc a b, 2*(F r)^2+(G r)^2) ≤ M) :
    ∀ s t h : ℝ, 0 < h → a ≤ s → s+h ≤ b → a ≤ t → t+h ≤ b →
      |(∫ r in Ioc s (s+h), E r) -
        (∫ r in Ioc t (t+h), E r)| ≤ h*M := by
  intro s t h hh has hsb hat htb
  have hab : a ≤ b := by linarith
  let q : ℝ → ℝ := fun r => 2*(F r)^2+(G r)^2
  have hiF : IntervalIntegrable (fun r => F r^2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hF2
  have hiG : IntervalIntegrable (fun r => G r^2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hG2
  have hq : IntegrableOn q (Ioc a b) volume :=
    ((hiF.const_mul 2).add hiG).1
  have hqn : ∀ r, 0 ≤ q r := by
    intro r
    dsimp [q]
    nlinarith [sq_nonneg (F r), sq_nonneg (G r)]
  have horder : ∀ x y : ℝ, a ≤ x → x ≤ y → y+h ≤ b →
      |(∫ r in Ioc y (y+h), E r) -
        (∫ r in Ioc x (x+h), E r)| ≤ h*M := by
    intro x y hax hxy hyb
    have hloc := d12_integrated_amplitude hE hF2 hG2 hG hP henergy
      hax hxy hyb hh.le
    have hbig := d12_integral_subinterval_le hq hqn hax
      (show x ≤ y+h by linarith) hyb
    have hbig' : (∫ r in x..y+h, q r) ≤ M := by
      apply hbig.trans
      rw [intervalIntegral.integral_of_le hab]
      exact hM
    have hres := hloc.trans (mul_le_mul_of_nonneg_left hbig' hh.le)
    simpa only [intervalIntegral.integral_of_le (show y ≤ y+h by linarith),
      intervalIntegral.integral_of_le (show x ≤ x+h by linarith)] using hres
  rcases le_total s t with hst | hts
  · simpa only [abs_sub_comm] using horder s t has hst htb
  · exact horder t s hat hts hsb

end PDEControl.NS.Energy
