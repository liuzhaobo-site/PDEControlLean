/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D251_TestToDistance
public import PDEControl.NS.Energy.D224_YoungWindow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
open scoped Interval
set_option autoImplicit false

/-- Apply D12's integrated Young inequality to the *whole* time interval. -/
theorem d13_young_Ioc
    {a b : ℝ} (hab : a ≤ b) (A B : ℝ) {G : ℝ → ℝ}
    (hG : IntegrableOn G (Ioc a b) volume)
    (hG2 : IntegrableOn (fun x => G x ^ 2) (Ioc a b) volume) :
    (A+B) * (∫ x in Ioc a b, G x) ≤
      (b-a)*(A^2+B^2) + ∫ x in Ioc a b, G x ^ 2 := by
  have hlen : a + (b-a) = b := by ring
  have hGi : IntervalIntegrable G volume a (a+(b-a)) := by
    rw [hlen]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hG
  have hG2i : IntervalIntegrable (fun x => G x ^ 2) volume a (a+(b-a)) := by
    rw [hlen]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hG2
  have h := d12_young_window (r := a) (h := b-a) A B
    (sub_nonneg.mpr hab) hGi hG2i
  simpa only [hlen, intervalIntegral.integral_of_le hab] using h

/-- Integrate the pointwise Young bound with a fixed anchor c. The
    factors (b-a) come from the actual integral of constants. -/
theorem d13_integrate_mean_bound
    {a b c : ℝ} (hab : a ≤ b) {E F G : ℝ → ℝ}
    (hE : IntegrableOn E (Ioc a b) volume)
    (hF2 : IntegrableOn (fun x => F x ^ 2) (Ioc a b) volume)
    (hpoint : ∀ᵐ z ∂(volume.restrict (Ioc a b)),
      E z ≤ (b-a)*(F z ^ 2+c^2) + (∫ x in Ioc a b, G x ^ 2)) :
    (∫ z in Ioc a b, E z) ≤ (b-a) *
      ((∫ x in Ioc a b, F x ^ 2) + (b-a)*c^2 +
        (∫ x in Ioc a b, G x ^ 2)) := by
  let B : ℝ := ∫ x in Ioc a b, G x ^ 2
  have hc := d13_Ioc_const_integrable hab (c^2)
  have hB := d13_Ioc_const_integrable hab B
  have hsum : IntegrableOn (fun x => F x ^ 2+c^2) (Ioc a b) volume :=
    hF2.add hc
  have hscaled : IntegrableOn (fun x => (b-a)*(F x ^ 2+c^2))
      (Ioc a b) volume := hsum.const_mul (b-a)
  have hq : IntegrableOn (fun x => (b-a)*(F x ^ 2+c^2)+B)
      (Ioc a b) volume := hscaled.add hB
  calc
    (∫ z in Ioc a b, E z) ≤
        ∫ z in Ioc a b, (b-a)*(F z ^ 2+c^2)+B :=
      integral_mono_ae hE hq hpoint
    _ = _ := by
      rw [integral_add hscaled hB, integral_const_mul,
        integral_add hF2 hc, d13_Ioc_const_integral hab,
        d13_Ioc_const_integral hab]
      dsimp only [B]
      ring

theorem d13_distanceSq_mean_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : ℝ} (hab : a < b) {u : ℝ → H}
    {F G : ℝ → ℝ} {P : ℝ → Prop}
    (hG : IntegrableOn G (Ioc a b) volume)
    (hF2 : IntegrableOn (fun x => F x ^ 2) (Ioc a b) volume)
    (hG2 : IntegrableOn (fun x => G x ^ 2) (Ioc a b) volume)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x)
    (hP : ∀ᵐ x ∂(volume.restrict (Ioc a b)), P x)
    (htest : d13TestEstimate a b u F G P)
    {r : ℝ} (hr : r ∈ Icc a b) (hPr : P r)
    (hEr : IntegrableOn (d13DistanceSq u (u r)) (Ioc a b) volume)
    (hrgood : (b-a)*F r ^ 2 ≤ ∫ x in Ioc a b, F x ^ 2) :
    (∫ z in Ioc a b, d13DistanceSq u (u r) z) ≤
      (b-a)*(2*(∫ x in Ioc a b, F x ^ 2) +
        (∫ x in Ioc a b, G x ^ 2)) := by
  have hpoint : ∀ᵐ z ∂(volume.restrict (Ioc a b)),
      d13DistanceSq u (u r) z ≤ (b-a)*(F z ^ 2+F r ^ 2) +
        (∫ x in Ioc a b, G x ^ 2) := by
    filter_upwards [hP, d13_Ioc_ae_mem_Icc a b] with z hp hz
    exact (d13_distanceSq_good_time hG hFn hGn htest hr hz hPr hp).trans
      (d13_young_Ioc hab.le (F z) (F r) hG hG2)
  refine (d13_integrate_mean_bound hab.le hEr hF2 hpoint).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab.le)
  linarith

end PDEControl.NS.Energy
