/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D245_WeakTest
public import PDEControl.NS.Energy.D246_HilbertAlgebra
public import PDEControl.NS.Energy.D248_IntervalMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory
set_option autoImplicit false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Order the two times before estimating, then bound the shorter integral
    by the full interval integral. Only the TEST time must be good. -/
theorem d13_test_full_interval
    {a b : ℝ} {u : ℝ → H} {F G : ℝ → ℝ} {P : ℝ → Prop}
    (hG : IntegrableOn G (Ioc a b) volume)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x)
    (htest : d13TestEstimate a b u F G P)
    {r s t : ℝ} (hr : r ∈ Icc a b) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hPr : P r) :
    |inner ℝ (u r) (u t - u s)| ≤ F r * (∫ x in Ioc a b, G x) := by
  rcases le_total s t with hst | hts
  · exact (htest r s t hr hs ht hPr hst).trans
      (mul_le_mul_of_nonneg_left
        (d13_Ioc_integral_mono hG hGn hs.1 ht.2) (hFn r))
  · have h := (htest r t s hr ht hs hPr hts).trans
      (mul_le_mul_of_nonneg_left
        (d13_Ioc_integral_mono hG hGn ht.1 hs.2) (hFn r))
    rw [inner_sub_right, abs_sub_comm (inner ℝ (u r) (u t))
        (inner ℝ (u r) (u s))]
    simpa only [inner_sub_right] using h

/-- The mean estimate starts with a pointwise estimate at good times. -/
theorem d13_distanceSq_good_time
    {a b : ℝ} {u : ℝ → H} {F G : ℝ → ℝ} {P : ℝ → Prop}
    (hG : IntegrableOn G (Ioc a b) volume)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x)
    (htest : d13TestEstimate a b u F G P)
    {r z : ℝ} (hr : r ∈ Icc a b) (hz : z ∈ Icc a b)
    (hPr : P r) (hPz : P z) :
    d13DistanceSq u (u r) z ≤
      (F z + F r) * (∫ x in Ioc a b, G x) := by
  have h1 := d13_test_full_interval hG hFn hGn htest hz hr hz hPz
  have h2 := d13_test_full_interval hG hFn hGn htest hr hr hz hPr
  have hE : d13DistanceSq u (u r) z =
      inner ℝ (u z) (u z - u r) - inner ℝ (u r) (u z - u r) := by
    change ‖u z - u r‖ ^ 2 =
      inner ℝ (u z) (u z - u r) - inner ℝ (u r) (u z - u r)
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  rw [hE]
  calc
    _ ≤ |inner ℝ (u z) (u z - u r)| +
          |inner ℝ (u r) (u z - u r)| := by
        linarith [le_abs_self (inner ℝ (u z) (u z - u r)),
          neg_le_abs (inner ℝ (u r) (u z - u r))]
    _ ≤ F z * (∫ x in Ioc a b, G x) +
          F r * (∫ x in Ioc a b, G x) := add_le_add h1 h2
    _ = _ := by ring

/-- Squared-distance oscillation in exactly the form required by D12.
    All three test vectors are actual values of u. -/
theorem d13_distanceSq_oscillation
    {a b : ℝ} {u : ℝ → H} {F G : ℝ → ℝ} {P : ℝ → Prop}
    (htest : d13TestEstimate a b u F G P)
    {r : ℝ} (hr : r ∈ Icc a b) (hPr : P r) :
    ∀ s t : ℝ, P s → P t → a ≤ s → s ≤ t → t ≤ b →
      |d13DistanceSq u (u r) t - d13DistanceSq u (u r) s| ≤
        ((F s + F r) + (F t + F r)) * (∫ x in Ioc s t, G x) := by
  intro s t hPs hPt has hst htb
  have hs : s ∈ Icc a b := ⟨has, hst.trans htb⟩
  have ht : t ∈ Icc a b := ⟨has.trans hst, htb⟩
  have h1 := abs_le.mp (htest t s t ht hs ht hPt hst)
  have h2 := abs_le.mp (htest s s t hs hs ht hPs hst)
  have h3 := abs_le.mp (htest r s t hr hs ht hPr hst)
  simp only [d13DistanceSq]
  rw [d13_distanceSq_sub]
  apply abs_le.mpr
  constructor
  · nlinarith only [h1.1, h2.1, h3.2]
  · nlinarith only [h1.2, h2.2, h3.1]

end PDEControl.NS.Energy
