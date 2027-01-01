/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.D47_GronwallAC

open Set Filter MeasureTheory
open scoped Topology Interval

/-- Positivity of an actual interval integral, including the left endpoint. -/
theorem d3_primitive_nonneg {a b : ℝ} (k : ℝ → ℝ)
    (hk : ∀ᵐ x ∂volume, x ∈ Icc a b → 0 ≤ k x)
    {t : ℝ} (ht : t ∈ Icc a b) :
    0 ≤ ∫ x in a..t, k x := by
  apply intervalIntegral.integral_nonneg_of_ae_restrict ht.1
  change ∀ᵐ x ∂volume.restrict (Icc a t), 0 ≤ k x
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hk] with x hx hxt
  exact hx ⟨hxt.1, hxt.2.trans ht.2⟩

/-- Gronwall with L¹ (not necessarily continuous) coefficients. The integrating
factor and source primitive are absolutely continuous, and the derivative is
integrated using the fundamental theorem for absolutely continuous functions. -/
theorem d3_gronwall_AC {a b : ℝ} (hab : a ≤ b)
    (E k f : ℝ → ℝ)
    (hE : AbsolutelyContinuousOnInterval E a b)
    (hk : IntervalIntegrable k volume a b)
    (hf : IntervalIntegrable f volume a b)
    (hk0 : ∀ᵐ x ∂volume, x ∈ Icc a b → 0 ≤ k x)
    (hf0 : ∀ᵐ x ∂volume, x ∈ Icc a b → 0 ≤ f x)
    (hineq : ∀ᵐ x ∂volume, x ∈ Icc a b → deriv E x ≤ k x * E x + f x) :
    E b ≤ Real.exp (∫ x in a..b, k x) * (E a + ∫ x in a..b, f x) := by
  let A : ℝ → ℝ := fun t => ∫ x in a..t, k x
  let G : ℝ → ℝ := fun t => ∫ x in a..t, f x
  let P : ℝ → ℝ := fun t => Real.exp (-A t)
  let Q : ℝ → ℝ := fun t => E t * P t - G t
  have hA : AbsolutelyContinuousOnInterval A a b :=
    hk.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hG : AbsolutelyContinuousOnInterval G a b :=
    hf.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hA0 : ∀ t ∈ Icc a b, 0 ≤ A t := fun t ht => d3_primitive_nonneg k hk0 ht
  have hAb : ∀ t ∈ Icc a b, A t ≤ A b := by
    intro t ht
    have hkn : 0 ≤ᵐ[volume.restrict (Ioc a b)] k := by
      change ∀ᵐ x ∂volume.restrict (Ioc a b), 0 ≤ k x
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hk0] with x hx hxt
      exact hx ⟨hxt.1.le, hxt.2⟩
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 hkn hk
  have hmap : MapsTo (fun t => -A t) (uIcc a b) (Icc (-A b) 0) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact ⟨neg_le_neg (hAb t ht), neg_nonpos.mpr (hA0 t ht)⟩
  have hcd : ContDiffOn ℝ 1 Real.exp (Icc (-A b) 0) := Real.contDiff_exp.contDiffOn
  obtain ⟨K, hK⟩ := hcd.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hP : AbsolutelyContinuousOnInterval P a b :=
    hK.comp_absolutelyContinuousOnInterval hmap hA.neg
  have hQ : AbsolutelyContinuousOnInterval Q a b := (hE.fun_mul hP).sub hG
  have hneg : ∀ᵐ x ∂volume, x ∈ Icc a b → deriv Q x ≤ 0 := by
    filter_upwards [hE.ae_differentiableAt, hk.ae_hasDerivAt_integral,
      hf.ae_hasDerivAt_integral, hf0, hineq] with x hxE hxk hxf hx0 hxi hx
    have hxu : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hAd : HasDerivAt A (k x) x := hxk hxu a (by simp)
    have hGd : HasDerivAt G (f x) x := hxf hxu a (by simp)
    have hPd : HasDerivAt P (P x * (-k x)) x := hAd.neg.exp
    have hQd := ((hxE hxu).hasDerivAt.mul hPd).sub hGd
    change deriv (E * P - G) x ≤ 0
    rw [hQd.deriv]
    have hpos : 0 ≤ P x := (Real.exp_pos _).le
    have hle : P x ≤ 1 := by
      change Real.exp (-A x) ≤ 1
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (hA0 x hx))
    have hmul := mul_le_mul_of_nonneg_right (hxi hx) hpos
    have hfsmall := mul_le_mul_of_nonneg_left hle (hx0 hx)
    nlinarith only [hmul, hfsmall]
  have hnegInt : 0 ≤ ∫ x in a..b, -deriv Q x := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hab
    change ∀ᵐ x ∂volume.restrict (Icc a b), 0 ≤ -deriv Q x
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hneg] with x hx hxm
    exact neg_nonneg.mpr (hx hxm)
  rw [intervalIntegral.integral_neg, hQ.integral_deriv_eq_sub] at hnegInt
  have hQend : Q b ≤ Q a := by linarith
  have hAa : A a = 0 := by simp [A]
  have hGa : G a = 0 := by simp [G]
  have hPa : P a = 1 := by simp [P, hAa]
  have hmain : E b * Real.exp (-A b) ≤ E a + G b := by
    change E b * P b - G b ≤ E a * P a - G a at hQend
    rw [hPa, hGa, mul_one, sub_zero] at hQend
    change E b * Real.exp (-A b) - G b ≤ E a at hQend
    linarith
  have hm := mul_le_mul_of_nonneg_left hmain (Real.exp_pos (A b)).le
  calc
    E b = Real.exp (A b) * (E b * Real.exp (-A b)) := by
      calc
        E b = E b * 1 := by ring
        _ = E b * (Real.exp (A b) * Real.exp (-A b)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = _ := by ring
    _ ≤ Real.exp (A b) * (E a + G b) := hm
    _ = _ := rfl

/-- Gronwall including the accumulated nonnegative dissipation. -/
theorem d3_energy_gronwall {a b : ℝ} (hab : a ≤ b)
    (E D k f : ℝ → ℝ)
    (hE : AbsolutelyContinuousOnInterval E a b)
    (hD : IntervalIntegrable D volume a b)
    (hk : IntervalIntegrable k volume a b)
    (hf : IntervalIntegrable f volume a b)
    (hD0 : ∀ᵐ x ∂volume, x ∈ Icc a b → 0 ≤ D x)
    (hk0 : ∀ᵐ x ∂volume, x ∈ Icc a b → 0 ≤ k x)
    (hf0 : ∀ᵐ x ∂volume, x ∈ Icc a b → 0 ≤ f x)
    (hineq : ∀ᵐ x ∂volume, x ∈ Icc a b → deriv E x + D x ≤ k x * E x + f x) :
    E b + (∫ x in a..b, D x) ≤
      Real.exp (∫ x in a..b, k x) * (E a + ∫ x in a..b, f x) := by
  let J : ℝ → ℝ := fun t => ∫ x in a..t, D x
  let Y : ℝ → ℝ := fun t => E t + J t
  have hJ : AbsolutelyContinuousOnInterval J a b :=
    hD.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  have hY : AbsolutelyContinuousOnInterval Y a b := hE.add hJ
  have hYineq : ∀ᵐ x ∂volume, x ∈ Icc a b → deriv Y x ≤ k x * Y x + f x := by
    filter_upwards [hE.ae_differentiableAt, hD.ae_hasDerivAt_integral,
      hineq, hk0] with x hxE hxD hxi hxk hx
    have hxu : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hJd : HasDerivAt J (D x) x := hxD hxu a (by simp)
    have hYd : HasDerivAt Y (deriv E x + D x) x :=
      (hxE hxu).hasDerivAt.add hJd
    rw [hYd.deriv]
    have hJ0 : 0 ≤ J x := d3_primitive_nonneg D hD0 hx
    have hm : 0 ≤ k x * J x := mul_nonneg (hxk hx) hJ0
    change deriv E x + D x ≤ k x * (E x + J x) + f x
    nlinarith only [hxi hx, hm]
  have h := d3_gronwall_AC hab Y k f hY hk hf hk0 hf0 hYineq
  simpa [Y, J] using h

end PDEControl.NS.D47_GronwallAC
