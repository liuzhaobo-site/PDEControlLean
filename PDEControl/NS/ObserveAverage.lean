/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Averaging over the central half of the physical observation third.
The factor 6/l is absorbed once, uniformly for 0 < l ≤ 1. -/
@[expose] public section
namespace PDEControl.NS.ObserveAverage
open Set Real MeasureTheory Filter

theorem duration_cost {A l C X Z : ℝ} (hl : 0 < l) (hs : l ≤ 1)
    (hc : 0 ≤ C) (hz : 0 ≤ Z)
    (h : l/6 * (exp (-(A/l^4))*X) ≤ C*Z) :
    X ≤ exp ((A+6*C)/l^4) * Z := by
  have he : 6*C/l ≤ exp (6*C/l^4) := by
    have h4 : l^4 ≤ l := pow_le_of_le_one hl.le hs (by decide)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h4).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  rw [add_div,exp_add,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hz) (exp_pos _).le)
  have heq : X = exp (A/l^4) * (6/l * (l/6 * (exp (-(A/l^4))*X))) := by
    rw [← mul_assoc (6/l) (l/6),show 6/l*(l/6) = 1 by field_simp,one_mul,
      ← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  conv_lhs => rw [heq]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 6/l)).trans_eq (by ring)

theorem average_third {a l A X P C Z : ℝ} {W : ℝ → ℝ} (hl : 0 < l) (hs : l ≤ 1)
    (hp : 0 ≤ P) (hc : 0 ≤ C) (hz : 0 ≤ Z)
    (hi : IntegrableOn W (Ioc a (a+l/3)) volume)
    (hw : ∀ t, 0 ≤ W t)
    (hcore : ∀ t ∈ Ioc (a+l/12) (a+l/4), exp (-(A/l^4)) * X ≤ P * W t)
    (hobs : (∫ r in Ioc a (a+l/3), W r) ≤ C * Z) :
    X ≤ exp ((A+6*(P*C))/l^4) * Z := by
  have hsub : Ioc (a+l/12) (a+l/4) ⊆ Ioc a (a+l/3) := Ioc_subset_Ioc (by linarith) (by linarith)
  have h : (∫ _ in Ioc (a+l/12) (a+l/4), exp (-(A/l^4)) * X) ≤
      ∫ r in Ioc (a+l/12) (a+l/4), P * W r :=
    setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
      ((hi.mono_set hsub).const_mul _) measurableSet_Ioc hcore
  rw [setIntegral_const,volume_real_Ioc_of_le (by linarith : a+l/12 ≤ a+l/4),
    smul_eq_mul,show a+l/4 - (a+l/12) = l/6 by ring,integral_const_mul] at h
  have hm := setIntegral_mono_set hi (Eventually.of_forall hw) (Eventually.of_forall fun _ h => hsub h)
  apply duration_cost hl hs (mul_nonneg hp hc) hz
  rw [mul_assoc P]
  exact h.trans (mul_le_mul_of_nonneg_left (hm.trans hobs) hp)

end PDEControl.NS.ObserveAverage
