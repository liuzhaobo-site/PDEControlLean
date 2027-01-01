module
public import PDEControl.Vendor.HeatExponentialBiorthogonal
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set Real

/-- Eigenvalue for the (n+1)-st Dirichlet wave on (0,π). -/
def heatRate (n : ℕ) : ℝ := ((n+1 : ℕ) : ℝ)^2

/-- Affine time change with a waiting interval for a causal function. -/
theorem heat_change_time {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    (f : ℝ → ℝ) (hc : Continuous f) (hz : ∀ t < 0, f t = 0) :
    (∫ t in Ioc 0 T, f (t/p + -(T/(2*p)))) =
      p * ∫ s in Icc 0 (T/(2*p)), f s := by
  let a := T/(2*p)
  have ha : 0 < a := by unfold a; positivity
  rw [← intervalIntegral.integral_of_le hT.le,intervalIntegral.integral_comp_div_add f hp.ne',
      zero_div,zero_add,show T/p + -(T/(2*p)) = a by unfold a; ring,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (-a) 0) (hc.intervalIntegrable 0 a)]
  have h : (∫ x in -a..0, f x) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith : -a ≤ 0),integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => hz x hx.2
  rw [h,zero_add,intervalIntegral.integral_of_le ha.le,restrict_Ioc_eq_restrict_Icc]
  rfl

/-- Real moments obtained by taking the real part of the complex biorthogonal system. -/
theorem real_heat_moment {a : ℝ} {w : ℝ → ℂ} (hw : Continuous w) (m n : ℕ)
    (h : (∫ s in Icc 0 a, star (w s) * Fourier.heatExponential m s) =
      if m = n then 1 else 0) :
    (∫ s in Icc 0 a, (w s).re * exp (heatRate m * π^2 * s)) =
      if m = n then 1 else 0 := by
  have hi : IntegrableOn (fun s => star (w s) * Fourier.heatExponential m s) (Icc 0 a) := by
    apply Continuous.integrableOn_Icc
    simp only [Fourier.heatExponential_apply]
    fun_prop
  have e := congrArg Complex.re h
  rw [← Complex.reCLM_apply,← ContinuousLinearMap.integral_comp_comm _ hi] at e
  convert e using 1
  · apply integral_congr_ae
    filter_upwards with s
    have hr : Fourier.heatExponential m s = ↑(exp (heatRate m * π^2 * s)) := by
      rw [Fourier.heatExponential_apply,heatRate,Complex.ofReal_exp]
      push_cast
      rw [mul_pow]
    rw [hr]; simp [Complex.mul_re, -Complex.ofReal_exp]
  · split <;> simp

/-- Biorthogonal time functions for growing heat exponentials with summable L² costs. -/
theorem heat_time_duals {T : ℝ} (ht : 0 < T) :
    ∃ q : ℕ → ℝ → ℝ, (∀ n, Continuous (q n)) ∧
      (∀ m n, (∫ t in Ioc 0 T, q n t * exp (heatRate m * t)) = if m = n then 1 else 0) ∧
      Summable (fun n => √(∫ t in Ioc 0 T, (q n t)^2)) := by
  let p := π^2
  have hp : 0 < p := by unfold p; positivity
  let a := T/(2*p)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨w,K,hk,hc,hz,hd,hn⟩ := Fourier.exists_biorthogonal_heatExponential ha (half_pos ha)
  let c := fun n => exp (-(heatRate n * (T/2))) / p
  let q := fun n (t : ℝ) => c n * (w n (t/p + -a)).re
  have zw (n : ℕ) (t : ℝ) (h : t < 0) : w n t = 0 :=
    hz n t fun hx => h.not_ge hx.1
  refine ⟨q,fun n => by unfold q; fun_prop,?_,?_⟩
  · intro m n
    let f := fun s => (w n s).re * exp (heatRate m * p * s)
    have he := heat_change_time ht hp f (by unfold f; fun_prop)
      (by intro s hs; simp [f,zw n s hs])
    have ef : (∫ s in Icc 0 a, f s) = if m = n then 1 else 0 :=
      real_heat_moment (hc n) m n (hd m n)
    have eq : (fun t => q n t * exp (heatRate m*t)) =
        fun t => (c n * exp (heatRate m*(T/2))) * f (t/p + -a) := by
      funext t
      unfold q f
      rw [show heatRate m*t = heatRate m*(T/2) + heatRate m*p*(t/p + -a) by
        unfold a; field_simp; ring,exp_add]
      ring
    rw [eq,integral_const_mul,he,ef]
    split
    · rename_i e
      subst m
      unfold c
      rw [exp_neg]
      field_simp
    · ring
  · have hgeom := summable_geometric_of_lt_one (exp_pos (-(T/4))).le
      (exp_lt_one_iff.mpr (by linarith : -(T/4) < 0))
    apply Summable.of_nonneg_of_le (fun _ => sqrt_nonneg _) _ (hgeom.mul_left (√p * K / p))
    intro n
    let g := fun s => ‖w n s‖^2
    have hg := heat_change_time ht hp g (by unfold g; fun_prop)
      (by intro s hs; simp [g,zw n s hs])
    have hcn : 0 < c n := by unfold c; positivity
    have hi : (∫ t in Ioc 0 T, (q n t)^2) ≤
        ∫ t in Ioc 0 T, (c n)^2 * g (t/p + -a) := by
      apply setIntegral_mono_on _ _ measurableSet_Ioc
      · intro t _
        unfold q g
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_re_le_norm _)) (sq_nonneg _)
      all_goals apply Continuous.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self; dsimp only [q,g]; fun_prop
    rw [integral_const_mul,hg] at hi
    apply (sqrt_le_sqrt hi).trans
    rw [sqrt_mul (sq_nonneg _),sqrt_sq hcn.le,sqrt_mul hp.le]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hn n).le (sqrt_nonneg p)) hcn.le).trans
    have er : a/2 * (((n+1 : ℕ) : ℝ)*π)^2 = heatRate n*(T/4) := by
      unfold a p heatRate
      field_simp; norm_num
    rw [er,show c n * (√p * (K * exp (heatRate n*(T/4)))) =
      √p*K/p * (exp (-(heatRate n*(T/2))) * exp (heatRate n*(T/4))) by unfold c; ring,
      ← exp_add,← exp_natCast_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    have h : (n:ℝ) ≤ heatRate n := by unfold heatRate; push_cast; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h ht.le]

end PDEControl.Duality
