/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.NS.WeightedPole

/-! Quantitative absorption of arbitrary integer poles, and the actual
logarithmic and ordinary time derivatives of the Carleman weight. -/
@[expose] public section
namespace PDEControl.NS.WeightedPole
noncomputable section
open Set Filter
open scoped Topology ContDiff

/-- One explicit (not optimized) bound, uniform in the time variable. -/
def poleConstant (a l : ℝ) (n : ℕ) : ℝ := (n.factorial : ℝ) * (l^6/a)^n

theorem poleConstant_nonneg {a : ℝ} (ha : 0 < a) (l : ℝ) (n : ℕ) :
    0 ≤ poleConstant a l n := by unfold poleConstant; positivity

/-- The scalar estimate follows from one term of the exponential series. -/
theorem scalar_pole_bound {a r l : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hrl : r ≤ l^2) (n : ℕ) :
    r⁻¹ ^ n * Real.exp (-(a/r^4)) ≤ poleConstant a l n := by
  let x : ℝ := a/r^4
  have hx : 0 < x := div_pos ha (pow_pos hr 4)
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hp := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp x hx.le n)
  have he : x^n * Real.exp (-x) ≤ (n.factorial : ℝ) := by
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).2 (by simpa [mul_comm] using hp)
  have h3 : r^3 ≤ l^6 := calc
    r^3 ≤ (l^2)^3 := pow_le_pow_left₀ hr.le hrl 3
    _ = l^6 := by ring
  have hinv : r⁻¹ = x*(r^3/a) := by
    dsimp [x]
    field_simp [hr.ne',ha.ne']
  calc
    r⁻¹ ^ n * Real.exp (-(a/r^4)) =
        (x^n * Real.exp (-x)) * (r^3/a)^n := by
      change r⁻¹ ^ n * Real.exp (-x) = _
      rw [hinv,mul_pow]
      ring
    _ ≤ (n.factorial : ℝ) * (r^3/a)^n :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ poleConstant a l n := by
      unfold poleConstant
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h3 ha.le) n) hf.le

theorem poleWeight_abs_le {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (n : ℕ) (t : ℝ) :
    |poleWeight a l n t| ≤ poleConstant a l n := by
  by_cases ht : t ∈ Ioo 0 l
  · have hg := (gap_pos_iff hl).2 ht
    rw [poleWeight_inside n hl ht,abs_of_nonneg (by positivity)]
    exact scalar_pole_bound ha hg (gap_le hl ht) n
  · rw [poleWeight_outside n hl ht,abs_zero]
    exact poleConstant_nonneg ha l n

theorem poleWeight_absorb {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (c : ℝ) (n : ℕ) (t : ℝ) :
    |poleWeight (c+a) l n t| ≤ poleConstant a l n * theta c l t := by
  rw [poleWeight_add,abs_mul,abs_of_nonneg (theta_nonneg c l t),mul_comm (poleConstant a l n)]
  exact mul_le_mul_of_nonneg_left (poleWeight_abs_le ha hl n t) (theta_nonneg c l t)

/-- Literal gap powers times a smooth weight agree globally with the
zero-extended profile; in particular the formula is valid at the ends. -/
theorem poleWeight_eq_inv_pow (c : ℝ) {l : ℝ} (hl : 0 < l) (n : ℕ) (t : ℝ) :
    poleWeight c l n t = (gap l t)⁻¹ ^ n * theta c l t := by
  by_cases ht : t ∈ Ioo 0 l
  · rw [poleWeight_inside n hl ht,theta_inside hl ht]
  · rw [theta,poleWeight_outside n hl ht,poleWeight_outside 0 hl ht,mul_zero]

theorem inv_pow_theta_absorb {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (c : ℝ) (n : ℕ) (t : ℝ) :
    |(gap l t)⁻¹ ^ n * theta (c+a) l t| ≤ poleConstant a l n * theta c l t := by
  rw [← poleWeight_eq_inv_pow (c+a) hl n t]
  exact poleWeight_absorb ha hl c n t

theorem gap_hasDerivAt (l t : ℝ) : HasDerivAt (gap l) (l-2*t) t := by
  have h := (hasDerivAt_id' t).mul ((hasDerivAt_const t l).sub (hasDerivAt_id' t))
  convert h using 1
  · ext r; simp [gap]
  · simp; ring

/-- Derivative of the actual exponent, on the open time interval. -/
theorem phase_hasDerivAt (c : ℝ) {l t : ℝ} (hl : 0 < l) (ht : t ∈ Ioo 0 l) :
    HasDerivAt (fun r : ℝ => -(c/(gap l r)^4)) (logSlope c l t) t := by
  have hg := (gap_pos_iff hl).2 ht
  have h := ((hasDerivAt_const t c).div ((gap_hasDerivAt l t).pow 4)
    (pow_ne_zero 4 hg.ne')).neg
  convert h using 1
  simp [logSlope]
  field_simp [hg.ne']

/-- The notation b_theta in the paper is a genuine derivative on Ioo. -/
theorem log_theta_hasDerivAt (c : ℝ) {l t : ℝ} (hl : 0 < l) (ht : t ∈ Ioo 0 l) :
    HasDerivAt (fun r : ℝ => Real.log (theta c l r)) (logSlope c l t) t := by
  refine (phase_hasDerivAt c hl ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  rw [theta_inside hl hr,Real.log_exp]

theorem log_theta_deriv (c : ℝ) {l t : ℝ} (hl : 0 < l) (ht : t ∈ Ioo 0 l) :
    deriv (fun r => Real.log (theta c l r)) t = logSlope c l t :=
  (log_theta_hasDerivAt c hl ht).deriv

theorem theta_hasDerivAt_inside (c : ℝ) {l t : ℝ} (hl : 0 < l) (ht : t ∈ Ioo 0 l) :
    HasDerivAt (theta c l) (theta c l t * logSlope c l t) t := by
  rw [theta_inside hl ht]
  refine (phase_hasDerivAt c hl ht).exp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  exact theta_inside hl hr

/-- The global derivative formula uses genuine smooth flatness outside
Ioo, not a derivative of log at a zero of theta. -/
theorem theta_deriv_eq {c l : ℝ} (hc : 0 < c) (hl : 0 < l) (t : ℝ) :
    deriv (theta c l) t = theta c l t * logSlope c l t := by
  by_cases ht : t ∈ Ioo 0 l
  · exact (theta_hasDerivAt_inside c hl ht).deriv
  · have h := poleWeight_flat hc hl 0 1 ht
    rw [iteratedDeriv_one] at h
    change deriv (poleWeight c l 0) t = poleWeight c l 0 t * logSlope c l t
    rw [h,poleWeight_outside 0 hl ht,zero_mul]

theorem theta_hasDerivAt {c l : ℝ} (hc : 0 < c) (hl : 0 < l) (t : ℝ) :
    HasDerivAt (theta c l) (theta c l t * logSlope c l t) t := by
  rw [← theta_deriv_eq hc hl t]
  exact ((theta_smooth hc l).differentiable (by simp) t).hasDerivAt

/-- Interior derivative of the reciprocal, never asserted at an endpoint. -/
theorem theta_inv_hasDerivAt_inside (c : ℝ) {l t : ℝ} (hl : 0 < l)
    (ht : t ∈ Ioo 0 l) :
    HasDerivAt (fun r => (theta c l r)⁻¹)
      (-logSlope c l t * (theta c l t)⁻¹) t := by
  have hn := (theta_pos (c := c) hl ht).ne'
  have h := (theta_hasDerivAt_inside c hl ht).inv hn
  convert h using 1
  field_simp [hn]

/-- Differentiation of the literal reciprocal powers appearing in the
transposed equations. No inverse multiplier is asserted on all of L². -/
theorem theta_inv_pow_hasDerivAt_inside (c : ℝ) {l t : ℝ} (hl : 0 < l)
    (ht : t ∈ Ioo 0 l) (n : ℕ) :
    HasDerivAt (fun r => (theta c l r)⁻¹ ^ n)
      (-(n : ℝ)*logSlope c l t * (theta c l t)⁻¹ ^ n) t := by
  induction n with
  | zero => simpa using (hasDerivAt_const t (1 : ℝ))
  | succ n ih =>
      have h := ih.mul (theta_inv_hasDerivAt_inside c hl ht)
      convert h using 1
      · funext r; exact pow_succ _ _
      · simp [pow_succ]; ring

/-- Product with the singular log slope.  The left factor can have any
strictly positive exponent rate a, independent of c. -/
theorem theta_logSlope_eq (a c : ℝ) {l : ℝ} (hl : 0 < l) (t : ℝ) :
    theta a l t * logSlope c l t = (4*c*(l-2*t)) * poleWeight a l 5 t := by
  rw [poleWeight_eq_inv_pow a hl 5 t,logSlope]
  ring

theorem theta_logSlope_smooth {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (c : ℝ) :
    ContDiff ℝ ∞ (fun t => theta a l t * logSlope c l t) := by
  have he : (fun t => theta a l t * logSlope c l t) =
      fun t => (4*c*(l-2*t))*poleWeight a l 5 t := funext (theta_logSlope_eq a c hl)
  rw [he]
  have hp : ContDiff ℝ ∞ (fun t : ℝ => 4*c*(l-2*t)) := by fun_prop
  exact hp.mul (poleWeight_smooth ha l 5)

theorem theta_logSlope_flat {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (c : ℝ) (n : ℕ)
    {t : ℝ} (ht : t ∉ Ioo 0 l) :
    iteratedDeriv n (fun r => theta a l r * logSlope c l r) t = 0 := by
  apply exterior_jets (theta_logSlope_smooth ha hl c) _ n ht
  intro r hr
  rw [theta_logSlope_eq a c hl r,poleWeight_outside 5 hl hr,mul_zero]

/-- Explicit L-infinity multiplier constant for a logarithmic pole. -/
def slopeConstant (a c l : ℝ) : ℝ := 4 * |c| * l * poleConstant a l 5

theorem slopeConstant_nonneg {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (c : ℝ) :
    0 ≤ slopeConstant a c l := by
  unfold slopeConstant
  exact mul_nonneg (by positivity) (poleConstant_nonneg ha l 5)

theorem theta_logSlope_bound {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (c t : ℝ) :
    |theta a l t * logSlope c l t| ≤ slopeConstant a c l := by
  by_cases ht : t ∈ Ioo 0 l
  · have hlin : |l-2*t| ≤ l := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
    rw [theta_logSlope_eq a c hl t,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    unfold slopeConstant
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlin (by positivity))
      (poleWeight_abs_le ha hl 5 t) (abs_nonneg _) (by positivity)
  · rw [theta_logSlope_eq a c hl t,poleWeight_outside 5 hl ht,mul_zero,abs_zero]
    exact slopeConstant_nonneg ha hl c

theorem theta_deriv_absorb {a c l : ℝ} (ha : 0 < a) (hc : 0 < c) (hl : 0 < l) (t : ℝ) :
    |deriv (theta (c+a) l) t| ≤ slopeConstant a (c+a) l * theta c l t := by
  rw [theta_deriv_eq (add_pos hc ha) hl t,theta_add, mul_assoc,abs_mul,
    abs_of_nonneg (theta_nonneg c l t),mul_comm (slopeConstant a (c+a) l)]
  exact mul_le_mul_of_nonneg_left (theta_logSlope_bound ha hl (c+a) t) (theta_nonneg c l t)

/-- The same result covers real positive powers in the bootstrap. -/
theorem rpow_logSlope_smooth {c l q : ℝ} (hc : 0 < c) (hl : 0 < l) (hq : 0 < q) :
    ContDiff ℝ ∞ (fun t => theta c l t ^ q * logSlope c l t) := by
  simp only [← theta_rpow c l hq]
  exact theta_logSlope_smooth (mul_pos hq hc) hl c

theorem rpow_logSlope_flat {c l q : ℝ} (hc : 0 < c) (hl : 0 < l) (hq : 0 < q)
    (n : ℕ) {t : ℝ} (ht : t ∉ Ioo 0 l) :
    iteratedDeriv n (fun r => theta c l r ^ q * logSlope c l r) t = 0 := by
  simp only [← theta_rpow c l hq]
  exact theta_logSlope_flat (mul_pos hq hc) hl c n ht

end
end PDEControl.NS.WeightedPole
