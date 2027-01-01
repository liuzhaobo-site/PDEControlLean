/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! The local-time weight of the revised proof, including its zero extension.
The variable r in profile is the signed gap t(l-t), not its fourth power:
using expNegInvGlue on r^4 alone would give the wrong exterior extension. -/
@[expose] public section
namespace PDEControl.NS.WeightedPole
noncomputable section
open Set Filter Function
open scoped Topology ContDiff

/-- Signed distance product in local time. -/
def gap (l t : ℝ) : ℝ := t * (l-t)

/-- Zero-extended r^(-n) exp(-c/r^4). -/
def profile (c : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  if 0 < r then r⁻¹ ^ n * Real.exp (-(c / r^4)) else 0

/-- The actual polynomial-pole coefficient in local time. -/
def poleWeight (c l : ℝ) (n : ℕ) (t : ℝ) : ℝ := profile c n (gap l t)

def theta (c l : ℝ) : ℝ → ℝ := poleWeight c l 0

/-- The rational logarithmic slope on the interior. Its total real-valued
formula outside the interior is only an auxiliary coefficient. -/
def logSlope (c l t : ℝ) : ℝ := 4*c*(l-2*t) * (gap l t)⁻¹ ^ 5

theorem gap_pos_iff {l t : ℝ} (hl : 0 < l) :
    0 < gap l t ↔ t ∈ Ioo 0 l := by
  constructor
  · intro h
    change 0 < t * (l-t) at h
    have ht : 0 < t := by
      by_contra hn
      have hn' : t ≤ 0 := le_of_not_gt hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn' (by linarith))) h
    have hlt : t < l := by
      by_contra hn
      have hn' : l ≤ t := le_of_not_gt hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith))) h
    exact ⟨ht,hlt⟩
  · intro ht
    exact mul_pos ht.1 (sub_pos.mpr ht.2)

theorem gap_le {l t : ℝ} (hl : 0 < l) (ht : t ∈ Ioo 0 l) : gap l t ≤ l^2 := by
  unfold gap
  rw [pow_two]
  exact mul_le_mul ht.2.le (by linarith [ht.1]) (sub_nonneg.mpr ht.2.le) hl.le

theorem poleWeight_inside {c l t : ℝ} (n : ℕ) (hl : 0 < l) (ht : t ∈ Ioo 0 l) :
    poleWeight c l n t = (gap l t)⁻¹ ^ n * Real.exp (-(c / (gap l t)^4)) :=
  ite_eq_left ((gap_pos_iff hl).2 ht)

theorem poleWeight_outside {c l t : ℝ} (n : ℕ) (hl : 0 < l) (ht : t ∉ Ioo 0 l) :
    poleWeight c l n t = 0 :=
  ite_eq_right (fun h => ht ((gap_pos_iff hl).1 h))

theorem theta_inside {c l t : ℝ} (hl : 0 < l) (ht : t ∈ Ioo 0 l) :
    theta c l t = Real.exp (-(c / (gap l t)^4)) := by
  simp [theta,poleWeight_inside 0 hl ht]

theorem theta_indicator (c : ℝ) {l : ℝ} (hl : 0 < l) :
    theta c l = (Ioo 0 l).indicator (fun t => Real.exp (-(c / (t*(l-t))^4))) := by
  funext t
  by_cases ht : t ∈ Ioo 0 l
  · rw [theta_inside hl ht,indicator_of_mem ht]; rfl
  · rw [theta,poleWeight_outside 0 hl ht,indicator_of_notMem ht]

theorem theta_pos {c l t : ℝ} (hl : 0 < l) (ht : t ∈ Ioo 0 l) : 0 < theta c l t := by
  rw [theta_inside hl ht]
  exact Real.exp_pos _

theorem theta_nonneg (c l t : ℝ) : 0 ≤ theta c l t := by
  unfold theta poleWeight profile
  split <;> positivity

theorem theta_le_one {c : ℝ} (hc : 0 ≤ c) (l t : ℝ) : theta c l t ≤ 1 := by
  unfold theta poleWeight profile
  split
  · simp only [pow_zero,one_mul]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hc (by positivity)))
  · norm_num

/-- A local factorization near the singular junction. The first factor
is the polynomial times expNegInvGlue covered by mathlib, the second
is an ordinary smooth composition near zero. -/
theorem profile_factor {c r : ℝ} (n : ℕ) (h : 0 < c-r^3) :
    profile c n r =
      (r⁻¹ ^ n * expNegInvGlue r) * expNegInvGlue (r^4 / (c-r^3)) := by
  by_cases hr : 0 < r
  · have ha : 0 < r^4 / (c-r^3) := div_pos (pow_pos hr 4) h
    have he : -r⁻¹ + -((r^4 / (c-r^3))⁻¹) = -(c / r^4) := by
      rw [inv_div]
      field_simp [hr.ne']; ring
    simp only [profile,ite_eq_left hr,expNegInvGlue,ite_eq_right (not_le.mpr hr),
      ite_eq_right (not_le.mpr ha)]
    rw [mul_assoc,← Real.exp_add,he]
  · simp [profile,hr,expNegInvGlue.zero_of_nonpos (le_of_not_gt hr)]

/-- Smoothness at positive points, negative points and the junction is
proved separately. No regularity of a reciprocal at zero is assumed. -/
theorem profile_smooth {c : ℝ} (hc : 0 < c) (n : ℕ) : ContDiff ℝ ∞ (profile c n) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hr] with y hy
    simp [profile,not_lt.mpr hy.le]
  · have hp : ContDiff ℝ ∞ (fun y : ℝ => y⁻¹ ^ n * expNegInvGlue y) := by
      simpa only [Polynomial.eval_pow,Polynomial.eval_X] using
        (expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤)
          ((Polynomial.X : Polynomial ℝ)^n))
    have hd : ContDiff ℝ ∞ (fun y : ℝ => c-y^3) := by fun_prop
    have hn : ContDiff ℝ ∞ (fun y : ℝ => y^4) := by fun_prop
    have hq : ContDiffAt ℝ ∞ (fun y : ℝ => y^4/(c-y^3)) 0 :=
      hn.contDiffAt.div hd.contDiffAt (by simpa using hc.ne')
    have he : ContDiffAt ℝ ∞ (fun y : ℝ => expNegInvGlue (y^4/(c-y^3))) 0 :=
      expNegInvGlue.contDiff.contDiffAt.comp 0 hq
    refine (hp.contDiffAt.mul he).congr_of_eventuallyEq ?_
    have hnear : {y : ℝ | 0 < c-y^3} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt continuous_const hd.continuous).mem_nhds (by simpa using hc)
    filter_upwards [hnear] with y hy
    exact profile_factor n hy
  · have hi : ContDiffAt ℝ ∞ (fun y : ℝ => y⁻¹ ^ n) r :=
      (contDiffAt_inv ℝ hr.ne').pow n
    have hpow : ContDiff ℝ ∞ (fun y : ℝ => y^4) := by fun_prop
    have hphase : ContDiffAt ℝ ∞ (fun y : ℝ => -(c/y^4)) r :=
      ((contDiffAt_const (c := c)).div hpow.contDiffAt (pow_ne_zero 4 hr.ne')).neg
    have he : ContDiffAt ℝ ∞ (fun y : ℝ => Real.exp (-(c/y^4))) r :=
      Real.contDiff_exp.contDiffAt.comp r hphase
    refine (hi.mul he).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with y hy
    simp [profile,hy]

theorem poleWeight_smooth {c : ℝ} (hc : 0 < c) (l : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (poleWeight c l n) := by
  have hg : ContDiff ℝ ∞ (gap l) := by unfold gap; fun_prop
  exact (profile_smooth hc n).comp hg

theorem theta_smooth {c : ℝ} (hc : 0 < c) (l : ℝ) : ContDiff ℝ ∞ (theta c l) :=
  poleWeight_smooth hc l 0

/-- Smooth functions vanishing on the exterior half-lines have all jets
zero on the closed exterior half-lines, including at both endpoints. -/
theorem exterior_jets {f : ℝ → ℝ} {l : ℝ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ t ∉ Ioo 0 l, f t = 0) (m : ℕ) {t : ℝ}
    (ht : t ∉ Ioo 0 l) : iteratedDeriv m f t = 0 := by
  have hcont := hf.continuous_iteratedDeriv m (by simp)
  have hclosed : IsClosed {x : ℝ | iteratedDeriv m f x = 0} :=
    isClosed_eq hcont continuous_const
  have hleft : Iio (0 : ℝ) ⊆ {x : ℝ | iteratedDeriv m f x = 0} := by
    intro x hx
    have he : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact hz y (fun h => (not_lt_of_ge hy.le) h.1)
    change iteratedDeriv m f x = 0
    rw [he.iteratedDeriv_eq m,iteratedDeriv_fun_const_zero]
  have hright : Ioi l ⊆ {x : ℝ | iteratedDeriv m f x = 0} := by
    intro x hx
    have he : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact hz y (fun h => (not_lt_of_ge hy.le) h.2)
    change iteratedDeriv m f x = 0
    rw [he.iteratedDeriv_eq m,iteratedDeriv_fun_const_zero]
  by_cases ht0 : 0 < t
  · have htl : l ≤ t := le_of_not_gt (fun h => ht ⟨ht0,h⟩)
    apply closure_minimal hright hclosed
    rw [closure_Ioi]
    exact htl
  · apply closure_minimal hleft hclosed
    rw [closure_Iio]
    exact le_of_not_gt ht0

theorem poleWeight_flat {c l : ℝ} (hc : 0 < c) (hl : 0 < l) (n m : ℕ)
    {t : ℝ} (ht : t ∉ Ioo 0 l) : iteratedDeriv m (poleWeight c l n) t = 0 :=
  exterior_jets (poleWeight_smooth hc l n) (fun _ hx => poleWeight_outside n hl hx) m ht

theorem poleWeight_endpoint_jets {c l : ℝ} (hc : 0 < c) (hl : 0 < l) (n m : ℕ) :
    iteratedDeriv m (poleWeight c l n) 0 = 0 ∧
    iteratedDeriv m (poleWeight c l n) l = 0 :=
  ⟨poleWeight_flat hc hl n m (by simp),poleWeight_flat hc hl n m (by simp)⟩

theorem poleWeight_tsupport {c l : ℝ} (hl : 0 < l) (n : ℕ) :
    tsupport (poleWeight c l n) ⊆ Icc 0 l := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  exact ht (poleWeight_outside n hl (fun hi => hn (Ioo_subset_Icc_self hi)))

theorem poleWeight_compact {c l : ℝ} (hl : 0 < l) (n : ℕ) :
    HasCompactSupport (poleWeight c l n) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (poleWeight_tsupport hl n)

/-- Addition of exponential rates is exact, also at the endpoints. -/
theorem poleWeight_add (c a l : ℝ) (n : ℕ) (t : ℝ) :
    poleWeight (c+a) l n t = theta c l t * poleWeight a l n t := by
  unfold theta poleWeight profile
  by_cases h : 0 < gap l t
  · simp only [ite_eq_left h,pow_zero,one_mul,add_div,neg_add,Real.exp_add]
    ring
  · simp [h]

theorem theta_add (c a l t : ℝ) : theta (c+a) l t = theta c l t * theta a l t :=
  poleWeight_add c a l 0 t

/-- Real powers in the dyadic bootstrap are literal real powers, not
integer-rounded powers. Positivity of q matters outside the interval. -/
theorem theta_rpow (c l : ℝ) {q : ℝ} (hq : 0 < q) (t : ℝ) :
    theta (q*c) l t = theta c l t ^ q := by
  unfold theta poleWeight profile
  by_cases h : 0 < gap l t
  · simp only [ite_eq_left h,pow_zero,one_mul,← Real.exp_mul]
    congr 1
    ring
  · simp [h,Real.zero_rpow hq.ne']

/-- The full positive real-power family used in the regularity bootstrap. -/
theorem theta_rpow_smooth {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (l : ℝ) :
    ContDiff ℝ ∞ (fun t => theta c l t ^ q) := by
  have he : (fun t => theta c l t ^ q) = theta (q*c) l :=
    funext fun t => (theta_rpow c l hq t).symm
  rw [he]
  exact theta_smooth (mul_pos hq hc) l

theorem theta_rpow_flat {c l q : ℝ} (hc : 0 < c) (hl : 0 < l) (hq : 0 < q)
    (m : ℕ) {t : ℝ} (ht : t ∉ Ioo 0 l) :
    iteratedDeriv m (fun r => theta c l r ^ q) t = 0 := by
  have he : (fun r => theta c l r ^ q) = theta (q*c) l :=
    funext fun r => (theta_rpow c l hq r).symm
  rw [he]
  exact poleWeight_flat (mul_pos hq hc) hl 0 m ht

end
end PDEControl.NS.WeightedPole
