/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace PDEControl.NS.Moment

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

set_option maxHeartbeats 1000000

-- ============================================================

-- ============================================================

theorem real_weight_integrable
    (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun s : ℝ => Real.exp (-(a * s)) * s ^ n)
      (Ioi (0 : ℝ)) := by

  have hbase :
      IntegrableOn
        (fun s : ℝ => Real.exp (-s) * s ^ n)
        (Ioi (0 : ℝ)) := by
    have h := Real.GammaIntegral_convergent
      (s := (n : ℝ) + 1) (by positivity)
    simpa only [add_sub_cancel_right, Real.rpow_natCast]
      using h

  have hscaled :
      IntegrableOn
        (fun s : ℝ => Real.exp (-(a * s)) * (a * s) ^ n)
        (Ioi (0 : ℝ)) := by
    apply (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ => Real.exp (-x) * x ^ n)
      0 ha).2
    simpa only [mul_zero] using hbase

  apply (hscaled.const_mul ((a ^ n)⁻¹)).congr
  filter_upwards with s

  change
    (a ^ n)⁻¹ * (Real.exp (-(a * s)) * (a * s) ^ n) =
      Real.exp (-(a * s)) * s ^ n

  rw [mul_pow]

  calc
    _ = ((a ^ n)⁻¹ * a ^ n) *
          (Real.exp (-(a * s)) * s ^ n) := by ring
    _ = _ := by
      rw [inv_mul_cancel₀ (pow_ne_zero n ha.ne'), one_mul]

-- ============================================================

-- ============================================================

def laplaceMoment (n : ℕ) (z : ℂ) (s : ℝ) : ℂ :=
  (s : ℂ) ^ n * Complex.exp (-(s : ℂ) * z)

theorem laplaceMoment_norm
    (n : ℕ) (z : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖laplaceMoment n z s‖ =
      Real.exp (-(z.re * s)) * s ^ n := by

  have hre : (-(s : ℂ) * z).re = -(z.re * s) := by
    simp only [Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, zero_mul, sub_zero]
    ring

  unfold laplaceMoment

  rw [Complex.norm_mul, Complex.norm_pow,
    Complex.norm_of_nonneg hs, Complex.norm_exp, hre]

  exact mul_comm _ _

theorem laplaceMoment_integrable
    (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (laplaceMoment n z) (Ioi (0 : ℝ)) := by

  have hcont : Continuous (laplaceMoment n z) := by
    unfold laplaceMoment
    fun_prop

  refine (integrable_norm_iff
    hcont.aestronglyMeasurable).mp ?_

  refine (real_weight_integrable n hz).congr_fun
    ?_ measurableSet_Ioi

  intro s hs

  exact (laplaceMoment_norm n z
    (mem_Ioi.mp hs).le).symm

theorem integrableOn_complex_laplace_moment
    (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn
      (fun s : ℝ =>
        (s : ℂ) ^ n * Complex.exp (-(s : ℂ) * z))
      (Ioi (0 : ℝ)) volume :=
  laplaceMoment_integrable n hz

-- ============================================================

-- ============================================================

theorem laplaceMoment_succ_hasDerivAt
    (n : ℕ) (z : ℂ) (s : ℝ) :
    HasDerivAt (laplaceMoment (n + 1) z)
      (((n : ℂ) + 1) * laplaceMoment n z s -
        z * laplaceMoment (n + 1) z s) s := by

  have hp :
      HasDerivAt
        (fun w : ℂ => w ^ (n + 1))
        (((n : ℂ) + 1) * (s : ℂ) ^ n)
        (s : ℂ) := by
    simpa [Nat.cast_succ] using
      ((hasDerivAt_id (s : ℂ)).fun_pow (n + 1))

  have hlin :
      HasDerivAt
        (fun w : ℂ => -w * z)
        (-z) (s : ℂ) := by
    simpa using
      ((hasDerivAt_id (s : ℂ)).neg.mul_const z)

  have he :
      HasDerivAt
        (fun w : ℂ => Complex.exp (-w * z))
        (Complex.exp (-(s : ℂ) * z) * (-z))
        (s : ℂ) :=
    (Complex.hasDerivAt_exp _).comp _ hlin

  unfold laplaceMoment
  convert (hp.mul he).comp_ofReal using 1
  ring

@[simp]
theorem laplaceMoment_succ_zero
    (n : ℕ) (z : ℂ) :
    laplaceMoment (n + 1) z 0 = 0 := by
  simp [laplaceMoment, pow_succ]

-- ============================================================

-- ============================================================

theorem laplaceMoment_succ_tendsto_zero
    (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (laplaceMoment (n + 1) z)
      atTop (𝓝 0) := by

  have h₁ := (laplaceMoment_integrable n hz).const_mul
    ((n : ℂ) + 1)

  have h₂ := (laplaceMoment_integrable (n + 1) hz).const_mul z

  exact tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (a := (0 : ℝ))
    (fun s _ => laplaceMoment_succ_hasDerivAt n z s)
    (h₁.sub h₂)
    (laplaceMoment_integrable (n + 1) hz)

theorem laplaceMoment_recurrence
    (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    z * (∫ s : ℝ in Ioi 0, laplaceMoment (n + 1) z s) =
      ((n : ℂ) + 1) *
        (∫ s : ℝ in Ioi 0, laplaceMoment n z s) := by

  have h₁ :
      IntegrableOn
        (fun s => ((n : ℂ) + 1) * laplaceMoment n z s)
        (Ioi (0 : ℝ)) :=
    (laplaceMoment_integrable n hz).const_mul _

  have h₂ :
      IntegrableOn
        (fun s => z * laplaceMoment (n + 1) z s)
        (Ioi (0 : ℝ)) :=
    (laplaceMoment_integrable (n + 1) hz).const_mul _

  have hFTC :=
    integral_Ioi_of_hasDerivAt_of_tendsto'
      (a := (0 : ℝ))
      (fun s _ => laplaceMoment_succ_hasDerivAt n z s)
      (h₁.sub h₂)
      (laplaceMoment_succ_tendsto_zero n hz)

  have he :
      (∫ s : ℝ in Ioi 0,
        ((n : ℂ) + 1) * laplaceMoment n z s -
          z * laplaceMoment (n + 1) z s) = 0 := by
    simpa only [laplaceMoment_succ_zero, sub_zero] using hFTC

  rw [integral_sub h₁ h₂] at he
  simp only [integral_const_mul] at he

  exact (sub_eq_zero.mp he).symm

-- ============================================================

-- ============================================================

theorem integral_laplaceMoment
    (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∫ s : ℝ in Ioi 0, laplaceMoment n z s) =
      (n.factorial : ℂ) / z ^ (n + 1) := by

  have hz0 : z ≠ 0 := by
    intro h
    subst z
    simp at hz

  induction n with
  | zero =>
    have hneg : (-z).re < 0 := by
      simpa only [Complex.neg_re, neg_lt_zero] using hz

    have h := integral_exp_mul_complex_Ioi
      (a := -z) hneg 0

    simpa [laplaceMoment, neg_mul, mul_comm] using h

  | succ n ih =>
    have hrec := laplaceMoment_recurrence n hz

    calc
      (∫ s : ℝ in Ioi 0, laplaceMoment (n + 1) z s) =
          (((n : ℂ) + 1) *
            (∫ s : ℝ in Ioi 0, laplaceMoment n z s)) / z := by
        apply (eq_div_iff hz0).2
        rw [mul_comm]
        exact hrec

      _ = _ := by
        rw [ih, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_succ, pow_succ z (n + 1)]
        field_simp [hz0, pow_ne_zero (n + 1) hz0]

theorem integral_complex_laplace_moment
    (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∫ s : ℝ in Ioi (0 : ℝ),
      (s : ℂ) ^ n * Complex.exp (-(s : ℂ) * z) ∂volume) =
        (n.factorial : ℂ) / z ^ (n + 1) :=
  integral_laplaceMoment n hz

theorem complex_laplace_moment
    (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn
      (fun s : ℝ =>
        (s : ℂ) ^ n * Complex.exp (-(s : ℂ) * z))
      (Ioi (0 : ℝ)) ∧
    (∫ s : ℝ in Ioi (0 : ℝ),
      (s : ℂ) ^ n * Complex.exp (-(s : ℂ) * z)) =
        (n.factorial : ℂ) / z ^ (n + 1) :=
  ⟨integrableOn_complex_laplace_moment n hz,
    integral_complex_laplace_moment n hz⟩

-- ============================================================

-- ============================================================

theorem exp_absorb
    (s : ℝ) (z y : ℂ) :
    Complex.exp (-(s : ℂ) * z) *
      Complex.exp ((s : ℂ) * y) =
        Complex.exp (-(s : ℂ) * (z - y)) := by
  rw [← Complex.exp_add]
  congr 1
  ring

theorem laplaceMoment_shift
    (n : ℕ) (s : ℝ) (z y : ℂ) :
    laplaceMoment n z s * Complex.exp ((s : ℂ) * y) =
      laplaceMoment n (z - y) s := by
  unfold laplaceMoment
  rw [mul_assoc, exp_absorb]

theorem complex_laplace_moment_shifted
    (n : ℕ) (z y : ℂ) (h : y.re < z.re) :
    IntegrableOn
      (fun s : ℝ =>
        laplaceMoment n z s * Complex.exp ((s : ℂ) * y))
      (Ioi (0 : ℝ)) ∧
    (∫ s : ℝ in Ioi (0 : ℝ),
      laplaceMoment n z s * Complex.exp ((s : ℂ) * y)) =
        (n.factorial : ℂ) / (z - y) ^ (n + 1) := by

  have hpos : 0 < (z - y).re := by
    rw [Complex.sub_re]
    exact sub_pos.mpr h

  simp_rw [laplaceMoment_shift]

  exact ⟨laplaceMoment_integrable n hpos,
    integral_laplaceMoment n hpos⟩

-- ============================================================

-- ============================================================

theorem real_shifted_laplace_moment
    (n : ℕ) (z : ℂ) (y : ℝ) (h : y < z.re) :
    IntegrableOn
      (fun s : ℝ =>
        (s : ℂ) ^ n * Complex.exp (-(s : ℂ) * z) *
          Complex.exp ((s : ℂ) * (y : ℂ)))
      (Ioi (0 : ℝ)) ∧
    (∫ s : ℝ in Ioi (0 : ℝ),
      (s : ℂ) ^ n * Complex.exp (-(s : ℂ) * z) *
        Complex.exp ((s : ℂ) * (y : ℂ))) =
          (n.factorial : ℂ) / (z - (y : ℂ)) ^ (n + 1) := by

  have h' : (y : ℂ).re < z.re := by
    simpa only [Complex.ofReal_re] using h

  exact complex_laplace_moment_shifted n z (y : ℂ) h'

theorem cauchy_kernel_laplace
    (z : ℂ) (y : ℝ) (h : y < z.re) :
    IntegrableOn
      (fun s : ℝ =>
        Complex.exp (-(s : ℂ) * z) *
          Complex.exp ((s : ℂ) * (y : ℂ)))
      (Ioi (0 : ℝ)) ∧
    (∫ s : ℝ in Ioi (0 : ℝ),
      Complex.exp (-(s : ℂ) * z) *
        Complex.exp ((s : ℂ) * (y : ℂ))) =
          1 / (z - (y : ℂ)) := by

  simpa using real_shifted_laplace_moment 0 z y h

end

end PDEControl.NS.Moment
