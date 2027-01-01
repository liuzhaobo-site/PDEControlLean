/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace PDEControl.NS.SupportLaplace

noncomputable section

abbrev positiveMeasure : Measure ℝ :=
  volume.restrict (Set.Ioi (0 : ℝ))

private theorem ae_positive :
    ∀ᵐ s : ℝ ∂positiveMeasure, 0 < s :=
  ae_restrict_mem measurableSet_Ioi

theorem polynomialExp_integrable
    (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Integrable
      (fun s : ℝ => (1 + s)^n * Real.exp (-a * s))
      positiveMeasure := by
  let b : ℝ := a / 2
  let K : ℝ :=
    ((n.factorial : ℝ) / b^n) * Real.exp b
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hf : 0 < (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos n
  have hi :
      Integrable (fun s : ℝ => Real.exp (-b * s))
        positiveMeasure := by
    exact integrableOn_exp_mul_Ioi (a := -b) (by linarith) 0
  have hK :
      Integrable (fun s : ℝ => K * Real.exp (-b * s))
        positiveMeasure :=
    hi.const_mul K
  refine hK.mono' ?_ ?_
  · exact
      (show Continuous
        (fun s : ℝ => (1 + s)^n * Real.exp (-a * s))
        by fun_prop).aestronglyMeasurable
  · filter_upwards [ae_positive] with s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have hp :=
      Real.pow_div_factorial_le_exp
        (b * (1 + s)) (by positivity) n
    have hp' := (div_le_iff₀ hf).mp hp
    rw [mul_pow] at hp'
    have hp'' :
        (1 + s)^n ≤
          Real.exp (b * (1 + s)) *
            (n.factorial : ℝ) / b^n := by
      apply (le_div_iff₀ (pow_pos hb n)).2
      simpa only [mul_comm (b^n) ((1 + s)^n)] using hp'
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      (1 + s)^n * Real.exp (-a * s) ≤
          (Real.exp (b * (1 + s)) *
            (n.factorial : ℝ) / b^n) *
              Real.exp (-a * s) :=
        mul_le_mul_of_nonneg_right hp'' (Real.exp_nonneg _)
      _ = ((n.factorial : ℝ) / b^n) *
          (Real.exp (b * (1 + s)) *
            Real.exp (-a * s)) := by ring
      _ = K * Real.exp (-b * s) := by
        have he : b * (1 + s) + -a * s = b + -b * s := by
          dsimp [b]
          ring
        rw [← Real.exp_add, he, Real.exp_add]
        dsimp [K]
        ring

def majorant (C a : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  C * (1 + s)^(m + 1) * Real.exp (-a * s)

theorem majorant_integrable
    (C a : ℝ) (m : ℕ) (ha : 0 < a) :
    Integrable (majorant C a m) positiveMeasure := by
  unfold majorant
  simpa only [mul_assoc] using
    (polynomialExp_integrable a ha (m + 1)).const_mul C

def kernel (f : ℝ → ℂ) (z : ℂ) (s : ℝ) : ℂ :=
  Complex.exp (-(s : ℂ) * z) * f s

def kernelDeriv (f : ℝ → ℂ) (z : ℂ) (s : ℝ) : ℂ :=
  -(s : ℂ) * kernel f z s

def laplace (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in Set.Ioi (0 : ℝ), kernel f z s

theorem kernel_hasDerivAt
    (f : ℝ → ℂ) (s : ℝ) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ => kernel f w s)
      (kernelDeriv f z s) z := by
  have hd :
      HasDerivAt (fun w : ℂ => -(s : ℂ) * w)
        (-(s : ℂ)) z := by
    simpa using (hasDerivAt_id z).const_mul (-(s : ℂ))
  simpa [kernel, kernelDeriv, mul_assoc, mul_left_comm, mul_comm]
    using hd.cexp.mul_const (f s)

theorem kernel_continuous
    (f : ℝ → ℂ) (hf : Continuous f) (z : ℂ) :
    Continuous (kernel f z) := by
  unfold kernel
  exact
    (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.neg.mul continuous_const)).mul hf

theorem kernelDeriv_continuous
    (f : ℝ → ℂ) (hf : Continuous f) (z : ℂ) :
    Continuous (kernelDeriv f z) := by
  unfold kernelDeriv
  exact Complex.continuous_ofReal.neg.mul (kernel_continuous f hf z)

theorem kernel_norm
    (f : ℝ → ℂ) (z : ℂ) (s : ℝ) :
    ‖kernel f z s‖ =
      Real.exp (-s * z.re) * ‖f s‖ := by
  rw [kernel, norm_mul, Complex.norm_exp]
  simp [Complex.mul_re]

theorem kernelDeriv_norm
    (f : ℝ → ℂ) (z : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖kernelDeriv f z s‖ = s * ‖kernel f z s‖ := by
  rw [kernelDeriv, norm_mul, norm_neg, Complex.norm_of_nonneg hs]

theorem kernel_bounds
    (f : ℝ → ℂ) {C h a : ℝ} {m : ℕ}
    (hC : 0 ≤ C)
    (hg : ∀ s : ℝ, 0 ≤ s →
      ‖f s‖ ≤ C * (1 + s)^m * Real.exp (h * s))
    {z : ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hz : h + a ≤ z.re) :
    ‖kernel f z s‖ ≤ majorant C a m s ∧
    ‖kernelDeriv f z s‖ ≤ majorant C a m s := by
  have he :
      Real.exp (-s * z.re) * Real.exp (h * s) ≤
        Real.exp (-a * s) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hz hs]
  have hk :
      ‖kernel f z s‖ ≤
        C * (1 + s)^m * Real.exp (-a * s) := by
    rw [kernel_norm]
    calc
      _ ≤ Real.exp (-s * z.re) *
          (C * (1 + s)^m * Real.exp (h * s)) :=
        mul_le_mul_of_nonneg_left (hg s hs) (Real.exp_nonneg _)
      _ = (C * (1 + s)^m) *
          (Real.exp (-s * z.re) * Real.exp (h * s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hn :
      0 ≤ C * (1 + s)^m * Real.exp (-a * s) := by positivity
  have hm :
      (1 + s) * (C * (1 + s)^m * Real.exp (-a * s)) =
        majorant C a m s := by
    unfold majorant
    rw [pow_succ]
    ring
  constructor
  · calc
      ‖kernel f z s‖ ≤ _ := hk
      _ ≤ (1 + s) *
          (C * (1 + s)^m * Real.exp (-a * s)) := by
        nlinarith [mul_nonneg hs hn]
      _ = _ := hm
  · rw [kernelDeriv_norm f z hs]
    calc
      s * ‖kernel f z s‖ ≤
          s * (C * (1 + s)^m * Real.exp (-a * s)) :=
        mul_le_mul_of_nonneg_left hk hs
      _ ≤ (1 + s) *
          (C * (1 + s)^m * Real.exp (-a * s)) :=
        mul_le_mul_of_nonneg_right (by linarith) hn
      _ = _ := hm

theorem laplace_differentiation
    (f : ℝ → ℂ) (hf : Continuous f)
    (C h : ℝ) (m : ℕ)
    (hg : ∀ s : ℝ, 0 ≤ s →
      ‖f s‖ ≤ C * (1 + s)^m * Real.exp (h * s))
    (z : ℂ) (hz : h < z.re) :
    IntegrableOn (kernel f z) (Set.Ioi (0 : ℝ)) ∧
    IntegrableOn (kernelDeriv f z) (Set.Ioi (0 : ℝ)) ∧
    HasDerivAt (laplace f)
      (∫ s in Set.Ioi (0 : ℝ), kernelDeriv f z s) z := by
  have hC : 0 ≤ C := by
    have h0 : ‖f 0‖ ≤ C := by
      simpa using hg 0 (le_refl 0)
    exact (norm_nonneg _).trans h0

  let a : ℝ := (z.re - h) / 2
  have ha : 0 < a := by
    dsimp [a]
    linarith

  let U : Set ℂ := {w | h + a < w.re}
  have hU : IsOpen U :=
    isOpen_lt continuous_const Complex.continuous_re
  have hzU : z ∈ U := by
    change h + a < z.re
    dsimp [a]
    linarith
  have hUn : U ∈ 𝓝 z := hU.mem_nhds hzU

  have hmaj :
      Integrable (majorant C a m) positiveMeasure :=
    majorant_integrable C a m ha

  have hmeas :
      ∀ᶠ w : ℂ in 𝓝 z,
        AEStronglyMeasurable (kernel f w) positiveMeasure :=
    Filter.Eventually.of_forall fun w =>
      (kernel_continuous f hf w).aestronglyMeasurable

  have hint :
      Integrable (kernel f z) positiveMeasure := by
    refine hmaj.mono'
      (kernel_continuous f hf z).aestronglyMeasurable ?_
    filter_upwards [ae_positive] with s hs
    exact
      (kernel_bounds f hC hg
        (a := a) (z := z) (le_of_lt hs)
        (le_of_lt (show h + a < z.re from hzU))).1

  have hdmeas :
      AEStronglyMeasurable (kernelDeriv f z) positiveMeasure :=
    (kernelDeriv_continuous f hf z).aestronglyMeasurable

  have hbound :
      ∀ᵐ s : ℝ ∂positiveMeasure,
        ∀ w ∈ U, ‖kernelDeriv f w s‖ ≤ majorant C a m s := by
    filter_upwards [ae_positive] with s hs
    intro w hw
    exact
      (kernel_bounds f hC hg
        (a := a) (z := w) (le_of_lt hs)
        (le_of_lt (show h + a < w.re from hw))).2

  have hdiff :
      ∀ᵐ s : ℝ ∂positiveMeasure,
        ∀ w ∈ U,
          HasDerivAt (fun u : ℂ => kernel f u s)
            (kernelDeriv f w s) w :=
    Filter.Eventually.of_forall fun s w _ =>
      kernel_hasDerivAt f s w

  have hd :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := positiveMeasure)
      (F := kernel f)
      (F' := kernelDeriv f)
      (bound := majorant C a m)
      hUn hmeas hint hdmeas hbound hmaj hdiff

  exact ⟨hint, hd.1, hd.2⟩

theorem laplace_hasDerivAt
    (f : ℝ → ℂ) (hf : Continuous f)
    (C h : ℝ) (m : ℕ)
    (hg : ∀ s : ℝ, 0 ≤ s →
      ‖f s‖ ≤ C * (1 + s)^m * Real.exp (h * s))
    (z : ℂ) (hz : h < z.re) :
    HasDerivAt
      (fun w : ℂ =>
        ∫ s in Set.Ioi (0 : ℝ),
          Complex.exp (-(s : ℂ) * w) * f s)
      (∫ s in Set.Ioi (0 : ℝ),
        -(s : ℂ) * (Complex.exp (-(s : ℂ) * z) * f s)) z := by
  exact (laplace_differentiation f hf C h m hg z hz).2.2

theorem laplace_analytic
    (f : ℝ → ℂ) (hf : Continuous f)
    (C h : ℝ) (m : ℕ)
    (hg : ∀ s : ℝ, 0 ≤ s →
      ‖f s‖ ≤ C * (1 + s)^m * Real.exp (h * s)) :
    AnalyticOnNhd ℂ (laplace f) {z : ℂ | h < z.re} := by
  have hopen : IsOpen {z : ℂ | h < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hd :
      DifferentiableOn ℂ (laplace f) {z : ℂ | h < z.re} := by
    intro z hz
    exact
      (laplace_differentiation f hf C h m hg z hz).2.2
        |>.differentiableAt
        |>.differentiableWithinAt
  exact hd.analyticOnNhd hopen

section Tilt

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def tiltConstant (C h : ℝ) (m : ℕ) (ζ : E) : ℝ :=
  C * (1 + ‖ζ‖)^m * Real.exp (h * ‖ζ‖)

theorem tilted_growth
    (L : E → ℂ) (C h : ℝ) (m : ℕ)
    (hC : 0 ≤ C) (hh : 0 ≤ h)
    (hg : ∀ v : E,
      ‖L v‖ ≤ C * (1 + ‖v‖)^m * Real.exp (h * ‖v‖))
    (θ ζ : E) (hθ : ‖θ‖ = 1)
    (s : ℝ) (hs : 0 ≤ s) :
    ‖L (s • θ + ζ)‖ ≤
      tiltConstant C h m ζ * (1 + s)^m * Real.exp (h * s) := by
  have hn : ‖s • θ + ζ‖ ≤ s + ‖ζ‖ := by
    calc
      _ ≤ ‖s • θ‖ + ‖ζ‖ := norm_add_le _ _
      _ = _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs,
          hθ, mul_one]
  have hp :
      (1 + ‖s • θ + ζ‖)^m ≤
        ((1 + ‖ζ‖) * (1 + s))^m := by
    apply pow_le_pow_left₀ (by positivity) _ m
    nlinarith [mul_nonneg hs (norm_nonneg ζ)]
  have he :
      Real.exp (h * ‖s • θ + ζ‖) ≤
        Real.exp (h * (s + ‖ζ‖)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hh)
  calc
    _ ≤ C * (1 + ‖s • θ + ζ‖)^m *
        Real.exp (h * ‖s • θ + ζ‖) := hg _
    _ ≤ C * ((1 + ‖ζ‖) * (1 + s))^m *
        Real.exp (h * (s + ‖ζ‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp hC)
        he (Real.exp_nonneg _) (by positivity)
    _ = _ := by
      unfold tiltConstant
      rw [mul_pow, mul_add, Real.exp_add]
      ring

theorem tilted_laplace_analytic
    (L : E → ℂ) (hL : Continuous L)
    (C h : ℝ) (m : ℕ)
    (hC : 0 ≤ C) (hh : 0 ≤ h)
    (hg : ∀ v : E,
      ‖L v‖ ≤ C * (1 + ‖v‖)^m * Real.exp (h * ‖v‖))
    (θ ζ : E) (hθ : ‖θ‖ = 1) :
    AnalyticOnNhd ℂ
      (fun z : ℂ =>
        ∫ s in Set.Ioi (0 : ℝ),
          Complex.exp (-(s : ℂ) * z) * L (s • θ + ζ))
      {z : ℂ | h < z.re} := by
  let f : ℝ → ℂ := fun s => L (s • θ + ζ)
  have hf : Continuous f :=
    hL.comp ((continuous_id.smul continuous_const).add continuous_const)
  have hfg :
      ∀ s : ℝ, 0 ≤ s →
        ‖f s‖ ≤
          tiltConstant C h m ζ * (1 + s)^m * Real.exp (h * s) :=
    tilted_growth L C h m hC hh hg θ ζ hθ
  exact laplace_analytic f hf (tiltConstant C h m ζ) h m hfg

end Tilt

end

end PDEControl.NS.SupportLaplace
