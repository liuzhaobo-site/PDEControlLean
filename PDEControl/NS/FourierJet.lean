/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory LineDeriv
open scoped FourierTransform BigOperators RealInnerProductSpace

namespace PDEControl.NS.FourierJet

noncomputable section

variable {E : Type*}
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

def multiplier (ξ v : E) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I *
    (inner ℝ ξ v : ℂ)

def phase (ξ x : E) : ℂ :=
  Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I *
      (inner ℝ ξ x : ℂ))

def multiMultiplier {n : ℕ}
    (v : Fin n → E) (ξ : E) : ℂ :=
  ∏ j : Fin n, multiplier ξ (v j)

theorem phase_norm (ξ x : E) :
    ‖phase ξ x‖ = 1 := by
  simp [phase, Complex.norm_exp,
    Complex.mul_re, Complex.mul_im]

theorem phase_continuous (x : E) :
    Continuous (fun ξ : E => phase ξ x) := by
  have hi : Continuous (fun ξ : E => inner ℝ ξ x) :=
    continuous_inner.comp
      (continuous_id.prodMk continuous_const)
  unfold phase
  exact Complex.continuous_exp.comp
    (continuous_const.mul
      (Complex.continuous_ofReal.comp hi))

private theorem phase_cast (ξ x : E) :
    Complex.exp
      ((↑(2 * Real.pi * inner ℝ ξ x) : ℂ) * Complex.I) =
        phase ξ x := by
  unfold phase
  apply congrArg Complex.exp
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem multiMultiplier_zero
    (v : Fin 0 → E) (ξ : E) :
    multiMultiplier v ξ = 1 := by
  simp [multiMultiplier]

theorem multiMultiplier_succ
    {n : ℕ} (v : Fin (n + 1) → E) (ξ : E) :
    multiMultiplier v ξ =
      multiplier ξ (v 0) *
        multiMultiplier (Fin.tail v) ξ := by
  unfold multiMultiplier
  rw [Fin.prod_univ_succ]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem fourier_lineDeriv_apply
    (ψ : SchwartzMap E ℂ) (v ξ : E) :
    (𝓕 (∂_{v} ψ)) ξ =
      multiplier ξ v * (𝓕 ψ) ξ := by
  have ht :
      (fun η : E => inner ℝ η v).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  simp only [
    smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply ht,
    Complex.real_smul,
    smul_eq_mul,
    multiplier,
    mul_assoc]

theorem fourier_iteratedLineDeriv_apply
    (ψ : SchwartzMap E ℂ)
    (n : ℕ) (v : Fin n → E) (ξ : E) :
    (𝓕 (∂^{v} ψ)) ξ =
      multiMultiplier v ξ * (𝓕 ψ) ξ := by
  induction n with
  | zero =>
      simp [multiMultiplier]
  | succ n ih =>
      rw [iteratedLineDerivOp_succ_left,
        fourier_lineDeriv_apply,
        ih (Fin.tail v),
        multiMultiplier_succ,
        mul_assoc]

theorem exists_schwartz_multiMultiplier
    (ψ : SchwartzMap E ℂ)
    (n : ℕ) (v : Fin n → E) :
    ∃ g : SchwartzMap E ℂ,
      ∀ ξ : E,
        g ξ = multiMultiplier v ξ * (𝓕 ψ) ξ := by
  exact ⟨𝓕 (∂^{v} ψ),
    fourier_iteratedLineDeriv_apply ψ n v⟩

theorem multiMultiplier_integrable
    (ψ : SchwartzMap E ℂ)
    (n : ℕ) (v : Fin n → E) :
    Integrable
      (fun ξ : E =>
        multiMultiplier v ξ * (𝓕 ψ) ξ) := by
  obtain ⟨g, hg⟩ :=
    exists_schwartz_multiMultiplier ψ n v
  apply g.integrable.congr
  exact ae_of_all _ hg

theorem phase_mul_integrable
    (g : SchwartzMap E ℂ) (x : E) :
    Integrable (fun ξ : E => phase ξ x * g ξ) := by
  refine g.integrable.norm.mono' ?_ ?_
  · exact
      ((phase_continuous x).mul
        g.continuous).aestronglyMeasurable
  · apply ae_of_all
    intro ξ
    rw [norm_mul, phase_norm, one_mul]

theorem schwartz_inverse_integral
    (g : SchwartzMap E ℂ) (x : E) :
    (𝓕⁻ g) x =
      ∫ ξ : E, phase ξ x * g ξ := by
  calc
    (𝓕⁻ g) x = (𝓕⁻ (g : E → ℂ)) x :=
      congrFun (SchwartzMap.fourierInv_coe g) x
    _ = ∫ ξ : E, phase ξ x * g ξ := by
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      apply ae_of_all
      intro ξ
      simp only [phase_cast, smul_eq_mul]

theorem schwartz_fourier_inversion
    (ψ : SchwartzMap E ℂ) (x : E) :
    ψ x =
      ∫ ξ : E, phase ξ x * (𝓕 ψ) ξ := by
  calc
    ψ x = (𝓕⁻ (𝓕 ψ)) x := by
      rw [FourierTransform.fourierInv_fourier_eq]
    _ = _ := schwartz_inverse_integral (𝓕 ψ) x

def inverseDerivativeIntegrand
    (ψ : SchwartzMap E ℂ) {n : ℕ}
    (v : Fin n → E) (x ξ : E) : ℂ :=
  multiMultiplier v ξ * phase ξ x * (𝓕 ψ) ξ

theorem inverseDerivativeIntegrand_integrable
    (ψ : SchwartzMap E ℂ)
    (n : ℕ) (v : Fin n → E) (x : E) :
    Integrable (inverseDerivativeIntegrand ψ v x) := by
  let g : SchwartzMap E ℂ := 𝓕 (∂^{v} ψ)
  have hi := phase_mul_integrable g x
  apply hi.congr
  apply ae_of_all
  intro ξ
  change
    phase ξ x * (𝓕 (∂^{v} ψ)) ξ =
      multiMultiplier v ξ * phase ξ x * (𝓕 ψ) ξ
  rw [fourier_iteratedLineDeriv_apply ψ n v ξ]
  ring

theorem inverseDerivativeIntegrand_norm_integrable
    (ψ : SchwartzMap E ℂ)
    (n : ℕ) (v : Fin n → E) (x : E) :
    Integrable
      (fun ξ : E =>
        ‖inverseDerivativeIntegrand ψ v x ξ‖) :=
  (inverseDerivativeIntegrand_integrable ψ n v x).norm

theorem iteratedLineDeriv_fourier_inversion
    (ψ : SchwartzMap E ℂ)
    (n : ℕ) (v : Fin n → E) (x : E) :
    (∂^{v} ψ) x =
      ∫ ξ : E, inverseDerivativeIntegrand ψ v x ξ := by
  let D : SchwartzMap E ℂ := ∂^{v} ψ
  change D x = _
  calc
    D x = ∫ ξ : E, phase ξ x * (𝓕 D) ξ :=
      schwartz_fourier_inversion D x
    _ = ∫ ξ : E, inverseDerivativeIntegrand ψ v x ξ := by
      apply integral_congr_ae
      apply ae_of_all
      intro ξ
      change
        phase ξ x * (𝓕 (∂^{v} ψ)) ξ =
          multiMultiplier v ξ * phase ξ x * (𝓕 ψ) ξ
      rw [fourier_iteratedLineDeriv_apply ψ n v ξ]
      ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in

theorem iteratedLineDeriv_eq_iteratedFDeriv
    (ψ : SchwartzMap E ℂ)
    (n : ℕ) (v : Fin n → E) (x : E) :
    (∂^{v} ψ) x =
      (iteratedFDeriv ℝ n (ψ : E → ℂ) x) v :=
  SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv

theorem iteratedFDeriv_fourier_inversion_aux
    (ψ : SchwartzMap E ℂ)
    (n : ℕ) (v : Fin n → E) (x : E) :
    (iteratedFDeriv ℝ n (ψ : E → ℂ) x) v =
      ∫ ξ : E, inverseDerivativeIntegrand ψ v x ξ := by
  rw [← iteratedLineDeriv_eq_iteratedFDeriv ψ n v x]
  exact iteratedLineDeriv_fourier_inversion ψ n v x

theorem fourier_derivative_integrable
    (ψ : SchwartzMap E ℂ)
    (n : ℕ) (v : Fin n → E) (x : E) :
    Integrable
      (fun ξ : E =>
        (∏ j : Fin n,
          (2 * (Real.pi : ℂ) * Complex.I *
            (inner ℝ ξ (v j) : ℂ))) *
        Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I *
            (inner ℝ ξ x : ℂ)) *
        (𝓕 ψ) ξ) := by
  exact inverseDerivativeIntegrand_integrable ψ n v x

theorem fourier_derivative_absolute_integrable
    (ψ : SchwartzMap E ℂ)
    (n : ℕ) (v : Fin n → E) (x : E) :
    Integrable
      (fun ξ : E =>
        ‖(∏ j : Fin n,
          (2 * (Real.pi : ℂ) * Complex.I *
            (inner ℝ ξ (v j) : ℂ))) *
        Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I *
            (inner ℝ ξ x : ℂ)) *
        (𝓕 ψ) ξ‖) :=
  (fourier_derivative_integrable ψ n v x).norm

theorem iteratedFDeriv_fourier_inversion
    (ψ : SchwartzMap E ℂ)
    (n : ℕ) (v : Fin n → E) (x : E) :
    (iteratedFDeriv ℝ n (ψ : E → ℂ) x) v =
      ∫ ξ : E,
        (∏ j : Fin n,
          (2 * (Real.pi : ℂ) * Complex.I *
            (inner ℝ ξ (v j) : ℂ))) *
        Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I *
            (inner ℝ ξ x : ℂ)) *
        (𝓕 ψ) ξ := by
  simpa only [
    inverseDerivativeIntegrand,
    multiMultiplier,
    multiplier,
    phase]
    using iteratedFDeriv_fourier_inversion_aux ψ n v x

theorem inverseDerivativeIntegrand_norm
    (ψ : SchwartzMap E ℂ)
    {n : ℕ} (v : Fin n → E) (x ξ : E) :
    ‖inverseDerivativeIntegrand ψ v x ξ‖ =
      ‖multiMultiplier v ξ * (𝓕 ψ) ξ‖ := by
  simp only [inverseDerivativeIntegrand,
    norm_mul, phase_norm, mul_one]

theorem exists_uniform_integrable_majorant
    (ψ : SchwartzMap E ℂ)
    (n : ℕ) (v : Fin n → E) :
    ∃ M : E → ℝ,
      Integrable M ∧
      (∀ ξ : E, 0 ≤ M ξ) ∧
      (∀ x ξ : E,
        ‖inverseDerivativeIntegrand ψ v x ξ‖ ≤ M ξ) := by
  refine ⟨
    fun ξ => ‖multiMultiplier v ξ * (𝓕 ψ) ξ‖,
    (multiMultiplier_integrable ψ n v).norm,
    fun ξ => norm_nonneg _,
    ?_⟩
  intro x ξ
  rw [inverseDerivativeIntegrand_norm]

end

end PDEControl.NS.FourierJet
