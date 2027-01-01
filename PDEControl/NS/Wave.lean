/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace PDEControl.NS.Wave

noncomputable section

open Set Filter ContinuousMap
open scoped Topology BigOperators

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

-- ============================================================

-- ============================================================

def complexify (p : C(K, ℝ)) : C(K, ℂ) :=
  ⟨fun x => (p x : ℂ),
    Complex.continuous_ofReal.comp p.continuous⟩

omit [CompactSpace K] in
@[simp]
theorem complexify_apply (p : C(K, ℝ)) (x : K) :
    complexify p x = (p x : ℂ) :=
  rfl

def wave (p : C(K, ℝ)) (z : ℂ) : C(K, ℂ) :=
  NormedSpace.exp (z • complexify p)

@[simp]
theorem wave_apply (p : C(K, ℝ)) (z : ℂ) (x : K) :
    wave p z x = Complex.exp (z * (p x : ℂ)) := by
  let e : C(K, ℂ) →ₐ[ℂ] ℂ :=
    ContinuousMap.evalAlgHom ℂ ℂ x
  have he : Continuous e := by
    change Continuous (fun f : C(K, ℂ) => f x)
    exact continuous_eval_const x
  have h := NormedSpace.map_exp e he (z • complexify p)
  change (wave p z) x =
    NormedSpace.exp (z • (p x : ℂ)) at h
  simpa only [smul_eq_mul, ← Complex.exp_eq_exp_ℂ] using h

@[simp]
theorem wave_zero (p : C(K, ℝ)) :
    wave p 0 = 1 := by
  ext x
  simp

theorem wave_add (p : C(K, ℝ)) (z w : ℂ) :
    wave p (z + w) = wave p z * wave p w := by
  ext x
  simp only [wave_apply, mul_apply,
    add_mul, Complex.exp_add]

theorem wave_add_profile (p q : C(K, ℝ)) (z : ℂ) :
    wave (p + q) z = wave p z * wave q z := by
  ext x
  simp only [wave_apply, mul_apply,
    add_apply, Complex.ofReal_add,
    mul_add, Complex.exp_add]

-- ============================================================

-- ============================================================

theorem wave_analyticAt (p : C(K, ℝ)) (z : ℂ) :
    AnalyticAt ℂ (wave p) z := by

  have hlin :
      AnalyticAt ℂ (fun w : ℂ => w • complexify p) z :=
    (show AnalyticAt ℂ (fun w : ℂ => w) z from
      analyticAt_id).smul
      (show AnalyticAt ℂ
        (fun _ : ℂ => complexify p) z from analyticAt_const)

  have hexp :
      AnalyticAt ℂ
        (NormedSpace.exp : C(K, ℂ) → C(K, ℂ))
        (z • complexify p) :=
    NormedSpace.exp_analytic (𝕂 := ℂ) _

  exact hexp.comp (f := fun w : ℂ => w • complexify p) hlin

theorem wave_entire (p : C(K, ℝ)) :
    AnalyticOnNhd ℂ (wave p) univ :=
  fun z _ => wave_analyticAt p z

theorem wave_continuous (p : C(K, ℝ)) :
    Continuous (wave p) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (wave_analyticAt p z).continuousAt

-- ============================================================

-- ============================================================

theorem weighted_wave_entire
    (p : C(K, ℝ)) (g : C(K, ℂ)) :
    AnalyticOnNhd ℂ (fun z : ℂ => g * wave p z) univ := by
  exact
    (show AnalyticOnNhd ℂ
      (fun _ : ℂ => g) univ from analyticOnNhd_const).mul
      (wave_entire p)

theorem functional_wave_entire
    (p : C(K, ℝ)) (g : C(K, ℂ))
    (L : C(K, ℂ) →L[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => L (g * wave p z)) univ := by
  intro z hz
  exact (L.analyticAt (g * wave p z)).comp (f := fun w => g * wave p w)
    (weighted_wave_entire p g z hz)

theorem functional_two_wave_entire_left
    (p q : C(K, ℝ)) (g : C(K, ℂ))
    (L : C(K, ℂ) →L[ℂ] ℂ) (w : ℂ) :
    AnalyticOnNhd ℂ
      (fun z : ℂ => L (g * wave p z * wave q w)) univ := by
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    functional_wave_entire p (g * wave q w) L

theorem functional_two_wave_entire_right
    (p q : C(K, ℝ)) (g : C(K, ℂ))
    (L : C(K, ℂ) →L[ℂ] ℂ) (z : ℂ) :
    AnalyticOnNhd ℂ
      (fun w : ℂ => L (g * wave p z * wave q w)) univ :=
  functional_wave_entire q (g * wave p z) L

-- ============================================================

-- ============================================================

theorem norm_wave_apply
    (p : C(K, ℝ)) (z : ℂ) (x : K) :
    ‖wave p z x‖ = Real.exp (z.re * p x) := by
  rw [wave_apply, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

theorem wave_norm_le
    (p : C(K, ℝ)) (z : ℂ) (R : ℝ)
    (hz : 0 ≤ z.re) (hp : ∀ x : K, p x ≤ R) :
    ‖wave p z‖ ≤ Real.exp (z.re * R) := by
  apply (ContinuousMap.norm_le _
    (Real.exp_pos _).le).2
  intro x
  rw [norm_wave_apply]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hp x) hz)

theorem wave_norm_le_real
    (p : C(K, ℝ)) (s R : ℝ)
    (hs : 0 ≤ s) (hp : ∀ x : K, p x ≤ R) :
    ‖wave p (s : ℂ)‖ ≤ Real.exp (s * R) := by
  have hz : 0 ≤ (s : ℂ).re := by
    simpa only [Complex.ofReal_re] using hs
  simpa only [Complex.ofReal_re] using
    wave_norm_le p (s : ℂ) R hz hp

theorem wave_norm_apply_of_re_zero
    (p : C(K, ℝ)) (z : ℂ)
    (hz : z.re = 0) (x : K) :
    ‖wave p z x‖ = 1 := by
  rw [norm_wave_apply, hz, zero_mul, Real.exp_zero]

theorem wave_norm_le_of_re_zero
    (p : C(K, ℝ)) (z : ℂ) (hz : z.re = 0) :
    ‖wave p z‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _
    (by norm_num : (0 : ℝ) ≤ 1)).2
  intro x
  exact (wave_norm_apply_of_re_zero p z hz x).le

theorem wave_norm_le_imag
    (p : C(K, ℝ)) (s : ℝ) :
    ‖wave p ((s : ℂ) * Complex.I)‖ ≤ 1 := by
  apply wave_norm_le_of_re_zero
  simp [Complex.mul_re]

theorem functional_wave_norm_le
    (p : C(K, ℝ)) (g : C(K, ℂ))
    (L : C(K, ℂ) →L[ℂ] ℂ) (s R : ℝ)
    (hs : 0 ≤ s) (hp : ∀ x : K, p x ≤ R) :
    ‖L (g * wave p (s : ℂ))‖ ≤
      ‖L‖ * ‖g‖ * Real.exp (s * R) := by
  calc
    _ ≤ ‖L‖ * ‖g * wave p (s : ℂ)‖ :=
      L.le_opNorm _
    _ ≤ ‖L‖ * (‖g‖ * ‖wave p (s : ℂ)‖) :=
      mul_le_mul_of_nonneg_left
        (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖L‖ * (‖g‖ * Real.exp (s * R)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (wave_norm_le_real p s R hs hp)
          (norm_nonneg _))
        (norm_nonneg _)
    _ = _ := by rw [mul_assoc]

-- ============================================================

-- ============================================================

private theorem zero_mem_closure_real_zeros
    {F : ℂ → ℂ}
    (hzero : ∀ s : ℝ, F (s : ℂ) = 0) :
    (0 : ℂ) ∈ closure
      ({z : ℂ | F z = 0} \ ({0} : Set ℂ)) := by

  apply Metric.mem_closure_iff.mpr
  intro ε hε

  let s : ℝ := ε / 2

  have hs : 0 < s := by
    dsimp [s]
    linarith

  have hsε : s < ε := by
    dsimp [s]
    linarith

  have hsC : (s : ℂ) ≠ 0 := by
    exact_mod_cast hs.ne'

  have hnorm : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le]

  refine ⟨(s : ℂ), ⟨hzero s, ?_⟩, ?_⟩

  · simpa only [Set.mem_singleton_iff] using hsC

  · simpa only [dist_eq_norm, zero_sub, sub_zero,
      norm_neg, hnorm] using hsε

theorem entire_eq_zero_of_real
    {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F univ)
    (hzero : ∀ s : ℝ, F (s : ℂ) = 0) :
    ∀ z : ℂ, F z = 0 := by

  have h :=
    hF.eqOn_zero_of_preconnected_of_mem_closure
      isPreconnected_univ
      (mem_univ (0 : ℂ))
      (zero_mem_closure_real_zeros hzero)

  intro z
  exact h (mem_univ z)

-- ============================================================

-- ============================================================

variable {ι : Type*}

def polynomialWaveSum
    (S : Finset ι)
    (P : ι → Polynomial ℂ)
    (p : ι → C(K, ℝ))
    (g : ι → C(K, ℂ))
    (L : ι → (C(K, ℂ) →L[ℂ] ℂ))
    (z : ℂ) : ℂ :=
  ∑ i ∈ S, (P i).eval z * L i (g i * wave (p i) z)

theorem polynomialWaveSum_entire
    (S : Finset ι)
    (P : ι → Polynomial ℂ)
    (p : ι → C(K, ℝ))
    (g : ι → C(K, ℂ))
    (L : ι → (C(K, ℂ) →L[ℂ] ℂ)) :
    AnalyticOnNhd ℂ (polynomialWaveSum S P p g L) univ := by
  unfold polynomialWaveSum
  apply S.analyticOnNhd_fun_sum
  intro i _
  exact
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (P i)).mul
      (functional_wave_entire (p i) (g i) (L i))

theorem polynomialWaveSum_eq_zero_of_real
    (S : Finset ι)
    (P : ι → Polynomial ℂ)
    (p : ι → C(K, ℝ))
    (g : ι → C(K, ℂ))
    (L : ι → (C(K, ℂ) →L[ℂ] ℂ))
    (hzero : ∀ s : ℝ,
      polynomialWaveSum S P p g L (s : ℂ) = 0) :
    ∀ z : ℂ, polynomialWaveSum S P p g L z = 0 :=
  entire_eq_zero_of_real
    (polynomialWaveSum_entire S P p g L) hzero

-- ============================================================

-- ============================================================

theorem separately_entire_eq_zero_of_real
    (F : ℂ → ℂ → ℂ)
    (hleft : ∀ w : ℂ,
      AnalyticOnNhd ℂ (fun z => F z w) univ)
    (hright : ∀ z : ℂ,
      AnalyticOnNhd ℂ (F z) univ)
    (hzero : ∀ s t : ℝ, F (s : ℂ) (t : ℂ) = 0) :
    ∀ z w : ℂ, F z w = 0 := by
  have hfirst : ∀ (z : ℂ) (t : ℝ), F z (t : ℂ) = 0 := by
    intro z t
    exact entire_eq_zero_of_real
      (hleft (t : ℂ)) (fun s => hzero s t) z
  intro z w
  exact entire_eq_zero_of_real
    (hright z) (hfirst z) w

theorem functional_two_wave_eq_zero_of_real
    (p q : C(K, ℝ)) (g : C(K, ℂ))
    (L : C(K, ℂ) →L[ℂ] ℂ)
    (hzero : ∀ s t : ℝ,
      L (g * wave p (s : ℂ) * wave q (t : ℂ)) = 0) :
    ∀ z w : ℂ, L (g * wave p z * wave q w) = 0 :=
  separately_entire_eq_zero_of_real
    (fun z w => L (g * wave p z * wave q w))
    (functional_two_wave_entire_left p q g L)
    (functional_two_wave_entire_right p q g L)
    hzero

end

end PDEControl.NS.Wave
