/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Abel

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology BigOperators InnerProductSpace

namespace PDEControl.NS.EnergyChain

noncomputable section

set_option maxHeartbeats 1000000

/-!
NoSlip_Trajectories.tex，第 6 节，711–722 行。

本模块证明：
1. 连续双线性映射保持绝对连续性；
2. 时变连续线性算子的作用保持绝对连续性；
3. Hilbert 二次型沿 AC 路径的导数公式；
4. 真实 Lebesgue 区间积分的端点恒等式；
5. 快慢导数分解及 ε/2 修正能量的精确系数。

适用 Lean 4.35.0 / Mathlib v4.35.0。
-/

/-! ## 1. 连续双线性映射保持绝对连续性 -/

section Bilinear

variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem bilinear_norm_le
    (L : E →L[ℝ] F →L[ℝ] G)
    (x : E) (y : F) :
    ‖L x y‖ ≤ ‖L‖ * ‖x‖ * ‖y‖ := by
  calc
    ‖L x y‖ ≤ ‖L x‖ * ‖y‖ :=
      (L x).le_opNorm y
    _ ≤ ‖L‖ * ‖x‖ * ‖y‖ :=
      mul_le_mul_of_nonneg_right
        (L.le_opNorm x) (norm_nonneg y)

/--
直接使用 Mathlib 的 ε-δ 绝对连续性定义。
不要求路径可微，不要求目标空间有限维。
-/
theorem ac_bilinear
    (L : E →L[ℝ] F →L[ℝ] G)
    {f : ℝ → E} {g : ℝ → F} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval
      (fun t => L (f t) (g t)) a b := by
  obtain ⟨Cf, hCf⟩ := hf.exists_bound
  obtain ⟨Cg, hCg⟩ := hg.exists_bound

  have hCf0 : 0 ≤ Cf :=
    (norm_nonneg (f a)).trans (hCf a (by simp))
  have hCg0 : 0 ≤ Cg :=
    (norm_nonneg (g a)).trans (hCg a (by simp))

  let M : ℝ := 1 + ‖L‖ * (Cf + Cg)

  have hM : 0 < M := by
    dsimp [M]
    positivity

  have hMf : ‖L‖ * Cg ≤ M := by
    dsimp [M]
    nlinarith only [mul_nonneg (norm_nonneg L) hCf0]

  have hMg : ‖L‖ * Cf ≤ M := by
    dsimp [M]
    nlinarith only [mul_nonneg (norm_nonneg L) hCg0]

  have hdist (s t : ℝ)
      (hs : s ∈ uIcc a b) (ht : t ∈ uIcc a b) :
      dist (L (f s) (g s)) (L (f t) (g t)) ≤
        M * dist (f s) (f t) +
        M * dist (g s) (g t) := by

    simp only [dist_eq_norm]

    have heq :
        L (f s) (g s) - L (f t) (g t) =
          L (f s - f t) (g s) +
          L (f t) (g s - g t) := by
      simp only [map_sub, sub_apply]
      abel

    rw [heq]

    have h₁ :
        ‖L (f s - f t) (g s)‖ ≤
          M * ‖f s - f t‖ := by
      calc
        _ ≤ ‖L‖ * ‖f s - f t‖ * ‖g s‖ :=
          bilinear_norm_le L _ _
        _ = (‖L‖ * ‖g s‖) * ‖f s - f t‖ := by ring
        _ ≤ M * ‖f s - f t‖ :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left
              (hCg s hs) (norm_nonneg L)).trans hMf)
            (norm_nonneg _)

    have h₂ :
        ‖L (f t) (g s - g t)‖ ≤
          M * ‖g s - g t‖ := by
      calc
        _ ≤ ‖L‖ * ‖f t‖ * ‖g s - g t‖ :=
          bilinear_norm_le L _ _
        _ ≤ M * ‖g s - g t‖ :=
          mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left
              (hCf t ht) (norm_nonneg L)).trans hMg)
            (norm_nonneg _)

    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

  rw [absolutelyContinuousOnInterval_iff] at hf hg ⊢
  intro η hη

  have hηM : 0 < η / (2 * M) := by positivity

  obtain ⟨δf, hδf, hfδ⟩ := hf _ hηM
  obtain ⟨δg, hδg, hgδ⟩ := hg _ hηM

  refine ⟨min δf δg, lt_min hδf hδg, ?_⟩
  intro p hp hlength

  have hsumf :=
    hfδ p hp (hlength.trans_le (min_le_left δf δg))

  have hsumg :=
    hgδ p hp (hlength.trans_le (min_le_right δf δg))

  have hscale : M * (η / (2 * M)) = η / 2 := by
    field_simp [ne_of_gt hM]

  calc
    _ ≤ ∑ i ∈ Finset.range p.1,
        (M * dist (f (p.2 i).1) (f (p.2 i).2) +
         M * dist (g (p.2 i).1) (g (p.2 i).2)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hdist _ _ (hp.1 i hi).1 (hp.1 i hi).2

    _ = M * (∑ i ∈ Finset.range p.1,
          dist (f (p.2 i).1) (f (p.2 i).2)) +
        M * (∑ i ∈ Finset.range p.1,
          dist (g (p.2 i).1) (g (p.2 i).2)) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]

    _ < η := by
      have h₁ := mul_lt_mul_of_pos_left hsumf hM
      have h₂ := mul_lt_mul_of_pos_left hsumg hM
      linarith only [h₁, h₂, hscale]

/-- 时变有界算子的作用保持 AC，允许不同目标空间。 -/
theorem ac_clm_apply
    {B : ℝ → E →L[ℝ] F}
    {u : ℝ → E} {a b : ℝ}
    (hB : AbsolutelyContinuousOnInterval B a b)
    (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval
      (fun t => B t (u t)) a b := by
  exact ac_bilinear
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hB hu

end Bilinear

/-! ## 2. 真实 Hilbert 空间上的二次型 -/

section Quadratic

variable {H : Type*}
variable [NormedAddCommGroup H]
variable [InnerProductSpace ℝ H]

/-- Hilbert 内积沿两条绝对连续路径仍然绝对连续。 -/
theorem ac_inner
    {u v : ℝ → H} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval
      (fun t => inner ℝ (u t) (v t)) a b := by
  exact ac_bilinear (innerSL ℝ (E := H)) hu hv

def quadratic
    (B : ℝ → H →L[ℝ] H)
    (u : ℝ → H) (t : ℝ) : ℝ :=
  inner ℝ (B t (u t)) (u t)

/--
时变二次型的 AC 性质。
此处甚至不需要 B 自伴。
-/
theorem quadratic_ac
    {B : ℝ → H →L[ℝ] H}
    {u : ℝ → H} {a b : ℝ}
    (hB : AbsolutelyContinuousOnInterval B a b)
    (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (quadratic B u) a b := by
  exact ac_inner (ac_clm_apply hB hu) hu

/-- B 为 C¹ 时，上述 AC 结论自动适用。 -/
theorem quadratic_ac_of_contDiffOn
    {B : ℝ → H →L[ℝ] H}
    {u : ℝ → H} {a b : ℝ}
    (hB : ContDiffOn ℝ 1 B (uIcc a b))
    (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (quadratic B u) a b :=
  quadratic_ac hB.absolutelyContinuousOnInterval hu

/--
点态链式法则。

自伴性以实内积对称关系表达。
只要求 B(t) 自伴，不要求事先证明 dB 自伴。
-/
theorem quadratic_hasDerivAt
    {B : ℝ → H →L[ℝ] H}
    {u : ℝ → H}
    {t : ℝ} {dB : H →L[ℝ] H} {du : H}
    (hB : HasDerivAt B dB t)
    (hu : HasDerivAt u du t)
    (hsym : ∀ x y : H,
      inner ℝ (B t x) y = inner ℝ x (B t y)) :
    HasDerivAt (quadratic B u)
      (inner ℝ (dB (u t)) (u t) +
        2 * inner ℝ (B t (u t)) du) t := by

  have hd := (hB.clm_apply hu).inner ℝ hu

  have hswap :
      inner ℝ (B t du) (u t) =
        inner ℝ (B t (u t)) du :=
    (hsym du (u t)).trans
      (real_inner_comm (B t (u t)) du)

  have heq :
      inner ℝ (B t (u t)) du +
        inner ℝ (dB (u t) + B t du) (u t) =
      inner ℝ (dB (u t)) (u t) +
        2 * inner ℝ (B t (u t)) du := by
    rw [inner_add_left, hswap]
    ring

  rw [heq] at hd
  exact hd

end Quadratic

/-! ## 3. AC 路径的 a.e. 导数代表与真实积分 -/

/--
由标量 AC 及 a.e. HasDerivAt 推出：
导数代表真实可积，端点差等于其区间积分。

不假设导数代表的可积性或积分恒等式。
-/
theorem ac_ftc_of_ae_hasDerivAt
    {q r : ℝ → ℝ} {a b : ℝ}
    (hq : AbsolutelyContinuousOnInterval q a b)
    (hr : ∀ᵐ t ∂volume,
      t ∈ uIcc a b → HasDerivAt q (r t) t) :
    IntervalIntegrable r volume a b ∧
      q b - q a = ∫ t in a..b, r t := by

  have heq :
      deriv q =ᵐ[volume.restrict (uIoc a b)] r := by
    filter_upwards
      [ae_mono Measure.restrict_le_self hr,
       ae_restrict_mem measurableSet_uIoc]
      with t ht hmem
    exact (ht (uIoc_subset_uIcc hmem)).deriv

  refine ⟨hq.intervalIntegrable_deriv.congr_ae heq, ?_⟩

  calc
    q b - q a = ∫ t in a..b, deriv q t :=
      hq.integral_deriv_eq_sub.symm
    _ = ∫ t in a..b, r t :=
      intervalIntegral.integral_congr_ae_restrict heq

section IntegratedQuadratic

variable {H : Type*}
variable [NormedAddCommGroup H]
variable [InnerProductSpace ℝ H]

def quadraticRate
    (B dB : ℝ → H →L[ℝ] H)
    (u du : ℝ → H) (t : ℝ) : ℝ :=
  inner ℝ (dB t (u t)) (u t) +
    2 * inner ℝ (B t (u t)) (du t)

/--
核心积分定理。

同时证明二次型的 AC 性质、积分项可积性、
以及任意两个端点之间的精确积分恒等式。
-/
theorem quadratic_chain_rule
    (B dB : ℝ → H →L[ℝ] H)
    (u du : ℝ → H)
    (a b : ℝ)
    (hB : AbsolutelyContinuousOnInterval B a b)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hdB : ∀ᵐ t ∂volume,
      t ∈ uIcc a b → HasDerivAt B (dB t) t)
    (hdu : ∀ᵐ t ∂volume,
      t ∈ uIcc a b → HasDerivAt u (du t) t)
    (hsym : ∀ t ∈ uIcc a b, ∀ x y : H,
      inner ℝ (B t x) y = inner ℝ x (B t y)) :
    AbsolutelyContinuousOnInterval (quadratic B u) a b ∧
      IntervalIntegrable (quadraticRate B dB u du)
        volume a b ∧
      quadratic B u b - quadratic B u a =
        ∫ t in a..b, quadraticRate B dB u du t := by

  have hq := quadratic_ac hB hu

  have hdq : ∀ᵐ t ∂volume,
      t ∈ uIcc a b →
        HasDerivAt (quadratic B u)
          (quadraticRate B dB u du t) t := by
    filter_upwards [hdB, hdu] with t htB htu
    intro ht
    exact quadratic_hasDerivAt
      (htB ht) (htu ht) (hsym t ht)

  exact ⟨hq, ac_ftc_of_ae_hasDerivAt hq hdq⟩

/-! ## 4. 快慢时间分解及修正能量 -/

def correctedEnergy
    (ε : ℝ)
    (B : ℝ → H →L[ℝ] H)
    (u : ℝ → H) (t : ℝ) : ℝ :=
  (ε / 2) * quadratic B u t

def correctedRate
    (ε : ℝ)
    (B Bfast Bslow : ℝ → H →L[ℝ] H)
    (u K R : ℝ → H) (t : ℝ) : ℝ :=
  (1 / (2 * ε)) * inner ℝ (Bfast t (u t)) (u t) +
  (ε / 2) * inner ℝ (Bslow t (u t)) (u t) -
  inner ℝ (K t) (B t (u t)) +
  ε * inner ℝ (B t (u t)) (R t)

/--
逐项验证系数：

ε/2 · ε⁻² = 1/(2ε)
ε/2 · 2 · (-ε⁻¹) = -1
ε/2 · 2 = ε
-/
theorem correctedEnergy_hasDerivAt
    (ε : ℝ) (hε : 0 < ε)
    {B Bfast Bslow : ℝ → H →L[ℝ] H}
    {u K R : ℝ → H} {t : ℝ}
    (hB : HasDerivAt B
      ((ε^2)⁻¹ • Bfast t + Bslow t) t)
    (hu : HasDerivAt u
      ((-ε⁻¹) • K t + R t) t)
    (hsym : ∀ x y : H,
      inner ℝ (B t x) y = inner ℝ x (B t y)) :
    HasDerivAt (correctedEnergy ε B u)
      (correctedRate ε B Bfast Bslow u K R t) t := by

  have hd :=
    (quadratic_hasDerivAt hB hu hsym).const_mul (ε / 2)

  have heq :
      (ε / 2) *
        (inner ℝ
          (((ε^2)⁻¹ • Bfast t + Bslow t) (u t)) (u t) +
          2 * inner ℝ (B t (u t))
            ((-ε⁻¹) • K t + R t)) =
      correctedRate ε B Bfast Bslow u K R t := by

    unfold correctedRate
    simp only [add_apply,
      smul_apply,
      inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]

    rw [real_inner_comm (K t) (B t (u t))]
    field_simp [ne_of_gt hε]; ring

  rw [heq] at hd
  exact hd

/--
原文修正能量的完整积分链式法则。

快慢导数分解作为真实 a.e. HasDerivAt 输入，
而非将待证明的积分恒等式作为输入。
-/
theorem correctedEnergy_chain_rule
    (ε : ℝ) (hε : 0 < ε)
    (B Bfast Bslow : ℝ → H →L[ℝ] H)
    (u K R : ℝ → H)
    (a b : ℝ)
    (hB : AbsolutelyContinuousOnInterval B a b)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hdB : ∀ᵐ t ∂volume, t ∈ uIcc a b →
      HasDerivAt B ((ε^2)⁻¹ • Bfast t + Bslow t) t)
    (hdu : ∀ᵐ t ∂volume, t ∈ uIcc a b →
      HasDerivAt u ((-ε⁻¹) • K t + R t) t)
    (hsym : ∀ t ∈ uIcc a b, ∀ x y : H,
      inner ℝ (B t x) y = inner ℝ x (B t y)) :
    AbsolutelyContinuousOnInterval
        (correctedEnergy ε B u) a b ∧
      IntervalIntegrable
        (correctedRate ε B Bfast Bslow u K R)
        volume a b ∧
      correctedEnergy ε B u b -
        correctedEnergy ε B u a =
        ∫ t in a..b,
          correctedRate ε B Bfast Bslow u K R t := by

  have hq :
      AbsolutelyContinuousOnInterval
        (correctedEnergy ε B u) a b :=
    (quadratic_ac hB hu).const_mul (ε / 2)

  have hdq : ∀ᵐ t ∂volume,
      t ∈ uIcc a b →
        HasDerivAt (correctedEnergy ε B u)
          (correctedRate ε B Bfast Bslow u K R t) t := by
    filter_upwards [hdB, hdu] with t htB htu
    intro ht
    exact correctedEnergy_hasDerivAt
      ε hε (htB ht) (htu ht) (hsym t ht)

  exact ⟨hq, ac_ftc_of_ae_hasDerivAt hq hdq⟩

end IntegratedQuadratic

/-!
尚待接入原文的具体分析桥梁：

1. 从 u_t ∈ L^{4/3}(V') 和有限秩 Stokes 谱投影，
   构造 Su 的 AC 路径及其 H 值 a.e. 强导数代表。

2. 对 B_{K^ε} 建立算子范数意义下的时间正则性，
   并由 s = t/ε²、∂s K = H 推出
   dB = ε⁻² B_H + B_{∂t K}。

3. 利用 S 的自伴性，将 (B Su, S u_t)
   识别为 V' 与 V 的对偶配对 ⟨u_t, S B Su⟩。
   不可直接假设原始弱解 u 具有 H 值强时间导数。

4. 若需要将 correctedRate 的积分拆成四个独立积分，
   还须证明四个分量分别 IntervalIntegrable。
   本模块已证明其总和可积及精确端点恒等式。

-/

end

end PDEControl.NS.EnergyChain
