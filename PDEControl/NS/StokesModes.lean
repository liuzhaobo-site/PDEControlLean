/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Abel

@[expose] public section

namespace PDEControl.NS.StokesModes

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

/-!
NoSlip_Trajectories.tex, Section 2, lines 170–175.

Lean 4.35.0 / Mathlib v4.35.0.

从绝对连续性、L² 源项及 a.e. 模态方程出发证明：
1. 导数平方可积；
2. 任意时间前缀上的精确能量恒等式；
3. 无限模态三项能量的真实可求和性及联合估计；
4. 通过积分因子构造绝对连续标量解。

不预设能量恒等式，不要求谱有一致正下界。
-/

set_option maxHeartbeats 2000000

private theorem prefix_uIcc {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) :
    uIcc 0 t ⊆ uIcc 0 T := by
  rw [uIcc_of_le ht, uIcc_of_le (ht.trans htT)]
  intro x hx
  exact ⟨hx.1, hx.2.trans htT⟩

theorem square_integrable_of_L2
    {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    IntervalIntegrable (fun s => f s ^ 2) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
    hf.integrable_sq


-- ============================================================
-- 1. 单模态：真正的 AC 乘积积分公式与精确能量恒等式
-- ============================================================

theorem scalar_energy_split
    {u f : ℝ → ℝ} {b T t : ℝ}
    (hu : AbsolutelyContinuousOnInterval u 0 T)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hode : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      deriv u s + b * u s = f s)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun s => (deriv u s) ^ 2) volume 0 t ∧
    IntervalIntegrable (fun s => u s ^ 2) volume 0 t ∧
    (∫ s in (0 : ℝ)..t, (deriv u s) ^ 2) +
      b ^ 2 * (∫ s in (0 : ℝ)..t, u s ^ 2) +
      b * u t ^ 2 =
      (∫ s in (0 : ℝ)..t, f s ^ 2) + b * u 0 ^ 2 := by

  have hT : 0 ≤ T := ht.trans htT
  have hsub := prefix_uIcc ht htT

  have hu' : AbsolutelyContinuousOnInterval u 0 t :=
    hu.mono hsub

  have hf2 :
      IntervalIntegrable (fun s => f s ^ 2) volume 0 t :=
    (square_integrable_of_L2 hT hf).mono_set hsub

  have hode' : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      deriv u s + b * u s = f s :=
    ae_mono
      (Measure.restrict_mono
        (Ioc_subset_Ioc le_rfl htT) le_rfl) hode

  have hu2 :
      IntervalIntegrable (fun s => u s ^ 2) volume 0 t :=
    (hu'.continuousOn.pow 2).intervalIntegrable

  have hd1 : IntervalIntegrable (deriv u) volume 0 t :=
    hu'.intervalIntegrable_deriv

  -- u' ∈ L¹ 与 u 连续、有界，推出交叉项可积。
  have hcross :
      IntervalIntegrable
        (fun s => deriv u s * u s + u s * deriv u s)
        volume 0 t :=
    (hd1.mul_continuousOn hu'.continuousOn).add
      (hd1.continuousOn_mul hu'.continuousOn)

  have hbu :
      IntervalIntegrable
        (fun s => b ^ 2 * u s ^ 2) volume 0 t :=
    hu2.const_mul (b ^ 2)

  have hbcross :
      IntervalIntegrable
        (fun s => b * (deriv u s * u s + u s * deriv u s))
        volume 0 t :=
    hcross.const_mul b

  -- 不能预设 u' ∈ L²。
  -- 从 f² - b²u² - b(u'u + uu') 的可积性导出。
  have hd2 :
      IntervalIntegrable
        (fun s => (deriv u s) ^ 2) volume 0 t := by
    apply ((hf2.sub hbu).sub hbcross).congr_ae
    rw [uIoc_of_le ht]
    filter_upwards [hode'] with s hs
    rw [← hs]
    ring

  -- Mathlib 对绝对连续函数的真实乘积积分公式。
  have hFTC :
      (∫ s in (0 : ℝ)..t,
        deriv u s * u s + u s * deriv u s) =
        u t * u t - u 0 * u 0 :=
    hu'.integral_deriv_mul_eq_sub hu'

  have he :
      (∫ s in (0 : ℝ)..t, f s ^ 2) =
        ∫ s in (0 : ℝ)..t,
          (deriv u s) ^ 2 + b ^ 2 * u s ^ 2 +
            b * (deriv u s * u s + u s * deriv u s) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht]
    filter_upwards [hode'] with s hs
    rw [← hs]
    ring

  rw [intervalIntegral.integral_add (hd2.add hbu) hbcross,
    intervalIntegral.integral_add hd2 hbu,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hFTC] at he

  refine ⟨hd2, hu2, ?_⟩
  linear_combination -he


-- 真实的 L² 导数结论，而非仅仅形式上的能量数值。

theorem derivative_memLp_two
    {u f : ℝ → ℝ} {b T : ℝ}
    (hT : 0 ≤ T)
    (hu : AbsolutelyContinuousOnInterval u 0 T)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hode : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      deriv u s + b * u s = f s) :
    MemLp (deriv u) 2 (volume.restrict (Ioc 0 T)) := by
  have hd2 :=
    (scalar_energy_split hu hf hode hT le_rfl).1
  exact
    (memLp_two_iff_integrable_sq
      hu.intervalIntegrable_deriv.1.aestronglyMeasurable).2
      hd2.1


-- 用户指定的联合积分恒等式，适用于所有 0 ≤ t ≤ T。

theorem scalar_energy_identity
    {u f : ℝ → ℝ} {b T t : ℝ}
    (hu : AbsolutelyContinuousOnInterval u 0 T)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hode : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      deriv u s + b * u s = f s)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    (∫ s in (0 : ℝ)..t,
      (deriv u s) ^ 2 + b ^ 2 * u s ^ 2) +
        b * u t ^ 2 =
      (∫ s in (0 : ℝ)..t, f s ^ 2) + b * u 0 ^ 2 := by
  obtain ⟨hd, hu2, he⟩ :=
    scalar_energy_split hu hf hode ht htT
  rw [intervalIntegral.integral_add hd (hu2.const_mul (b ^ 2)),
    intervalIntegral.integral_const_mul]
  exact he


theorem stokes_mode_identity
    {u f : ℝ → ℝ} {ν eig T t : ℝ}
    (hu : AbsolutelyContinuousOnInterval u 0 T)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hode : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      deriv u s + (ν * eig) * u s = f s)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    (∫ s in (0 : ℝ)..t,
      (deriv u s) ^ 2 + ν ^ 2 * eig ^ 2 * u s ^ 2) +
        ν * eig * u t ^ 2 =
      (∫ s in (0 : ℝ)..t, f s ^ 2) +
        ν * eig * u 0 ^ 2 := by
  simpa only [mul_pow] using
    scalar_energy_identity hu hf hode ht htT


-- ============================================================
-- 2. 无限谱能量：使用实际区间积分和无限级数
-- ============================================================

def derivEnergy (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (deriv u s) ^ 2

def operatorEnergy (eig : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, eig ^ 2 * u s ^ 2

def endpointEnergy (eig : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  eig * u t ^ 2

def forceEnergy (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f s ^ 2


theorem forceEnergy_mono
    {f : ℝ → ℝ} {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    forceEnergy f t ≤ forceEnergy f T := by
  unfold forceEnergy
  exact intervalIntegral.integral_mono_interval
    le_rfl ht htT
    (Eventually.of_forall (fun s => sq_nonneg (f s)))
    (square_integrable_of_L2 (ht.trans htT) hf)


/--
对任意指标类型成立，特别包括 ℕ 和可数 Stokes 谱。

结论包含：
* 三个未加权能量级数均 Summable；
* 前缀源项能量级数 Summable；
* 无限谱精确能量恒等式；
* 以完整时间区间源项能量为右端的统一联合上界。
-/
theorem spectral_maximal_regularity
    {J : Type*}
    (ν T : ℝ) (eig : J → ℝ) (u f : J → ℝ → ℝ)
    (hν : 0 < ν)
    (heig : ∀ j, 0 < eig j)
    (hu : ∀ j, AbsolutelyContinuousOnInterval (u j) 0 T)
    (hf : ∀ j, MemLp (f j) 2 (volume.restrict (Ioc 0 T)))
    (hode : ∀ j, ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      deriv (u j) s + (ν * eig j) * u j s = f j s)
    (hinit : Summable (fun j => endpointEnergy (eig j) (u j) 0))
    (hsource : Summable (fun j => forceEnergy (f j) T))
    (t : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) :
    Summable (fun j => derivEnergy (u j) t) ∧
    Summable (fun j => operatorEnergy (eig j) (u j) t) ∧
    Summable (fun j => endpointEnergy (eig j) (u j) t) ∧
    Summable (fun j => forceEnergy (f j) t) ∧
    ((∑' j, derivEnergy (u j) t) +
        ν ^ 2 * (∑' j, operatorEnergy (eig j) (u j) t) +
        ν * (∑' j, endpointEnergy (eig j) (u j) t) =
      (∑' j, forceEnergy (f j) t) +
        ν * (∑' j, endpointEnergy (eig j) (u j) 0)) ∧
    ((∑' j, derivEnergy (u j) t) +
        ν ^ 2 * (∑' j, operatorEnergy (eig j) (u j) t) +
        ν * (∑' j, endpointEnergy (eig j) (u j) t) ≤
      (∑' j, forceEnergy (f j) T) +
        ν * (∑' j, endpointEnergy (eig j) (u j) 0)) := by

  let D : J → ℝ := fun j => derivEnergy (u j) t
  let Q : J → ℝ := fun j => operatorEnergy (eig j) (u j) t
  let V : J → ℝ := fun j => endpointEnergy (eig j) (u j) t
  let I : J → ℝ := fun j => endpointEnergy (eig j) (u j) 0
  let G : J → ℝ := fun j => forceEnergy (f j) t
  let G₀ : J → ℝ := fun j => forceEnergy (f j) T

  have hD0 (j : J) : 0 ≤ D j :=
    intervalIntegral.integral_nonneg_of_forall ht
      (fun s => sq_nonneg (deriv (u j) s))

  have hQ0 (j : J) : 0 ≤ Q j :=
    intervalIntegral.integral_nonneg_of_forall ht
      (fun s => mul_nonneg (sq_nonneg (eig j)) (sq_nonneg (u j s)))

  have hV0 (j : J) : 0 ≤ V j :=
    mul_nonneg (heig j).le (sq_nonneg (u j t))

  have hG0 (j : J) : 0 ≤ G j :=
    intervalIntegral.integral_nonneg_of_forall ht
      (fun s => sq_nonneg (f j s))

  have hQw0 (j : J) : 0 ≤ ν ^ 2 * Q j :=
    mul_nonneg (sq_nonneg ν) (hQ0 j)

  have hVw0 (j : J) : 0 ≤ ν * V j :=
    mul_nonneg hν.le (hV0 j)

  -- 能量恒等式来自上面已经证明的 AC 模态定理。
  have hid (j : J) :
      D j + ν ^ 2 * Q j + ν * V j = G j + ν * I j := by
    have he := (scalar_energy_split
      (hu j) (hf j) (hode j) ht htT).2.2
    dsimp only [D, Q, V, G, I, derivEnergy,
      operatorEnergy, endpointEnergy, forceEnergy]
    rw [intervalIntegral.integral_const_mul]
    ring_nf at he ⊢
    exact he

  have hGle (j : J) : G j ≤ G₀ j :=
    forceEnergy_mono ht htT (hf j)

  have sG : Summable G :=
    Summable.of_nonneg_of_le hG0 hGle hsource

  have sI : Summable I := hinit

  have sM : Summable (fun j => G j + ν * I j) :=
    sG.add (sI.mul_left ν)

  -- 分别证明三个非负级数收敛，排除 tsum 的默认零值。

  have sD : Summable D :=
    Summable.of_nonneg_of_le hD0
      (fun j => by linarith only [hid j, hQw0 j, hVw0 j]) sM

  have sQw : Summable (fun j => ν ^ 2 * Q j) :=
    Summable.of_nonneg_of_le hQw0
      (fun j => by linarith only [hid j, hD0 j, hVw0 j]) sM

  have sVw : Summable (fun j => ν * V j) :=
    Summable.of_nonneg_of_le hVw0
      (fun j => by linarith only [hid j, hD0 j, hQw0 j]) sM

  have sQ : Summable Q :=
    (summable_mul_left_iff (pow_ne_zero 2 (ne_of_gt hν))).1 sQw

  have sV : Summable V :=
    (summable_mul_left_iff (ne_of_gt hν)).1 sVw

  have hsum :
      (∑' j, (D j + ν ^ 2 * Q j + ν * V j)) =
        ∑' j, (G j + ν * I j) :=
    tsum_congr hid

  have he :
      (∑' j, D j) + ν ^ 2 * (∑' j, Q j) +
        ν * (∑' j, V j) =
      (∑' j, G j) + ν * (∑' j, I j) := by
    simpa only [(sD.add sQw).tsum_add sVw,
      sD.tsum_add sQw, sG.tsum_add (sI.mul_left ν),
      tsum_mul_left] using hsum

  refine ⟨sD, sQ, sV, sG, he, ?_⟩

  change (∑' j, D j) + ν ^ 2 * (∑' j, Q j) +
      ν * (∑' j, V j) ≤
    (∑' j, G₀ j) + ν * (∑' j, I j)

  rw [he]

  exact add_le_add_left
    (Summable.tsum_le_tsum hGle sG hsource) _


-- ============================================================
-- 3. 积分因子构造：无需假设标量解已经存在
-- ============================================================

def scalarSolution (b z : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-b * t) *
    (z + ∫ s in (0 : ℝ)..t, Real.exp (b * s) * f s)


theorem scalarSolution_spec
    (b z T : ℝ) (f : ℝ → ℝ)
    (hT : 0 ≤ T)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    AbsolutelyContinuousOnInterval (scalarSolution b z f) 0 T ∧
    scalarSolution b z f 0 = z ∧
    (∀ᵐ s ∂volume.restrict (Ioc 0 T),
      deriv (scalarSolution b z f) s +
        b * scalarSolution b z f s = f s) := by

  let : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    ⟨by simp [Measure.restrict_apply, Real.volume_Ioc]⟩

  have hf1 : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
      (hf.integrable (by norm_num))

  let F : ℝ → ℝ := fun s => Real.exp (b * s) * f s

  have hF : IntervalIntegrable F volume 0 T :=
    hf1.continuousOn_mul
      ((show Continuous (fun s : ℝ => Real.exp (b * s)) by
        fun_prop).continuousOn)

  have hprimitive :
      AbsolutelyContinuousOnInterval
        (fun t => ∫ s in (0 : ℝ)..t, F s) 0 T :=
    hF.absolutelyContinuousOnInterval_intervalIntegral
      (c := 0) (by simp)

  have hExp :
      AbsolutelyContinuousOnInterval
        (fun t : ℝ => Real.exp (-b * t)) 0 T :=
    (show ContDiff ℝ 1 (fun t : ℝ => Real.exp (-b * t)) by
      fun_prop).contDiffOn.absolutelyContinuousOnInterval

  have hconst :
      AbsolutelyContinuousOnInterval (fun _ : ℝ => z) 0 T :=
    (show ContDiff ℝ 1 (fun _ : ℝ => z) by
      fun_prop).contDiffOn.absolutelyContinuousOnInterval

  refine ⟨hExp.fun_mul (hconst.fun_add hprimitive),
    by simp [scalarSolution], ?_⟩

  rw [ae_restrict_iff' measurableSet_Ioc]

  filter_upwards [hF.ae_hasDerivAt_integral] with s hs hsI

  have hsU : s ∈ uIcc 0 T := by
    rw [uIcc_of_le hT]
    exact ⟨hsI.1.le, hsI.2⟩

  have hp := hs hsU 0 (by simp)

  have hp' :
      HasDerivAt (fun t => z + ∫ x in (0 : ℝ)..t, F x)
        (F s) s :=
    hp.const_add z

  have hexp :
      HasDerivAt (fun t : ℝ => Real.exp (-b * t))
        (Real.exp (-b * s) * (-b)) s := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id s).const_mul (-b)).exp

  have hd :
      deriv (scalarSolution b z f) s =
        Real.exp (-b * s) * (-b) *
          (z + ∫ x in (0 : ℝ)..s, F x) +
        Real.exp (-b * s) * F s :=
    (hexp.mul hp').deriv

  have hcancel : Real.exp (-b * s) * Real.exp (b * s) = 1 := by
    rw [← Real.exp_add, show -b * s + b * s = 0 by ring,
      Real.exp_zero]

  rw [hd]
  unfold scalarSolution
  dsimp only [F]

  calc
    _ = (Real.exp (-b * s) * Real.exp (b * s)) * f s := by ring
    _ = f s := by rw [hcancel, one_mul]


theorem scalar_exists
    (b z T : ℝ) (f : ℝ → ℝ)
    (hT : 0 ≤ T)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    ∃ u : ℝ → ℝ,
      AbsolutelyContinuousOnInterval u 0 T ∧ u 0 = z ∧
      MemLp (deriv u) 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ᵐ s ∂volume.restrict (Ioc 0 T),
        deriv u s + b * u s = f s) := by
  obtain ⟨hu, hz, hode⟩ := scalarSolution_spec b z T f hT hf
  exact ⟨scalarSolution b z f, hu, hz,
    derivative_memLp_two hT hu hf hode, hode⟩

/-!
剩余 PDE 桥梁：
* Stokes 紧逆、自伴正性及完备正交特征基。
* Parseval 等式及 D(A)、D(A^(1/2)) 的谱刻画。
* 利用一致尾项估计重构 C([0,T]; D(A^(1/2))) 路径。
* Tonelli 与 Bochner L²、H¹ 空间中的谱级数重构。
本模块不声称这些 PDE 桥梁已经形式化。
-/

end

end PDEControl.NS.StokesModes
