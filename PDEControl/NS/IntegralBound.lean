/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace PDEControl.NS.IntegralBound

/-!
对应 NoSlip_Trajectories.tex 第 737–743 行。

使用真实 Lebesgue 区间积分、绝对连续原函数及积分因子。
不要求 E 可微，系数 k 仅要求可积且几乎处处非负。

已核对 Mathlib v4.35.0 的主要绝对连续性、
Lebesgue 微分定理及积分 API。
-/

set_option maxHeartbeats 1000000

/-- 指数函数保持紧区间上的绝对连续性。 -/
private theorem ac_exp
    {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval
      (fun x => Real.exp (f x)) a b := by
  obtain ⟨M, hM⟩ := hf.exists_bound

  have hcd :
      ContDiffOn ℝ 1 Real.exp (Icc (-M) M) :=
    Real.contDiff_exp.contDiffOn

  obtain ⟨K, hK⟩ :=
    hcd.exists_lipschitzOnWith
      (by decide) (convex_Icc _ _) isCompact_Icc

  have hmaps : MapsTo f (uIcc a b) (Icc (-M) M) := by
    intro x hx
    have hh := hM x hx
    rw [Real.norm_eq_abs] at hh
    exact abs_le.mp hh

  exact hK.comp_absolutelyContinuousOnInterval hmaps hf

/--
积分型 Gronwall 不等式。

E 只要求连续，k 只要求 Lebesgue 可积且 a.e. 非负。
实际上本定理不需要额外假设 E ≥ 0 或 a ≥ 0。

令 F(t) = a + ∫₀ᵗ kE，K(t) = ∫₀ᵗ k。
证明 Q(t) = exp(-K(t)) F(t) 绝对连续，
且 Q' ≤ 0 a.e.，再使用绝对连续函数的 FTC。
-/
theorem integral_gronwall
    (E k : ℝ → ℝ)
    (T a : ℝ)
    (hT : 0 ≤ T)
    (hE : ContinuousOn E (Icc 0 T))
    (hk : IntervalIntegrable k volume 0 T)
    (hk0 : ∀ᵐ s ∂volume, s ∈ Icc 0 T → 0 ≤ k s)
    (hinequality : ∀ t ∈ Icc 0 T,
      E t ≤ a + ∫ s in 0..t, k s * E s) :
    ∀ t ∈ Icc 0 T,
      E t ≤ a * Real.exp (∫ s in 0..t, k s) := by

  have hEu : ContinuousOn E (uIcc 0 T) := by
    simpa only [uIcc_of_le hT] using hE

  have hke :
      IntervalIntegrable (fun s => k s * E s) volume 0 T :=
    hk.mul_continuousOn hEu

  let K : ℝ → ℝ := fun t => ∫ s in 0..t, k s
  let P : ℝ → ℝ := fun t => ∫ s in 0..t, k s * E s
  let F : ℝ → ℝ := fun t => a + P t
  let W : ℝ → ℝ := fun t => Real.exp (-K t)
  let Q : ℝ → ℝ := fun t => W t * F t

  have h0 : (0 : ℝ) ∈ uIcc 0 T := by simp

  have hK : AbsolutelyContinuousOnInterval K 0 T :=
    hk.absolutelyContinuousOnInterval_intervalIntegral h0

  have hP : AbsolutelyContinuousOnInterval P 0 T :=
    hke.absolutelyContinuousOnInterval_intervalIntegral h0

  have hconst :
      AbsolutelyContinuousOnInterval (fun _ : ℝ => a) 0 T := by
    rw [absolutelyContinuousOnInterval_iff]
    intro η hη
    refine ⟨1, zero_lt_one, ?_⟩
    intro p hp hlen
    simpa using hη

  have hF : AbsolutelyContinuousOnInterval F 0 T :=
    hconst.fun_add hP

  have hW : AbsolutelyContinuousOnInterval W 0 T :=
    ac_exp hK.fun_neg

  have hQ : AbsolutelyContinuousOnInterval Q 0 T :=
    hW.fun_mul hF

  have hdom : ∀ t ∈ Icc 0 T, E t ≤ F t := by
    intro t ht
    exact hinequality t ht

  have hderiv :
      ∀ᵐ s ∂volume, s ∈ Icc 0 T → deriv Q s ≤ 0 := by

    filter_upwards
      [hk.ae_hasDerivAt_integral,
       hke.ae_hasDerivAt_integral, hk0]
      with s hsK hsP hsk

    intro hs

    have hsu : s ∈ uIcc 0 T := by
      simpa only [uIcc_of_le hT] using hs

    have hdK : HasDerivAt K (k s) s :=
      hsK hsu 0 h0

    have hdP : HasDerivAt P (k s * E s) s :=
      hsP hsu 0 h0

    have hdF : HasDerivAt F (k s * E s) s := by
      dsimp only [F]
      exact hdP.const_add a

    have hdW :
        HasDerivAt W (W s * (-k s)) s :=
      hdK.neg.exp

    have hdQ :
        HasDerivAt Q
          ((W s * (-k s)) * F s +
            W s * (k s * E s)) s :=
      hdW.mul hdF

    have hW0 : 0 ≤ W s :=
      (Real.exp_pos _).le

    have hdiff : E s - F s ≤ 0 :=
      sub_nonpos.mpr (hdom s hs)

    rw [hdQ.deriv]

    calc
      W s * (-k s) * F s + W s * (k s * E s)
          = (W s * k s) * (E s - F s) := by ring
      _ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hW0 (hsk hs)) hdiff

  intro t ht

  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    intro s hs
    exact ⟨hs.1, hs.2.trans ht.2⟩

  have hFTC :
      (∫ s in 0..t, deriv Q s) = Q t - Q 0 :=
    (hQ.mono hsub).integral_deriv_eq_sub

  have hnonpos : (∫ s in 0..t, deriv Q s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    apply MeasureTheory.integral_nonpos_of_ae
    filter_upwards
      [ae_restrict_of_ae hderiv,
       ae_restrict_mem (measurableSet_Ioc :
         MeasurableSet (Ioc (0 : ℝ) t))]
      with s hds hs
    exact hds ⟨hs.1.le, hs.2.trans ht.2⟩

  have hQ0 : Q 0 = a := by
    simp [Q, W, F, P, K]

  have hQt : Q t ≤ a := by
    linarith only [hFTC, hnonpos, hQ0]

  have hrecover : F t = Q t * Real.exp (K t) := by
    calc
      F t =
          (Real.exp (-K t) * Real.exp (K t)) * F t := by
        rw [← Real.exp_add, neg_add_cancel,
          Real.exp_zero, one_mul]
      _ = Q t * Real.exp (K t) := by
        dsimp only [Q, W]
        ring

  calc
    E t ≤ F t := hdom t ht
    _ = Q t * Real.exp (K t) := hrecover
    _ ≤ a * Real.exp (K t) :=
      mul_le_mul_of_nonneg_right hQt (Real.exp_pos _).le
    _ = a * Real.exp (∫ s in 0..t, k s) := rfl

/--
真正构造首次命中时刻。

使用介值定理和紧水平集的最小元，
不假设首次命中时刻已经存在。
-/
theorem first_hit
    (E : ℝ → ℝ)
    (L t : ℝ)
    (ht : 0 ≤ t)
    (hE : Continuous E)
    (hstart : E 0 < L)
    (hend : L ≤ E t) :
    ∃ b ∈ Icc 0 t,
      E b = L ∧
      (∀ s ∈ Icc 0 b, E s ≤ L) := by

  have himage : L ∈ E '' Icc 0 t :=
    intermediate_value_Icc ht hE.continuousOn
      ⟨hstart.le, hend⟩

  obtain ⟨r, hr, hrE⟩ := himage

  let S : Set ℝ := Icc 0 t ∩ E ⁻¹' {L}

  have hS : IsCompact S :=
    isCompact_Icc.inter_right
      (isClosed_singleton.preimage hE)

  have hSne : S.Nonempty :=
    ⟨r, hr, hrE⟩

  obtain ⟨b, hb⟩ := hS.exists_isLeast hSne

  have hbI : b ∈ Icc 0 t := hb.1.1
  have hbE : E b = L := hb.1.2

  refine ⟨b, hbI, hbE, ?_⟩
  intro s hs

  by_contra! hhigh

  have hmem : L ∈ E '' Icc 0 s :=
    intermediate_value_Icc hs.1 hE.continuousOn
      ⟨hstart.le, hhigh.le⟩

  obtain ⟨u, hu, huE⟩ := hmem

  have huS : u ∈ S :=
    ⟨⟨hu.1, hu.2.trans (hs.2.trans hbI.2)⟩, huE⟩

  have hbu : b ≤ u := hb.2 huS

  have hus : u < s := by
    apply lt_of_le_of_ne hu.2
    intro heq
    rw [heq] at huE
    linarith only [huE, hhigh]

  exact (not_lt_of_ge hbu) (hus.trans_le hs.2)

/--
非负可积系数的原函数在正向时间上单调。

允许 k 仅在 [0,T] 上几乎处处非负。
-/
theorem primitive_mono
    (k : ℝ → ℝ)
    (T : ℝ)
    (hk : IntervalIntegrable k volume 0 T)
    (hk0 : ∀ᵐ s ∂volume, s ∈ Icc 0 T → 0 ≤ k s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in 0..t, k s) ≤ ∫ s in 0..T, k s := by

  have hkr : ∀ᵐ s ∂volume.restrict (Ioc 0 T), 0 ≤ k s := by
    filter_upwards
      [ae_restrict_of_ae hk0,
       ae_restrict_mem (measurableSet_Ioc :
         MeasurableSet (Ioc (0 : ℝ) T))]
      with s hks hs
    exact hks ⟨hs.1.le, hs.2⟩

  exact intervalIntegral.integral_mono_interval
    le_rfl ht.1 ht.2 hkr hk

/--
第 739–743 行的吸收、Gronwall 和无停止定理。

局部估计仅在此前 E 始终不超过 L 时成立。
先吸收 E/2，再对整个前缀区间应用积分型 Gronwall。

只要主上界严格低于 L，就不存在首次命中时刻。
-/
theorem stopped_gronwall
    (E k : ℝ → ℝ)
    (T a L : ℝ)
    (hT : 0 ≤ T)
    (ha : 0 ≤ a)
    (hE : Continuous E)
    (hk : IntervalIntegrable k volume 0 T)
    (hk0 : ∀ᵐ s ∂volume, s ∈ Icc 0 T → 0 ≤ k s)
    (hstart : E 0 < L)
    (hgap : 2 * a * Real.exp (2 * (∫ s in 0..T, k s)) < L)
    (hlocal : ∀ t ∈ Icc 0 T,
      (∀ s ∈ Icc 0 t, E s ≤ L) →
      E t ≤ a + E t / 2 + ∫ s in 0..t, k s * E s) :
    ∀ t ∈ Icc 0 T,
      E t < L ∧
      E t ≤ 2 * a * Real.exp (2 * (∫ s in 0..t, k s)) := by

  have hprefix :
      ∀ t ∈ Icc 0 T,
        (∀ s ∈ Icc 0 t, E s ≤ L) →
        E t ≤ 2 * a *
          Real.exp (2 * (∫ s in 0..t, k s)) := by

    intro t ht hpre

    have hsub : Icc 0 t ⊆ Icc 0 T := by
      intro s hs
      exact ⟨hs.1, hs.2.trans ht.2⟩

    have hkt : IntervalIntegrable k volume 0 t := by
      apply hk.mono_set
      simpa only [uIcc_of_le ht.1, uIcc_of_le hT] using hsub

    have hk2 :
        IntervalIntegrable (fun s => 2 * k s) volume 0 t :=
      hkt.const_mul 2

    have hk20 :
        ∀ᵐ s ∂volume, s ∈ Icc 0 t → 0 ≤ 2 * k s := by
      filter_upwards [hk0] with s hs
      intro hst
      exact mul_nonneg (by norm_num) (hs (hsub hst))

    have habsorb : ∀ s ∈ Icc 0 t,
        E s ≤ 2 * a + ∫ u in 0..s, (2 * k u) * E u := by

      intro s hs

      have hh := hlocal s (hsub hs)
        (fun u hu => hpre u ⟨hu.1, hu.2.trans hs.2⟩)

      have heq :
          (∫ u in 0..s, (2 * k u) * E u) =
            2 * (∫ u in 0..s, k u * E u) := by
        simp only [mul_assoc, intervalIntegral.integral_const_mul]

      linarith only [hh, heq]

    have hg :=
      integral_gronwall E (fun s => 2 * k s)
        t (2 * a) ht.1 hE.continuousOn
        hk2 hk20 habsorb t ⟨ht.1, le_rfl⟩

    simpa only [intervalIntegral.integral_const_mul] using hg

  have hcap : ∀ t ∈ Icc 0 T,
      2 * a * Real.exp (2 * (∫ s in 0..t, k s)) ≤
        2 * a * Real.exp (2 * (∫ s in 0..T, k s)) := by

    intro t ht
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left
      (primitive_mono k T hk hk0 ht) (by norm_num)

  have hnostop : ∀ t ∈ Icc 0 T, E t < L := by
    intro t ht
    by_contra! hbad

    obtain ⟨b, hb, hbE, hbpre⟩ :=
      first_hit E L t ht.1 hE hstart hbad

    have hbT : b ∈ Icc 0 T :=
      ⟨hb.1, hb.2.trans ht.2⟩

    have hh := hprefix b hbT hbpre
    have hc := hcap b hbT

    linarith only [hh, hc, hbE, hgap]

  intro t ht

  refine ⟨hnostop t ht, hprefix t ht ?_⟩
  intro s hs
  exact (hnostop s ⟨hs.1, hs.2.trans ht.2⟩).le

/--
先固定 L，再令误差充分小。

a₀ 是独立于停止阈值 L 的主项，
r 是允许依赖 L 的小误差。
此引理保持原文第 743 行的参数选择顺序。
-/
theorem choose_error_margin
    (a₀ K L : ℝ)
    (hgap : 2 * a₀ * Real.exp (2 * K) < L) :
    ∃ δ > 0, ∀ r : ℝ, r ≤ δ →
      2 * (a₀ + r) * Real.exp (2 * K) < L := by

  let B := Real.exp (2 * K)
  have hB : 0 < B := Real.exp_pos _

  change 2 * a₀ * B < L at hgap

  let δ := (L - 2 * a₀ * B) / (4 * B)

  have hδ : 0 < δ := by
    dsimp only [δ]
    exact div_pos (sub_pos.mpr hgap) (by positivity)

  refine ⟨δ, hδ, ?_⟩
  intro r hr

  have hδeq : δ * (4 * B) = L - 2 * a₀ * B := by
    dsimp only [δ]
    field_simp [ne_of_gt hB]

  have hrB :=
    mul_le_mul_of_nonneg_right hr
      (show 0 ≤ 4 * B by positivity)

  change 2 * (a₀ + r) * B < L
  linarith only [hδeq, hrB, hgap]

end PDEControl.NS.IntegralBound
