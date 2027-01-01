/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr

public import PDEControl.Domain.D.ModeDensity

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace NoSlip.Kinematic

set_option maxHeartbeats 2000000

-- ============================================================
-- D2.10. 非负 Lebesgue 积分与单模态实积分的桥梁
--
-- 使用 ENNReal 保留无穷能量，不允许发散实级数
-- 因 tsum 的默认值而被错误当成零能量。
-- ============================================================

theorem modeDensity_integrable_measure
    (k : ℝ) {f : ℝ → ℝ}
    (hf : ScalarH1 f) :
    Integrable (modeDensity k f) timeMeasure := by
  exact (modeDensity_integrable k hf).1

theorem modeDensity_aemeasurable
    (k : ℝ) {f : ℝ → ℝ}
    (hf : ScalarH1 f) :
    AEMeasurable
      (fun t => ENNReal.ofReal (modeDensity k f t))
      timeMeasure := by

  have hi :=
    modeDensity_integrable_measure k hf

  exact hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal

theorem modeEnergy_ofReal
    (k : ℝ) {f : ℝ → ℝ}
    (hf : ScalarH1 f) :
    ENNReal.ofReal (modeEnergy k f) =
      ∫⁻ t, ENNReal.ofReal (modeDensity k f t)
        ∂timeMeasure := by

  unfold modeEnergy

  rw [intervalIntegral.integral_of_le
    (show (0 : ℝ) ≤ 1 by norm_num)]

  exact ofReal_integral_eq_lintegral_ofReal
    (modeDensity_integrable_measure k hf)
    (ae_of_all timeMeasure
      (fun t => modeDensity_nonneg k f t))

-- ============================================================
-- D2.11. 真正的无穷谱能量：先求无穷和，再积分
-- ============================================================

def spectralDensity
    (k : ℕ → ℝ)
    (f : ℕ → ℝ → ℝ)
    (t : ℝ) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (modeDensity (k j) (f j) t)

def spectralEnergy
    (k : ℕ → ℝ)
    (f : ℕ → ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t, spectralDensity k f t ∂timeMeasure

theorem spectralDensity_aemeasurable
    (k : ℕ → ℝ)
    (f : ℕ → ℝ → ℝ)
    (hf : ∀ j, ScalarH1 (f j)) :
    AEMeasurable (spectralDensity k f) timeMeasure := by

  unfold spectralDensity

  exact AEMeasurable.tsum
    (fun j => modeDensity_aemeasurable (k j) (hf j))

-- ============================================================
-- D2.12. Tonelli：非负谱能量允许交换无穷和与积分
-- ============================================================

theorem spectralEnergy_tsum
    (k : ℕ → ℝ)
    (f : ℕ → ℝ → ℝ)
    (hf : ∀ j, ScalarH1 (f j)) :
    spectralEnergy k f =
      ∑' j, ENNReal.ofReal (modeEnergy (k j) (f j)) := by

  unfold spectralEnergy spectralDensity

  calc
    (∫⁻ t,
      ∑' j, ENNReal.ofReal (modeDensity (k j) (f j) t)
      ∂timeMeasure) =
        ∑' j, ∫⁻ t,
          ENNReal.ofReal (modeDensity (k j) (f j) t)
          ∂timeMeasure := by

      exact lintegral_tsum
        (fun j =>
          modeDensity_aemeasurable (k j) (hf j))

    _ = ∑' j, ENNReal.ofReal
          (modeEnergy (k j) (f j)) := by
      apply tsum_congr
      intro j
      exact (modeEnergy_ofReal (k j) (hf j)).symm

-- ============================================================
-- D2.13. 非负实数级数与 ENNReal 有限和的等价性
-- ============================================================

theorem summable_of_ennreal_sum_finite
    {ι : Type*} (a : ι → ℝ)
    (ha : ∀ j, 0 ≤ a j)
    (hfin :
      (∑' j, ENNReal.ofReal (a j)) ≠ ⊤) :
    Summable a := by

  have hs :=
    ENNReal.summable_toReal hfin

  have heq :
      (fun j => (ENNReal.ofReal (a j)).toReal) = a := by
    funext j
    exact ENNReal.toReal_ofReal (ha j)

  rw [heq] at hs

  exact hs

theorem summable_iff_ennreal_sum_finite
    {ι : Type*} (a : ι → ℝ)
    (ha : ∀ j, 0 ≤ a j) :
    Summable a ↔
      (∑' j, ENNReal.ofReal (a j)) ≠ ⊤ := by

  constructor

  · intro hs
    exact hs.tsum_ofReal_ne_top

  · intro hfin
    exact summable_of_ennreal_sum_finite a ha hfin

-- ============================================================
-- D2.14. 总谱能量有限 iff 单模态能量可和
-- ============================================================

theorem spectralEnergy_finite_iff
    (k : ℕ → ℝ)
    (f : ℕ → ℝ → ℝ)
    (hf : ∀ j, ScalarH1 (f j)) :
    spectralEnergy k f ≠ ⊤ ↔
      Summable (fun j => modeEnergy (k j) (f j)) := by

  rw [spectralEnergy_tsum k f hf]

  exact
    (summable_iff_ennreal_sum_finite
      (fun j => modeEnergy (k j) (f j))
      (fun j => modeEnergy_nonneg (k j) (f j))).symm

-- ============================================================
-- D2.15. 有限谱能量推出 a.e. 模态平方可和
--
-- 从真实时间积分有限推出几乎处处的空间正则性，
-- 而非直接假定逐时刻的谱系数可和。
-- ============================================================

theorem spectralDensity_finite_ae
    (k : ℕ → ℝ)
    (f : ℕ → ℝ → ℝ)
    (hf : ∀ j, ScalarH1 (f j))
    (hE : spectralEnergy k f ≠ ⊤) :
    ∀ᵐ t ∂timeMeasure, spectralDensity k f t < ⊤ := by

  exact ae_lt_top'
    (spectralDensity_aemeasurable k f hf) hE

theorem spectral_modes_summable_ae
    (k : ℕ → ℝ)
    (f : ℕ → ℝ → ℝ)
    (hf : ∀ j, ScalarH1 (f j))
    (hE : spectralEnergy k f ≠ ⊤) :
    ∀ᵐ t ∂timeMeasure,
      Summable (fun j => (deriv (f j) t) ^ 2) ∧
      Summable (fun j => (k j) ^ 2 * (f j t) ^ 2) := by

  filter_upwards [spectralDensity_finite_ae k f hf hE]
    with t ht

  have hs :
      Summable (fun j => modeDensity (k j) (f j) t) := by

    apply summable_of_ennreal_sum_finite

    · intro j
      exact modeDensity_nonneg (k j) (f j) t

    · exact ne_of_lt ht

  constructor

  · exact Summable.of_nonneg_of_le
      (fun j => sq_nonneg _)
      (fun j => by
        unfold modeDensity
        have h :
            0 ≤ (k j) ^ 2 * (f j t) ^ 2 :=
          mul_nonneg (sq_nonneg _) (sq_nonneg _)
        linarith)
      hs

  · exact Summable.of_nonneg_of_le
      (fun j => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun j => by
        unfold modeDensity
        linarith [sq_nonneg (deriv (f j) t)])
      hs

end NoSlip.Kinematic
end
