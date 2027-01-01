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

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace NoSlip.Kinematic

set_option maxHeartbeats 2000000

-- ============================================================
-- D2.01. 基础定义：单模态能量与时间测度
-- ============================================================

def timeMeasure : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) 1)

def modeDensity (k : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv f t) ^ 2 + k ^ 2 * (f t) ^ 2

def modeEnergy (k : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, modeDensity k f t

def ScalarH1 (f : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval f 0 1 ∧
  IntervalIntegrable
    (fun t => (deriv f t) ^ 2) volume 0 1

theorem modeDensity_nonneg
    (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    0 ≤ modeDensity k f t := by
  unfold modeDensity
  positivity

theorem modeEnergy_nonneg
    (k : ℝ) (f : ℝ → ℝ) :
    0 ≤ modeEnergy k f := by
  unfold modeEnergy
  apply intervalIntegral.integral_nonneg
    (show (0 : ℝ) ≤ 1 by norm_num)
  intro t _
  exact modeDensity_nonneg k f t

theorem ScalarH1.square_integrable
    {f : ℝ → ℝ} (hf : ScalarH1 f) :
    IntervalIntegrable
      (fun t => (f t) ^ 2) volume 0 1 := by
  exact (hf.1.continuousOn.pow 2).intervalIntegrable

theorem modeDensity_integrable
    (k : ℝ) {f : ℝ → ℝ}
    (hf : ScalarH1 f) :
    IntervalIntegrable (modeDensity k f) volume 0 1 := by
  exact hf.2.add (hf.square_integrable.const_mul (k ^ 2))

end NoSlip.Kinematic
end
