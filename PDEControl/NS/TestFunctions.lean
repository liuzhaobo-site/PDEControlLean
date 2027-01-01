/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace PDEControl.NS.TestFunctions

open Set Function MeasureTheory
open scoped ContDiff Topology Interval

/-- Smooth tests whose topological support is compact and strictly interior. -/
def d20Test (a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ioo a b

theorem d20_test_zero_outside {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : d20Test a b φ) {x : ℝ} (hx : x ∉ Ioo a b) :
    φ x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  exact fun hs => hx (hφ.2.2 hs)

theorem d20_test_endpoints {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : d20Test a b φ) :
    φ a = 0 ∧ φ b = 0 := by
  exact ⟨d20_test_zero_outside hφ (by simp),
    d20_test_zero_outside hφ (by simp)⟩

theorem d20_test_integrable {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : d20Test a b φ) : Integrable φ volume :=
  hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1

/-- Multiplication by an interior test is globally integrable even if the
    other factor is only continuous on the closed interval. -/
theorem d20_test_pair_integrable {a b : ℝ} {w ψ : ℝ → ℝ}
    (hab : a ≤ b) (hw : ContinuousOn w (Icc a b))
    (hψ : d20Test a b ψ) :
    Integrable (fun x => w x * ψ x) volume := by
  have hi : IntervalIntegrable (fun x => w x * ψ x) volume a b :=
    (hw.mul hψ.1.continuous.continuousOn).intervalIntegrable_of_Icc hab
  apply hi.1.integrable_of_forall_notMem_eq_zero
  intro x hx
  have hn : x ∉ Ioo a b := fun hh => hx ⟨hh.1, hh.2.le⟩
  rw [d20_test_zero_outside hψ hn, mul_zero]

theorem d20_test_pair_interval_eq_global {a b : ℝ} {w ψ : ℝ → ℝ}
    (hψ : d20Test a b ψ) :
    (∫ x in a..b, w x * ψ x) = ∫ x, w x * ψ x := by
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro x hx
  have hx' : x ∈ Ioo a b := by
    by_contra hn
    have hzero := d20_test_zero_outside hψ hn
    change w x * ψ x ≠ 0 at hx
    exact hx (by rw [hzero, mul_zero])
  exact ⟨hx'.1, hx'.2.le⟩

end PDEControl.NS.TestFunctions
