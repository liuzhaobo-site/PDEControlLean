/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
open scoped Interval ENNReal
set_option autoImplicit false

theorem d13_Ioc_const_integrable {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    IntegrableOn (fun _ : ℝ => c) (Ioc a b) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 intervalIntegrable_const

theorem d13_Ioc_const_integral {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    (∫ _ in Ioc a b, c) = (b - a) * c := by
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const]
  simp only [smul_eq_mul]

theorem d13_Ioc_ae_mem_Icc (a b : ℝ) :
    ∀ᵐ x ∂(volume.restrict (Ioc a b)), x ∈ Icc a b := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  exact ⟨le_of_lt hx.1, hx.2⟩

theorem d13_Ioc_not_ae_false {a b : ℝ} (hab : a < b) :
    ¬ (∀ᵐ _ : ℝ ∂(volume.restrict (Ioc a b)), False) := by
  intro h
  have hz : (volume : Measure ℝ) (Ioc a b) = 0 := by
    have he := ae_iff.mp h
    simpa using he
  rw [Real.volume_Ioc] at hz
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))) hz

/-- Genuine monotonicity of the set integral for a nonnegative integrand. -/
theorem d13_Ioc_integral_mono
    {a b s t : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc a b) volume)
    (hn : ∀ x, 0 ≤ g x) (has : a ≤ s) (htb : t ≤ b) :
    (∫ x in Ioc s t, g x) ≤ ∫ x in Ioc a b, g x := by
  apply setIntegral_mono_set hg (ae_of_all _ hn)
  exact ae_of_all _ (fun x hx => Ioc_subset_Ioc has htb hx)

end PDEControl.NS.Energy
