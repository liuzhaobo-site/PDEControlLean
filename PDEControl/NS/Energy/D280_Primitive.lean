/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory
open scoped Interval
set_option autoImplicit false

/-- The oriented primitive. Only integrability on the original interval
    is needed for its continuity on that interval. -/
noncomputable def d14Primitive (a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in a..t, q x

theorem d14_primitive_continuousOn
    {a b : ℝ} {q : ℝ → ℝ} (hab : a ≤ b)
    (hq : IntegrableOn q (Ioc a b) volume) :
    ContinuousOn (d14Primitive a q) (Icc a b) := by
  have hi : IntervalIntegrable q volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hq
  have ha : a ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    exact ⟨le_rfl, hab⟩
  have hc := intervalIntegral.continuousOn_primitive_interval' hi ha
  rw [uIcc_of_le hab] at hc
  exact hc

theorem d14_primitive_eq_setIntegral
    {a t : ℝ} {q : ℝ → ℝ} (hat : a ≤ t) :
    d14Primitive a q t = ∫ x in Ioc a t, q x := by
  exact intervalIntegral.integral_of_le hat

end PDEControl.NS.Energy
