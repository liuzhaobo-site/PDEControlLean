/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D285_StrongContinuity
public import PDEControl.NS.Energy.D453_ACDomination
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory
open scoped Interval
set_option autoImplicit false

/-- The oriented primitive of an integrable function is absolutely continuous
    on the closed interval. -/
theorem d19_primitive_absolutelyContinuous
    {a b : ℝ} {q : ℝ → ℝ} (hab : a ≤ b)
    (hq : IntegrableOn q (Ioc a b) volume) :
    AbsolutelyContinuousOnInterval (d14Primitive a q) a b := by
  have hi : IntervalIntegrable q volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hq
  have ha : a ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    exact ⟨le_rfl, hab⟩
  exact hi.absolutelyContinuousOnInterval_intervalIntegral ha

/-- Nonnegative integrands give a monotone primitive. -/
theorem d19_primitive_monotoneOn
    {a b : ℝ} {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioc a b) volume)
    (hn : ∀ x, 0 ≤ q x) :
    MonotoneOn (d14Primitive a q) (Icc a b) := by
  intro s hs t ht hst
  have heq := d14_primitive_sub hq hs.1 hst ht.2
  have hnI : 0 ≤ ∫ x in Ioc s t, q x :=
    integral_nonneg hn
  apply sub_nonneg.mp
  rw [heq]
  exact hnI

/-- Direct interface for an ordered integral increment bound. The
    function f itself need not be assumed continuous or measurable. -/
theorem d19_ac_of_integral_increments
    {X : Type*} [PseudoMetricSpace X]
    {a b K : ℝ} {f : ℝ → X} {q : ℝ → ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hq : IntegrableOn q (Ioc a b) volume)
    (hn : ∀ x, 0 ≤ q x)
    (horder : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b →
      dist (f t) (f s) ≤ K * (∫ x in Ioc s t, q x)) :
    AbsolutelyContinuousOnInterval f a b := by
  apply d19_ac_of_monotone_control (A := d14Primitive a q)
    hab hK (d19_primitive_absolutelyContinuous hab hq)
    (d19_primitive_monotoneOn hq hn)
  intro s hs t ht hst
  rw [d14_primitive_sub hq hs.1 hst ht.2]
  exact horder s t hs.1 hst ht.2

end PDEControl.NS.Energy
