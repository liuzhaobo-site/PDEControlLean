/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D280_Primitive
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory
open scoped Interval
set_option autoImplicit false

/-- The identity holds also when s=t, with no endpoint regularity of q. -/
theorem d14_primitive_sub
    {a b s t : ℝ} {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioc a b) volume)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    d14Primitive a q t - d14Primitive a q s =
      ∫ x in Ioc s t, q x := by
  have hasInt : IntervalIntegrable q volume a s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le has).2
      (hq.mono_set (Ioc_subset_Ioc le_rfl (hst.trans htb)))
  have hstInt : IntervalIntegrable q volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
      (hq.mono_set (Ioc_subset_Ioc has htb))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hasInt hstInt
  rw [intervalIntegral.integral_of_le hst] at hadd
  unfold d14Primitive
  linarith only [hadd]

end PDEControl.NS.Energy
