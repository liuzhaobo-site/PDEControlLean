/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D220_IntervalRestriction
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
open scoped Interval

set_option autoImplicit false

/-- Both endpoints of a sliding interval are good a.e.  No measurability
assumption on P is needed.  The global implication is transported by
translation invariance of the Lebesgue a.e. filter. -/
theorem d12_ae_good_pair
    {a b s t h : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂(volume.restrict (Ioc a b)), P r)
    (has : a ≤ s) (htb : t+h ≤ b) (hh : 0 ≤ h) :
    ∀ᵐ r ∂(volume.restrict (Ioc s t)), P r ∧ P (r+h) := by
  have hp : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioc a b → P r :=
    (ae_restrict_iff' measurableSet_Ioc).mp hP
  have hph : ∀ᵐ r ∂(volume : Measure ℝ),
      r+h ∈ Ioc a b → P (r+h) :=
    (eventually_add_right_iff (volume : Measure ℝ) h).mpr hp
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [hp, hph] with r hr hrh
  intro hmem
  have h1 : r ∈ Ioc a b := ⟨lt_of_le_of_lt has hmem.1, by
    linarith [hmem.2]⟩
  have h2 : r+h ∈ Ioc a b := ⟨by linarith [h1.1],
    by linarith [hmem.2]⟩
  exact ⟨hr h1, hrh h2⟩

end PDEControl.NS.Energy
