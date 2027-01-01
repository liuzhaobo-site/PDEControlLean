/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D222_AETranslate
public import PDEControl.NS.Energy.D224_YoungWindow
public import PDEControl.NS.Energy.D225_Primitive
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
open scoped Interval

set_option autoImplicit false

/-- Use the original two-time estimate at the actual two translated good
times.  All local integral bounds are derived from the stated integrability. -/
theorem d12_ae_point_estimate
    {a b s t h : ℝ} {E F G : ℝ → ℝ} {P : ℝ → Prop}
    (hG : IntegrableOn G (Ioc a b) volume)
    (hG2 : IntegrableOn (fun r => G r ^ 2) (Ioc a b) volume)
    (hP : ∀ᵐ r ∂(volume.restrict (Ioc a b)), P r)
    (henergy : ∀ x y : ℝ, P x → P y → a ≤ x → x ≤ y → y ≤ b →
      |E y-E x| ≤ (F x+F y)*(∫ z in Ioc x y, G z))
    (has : a ≤ s) (htb : t+h ≤ b) (hh : 0 ≤ h) :
    ∀ᵐ r ∂(volume.restrict (Ioc s t)),
      |E (r+h)-E r| ≤
        h*(F r^2+F (r+h)^2) +
          (d12Primitive a (fun z => G z^2) (r+h) -
           d12Primitive a (fun z => G z^2) r) := by
  filter_upwards [d12_ae_good_pair hP has htb hh,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc : MeasurableSet (Ioc s t))]
      with r hp hr
  have har : a ≤ r := has.trans hr.1.le
  have hrr : r ≤ r+h := by linarith
  have hrb : r+h ≤ b := by linarith [hr.2]
  have he := henergy r (r+h) hp.1 hp.2 har hrr hrb
  rw [← intervalIntegral.integral_of_le hrr] at he
  have hy := d12_young_window (F r) (F (r+h)) hh
    (d12_interval_integrable_sub hG har hrr hrb)
    (d12_interval_integrable_sub hG2 har hrr hrb)
  have hinc := d12_primitive_increment hG2 har hrr hrb
  rw [hinc]
  exact he.trans hy

end PDEControl.NS.Energy
