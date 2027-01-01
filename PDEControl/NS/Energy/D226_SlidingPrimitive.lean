/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D223_WindowIdentity
public import PDEControl.NS.Energy.D225_Primitive
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
open scoped Interval

set_option autoImplicit false

/-- The integrated sliding increment of a nonnegative primitive is at most
h times its total increment over (s,t+h].  This proof uses the window
identity, not an unproved Fubini or differentiation step. -/
theorem d12_sliding_primitive_bound
    {a b s t h : ℝ} {q : ℝ → ℝ}
    (hq : IntegrableOn q (Ioc a b) volume)
    (hn : ∀ r, 0 ≤ q r)
    (has : a ≤ s) (hst : s ≤ t) (htb : t+h ≤ b)
    (hh : 0 ≤ h) :
    (∫ r in s..t, d12Primitive a q (r+h) - d12Primitive a q r) ≤
      h * (∫ r in s..t+h, q r) := by
  let U := d12Primitive a q
  have hab : a ≤ b := by linarith
  have hss : s ≤ s+h := by linarith
  have htt : t ≤ t+h := by linarith
  have hshtb : s+h ≤ b := by linarith
  have hU : IntegrableOn U (Ioc a b) volume :=
    d12_primitive_integrable hab hq hn
  have hm : MonotoneOn U (Icc a b) := d12_primitive_monotone hq hn
  have hiS := d12_interval_integrable_sub hU has hss hshtb
  have hiT := d12_interval_integrable_sub hU (has.trans hst) htt htb
  have hcs : IntervalIntegrable (fun _ : ℝ => U s) volume s (s+h) :=
    intervalIntegrable_const
  have hct : IntervalIntegrable (fun _ : ℝ => U (t+h)) volume t (t+h) :=
    intervalIntegrable_const
  have hslo :
      (∫ _ : ℝ in s..s+h, U s) ≤ ∫ r in s..s+h, U r := by
    apply intervalIntegral.integral_mono_on hss hcs hiS
    intro r hr
    exact hm ⟨has, by linarith⟩
      ⟨has.trans hr.1, hr.2.trans hshtb⟩ hr.1
  have hthi :
      (∫ r in t..t+h, U r) ≤ ∫ _ : ℝ in t..t+h, U (t+h) := by
    apply intervalIntegral.integral_mono_on htt hiT hct
    intro r hr
    exact hm ⟨by linarith [hr.1], hr.2.trans htb⟩
      ⟨by linarith, htb⟩ hr.2
  have he : U (t+h) - U s = ∫ r in s..t+h, q r :=
    d12_primitive_increment hq has (by linarith) htb
  change (∫ r in s..t, U (r+h)-U r) ≤ _
  calc
    (∫ r in s..t, U (r+h)-U r) =
        (∫ r in t..t+h, U r) - (∫ r in s..s+h, U r) :=
      (d12_window_difference hU has hst htb hh).symm
    _ ≤ (∫ _ : ℝ in t..t+h, U (t+h)) -
        (∫ _ : ℝ in s..s+h, U s) := sub_le_sub hthi hslo
    _ = h*(U (t+h)-U s) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ = h*(∫ r in s..t+h, q r) := by rw [he]

end PDEControl.NS.Energy
