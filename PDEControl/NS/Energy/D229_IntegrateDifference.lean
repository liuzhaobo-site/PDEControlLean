/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D227_AEPointEstimate
public import PDEControl.NS.Energy.D226_SlidingPrimitive
public import PDEControl.NS.Energy.D228_SquareWindows
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
open scoped Interval

set_option autoImplicit false

/-- Integrated amplitude estimate in oriented-integral notation.
The hypotheses are exactly the local integrability and two-time estimate;
no sliding-window inequality is assumed. -/
theorem d12_integrated_amplitude
    {a b s t h : ℝ} {E F G : ℝ → ℝ} {P : ℝ → Prop}
    (hE : IntegrableOn E (Ioc a b) volume)
    (hF2 : IntegrableOn (fun r => F r^2) (Ioc a b) volume)
    (hG2 : IntegrableOn (fun r => G r^2) (Ioc a b) volume)
    (hG : IntegrableOn G (Ioc a b) volume)
    (hP : ∀ᵐ r ∂(volume.restrict (Ioc a b)), P r)
    (henergy : ∀ x y : ℝ, P x → P y → a ≤ x → x ≤ y → y ≤ b →
      |E y-E x| ≤ (F x+F y)*(∫ z in Ioc x y, G z))
    (has : a ≤ s) (hst : s ≤ t) (htb : t+h ≤ b)
    (hh : 0 ≤ h) :
    |(∫ r in t..t+h, E r) - (∫ r in s..s+h, E r)| ≤
      h*(∫ r in s..t+h, 2*(F r)^2+(G r)^2) := by
  let U := d12Primitive a (fun z => G z^2)
  let A : ℝ → ℝ := fun r => h*(F r^2+F (r+h)^2)
  let B : ℝ → ℝ := fun r => U (r+h)-U r
  let J : ℝ → ℝ := fun r => E (r+h)-E r
  have hab : a ≤ b := by linarith
  have ht_b : t ≤ b := by linarith
  have hU : IntegrableOn U (Ioc a b) volume :=
    d12_primitive_integrable hab hG2 (fun r => sq_nonneg (G r))
  have hiA : IntervalIntegrable A volume s t :=
    ((d12_interval_integrable_sub hF2 has hst ht_b).add
      (d12_translate_integrable_local hF2 has hst htb hh)).const_mul h
  have hiB : IntervalIntegrable B volume s t :=
    (d12_translate_integrable_local hU has hst htb hh).sub
      (d12_interval_integrable_sub hU has hst ht_b)
  have hiJ : IntervalIntegrable J volume s t :=
    (d12_translate_integrable_local hE has hst htb hh).sub
      (d12_interval_integrable_sub hE has hst ht_b)
  have hAE : ∀ᵐ r ∂(volume.restrict (Ioc s t)), |J r| ≤ A r + B r := by
    simpa only [J, A, B, U] using
      (d12_ae_point_estimate hG hG2 hP henergy has htb hh)
  have hmono :
      (∫ r in s..t, |J r|) ≤ ∫ r in s..t, A r + B r := by
    simp only [intervalIntegral.integral_of_le hst]
    exact setIntegral_mono_ae_restrict hiJ.abs.1 (hiA.add hiB).1 hAE
  have hA : (∫ r in s..t, A r) ≤ h*(2*(∫ r in s..t+h, F r^2)) :=
    d12_two_square_windows hF2 has hst htb hh
  have hB : (∫ r in s..t, B r) ≤ h*(∫ r in s..t+h, G r^2) :=
    d12_sliding_primitive_bound hG2 (fun r => sq_nonneg (G r))
      has hst htb hh
  have hstH : s ≤ t+h := by linarith
  have hiFbig := d12_interval_integrable_sub hF2 has hstH htb
  have hiGbig := d12_interval_integrable_sub hG2 has hstH htb
  calc
    |(∫ r in t..t+h, E r)-(∫ r in s..s+h, E r)| =
        |∫ r in s..t, J r| := by
      exact congrArg abs (d12_window_difference hE has hst htb hh)
    _ ≤ ∫ r in s..t, |J r| :=
      intervalIntegral.abs_integral_le_integral_abs hst
    _ ≤ ∫ r in s..t, A r+B r := hmono
    _ = (∫ r in s..t, A r)+(∫ r in s..t, B r) :=
      intervalIntegral.integral_add hiA hiB
    _ ≤ h*(2*(∫ r in s..t+h, F r^2))+
        h*(∫ r in s..t+h, G r^2) := add_le_add hA hB
    _ = h*(∫ r in s..t+h, 2*(F r)^2+(G r)^2) := by
      rw [intervalIntegral.integral_add (hiFbig.const_mul 2) hiGbig,
          intervalIntegral.integral_const_mul]
      ring

end PDEControl.NS.Energy
