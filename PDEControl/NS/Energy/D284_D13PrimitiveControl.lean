/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D282_UnorderedAmplitude
public import PDEControl.NS.Energy.D256_LocalAmplitude
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory Filter
set_option autoImplicit false

/-- The symmetric modulus is obtained by invoking the actual D13 theorem
    with its original hypotheses, including at either endpoint. -/
theorem d14_hilbert_primitive_control
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {a b M : ℝ} (_hab : a < b) (u : ℝ → H)
    (hw : d13WeakContinuousOn u (Icc a b))
    (hM : ∀ x ∈ Icc a b, ‖u x‖ ≤ M)
    (F G : ℝ → ℝ) (P : ℝ → Prop)
    (hF : IntegrableOn F (Ioc a b) volume)
    (hG : IntegrableOn G (Ioc a b) volume)
    (hF2 : IntegrableOn (fun x => F x ^ 2) (Ioc a b) volume)
    (hG2 : IntegrableOn (fun x => G x ^ 2) (Ioc a b) volume)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x)
    (hP : ∀ᵐ x ∂(volume.restrict (Ioc a b)), P x)
    (htest : d13TestEstimate a b u F G P) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      dist (u t) (u s) ^ 2 ≤
        64 * |d14Primitive a (fun x => F x ^ 2 + G x ^ 2) t -
          d14Primitive a (fun x => F x ^ 2 + G x ^ 2) s| := by
  have hq : IntegrableOn (fun x => F x ^ 2 + G x ^ 2)
      (Ioc a b) volume := hF2.add hG2
  apply d14_primitive_control_of_ordered (by norm_num : (0 : ℝ) ≤ 64) hq
  intro s t has hst htb
  simpa only [dist_eq_norm] using
    (d13_local_amplitude_64 u hw hM F G P
      hF hG hF2 hG2 hFn hGn hP htest has hst htb)

end PDEControl.NS.Energy
