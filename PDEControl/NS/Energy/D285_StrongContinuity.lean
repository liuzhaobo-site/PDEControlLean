/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D284_D13PrimitiveControl
public import PDEControl.NS.Energy.D283_MetricContinuity
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory Filter
set_option autoImplicit false

/-- Main D14 result: strong continuity on the entire closed interval.
    The assumptions are exactly those of D13. In particular no strong
    measurability, continuity, or norm continuity of u is assumed. -/
theorem d14_hilbert_strong_continuousOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {a b M : ℝ} (hab : a < b) (u : ℝ → H)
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
    ContinuousOn u (Icc a b) := by
  let q : ℝ → ℝ := fun x => F x ^ 2 + G x ^ 2
  have hq : IntegrableOn q (Ioc a b) volume := hF2.add hG2
  have hA : ContinuousOn (d14Primitive a q) (Icc a b) :=
    d14_primitive_continuousOn hab.le hq
  have hmod : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      dist (u t) (u s) ^ 2 ≤
        64 * |d14Primitive a q t - d14Primitive a q s| :=
    d14_hilbert_primitive_control hab u hw hM F G P
      hF hG hF2 hG2 hFn hGn hP htest
  exact d14_continuousOn_of_sq_dist_control
    (by norm_num : (0 : ℝ) < 64) hA hmod

/-- Interface with the original weak-test hypotheses written explicitly. -/
theorem d14_strong_continuousOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {a b M : ℝ} (hab : a < b) (u : ℝ → H)
    (hw : ∀ L : H →L[ℝ] ℝ,
      ContinuousOn (fun t => L (u t)) (Icc a b))
    (hM : ∀ x ∈ Icc a b, ‖u x‖ ≤ M)
    (F G : ℝ → ℝ) (P : ℝ → Prop)
    (hF : IntegrableOn F (Ioc a b) volume)
    (hG : IntegrableOn G (Ioc a b) volume)
    (hF2 : IntegrableOn (fun x => F x ^ 2) (Ioc a b) volume)
    (hG2 : IntegrableOn (fun x => G x ^ 2) (Ioc a b) volume)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x)
    (hP : ∀ᵐ x ∂(volume.restrict (Ioc a b)), P x)
    (htest : ∀ r s t : ℝ, r ∈ Icc a b → s ∈ Icc a b → t ∈ Icc a b →
      P r → s ≤ t →
      |inner ℝ (u r) (u t-u s)| ≤ F r*(∫ x in Ioc s t, G x)) :
    ContinuousOn u (Icc a b) := by
  exact d14_hilbert_strong_continuousOn hab u hw hM F G P
    hF hG hF2 hG2 hFn hGn hP htest

end PDEControl.NS.Energy
