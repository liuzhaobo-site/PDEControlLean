/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D250_GoodTime
public import PDEControl.NS.Energy.D254_AnchoredAmplitude
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory Filter
set_option autoImplicit false

/-- Abstract Hilbert-valued amplitude estimate, constant 64.
    The norm bound M is used solely to establish scalar integrability;
    no dependence on M remains in the estimate. -/
theorem d13_hilbert_amplitude_64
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
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖u t-u s‖ ^ 2 ≤ 64*(∫ x in Ioc a b, F x ^ 2+G x ^ 2) := by
  obtain ⟨r, hr, hPr, hrgood⟩ := d13_exists_good_time hab hF2 hP
  have hr' : r ∈ Icc a b := ⟨le_of_lt hr.1, hr.2⟩
  have hanchor := d13_anchored_amplitude hab u hw hM F G P
    hF hG hF2 hG2 hFn hGn hP htest hr' hPr hrgood
  intro s hs t ht
  have h1 := hanchor s hs
  have h2 := hanchor t ht
  have htri := d13_distanceSq_pair_bound (u t) (u s) (u r)
  simp only [d13DistanceSq] at h1 h2
  linarith only [h1, h2, htri]

/-- Direct interface with the hypotheses and constant requested in D13. -/
theorem d13_hilbert_amplitude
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
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖u t-u s‖ ^ 2 ≤ 500*(∫ x in Ioc a b, F x ^ 2+G x ^ 2) := by
  intro s hs t ht
  have h := d13_hilbert_amplitude_64 hab u hw hM F G P
    hF hG hF2 hG2 hFn hGn hP htest s hs t ht
  have hq : 0 ≤ ∫ x in Ioc a b, F x ^ 2+G x ^ 2 :=
    integral_nonneg (fun x => add_nonneg (sq_nonneg (F x)) (sq_nonneg (G x)))
  linarith only [h, hq]

end PDEControl.NS.Energy
