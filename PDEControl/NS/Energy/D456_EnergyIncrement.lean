/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D450_EnergyAlgebra
public import PDEControl.NS.Energy.D452_Average
public import PDEControl.NS.Energy.D454_PrimitiveAC
public import PDEControl.NS.Energy.D455_AnchorBudget
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory Filter
set_option autoImplicit false

/-- The D284 assumptions yield a scalar norm-square increment estimate,
    stronger than the requested constant 130.

    For almost every r in Ioc s t, use u(r) as the test vector.
    Integrated Young bounds the pairing, while the two distances use
    disjoint pieces of the D14 primitive budget. Average over r. -/
theorem d19_hilbert_energy_increment_65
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
    ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b →
      |‖u t‖ ^ 2 - ‖u s‖ ^ 2| ≤
        65 * (∫ x in Ioc s t, F x ^ 2 + G x ^ 2) := by
  let q : ℝ → ℝ := fun x => F x ^ 2 + G x ^ 2
  let A : ℝ → ℝ := d14Primitive a q
  have hq : IntegrableOn q (Ioc a b) volume := hF2.add hG2
  have hqn : ∀ x, 0 ≤ q x := by
    intro x
    exact add_nonneg (sq_nonneg (F x)) (sq_nonneg (G x))
  have hA : MonotoneOn A (Icc a b) :=
    d19_primitive_monotoneOn hq hqn
  have hmod : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      dist (u t) (u s) ^ 2 ≤ 64 * |A t - A s| :=
    d14_hilbert_primitive_control hab u hw hM F G P
      hF hG hF2 hG2 hFn hGn hP htest
  intro s t has hst htb
  rcases lt_or_eq_of_le hst with hlt | heq
  · have hs : s ∈ Icc a b := ⟨has, hst.trans htb⟩
    have ht : t ∈ Icc a b := ⟨has.trans hst, htb⟩
    have hsub : Ioc s t ⊆ Ioc a b := Ioc_subset_Ioc has htb
    have hPlocal : ∀ᵐ r ∂(volume.restrict (Ioc s t)), P r :=
      ae_restrict_of_ae_restrict_of_subset hsub hP
    have hGloc : IntegrableOn G (Ioc s t) volume := hG.mono_set hsub
    have hF2loc : IntegrableOn (fun x => F x ^ 2) (Ioc s t) volume :=
      hF2.mono_set hsub
    have hG2loc : IntegrableOn (fun x => G x ^ 2) (Ioc s t) volume :=
      hG2.mono_set hsub
    let Q : ℝ := ∫ x in Ioc s t, q x
    let J : ℝ := ∫ x in Ioc s t, G x ^ 2
    have hAsub : A t - A s = Q :=
      d14_primitive_sub hq has hst htb
    have hpoint : ∀ᵐ r ∂(volume.restrict (Ioc s t)),
        |‖u t‖ ^ 2 - ‖u s‖ ^ 2| ≤
          (t - s) * (F r ^ 2) + (J + 64 * Q) := by
      filter_upwards [hPlocal, ae_restrict_mem (μ := volume) measurableSet_Ioc]
        with r hPr hr
      have hrcc : r ∈ Icc a b :=
        ⟨has.trans (le_of_lt hr.1), hr.2.trans htb⟩
      have hd := d19_two_anchor_distances hA hmod
        hs hrcc ht (le_of_lt hr.1) hr.2
      rw [hAsub] at hd
      have hpair :
          ‖u t - u r‖ ^ 2 + ‖u s - u r‖ ^ 2 ≤ 64 * Q := by
        simpa only [dist_eq_norm] using hd
      have hp := htest r s t hrcc hs ht hPr hst
      have hyoung := d19_twice_mul_integral_le hst (F r) hGloc hG2loc
      change 2 * F r * (∫ x in Ioc s t, G x) ≤
        (t - s) * F r ^ 2 + J at hyoung
      calc
        _ ≤ 2 * |inner ℝ (u r) (u t - u s)| +
            (‖u t - u r‖ ^ 2 + ‖u s - u r‖ ^ 2) :=
          d19_sq_norm_increment_bound (u t) (u s) (u r)
        _ ≤ 2 * (F r * (∫ x in Ioc s t, G x)) + 64 * Q :=
          add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num)) hpair
        _ ≤ _ := by nlinarith only [hyoung]
    have havg := d19_average_constant_le hlt hF2loc hpoint
    have hQsplit : Q = (∫ x in Ioc s t, F x ^ 2) + J := by
      exact integral_add hF2loc hG2loc
    change |‖u t‖ ^ 2 - ‖u s‖ ^ 2| ≤ 65 * Q
    linarith only [havg, hQsplit]
  · subst t
    simp

end PDEControl.NS.Energy
