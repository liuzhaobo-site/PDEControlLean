/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open Set
set_option autoImplicit false

/-- The actual mathlib absolute-continuity predicate is stable under
    domination of all two-point distances. The proof uses its finite,
    disjoint-interval epsilon-delta characterization. -/
theorem d19_ac_of_dist_domination
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {a b : ℝ} {f : ℝ → X} {A : ℝ → Y}
    (hA : AbsolutelyContinuousOnInterval A a b)
    (hdom : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc a b,
      dist (f s) (f t) ≤ dist (A s) (A t)) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOnInterval_iff] at hA ⊢
  intro ε hε
  obtain ⟨δ, hδ, hcontrol⟩ := hA ε hε
  refine ⟨δ, hδ, ?_⟩
  intro I hI hlength
  have hsum := hcontrol I hI hlength
  apply lt_of_le_of_lt _ hsum
  apply Finset.sum_le_sum
  intro i hi
  exact hdom (I.2 i).1 (hI.1 i hi).1
    (I.2 i).2 (hI.1 i hi).2

/-- An ordered increment bound by a monotone absolutely continuous
    real primitive implies absolute continuity. Covers K=0 as well. -/
theorem d19_ac_of_monotone_control
    {X : Type*} [PseudoMetricSpace X]
    {a b K : ℝ} {f : ℝ → X} {A : ℝ → ℝ}
    (hab : a ≤ b) (hK : 0 ≤ K)
    (hA : AbsolutelyContinuousOnInterval A a b)
    (hmono : MonotoneOn A (Icc a b))
    (horder : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      dist (f t) (f s) ≤ K * (A t - A s)) :
    AbsolutelyContinuousOnInterval f a b := by
  apply d19_ac_of_dist_domination (A := fun z => K * A z)
    (hA.const_mul K)
  intro s hs t ht
  rw [uIcc_of_le hab] at hs ht

  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hK]
  rcases le_total s t with hst | hts
  · rw [dist_comm (f s) (f t), abs_sub_comm (A s) (A t),
      abs_of_nonneg (sub_nonneg.mpr (hmono hs ht hst))]
    exact horder s hs t ht hst
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono ht hs hts))]
    exact horder t ht s hs hts

end PDEControl.NS.Energy
