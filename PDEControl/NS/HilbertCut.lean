/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr

public import PDEControl.NS.WeightedSeries

@[expose] public section

open Set Filter
open scoped Topology BigOperators InnerProductSpace

namespace PDEControl.NS.Cutoff

noncomputable section

set_option maxHeartbeats 2000000

section HilbertSpectralCut

variable {κ H V : Type*}

variable [DecidableEq κ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def spectralEnergy
    (b : HilbertBasis κ ℝ H)
    (x : H)
    (k : κ) : ℝ :=
  (inner ℝ (b k) x)^2

omit [DecidableEq κ] in

theorem spectralEnergy_hasSum
    (b : HilbertBasis κ ℝ H)
    (x : H) :
    HasSum (spectralEnergy b x) (‖x‖^2) := by

  have heq :
      spectralEnergy b x =
        (fun k => inner ℝ x (b k) * inner ℝ (b k) x) := by
    funext k
    unfold spectralEnergy
    rw [pow_two, real_inner_comm (b k) x]

  rw [heq, ← real_inner_self_eq_norm_sq]

  exact b.hasSum_inner_mul_inner x x

omit [DecidableEq κ] in
theorem spectralEnergy_summable
    (b : HilbertBasis κ ℝ H)
    (x : H) :
    Summable (spectralEnergy b x) :=
  (spectralEnergy_hasSum b x).summable

omit [DecidableEq κ] in
theorem spectralEnergy_tsum
    (b : HilbertBasis κ ℝ H)
    (x : H) :
    (∑' k, spectralEnergy b x k) = ‖x‖^2 :=
  (spectralEnergy_hasSum b x).tsum_eq

def finiteCut
    (b : HilbertBasis κ ℝ H)
    (v : κ → V)
    (s : Finset κ) :
    H →L[ℝ] V :=
  ∑ k ∈ s, (innerSL ℝ (b k)).smulRight (v k)

omit [DecidableEq κ] in
theorem finiteCut_apply
    (b : HilbertBasis κ ℝ H)
    (v : κ → V)
    (s : Finset κ)
    (x : H) :
    finiteCut b v s x =
      ∑ k ∈ s, inner ℝ (b k) x • v k := by

  simp only [finiteCut, sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

theorem finiteCut_coeff
    (b : HilbertBasis κ ℝ H)
    (s : Finset κ)
    (x : H)
    (k : κ) :
    inner ℝ (b k)
        (finiteCut b (fun j => b j) s x) =
      if k ∈ s then inner ℝ (b k) x else 0 := by

  rw [finiteCut_apply, inner_sum]

  simp_rw [real_inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal]

  by_cases hk : k ∈ s

  · rw [ite_eq_left hk]

    calc
      (∑ j ∈ s, inner ℝ (b j) x *
          (if k = j then 1 else 0))
          = inner ℝ (b k) x *
              (if k = k then 1 else 0) := by

        apply Finset.sum_eq_single k
        · intro j hj hne
          simp [Ne.symm hne]
        · intro hnot
          exact (hnot hk).elim

      _ = _ := by simp

  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro j hj

    have hne : k ≠ j := by
      intro heq
      subst j
      exact hk hj

    simp [hne]

theorem finiteCut_high_norm_sq
    (b : HilbertBasis κ ℝ H)
    (s : Finset κ)
    (x : H) :
    ‖x - finiteCut b (fun k => b k) s x‖^2 =
      ∑' k, if k ∈ s then 0 else spectralEnergy b x k := by

  calc
    ‖x - finiteCut b (fun k => b k) s x‖^2
        = ∑' k, spectralEnergy b
            (x - finiteCut b (fun j => b j) s x) k :=
      (spectralEnergy_tsum b _).symm

    _ = _ := by
      apply tsum_congr
      intro k
      unfold spectralEnergy
      rw [inner_sub_right, finiteCut_coeff]

      by_cases hk : k ∈ s <;> simp [hk]

theorem weighted_orthogonal_sum_norm_sq
    (v : κ → V)
    (eig a : κ → ℝ)
    (s : Finset κ)
    (hv : ∀ k j,
      inner ℝ (v k) (v j) =
        if k = j then eig k else 0) :
    ‖∑ k ∈ s, a k • v k‖^2 =
      ∑ k ∈ s, eig k * (a k)^2 := by

  rw [← real_inner_self_eq_norm_sq, sum_inner]

  apply Finset.sum_congr rfl
  intro k hk

  rw [real_inner_smul_left, inner_sum]
  simp_rw [real_inner_smul_right]

  have hrow :
      (∑ j ∈ s, a j * inner ℝ (v k) (v j)) =
        a k * eig k := by

    calc
      (∑ j ∈ s, a j * inner ℝ (v k) (v j))
          = a k * inner ℝ (v k) (v k) := by

        apply Finset.sum_eq_single k
        · intro j hj hne
          simp [hv, Ne.symm hne]
        · intro hnot
          exact (hnot hk).elim

      _ = _ := by rw [hv k k, ite_eq_left rfl]

  rw [hrow]
  ring

theorem finiteCut_high_weight_formula
    (b : HilbertBasis κ ℝ H)
    (eig : κ → ℝ)
    (s : Finset κ)
    (ε : ℝ)
    (hs : ∀ k, k ∈ s ↔ ε^2 * eig k ≤ 1)
    (x : H) :
    ‖x - finiteCut b (fun k => b k) s x‖^2 =
      ∑' k, highWeight ε (eig k) * spectralEnergy b x k := by

  rw [finiteCut_high_norm_sq]
  apply tsum_congr
  intro k
  simp only [hs k]

  by_cases hk : ε^2 * eig k ≤ 1 <;>
    simp [highWeight, hk]

theorem finiteCut_low_weight_formula
    (b : HilbertBasis κ ℝ H)
    (v : κ → V)
    (eig : κ → ℝ)
    (s : Finset κ)
    (ε : ℝ)
    (hε : 0 ≤ ε)
    (hs : ∀ k, k ∈ s ↔ ε^2 * eig k ≤ 1)
    (hv : ∀ k j,
      inner ℝ (v k) (v j) =
        if k = j then eig k else 0)
    (x : H) :
    ‖ε • finiteCut b v s x‖^2 =
      ∑' k, lowWeight ε (eig k) * spectralEnergy b x k := by

  have htsum :
      (∑' k, lowWeight ε (eig k) * spectralEnergy b x k) =
        ∑ k ∈ s,
          lowWeight ε (eig k) * spectralEnergy b x k := by

    apply tsum_eq_sum
    intro k hk

    have hn : ¬ ε^2 * eig k ≤ 1 :=
      fun hh => hk ((hs k).mpr hh)

    simp [lowWeight, hn]

  rw [htsum]

  calc
    ‖ε • finiteCut b v s x‖^2
        = ε^2 *
            (∑ k ∈ s, eig k * spectralEnergy b x k) := by

      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hε, mul_pow, finiteCut_apply,
        weighted_orthogonal_sum_norm_sq
          v eig (fun k => inner ℝ (b k) x) s hv]

      rfl

    _ = ∑ k ∈ s,
          lowWeight ε (eig k) * spectralEnergy b x k := by

      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk

      simp [lowWeight, (hs k).mp hk]; ring

end HilbertSpectralCut

end

end PDEControl.NS.Cutoff
