module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace NoSlip.D

open Set Metric
open scoped BigOperators

/-- Finite-test inequality on a compact set, proved by an actual finite open cover.
The index k is a nonnegative integer weight, not a spectral index. -/
theorem d3_compact_finite_tests {H ι : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (K : Set H) (hK : IsCompact K)
    (ℓ : ι → H →L[ℝ] ℝ)
    (hsep : ∀ x : H, x ≠ 0 → ∃ j, ℓ j x ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset (ι × ℕ), ∀ x ∈ K,
      ‖x‖ ^ 2 ≤ ε + ∑ p ∈ F, (p.2 : ℝ) * ‖ℓ p.1 x‖ ^ 2 := by
  classical
  let B : Set H := K ∩ {x | ε ≤ ‖x‖ ^ 2}
  have hB : IsCompact B :=
    hK.inter_right (isClosed_le continuous_const (continuous_norm.pow 2))
  let U : ι × ℕ → Set H := fun p =>
    {x | ‖x‖ ^ 2 < (p.2 : ℝ) * ‖ℓ p.1 x‖ ^ 2}
  have hU : ∀ p, IsOpen (U p) := by
    intro p
    exact isOpen_lt (continuous_norm.pow 2)
      (continuous_const.mul ((continuous_norm.comp (ℓ p.1).continuous).pow 2))
  have hcover : B ⊆ ⋃ p, U p := by
    intro x hx
    have hxb : ε ≤ ‖x‖ ^ 2 := hx.2
    have hx0 : x ≠ 0 := by
      intro he
      subst x
      simp at hxb
      linarith
    obtain ⟨j, hj⟩ := hsep x hx0
    have hp : 0 < ‖ℓ j x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hj) 2
    obtain ⟨k, hk⟩ := exists_nat_gt (‖x‖ ^ 2 / ‖ℓ j x‖ ^ 2)
    exact mem_iUnion.mpr ⟨(j,k), (div_lt_iff₀ hp).mp hk⟩
  obtain ⟨F, hF⟩ := hB.elim_finite_subcover U hU hcover
  refine ⟨F, ?_⟩
  intro x hx
  have hn : ∀ p : ι × ℕ, 0 ≤ (p.2 : ℝ) * ‖ℓ p.1 x‖ ^ 2 := by
    intro p
    positivity
  by_cases hsmall : ‖x‖ ^ 2 < ε
  · have hsum : 0 ≤ ∑ p ∈ F, (p.2 : ℝ) * ‖ℓ p.1 x‖ ^ 2 :=
      Finset.sum_nonneg (fun p _ => hn p)
    linarith
  · have hb : x ∈ B := ⟨hx, le_of_not_gt hsmall⟩
    obtain ⟨p, hp, hpx⟩ := mem_iUnion₂.mp (hF hb)
    have hp' : ‖x‖ ^ 2 < (p.2 : ℝ) * ‖ℓ p.1 x‖ ^ 2 := hpx
    have hsingle : (p.2 : ℝ) * ‖ℓ p.1 x‖ ^ 2 ≤
        ∑ q ∈ F, (q.2 : ℝ) * ‖ℓ q.1 x‖ ^ 2 :=
      Finset.single_le_sum (fun q _ => hn q) hp
    linarith

/-- Squared Ehrling inequality from a compact embedding. Compactness of the closure
of the image of the closed unit ball is the actual spatial compactness input. -/
theorem d3_ehrling_finite {V H ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (i : V →L[ℝ] H)
    (hc : IsCompact (closure (i '' closedBall (0 : V) 1)))
    (ℓ : ι → H →L[ℝ] ℝ)
    (hsep : ∀ x : H, x ≠ 0 → ∃ j, ℓ j x ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset (ι × ℕ), ∀ v : V,
      ‖i v‖ ^ 2 ≤ ε * ‖v‖ ^ 2 +
        ∑ p ∈ F, (p.2 : ℝ) * ‖ℓ p.1 (i v)‖ ^ 2 := by
  classical
  obtain ⟨F, hF⟩ := d3_compact_finite_tests _ hc ℓ hsep ε hε
  refine ⟨F, ?_⟩
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : V := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ (ne_of_gt hpos)]
  have hwi : i w ∈ closure (i '' closedBall (0 : V) 1) := by
    apply subset_closure
    refine ⟨w, ?_, rfl⟩
    simp [Metric.mem_closedBall, dist_zero_right, hw]
  have hb := hF (i w) hwi
  have hscale : ‖v‖ • w = v := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
  have hi : ‖i v‖ ^ 2 = ‖v‖ ^ 2 * ‖i w‖ ^ 2 := by
    calc
      ‖i v‖ ^ 2 = ‖i (‖v‖ • w)‖ ^ 2 := by rw [hscale]
      _ = _ := by rw [map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg v), mul_pow]
  have hs (p : ι × ℕ) :
      ‖ℓ p.1 (i v)‖ ^ 2 = ‖v‖ ^ 2 * ‖ℓ p.1 (i w)‖ ^ 2 := by
    calc
      ‖ℓ p.1 (i v)‖ ^ 2 = ‖ℓ p.1 (i (‖v‖ • w))‖ ^ 2 := by rw [hscale]
      _ = _ := by rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg v), mul_pow]
  calc
    ‖i v‖ ^ 2 = ‖v‖ ^ 2 * ‖i w‖ ^ 2 := hi
    _ ≤ ‖v‖ ^ 2 * (ε + ∑ p ∈ F, (p.2 : ℝ) * ‖ℓ p.1 (i w)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = ε * ‖v‖ ^ 2 + ∑ p ∈ F, (p.2 : ℝ) * ‖ℓ p.1 (i v)‖ ^ 2 := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro p hp
        rw [hs p]
        ring

end NoSlip.D
