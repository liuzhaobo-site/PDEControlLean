/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Uniform elimination of the differentiated terms in the wall estimate
for the three caloric observations in the vertical control problem. -/
@[expose] public section
namespace PDEControl.NS.VerticalIteration
variable {ι : Type*} {X : ι → ℕ → ℕ → ℝ} {M : ι → ℝ} {m : ℕ}

/-- Comparison at fixed weight using the adjacent derivative estimates.
The constant is chosen before the member of the family (scale and function). -/
theorem same_weight (hx : ∀ i l n, 0 ≤ X i l n)
    (hm : ∀ i l, X i l m ≤ M i)
    (ha : ∀ l n, ∃ C : ℝ, 0 < C ∧ ∀ i, X i l n ≤ X i l (n+1) + C * X i l 0)
    (l n : ℕ) (hn : n ≤ m) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, X i l n ≤ M i + K * X i l 0 := by
  induction hn using Nat.decreasingInduction with
  | self =>
    exact ⟨1, one_pos, fun i => (hm i l).trans
      (le_add_of_nonneg_right (mul_nonneg zero_le_one (hx i l 0)))⟩
  | of_succ n _ ih =>
    obtain ⟨K, hK, hk⟩ := ih
    obtain ⟨C, hC, hc⟩ := ha l n
    exact ⟨K+C, add_pos hK hC, fun i => by linarith only [hc i, hk i]⟩

/-- The divergence inequality raises either the derivative order or the
weight. The former can be eliminated at the price of the top derivative. -/
theorem raise_weight (hx : ∀ i l n, 0 ≤ X i l n)
    (hm : ∀ i l, X i l m ≤ M i)
    (ha : ∀ l n, ∃ C : ℝ, 0 < C ∧ ∀ i, X i l n ≤ X i l (n+1) + C * X i l 0)
    (hv : ∀ l n, ∃ C : ℝ, 0 < C ∧ ∀ i,
      X i l n ≤ C * (X i l (n+1) + X i (l+1) n))
    (l n : ℕ) (hn : n ≤ m) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, X i l n ≤ K * (M i + X i (l+1) 0) := by
  induction hn using Nat.decreasingInduction with
  | self =>
    refine ⟨1, one_pos, fun i => ?_⟩
    rw [one_mul]
    exact (hm i l).trans (le_add_of_nonneg_right (hx i (l+1) 0))
  | of_succ n hn ih =>
    obtain ⟨K, hK, hk⟩ := ih
    obtain ⟨C, hC, hc⟩ := hv l n
    obtain ⟨L, hL, hl⟩ := same_weight hx hm ha (l+1) n (Nat.le_of_succ_le hn)
    refine ⟨C * (K+1+L), by positivity, fun i => (hc i).trans ?_⟩
    rw [mul_assoc C (K+1+L)]
    apply mul_le_mul_of_nonneg_left _ hC.le
    have hM := (hx i l m).trans (hm i l)
    linarith only [hk i, hl i, hx i (l+1) 0, mul_nonneg hL.le hM]

/-- Any prescribed number of powers of the vanishing weight can be
gained, with a single remainder involving just the derivative of order m. -/
theorem wall_iteration (hx : ∀ i l n, 0 ≤ X i l n)
    (hm : ∀ i l, X i l m ≤ M i)
    (ha : ∀ l n, ∃ C : ℝ, 0 < C ∧ ∀ i, X i l n ≤ X i l (n+1) + C * X i l 0)
    (hv : ∀ l n, ∃ C : ℝ, 0 < C ∧ ∀ i,
      X i l n ≤ C * (X i l (n+1) + X i (l+1) n))
    (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, X i 0 0 ≤ K * (M i + X i N 0) := by
  induction N with
  | zero =>
    refine ⟨1, one_pos, fun i => ?_⟩
    rw [one_mul]
    exact le_add_of_nonneg_left ((hx i 0 m).trans (hm i 0))
  | succ N ih =>
    obtain ⟨K, hK, hk⟩ := ih
    obtain ⟨C, hC, hc⟩ := raise_weight hx hm ha hv N 0 (Nat.zero_le _)
    refine ⟨K * (1+C), by positivity, fun i => (hk i).trans ?_⟩
    rw [mul_assoc K (1+C)]
    apply mul_le_mul_of_nonneg_left _ hK.le
    linarith only [hc i, hx i (N+1) 0]

end PDEControl.NS.VerticalIteration
