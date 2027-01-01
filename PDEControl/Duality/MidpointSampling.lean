module
public import PDEControl.Duality.BVSampling
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open Set Filter MeasureTheory
open scoped Topology

/-- Midpoint of cell k in a uniform partition of the unit interval into n+1 cells. -/
def cellMidpoint (n k : ℕ) : ℝ := ((k : ℝ) + 1/2) / ((n : ℝ) + 1)

/-- A sample lies strictly inside the unit interval and has error at most half a cell. -/
theorem midpoint_mesh (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    let k := ⌊x * ((n : ℝ) + 1)⌋₊
    k ≤ n ∧ cellMidpoint n k ∈ Ioo (0 : ℝ) 1 ∧
      dist (cellMidpoint n k) x ≤ (1/2 : ℝ) / ((n : ℝ) + 1) := by
  intro k
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have lo : (k : ℝ) ≤ x * ((n : ℝ) + 1) := Nat.floor_le (mul_nonneg hx.1.le hn.le)
  have hi : x * ((n : ℝ) + 1) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : k < n + 1 := by
    have h := lo.trans_lt (mul_lt_of_lt_one_left hn hx.2)
    exact_mod_cast h
  have kle : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hk
  refine ⟨Nat.le_of_lt_succ hk, ⟨?_, ?_⟩, ?_⟩
  · unfold cellMidpoint
    positivity
  · unfold cellMidpoint
    rw [div_lt_iff₀ hn]
    linarith
  · rw [Real.dist_eq, cellMidpoint, div_sub' hn.ne', abs_div, abs_of_pos hn]
    apply div_le_div_of_nonneg_right _ hn.le
    rw [abs_le]
    constructor <;> linarith

/-- Uniform midpoint reconstructions of finite-dimensional BV data converge in L1. -/
theorem bv_midpoint_L1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℝ → E} (hf : BoundedVariationOn f (Ioo 0 1)) :
    Tendsto (fun n : ℕ => ∫ x in Ioo (0 : ℝ) 1,
      dist (f (cellMidpoint n ⌊x * ((n : ℝ) + 1)⌋₊)) (f x)) atTop (𝓝 0) := by
  refine bv_cell_approximation hf (fun n x => ⌊x * ((n : ℝ) + 1)⌋₊) cellMidpoint
    (fun n => (measurable_id.mul_const _).nat_floor) (fun n _ hx => (midpoint_mesh n hx).2.1) ?_
  intro x hx
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => (midpoint_mesh n hx).2.2) ?_
  simpa only [div_eq_mul_inv, one_mul, mul_zero] using
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1/2 : ℝ)
end PDEControl.Duality
