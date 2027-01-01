module
public import PDEControl.Duality.Selection
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
namespace PDEControl.Duality
open scoped RealInnerProductSpace
variable {H X U : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Terminal control and observation are paired by the Hilbert adjoint. -/
theorem terminal_duality (K : U →L[ℝ] X) (u : U) (x : X) :
    ⟪K u, x⟫ = ⟪u, K.adjoint x⟫ :=
  (K.adjoint_inner_right u x).symm

/-- Unreachable directions are precisely the invisible states of the adjoint observation. -/
theorem unreachable_eq_observation_kernel (K : U →L[ℝ] X) :
    K.rangeᗮ = K.adjoint.ker :=
  K.orthogonal_range

/-- Approximate controllability is equivalent to injectivity of the adjoint observation. -/
theorem approximate_iff_observation_injective (K : U →L[ℝ] X) :
    K.range.topologicalClosure = ⊤ ↔ Function.Injective K.adjoint := by
  rw [Submodule.topologicalClosure_eq_top_iff, K.orthogonal_range]
  exact LinearMap.ker_eq_bot

/-- A terminal state vanishes exactly when all signed adjoint pairings cancel. -/
theorem terminal_zero_iff (S : H →L[ℝ] X) (K : U →L[ℝ] X) (z : H) (u : U) :
    S z + K u = 0 ↔ ∀ φ, ⟪u, K.adjoint φ⟫ = -⟪z, S.adjoint φ⟫ := by
  simp only [K.adjoint_inner_right, S.adjoint_inner_right, ← inner_neg_left]
  constructor
  · intro h φ
    rw [eq_neg_of_add_eq_zero_right h]
  · intro h
    rw [show K u = -S z from ext_inner_right ℝ h, add_neg_cancel]

/-- Null controllability with cost C is equivalent to observability with that same constant. -/
theorem null_control_iff_observability (S : H →L[ℝ] X) (K : U →L[ℝ] X)
    {C : ℝ} (hc : 0 ≤ C) :
    (∀ z : H, ∃ u : U, ‖u‖ ≤ C * ‖z‖ ∧ S z + K u = 0) ↔
      ∀ φ, ‖S.adjoint φ‖ ≤ C * ‖K.adjoint φ‖ := by
  simp_rw [terminal_zero_iff]
  exact (observability_iff_control S.adjoint.toLinearMap K.adjoint.toLinearMap C hc).symm

/-- Exact reachability with a uniform cost bound is equivalent to a lower bound on observation. -/
theorem exact_control_iff_observability (K : U →L[ℝ] X) {C : ℝ} (hc : 0 ≤ C) :
    (∀ x : X, ∃ u : U, ‖u‖ ≤ C * ‖x‖ ∧ K u = x) ↔
      ∀ φ, ‖φ‖ ≤ C * ‖K.adjoint φ‖ := by
  have h := null_control_iff_observability (-(ContinuousLinearMap.id ℝ X)) K hc
  simp [neg_add_eq_zero] at h
  simpa only [eq_comm] using h

/-- Observability supplies a bounded linear null control in the closure of the adjoint range. -/
theorem linear_null_control (S : H →L[ℝ] X) (K : U →L[ℝ] X) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ φ, ‖S.adjoint φ‖ ≤ C * ‖K.adjoint φ‖) :
    ∃ L : H →L[ℝ] U, ‖L‖ ≤ C ∧ (∀ z, S z + K (L z) = 0) ∧
      ∀ z, L z ∈ K.adjoint.range.topologicalClosure := by
  obtain ⟨L, hL, hp, hm⟩ := linear_observation S.adjoint.toLinearMap K.adjoint.toLinearMap hc h
  exact ⟨L, hL, fun z => (terminal_zero_iff S K z _).mpr (hp z), hm⟩

/-- A control in the closure of the adjoint range is orthogonal to all changes preserving its terminal state. -/
theorem control_pythagoras (K : U →L[ℝ] X) {u v : U}
    (hu : u ∈ K.adjoint.range.topologicalClosure) (hv : K v = K u) :
    ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖v - u‖ ^ 2 := by
  have hw : v - u ∈ K.adjoint.rangeᗮ := by
    rw [K.adjoint.orthogonal_range, ContinuousLinearMap.adjoint_adjoint]
    exact LinearMap.mem_ker.mpr (by simp [map_sub, hv])
  rw [← Submodule.orthogonal_orthogonal_eq_closure] at hu
  have hzero : ⟪v - u, u⟫ = 0 := hu _ hw
  have eq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v - u) u hzero
  rw [sub_add_cancel] at eq
  nlinarith

/-- The adjoint-range representative minimizes the norm among all controls for the same target. -/
theorem control_norm_minimal (K : U →L[ℝ] X) {u v : U}
    (hu : u ∈ K.adjoint.range.topologicalClosure) (hv : K v = K u) :
    ‖u‖ ≤ ‖v‖ := by
  nlinarith [control_pythagoras K hu hv, norm_nonneg v, sq_nonneg ‖v - u‖]

/-- Observability gives a linear choice of the unique least-norm null control for every datum. -/
theorem unique_minimal_null_control (S : H →L[ℝ] X) (K : U →L[ℝ] X)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ φ, ‖S.adjoint φ‖ ≤ C * ‖K.adjoint φ‖) :
    ∃ L : H →L[ℝ] U, ‖L‖ ≤ C ∧ ∀ z, S z + K (L z) = 0 ∧
      ∀ v, S z + K v = 0 → ‖L z‖ ≤ ‖v‖ ∧ (‖v‖ = ‖L z‖ → v = L z) := by
  obtain ⟨L, hl, he, hm⟩ := linear_null_control S K hc h
  refine ⟨L, hl, fun z => ⟨he z, ?_⟩⟩
  intro v hv
  have eq := add_left_cancel (hv.trans (he z).symm)
  refine ⟨control_norm_minimal K (hm z) eq, ?_⟩
  intro hnorm
  have hp := control_pythagoras K (hm z) eq
  rw [hnorm] at hp
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

end PDEControl.Duality
