/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module
public import PDEControl.Duality.Duality
@[expose] public section

/-! Descent to the closure of the range with a norm bound. The
representing vector belongs to that closure, even for a noninjective map. -/
namespace PDEControl.Duality
open Set
open scoped RealInnerProductSpace
variable {X H : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Represent a functional bounded through a test map by a vector in the closure of its range. -/
theorem test_dual (F : X →ₗ[ℝ] ℝ) (T : X →ₗ[ℝ] H)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ φ, |F φ| ≤ C * ‖T φ‖) :
    ∃ z : H, z ∈ closure (range T) ∧ ‖z‖ ≤ C ∧ ∀ φ, F φ = ⟪z,T φ⟫ := by
  let S := (LinearMap.range T).topologicalClosure
  have hs : IsClosed (S : Set H) := (LinearMap.range T).isClosed_topologicalClosure
  have : CompleteSpace S := hs.completeSpace_coe
  let A : X →ₗ[ℝ] S := T.codRestrict S (fun x => subset_closure (LinearMap.mem_range_self T x))
  obtain ⟨z,hz,he⟩ := observability_implies_control F A C hc
    (fun x => by rw [Real.norm_eq_abs]; exact h x) (-1)
  refine ⟨z.val,z.property,?_,?_⟩
  · change ‖z‖ ≤ C
    simpa only [norm_neg,norm_one,mul_one] using hz
  intro x
  change F x = ⟪z,A x⟫
  rw [he]
  simp

omit [CompleteSpace H] in
/-- Estimate the norm of a vector in the closure of a test set using only pairings on that set. -/
theorem dual_norm_bound {R : Set H} {z : H} (hz : z ∈ closure R)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ φ ∈ R, |⟪z,φ⟫| ≤ C * ‖φ‖) : ‖z‖ ≤ C := by
  have hh : IsClosed {φ : H | |⟪z,φ⟫| ≤ C * ‖φ‖} :=
    isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)
  have he : |⟪z,z⟫| ≤ C * ‖z‖ := closure_minimal (fun φ hp => h φ hp) hh hz
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at he
  nlinarith [norm_nonneg z]

end PDEControl.Duality
