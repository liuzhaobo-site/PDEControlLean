/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module
public import PDEControl.Duality.Duality
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Instances.RealVectorSpace

@[expose] public section
namespace PDEControl.Duality
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Turn a difference-preserving map with a linear growth bound into a bounded real linear map. -/
def ofSub (f : E → F) (hs : ∀ x y, f (x-y) = f x - f y)
    (K : ℝ) (hk : ∀ x, ‖f x‖ ≤ K * ‖x‖) : E →L[ℝ] F :=
  let g : E →+ F :=
    { toFun := f
      map_zero' := by simpa using hs 0 0
      map_add' := fun x y => (sub_eq_iff_eq_add.mp (by
        rw [← hs,add_sub_cancel_right])) }
  g.toRealLinearMap (LipschitzWith.of_dist_le' (K := K) (fun x y => by
    change dist (f x) (f y) ≤ _
    rw [dist_eq_norm,dist_eq_norm,← hs]
    exact hk _)).continuous

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Bundle a jointly bounded map preserving differences in each argument as a continuous bilinear map. -/
def ofBiSub (f : E → F → G)
    (hl : ∀ x y z, f (x-y) z = f x z - f y z)
    (hr : ∀ x y z, f x (y-z) = f x y - f x z)
    (K : ℝ) (hK : 0 ≤ K) (hk : ∀ x y, ‖f x y‖ ≤ K * ‖x‖ * ‖y‖) :
    E →L[ℝ] F →L[ℝ] G :=
  ofSub (fun x => ofSub (f x) (hr x) (K * ‖x‖) (hk x))
    (fun x y => ContinuousLinearMap.ext (fun z => hl x y z)) K
    (fun x => ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg x)) (hk x))

end
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

/-- Select controls by one bounded linear operator with values in the closure of the observation range. -/
theorem linear_observation {E H U : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ φ, ‖A φ‖ ≤ K * ‖B φ‖) :
    ∃ L : H →L[ℝ] U, ‖L‖ ≤ K ∧ (∀ z φ, ⟪L z,B φ⟫ = -⟪z,A φ⟫) ∧
      ∀ z, L z ∈ (LinearMap.range B).topologicalClosure := by
  let R := LinearMap.range B
  let V := R.topologicalClosure
  let : CompleteSpace V := R.isClosed_topologicalClosure.completeSpace_coe
  let J := B.codRestrict V (fun e => R.le_topologicalClosure (LinearMap.mem_range_self B e))
  choose c bound pairing using observability_implies_control A J K hK h
  have cancel (q : V) (hq : ∀ e, ⟪q,J e⟫ = 0) : q = 0 := by
    have ortho : R ≤ (ℝ ∙ (q : U))ᗮ := by
      rintro _ ⟨e,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hq e)
    have hq' : (q : U) ∈ (ℝ ∙ (q : U))ᗮ :=
      closure_minimal (show (R : Set U) ⊆ ↑(ℝ ∙ (q : U))ᗮ from ortho)
        (ℝ ∙ (q : U)).isClosed_orthogonal q.property
    apply Subtype.ext
    exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hq')
  have diff (x y : H) : c (x-y) = c x - c y := by
    apply sub_eq_zero.mp
    apply cancel
    intro e
    simp only [inner_sub_left, pairing]
    ring
  let W := ofSub c diff K bound
  refine ⟨V.subtypeL.comp W, ?_, pairing, fun z => (c z).property⟩
  exact ContinuousLinearMap.opNorm_le_bound _ hK bound

end
end PDEControl.Duality
