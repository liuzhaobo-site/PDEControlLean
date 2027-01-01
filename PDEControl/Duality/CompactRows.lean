/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module
public import PDEControl.Duality.StokesEvolution
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open Set Filter Metric
open scoped RealInnerProductSpace Topology
variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace V] [CompleteSpace H] in
theorem compact_ball {J : V →L[ℝ] H} (h : IsCompactOperator J) (r : ℝ) :
    IsCompact (closure (J '' closedBall (0 : V) r)) :=
  IsCompactOperator.isCompact_closure_image_closedBall (f := J.toLinearMap) h r

theorem adjoint_distance (J : V →L[ℝ] H) {x y : V}
    (hx : x ∈ J.adjoint '' ball 0 1) (hy : y ∈ J.adjoint '' ball 0 1) :
    dist x y ^ 2 ≤ 2 * dist (J x) (J y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  rw [mem_ball,dist_zero_right] at hu hv
  have h : ‖u - v‖ ≤ 2 :=
    (norm_sub_le u v).trans (by linarith)
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,← map_sub,← real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_left]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem compact_adjoint {J : V →L[ℝ] H} (h : IsCompactOperator J) :
    IsCompactOperator J.adjoint := by
  apply (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image J.adjoint).mpr
  refine ⟨ball 0 1,ball_mem_nhds _ zero_lt_one,?_⟩
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply totallyBounded_of_finite_discretization
  intro ε hε
  let B := J.adjoint '' ball 0 1
  have hc : IsCompactOperator (J.comp J.adjoint) := h.comp_clm J.adjoint
  have hb : J '' B ⊆ closure (J.comp J.adjoint '' closedBall (0 : H) 1) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact subset_closure ⟨x,ball_subset_closedBall hx,rfl⟩
  obtain ⟨t,_,ht,he⟩ := finite_approx_of_totallyBounded (compact_ball hc 1).totallyBounded
    (ε^2/4) (by positivity)
  have hx (x : B) : ∃ y : t, dist (J x.val) y.val < ε^2/4 := by
    obtain ⟨y,hy⟩ := mem_iUnion.mp (he (hb (mem_image_of_mem J x.property)))
    obtain ⟨hw,hw'⟩ := mem_iUnion.mp hy
    exact ⟨⟨y,hw⟩,hw'⟩
  choose φ hφ using hx
  refine ⟨t,ht.fintype,φ,?_⟩
  intro u v huv
  have ha := hφ u
  rw [huv] at ha
  have hd := dist_triangle (J u.val) (φ v).val (J v.val)
  rw [dist_comm (φ v).val] at hd
  have hq := adjoint_distance J u.property v.property
  nlinarith only [ha,hφ v,hd,hq,hε]

def dualCoeff (J N : V →L[ℝ] H) (u : V) : V :=
  J.adjoint (N u) + N.adjoint (J u)

theorem dualCoeff_pair (J N : V →L[ℝ] H) (u v : V) :
    ⟪dualCoeff J N u,v⟫ = ⟪N u,J v⟫ + ⟪J u,N v⟫ := by
  rw [dualCoeff,inner_add_left,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]

theorem compact_rows {J : V →L[ℝ] H} (hJ : IsCompactOperator J)
    {A : Set (H →L[ℝ] H)} {B : Set (V →L[ℝ] H)} (ha : IsCompact A) (hb : IsCompact B) :
    ∃ KH : Set H, IsCompact KH ∧ ∃ KV : Set V, IsCompact KV ∧
      ∀ T ∈ A, ∀ N ∈ B, ∀ u : V, ‖u‖ ≤ 1 →
        T (J u) ∈ KH ∧ dualCoeff J N u ∈ KV := by
  obtain ⟨R,hR⟩ := hb.exists_bound_of_continuousOn (continuousOn_id (α := V →L[ℝ] H))
  let K := closure (J '' closedBall (0 : V) 1)
  let W := closure (J.adjoint '' closedBall (0 : H) R)
  have hK : IsCompact K := compact_ball hJ 1
  have hW : IsCompact W := compact_ball (compact_adjoint hJ) R
  let E : (H →L[ℝ] H) × H → H := fun p => p.1 p.2
  let G : V × (V →L[ℝ] H) × H → V := fun p => p.1 + p.2.1.adjoint p.2.2
  have hE : Continuous E := continuous_fst.clm_apply continuous_snd
  have hG : Continuous G :=
    continuous_fst.add ((ContinuousLinearMap.adjoint.continuous.comp
      continuous_snd.fst).clm_apply continuous_snd.snd)
  refine ⟨_,(ha.prod hK).image hE,_,(hW.prod (hb.prod hK)).image hG,?_⟩
  intro T hT N hN u hu
  have hu' : J u ∈ K := subset_closure (mem_image_of_mem J
    (show u ∈ closedBall 0 1 by rwa [mem_closedBall,dist_zero_right]))
  have hv : ‖N u‖ ≤ R :=
    (N.le_opNorm u).trans ((mul_le_of_le_one_right (norm_nonneg N) hu).trans (hR N hN))
  have hv' : J.adjoint (N u) ∈ W := subset_closure (mem_image_of_mem J.adjoint
    (show N u ∈ closedBall 0 R by rwa [mem_closedBall,dist_zero_right]))
  exact ⟨⟨(T,J u),⟨hT,hu'⟩,rfl⟩,⟨(J.adjoint (N u),N,J u),⟨hv',hN,hu'⟩,rfl⟩⟩

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem homogeneous_bound (f : X → ℝ) (h : ∀ a : ℝ, 0 ≤ a → ∀ u, f (a • u) = a * f u)
    {η : ℝ} (hb : ∀ u : X, ‖u‖ ≤ 1 → f u ≤ η) (u : X) : f u ≤ η * ‖u‖ := by
  by_cases hu : u = 0
  · have hz := h 0 le_rfl u
    simpa only [hu,zero_smul,zero_mul,norm_zero,mul_zero] using hz.le
  have hp := norm_pos_iff.mpr hu
  have he : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖u‖⁻¹),inv_mul_cancel₀ hp.ne']
  have hq := hb _ he
  rw [h _ (by positivity),inv_mul_le_iff₀ hp,mul_comm] at hq
  exact hq
end

end PDEControl.Duality
