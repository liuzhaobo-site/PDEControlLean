/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module
public import PDEControl.Duality.Terminal
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section
namespace PDEControl.Duality
open scoped RealInnerProductSpace
variable {U H : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  (D : Submodule ℝ U) (F : D →ₗ[ℝ] H)

/-- A densely defined endpoint map is admissible with bound C if it is bounded in the ambient input norm. -/
def Admissible (C : ℝ) : Prop := ∀ u : D, ‖F u‖ ≤ C * ‖(u : U)‖

omit [CompleteSpace H] in
/-- Two continuous endpoint operators agreeing on the core agree everywhere. -/
theorem endpoint_unique (hd : DenseRange D.subtypeL) {K L : U →L[ℝ] H}
    (h : ∀ u : D, K u = L u) : K = L := by
  exact DFunLike.coe_injective (hd.equalizer K.continuous L.continuous (funext h))

/-- Finite-time admissibility is equivalent to a unique bounded extension with the same bound. -/
theorem admissible_iff_extension (hd : DenseRange D.subtypeL) {C : ℝ} (hc : 0 ≤ C) :
    Admissible D F C ↔ ∃! K : U →L[ℝ] H, ‖K‖ ≤ C ∧ ∀ u : D, K u = F u := by
  constructor
  · intro h
    let A := F.mkContinuous C h
    let K := A.extend D.subtypeL
    have he (u : D) : K u = F u :=
      A.extend_eq hd (show Isometry D.subtypeL from fun _ _ => rfl).isUniformInducing u
    have hb : ‖K‖ ≤ C := by
      have hn := A.opNorm_extend_le (N := 1) hd (fun x => by simp)
      exact (show ‖K‖ ≤ ‖A‖ by simpa [K] using hn).trans
        (A.opNorm_le_bound hc h)
    refine ⟨K,⟨hb,he⟩,?_⟩
    exact fun L hL => endpoint_unique D hd (fun u => (hL.2 u).trans (he u).symm)
  · rintro ⟨K,⟨hb,he⟩,_⟩ u
    rw [← he u]
    exact (K.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

section
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (E : Submodule ℝ X) (P : E →ₗ[ℝ] Y)

/-- An observation operator representing the dual pairing gives a control bound on the core. -/
theorem admissible_of_observation (O : Y →L[ℝ] X) (h : ∀ u : E, ∀ y, ⟪P u,y⟫ = ⟪(u : X),O y⟫) :
    Admissible E P ‖O‖ := by
  intro u
  have eq : P u = O.adjoint u := by
    apply ext_inner_right ℝ
    intro y
    rw [h,ContinuousLinearMap.adjoint_inner_left]
  rw [eq]
  simpa using O.adjoint.le_opNorm (u : X)

/-- A bounded core map admits a dual observation operator with the same cost bound. -/
theorem admissible_iff_observation (hd : DenseRange E.subtypeL) {C : ℝ} (hc : 0 ≤ C) :
    Admissible E P C ↔ ∃ O : Y →L[ℝ] X, ‖O‖ ≤ C ∧
      ∀ u : E, ∀ y, ⟪P u,y⟫ = ⟪(u : X),O y⟫ := by
  constructor
  · intro hp
    obtain ⟨K,⟨hk,he⟩,_⟩ := (admissible_iff_extension E P hd hc).mp hp
    exact ⟨K.adjoint,by simpa using hk,fun u y => by rw [← he u,terminal_duality]⟩
  · rintro ⟨O,ho,h⟩ u
    exact (admissible_of_observation E P O h u).trans (mul_le_mul_of_nonneg_right ho (norm_nonneg _))
end

section
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Extend the input map in the state norm and identify its image in an extrapolation space. -/
theorem admissible_lift (hd : DenseRange D.subtypeL) {C : ℝ} (hc : 0 ≤ C)
    (J : H →L[ℝ] Z) (W : U →L[ℝ] Z) (agree : ∀ u : D, J (F u) = W u)
    (hb : Admissible D F C) :
    ∃ K : U →L[ℝ] H, ‖K‖ ≤ C ∧ (∀ u : D, K u = F u) ∧ J.comp K = W := by
  obtain ⟨K,⟨hK,he⟩,_⟩ := (admissible_iff_extension D F hd hc).mp hb
  refine ⟨K,hK,he,endpoint_unique D hd ?_⟩
  intro u
  change J (K u) = W u
  rw [he,agree]

/-- For an injective state embedding, an extrapolated endpoint lifts exactly under admissibility. -/
theorem admissible_iff_lift (hd : DenseRange D.subtypeL) {C : ℝ} (hc : 0 ≤ C)
    (J : H →L[ℝ] Z) (hj : Function.Injective J)
    (W : U →L[ℝ] Z) (agree : ∀ u : D, J (F u) = W u) :
    Admissible D F C ↔ ∃! K : U →L[ℝ] H, ‖K‖ ≤ C ∧ J.comp K = W := by
  constructor
  · intro hb
    obtain ⟨K,hK,_,he⟩ := admissible_lift D F hd hc J W agree hb
    refine ⟨K,⟨hK,he⟩,?_⟩
    intro L hL
    ext u
    exact hj (DFunLike.congr_fun (hL.2.trans he.symm) u)
  · rintro ⟨K,⟨hK,he⟩,_⟩ u
    have eq : F u = K u := hj ((agree u).trans (DFunLike.congr_fun he.symm (u : U)))
    rw [eq]
    exact (K.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
end

end PDEControl.Duality
