/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-! Assemble a genuine orthonormal Hilbert basis from the finite
eigenspaces of a compact symmetric injection. The zero eigenspace
is treated by injectivity, without a nontriviality assumption on E. -/
namespace NoSlip.Modes
noncomputable section
open Module Module.End Submodule Set
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {T : E →L[ℝ] E}

omit [CompleteSpace E] in
theorem kernel_eigen (hi : Function.Injective T) :
    eigenspace T.toLinearMap 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [mem_eigenspace_iff] at hx
  change x = 0
  exact hi (by simpa using hx)

theorem finite_block (hc : IsCompactOperator T) (hi : Function.Injective T) (μ : ℝ) :
    FiniteDimensional ℝ (eigenspace T.toLinearMap μ) := by
  by_cases h : μ = 0
  · rw [h,kernel_eigen hi]
    infer_instance
  exact ContinuousLinearMap.finite_dimensional_eigenspace hc μ h

set_option maxHeartbeats 1000000 in
theorem eigenfamily (hc : IsCompactOperator T) (hi : Function.Injective T)
    (hs : T.IsSymmetric) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ E) (μ : ι → ℝ), ∀ i, T (b i) = μ i • b i := by
  classical
  let S := fun μ : ℝ => eigenspace T.toLinearMap μ
  let : ∀ μ, FiniteDimensional ℝ (S μ) := finite_block hc hi
  let J := fun μ => Fin (finrank ℝ (S μ))
  let u := fun μ => stdOrthonormalBasis ℝ (S μ)
  let b := fun i : Σ μ, J μ => (S i.1).subtypeₗᵢ (u i.1 i.2)
  have ho : Orthonormal ℝ b := hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (v_family := fun μ => ⇑(u μ)) (fun μ => (u μ).orthonormal)
  have hspan : (⨆ μ : ℝ, S μ) ≤ Submodule.span ℝ (range b) := by
    apply iSup_le
    intro μ x hx
    let v : S μ := ⟨x,hx⟩
    have he := congrArg (S μ).subtypeₗᵢ ((u μ).sum_repr v)
    simp only [map_sum,map_smul] at he
    change (S μ).subtypeₗᵢ v ∈ Submodule.span ℝ (range b)
    rw [← he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (show (S μ).subtypeₗᵢ (u μ j) ∈ range b from ⟨⟨μ,j⟩,rfl⟩))
  have hbot : (Submodule.span ℝ (range b))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    exact (Submodule.orthogonal_le hspan).trans
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs).le
  refine ⟨Σ μ, J μ,HilbertBasis.mkOfOrthogonalEqBot ho hbot,fun i => i.1,?_⟩
  intro i
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact mem_eigenspace_iff.mp (u i.1 i.2).property

end
end NoSlip.Modes
