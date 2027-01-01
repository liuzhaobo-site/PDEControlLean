/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.Eigenfamily
public import PDEControl.Domain.A.SpectralPacking

@[expose] public section

/-! Abstract spectral input for Stokes inversion. The eigenvalues λ
are those of the inverse of T on its range. Each sublevel is finite,
counting multiplicities. Finite-dimensional or zero spaces are allowed. -/
namespace NoSlip.Modes
noncomputable section
open Set
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →L[ℝ] E} {ι : Type*} {b : ι → E} {μ : ι → ℝ}

theorem orthonormal_positive (hi : Function.Injective T) (hn : ∀ x, 0 ≤ ⟪T x,x⟫)
    (hb : Orthonormal ℝ b) (he : ∀ i, T (b i) = μ i • b i) (i : ι) : 0 < μ i := by
  have h := hn (b i)
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hb.norm_eq_one,one_pow,mul_one] at h
  refine lt_of_le_of_ne h (fun hz => hb.ne_zero i (hi ?_))
  rw [he,← hz,zero_smul,map_zero]

theorem finite_reciprocal (hc : IsCompactOperator T) (hb : Orthonormal ℝ b)
    (he : ∀ i, T (b i) = μ i • b i) (hμ : ∀ i, 0 < μ i) (R : ℝ) :
    {i | (μ i)⁻¹ ≤ R}.Finite := by
  by_cases h : 0 < R
  · refine (finite_large hc hb he (inv_pos.mpr h)).subset ?_
    exact fun i hi => (inv_le_comm₀ (hμ i) h).mp hi
  · refine Set.finite_empty.subset ?_
    exact fun i hi => False.elim (h ((inv_pos.mpr (hμ i)).trans_le hi))

theorem countable_of_finite_sublevels {rates : ι → ℝ} (h : ∀ R : ℝ, {i | rates i ≤ R}.Finite) :
    Countable ι := by
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun n : ℕ => (h (n:ℝ)).countable)).mono ?_
  intro i _
  obtain ⟨n,hn⟩ := exists_nat_gt (rates i)
  exact Set.mem_iUnion.mpr ⟨n,hn.le⟩

end
end NoSlip.Modes

namespace NoSlip.Analysis.A
open NoSlip.Modes
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem compact_positive_basis (T : E →L[ℝ] E) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (hs : T.IsSymmetric) (hn : ∀ x, 0 ≤ ⟪T x,x⟫) :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℝ E) (rates : ι → ℝ),
      (∀ i, 0 < rates i) ∧ (∀ i, T (b i) = (rates i)⁻¹ • b i) ∧
      ∀ R : ℝ, {i | rates i ≤ R}.Finite := by
  obtain ⟨ι,b,μ,he⟩ := eigenfamily hc hi hs
  have hμ := orthonormal_positive hi hn b.orthonormal he
  have hf := finite_reciprocal hc b.orthonormal he hμ
  exact ⟨ι,countable_of_finite_sublevels hf,b,fun i => (μ i)⁻¹,
    fun i => inv_pos.mpr (hμ i),fun i => by rw [inv_inv];exact he i,hf⟩

end NoSlip.Analysis.A
