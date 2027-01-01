/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Compactness rules out infinitely many large eigenvalues, counted
with multiplicities. The index set is not assumed countable. -/
namespace NoSlip.Modes
noncomputable section
open Set Metric
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} {b : ι → E} {T : E →L[ℝ] E} {μ : ι → ℝ}

theorem finite_separated {X J : Type*} [PseudoMetricSpace X] {s : Set X}
    (hs : TotallyBounded s) {f : J → X} (hi : ∀ j, f j ∈ s)
    {r : ℝ} (hr : 0 < r) (h : ∀ i j, i ≠ j → r ≤ dist (f i) (f j)) : Finite J := by
  obtain ⟨t,ht,ht'⟩ := Metric.totallyBounded_iff.mp hs _ (half_pos hr)
  have he (j : J) : ∃ x : t, dist (f j) x.val < r/2 := by
    obtain ⟨x,hx,hj⟩ := mem_iUnion₂.mp (ht' (hi j))
    exact ⟨⟨x,hx⟩,hj⟩
  choose c hc using he
  have : Finite t := ht
  apply Finite.of_injective c
  intro i j hij
  by_contra hne
  have hi' := hc i
  rw [hij] at hi'
  linarith [dist_triangle_right (f i) (f j) (c j).val,h i j hne,hc j]

theorem eigen_separation (hb : Orthonormal ℝ b) (he : ∀ i, T (b i) = μ i • b i)
    {i j : ι} (h : i ≠ j) : μ i ≤ dist (T (b i)) (T (b j)) := by
  have hi : ⟪T (b i) - T (b j),b i⟫ = μ i := by
    rw [he,he,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      hb.inner_eq_zero h.symm,real_inner_self_eq_norm_sq,hb.norm_eq_one]
    simp
  have hz := real_inner_le_norm (T (b i) - T (b j)) (b i)
  rw [hi,hb.norm_eq_one,mul_one,← dist_eq_norm] at hz
  exact hz

theorem finite_large (hT : IsCompactOperator T)
    (hb : Orthonormal ℝ b) (he : ∀ i, T (b i) = μ i • b i) {r : ℝ} (hr : 0 < r) :
    {i | r ≤ μ i}.Finite := by
  obtain ⟨K,hK,hi⟩ := hT.image_closedBall_subset_compact 1
  apply finite_separated hK.totallyBounded (f := fun i : {i | r ≤ μ i} => T (b i.val)) _ hr
  · intro i j hij
    exact i.property.trans (eigen_separation hb he (fun heq => hij (Subtype.ext heq)))
  · intro i
    exact hi ⟨b i.val,by simp [hb.norm_eq_one],rfl⟩

end
end NoSlip.Modes
