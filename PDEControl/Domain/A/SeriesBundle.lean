/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.CoefficientEnergy

@[expose] public section

/-! Reconstruct arbitrary countable Hilbert series as Bochner paths.
The conclusion is simultaneous over all coordinates outside one null set. -/
namespace NoSlip.Series
noncomputable section
open NoSlip.Form Filter Set MeasureTheory
open scoped RealInnerProductSpace ENNReal Topology
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : Measure ℝ} {q : ι → ℝ → ℝ}

variable (b : HilbertBasis ι ℝ E)

def reconstruct (q : ι → ℝ → ℝ) (t : ℝ) : E := ∑' i, q i t • b i

theorem sum_reconstruct {t : ℝ} (h : Summable (fun i => (q i t)^2)) :
    HasSum (fun i => q i t • b i) (reconstruct b q t) := by
  obtain ⟨x,hx⟩ := realize b h
  have he := b.hasSum_repr x
  simp only [HilbertBasis.repr_apply_apply,hx] at he
  exact he.summable.hasSum

theorem coord_reconstruct {t : ℝ} (h : Summable (fun i => (q i t)^2)) (i : ι) :
    ⟪b i,reconstruct b q t⟫ = q i t := by
  obtain ⟨x,hx⟩ := realize b h
  have he := b.hasSum_repr x
  simp only [HilbertBasis.repr_apply_apply,hx] at he
  rw [(sum_reconstruct b h).unique he,hx]

variable [Countable ι]

theorem measurable_reconstruct (hh : ∀ i, MemLp (q i) 2 μ) (hs : Summable (cost μ q)) :
    AEStronglyMeasurable (reconstruct b q) μ := by
  classical
  let S (s : Finset ι) (t : ℝ) := ∑ i ∈ s, q i t • b i
  have hm (s : Finset ι) : AEStronglyMeasurable (S s) μ := by
    unfold S
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact aestronglyMeasurable_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hh i).aestronglyMeasurable.smul aestronglyMeasurable_const).add ih
  exact aestronglyMeasurable_of_tendsto_ae atTop hm
    ((summable_ae hh hs).mono fun _ ht => sum_reconstruct b ht)

omit [Countable ι] in
theorem density_eq_of_coordinates {x : ℝ → E} {t : ℝ} (h : ∀ i, ⟪b i,x t⟫ = q i t) :
    density q t = ENNReal.ofReal (‖x t‖^2) := by
  have he := parseval b (x t)
  simp only [h] at he
  rw [← he.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) he.summable]
  rfl

theorem mem_reconstruct (hh : ∀ i, MemLp (q i) 2 μ) (hs : Summable (cost μ q)) :
    MemLp (reconstruct b q) 2 μ := by
  have hm := measurable_reconstruct b hh hs
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ⟨(continuous_norm.pow 2).comp_aestronglyMeasurable hm,(hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun t => sq_nonneg ‖reconstruct b q t‖)).mpr ?_⟩
  apply lt_of_eq_of_lt _ (lt_top_iff_ne_top.mpr ((finite_density hh).mpr hs))
  apply lintegral_congr_ae
  filter_upwards [summable_ae hh hs] with t ht
  exact (density_eq_of_coordinates b (x := reconstruct b q) (coord_reconstruct b ht)).symm

theorem assemble (hh : ∀ i, MemLp (q i) 2 μ) (hs : Summable (cost μ q)) :
    ∃ x : ℝ → E, MemLp x 2 μ ∧ ∀ᵐ t ∂μ, ∀ i, ⟪b i,x t⟫ = q i t :=
  ⟨_,mem_reconstruct b hh hs,(summable_ae hh hs).mono fun _ ht => coord_reconstruct b ht⟩

end
end NoSlip.Series
