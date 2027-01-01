/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.SeriesBundle
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! Continuity of a Hilbert path in the strong topology from continuous
coordinates and a single summable majorant on their squares. -/
namespace NoSlip.Series
noncomputable section
open NoSlip.Form Filter Set MeasureTheory
open scoped RealInnerProductSpace ENNReal Topology
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : Measure ℝ} {q : ι → ℝ → ℝ}

variable (b : HilbertBasis ι ℝ E)

theorem continuous_series {S : Set ℝ} (x : ℝ → E)
    (hc : ∀ i, ContinuousOn (fun t => ⟪b i,x t⟫) S)
    {M : ι → ℝ} (hm : Summable M) (hb : ∀ t ∈ S, ∀ i, ⟪b i,x t⟫^2 ≤ M i) :
    ContinuousOn x S := by
  intro t ht
  let F := fun (s : ℝ) i => (⟪b i,x s⟫ - ⟪b i,x t⟫)^2
  have he (s) : (∑' i, F s i) = ‖x s - x t‖^2 := by
    simpa only [F,inner_sub_right] using (parseval b (x s - x t)).tsum_eq
  have hp (i) : Tendsto (fun s => F s i) (𝓝[S] t) (𝓝 (0:ℝ)) := by
    have h := (((hc i t ht).tendsto).sub_const ⟪b i,x t⟫).pow 2
    simpa only [F,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] using h
  have hd : ∀ᶠ s in 𝓝[S] t, ∀ i, ‖F s i‖ ≤ 4 * M i := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    intro i
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [hb s hs i,hb t ht i,sq_nonneg (⟪b i,x s⟫ + ⟪b i,x t⟫)]
  have h := tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ => (0:ℝ))
    (hm.mul_left 4) hp hd
  simp only [tsum_zero,he] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

theorem reconstruct_continuous {S : Set ℝ}
    (hc : ∀ i, ContinuousOn (q i) S)
    {M : ι → ℝ} (hm : Summable M) (hb : ∀ t ∈ S, ∀ i, (q i t)^2 ≤ M i) :
    ContinuousOn (reconstruct b q) S := by
  have he (t) (ht : t ∈ S) (i) : ⟪b i,reconstruct b q t⟫ = q i t :=
    coord_reconstruct b (Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (hb t ht) hm) i
  apply continuous_series b _ _ hm
  · intro t ht i
    rw [he t ht]
    exact hb t ht i
  · exact fun i => (hc i).congr fun t ht => he t ht i

end
end NoSlip.Series
