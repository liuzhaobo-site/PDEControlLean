/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Fatou plus the parallelogram law. No pointwise bound on the data
is needed for this strong L² convergence criterion. -/
namespace NoSlip.Push
noncomputable section
open MeasureTheory Filter
open scoped Topology
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
variable {μ : Measure X} {w : Lp E 2 μ} {u : ℕ → Lp E 2 μ}

theorem ae_norm_bound {C : ℝ} (hC : 0 ≤ C) (hb : ∀ n, ‖u n‖ ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (w x))) : ‖w‖ ≤ C := by
  have he : eLpNorm w 2 μ ≤ ‖C‖ₑ := by
    apply Lp.eLpNorm_le_of_ae_tendsto _ (fun n => Lp.aestronglyMeasurable (u n))
      (Lp.aestronglyMeasurable w) ht
    filter_upwards with n
    rw [← Lp.eNorm_def,eNorm_le_iff_norm_le,Real.norm_of_nonneg hC]
    exact hb n
  rwa [← Lp.eNorm_def,eNorm_le_iff_norm_le,Real.norm_of_nonneg hC] at he

theorem ae_add_fixed (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (w x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (u n + w) x) atTop (𝓝 ((w+w) x)) := by
  have h : ∀ᵐ x ∂μ, ∀ n, (u n + w) x = u n x + w x :=
    ae_all_iff.mpr (fun n => Lp.coeFn_add _ _)
  filter_upwards [ht,h,Lp.coeFn_add w w] with x hx ha hw
  simp only [ha,hw,Pi.add_apply]
  exact hx.add tendsto_const_nhds

variable [InnerProductSpace ℝ E]

theorem strong_of_ae_contraction (hb : ∀ n, ‖u n‖ ≤ ‖w‖)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (w x))) :
    Tendsto u atTop (𝓝 w) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra h
  have hf : ∃ᶠ n in atTop, ¬dist (u n) w < ε := 
    fun hneg => h (hneg.mono fun _ hn => not_not.mp hn)
  obtain ⟨k,hk,hs⟩ := exists_seq_forall_of_frequently hf
  let C := 4 * ‖w‖^2 - ε^2
  have hu (n : ℕ) : ‖u (k n) + w‖^2 ≤ C := by
    have hn := le_of_not_gt (hs n)
    rw [dist_eq_norm] at hn
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hb (k n)) 2
    have h2 := pow_le_pow_left₀ hε.le hn 2
    dsimp [C]
    linarith [parallelogram_law_with_norm ℝ (u (k n)) w]
  have hC := le_trans (sq_nonneg _) (hu 0)
  have ha : ‖w + w‖ ≤ Real.sqrt C :=
    ae_norm_bound (u := fun n => u (k n) + w) (Real.sqrt_nonneg _)
      (fun n => Real.le_sqrt_of_sq_le (hu n)) ((ae_add_fixed ht).mono fun _ hx => hx.comp hk)
  rw [← two_smul ℝ w,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at ha
  have hz := (Real.le_sqrt (by positivity) hC).mp ha
  dsimp [C] at hz
  nlinarith

end
end NoSlip.Push
