/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section

/-! A common bound and almost everywhere convergence on a finite space
yield actual Lᵖ convergence for every finite exponent at least one. -/
namespace NoSlip.Push
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
variable {μ : Measure X} [IsFiniteMeasure μ] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
variable {f : ℕ → X → E} {g : X → E}

set_option maxHeartbeats 800000 in
theorem bounded_toLp (hp' : p ≠ ∞) (hf : ∀ n, MemLp (f n) p μ) (hg : MemLp g p μ)
    (C : ℝ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  have hm := fun n => (hf n).aestronglyMeasurable
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr
  apply tendsto_Lp_finite_of_tendsto_ae hp.out hp' hm hg _ ht
  have h : UnifIntegrable (fun _ : ℕ => fun _ : X => C) p μ :=
    unifIntegrable_const hp.out hp' (memLp_const C)
  apply unifIntegrable_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := unifIntegrable_iff.mp h ε hε
  refine ⟨δ,hδ,fun n s hs => le_trans ?_ (hsmall n s hs)⟩
  apply eLpNorm_mono_ae (hm n).restrict
  filter_upwards [(hb n).filter_mono ae_restrict_le] with x hx
  rw [Real.norm_eq_abs]
  exact hx.trans (le_abs_self C)

theorem bounded_target (hp' : p ≠ ∞) (hf : ∀ n, MemLp (f n) p μ) (w : Lp E p μ)
    (C : ℝ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (w x))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 w) := by
  simpa only [Lp.toLp_coeFn] using bounded_toLp hp' hf (Lp.memLp w) C hb ht

end
end NoSlip.Push
