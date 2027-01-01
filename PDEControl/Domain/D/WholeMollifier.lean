/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.MollifierSquare
public import PDEControl.Domain.D.FatouL2
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

@[expose] public section

/-! Ambient strong L² convergence, even for fields with no bounded
representative and no boundary regularity. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS MeasureTheory Set Filter
open scoped Convolution Topology Pointwise
variable {d : ℕ} {f : Space d → Space d} {K : Set (Space d)}

def regularize (f : Space d → Space d) (n : ℕ) := smoothBy (bump d n) f

theorem regularize_mem (hf : MemLp f 2 volume) (n : ℕ) :
    MemLp (regularize f n) 2 volume :=
  smoothBy_two n hf (hf.locallyIntegrable (by norm_num))

theorem regularize_limit (hf : MemLp f 2 volume) :
    Tendsto (fun n => (regularize_mem hf n).toLp (regularize f n)) atTop (𝓝 (hf.toLp f)) := by
  have hl := hf.locallyIntegrable (by norm_num)
  have h : ∀ᵐ x ∂volume, Tendsto (fun n => regularize f n x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := kernel d) (radius_limit d) (Eventually.of_forall (radius_ratio d)) hl
  apply strong_of_ae_contraction (fun n => smoothBy_contraction n hf hl)
  have he : ∀ᵐ x ∂volume, ∀ n, (regularize_mem hf n).toLp (regularize f n) x = regularize f n x :=
    ae_all_iff.mpr fun n => (regularize_mem hf n).coeFn_toLp
  filter_upwards [h,he,hf.coeFn_toLp] with x hx hy hz
  rw [hz]
  exact hx.congr' (Eventually.of_forall fun n => (hy n).symm)

theorem regularize_supp (hk : IsCompact K) (hs : Function.support f ⊆ K) (n : ℕ) :
    tsupport (regularize f n) ⊆ tsupport (bump d n) + K := by
  apply closure_minimal _ (((bump_test d n).2.isCompact.add hk).isClosed)
  exact (support_convolution_subset (scalarOp d) (μ := volume) (f := bump d n) (g := f)).trans
    (add_subset_add subset_closure hs)

end
end NoSlip.Push
