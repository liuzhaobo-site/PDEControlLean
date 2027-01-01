/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.EnergySpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! Completeness in the gradient norm follows from the closedness of
the zero-extended weak derivative. No assumption of a compact embedding. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)}

variable [NeZero d]

theorem gradients_closed (hd : Regular D) : IsClosed (gradients D : Set (Columns D)) := by
  apply isClosed_of_closure_subset
  intro g hg
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hg
  let u : ℕ → Energy D := fun n => ⟨f n,hf n⟩
  have hu : CauchySeq u := Metric.cauchySeq_iff.mpr ((Metric.cauchySeq_iff (u := f)).mp ht.cauchySeq)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete
    ((inclusion hd).lipschitzWith.uniformContinuous.comp_cauchySeq hu)
  refine ⟨v,?_⟩
  have hv' := tendsto_subtype_rng.mp hv
  have hq := (PiLp.continuous_ofLp 2 (fun _ : Fin d => NS.Field D)).continuousAt.tendsto.comp ht
  exact WeakJacobian.limit hv' hq (Eventually.of_forall fun n => inclusion_graph hd (u n))

theorem energy_complete (hd : Regular D) : CompleteSpace (Energy D) :=
  (gradients_closed hd).completeSpace_coe

def solve (hd : Regular D) : State D →L[ℝ] Energy D :=
  letI := energy_complete hd
  (inclusion hd).adjoint

theorem solve_test (hd : Regular D) (f : State D) (x : Energy D) :
    ⟪solve hd f,x⟫ = ⟪f,inclusion hd x⟫ := by
  let _ := energy_complete hd
  exact (inclusion hd).adjoint_inner_left x f

theorem solve_unique (hd : Regular D) (f : State D) (w : Energy D)
    (h : ∀ x, ⟪w,x⟫ = ⟪f,inclusion hd x⟫) : w = solve hd f := by
  apply ext_inner_right ℝ
  intro x
  rw [h,solve_test]

theorem solve_injective (hd : Regular D) : Function.Injective (solve hd) := by
  intro u v h
  apply ext_inner_right ℝ
  intro z
  have hc : IsClosed {w : State D | ⟪u,w⟫ = ⟪v,w⟫} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  refine closure_minimal (s := range (inclusion hd)) ?_ hc (inclusion_dense hd z)
  rintro _ ⟨x,rfl⟩
  exact (solve_test hd u x).symm.trans (h.symm ▸ solve_test hd v x : ⟪solve hd u,x⟫ = ⟪v,_⟫)

end
end NoSlip.Form
