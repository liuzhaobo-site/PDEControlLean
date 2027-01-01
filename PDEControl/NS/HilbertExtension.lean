/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain

/-! TeX 387–391. Extend from a possibly nonclosed trace subspace into
a complete target by completion and orthogonal projection. Applying
this result twice extends a bounded bilinear form. -/
@[expose] public section
namespace PDEControl.NS.HilbertExtension
noncomputable section
open Set Topology
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem hilbert_extension (S : Submodule ℝ H) (f : S →L[ℝ] V) :
    ∃ g : H →L[ℝ] V, ∀ x : S, g x = f x := by
  let T := S.topologicalClosure
  have hT : IsClosed (T : Set H) := S.isClosed_topologicalClosure
  have : CompleteSpace T := hT.completeSpace_coe
  let i : S →L[ℝ] T := (Submodule.inclusion S.le_topologicalClosure).mkContinuous 1
    (fun x => by rw [one_mul]; exact le_rfl)
  have hdist : Isometry i := fun _ _ => rfl
  have hi : DenseRange i :=
    (denseRange_inclusion_iff (s := (S : Set H)) (t := closure (S : Set H))
      subset_closure).mpr (Subset.refl _)
  refine ⟨(f.extend i).comp T.orthogonalProjectionOnto,?_⟩
  intro x
  change f.extend i (T.orthogonalProjectionOnto (i x : H)) = f x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact f.extend_eq hi hdist.isUniformInducing x

theorem hilbert_bilinear (S : Submodule ℝ H) (f : S →L[ℝ] S →L[ℝ] ℝ) :
    ∃ g : H →L[ℝ] H →L[ℝ] ℝ, ∀ x y : S, g x y = f x y := by
  obtain ⟨l,hl⟩ := hilbert_extension (V := S →L[ℝ] ℝ) S f
  obtain ⟨r,hr⟩ := hilbert_extension (V := H →L[ℝ] ℝ) S l.flip
  refine ⟨r.flip,?_⟩
  intro x y
  change r y x = f x y
  rw [hr y]
  change l x y = f x y
  rw [hl x]

end
end PDEControl.NS.HilbertExtension
