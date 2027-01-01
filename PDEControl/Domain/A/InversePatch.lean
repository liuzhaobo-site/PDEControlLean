/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

@[expose] public section

/-! Shrink the local inverse so that the forward and inverse maps are
smooth on their *entire* open source and target. Smoothness at the
centre alone, at an infinite order, would not suffice. -/
namespace NoSlip.Charts
open Set Filter
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem smooth_inverse_patch {U : Set E} (ho : IsOpen U) {x : E} (hx : x ∈ U)
    {f : E → E} (hf : ContDiffOn ℝ ∞ f U)
    (hd : HasFDerivAt f (ContinuousLinearMap.id ℝ E) x) :
    ∃ e : OpenPartialHomeomorph E E, x ∈ e.source ∧ e.source ⊆ U ∧
      (⇑e) = f ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hc := hf.contDiffAt (ho.mem_nhds hx)
  have ht : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) x := hd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hc.toOpenPartialHomeomorph f ht hn
  have he : x ∈ e.source := hc.mem_toOpenPartialHomeomorph_source ht hn
  have hfd : ContinuousAt (fderiv ℝ f) x :=
    (hf.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt (ho.mem_nhds hx)
  have hinv : (fderiv ℝ f x).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ E,ht.fderiv.symm⟩
  have hv : {y | (fderiv ℝ f y).IsInvertible} ∈ 𝓝 x :=
    hfd.eventually hinv.eventually_nhds
  obtain ⟨V,hV,hvo,hxv⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) hv)
  let a := e.restrOpen V hvo
  have ha : ⇑a = f := rfl
  have hu : a.source ⊆ U := fun _ hy => (hV hy.2).1
  refine ⟨a,⟨he,hxv⟩,hu,ha,?_,?_⟩
  · rw [ha]
    exact hf.mono hu
  · intro y hy
    have hq := a.map_target hy
    have hc' : ContDiffAt ℝ ∞ f (a.symm y) := hf.contDiffAt (ho.mem_nhds (hu hq))
    obtain ⟨A,hA⟩ := (hV hq.2).2
    have hd' : HasFDerivAt a (A : E →L[ℝ] E) (a.symm y) := by
      rw [ha,hA]
      exact (hc'.differentiableAt hn).hasFDerivAt
    exact (a.contDiffAt_symm hy hd' hc').contDiffWithinAt

end NoSlip.Charts
