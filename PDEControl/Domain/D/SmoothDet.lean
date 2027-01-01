/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.JacobianBounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-! Smooth dependence of the determinant, in a fixed finite-dimensional
basis. This is used both at positive times and in a neighborhood of zero. -/
namespace NoSlip.Push
noncomputable section
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

theorem determinant_smooth {f : F → E →L[ℝ] E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => (f x).det) := by
  let b := Module.finBasis ℝ E
  change ContDiff ℝ ∞ (fun x => LinearMap.det ((f x) : E →ₗ[ℝ] E))
  simp_rw [← LinearMap.det_toMatrix b,Matrix.det_apply']
  refine ContDiff.sum (fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_))
  simp_rw [LinearMap.toMatrix_apply]
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp
    (hf.clm_apply (contDiff_const (c := b i)))

omit [FiniteDimensional ℝ E] in
theorem differential_smooth {G : E → E} (hg : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun z : ℝ × E => differential G z.1 z.2) :=
  contDiff_const.add (contDiff_fst.smul ((hg.fderiv_right (m := ∞) (by simp)).comp contDiff_snd))

end
end NoSlip.Push
