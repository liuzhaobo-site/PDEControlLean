/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.GradientWeights
public import PDEControl.Domain.NS.ClassicalSlice

@[expose] public section

/-! Pointwise product and chain rules for the derivatives of a smooth
Piola transform. No weak first-derivative chain rule is assumed. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter
open scoped ContDiff
variable {d : ℕ} {D : Set (Space d)} {G f : Space d → Space d}

theorem derivative_expand (x u : Space d) (a : Space d →L[ℝ] Space d)
    (f : Space d → Space d) :
    a (fderiv ℝ f x u) = ∑ j : Fin d, (u j • a) (fderiv ℝ f x (axis j)) := by
  have he := congrArg (fun w => a (fderiv ℝ f x w)) (axis_expansion u)
  simp only [map_sum,map_smul] at he
  exact he.symm

set_option maxHeartbeats 1000000 in
theorem piola_gradient (hg : ContDiff ℝ ∞ G) (m : Motion D G)
    (hf : ContDiff ℝ ∞ f) (i : Fin d) (y : Space d) :
    fderiv ℝ (piola m f) y (axis i) =
      transport m (orderZero G i) f y +
      ∑ j : Fin d, transport m (orderOne G i j) (fun x => fderiv ℝ f x (axis j)) y := by
  let x := m.e.symm y
  let w := backAxis G i m.t x
  have hA := ((weight_smooth hg m).differentiable (by simp) x).hasFDerivAt
  have hF := (hf.differentiable (by simp) x).hasFDerivAt
  have he := ((hA.clm_apply hF).comp y (m.inverse_deriv y)).fderiv
  refine (congrArg (fun L : Space d →L[ℝ] Space d => L (axis i)) he).trans ?_
  change weight G m.t x (fderiv ℝ f x w) + fderiv ℝ (weight G m.t) x w (f x) = _
  rw [add_comm,derivative_expand]
  rfl

end
end NoSlip.Push
