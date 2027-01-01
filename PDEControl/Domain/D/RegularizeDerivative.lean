/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.ZeroExtension
public import PDEControl.Domain.D.WholeMollifier

@[expose] public section

/-! Differentiate the regularization of a Dirichlet datum. Since the
boundary term is already excluded by the ambient test definition,
the derivative is the same regularization of the extended derivative. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS MeasureTheory Set Filter
open scoped ContDiff Convolution
variable {d : ℕ} {D : Set (Space d)} {v : NS.Field D} {q : Grad D}

theorem smoothBy_partial {φ : Space d → ℝ} (hφ : ScalarTest φ)
    {f : Space d → Space d} (hf : LocallyIntegrable f volume) (x w : Space d) :
    fderiv ℝ (smoothBy φ f) x w = ∫ y, fderiv ℝ φ (x-y) w • f y := by
  let L := (scalarOp d).precompL (Space d)
  have he := hφ.2.hasFDerivAt_convolution_left (scalarOp d) (hφ.1.of_le (by simp)) hf x
  have hi : Integrable (fun y => L (fderiv ℝ φ (x-y)) (f y)) volume :=
    (hφ.2.fderiv ℝ).convolutionExists_right L.flip hf (hφ.1.continuous_fderiv (by simp)) x
  rw [smoothBy,he.fderiv,convolution_eq_swap,ContinuousLinearMap.integral_apply hi]
  rfl

theorem regularize_derivative (hd : IsOpen D) (hv : Dirichlet v q) (n : ℕ)
    (x : Space d) (i : Fin d) :
    fderiv ℝ (regularize (extendZero v) n) x (axis i) = regularize (extendZero (q i)) n x := by
  have hφ := bump_test d n
  have h := extend_derivative hd hv (reflected_test hφ x) i
  simp only [reflected_deriv hφ,neg_smul,integral_neg,neg_inj] at h
  unfold regularize
  rw [smoothBy_partial hφ ((extend_mem hd v).locallyIntegrable (by norm_num)),h,
    smoothBy,convolution_eq_swap]
  rfl

end
end NoSlip.Push
