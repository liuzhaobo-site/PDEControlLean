/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.RankTrace
public import PDEControl.Domain.D.ReflectedKernel
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

/-! Convolution with a scalar test converts a globally weakly solenoidal
locally integrable vector field into a classically solenoidal one. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS MeasureTheory Set
open scoped Convolution ContDiff
variable {d : ℕ} {f : Space d → Space d} {φ : Space d → ℝ}

def smoothBy (φ : Space d → ℝ) (f : Space d → Space d) : Space d → Space d :=
  φ ⋆[scalarOp d,volume] f

theorem smoothBy_smooth (hφ : ScalarTest φ) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (smoothBy φ f) :=
  hφ.2.contDiff_convolution_left (scalarOp d) hφ.1 hf

set_option maxHeartbeats 1000000 in
theorem smoothBy_div (hφ : ScalarTest φ) (hf : LocallyIntegrable f volume) (x : Space d) :
    divergence (smoothBy φ f) x = ∫ y, fderiv ℝ φ (x-y) (f y) := by
  let L := (scalarOp d).precompL (Space d)
  have he := hφ.2.hasFDerivAt_convolution_left (scalarOp d) (hφ.1.of_le (by simp)) hf x
  have hi : Integrable (fun y => L (fderiv ℝ φ (x-y)) (f y)) volume :=
    (hφ.2.fderiv ℝ).convolutionExists_right L.flip hf (hφ.1.continuous_fderiv (by simp)) x
  rw [div_trace,smoothBy,he.fderiv,convolution_eq_swap,← (traceOp d).integral_comp_comm hi]
  simp only [L,trace_contract]

theorem smoothBy_sol (hφ : ScalarTest φ) (hf : LocallyIntegrable f volume)
    (hw : Weak univ f) (x : Space d) : divergence (smoothBy φ f) x = 0 :=
  (smoothBy_div hφ hf x).trans (reflected_zero hφ hw x)

end
end NoSlip.Push
