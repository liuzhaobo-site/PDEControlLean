/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.NS.ClassicalSlice

@[expose] public section

/-! The trace functional evaluates a rank-one map by contraction.
Factoring it as a continuous linear map makes integration commute
with the entire finite sum in the divergence. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS ContinuousLinearMap
variable {d : ℕ}

def traceOp (d : ℕ) : (Space d →L[ℝ] Space d) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun A := ∑ i, A (axis i) i
    map_add' A B := by simp [Finset.sum_add_distrib]
    map_smul' c A := by simp [Finset.mul_sum] }

def scalarOp (d : ℕ) : ℝ →L[ℝ] Space d →L[ℝ] Space d := lsmul ℝ ℝ

theorem trace_contract (a : Space d →L[ℝ] ℝ) (v : Space d) :
    traceOp d ((scalarOp d).precompL (Space d) a v) = a v := by
  have h := congrArg a (axis_expansion v)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  change (∑ i, (a (axis i) • v) i) = a v
  simpa only [PiLp.smul_apply,smul_eq_mul,mul_comm] using h

theorem div_trace (f : Space d → Space d) (x : Space d) :
    divergence f x = traceOp d (fderiv ℝ f x) := rfl

end
end NoSlip.Push
