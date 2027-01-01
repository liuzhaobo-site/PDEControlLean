/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

namespace PDEControl.NS.AdjointCalculus

open scoped ContDiff

noncomputable section

variable (E : Type*) [NormedAddCommGroup E]
variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Over the reals the Hilbert adjoint is a bounded real-linear operation
on the space of bounded operators. -/
def a19AdjointCLM : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  ({ toFun := fun A => A.adjoint
     map_add' := fun A B => map_add ContinuousLinearMap.adjoint A B
     map_smul' := by
       intro a A
       change (a • A).adjoint = a • A.adjoint
       apply ContinuousLinearMap.ext
       intro v
       apply ext_inner_right ℝ
       intro w
       simp [ContinuousLinearMap.adjoint_inner_left,
         real_inner_smul_left] } :
    (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E)).mkContinuous 1 (by
      intro A
      rw [one_mul]
      exact le_of_eq (ContinuousLinearMap.adjoint.norm_map A))

@[simp]
theorem a19_adjointCLM_apply (A : E →L[ℝ] E) :
    a19AdjointCLM E A = A.adjoint :=
  rfl

theorem a19_adjointCLM_norm_le : ‖a19AdjointCLM E‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  rw [a19_adjointCLM_apply, one_mul]
  exact le_of_eq (ContinuousLinearMap.adjoint.norm_map A)

/-- Time differentiation commutes with the actual real Hilbert adjoint. -/
theorem a19_adjoint_hasDerivAt (A : ℝ → E →L[ℝ] E)
    (A' : E →L[ℝ] E) (t : ℝ) (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s => (A s).adjoint) A'.adjoint t := by
  simpa only [Function.comp_def, a19_adjointCLM_apply] using
    (a19AdjointCLM E).hasFDerivAt.comp_hasDerivAt t hA

end

end PDEControl.NS.AdjointCalculus
