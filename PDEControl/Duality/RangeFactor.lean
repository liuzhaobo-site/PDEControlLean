/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

namespace PDEControl.Duality

noncomputable section

variable {E H U : Type*}
variable [AddCommGroup E] [Module ℝ E]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- An observability inequality forces every vector invisible to B to lie in the kernel of A. -/
theorem ker_le_of_observability
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hobs : ∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖) :
    LinearMap.ker B ≤ LinearMap.ker A := by
  intro φ hφ

  have hB : B φ = 0 :=
    LinearMap.mem_ker.mp hφ

  have hA : ‖A φ‖ ≤ 0 := by
    simpa only [hB, norm_zero, mul_zero] using hobs φ

  exact LinearMap.mem_ker.mpr
    (norm_eq_zero.mp
      (le_antisymm hA (norm_nonneg _)))

/-- Equal observations give equal images under A. -/
theorem equal_observation_equal_initial
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hobs : ∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖)
    (φ ψ : E)
    (h : B φ = B ψ) :
    A φ = A ψ := by

  have hB : φ - ψ ∈ LinearMap.ker B := by
    apply LinearMap.mem_ker.mpr
    simp only [map_sub, h, sub_self]

  have hA : φ - ψ ∈ LinearMap.ker A :=
    ker_le_of_observability A B C hobs hB

  have hz : A (φ - ψ) = 0 :=
    LinearMap.mem_ker.mp hA

  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

/-- Factor A through the algebraic range of B using kernel inclusion. -/
def rangeFactor
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (hker : LinearMap.ker B ≤ LinearMap.ker A) :
    LinearMap.range B →ₗ[ℝ] H :=
  ((LinearMap.ker B).liftQ A hker).comp
    B.quotKerEquivRange.symm.toLinearMap

/-- Evaluate the range factor on an observed vector. -/
@[simp]
theorem rangeFactor_on_image
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (hker : LinearMap.ker B ≤ LinearMap.ker A)
    (φ : E) :
    rangeFactor A B hker (B.rangeRestrict φ) = A φ := by

  change
    ((LinearMap.ker B).liftQ A hker)
      (B.quotKerEquivRange.symm
        (⟨B φ, LinearMap.mem_range_self B φ⟩ :
          LinearMap.range B)) = A φ

  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- Transfer the observability estimate to every element of the range of B. -/
theorem rangeFactor_bound
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hobs : ∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖)
    (hker : LinearMap.ker B ≤ LinearMap.ker A)
    (u : LinearMap.range B) :
    ‖rangeFactor A B hker u‖ ≤ C * ‖u‖ := by

  obtain ⟨φ, hφ⟩ :=
    B.surjective_rangeRestrict u

  rw [← hφ, rangeFactor_on_image]

  change ‖A φ‖ ≤ C * ‖B φ‖

  exact hobs φ

/-- Bundle the range factor as a bounded real linear map without closing the range. -/
def continuousRangeFactor
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hobs : ∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖) :
    LinearMap.range B →L[ℝ] H :=

  let hk := ker_le_of_observability A B C hobs

  (rangeFactor A B hk).mkContinuous C
    (rangeFactor_bound A B C hobs hk)

/-- Evaluate the continuous factor on the image of a test vector. -/
@[simp]
theorem continuousRangeFactor_on_image
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hobs : ∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖)
    (φ : E) :
    continuousRangeFactor A B C hobs
      (B.rangeRestrict φ) = A φ := by

  change
    rangeFactor A B
      (ker_le_of_observability A B C hobs)
      (B.rangeRestrict φ) = A φ

  exact rangeFactor_on_image A B _ φ

/-- Bound the operator norm of the continuous range factor by the observation constant. -/
theorem continuousRangeFactor_norm_le
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hC : 0 ≤ C)
    (hobs : ∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖) :
    ‖continuousRangeFactor A B C hobs‖ ≤ C := by

  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u

  change
    ‖rangeFactor A B
      (ker_le_of_observability A B C hobs) u‖
        ≤ C * ‖u‖

  exact rangeFactor_bound A B C hobs _ u

end

end PDEControl.Duality
