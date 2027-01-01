/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

public import PDEControl.Duality.RangeFactor

@[expose] public section

namespace PDEControl.Duality

noncomputable section

variable {E H U : Type*}
variable [AddCommGroup E] [Module ℝ E]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Pair the range factor with the negative of the initial datum. -/
def observationFunctional
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hobs : ∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖)
    (z : H) :
    LinearMap.range B →L[ℝ] ℝ :=
  -((innerSL ℝ z).comp
    (continuousRangeFactor A B C hobs))

/-- Expand the observation functional on an arbitrary range element. -/
theorem observationFunctional_apply
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hobs : ∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖)
    (z : H)
    (u : LinearMap.range B) :
    observationFunctional A B C hobs z u =
      -inner ℝ z (continuousRangeFactor A B C hobs u) := by

  simp only [observationFunctional,
    neg_apply,
    ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]

/-- Recover the signed duality pairing on observed test vectors. -/
@[simp]
theorem observationFunctional_on_image
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hobs : ∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖)
    (z : H)
    (φ : E) :
    observationFunctional A B C hobs z
      (B.rangeRestrict φ) =
        -inner ℝ z (A φ) := by

  rw [observationFunctional_apply,
    continuousRangeFactor_on_image]

/-- Bound the functional pointwise by C times the norms of the datum and the range element. -/
theorem observationFunctional_bound
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hobs : ∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖)
    (z : H)
    (u : LinearMap.range B) :
    ‖observationFunctional A B C hobs z u‖ ≤
      (C * ‖z‖) * ‖u‖ := by

  have hD :
      ‖continuousRangeFactor A B C hobs u‖ ≤
        C * ‖u‖ := by
    change
      ‖rangeFactor A B
        (ker_le_of_observability A B C hobs) u‖ ≤
          C * ‖u‖
    exact rangeFactor_bound A B C hobs _ u

  rw [observationFunctional_apply, norm_neg]

  calc
    ‖inner ℝ z (continuousRangeFactor A B C hobs u)‖
        ≤ ‖z‖ * ‖continuousRangeFactor A B C hobs u‖ :=
      norm_inner_le_norm (𝕜 := ℝ) _ _

    _ ≤ ‖z‖ * (C * ‖u‖) :=
      mul_le_mul_of_nonneg_left hD (norm_nonneg z)

    _ = (C * ‖z‖) * ‖u‖ := by
      rw [← mul_assoc, mul_comm ‖z‖ C]

/-- Bound the norm of the observation functional by C times the norm of the datum. -/
theorem observationFunctional_norm_le
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hC : 0 ≤ C)
    (hobs : ∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖)
    (z : H) :
    ‖observationFunctional A B C hobs z‖ ≤
      C * ‖z‖ := by

  exact ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC (norm_nonneg z))
    (observationFunctional_bound A B C hobs z)

/-- Use Hahn–Banach to extend the functional to the entire control space with the same bound. -/
theorem exists_extended_control_functional
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hC : 0 ≤ C)
    (hobs : ∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖)
    (z : H) :
    ∃ L : U →L[ℝ] ℝ,
      ‖L‖ ≤ C * ‖z‖ ∧
        ∀ φ : E, L (B φ) = -inner ℝ z (A φ) := by

  let ℓ : LinearMap.range B →L[ℝ] ℝ :=
    observationFunctional A B C hobs z

  have hℓ :
      ‖ℓ‖ ≤ C * ‖z‖ :=
    observationFunctional_norm_le A B C hC hobs z

  obtain ⟨L, hL, hnorm⟩ :=
    exists_extension_norm_eq (LinearMap.range B) ℓ

  refine ⟨L, ?_, ?_⟩

  · calc
      ‖L‖ = ‖ℓ‖ := hnorm
      _ ≤ C * ‖z‖ := hℓ

  · intro φ

    calc
      L (B φ) = ℓ (B.rangeRestrict φ) :=
        hL (B.rangeRestrict φ)

      _ = -inner ℝ z (A φ) :=
        observationFunctional_on_image A B C hobs z φ

end

end PDEControl.Duality
