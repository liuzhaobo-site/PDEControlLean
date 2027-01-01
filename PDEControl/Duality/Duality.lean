/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

public import PDEControl.Duality.ObservationFunctional

@[expose] public section

namespace PDEControl.Duality

noncomputable section

variable {E H U : Type*}
variable [AddCommGroup E] [Module ℝ E]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable [CompleteSpace U]

/-- Use Riesz representation to obtain a control for each datum with the given cost bound. -/
theorem observability_implies_control
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hC : 0 ≤ C)
    (hobs : ∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖) :
    ∀ z : H, ∃ g : U,
      ‖g‖ ≤ C * ‖z‖ ∧
        ∀ φ : E,
          inner ℝ g (B φ) =
            -inner ℝ z (A φ) := by

  intro z

  obtain ⟨L, hLnorm, hL⟩ :=
    exists_extended_control_functional A B C hC hobs z

  let g : U :=
    (InnerProductSpace.toDual ℝ U).symm L

  have hg_norm : ‖g‖ = ‖L‖ := by
    exact
      (InnerProductSpace.toDual ℝ U).symm.norm_map L

  refine ⟨g, hg_norm.le.trans hLnorm, ?_⟩

  intro φ

  calc
    inner ℝ g (B φ) = L (B φ) := by
      exact InnerProductSpace.toDual_symm_apply

    _ = -inner ℝ z (A φ) := hL φ

omit [CompleteSpace U] in

/-- Recover observability from a uniform control bound without assuming completeness of U. -/
theorem control_implies_observability
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hC : 0 ≤ C)
    (hcontrol : ∀ z : H, ∃ g : U,
      ‖g‖ ≤ C * ‖z‖ ∧
        ∀ φ : E,
          inner ℝ g (B φ) =
            -inner ℝ z (A φ)) :
    ∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖ := by

  intro φ

  by_cases hzero : A φ = 0

  · rw [hzero, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)

  · have hpos : 0 < ‖A φ‖ :=
      norm_pos_iff.mpr hzero

    obtain ⟨g, hg, hpair⟩ :=
      hcontrol (A φ)

    have hidentity :
        inner ℝ g (B φ) =
          -inner ℝ (A φ) (A φ) :=
      hpair φ

    have hsq :
        ‖A φ‖ * ‖A φ‖ =
          ‖inner ℝ g (B φ)‖ := by

      rw [hidentity, norm_neg,
        real_inner_self_eq_norm_mul_norm]

      exact
        (Real.norm_of_nonneg
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm

    have hineq :
        ‖A φ‖ * ‖A φ‖ ≤
          ‖A φ‖ * (C * ‖B φ‖) := by

      calc
        ‖A φ‖ * ‖A φ‖ =
            ‖inner ℝ g (B φ)‖ := hsq

        _ ≤ ‖g‖ * ‖B φ‖ :=
          norm_inner_le_norm (𝕜 := ℝ) _ _

        _ ≤ (C * ‖A φ‖) * ‖B φ‖ :=
          mul_le_mul_of_nonneg_right hg (norm_nonneg _)

        _ = ‖A φ‖ * (C * ‖B φ‖) := by
          rw [mul_comm C ‖A φ‖, mul_assoc]

    exact le_of_mul_le_mul_left hineq hpos

/-- Equivalence of observability and the existence of controls with the same nonnegative cost constant. -/
theorem observability_iff_control
    (A : E →ₗ[ℝ] H)
    (B : E →ₗ[ℝ] U)
    (C : ℝ)
    (hC : 0 ≤ C) :
    (∀ φ : E, ‖A φ‖ ≤ C * ‖B φ‖) ↔
      (∀ z : H, ∃ g : U,
        ‖g‖ ≤ C * ‖z‖ ∧
          ∀ φ : E,
            inner ℝ g (B φ) =
              -inner ℝ z (A φ)) := by

  constructor

  · exact observability_implies_control A B C hC

  · exact control_implies_observability A B C hC

end

end PDEControl.Duality
