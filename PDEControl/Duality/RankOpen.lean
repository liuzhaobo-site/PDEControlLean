/- Modified by PDEControlLean from NoSlip Feedback/RankOpen.lean (Apache-2.0).
   Changes to module visibility, imports, namespace and documentation. See NOTICE.md. -/
module
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
namespace PDEControl.Duality

open Set

/-- Surjectivity is equivalent to an invertible square product with a right factor. -/
theorem matrix_surjective_iff_right_minor {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ) :
    Function.Surjective A.mulVec ↔
      ∃ B : Matrix (Fin d) (Fin r) ℝ, (A * B).det ≠ 0 := by
  classical
  constructor
  · intro hx
    choose v hv using fun j : Fin r => hx (Pi.single j 1)
    let B : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i j => v j i
    have hAB : A * B = 1 := by
      ext i j
      have h := congrFun (hv j) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
        B, Pi.single_apply, eq_comm] using h
    exact ⟨B, by simp [hAB]⟩
  · rintro ⟨B,hB⟩ y
    let M := A * B
    have hdM : IsUnit M.det := isUnit_iff_ne_zero.mpr hB
    refine ⟨B.mulVec (M⁻¹.mulVec y), ?_⟩
    rw [Matrix.mulVec_mulVec]
    change M.mulVec (M⁻¹.mulVec y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdM, Matrix.one_mulVec]

/-- Surjectivity of a continuous finite matrix family is open. A right inverse
at a full-rank parameter gives a square determinant that stays nonzero nearby. -/
theorem isOpen_surjective_mulVec {X : Type*} [TopologicalSpace X]
    {r d : ℕ} (A : X → Matrix (Fin r) (Fin d) ℝ) (hA : Continuous A) :
    IsOpen {x | Function.Surjective (A x).mulVec} := by
  classical
  have hset : {x | Function.Surjective (A x).mulVec} =
      ⋃ B : Matrix (Fin d) (Fin r) ℝ, {x | ((A x) * B).det ≠ 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, matrix_surjective_iff_right_minor]
  rw [hset]
  exact isOpen_iUnion fun B => isOpen_ne.preimage ((hA.matrix_mul continuous_const).matrix_det)

end PDEControl.Duality