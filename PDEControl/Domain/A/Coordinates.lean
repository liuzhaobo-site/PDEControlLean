/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-! Coordinate uniqueness, Parseval and realization of square-summable
real coefficients, with no a priori enumeration of the index set. -/
namespace NoSlip.Form
noncomputable section
open scoped RealInnerProductSpace
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (b : HilbertBasis ι ℝ E)

theorem eq_of_coeff {x y : E} (h : ∀ i, ⟪b i,x⟫ = ⟪b i,y⟫) : x = y := by
  apply b.repr.injective
  ext i
  rw [b.repr_apply_apply,b.repr_apply_apply,h]

theorem parseval (x : E) : HasSum (fun i => ⟪b i,x⟫^2) (‖x‖^2) := by
  have h := b.hasSum_inner_mul_inner x x
  rw [real_inner_self_eq_norm_sq] at h
  simpa only [real_inner_comm x,sq] using h

theorem realize {a : ι → ℝ} (ha : Summable fun i => (a i)^2) :
    ∃ x : E, ∀ i, ⟪b i,x⟫ = a i := by
  have hm : Memℓp a 2 := by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using ha
  let z : lp (fun _ : ι => ℝ) 2 := ⟨a,hm⟩
  refine ⟨b.repr.symm z,fun i => ?_⟩
  rw [← b.repr_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  rfl

end
end NoSlip.Form
