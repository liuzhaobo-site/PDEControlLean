/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.Coordinates

@[expose] public section

/-! An operator between two real Hilbert spaces with the same
coefficient index. No choice of a summation order is needed. -/
namespace NoSlip.Form
noncomputable section
open Filter Set
open scoped RealInnerProductSpace
variable {ι H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup G] [InnerProductSpace ℝ G]
variable (b : HilbertBasis ι ℝ H) (c : HilbertBasis ι ℝ G)
variable {a : ι → ℝ} {M : ℝ}

theorem multiplier_exists (h : ∀ i, |a i| ≤ M) (x : H) :
    ∃ y : G, ∀ i, ⟪c i,y⟫ = a i * ⟪b i,x⟫ := by
  apply realize c
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_ ((parseval b x).summable.mul_left (M^2))
  intro i
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (sq_nonneg _)

def multiplierLinear (h : ∀ i, |a i| ≤ M) : H →ₗ[ℝ] G where
  toFun x := (multiplier_exists b c h x).choose
  map_add' x y := by
    apply eq_of_coeff c
    intro i
    rw [inner_add_right,(multiplier_exists b c h _).choose_spec i,
      (multiplier_exists b c h _).choose_spec i,(multiplier_exists b c h _).choose_spec i,
      inner_add_right,mul_add]
  map_smul' t x := by
    apply eq_of_coeff c
    intro i
    rw [RingHom.id_apply,real_inner_smul_right,(multiplier_exists b c h _).choose_spec i,
      (multiplier_exists b c h _).choose_spec i,real_inner_smul_right,mul_left_comm]

theorem multiplier_norm (hM : 0 ≤ M) (h : ∀ i, |a i| ≤ M) (x : H) :
    ‖multiplierLinear b c h x‖ ≤ M * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hM (norm_nonneg _))
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) (parseval c _) ((parseval b x).mul_left (M^2))
  have he : ⟪c i,multiplierLinear b c h x⟫ = a i * ⟪b i,x⟫ :=
    (multiplier_exists b c h x).choose_spec i
  rw [he,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (sq_nonneg _)

def multiplier (hM : 0 ≤ M) (h : ∀ i, |a i| ≤ M) : H →L[ℝ] G :=
  (multiplierLinear b c h).mkContinuous M (multiplier_norm b c hM h)

theorem multiplier_coeff (hM : 0 ≤ M) (h : ∀ i, |a i| ≤ M) (x : H) (i : ι) :
    ⟪c i,multiplier b c hM h x⟫ = a i * ⟪b i,x⟫ :=
  (multiplier_exists b c h x).choose_spec i

end
end NoSlip.Form
