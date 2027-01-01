/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.NS.ClassicalSlice
public import PDEControl.Domain.NS.WeakNormal

@[expose] public section

/-! Ambient divergence testing for solenoidal fields and their zero extensions. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set MeasureTheory Filter
open scoped RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)} {f : Space d → Space d}

def Weak (D : Set (Space d)) (f : Space d → Space d) : Prop :=
  ∀ φ : Space d → ℝ, ScalarTest φ → ∫ x in D, fderiv ℝ φ x (f x) = 0

theorem grad_action (φ : Space d → ℝ) (x v : Space d) :
    ⟪grad φ x,v⟫ = fderiv ℝ φ x v := by
  have he := congrArg (fderiv ℝ φ x) (axis_expansion v)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial]
  simp only [map_sum,map_smul,smul_eq_mul] at he
  exact he

theorem weak_iff {v : NS.Field D} (he : (fun x => v x) =ᵐ[volume.restrict D] f) :
    Weak D f ↔ v ∈ sol D := by
  rw [weak_normal_iff]
  have eq (φ : Space d → ℝ) :
      (∫ x in D, ⟪grad φ x,v x⟫) = ∫ x in D, fderiv ℝ φ x (f x) := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [grad_action,hx]
  simp_rw [eq]
  rfl

theorem Weak.extend (h : Weak D f) (hd : MeasurableSet D) : Weak univ (D.indicator f) := by
  intro φ hφ
  have e : (fun x => fderiv ℝ φ x (D.indicator f x)) =
      D.indicator (fun x => fderiv ℝ φ x (f x)) := by
    ext x
    by_cases hx : x ∈ D <;> simp [hx]
  rw [setIntegral_univ,e,integral_indicator hd]
  exact h φ hφ

theorem Weak.neg (h : Weak D f) : Weak D (-f) := by
  intro φ hφ
  simp only [Pi.neg_apply,map_neg,integral_neg,h φ hφ,neg_zero]

end
end NoSlip.Push
