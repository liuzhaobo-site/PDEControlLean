/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.Piola
public import PDEControl.Domain.D.WeakSol
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-! Global divergence preservation for the actual Piola transformation.
There is no regularity assumption on the vector field in the identity. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter MeasureTheory
open scoped ContDiff
variable {d : ℕ} {D : Set (Space d)} {G f : Space d → Space d}

theorem piola_chain (m : Motion D G) (f : Space d → Space d)
    {φ : Space d → ℝ} (hφ : ScalarTest φ) (x : Space d) :
    |(differential G m.t x).det| • fderiv ℝ φ (m.e x) (piola m f (m.e x)) =
      fderiv ℝ (φ ∘ m.e) x (f x) := by
  have h := (((hφ.1.differentiable (by simp)) (m.e x)).hasFDerivAt.comp x (m.deriv x))
  rw [piola_apply,h.fderiv,abs_of_pos (m.det_pos x),map_smul,smul_inv_smul₀ (m.det_pos x).ne']
  rfl

theorem piola_pair (m : Motion D G) (f : Space d → Space d)
    {φ : Space d → ℝ} (hφ : ScalarTest φ) :
    (∫ y, fderiv ℝ φ y (piola m f y)) = ∫ x, fderiv ℝ (φ ∘ m.e) x (f x) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := m.e) (f' := differential G m.t) MeasurableSet.univ
    (fun x _ => (m.deriv x).hasFDerivWithinAt) m.e.injective.injOn
    (fun y => fderiv ℝ φ y (piola m f y))
  rw [image_univ,m.e.surjective.range_eq,setIntegral_univ,setIntegral_univ] at h
  simp_rw [piola_chain m f hφ] at h
  exact h

theorem piola_weak (m : Motion D G) (hf : Weak univ f) : Weak univ (piola m f) := by
  intro φ hφ
  rw [setIntegral_univ,piola_pair m f hφ]
  simpa only [setIntegral_univ] using
    hf (φ ∘ m.e) ⟨hφ.1.comp m.smooth,hφ.2.comp_homeomorph m.e⟩

end
end NoSlip.Push
