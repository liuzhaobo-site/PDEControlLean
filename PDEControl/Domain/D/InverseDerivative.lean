/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.Motions
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-! The inverse Jacobian agrees with the differential of the inverse
map at the image point, and is jointly continuous at every (0,x). -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter
open scoped ContDiff Topology
variable {d : ℕ} {D : Set (Space d)} {G : Space d → Space d}

theorem Motion.inverse_eq (m : Motion D G) (x : Space d) :
    (differential G m.t x).inverse = fderiv ℝ m.e.symm (m.e x) := by
  have hi := ((m.inverse.differentiable (by simp)) (m.e x)).hasFDerivAt
  apply ContinuousLinearMap.inverse_eq
  · have h := m.deriv x
    have h' : HasFDerivAt m.e (differential G m.t x) (m.e.symm (m.e x)) := by
      rw [m.e.symm_apply_apply]; exact h
    have he : ⇑m.e ∘ ⇑m.e.symm = id := funext m.e.apply_symm_apply
    have hd := h'.comp (m.e x) hi
    rw [he] at hd
    exact hd.unique (hasFDerivAt_id _)
  · have he : ⇑m.e.symm ∘ ⇑m.e = id := funext m.e.symm_apply_apply
    have hd := hi.comp x (m.deriv x)
    rw [he] at hd
    exact hd.unique (hasFDerivAt_id _)

theorem Motion.inverse_deriv (m : Motion D G) (y : Space d) :
    HasFDerivAt m.e.symm (differential G m.t (m.e.symm y)).inverse y := by
  rw [m.inverse_eq,m.e.apply_symm_apply]
  exact ((m.inverse.differentiable (by simp)) y).hasFDerivAt

theorem Motion.matrix_inverse_cont (m : Motion D G) :
    Continuous (fun x => (differential G m.t x).inverse) := by
  simp_rw [m.inverse_eq]
  exact (m.inverse.continuous_fderiv (by simp)).comp m.e.continuous

theorem inverse_at_zero (hg : ContDiff ℝ ∞ G) (x : Space d) :
    ContinuousAt (fun z : ℝ × Space d => (differential G z.1 z.2).inverse) (0,x) := by
  have hi : (differential G 0 x).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ (Space d),(differential_zero _ _).symm⟩
  exact (hi.contDiffAt_map_inverse (n := 1)).continuousAt.tendsto.comp
    ((differential_continuous hg).tendsto (0,x))

end
end NoSlip.Push
