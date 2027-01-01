module
public import PDEControl.Duality.InteriorHeat

@[expose] public section
namespace PDEControl.Duality
open Real MeasureTheory Set Papers.arxiv_2008_02094
open scoped RealInnerProductSpace

/-- Each L² basis vector has a smooth representative with zero wall traces and eigenvalue (n+1)². -/
theorem dirichlet_eigenfunction (n : ℕ) :
    ∃ e : ℝ → ℝ, (⇑(sineBasis n) =ᵐ[volume.restrict (Ioo 0 π)] e) ∧
      ContDiff ℝ ⊤ e ∧ e 0 = 0 ∧ e π = 0 ∧
      ∀ x, deriv (deriv e) x = -heatRate n * e x := by
  let k : ℝ := ((n+1 : ℕ) : ℝ)
  let c := √(2/π)
  refine ⟨fun x => c * sin (k*x),sineBasis_ae_eq n,by fun_prop,by simp,?_,?_⟩
  · change c * sin (k*π) = 0
    rw [show sin (k*π) = 0 from sin_nat_mul_pi (n+1),mul_zero]
  · intro x
    have h : deriv (fun x => c * sin (k*x)) = fun x => c * (cos (k*x)*k) := by
      funext y
      simpa using ((((hasDerivAt_id' y).const_mul k).sin).const_mul c).deriv
    rw [h]
    have hd := (((((hasDerivAt_id' x).const_mul k).cos).mul_const k).const_mul c).deriv
    convert hd using 1
    change -(k^2) * (c * sin (k*x)) = _
    ring

/-- The heat propagator acts on every Dirichlet eigenfunction by its exact decay factor. -/
theorem sine_heat_eigenvector {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    sineHeat t (sineBasis n) = exp (-heatRate n*t) • sineBasis n := by
  apply sine_ext
  intro m
  rw [sine_heat_coeff,real_inner_smul_right,orthonormal_iff_ite.mp sineBasis.orthonormal m n]
  split
  · subst m; simp [heatWeight,max_eq_left ht]
  · simp

end PDEControl.Duality
