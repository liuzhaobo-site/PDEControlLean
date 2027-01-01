/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Local heat estimate on [h,2h]. Z is the squared masked norm, D
the squared masked gradient, and W the masked generator norm. The two
integration-by-parts errors have size at most K sqrt(Z) and K W.
The linearly decreasing prefactor removes the Gronwall term. -/
@[expose] public section
namespace PDEControl.NS.HeatLocal
noncomputable section
open Set

theorem local_slope {h r K z d w e f : ℝ} (hh : 0 < h) (hr : r ∈ Icc h (2*h))
    (hd : 0 ≤ d) (he : |e| ≤ K*z) (hf : |f| ≤ K*w) :
    -(z^2 + (r-h)*d) + (3*h-r) *
      (-2*(d+e) + (d + (r-h)*(-2*(w^2-f)))) ≤ 6*h^2*K^2 := by
  have hp : 0 ≤ 3*h-r := by linarith [hr.2]
  have hm : 0 ≤ r-h := sub_nonneg.mpr hr.1
  have h₁ : -2*(d+e) + (d + (r-h)*(-2*(w^2-f))) ≤ 2*K*z + h*K^2 := by
    have h₂ : -2*(w^2-f) ≤ K^2 := by
      linarith only [(abs_le.mp hf).2,sq_nonneg (K-w),sq_nonneg w]
    linarith only [hd,(abs_le.mp he).1,mul_le_mul_of_nonneg_left h₂ hm,
      mul_le_mul_of_nonneg_right hr.2 (sq_nonneg K)]
  have h₃ : 0 ≤ 2*K*z + h*K^2 := by
    linarith only [(abs_nonneg e).trans he,mul_nonneg hh.le (sq_nonneg K)]
  have h₄ := (mul_le_mul_of_nonneg_left h₁ hp).trans
    (mul_le_mul_of_nonneg_right (show 3*h-r ≤ 2*h by linarith [hr.1]) h₃)
  linarith only [h₄,sq_nonneg (z-2*h*K),mul_nonneg hm hd]

theorem local_energy {h K : ℝ} {Z D : ℝ → ℝ} (hh : 0 < h)
    (hZ : ContinuousOn Z (Icc h (2*h))) (hD : ContinuousOn D (Icc h (2*h)))
    (hstep : ∀ r ∈ Ioo h (2*h), ∃ z w e f : ℝ, Z r = z^2 ∧ 0 ≤ D r ∧
      |e| ≤ K*z ∧ |f| ≤ K*w ∧
      HasDerivAt Z (-2*(D r + e)) r ∧ HasDerivAt D (-2*(w^2-f)) r) :
    Z (2*h) + h * D (2*h) ≤ 2 * Z h + 6*h^2*K^2 := by
  let P : ℝ → ℝ := fun u =>
    (3*h-u) * (Z u + (u-h) * D u) - u * (6*h^2*K^2)
  have hc : ContinuousOn P (Icc h (2*h)) :=
    ((continuousOn_const.sub continuousOn_id).mul
      (hZ.add ((continuousOn_id.sub continuousOn_const).mul hD))).sub
      (continuousOn_id.mul continuousOn_const)
  have hd (r : ℝ) (hr : r ∈ Ioo h (2*h)) : ∃ y : ℝ, HasDerivAt P y r ∧ y ≤ 0 := by
    obtain ⟨z,w,e,f,hz,hd',he,hf,hz',hd''⟩ := hstep r hr
    have hi := hasDerivAt_id' r
    have hp := ((hi.const_sub (3*h)).mul (hz'.add ((hi.sub_const h).mul hd''))).sub
      (hi.mul_const (6*h^2*K^2))
    refine ⟨_,hp,?_⟩
    simp only [Pi.add_apply,Pi.mul_apply,hz]
    linarith only [local_slope hh (Ioo_subset_Icc_self hr) hd' he hf]
  have hm : AntitoneOn P (Icc h (2*h)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
    · rw [interior_Icc]
      intro r hr
      obtain ⟨_,hp,_⟩ := hd r hr
      exact hp.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      obtain ⟨_,hp,hy⟩ := hd r hr
      exact hp.deriv.trans_le hy
  have h₂ : h ≤ 2*h := by linarith
  have he := hm (left_mem_Icc.mpr h₂) (right_mem_Icc.mpr h₂) h₂
  unfold P at he
  apply le_of_mul_le_mul_left _ hh
  linarith only [he]

end
end PDEControl.NS.HeatLocal
