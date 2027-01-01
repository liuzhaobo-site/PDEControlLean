/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith

/-! Removing an interior time derivative by a weighted integration
by parts. Only continuity of the weighted endpoint pairing is needed.
There is no unweighted endpoint assumption on the derivative. -/
@[expose] public section
namespace PDEControl.NS.ObserveTime
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem time_cross {a b r : ℝ} (ha : 0 < a) (hr : r^2 ≤ a*b) (x y : E) :
    -(a*‖x‖^2+b*‖y‖^2) ≤ 2*(r*⟪x,y⟫) := by
  have h := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (abs_nonneg r)
  rw [← abs_mul] at h
  have g := (neg_le_abs _).trans h
  have hs := sq_nonneg (a*‖x‖ - |r| * ‖y‖)
  rw [sub_sq,mul_pow,mul_pow,sq_abs] at hs
  apply le_of_mul_le_mul_left _ ha
  linarith only [hs,mul_le_mul_of_nonneg_left g ha.le,
    mul_le_mul_of_nonneg_right hr (sq_nonneg ‖y‖)]

theorem time_elimination {u v z : ℝ → E} {a A B da : ℝ → ℝ} {L K ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 < ε) (h₀ : a 0 = 0) (h₁ : a L = 0)
    (hc : ContinuousOn (fun t => a t * ⟪v t,u t⟫) (Icc 0 L))
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt u (v t) t ∧ HasDerivAt v (z t) t ∧
      HasDerivAt a (da t) t)
    (hh : ∀ t ∈ Ioo 0 L, 0 < a t ∧ 0 < A t ∧ a t ^ 2 ≤ A t * B t ∧
      da t ^ 2 ≤ a t * (K*B t))
    (hi : IntegrableOn (fun t => a t * ‖v t‖^2) (Icc 0 L))
    (hj : IntegrableOn (fun t => A t * ‖z t‖^2) (Icc 0 L))
    (hk : IntegrableOn (fun t => B t * ‖u t‖^2) (Icc 0 L)) :
    (∫ t in Ioc 0 L, a t * ‖v t‖^2) ≤ ε * (∫ t in Ioc 0 L, A t * ‖z t‖^2) +
      (K+ε⁻¹) * ∫ t in Ioc 0 L, B t * ‖u t‖^2 := by
  let F := fun t => 2*(a t * ⟪v t,u t⟫)
  let G := fun t => 2*(da t * ⟪v t,u t⟫ + a t * (⟪v t,v t⟫ + ⟪z t,u t⟫))
  have hF : ContinuousOn F (Icc 0 L) := continuousOn_const.mul hc
  have hG (t) (ht : t ∈ Ioo 0 L) : HasDerivWithinAt F (G t) (Ioi t) t := by
    obtain ⟨hu,hv,ha⟩ := hd t ht
    exact ((ha.mul (hv.inner ℝ hu)).const_mul 2).hasDerivWithinAt
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hL hF hG
    (hi.sub ((hj.const_mul ε).add (hk.const_mul (K+ε⁻¹)))) (by
      intro t ht
      obtain ⟨hp,hA,hab,hm⟩ := hh t ht
      have hb : a t ^ 2 ≤ (ε*A t)*(ε⁻¹*B t) := by
        rw [mul_mul_mul_comm,mul_inv_cancel₀ hε.ne',one_mul]
        exact hab
      have h₂ := time_cross (mul_pos hε hA) hb (z t) (u t)
      have h₃ := time_cross hp hm (v t) (u t)
      simp only [G,real_inner_self_eq_norm_sq,Pi.sub_apply,Pi.add_apply]
      linarith only [h₂,h₃])
  have h₄ := (hj.mono_set Ioc_subset_Icc_self).const_mul ε
  have h₅ := (hk.mono_set Ioc_subset_Icc_self).const_mul (K+ε⁻¹)
  rw [intervalIntegral.integral_of_le hL,
    integral_sub' (hi.mono_set Ioc_subset_Icc_self) (h₄.add h₅),
    integral_add' h₄ h₅,integral_const_mul,integral_const_mul] at h
  simpa only [F,h₀,h₁,zero_mul,mul_zero,sub_zero,sub_nonpos] using h

end
end PDEControl.NS.ObserveTime
