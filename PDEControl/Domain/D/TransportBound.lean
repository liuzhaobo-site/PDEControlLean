/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.Motions
public import PDEControl.Domain.D.TwoNorm
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-! Restricting a moving composition to D has a uniform L² bound.
The input is measured in the ambient L² space, so the inverse images
are allowed to cross the wall. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set MeasureTheory Filter
variable {d : ℕ} {D : Set (Space d)} {G f g : Space d → Space d}

abbrev MatrixField (d : ℕ) := ℝ → Space d → Space d →L[ℝ] Space d
def transport (m : Motion D G) (A : MatrixField d) (f : Space d → Space d) (y : Space d) :=
  A m.t (m.e.symm y) (f (m.e.symm y))

theorem transport_apply (m : Motion D G) (A : MatrixField d) (f : Space d → Space d)
    (x : Space d) : transport m A f (m.e x) = A m.t x (f x) := by simp [transport]

theorem transport_sq (m : Motion D G) (hd : IsOpen D) (A : MatrixField d)
    (hb : ∀ x, m.e x ∈ D → ‖A m.t x‖ ≤ 2) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ y in D, ‖transport m A f y - transport m A g y‖^2) ≤
      8 * ∫ x, ‖f x - g x‖^2 := by
  let U := m.e ⁻¹' D
  have hu : MeasurableSet U := hd.measurableSet.preimage m.e.continuous.measurable
  have he : m.e '' U = D := m.e.surjective.image_preimage D
  have hj := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := m.e) (f' := differential G m.t) hu
    (fun x _ => (m.deriv x).hasFDerivWithinAt) m.e.injective.injOn
    (fun y => ‖transport m A f y - transport m A g y‖^2)
  rw [he] at hj
  rw [hj,← integral_const_mul]
  have hI : Integrable (fun x => 8 * ‖f x - g x‖^2) volume :=
    (l2_sq_int (hf.sub hg)).const_mul _
  refine le_trans ?_ (setIntegral_le_integral (s := U) hI
    (Eventually.of_forall fun _ => mul_nonneg (by norm_num) (sq_nonneg _)))
  apply integral_mono_of_nonneg _ hI.integrableOn
  · filter_upwards [ae_restrict_mem hu] with x hx
    simp only [transport_apply,← map_sub,smul_eq_mul,abs_of_pos (m.det_pos x)]
    have h := ((A m.t x).le_opNorm (f x - g x)).trans
      (mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _))
    have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
    calc
      _ ≤ 2 * (2 * ‖f x - g x‖)^2 :=
        mul_le_mul (m.bound x).2.1.le h1 (sq_nonneg _) (by norm_num)
      _ = _ := by ring
  · filter_upwards with x
    exact mul_nonneg (abs_nonneg _) (sq_nonneg _)

theorem transport_lipschitz (m : Motion D G) (hd : IsOpen D) (A : MatrixField d)
    (hb : ∀ x, m.e x ∈ D → ‖A m.t x‖ ≤ 2) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hf' : MemLp (transport m A f) 2 (volume.restrict D))
    (hg' : MemLp (transport m A g) 2 (volume.restrict D)) :
    dist (hf'.toLp _) (hg'.toLp _) ≤ 3 * dist (hf.toLp _) (hg.toLp _) := by
  have h := transport_sq m hd A hb hf hg
  rw [← l2_dist_sq hf' hg',← l2_dist_sq hf hg] at h
  have h0 : 0 ≤ dist (hf.toLp f) (hg.toLp g) := dist_nonneg
  nlinarith [sq_nonneg (dist (hf.toLp f) (hg.toLp g))]

end
end NoSlip.Push
