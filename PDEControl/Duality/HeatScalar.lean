module
public import PDEControl.Duality.InteriorHeat
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set Real Papers.arxiv_2008_02094
open scoped RealInnerProductSpace
variable {T : ℝ} {u d v : ℝ → ℝ}

/-- Scalar absolute continuity and a specified almost everywhere derivative. -/
def RodAC (T : ℝ) (u d : ℝ → ℝ) :=
  AbsolutelyContinuousOnInterval u 0 T ∧
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt u (d t) t

/-- The closed interval values determine the scalar evolution. -/
theorem rod_ac_congr (ht : 0 ≤ T) (h : RodAC T u d) (he : EqOn u v (Icc 0 T)) :
    RodAC T v d := by
  refine ⟨h.1.congr (by rwa [uIcc_of_le ht]),?_⟩
  filter_upwards [h.2,ae_restrict_mem measurableSet_Ioo] with t hd hmem
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hmem)
    fun s hs => (he (Ioo_subset_Icc_self hs)).symm)

/-- Scalar integrated balance and its almost everywhere differential form. -/
theorem rod_primitive (a : ℝ) (hd : IntervalIntegrable d volume 0 T) :
    RodAC T (fun t => a + ∫ s in (0:ℝ)..t, d s) d := by
  have hc : AbsolutelyContinuousOnInterval (fun _ => a) 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  refine ⟨hc.add (hd.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc),?_⟩
  filter_upwards [ae_restrict_of_ae hd.ae_hasDerivAt_integral,ae_restrict_mem measurableSet_Ioo]
    with t h ht
  exact (h (Icc_subset_uIcc (Ioo_subset_Icc_self ht)) 0 left_mem_uIcc).const_add a

/-- Recover every increment by integrating the prescribed derivative. -/
theorem rod_increment (ht : 0 ≤ T) (h : RodAC T u d) {t : ℝ} (hm : t ∈ Icc 0 T) :
    (∫ s in (0:ℝ)..t, d s) = u t - u 0 := by
  have hac := h.1.mono (c := 0) (d := t) (by
    rw [uIcc_of_le ht,uIcc_of_le hm.1]; exact Icc_subset_Icc_right hm.2)
  rw [← hac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hm.1,← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hm.2) h.2]
    with s hs
  exact hs.deriv.symm

/-- Variation of constants for a single heat mode, in both directions. -/
theorem rod_mode_iff (ht : 0 ≤ T) (r a : ℝ) (hd : IntervalIntegrable d volume 0 T) :
    (u 0 = a ∧ RodAC T u (fun s => d s - r*u s)) ↔
    ∀ t ∈ Icc 0 T, u t = exp (-r*t) * (a + ∫ s in (0:ℝ)..t, exp (r*s)*d s) := by
  let w := fun t : ℝ => exp (r*t)
  have ac (b : ℝ) : AbsolutelyContinuousOnInterval (fun t => exp (b*t)) 0 T :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have diff (b t : ℝ) : HasDerivAt (fun s => exp (b*s)) (exp (b*t)*b) t := by
    simpa using ((hasDerivAt_id' t).const_mul b).exp
  constructor
  · rintro ⟨h0,h⟩ t hm
    have e : RodAC T (fun t => w t*u t) (fun t => exp (r*t)*d t) := by
      refine ⟨(ac r).mul h.1,?_⟩
      filter_upwards [h.2] with s hs
      convert (diff r s).mul hs using 1
      ring
    have he := rod_increment ht e hm
    simp only [w,h0,mul_zero,exp_zero,one_mul] at he
    rw [he,neg_mul,exp_neg]
    field_simp
    ring
  · intro h
    refine ⟨by simpa using h 0 ⟨le_rfl,ht⟩,?_⟩
    have hi : IntervalIntegrable (fun t => exp (r*t)*d t) volume 0 T :=
      hd.continuousOn_mul (by fun_prop)
    have hp := rod_primitive a hi
    apply rod_ac_congr ht (u := fun t => exp (-r*t)*(a + ∫ s in (0:ℝ)..t, exp (r*s)*d s))
      _ (fun t hm => (h t hm).symm)
    refine ⟨(ac (-r)).mul hp.1,?_⟩
    filter_upwards [hp.2,ae_restrict_mem measurableSet_Ioo] with t hd' hm
    convert (diff (-r) t).mul hd' using 1
    rw [h t (Ioo_subset_Icc_self hm),neg_mul,exp_neg]
    field_simp
    ring

/-- Scalar dissipation estimate for one forced mode. -/
theorem rod_dissipation (ht : 0 ≤ T) {r : ℝ} (hr : 1 ≤ r)
    (h : RodAC T u (fun s => d s - r*u s))
    (hd : IntegrableOn (fun s => d s ^ 2) (Ioc 0 T)) :
    (∫ s in Ioc 0 T, r * u s ^ 2) ≤ u 0 ^ 2 + ∫ s in Ioc 0 T, d s ^ 2 := by
  have hc : ContinuousOn u (Icc 0 T) := by simpa [uIcc_of_le ht] using h.1.continuousOn
  have hu : IntegrableOn (fun s => r * u s ^ 2) (Ioc 0 T) :=
    ((hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
  have ha := h.1.mul h.1
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp ha.intervalIntegrable_deriv
  have e := ha.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht] at e
  have he : (∫ s in Ioc 0 T, deriv (u * u) s + r*u s^2) ≤
      ∫ s in Ioc 0 T, d s^2 := by
    apply integral_mono_ae (hi.add hu) hd
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [h.2] with t ht'
    simp only [Pi.add_apply]
    rw [(ht'.mul ht').deriv]
    nlinarith [sq_nonneg (d t-u t),mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (u t))]
  rw [integral_add hi hu,e] at he
  simp only [Pi.mul_apply] at he
  nlinarith [sq_nonneg (u T)]

end PDEControl.Duality
