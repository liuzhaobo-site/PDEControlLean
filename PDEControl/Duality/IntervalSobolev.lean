module
public import PDEControl.KdV.WeakDerivative
public import PDEControl.KdV.IntegralBounds

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set Filter PDEControl.KdV
variable {L M : ℝ} {u v : ℝ → ℝ}

/-- Distributional H¹ graph without boundary conditions. -/
def IntervalH1 (L : ℝ) (u v : ℝ → ℝ) :=
  MemLp u 2 (intervalMeasure L) ∧ MemLp v 2 (intervalMeasure L) ∧ HasIntervalWeakDeriv L u v

/-- Every Sobolev class has an absolutely continuous representative. -/
theorem interval_representative (hL : 0 < L) (h : IntervalH1 L u v) :
    ∃ z, u =ᵐ[intervalMeasure L] z ∧ RodAC L z v := by
  obtain ⟨c,hc⟩ := (weakDeriv_iff_primitive hL h.1 h.2.1).mp h.2.2
  exact ⟨_,hc,rod_primitive c ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr
    (h.2.1.integrable one_le_two))⟩

/-- Almost everywhere equality determines both traces of continuous representatives. -/
theorem interval_trace_unique (hL : 0 < L) (hu : ContinuousOn u (Icc 0 L))
    (hv : ContinuousOn v (Icc 0 L)) (he : u =ᵐ[intervalMeasure L] v) : EqOn u v (Icc 0 L) := by
  apply Measure.eqOn_Icc_of_ae_eq volume hL.ne _ hu hv
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact he

/-- On continuous representatives the distributional and absolutely continuous definitions agree. -/
theorem interval_h1_iff (hL : 0 < L) (hu : ContinuousOn u (Icc 0 L))
    (hv : MemLp v 2 (intervalMeasure L)) :
    IntervalH1 L u v ↔ RodAC L u v := by
  constructor
  · intro h
    obtain ⟨z,he,hz⟩ := interval_representative hL h
    exact rod_ac_congr hL.le hz (interval_trace_unique hL
      (by simpa [uIcc_of_le hL.le] using hz.1.continuousOn) hu he.symm)
  · intro h
    refine ⟨continuousOn_interval_memLp hu,hv,
      (weakDeriv_iff_primitive hL (continuousOn_interval_memLp hu) hv).mpr ⟨u 0,?_⟩⟩
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := L))] with t ht
    change u t = u 0 + ∫ s in (0:ℝ)..t, v s
    rw [rod_increment hL.le h (Ioo_subset_Icc_self ht)]
    ring

/-- Cauchy-Schwarz for a square integrable derivative on a subinterval. -/
theorem interval_integral_sq {a b : ℝ} (hab : a ≤ b) (hv : MemLp v 2 (volume.restrict (Ioc a b))) :
    (∫ t in a..b, v t)^2 ≤ (b-a)*(∫ t in a..b, v t^2) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hv.integrable one_le_two)
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    ((memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv)
  have hp (r : ℝ) : 0 ≤ (b-a)*(r*r)+(2*(∫ t in a..b, v t))*r+(∫ t in a..b, v t^2) := by
    calc
      0 ≤ ∫ t in a..b, (r+v t)^2 := intervalIntegral.integral_nonneg_of_forall hab (fun _ => sq_nonneg _)
      _ = ∫ t in a..b, (r*r+v t*(2*r))+v t^2 := intervalIntegral.integral_congr (fun _ _ => by ring)
      _ = _ := by
        have hk : IntervalIntegrable (fun t => v t*(2*r)) volume a b := hi.mul_const _
        rw [intervalIntegral.integral_add (intervalIntegrable_const.add hk) hj,
          intervalIntegral.integral_add intervalIntegrable_const hk,intervalIntegral.integral_const,
          intervalIntegral.integral_mul_const,smul_eq_mul]
        ring
  have e := discrim_le_zero hp
  unfold discrim at e
  nlinarith only [e]

end PDEControl.Duality
