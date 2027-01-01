module
public import PDEControl.Duality.IntervalTrace
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set PDEControl.KdV
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
variable {L : ℝ} {u v : X → ℝ → ℝ}

/-- Integrate the squared section norms over an arbitrary sigma-finite base. -/
theorem cylinder_mass (hu : MemLp (Function.uncurry u) 2 (μ.prod (intervalMeasure L))) :
    Integrable (fun x => intervalMass L (u x)) μ ∧
    (∫ x, intervalMass L (u x) ∂μ) = ∫ z, (u z.1 z.2)^2 ∂μ.prod (intervalMeasure L) := by
  have hi := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mp hu
  unfold intervalMass
  rw [← restrict_Ioo_eq_restrict_Ioc]
  exact ⟨hi.integral_prod_left,(integral_prod _ hi).symm⟩

/-- Uniform L² slice and face estimate on a cylinder for continuous vertical Sobolev representatives. -/
theorem cylinder_trace (hL : 0 < L) (hu : MemLp (Function.uncurry u) 2 (μ.prod (intervalMeasure L)))
    (hv : MemLp (Function.uncurry v) 2 (μ.prod (intervalMeasure L)))
    (h : ∀ᵐ x ∂μ, ContinuousOn (u x) (Icc 0 L) ∧ IntervalH1 L (u x) (v x))
    {t : ℝ} (ht : t ∈ Icc 0 L) (hm : AEStronglyMeasurable (fun x => u x t) μ) :
    MemLp (fun x => u x t) 2 μ ∧
    (∫ x, u x t ^ 2 ∂μ) ≤ 2 * ((∫ z, (u z.1 z.2)^2 ∂μ.prod (intervalMeasure L)) / L +
      L * ∫ z, (v z.1 z.2)^2 ∂μ.prod (intervalMeasure L)) := by
  obtain ⟨hi,ei⟩ := cylinder_mass hu
  obtain ⟨hj,ej⟩ := cylinder_mass hv
  have hb := ((hi.div_const L).add (hj.const_mul L)).const_mul (2:ℝ)
  have he := h.mono (fun x hx => interval_trace hL hx.1 hx.2 ht)
  have hk : Integrable (fun x => u x t ^ 2) μ := by
    apply hb.mono' (hm.pow 2)
    filter_upwards [he] with x hx
    simpa only [Pi.pow_apply,Pi.add_apply,Real.norm_eq_abs,abs_pow,sq_abs] using hx
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hk,?_⟩
  have e := integral_mono_ae hk hb he
  simp only [Pi.add_apply] at e
  rw [integral_const_mul,integral_add (hi.div_const L) (hj.const_mul L),
    integral_div,integral_const_mul,ei,ej] at e
  exact e

omit [SigmaFinite μ] in
/-- Equality of classes on the product determines the traces even on the end faces. -/
theorem cylinder_trace_unique (hL : 0 < L)
    (hu : ∀ᵐ x ∂μ, ContinuousOn (u x) (Icc 0 L))
    (hv : ∀ᵐ x ∂μ, ContinuousOn (v x) (Icc 0 L))
    (he : Function.uncurry u =ᵐ[μ.prod (intervalMeasure L)] Function.uncurry v) :
    ∀ᵐ x ∂μ, EqOn (u x) (v x) (Icc 0 L) := by
  filter_upwards [hu,hv,Measure.ae_ae_of_ae_prod he] with x a b e
  exact interval_trace_unique hL a b e

end PDEControl.Duality
