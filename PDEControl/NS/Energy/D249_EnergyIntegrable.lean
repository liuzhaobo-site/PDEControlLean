/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D247_LowerSemicontinuity
public import PDEControl.NS.Energy.D248_IntervalMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory Filter
set_option autoImplicit false

/-- A relative LSC function on a measurable closed interval is measurable
    after extension by zero. No strong measurability of the original
    Hilbert-valued curve is used. -/
theorem d13_lsc_indicator_measurable
    {a b : ℝ} {f : ℝ → ℝ}
    (hlsc : LowerSemicontinuousOn f (Icc a b)) :
    Measurable ((Icc a b).indicator f) := by
  apply measurable_of_Ioi
  intro c
  obtain ⟨U, hU, heq⟩ :=
    lowerSemicontinuousOn_iff_preimage_Ioi.mp hlsc c
  have hlocal : MeasurableSet (Icc a b ∩ f ⁻¹' Ioi c) := by
    rw [heq]
    exact measurableSet_Icc.inter hU.measurableSet
  by_cases hc : c < 0
  · have hset : ((Icc a b).indicator f) ⁻¹' Ioi c =
        (Icc a b ∩ f ⁻¹' Ioi c) ∪ (Icc a b)ᶜ := by
      ext x
      by_cases hx : x ∈ Icc a b
      · simp [hx]
      · simp [hx, hc]
    rw [hset]
    exact hlocal.union measurableSet_Icc.compl
  · have hset : ((Icc a b).indicator f) ⁻¹' Ioi c =
        Icc a b ∩ f ⁻¹' Ioi c := by
      ext x
      by_cases hx : x ∈ Icc a b <;> simp [hx, hc]
    rw [hset]
    exact hlocal

theorem d13_lsc_aeStronglyMeasurable_Ioc
    {a b : ℝ} {f : ℝ → ℝ}
    (hlsc : LowerSemicontinuousOn f (Icc a b)) :
    AEStronglyMeasurable f (volume.restrict (Ioc a b)) := by
  have hm : AEStronglyMeasurable ((Icc a b).indicator f)
      (volume.restrict (Ioc a b)) :=
    (d13_lsc_indicator_measurable hlsc).aestronglyMeasurable
  apply hm.congr
  filter_upwards [d13_Ioc_ae_mem_Icc a b] with x hx
  exact indicator_of_mem hx f

theorem d13_distanceSq_integrable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b M : ℝ} (hab : a ≤ b) {u : ℝ → H}
    (hw : d13WeakContinuousOn u (Icc a b))
    (hM : ∀ x ∈ Icc a b, ‖u x‖ ≤ M) (w : H) :
    IntegrableOn (d13DistanceSq u w) (Ioc a b) volume := by
  have hmeas := d13_lsc_aeStronglyMeasurable_Ioc (d13_distanceSq_lsc hw w)
  have hconst := d13_Ioc_const_integrable hab ((M + ‖w‖) ^ 2)
  apply hconst.mono' hmeas
  filter_upwards [d13_Ioc_ae_mem_Icc a b] with x hx
  have hnorm : ‖u x - w‖ ≤ M + ‖w‖ :=
    (norm_sub_le _ _).trans (add_le_add_left (hM x hx) _)
  change ‖‖u x - w‖ ^ 2‖ ≤ (M + ‖w‖) ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

end PDEControl.NS.Energy
