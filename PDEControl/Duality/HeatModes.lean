/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module
public import PDEControl.Duality.HeatSpace
public import PDEControl.Duality.HeatScalar

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set Real Filter Papers.arxiv_2008_02094 PDEControl.NS.Cutoff
open scoped Topology RealInnerProductSpace
variable {T : ℝ} {x : HeatState} {y f g : ℝ → HeatState}

/-- Integrable source projected onto a mode. -/
theorem rod_source (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) (v : HeatState) :
    IntegrableOn (fun s => ⟪v,f s⟫) (Ioc 0 T) :=
  (hf.integrable one_le_two).const_inner v

/-- Scalar variation of constants for the Bochner trajectory. -/
theorem rod_path (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) (x : HeatState)
    (n : ℕ) {t : ℝ} (hm : t ∈ Icc 0 T) :
    ⟪sineBasis n,heatPath x f t⟫ = exp (-heatRate n*t) *
      (⟪sineBasis n,x⟫ + ∫ s in (0:ℝ)..t, exp (heatRate n*s)*⟪sineBasis n,f s⟫) := by
  have hi := heat_source_integrable ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm.1).mpr
    (show IntegrableOn f (Ioc 0 t) from (show IntegrableOn f (Ioc 0 T) volume from
      hf.integrable one_le_two).mono_set (Ioc_subset_Ioc_right hm.2))) t
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm.1] at hi
  rw [heatPath,inner_add_right,sine_heat_coeff,intervalIntegral.integral_of_le hm.1,
    intervalIntegral.integral_of_le hm.1,← integral_inner hi,heatWeight,max_eq_left hm.1,
    mul_add,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t))] with s hs
  rw [sine_heat_coeff,← mul_assoc,heatWeight,max_eq_left (sub_nonneg.mpr hs.2),← exp_add]
  ring_nf

/-- Sine mode equations with no extra regularity assumed on the trajectory. -/
theorem rod_modes (ht : 0 ≤ T) (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    EqOn y (heatPath x f) (Icc 0 T) ↔ y 0 = x ∧ ∀ n,
      RodAC T (fun t => ⟪sineBasis n,y t⟫)
        (fun s => ⟪sineBasis n,f s⟫ - heatRate n * ⟪sineBasis n,y s⟫) := by
  have e (n : ℕ) := rod_mode_iff (u := fun t => ⟪sineBasis n,y t⟫) ht (heatRate n)
    ⟪sineBasis n,x⟫ ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
      (rod_source hf (sineBasis n)))
  constructor
  · intro h
    refine ⟨by rw [h (left_mem_Icc.mpr ht),heatPath,sine_heat_initial le_rfl]; simp,
      fun n => ((e n).mpr ?_).2⟩
    intro t hm
    rw [h hm,rod_path hf x n hm]
  · rintro ⟨h,h'⟩ t hm
    apply sine_ext
    intro n
    rw [rod_path hf x n hm]
    exact (e n).mp ⟨by rw [h],h' n⟩ t hm

end PDEControl.Duality
