module
public import PDEControl.Duality.SineHeat
public import PDEControl.Duality.MomentMethod
public import PDEControl.Duality.Terminal

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set Real Filter Papers.arxiv_2008_02094
open scoped Topology RealInnerProductSpace
variable {T : ℝ}

/-- Mild heat trajectory for an additive source in physical space. -/
def heatPath (x : HeatState) (f : ℝ → HeatState) (t : ℝ) :=
  sineHeat t x + ∫ s in (0:ℝ)..t, sineHeat (t-s) (f s)

/-- Bochner integrability of the propagated forcing on every time interval. -/
theorem heat_source_integrable {f : ℝ → HeatState} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (t : ℝ) :
    IntervalIntegrable (fun s => sineHeat (t-s) (f s)) volume a b := by
  rw [intervalIntegrable_iff]
  exact integrable_action sineHeat sine_heat_joint sine_heat_bound hf.def'
    (continuous_const.sub continuous_id)

/-- Continuity up to both endpoints for the full heat trajectory. -/
theorem heat_path_continuous (ht : 0 ≤ T) (x : HeatState) {f : ℝ → HeatState}
    (hf : IntervalIntegrable f volume 0 T) : ContinuousOn (heatPath x f) (Icc 0 T) := by
  apply (sine_heat_continuous x).continuousOn.add
  let F := fun t s => sineHeat (t-s) (f s)
  have hc : Continuous (fun t => ∫ s in (0:ℝ)..T, F t s) := by
    refine intervalIntegral.continuous_of_dominated_interval
      (fun t => (heat_source_integrable hf t).def'.aestronglyMeasurable)
      (fun t => Eventually.of_forall fun s _ => sine_heat_bound _ _) hf.norm ?_
    exact Eventually.of_forall fun s _ =>
      (sine_heat_continuous (f s)).comp (continuous_id.sub continuous_const)
  have hp := intervalIntegral.continuousOn_primitive_interval' hf (Set.left_mem_uIcc)
  rw [uIcc_of_le ht] at hp
  apply (hc.continuousOn.sub (continuousOn_const (c := ∫ s in (0:ℝ)..T, f s) |>.sub hp)).congr
  intro t h
  have h₁ : IntervalIntegrable f volume 0 t := hf.mono_set
    (by rw [uIcc_of_le h.1,uIcc_of_le ht]; exact Icc_subset_Icc_right h.2)
  have h₂ : IntervalIntegrable f volume t T := hf.mono_set
    (by rw [uIcc_of_le h.2,uIcc_of_le ht]; exact Icc_subset_Icc_left h.1)
  have e : (∫ s in t..T, F t s) = ∫ s in t..T, f s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le h.2] at hs
    exact sine_heat_initial (sub_nonpos.mpr hs.1) _
  change (∫ s in (0:ℝ)..t, F t s) = (∫ s in (0:ℝ)..T, F t s) -
    ((∫ s in (0:ℝ)..T, f s) - ∫ s in (0:ℝ)..t, f s)
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,add_sub_cancel_left,← e]
  exact eq_sub_iff_add_eq.mpr (intervalIntegral.integral_add_adjacent_intervals
    (heat_source_integrable h₁ t) (heat_source_integrable h₂ t))

/-- The terminal state vanishes exactly when every exponential moment cancels. -/
theorem heat_null_iff_moments (ht : 0 ≤ T) (x : HeatState) {f : ℝ → HeatState}
    (hf : IntervalIntegrable f volume 0 T) :
    heatPath x f T = 0 ↔ ∀ n, (∫ s in Ioc 0 T,
      exp (heatRate n * s) * ⟪sineBasis n,f s⟫) = -⟪sineBasis n,x⟫ := by
  have he (n : ℕ) : ⟪sineBasis n,heatPath x f T⟫ = 0 ↔
      (∫ s in Ioc 0 T, exp (heatRate n * s) * ⟪sineBasis n,f s⟫) = -⟪sineBasis n,x⟫ := by
    have hi := heat_source_integrable hf T
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hi
    have e : (∫ s in Ioc 0 T, ⟪sineBasis n,sineHeat (T-s) (f s)⟫) =
        heatWeight T n * ∫ s in Ioc 0 T, exp (heatRate n * s) * ⟪sineBasis n,f s⟫ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := T))] with s hs
      rw [sine_heat_coeff,← mul_assoc,heatWeight,heatWeight,max_eq_left ht,
        max_eq_left (sub_nonneg.mpr hs.2),← exp_add]
      ring_nf
    rw [heatPath,inner_add_right,sine_heat_coeff,intervalIntegral.integral_of_le ht,
      ← integral_inner hi,e,← mul_add,mul_eq_zero,heatWeight,or_iff_right (exp_pos _).ne',add_comm,
      add_eq_zero_iff_eq_neg]
  constructor
  · intro h n
    exact (he n).mp (by rw [h,inner_zero_right])
  · intro h
    exact sine_ext fun n => by rw [inner_zero_right]; exact (he n).mpr (h n)

/-- L² null control for arbitrary initial data on (0,π) from an interior interval. -/
theorem interval_heat_null (ht : 0 < T) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ π) (x : HeatState) :
    ∃ f : ℝ → HeatState, MemLp f 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ t, ∀ᵐ z ∂volume.restrict (Ioo 0 π), z ∉ Ioo a b → f t z = 0) ∧
      ContinuousOn (heatPath x f) (Icc 0 T) ∧ heatPath x f 0 = x ∧ heatPath x f T = 0 := by
  let B := controlOp (Ioo a b) measurableSet_Ioo
  obtain ⟨δ,hδ,hv⟩ := interval_visibility ha hab hb
  obtain ⟨q,hq,hd,hs⟩ := heat_time_duals ht
  have hx (n : ℕ) : |-⟪sineBasis n,x⟫| ≤ ‖x‖ := by
    rw [abs_neg]
    simpa [sineBasis.orthonormal.norm_eq_one n] using abs_real_inner_le_norm (sineBasis n) x
  obtain ⟨u,hu⟩ := vector_moments (fun n t => exp (heatRate n*t)) q
    (fun n => B (sineBasis n)) _ (fun n => by fun_prop) hq hd hs hδ hv hx
  let f := fun t => B (u t)
  have hf : MemLp f 2 (volume.restrict (Ioc 0 T)) := B.comp_memLp u
  have hi : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (hf.integrable one_le_two)
  refine ⟨f,hf,?_,heat_path_continuous ht.le x hi,?_,(heat_null_iff_moments ht.le x hi).mpr ?_⟩
  · intro t
    filter_upwards [controlOp_ae_eq (Ioo a b) measurableSet_Ioo (u t)] with z hz
    intro h
    exact hz.trans (indicator_of_notMem h _)
  · simp [heatPath,sine_heat_initial le_rfl]
  · intro n
    have he (s : ℝ) : ⟪B (sineBasis n),u s⟫ = ⟪sineBasis n,f s⟫ := by
      rw [terminal_duality]
      unfold B f
      rw [controlOp_adjoint]
    simpa only [he] using hu n

/-- Internal null controllability from every nonempty open subregion of (0,π), at every positive time. -/
theorem interior_heat_null (ht : 0 < T) {ω : Set ℝ} (hω : IsOpen ω) (hne : ω.Nonempty)
    (hsub : ω ⊆ Ioo 0 π) (x : HeatState) :
    ∃ f : ℝ → HeatState, MemLp f 2 (volume.restrict (Ioc 0 T)) ∧
      (∀ t, ∀ᵐ z ∂volume.restrict (Ioo 0 π), z ∉ ω → f t z = 0) ∧
      ContinuousOn (heatPath x f) (Icc 0 T) ∧ heatPath x f 0 = x ∧ heatPath x f T = 0 := by
  obtain ⟨y,hy⟩ := hne
  obtain ⟨a,b,hyab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hω.mem_nhds hy)
  have ha := (hsub hy).1
  have hb := (hsub hy).2
  obtain ⟨f,hf,hl,hc,h0,hT⟩ := interval_heat_null ht (le_max_left 0 a)
    ((max_lt ha hyab.1).trans (lt_min hb hyab.2)) (min_le_left π b) x
  refine ⟨f,hf,fun t => ?_,hc,h0,hT⟩
  filter_upwards [hl t] with z hz
  exact fun h => hz fun h' => h (hs ⟨(le_max_right _ _).trans_lt h'.1,h'.2.trans_le (min_le_right _ _)⟩)

end PDEControl.Duality
