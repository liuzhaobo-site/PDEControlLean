/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module
public import PDEControl.Duality.Duhamel

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set Filter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] (R : ShiftFamily H) {T : ℝ}

/-- Applying a jointly continuous contraction to an integrable source preserves integrability. -/
theorem integrable_action {E : Type*} [NormedAddCommGroup E]
    (K : ℝ → E → E) (hK : Continuous (fun z : ℝ × E => K z.1 z.2))
    (hB : ∀ τ y, ‖K τ y‖ ≤ ‖y‖) {f : ℝ → E} {μ : Measure ℝ}
    (hf : Integrable f μ) {b : ℝ → ℝ} (hb : Continuous b) :
    Integrable (fun r => K (b r) (f r)) μ := by
  refine hf.norm.mono' ?_ (Eventually.of_forall fun r => hB (b r) (f r))
  exact hK.comp_aestronglyMeasurable (hb.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)

/-- The clamped propagator never increases the norm. -/
theorem ShiftFamily.extension_bound (hT : 0 ≤ T) (t : ℝ) (x : H) :
    ‖R.orbitExtension hT x t‖ ≤ ‖x‖ :=
  R.homogeneous_contraction (projIcc 0 T hT t).property.1 x

/-- Strong continuity and contractivity yield joint continuity in time and state. -/
theorem ShiftFamily.extension_joint (hT : 0 ≤ T) :
    Continuous (fun z : ℝ × H => R.orbitExtension hT z.2 z.1) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1 _ (R.orbitExtension_cont hT)
  intro t
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  let S := R.solutionOperator (projIcc 0 T hT t).property.1
  change ‖S x - S y‖ ≤ _
  rw [← map_sub]
  exact R.extension_bound hT t (x-y)

/-- Bochner integral of the propagated source between two times. -/
def ShiftFamily.response (hT : 0 ≤ T) (f : ℝ → H) (a t : ℝ) :=
  ∫ s in a..t, R.orbitExtension hT (f s) (t-s)

/-- Integrability of the Duhamel integrand for arbitrary interval integrable forcing. -/
theorem ShiftFamily.source_integrable (hT : 0 ≤ T) {f : ℝ → H} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (t : ℝ) :
    IntervalIntegrable (fun s => R.orbitExtension hT (f s) (t-s)) volume a b := by
  rw [intervalIntegrable_iff]
  exact integrable_action (fun τ x => R.orbitExtension hT x τ) (R.extension_joint hT)
    (R.extension_bound hT) hf.def' (continuous_const.sub continuous_id)

/-- L¹ forcing controls the endpoint with constant one. -/
theorem ShiftFamily.response_bound (hT : 0 ≤ T) {f : ℝ → H} {a t : ℝ}
    (hat : a ≤ t) (hf : IntervalIntegrable f volume a t) :
    ‖R.response hT f a t‖ ≤ ∫ s in a..t, ‖f s‖ := by
  apply (intervalIntegral.norm_integral_le_integral_norm hat).trans
  exact intervalIntegral.integral_mono_on hat (R.source_integrable hT hf t).norm hf.norm
    (fun s _ => R.extension_bound hT _ _)

/-- A Bochner source gives a continuous trajectory on the closed time interval. -/
theorem ShiftFamily.response_continuous (hT : 0 ≤ T) {f : ℝ → H}
    (hf : IntervalIntegrable f volume 0 T) :
    ContinuousOn (R.response hT f 0) (Icc 0 T) := by
  let F := fun t s => R.orbitExtension hT (f s) (t-s)
  have hc : Continuous (fun t => ∫ s in (0:ℝ)..T, F t s) := by
    refine intervalIntegral.continuous_of_dominated_interval
      (fun t => (R.source_integrable hT hf t).def'.aestronglyMeasurable)
      (fun t => Eventually.of_forall fun s _ => R.extension_bound hT _ _) hf.norm ?_
    exact Eventually.of_forall fun s _ =>
      (R.orbitExtension_cont hT (f s)).comp (continuous_id.sub continuous_const)
  have hp := intervalIntegral.continuousOn_primitive_interval' hf (Set.left_mem_uIcc)
  rw [uIcc_of_le hT] at hp
  apply (hc.continuousOn.sub (continuousOn_const (c := ∫ s in (0:ℝ)..T, f s) |>.sub hp)).congr
  intro t ht
  have h₁ : IntervalIntegrable f volume 0 t := hf.mono_set
    (by rw [uIcc_of_le ht.1,uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have h₂ : IntervalIntegrable f volume t T := hf.mono_set
    (by rw [uIcc_of_le ht.2,uIcc_of_le hT]; exact Icc_subset_Icc_left ht.1)
  have e : (∫ s in t..T, F t s) = ∫ s in t..T, f s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.2] at hs
    have hz : (projIcc 0 T hT (t-s) : ℝ) = 0 := by
      simp [projIcc, min_eq_right (sub_nonpos.mpr hs.1 |>.trans hT), max_eq_left (sub_nonpos.mpr hs.1)]
    change R.homogeneous _ (f s) = _
    rw [hz,R.homogeneous_zero]
  change (∫ s in (0:ℝ)..t, F t s) = (∫ s in (0:ℝ)..T, F t s) -
    ((∫ s in (0:ℝ)..T, f s) - ∫ s in (0:ℝ)..t, f s)
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,add_sub_cancel_left,← e]
  exact eq_sub_iff_add_eq.mpr (intervalIntegral.integral_add_adjacent_intervals
    (R.source_integrable hT h₁ t) (R.source_integrable hT h₂ t))

/-- Restart the Duhamel integral at an intermediate time. -/
theorem ShiftFamily.response_restart (hT : 0 ≤ T) {f : ℝ → H} {a b t : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (ht : t ≤ T)
    (hf : IntervalIntegrable f volume a t) :
    R.response hT f a t = R.homogeneous (t-b) (R.response hT f a b) + R.response hT f b t := by
  have h₁ : IntervalIntegrable f volume a b := hf.mono_set
    (by rw [uIcc_of_le hab,uIcc_of_le (hab.trans hbt)]; exact Icc_subset_Icc_right hbt)
  have h₂ : IntervalIntegrable f volume b t := hf.mono_set
    (by rw [uIcc_of_le hbt,uIcc_of_le (hab.trans hbt)]; exact Icc_subset_Icc_left hab)
  let S := R.solutionOperator (sub_nonneg.mpr hbt)
  change _ = S (R.response hT f a b) + _
  unfold response
  rw [← intervalIntegral.integral_add_adjacent_intervals (R.source_integrable hT h₁ t)
    (R.source_integrable hT h₂ t), ← S.intervalIntegral_comp_comm (R.source_integrable hT h₁ b)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hab] at hs
  dsimp only
  rw [R.orbitExtension_eq hT _ (show t-s ∈ Icc 0 T from ⟨by linarith [hs.2],by linarith [hs.1]⟩),
    R.orbitExtension_eq hT _ (show b-s ∈ Icc 0 T from ⟨by linarith [hs.2],by linarith [hs.1]⟩)]
  rw [show t-s = t-b+(b-s) by ring,R.homogeneous_add_time (sub_nonneg.mpr hbt) (sub_nonneg.mpr hs.2)]
  rfl

/-- Mild trajectory with initial state and Bochner integrable forcing. -/
def ShiftFamily.mild (hT : 0 ≤ T) (x : H) (f : ℝ → H) (t : ℝ) :=
  R.homogeneous t x + R.response hT f 0 t

/-- The mild trajectory attains the initial datum. -/
theorem ShiftFamily.mild_initial (hT : 0 ≤ T) (x : H) (f : ℝ → H) :
    R.mild hT x f 0 = x := by simp [mild, response, R.homogeneous_zero]

/-- Continuity up to both endpoints for L¹ data. -/
theorem ShiftFamily.mild_continuous (hT : 0 ≤ T) (x : H) {f : ℝ → H}
    (hf : IntervalIntegrable f volume 0 T) : ContinuousOn (R.mild hT x f) (Icc 0 T) :=
  (R.homogeneous_continuous hT x).add (R.response_continuous hT hf)

/-- Variation of constants on every subinterval of the horizon. -/
theorem ShiftFamily.mild_restart (hT : 0 ≤ T) (x : H) {f : ℝ → H}
    (hf : IntervalIntegrable f volume 0 T) {b t : ℝ} (hb : 0 ≤ b) (hbt : b ≤ t) (ht : t ≤ T) :
    R.mild hT x f t = R.homogeneous (t-b) (R.mild hT x f b) + R.response hT f b t := by
  have hi : IntervalIntegrable f volume 0 t := hf.mono_set
    (by rw [uIcc_of_le (hb.trans hbt),uIcc_of_le hT]; exact Icc_subset_Icc_right ht)
  unfold mild
  rw [R.response_restart hT le_rfl hb hbt ht hi,← add_assoc]
  have e := R.homogeneous_add_time (sub_nonneg.mpr hbt) hb x
  rw [sub_add_cancel] at e
  rw [e]
  exact congrArg (fun v => v + R.response hT f b t)
    ((R.solutionOperator (sub_nonneg.mpr hbt)).map_add _ _).symm

/-- Stability in the initial datum and in the L¹ norm of the forcing. -/
theorem ShiftFamily.mild_stability (hT : 0 ≤ T) (x y : H) {f g : ℝ → H}
    {t : ℝ} (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t)
    (hg : IntervalIntegrable g volume 0 t) :
    ‖R.mild hT x f t - R.mild hT y g t‖ ≤ ‖x-y‖ + ∫ s in (0:ℝ)..t, ‖f s-g s‖ := by
  have e : R.response hT f 0 t - R.response hT g 0 t = R.response hT (f-g) 0 t := by
    unfold response
    rw [← intervalIntegral.integral_sub (R.source_integrable hT hf t) (R.source_integrable hT hg t)]
    apply intervalIntegral.integral_congr
    intro s _
    exact ((R.solutionOperator (projIcc 0 T hT (t-s)).property.1).map_sub (f s) (g s)).symm
  unfold mild
  rw [add_sub_add_comm,e]
  apply (norm_add_le _ _).trans
  apply add_le_add _ (R.response_bound hT ht (hf.sub hg))
  change ‖R.solutionOperator ht x - R.solutionOperator ht y‖ ≤ _
  rw [← map_sub]
  exact R.homogeneous_contraction ht _

end PDEControl.Duality
