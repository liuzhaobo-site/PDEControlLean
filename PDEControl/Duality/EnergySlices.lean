/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module
public import PDEControl.Duality.IntervalProfiles
public import PDEControl.Duality.IntervalSobolev

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open PDEControl.KdV MeasureTheory Set
open scoped RealInnerProductSpace
abbrev MixedL2 (T L : ℝ) := Lp (IntervalL2 L) 2 (intervalMeasure T)
abbrev EnergyPair (L T : ℝ) := OnSegment T (IntervalL2 L) × MixedL2 T L

/-- Two closed linear constraints: integrate the spatial gradient to get the
state at almost every time, and impose a vanishing integral at the right end. -/
def energyConstraints {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) :
    EnergyPair L T →L[ℝ] MixedL2 T L × IntervalL2 T := by
  let first := ContinuousLinearMap.fst ℝ (OnSegment T (IntervalL2 L)) (MixedL2 T L)
  let grad := ContinuousLinearMap.snd ℝ (OnSegment T (IntervalL2 L)) (MixedL2 T L)
  exact (((profileToLp hT).comp first) - (((primitiveCLM hL).compLpL 2 (intervalMeasure T)).comp grad)).prod
    (((rightTraceCLM hL).compLpL 2 (intervalMeasure T)).comp grad)

abbrev EnergyBanach {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) := (energyConstraints hL hT).ker

instance energyComplete {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) :
    CompleteSpace (EnergyBanach hL hT) :=
  (energyConstraints hL hT).isClosed_ker.isComplete.completeSpace_coe

theorem energyPair_iff {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (a : EnergyPair L T) :
    a ∈ (energyConstraints hL hT).ker ↔
    ∀ᵐ t ∂intervalMeasure T, DirichletSlice L (flattenProfile hT a.1 t) (a.2 t) := by
  let μ := intervalMeasure T
  let p := (primitiveCLM hL).compLpL 2 μ a.2
  let q := (rightTraceCLM hL).compLpL 2 μ a.2
  have hp := (primitiveCLM hL).coeFn_compLpL (μ := μ) (p := 2) a.2
  have hq := (rightTraceCLM hL).coeFn_compLpL (μ := μ) (p := 2) a.2
  have hz := Lp.coeFn_zero ℝ 2 μ
  change (profileToLp hT a.1 - p, q) = (0,0) ↔ _
  rw [Prod.mk.injEq, sub_eq_zero]
  constructor
  · rintro ⟨hy, htr⟩
    have hrep := profileToLp_ae hT a.1
    rw [hy] at hrep
    change ⇑q =ᵐ[μ] _ at hq
    rw [htr] at hq
    filter_upwards [hrep, hp, hq, hz] with t h₁ h₂ h₃ h₄
    exact (dirichletSlice_iff hL _ _).mpr ⟨h₁.symm.trans h₂,h₃.symm.trans h₄⟩
  · intro ha
    constructor
    · apply Lp.ext
      filter_upwards [profileToLp_ae hT a.1, hp, ha] with t hy hp' hs
      exact hy.trans (((dirichletSlice_iff hL _ _).mp hs).1.trans hp'.symm)
    · apply Lp.ext
      filter_upwards [hq,hz,ha] with t hq' hz' hs
      exact hq'.trans (((dirichletSlice_iff hL _ _).mp hs).2.trans hz'.symm)

def evalEnergy {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (t : Icc (0:ℝ) T) :
    EnergyBanach hL hT →L[ℝ] IntervalL2 L :=
  ((ContinuousMap.evalCLM ℝ t).comp (ContinuousLinearMap.fst ℝ _ _)).comp
    (energyConstraints hL hT).ker.subtypeL

/-- The paper's sum norm in terms of its two nested L² components. -/
def energyPaperNorm {L T : ℝ} (hT : 0 ≤ T) (a : EnergyPair L T) :=
  ‖a.1‖ + Real.sqrt (‖profileToLp hT a.1‖^2 + ‖a.2‖^2)

theorem energy_norm_compare {L T : ℝ} (hT : 0 ≤ T) (a : EnergyPair L T) :
    ‖a‖ ≤ energyPaperNorm hT a ∧ energyPaperNorm hT a ≤
      (2 + ‖(profileToLp hT : OnSegment T (IntervalL2 L) →L[ℝ] MixedL2 T L)‖)*‖a‖ := by
  let P : OnSegment T (IntervalL2 L) →L[ℝ] MixedL2 T L := profileToLp hT
  let w := ‖P a.1‖
  let g := ‖a.2‖
  have hrad := Real.sq_sqrt (add_nonneg (sq_nonneg w) (sq_nonneg g))
  have hs := Real.sqrt_nonneg (w^2+g^2)
  have hw : 0 ≤ w := norm_nonneg _
  have hg : 0 ≤ g := norm_nonneg _
  have hmax₁ : ‖a.1‖ ≤ ‖a‖ := le_max_left _ _
  have hmax₂ : g ≤ ‖a‖ := le_max_right _ _
  change ‖a‖ ≤ ‖a.1‖ + Real.sqrt (w^2 + g^2) ∧
    ‖a.1‖ + Real.sqrt (w^2 + g^2) ≤ (2 + ‖P‖)*‖a‖
  constructor
  · apply max_le (by linarith) (by
      have hgle : g ≤ Real.sqrt (w^2+g^2) := by nlinarith [sq_nonneg w]
      linarith [norm_nonneg a.1])
  · have hsum : Real.sqrt (w^2+g^2) ≤ w+g := by nlinarith [mul_nonneg hw hg]
    have hw' : w ≤ ‖P‖*‖a‖ := (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hmax₁ (norm_nonneg _))
    linarith

theorem dirichletSlice_weak {L : ℝ} (hL : 0 < L) {u p : IntervalL2 L} (h : DirichletSlice L u p) :
    HasIntervalWeakDeriv L u p := by
  apply (weakDeriv_iff_primitive hL (Lp.memLp u) (Lp.memLp p)).mpr
  exact ⟨0,h.1.mono (fun x hx => by simpa only [weakPrimitive,zero_add] using hx)⟩

theorem interval_integral_congr_from_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {a b : ℝ → E} (ht : t ∈ Icc 0 T) (he : a =ᵐ[intervalMeasure T] b) :
    (∫ s in 0..t, a s) = ∫ s in 0..t, b s := by
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) he)

def energyCurve {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T} (u : EnergyBanach hL hT) :=
  flattenProfile hT u.val.1

def timeIntegratedGradient {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T} (v : EnergyBanach hL hT)
    (p₀ : IntervalL2 L) (t : ℝ) := p₀ + ∫ s in (0:ℝ)..t, v.val.2 s

theorem timeIntegratedGradient_cont {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T}
    (v : EnergyBanach hL hT) (p₀ : IntervalL2 L) :
    ContinuousOn (timeIntegratedGradient v p₀) (Icc 0 T) := by
  have hi : IntervalIntegrable (⇑v.val.2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
    exact (Lp.memLp _).integrable (by norm_num)
  have c := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hT] at c
  exact continuousOn_const.add c

theorem energyCurve_continuous {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T} (u : EnergyBanach hL hT) :
    Continuous (energyCurve u) := u.val.1.continuous.comp continuous_projIcc

theorem energy_time_slice {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (u v : EnergyBanach hL.le hT) (p₀ : IntervalL2 L)
    (h0 : DirichletSlice L (energyCurve u 0) p₀)
    (du : ∀ t ∈ Icc 0 T, HasDerivWithinAt (energyCurve u) (energyCurve v t) (Icc 0 T) t) :
    (∀ t ∈ Icc 0 T, DirichletSlice L (energyCurve u t) (timeIntegratedGradient v p₀ t)) ∧
      (⇑u.val.2 =ᵐ[intervalMeasure T] timeIntegratedGradient v p₀) := by
  let g := fun s : ℝ => v.val.2 s
  have hi : IntervalIntegrable g volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT]
    exact (Lp.memLp _).integrable (by norm_num)
  have hE := (energyPair_iff hL.le hT v.val).mp v.property
  have e1 : energyCurve v =ᵐ[intervalMeasure T] fun s => primitiveCLM hL.le (g s) :=
    hE.mono (fun _ hs => ((dirichletSlice_iff hL.le _ _).mp hs).1)
  have e2 : (fun s => rightTraceCLM hL.le (g s)) =ᵐ[intervalMeasure T] fun _ => 0 :=
    hE.mono (fun _ hs => ((dirichletSlice_iff hL.le _ _).mp hs).2)
  obtain ⟨h₀,h₁⟩ := (dirichletSlice_iff hL.le _ _).mp h0
  have hit {t : ℝ} (ht : t ∈ Icc 0 T) : IntervalIntegrable g volume 0 t := hi.mono_set
    (by rw [uIcc_of_le ht.1,uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
  have hs (t : ℝ) (ht : t ∈ Icc 0 T) : DirichletSlice L (energyCurve u t) (timeIntegratedGradient v p₀ t) := by
    apply (dirichletSlice_iff hL.le _ _).mpr
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := energyCurve u) ht.1
      (energyCurve_continuous u).continuousOn (fun s h => (du s ⟨h.1.le,h.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds h.1 (h.2.trans_le ht.2))) ((energyCurve_continuous v).intervalIntegrable _ _)
    constructor
    · change _ = primitiveCLM hL.le (p₀ + ∫ s in 0..t, g s)
      rw [map_add,← (primitiveCLM hL.le).intervalIntegral_comp_comm (hit ht),
        ← interval_integral_congr_from_ae ht e1,hI,← h₀]
      abel
    · change rightTraceCLM hL.le (p₀ + ∫ s in 0..t, g s) = _
      rw [map_add,h₁,zero_add,← (rightTraceCLM hL.le).intervalIntegral_comp_comm (hit ht),
        interval_integral_congr_from_ae ht e2]
      simp
  refine ⟨hs,?_⟩
  filter_upwards [(energyPair_iff hL.le hT u.val).mp u.property,
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with t hu ht
  exact Lp.ext (weakDeriv_unique (Lp.memLp _) (Lp.memLp _) (dirichletSlice_weak hL hu) (dirichletSlice_weak hL (hs t (Ioo_subset_Icc_self ht))))

theorem integratedGradient_derivative {L T : ℝ} {hL : 0 ≤ L} {hT : 0 ≤ T}
    (v : EnergyBanach hL hT) (p₀ : IntervalL2 L) (p : ℝ → IntervalL2 L)
    (cp : ContinuousOn p (Icc 0 T)) (ep : ⇑v.val.2 =ᵐ[intervalMeasure T] p) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (timeIntegratedGradient v p₀) (p t) (Icc 0 T) t := by
  let e := fun t : ℝ => p (projIcc 0 T hT t)
  have ce : Continuous e := (continuousOn_iff_continuous_domRestrict.mp cp).comp
    (show Continuous (projIcc 0 T hT) from continuous_projIcc)
  have ee (t : ℝ) (ht : t ∈ Icc 0 T) : e t = p t := by simp [e,projIcc_of_mem hT ht]
  have ae : ⇑v.val.2 =ᵐ[intervalMeasure T] e :=
    ep.trans ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono (fun t ht => (ee t (Ioo_subset_Icc_self ht)).symm))
  intro t ht
  have d := intervalIntegral.integral_hasDerivAt_right (ce.intervalIntegrable 0 t)
    ce.stronglyMeasurable.stronglyMeasurableAtFilter ce.continuousAt
  rw [← ee t ht]
  apply ((d.const_add p₀).hasDerivWithinAt).congr_of_mem _ ht
  exact fun s hs => congrArg (p₀ + ·) (interval_integral_congr_from_ae hs ae)

theorem energy_slice_h1 {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (u : EnergyBanach hL.le hT) :
    ∀ᵐ t ∂intervalMeasure T, IntervalH1 L (energyCurve u t) (u.val.2 t) := by
  filter_upwards [(energyPair_iff hL.le hT u.val).mp u.property] with t ht
  exact ⟨Lp.memLp _, Lp.memLp _, dirichletSlice_weak hL ht⟩

end PDEControl.Duality
