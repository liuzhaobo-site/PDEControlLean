/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module
public import PDEControl.KdV.SobolevDomain
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open PDEControl.KdV MeasureTheory Set
open scoped RealInnerProductSpace
theorem nested_interval_measure {T S : ℝ} (h : T ≤ S) :
    (intervalMeasure S).restrict (Ioo 0 T) = intervalMeasure T := by
  rw [intervalMeasure, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo le_rfl h)]

theorem zeroExtend_mem {T S : ℝ} (h : T ≤ S) (u : IntervalL2 T) :
    MemLp ((Ioo 0 T).indicator (⇑u)) 2 (intervalMeasure S) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet, nested_interval_measure h]
  exact Lp.memLp u

noncomputable def zeroExtend {T S : ℝ} (h : T ≤ S) (u : IntervalL2 T) : IntervalL2 S :=
  (zeroExtend_mem h u).toLp

theorem norm_zeroExtend {T S : ℝ} (h : T ≤ S) (u : IntervalL2 T) :
    ‖zeroExtend h u‖ = ‖u‖ := by
  rw [zeroExtend, Lp.norm_toLp, Lp.norm_def,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
    nested_interval_measure h]

theorem zeroExtend_agrees {T S : ℝ} (h : T ≤ S) (u : IntervalL2 T) :
    ⇑(zeroExtend h u) =ᵐ[intervalMeasure T] u := by
  have he := (zeroExtend_mem h u).coeFn_toLp
  have he' := he.filter_mono (ae_mono (Measure.restrict_mono_set _ (Ioo_subset_Ioo le_rfl h)))
  filter_upwards [he', ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hmem
  simpa [zeroExtend, Set.indicator_of_mem hmem] using ht

def DirichletSlice (L : ℝ) (value grad : IntervalL2 L) : Prop :=
  (∀ᵐ x ∂intervalMeasure L, value x = ∫ s in (0:ℝ)..x, grad s) ∧
  (∫ s in (0:ℝ)..L, grad s) = 0

theorem primitive_l2_bound {L x : ℝ} (hx : x ∈ Icc 0 L) (v : IntervalL2 L) :
    |∫ s in (0:ℝ)..x, v s| ≤ Real.sqrt L * ‖v‖ := by
  let A := Ioo (0:ℝ) x
  have hs : A ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl hx.2
  have hμ : (intervalMeasure L) A = volume A := by
    rw [intervalMeasure, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hs]
  have hf : (intervalMeasure L) A ≠ ⊤ := by rw [hμ]; exact measure_Ioo_lt_top.ne
  let e := indicatorConstLp 2 (μ := intervalMeasure L) (s := A) measurableSet_Ioo hf (1:ℝ)
  have hn : ‖e‖ = Real.sqrt x := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Measure.real, hμ, A, Real.volume_Ioo, hx.1, Real.sqrt_eq_rpow]
  have he := L2.inner_indicatorConstLp_eq_setIntegral_inner ℝ v (s := A) measurableSet_Ioo (1:ℝ) hf
  have hI : (intervalMeasure L).restrict A = volume.restrict A := by
    rw [intervalMeasure, Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hs]
  have hv : ⟪e, v⟫ = ∫ s in (0:ℝ)..x, v s := by
    rw [intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
    simpa [hI, Real.inner_apply] using he
  rw [← hv]
  exact (abs_real_inner_le_norm e v).trans (by rw [hn]; gcongr; exact hx.2)

theorem dirichlet_linf_bound {L : ℝ} {y g : IntervalL2 L} (hy : DirichletSlice L y g) :
    ∀ᵐ x ∂intervalMeasure L, |y x| ≤ Real.sqrt L * ‖g‖ := by
  filter_upwards [hy.1, ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
  rw [hx]
  exact primitive_l2_bound ⟨hi.1.le, hi.2.le⟩ g

section
abbrev OnSegment (L : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc (0:ℝ) L, E)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def flattenProfile {L : ℝ} (h : 0 ≤ L) (f : OnSegment L E) (x : ℝ) := f (projIcc 0 L h x)

omit [NormedSpace ℝ E] in
theorem segmentProfile_memLp {L : ℝ} (h : 0 ≤ L) (f : OnSegment L E) :
    MemLp (flattenProfile h f) 2 (intervalMeasure L) :=
  MemLp.of_bound (f.continuous.comp continuous_projIcc).aestronglyMeasurable ‖f‖
    (.of_forall fun x => f.norm_coe_le_norm (projIcc 0 L h x))

/-- Embed a continuous profile with its uniform norm in interval L². -/
def profileToLp {L : ℝ} (h : 0 ≤ L) : OnSegment L E →L[ℝ] Lp E 2 (intervalMeasure L) := by
  let A : OnSegment L E →ₗ[ℝ] Lp E 2 (intervalMeasure L) :=
    { toFun := fun f => (segmentProfile_memLp h f).toLp
      map_add' := fun f g => (segmentProfile_memLp h f).toLp_add (segmentProfile_memLp h g)
      map_smul' := fun c f => (segmentProfile_memLp h f).toLp_const_smul c }
  apply A.mkContinuous ‖Lp.const 2 (intervalMeasure L) (1:ℝ)‖
  intro f
  let v := Lp.const 2 (intervalMeasure L) (1:ℝ)
  calc
    ‖A f‖ ≤ ‖‖f‖ • v‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [(segmentProfile_memLp h f).coeFn_toLp, Lp.coeFn_smul ‖f‖ v,
        Lp.coeFn_const 2 (intervalMeasure L) (1:ℝ)] with x hx hs hv
      change ‖((segmentProfile_memLp h f).toLp : Lp E 2 (intervalMeasure L)) x‖ ≤ _
      change v x = 1 at hv
      rw [hx, hs]
      simpa only [flattenProfile, Pi.smul_apply, hv, smul_eq_mul, mul_one, norm_norm] using
        f.norm_coe_le_norm (projIcc 0 L h x)
    _ = _ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg f), mul_comm]

def integralAt {L : ℝ} (x : Icc (0:ℝ) L) : IntervalL2 L →L[ℝ] ℝ :=
  innerSL ℝ (indicatorConstLp 2 (μ := intervalMeasure L) (s := Ioo 0 x.val)
    measurableSet_Ioo (measure_ne_top _ _) (1:ℝ))

theorem integralAt_eq {L : ℝ} (x : Icc (0:ℝ) L) (g : IntervalL2 L) :
    integralAt x g = ∫ t in (0:ℝ)..(x:ℝ), g t := by
  rw [integralAt, innerSL_apply_apply, L2.inner_indicatorConstLp_eq_setIntegral_inner,
    intervalIntegral.integral_of_le x.2.1, integral_Ioc_eq_integral_Ioo]
  have hμ : (intervalMeasure L).restrict (Ioo 0 x.val) = volume.restrict (Ioo 0 x.val) := by
    rw [intervalMeasure, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo le_rfl x.2.2)]
  simp [hμ]

def primitiveProfileCLM {L : ℝ} (h : 0 ≤ L) : IntervalL2 L →L[ℝ] OnSegment L ℝ := by
  let A : IntervalL2 L →ₗ[ℝ] OnSegment L ℝ :=
    { toFun := fun g => ⟨fun x => integralAt x g, by
        simp only [integralAt_eq]
        have hi : IntervalIntegrable (⇑g) volume 0 L := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h]
          exact (Lp.memLp g).integrable (by norm_num)
        exact (continuousOn_iff_continuous_domRestrict.mp (uIcc_of_le h ▸
          intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc))⟩
      map_add' := by intro f g; ext x; exact (integralAt x).map_add f g
      map_smul' := by intro c f; ext x; exact (integralAt x).map_smul c f }
  apply A.mkContinuous (Real.sqrt L)
  intro g
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro x
  change |integralAt x g| ≤ _
  rw [integralAt_eq]
  exact primitive_l2_bound x.2 g

def primitiveCLM {L : ℝ} (h : 0 ≤ L) : IntervalL2 L →L[ℝ] IntervalL2 L :=
  (profileToLp h).comp (primitiveProfileCLM h)

def rightTraceCLM {L : ℝ} (h : 0 ≤ L) : IntervalL2 L →L[ℝ] ℝ :=
  integralAt ⟨L,h,le_rfl⟩

theorem profileToLp_ae {b : ℝ} (h : 0 ≤ b) (f : OnSegment b E) :
    ⇑(profileToLp h f) =ᵐ[intervalMeasure b] flattenProfile h f :=
  (segmentProfile_memLp h f).coeFn_toLp

theorem primitiveCLM_ae {L : ℝ} (h : 0 ≤ L) (g : IntervalL2 L) :
    ⇑(primitiveCLM h g) =ᵐ[intervalMeasure L] fun x => ∫ t in (0:ℝ)..x, g t := by
  filter_upwards [profileToLp_ae h (primitiveProfileCLM h g),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
  change (profileToLp h (primitiveProfileCLM h g)) x = _
  rw [hx]
  change integralAt (projIcc 0 L h x) g = _
  rw [integralAt_eq, projIcc_of_mem h ⟨hi.1.le, hi.2.le⟩]

theorem dirichletSlice_iff {L : ℝ} (h : 0 ≤ L) (y g : IntervalL2 L) :
    DirichletSlice L y g ↔ y = primitiveCLM h g ∧ rightTraceCLM h g = 0 := by
  rw [DirichletSlice]
  have htr : rightTraceCLM h g = ∫ t in (0:ℝ)..L, g t := integralAt_eq ⟨L,h,le_rfl⟩ g
  rw [htr]
  constructor
  · rintro ⟨hy,hr⟩
    refine ⟨Lp.ext ?_, hr⟩
    filter_upwards [hy, primitiveCLM_ae h g] with x hx hz
    exact hx.trans hz.symm
  · rintro ⟨rfl,hr⟩
    exact ⟨primitiveCLM_ae h g,hr⟩
end

/-- Recover the continuous representative from a function and its weak
derivative. Subtract the mean of the primitive and restore the given mean. -/
def sobolevProfile {L : ℝ} (hL : 0 ≤ L) : (IntervalL2 L × IntervalL2 L) →L[ℝ] OnSegment L ℝ :=
  let a := ContinuousLinearMap.fst ℝ (IntervalL2 L) (IntervalL2 L)
  let b := ContinuousLinearMap.snd ℝ (IntervalL2 L) (IntervalL2 L)
  let mean := (1/L) • (rightTraceCLM hL).comp (a - (primitiveCLM hL).comp b)
  mean.smulRight (1 : OnSegment L ℝ) + (primitiveProfileCLM hL).comp b

private theorem trace_const {L : ℝ} (hL : 0 ≤ L) (c : ℝ) :
    rightTraceCLM hL (Lp.const 2 (intervalMeasure L) c) = L*c := by
  rw [rightTraceCLM,integralAt_eq,intervalIntegral.integral_of_le hL,integral_Ioc_eq_integral_Ioo]
  change (∫ x, Lp.const 2 (intervalMeasure L) c x ∂intervalMeasure L) = _
  rw [MeasureTheory.integral_congr_ae (Lp.coeFn_const 2 (intervalMeasure L) c)]
  simp [intervalMeasure,hL]

theorem sobolevProfile_ae {L : ℝ} (hL : 0 < L) (a b : IntervalL2 L)
    (hw : HasIntervalWeakDeriv L a b) :
    ⇑a =ᵐ[intervalMeasure L] flattenProfile hL.le (sobolevProfile hL.le (a,b)) := by
  obtain ⟨c,hc⟩ := (weakDeriv_iff_primitive hL (Lp.memLp a) (Lp.memLp b)).mp hw
  have heq : a - primitiveCLM hL.le b = Lp.const 2 (intervalMeasure L) c := by
    apply Lp.ext
    filter_upwards [hc,primitiveCLM_ae hL.le b,Lp.coeFn_sub a (primitiveCLM hL.le b),
      Lp.coeFn_const 2 (intervalMeasure L) c] with x ha hb hd hk
    rw [hd,hk]
    change a x - (primitiveCLM _ b) x = c
    rw [hb,ha,weakPrimitive]
    ring
  filter_upwards [hc,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x ha hx
  rw [ha]
  change _ = ((1/L)*(rightTraceCLM hL.le (a-primitiveCLM hL.le b))) * 1 +
    integralAt (projIcc 0 L hL.le x) b
  rw [heq,trace_const hL.le,integralAt_eq,projIcc_of_mem hL.le (Ioo_subset_Icc_self hx)]
  simp [weakPrimitive,hL.ne']

theorem sobolevProfile_joint {L T : ℝ} (hL : 0 ≤ L) (a b : ℝ → IntervalL2 L)
    (ha : ContinuousOn a (Icc 0 T)) (hb : ContinuousOn b (Icc 0 T)) :
    ContinuousOn (fun p : ℝ×ℝ => flattenProfile hL (sobolevProfile hL (a p.1,b p.1)) p.2)
      (Icc 0 T ×ˢ Icc 0 L) := by
  have h := (sobolevProfile hL).continuous.comp_continuousOn (ha.prodMk hb)
  have hp : Continuous (projIcc 0 L hL) := continuous_projIcc
  exact continuous_eval.comp_continuousOn ((h.comp (continuousOn_fst (s := Icc (0:ℝ) T ×ˢ Icc (0:ℝ) L)) (fun _ hp => hp.1)).prodMk
    (hp.comp continuous_snd).continuousOn)

theorem sobolevProfile_time {L T t : ℝ} (hL : 0 ≤ L) (a b : ℝ → IntervalL2 L)
    (a' b' : IntervalL2 L) (ha : HasDerivWithinAt a a' (Icc 0 T) t)
    (hb : HasDerivWithinAt b b' (Icc 0 T) t) (x : ℝ) :
    HasDerivWithinAt (fun s => flattenProfile hL (sobolevProfile hL (a s,b s)) x)
      (flattenProfile hL (sobolevProfile hL (a',b')) x) (Icc 0 T) t := by
  let e := (ContinuousMap.evalCLM ℝ (projIcc 0 L hL x) (M := ℝ)).comp (sobolevProfile hL)
  exact e.hasFDerivAt.comp_hasDerivWithinAt t (ha.prodMk hb)

/-- Vanishes exactly on the graph of the closed interval weak derivative. -/
def sobolevResidual {L : ℝ} (hL : 0 ≤ L) :
    (IntervalL2 L × IntervalL2 L) →L[ℝ] IntervalL2 L :=
  ContinuousLinearMap.fst ℝ _ _ - (profileToLp hL).comp (sobolevProfile hL)

theorem weakDeriv_iff_residual {L : ℝ} (hL : 0 < L) (a b : IntervalL2 L) :
    HasIntervalWeakDeriv L a b ↔ sobolevResidual hL.le (a,b) = 0 := by
  change _ ↔ a - profileToLp hL.le (sobolevProfile hL.le (a,b)) = 0
  rw [sub_eq_zero]
  constructor
  · exact fun hw => Lp.ext ((sobolevProfile_ae hL a b hw).trans (profileToLp_ae hL.le _).symm)
  · intro he
    apply (weakDeriv_iff_primitive hL (Lp.memLp a) (Lp.memLp b)).mpr
    refine ⟨(1/L)*(rightTraceCLM hL.le (a-primitiveCLM hL.le b)),?_⟩
    have ha : ⇑a =ᵐ[intervalMeasure L] flattenProfile hL.le (sobolevProfile hL.le (a,b)) := by
      apply Filter.EventuallyEq.trans _ (profileToLp_ae hL.le _)
      exact .of_forall (fun x => congrArg (fun z : IntervalL2 L => z x) he)
    filter_upwards [ha,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
    rw [hx]
    change ((1/L)*(rightTraceCLM hL.le (a-primitiveCLM hL.le b)))*1 +
      integralAt (projIcc 0 L hL.le x) b = _
    rw [mul_one,integralAt_eq,projIcc_of_mem hL.le (Ioo_subset_Icc_self hi)]
    rfl

theorem weakDeriv_curve_derivative {L T t : ℝ} (hL : 0 < L) (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (a b : ℝ → IntervalL2 L) (da db : IntervalL2 L) (ha : HasDerivWithinAt a da (Icc 0 T) t)
    (hb : HasDerivWithinAt b db (Icc 0 T) t)
    (h : ∀ s ∈ Icc 0 T, HasIntervalWeakDeriv L (a s) (b s)) : HasIntervalWeakDeriv L da db := by
  apply (weakDeriv_iff_residual hL _ _).mpr
  have hd : HasDerivWithinAt (fun s => sobolevResidual hL.le (a s,b s)) (sobolevResidual hL.le (da,db)) (Icc 0 T) t :=
    (sobolevResidual hL.le).hasFDerivAt.comp_hasDerivWithinAt t (ha.prodMk hb)
  have hz : HasDerivWithinAt (fun _ : ℝ => (0:IntervalL2 L)) (sobolevResidual hL.le (da,db)) (Icc 0 T) t :=
    hd.congr_of_mem (fun s hs => ((weakDeriv_iff_residual hL _ _).mp (h s hs)).symm) ht
  simpa using (hz.derivWithin (uniqueDiffOn_Icc hT _ ht)).symm

/-- If the whole image of a bounded linear map lies in H¹, its weak
derivative is another bounded linear map on the same Banach space. -/
theorem bounded_weakDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : ℝ} (hL : 0 < L) (A : E →L[ℝ] IntervalL2 L)
    (H : ∀ x, ∃ b : IntervalL2 L, HasIntervalWeakDeriv L (A x) b) :
    ∃ B : E →L[ℝ] IntervalL2 L, ∀ x, HasIntervalWeakDeriv L (A x) (B x) := by
  choose B hB using H
  let W := sobolevResidual hL.le
  have hz (x) : W (A x,B x) = 0 := (weakDeriv_iff_residual hL _ _).mp (hB x)
  have uniq (x : E) (b : IntervalL2 L) : W (A x,b) = 0 ↔ b = B x := by
    constructor
    · intro h
      exact Lp.ext (weakDeriv_unique (Lp.memLp b) (Lp.memLp _) ((weakDeriv_iff_residual hL _ _).mpr h) (hB x))
    · rintro rfl
      exact hz x
  let D : E →ₗ[ℝ] IntervalL2 L :=
    { toFun := B
      map_add' := by
        intro x y
        apply Eq.symm
        apply (uniq _ _).mp
        rw [map_add]
        change W ((A x,B x)+(A y,B y)) = 0
        rw [map_add,hz,hz,add_zero]
      map_smul' := by
        intro c x
        apply Eq.symm
        apply (uniq _ _).mp
        rw [map_smul]
        change W (c • (A x,B x)) = 0
        rw [map_smul,hz,smul_zero] }
  have hgraph : (D.graph : Set (E × IntervalL2 L)) = {p | W (A p.1,p.2) = 0} := by
    ext p
    exact (D.mem_graph_iff p).trans (uniq _ _).symm
  have hclosed : IsClosed (D.graph : Set (E × IntervalL2 L)) := by
    rw [hgraph]
    exact isClosed_eq (W.continuous.comp ((A.continuous.comp continuous_fst).prodMk continuous_snd)) continuous_const
  exact ⟨ContinuousLinearMap.ofIsClosedGraph hclosed,hB⟩

end PDEControl.Duality
