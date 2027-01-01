/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open Set NormedSpace Filter MeasureTheory
open scoped RealInnerProductSpace Topology

/-- Inverse G of a possibly unbounded accretive generator and its positive shifts. -/
structure ShiftFamily (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  G : H →L[ℝ] H
  inj : Function.Injective G
  dense : DenseRange G
  pos : ∀ x, 0 ≤ ⟪G x,x⟫
  K : ℝ → H →L[ℝ] H
  left : ∀ {t : ℝ}, 0 < t → ∀ x, K t (x+t • G x) = x
  right : ∀ {t : ℝ}, 0 < t → ∀ x, K t x + t • G (K t x) = x
  contract : ∀ {t : ℝ}, 0 < t → ∀ x, ‖K t x‖ ≤ ‖x‖

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Construct all positive shifts from an injective accretive inverse with dense range. -/
theorem shifts_exist (G : H →L[ℝ] H) (hi : Function.Injective G) (hd : DenseRange G)
    (hpos : ∀ x, 0 ≤ ⟪G x,x⟫) : ∃ R : ShiftFamily H, R.G = G := by
  have hex (s : ℝ) : ∃ U : H ≃L[ℝ] H, ∀ x, U x = x + (max s 0) • G x := by
    let T : H →L[ℝ] H := ContinuousLinearMap.id ℝ _ + max s 0 • G
    let B : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).comp T
    have hB : IsCoercive B := by
      refine ⟨1,by norm_num,?_⟩
      intro x
      change 1*‖x‖*‖x‖ ≤ ⟪x+(max s 0) • G x,x⟫
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      nlinarith only [mul_nonneg (le_max_right s 0) (hpos x)]
    exact ⟨hB.continuousLinearEquivOfBilin,fun x =>
      (hB.unique_continuousLinearEquivOfBilin (f := T x) (fun _ => rfl)).symm⟩
  choose U hU using hex
  let K := fun t => (U t).symm.toContinuousLinearMap
  have hu {s} (hs : 0 < s) (x) : U s x = x + s • G x := by simpa [max_eq_left hs.le] using hU s x
  have hk {s} (hs : 0 < s) (x) : K s x + s • G (K s x) = x := by
    rw [← hu hs]; exact (U s).apply_symm_apply x
  refine ⟨⟨G,hi,hd,hpos,K,?_,fun h x => hk h x,?_⟩,rfl⟩
  · intro s hs x; rw [← hu hs]; exact (U s).symm_apply_apply x
  · intro s hs b
    let y := K s b
    have h : ‖y‖^2 ≤ ⟪b,y⟫ := by
      rw [← hk hs b,inner_add_left, real_inner_smul_left]
      change ‖y‖^2 ≤ ⟪y,y⟫ + s*⟪G y,y⟫
      rw [real_inner_self_eq_norm_sq]; linarith [mul_nonneg hs.le (hpos y)]
    have h' := h.trans (real_inner_le_norm b y)
    change ‖y‖ ≤ ‖b‖
    rcases (norm_nonneg y).eq_or_lt with h0 | hp
    · rw [← h0]; exact norm_nonneg _
    · exact (le_of_mul_le_mul_right (by simpa [pow_two] using h') hp)

omit [CompleteSpace H] in
/-- Resolvent difference identity for two positive shifts. -/
theorem ShiftFamily.difference (R : ShiftFamily H) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x : H) :
    R.K s x - R.K t x = (t-s) • R.K s (R.G (R.K t x)) := by
  let y := R.K t x
  have H1 := R.right ht x
  change y + t • R.G y = x at H1
  have H2 := R.left hs y
  rw [map_add, map_smul] at H2
  have H3 := congrArg (R.K s) H1
  rw [map_add, map_smul] at H3
  change R.K s x - y = (t-s) • R.K s (R.G y)
  calc
    _ = (R.K s y + t • R.K s (R.G y)) - (R.K s y + s • R.K s (R.G y)) := congrArg₂ (· - ·) H3.symm H2.symm
    _ = _ := by rw [sub_smul]; abel

omit [CompleteSpace H] in
/-- Strong continuity in the shift parameter. -/
theorem ShiftFamily.continuous_shift (R : ShiftFamily H) (x : H) :
    ContinuousOn (fun t => R.K t x) (Ioi 0) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  let M := ‖R.G (R.K t x)‖
  have hm : 0 < M+1 := by dsimp [M]; positivity
  refine ⟨ε/(M+1),div_pos hε hm,?_⟩
  intro s hs hd
  rw [dist_eq_norm,R.difference hs ht x,norm_smul,Real.norm_eq_abs]
  rw [Real.dist_eq, abs_sub_comm] at hd
  have hx := R.contract hs (R.G (R.K t x))
  calc
    _ ≤ |t-s| * M := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ ≤ |t-s| * (M+1) := by gcongr; linarith
    _ < ε := (lt_div_iff₀ hm).mp hd

omit [CompleteSpace H] in
/-- Decay estimate on the range of the inverse. -/
theorem ShiftFamily.core_bound (R : ShiftFamily H) {x a : H}
    (hg : x = R.G a) {t : ℝ} (ht : 0 < t) :
    ‖R.K t x‖ ≤ 2*‖a‖/t := by
  have he := R.left ht a
  rw [map_add,map_smul,← hg] at he
  have h : t • R.K t x = a - R.K t a := eq_sub_iff_add_eq.mpr (by simpa [add_comm] using he)
  have hk := calc ‖t • R.K t x‖ = ‖a-R.K t a‖ := congrArg (fun z : H => ‖z‖) h
                  _ ≤ ‖a‖+‖R.K t a‖ := norm_sub_le ..
                  _ ≤ 2*‖a‖ := by linarith [R.contract ht a]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_comm] at hk
  exact (le_div_iff₀ ht).mpr hk

omit [CompleteSpace H] in
/-- Positive shifts commute with the inverse. -/
theorem ShiftFamily.commute (R : ShiftFamily H) {t : ℝ} (ht : 0 < t) (x : H) :
    R.K t (R.G x) = R.G (R.K t x) := by
  have H := congrArg R.G (R.right ht x)
  rw [map_add,map_smul] at H
  exact (congrArg (R.K t) H.symm).trans (R.left ht _)

omit [CompleteSpace H] in
/-- Operator norm continuity on the positive axis. -/
theorem ShiftFamily.continuous_shift_op (R : ShiftFamily H) : ContinuousOn R.K (Ioi 0) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hm : 0 < ‖R.G‖+1 := by positivity
  refine ⟨ε/(‖R.G‖+1),div_pos hε hm,?_⟩
  intro s hs hd
  rw [dist_eq_norm]
  rw [Real.dist_eq,abs_sub_comm] at hd
  calc
    _ ≤ |t-s| * ‖R.G‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro x
      rw [sub_apply, R.difference hs ht x, norm_smul, Real.norm_eq_abs, mul_assoc]
      gcongr
      exact (R.contract hs _).trans ((R.G.le_opNorm _).trans (mul_le_mul_of_nonneg_left (R.contract ht _) (norm_nonneg _)))
    _ ≤ |t-s| * (‖R.G‖+1) := by gcongr; linarith
    _ < ε := (lt_div_iff₀ hm).mp hd

/-- Resolvent of the accretive operator. -/
def ShiftFamily.resolvent (R : ShiftFamily H) (t : ℝ) :=
  R.G.comp (R.K t)

omit [CompleteSpace H] in
/-- Two operator norm bounds for the resolvent. -/
theorem ShiftFamily.resolvent_norm (R : ShiftFamily H) {t : ℝ} (ht : 0 < t) :
    ‖R.resolvent t‖ ≤ ‖R.G‖ ∧ ‖R.resolvent t‖ ≤ 2/t := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact (R.G.le_opNorm _).trans (mul_le_mul_of_nonneg_left (R.contract ht x) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖R.G (R.K t x)‖ ≤ _
    rw [← R.commute ht x]
    exact (R.core_bound rfl ht).trans_eq (by ring)

/-- Weighted resolvent kernel. -/
def ShiftFamily.kernel (R : ShiftFamily H) (α t : ℝ) :=
  t ^ (α-1) • R.resolvent t

omit [CompleteSpace H] in
/-- Integrability of the Balakrishnan kernel for orders between zero and one. -/
theorem ShiftFamily.kernel_integrable (R : ShiftFamily H) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    IntegrableOn (R.kernel α) (Ioi 0) := by
  have hc : ContinuousOn (R.kernel α) (Ioi 0) := by
    have hr : ContinuousOn (fun t : ℝ => t^(α-1)) (Ioi 0) :=
      continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt ht))
    have hG : ContinuousOn (R.resolvent) (Ioi 0) :=
      ((ContinuousLinearMap.compL ℝ _ _ _ R.G).continuous.comp_continuousOn R.continuous_shift_op)
    exact hr.smul hG
  have hsmall : IntegrableOn (fun t : ℝ => t^(α-1) * ‖R.G‖) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)).mpr (by linarith [hα.1])).mul_const _
  have hlarge : IntegrableOn (fun t : ℝ => t^(α-2) * 2) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith [hα.2] : α-2 < -1) zero_lt_one).mul_const _
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤1)]
  apply IntegrableOn.union
  · apply IntegrableOn.congr_set_ae (t := Ioo 0 1) _ Ioo_ae_eq_Ioc.symm
    apply hsmall.mono' ((hc.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro t ht
    rw [kernel,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    exact mul_le_mul_of_nonneg_left (R.resolvent_norm ht.1).1 (Real.rpow_nonneg ht.1.le _)
  · apply hlarge.mono' ((hc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := lt_trans zero_lt_one ht
    rw [kernel,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _)]
    calc
      _ ≤ t^(α-1)*(2/t) := mul_le_mul_of_nonneg_left (R.resolvent_norm ht').2 (Real.rpow_nonneg ht'.le _)
      _ = t^(α-2)*2 := by rw [show α-2=α-1-1 by ring, Real.rpow_sub_one ht'.ne' (α-1)]; ring

/-- Regularized fractional power integral. -/
def ShiftFamily.regularizedPower (R : ShiftFamily H) (α : ℝ) :
    H →L[ℝ] H :=
  (Real.sin (Real.pi*α)/Real.pi) • ∫ t in Ioi 0, R.kernel α t

/-- Commutation of the regularized power. -/
theorem ShiftFamily.regularized_commute (R : ShiftFamily H) {α : ℝ}
    (hα : α ∈ Ioo 0 1) (x : H) :
    R.regularizedPower α (R.G x) = R.G (R.regularizedPower α x) := by
  let h := R.kernel_integrable hα
  simp only [regularizedPower, smul_apply, map_smul]
  congr 1
  have hxx := (ContinuousLinearMap.apply ℝ (H) x).integrable_comp h
  simp only [ContinuousLinearMap.apply_apply] at hxx
  rw [ContinuousLinearMap.integral_apply h, ContinuousLinearMap.integral_apply h, ← R.G.integral_comp_comm hxx]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  simp only [kernel, resolvent, smul_apply, ContinuousLinearMap.comp_apply, map_smul, R.commute ht x]

/-- Bounded Yosida approximation. -/
def ShiftFamily.yosida (R : ShiftFamily H) (r : ℝ) :=
  r • R.K r

omit [CompleteSpace H] in
/-- Graph relation for the Yosida approximation. -/
theorem ShiftFamily.yosida_pair (R : ShiftFamily H) {r : ℝ} (hr : 0 < r)
    (x : H) :
    x - r⁻¹ • R.yosida r x = R.G (R.yosida r x) := by
  change x - r⁻¹ • (r • R.K r x) = R.G (r • R.K r x)
  rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul, map_smul]
  exact sub_eq_iff_eq_add.mpr ((R.right hr x).symm.trans (add_comm ..))

omit [CompleteSpace H] in
/-- Accretivity of the Yosida approximation. -/
theorem ShiftFamily.yosida_accretive (R : ShiftFamily H)
    {r : ℝ} (hr : 0 < r) (x : H) : 0 ≤ ⟪R.yosida r x, x⟫ := by
  have h := R.pos (R.yosida r x)
  rw [← R.yosida_pair hr x, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm] at h
  exact le_trans (mul_nonneg (inv_nonneg.mpr hr.le) (sq_nonneg _)) (sub_nonneg.mp h)

omit [CompleteSpace H] in
/-- Yosida action on the generator domain. -/
theorem ShiftFamily.yosida_on_domain (R : ShiftFamily H) {r : ℝ} (hr : 0 < r)
    (x : H) : R.yosida r (R.G x) = x - R.K r x := by
  change r • R.K r (R.G x) = x - R.K r x
  rw [R.commute hr]
  exact eq_sub_iff_add_eq.mpr ((add_comm ..).trans (R.right hr x))

/-- Exponential of the negative Yosida approximation. -/
def ShiftFamily.yosidaEvolution (R : ShiftFamily H) (r t : ℝ) :
    H →L[ℝ] H := exp (t • (-R.yosida r))

/-- Strong derivative of the approximating semigroup. -/
theorem ShiftFamily.yosida_deriv (R : ShiftFamily H) (r t : ℝ) (x : H) :
    HasDerivAt (fun s => R.yosidaEvolution r s x)
      (-(R.yosida r (R.yosidaEvolution r t x))) t := by
  simpa [yosidaEvolution] using
    (hasDerivAt_exp_smul_const' (-R.yosida r) t).clm_apply (hasDerivAt_const t x)

/-- Contractivity of each Yosida evolution. -/
theorem ShiftFamily.yosida_contraction (R : ShiftFamily H)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (x : H) :
    ‖R.yosidaEvolution r t x‖ ≤ ‖x‖ := by
  let y := fun s => R.yosidaEvolution r s x
  have hd (s : ℝ) := (R.yosida_deriv r s x).norm_sq
  have hmono : Antitone (fun s => ‖y s‖^2) := by
    apply antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt)
    intro s
    rw [(hd s).deriv,inner_neg_right,real_inner_comm]
    linarith [R.yosida_accretive hr (y s)]
  have h := hmono ht
  change ‖R.yosidaEvolution r t x‖^2 ≤ ‖R.yosidaEvolution r 0 x‖^2 at h
  simpa [yosidaEvolution] using (le_of_sq_le_sq h (norm_nonneg _))

/-- Uniform velocity bound on domain data. -/
theorem ShiftFamily.yosida_velocity (R : ShiftFamily H)
    {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (f : H) :
    ‖R.yosida r (R.yosidaEvolution r t (R.G f))‖ ≤ 2*‖f‖ := by
  have h : Commute (R.yosida r) (R.yosidaEvolution r t) := by
    apply Commute.exp_right
    change R.yosida r * (t • (-R.yosida r)) = (t • (-R.yosida r)) * R.yosida r
    apply ContinuousLinearMap.ext
    intro x
    change R.yosida r (t • (-(R.yosida r x))) = t • (-(R.yosida r (R.yosida r x)))
    rw [map_smul,map_neg]
  have he := DFunLike.congr_fun h.eq (R.G f)
  change R.yosida r (R.yosidaEvolution r t (R.G f)) =
    R.yosidaEvolution r t (R.yosida r (R.G f)) at he
  rw [he]
  apply (R.yosida_contraction hr ht _).trans
  rw [R.yosida_on_domain hr]
  linarith [norm_sub_le f (R.K r f),R.contract hr f]

/-- Compare two Yosida orbits on the generator domain. -/
theorem ShiftFamily.yosida_comparison (R : ShiftFamily H)
    {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t) (f : H) :
    ‖R.yosidaEvolution r t (R.G f) - R.yosidaEvolution s t (R.G f)‖^2 ≤
      16*(r⁻¹+s⁻¹)*‖f‖^2*t := by
  let z := fun a τ => R.yosidaEvolution a τ (R.G f)
  let v := fun a τ => R.yosida a (z a τ)
  let C := 16*(r⁻¹+s⁻¹)*‖f‖^2
  let E := fun τ => ‖z r τ-z s τ‖^2
  have der (τ : ℝ) : HasDerivAt E (2*⟪z r τ-z s τ,-v r τ-(-v s τ)⟫) τ :=
    ((R.yosida_deriv r τ _).sub (R.yosida_deriv s τ _)).norm_sq
  have upper (τ : ℝ) (hτ : 0 ≤ τ) : 2*⟪z r τ-z s τ,-v r τ-(-v s τ)⟫ ≤ C := by
    let U := v r τ
    let V := v s τ
    let Z := z r τ-z s τ
    let W := r⁻¹ • U-s⁻¹ • V
    have hmon := R.pos (U - V)
    rw [map_sub, show R.G U = _ from (R.yosida_pair hr (z r τ)).symm,
      show R.G V = _ from (R.yosida_pair hs (z s τ)).symm, real_inner_comm] at hmon
    have hm : 0 ≤ ⟪U-V,Z-W⟫ := by
      convert hmon using 2
      dsimp [U,V,Z,W,v]
      abel
    rw [inner_sub_right] at hm
    have hlow := real_inner_le_norm (-(U-V)) W
    rw [inner_neg_left,norm_neg] at hlow
    have hu := R.yosida_velocity hr hτ f
    have hv := R.yosida_velocity hs hτ f
    change ‖U‖ ≤ 2*‖f‖ at hu
    change ‖V‖ ≤ 2*‖f‖ at hv
    have hd : ‖U-V‖ ≤ 4*‖f‖ := by linarith [norm_sub_le U V]
    have hw : ‖W‖ ≤ (r⁻¹+s⁻¹)*(2*‖f‖) := by
      apply (norm_sub_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hs.le),add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hr.le))
        (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hs.le))
    have hprod := mul_le_mul hd hw (norm_nonneg _) (by positivity)
    change 2*⟪Z,-U-(-V)⟫ ≤ C
    rw [show -U-(-V) = -(U-V) by abel,inner_neg_right,real_inner_comm]
    dsimp [C]
    nlinarith only [hm,hlow,hprod]
  have hD (τ : ℝ) := (der τ).sub ((hasDerivAt_id τ).const_mul C)
  have hmono : AntitoneOn (fun τ => E τ-C*τ) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun τ _ => (hD τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hD τ).differentiableAt.differentiableWithinAt)
    intro τ hτ
    rw [(hD τ).deriv]
    have := upper τ (interior_subset hτ)
    simpa using sub_nonpos.mpr this
  have H := hmono (show (0:ℝ) ∈ Ici 0 from le_rfl) ht ht
  have hz : E 0 = 0 := by simp [E,z,yosidaEvolution]
  dsimp only at H
  rw [hz,mul_zero,sub_zero] at H
  exact sub_nonpos.mp H

/-- Approximating trajectory at integer shifts. -/
def ShiftFamily.approxOrbit (R : ShiftFamily H) (x : H) (n : ℕ) (t : ℝ) :=
  R.yosidaEvolution ((n:ℝ)+1) t x

/-- Uniform Cauchy property on domain data. -/
theorem ShiftFamily.core_uniform_cauchy {T : ℝ} (R : ShiftFamily H)
    (_hT : 0 ≤ T) (f : H) : UniformCauchySeqOn (R.approxOrbit (R.G f)) atTop (Icc 0 T) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  let C := 32*‖f‖^2*T
  obtain ⟨N,hN⟩ := exists_nat_gt (C / ε^2)
  have hn : 0 < (N:ℝ)+1 := by positivity
  have hfrac : C/((N:ℝ)+1) < ε^2 := by
    apply (div_lt_iff₀ hn).mpr
    have := (div_lt_iff₀ (sq_pos_of_pos he)).mp hN
    nlinarith [sq_pos_of_pos he]
  refine ⟨N,?_⟩
  intro m hm n hn' t ht
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) he.le).mp
  calc
    _ ≤ 16*((((m:ℝ)+1)⁻¹)+(((n:ℝ)+1)⁻¹))*‖f‖^2*t :=
      R.yosida_comparison (by positivity) (by positivity) ht.1 f
    _ ≤ 16*((((N:ℝ)+1)⁻¹)+(((N:ℝ)+1)⁻¹))*‖f‖^2*T := by
      gcongr <;> first | exact ht.1 | exact ht.2
    _ = C/((N:ℝ)+1) := by unfold C; ring
    _ < ε^2 := hfrac

/-- Contraction of the approximating flow. -/
theorem ShiftFamily.approx_lipschitz (R : ShiftFamily H)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : H) :
    dist (R.approxOrbit x n t) (R.approxOrbit y n t) ≤ dist x y := by
  unfold approxOrbit
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact R.yosida_contraction (by positivity) ht _

/-- Uniform Cauchy property on compact time intervals for arbitrary data. -/
theorem ShiftFamily.uniform_cauchy {T : ℝ} (R : ShiftFamily H)
    (hT : 0 ≤ T) (x : H) : UniformCauchySeqOn (R.approxOrbit x) atTop (Icc 0 T) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  obtain ⟨a,hxy⟩ := R.dense.exists_dist_lt x (by linarith : 0 < ε/4)
  let y := R.G a
  have hcore : y = R.G a := rfl
  have hcy : UniformCauchySeqOn (R.approxOrbit y) atTop (Icc 0 T) := hcore ▸ R.core_uniform_cauchy hT _
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hcy (ε/2) (by linarith)
  refine ⟨N,?_⟩
  intro m hm n hn t ht
  have h₁ := R.approx_lipschitz m ht.1 x y
  have h₂ := R.approx_lipschitz n ht.1 y x
  rw [dist_comm y x] at h₂
  exact (dist_triangle4 _ (R.approxOrbit y m t) (R.approxOrbit y n t) _).trans_lt (by
    linarith [hN m hm n hn t ht])

/-- Strong limit of the approximating trajectories. -/
def ShiftFamily.homogeneous (R : ShiftFamily H) (t : ℝ) (x : H) :=
  limUnder atTop (fun n => R.approxOrbit x n t)

/-- Uniform convergence of Yosida approximations on a compact interval. -/
theorem ShiftFamily.homogeneous_uniform {T : ℝ} (R : ShiftFamily H)
    (hT : 0 ≤ T) (x : H) :
    TendstoUniformlyOn (R.approxOrbit x) (fun t => R.homogeneous t x) atTop (Icc 0 T) := by
  have H := R.uniform_cauchy hT x
  exact H.tendstoUniformlyOn_of_tendsto fun _ ht => (H.cauchySeq ht).tendsto_limUnder

/-- Strong continuity of the limit trajectory. -/
theorem ShiftFamily.homogeneous_continuous {T : ℝ} (R : ShiftFamily H)
    (hT : 0 ≤ T) (x : H) : ContinuousOn (fun t => R.homogeneous t x) (Icc 0 T) :=
  (R.homogeneous_uniform hT x).continuousOn (Frequently.of_forall fun n t _ =>
    (R.yosida_deriv ((n:ℝ)+1) t x).continuousAt.continuousWithinAt)

/-- Pointwise convergence of Yosida trajectories. -/
theorem ShiftFamily.tendsto_homogeneous (R : ShiftFamily H)
    {t : ℝ} (ht : 0 ≤ t) (x : H) :
    Tendsto (fun n => R.approxOrbit x n t) atTop (𝓝 (R.homogeneous t x)) :=
  (R.homogeneous_uniform ht x).tendsto_at ⟨ht,le_rfl⟩

/-- Initial value of the limit orbit. -/
theorem ShiftFamily.homogeneous_zero (R : ShiftFamily H)
    (x : H) : R.homogeneous 0 x = x := by
  apply tendsto_nhds_unique (R.tendsto_homogeneous le_rfl x)
  simp [approxOrbit,yosidaEvolution]

/-- Contractivity of the limit semigroup. -/
theorem ShiftFamily.homogeneous_contraction (R : ShiftFamily H)
    {t : ℝ} (ht : 0 ≤ t) (x : H) : ‖R.homogeneous t x‖ ≤ ‖x‖ :=
  le_of_tendsto (R.tendsto_homogeneous ht x).norm (Eventually.of_forall fun n =>
    R.yosida_contraction (show 0 < (n:ℝ)+1 by positivity) ht x)

/-- Semigroup composition law on nonnegative times. -/
theorem ShiftFamily.homogeneous_add_time (R : ShiftFamily H)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) :
    R.homogeneous (s+t) x = R.homogeneous s (R.homogeneous t x) := by
  let y := R.homogeneous t x
  have law (n : ℕ) : R.approxOrbit x n (s+t) = R.approxOrbit (R.approxOrbit x n t) n s := by
    unfold approxOrbit yosidaEvolution
    rw [add_smul s t (-R.yosida ((n:ℝ)+1)),NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)]
    · rfl
    · apply Commute.symm
      change t • (-R.yosida _) * (s • (-R.yosida _)) = s • (-R.yosida _) * (t • (-R.yosida _))
      apply ContinuousLinearMap.ext
      intro u
      simp [smul_smul,mul_comm]
    · rw [NormedSpace.expSeries_radius_eq_top ℝ (H →L[ℝ] H)]
      exact edist_lt_top _ _
    · rw [NormedSpace.expSeries_radius_eq_top ℝ (H →L[ℝ] H)]
      exact edist_lt_top _ _
  apply tendsto_nhds_unique (R.tendsto_homogeneous (add_nonneg hs ht) x)
  apply (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  have h₁ := Metric.tendsto_nhds.mp (R.tendsto_homogeneous ht x) (ε/2) (half_pos hε)
  have h₂ := Metric.tendsto_nhds.mp (R.tendsto_homogeneous hs y) (ε/2) (half_pos hε)
  filter_upwards [h₁,h₂] with n h₁ h₂
  rw [law]
  have h := R.approx_lipschitz n hs (R.approxOrbit x n t) y
  change dist (R.approxOrbit x n t) y < ε/2 at h₁
  exact (dist_triangle _ (R.approxOrbit y n s) _).trans_lt (by linarith)

/-- Bounded linear solution operator. -/
def ShiftFamily.solutionOperator (R : ShiftFamily H)
    {t : ℝ} (ht : 0 ≤ t) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := R.homogeneous t
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (R.tendsto_homogeneous ht (x+y))
        simpa [approxOrbit] using (R.tendsto_homogeneous ht x).add (R.tendsto_homogeneous ht y)
      map_smul' := by
        intro c x
        apply tendsto_nhds_unique (R.tendsto_homogeneous ht (c • x))
        simpa [approxOrbit] using (R.tendsto_homogeneous ht x).const_smul c }
    1 (fun x => (R.homogeneous_contraction ht x).trans_eq (one_mul _).symm)

omit [CompleteSpace H] in
/-- Strong decay of the shift at infinity. -/
theorem ShiftFamily.shift_vanishes (R : ShiftFamily H) (x : H) :
    Tendsto (fun n : ℕ => R.K ((n:ℝ)+1) x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨a,hxy⟩ := R.dense.exists_dist_lt x (half_pos he)
  let y := R.G a
  have hcore : y = R.G a := rfl
  obtain ⟨N,hN⟩ := exists_nat_gt (4*‖a‖/ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpos : 0 < (n:ℝ)+1 := by positivity
  have small : 2*‖a‖/((n:ℝ)+1) < ε/2 := by
    apply (div_lt_iff₀ hpos).mpr
    have hN' := (div_lt_iff₀ he).mp hN
    have hm : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_right hm he.le]
  rw [dist_zero_right]
  have hd := R.contract hpos (x-y)
  rw [map_sub] at hd
  rw [dist_eq_norm] at hxy
  have H := R.core_bound hcore hpos
  have ht := dist_triangle (R.K ((n:ℝ)+1) x) (R.K ((n:ℝ)+1) y) 0
  simp only [dist_eq_norm,sub_zero] at ht
  linarith

/-- Integrated generator identity on domain data. -/
theorem ShiftFamily.homogeneous_integral (R : ShiftFamily H)
    {t : ℝ} (ht : 0 ≤ t) (f : H) :
    R.homogeneous t (R.G f) - R.G f = -(∫ τ in (0:ℝ)..t, R.homogeneous τ f) := by
  let V := fun (n : ℕ) τ => R.approxOrbit (R.yosida ((n:ℝ)+1) (R.G f)) n τ
  have hvel (n : ℕ) (τ : ℝ) : HasDerivAt (R.approxOrbit (R.G f) n) (-V n τ) τ := by
    let B := R.yosida ((n:ℝ)+1)
    let S := R.yosidaEvolution ((n:ℝ)+1) τ
    have hd := (hasDerivAt_exp_smul_const (-B) τ).clm_apply (hasDerivAt_const τ (R.G f))
    change HasDerivAt (fun t => R.yosidaEvolution ((n:ℝ)+1) t (R.G f)) (-V n τ) τ
    simpa [V,approxOrbit,yosidaEvolution,B] using hd
  have hV (n : ℕ) : Continuous (V n) := continuous_iff_continuousAt.mpr
    (fun τ => (R.yosida_deriv ((n:ℝ)+1) τ _).continuousAt)
  have hft (n : ℕ) : R.approxOrbit (R.G f) n t - R.G f = -(∫ τ in (0:ℝ)..t, V n τ) := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t)
      (fun τ _ => hvel n τ) ((hV n).neg.intervalIntegrable _ _)
    simpa [approxOrbit,yosidaEvolution,intervalIntegral.integral_neg] using H.symm
  have hnorm (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) : ‖V n τ‖ ≤ 2*‖f‖ := by
    apply (R.yosida_contraction (show 0 < (n:ℝ)+1 by positivity) hτ _).trans
    rw [R.yosida_on_domain (by positivity)]
    linarith [norm_sub_le f (R.K ((n:ℝ)+1) f),R.contract (show 0 < (n:ℝ)+1 by positivity) f]
  have hlim {τ : ℝ} (hτ : 0 ≤ τ) : Tendsto (fun n => V n τ) atTop (𝓝 (R.homogeneous τ f)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have h₁ := Metric.tendsto_nhds.mp (R.shift_vanishes f) (ε/2) (half_pos he)
    have h₂ := Metric.tendsto_nhds.mp (R.tendsto_homogeneous hτ f) (ε/2) (half_pos he)
    filter_upwards [h₁,h₂] with n h₁ h₂
    have hb := R.approx_lipschitz n hτ (R.yosida ((n:ℝ)+1) (R.G f)) f
    have heq : dist (R.yosida ((n:ℝ)+1) (R.G f)) f = ‖R.K ((n:ℝ)+1) f‖ := by
      rw [R.yosida_on_domain (by positivity),dist_eq_norm]; simp
    rw [heq] at hb
    rw [dist_zero_right] at h₁
    change dist (V n τ) (R.approxOrbit f n τ) ≤ _ at hb
    exact (dist_triangle _ (R.approxOrbit f n τ) _).trans_lt (by linarith)
  have hI : Tendsto (fun n => ∫ τ in (0:ℝ)..t, V n τ) atTop (𝓝 (∫ τ in (0:ℝ)..t, R.homogeneous τ f)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 2*‖f‖)
    · exact Eventually.of_forall fun n => (hV n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun τ hτ => hnorm n ((uIoc_of_le ht ▸ hτ).1.le)
    · exact continuous_const.intervalIntegrable _ _
    · exact Eventually.of_forall fun τ hτ => hlim ((uIoc_of_le ht ▸ hτ).1.le)
  apply tendsto_nhds_unique ((R.tendsto_homogeneous ht (R.G f)).sub_const (R.G f))
  exact hI.neg.congr (fun n => (hft n).symm)

/-- The semigroup commutes with the bounded inverse. -/
theorem ShiftFamily.homogeneous_commute (R : ShiftFamily H)
    {t : ℝ} (ht : 0 ≤ t) (f : H) : R.homogeneous t (R.G f) = R.G (R.homogeneous t f) := by
  apply tendsto_nhds_unique (R.tendsto_homogeneous ht (R.G f))
  apply ((R.G.continuous.tendsto _).comp (R.tendsto_homogeneous ht f)).congr
  intro n
  have hr : 0 < (n:ℝ)+1 := by positivity
  have h : Commute R.G (t • (-R.yosida ((n:ℝ)+1))) := by
    apply ContinuousLinearMap.ext
    intro x
    change R.G (t • (-(((n:ℝ)+1) • R.K ((n:ℝ)+1) x))) =
      t • (-(((n:ℝ)+1) • R.K ((n:ℝ)+1) (R.G x)))
    rw [map_smul,map_neg,map_smul,R.commute hr]
  exact DFunLike.congr_fun h.exp_right.eq f

/-- Strong derivative on domain data. -/
theorem ShiftFamily.homogeneous_derivative {T : ℝ} (R : ShiftFamily H)
    (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) (f : H) :
    HasDerivWithinAt (fun τ => R.homogeneous τ (R.G f)) (-(R.homogeneous t f)) (Icc 0 T) t := by
  let g := fun u => R.homogeneous (projIcc 0 T hT u) f
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp
    (R.homogeneous_continuous hT f)).comp continuous_projIcc
  have hder := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := t)
    (hg.intervalIntegrable 0 t) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have agree {u : ℝ} (hu : u ∈ Icc 0 T) : g u = R.homogeneous u f := by
    simp [g,projIcc_of_mem hT hu]
  rw [agree ht] at hder
  have H := hder.neg.add_const (R.G f)
  apply H.hasDerivWithinAt.congr_of_mem _ ht
  intro u hu
  have hi := R.homogeneous_integral hu.1 f
  have eqi : (∫ τ in (0:ℝ)..u, g τ) = ∫ τ in (0:ℝ)..u, R.homogeneous τ f :=
    intervalIntegral.integral_congr (fun τ hτ => agree ((Icc_subset_Icc_right hu.2) (uIcc_of_le hu.1 ▸ hτ)))
  change R.homogeneous u (R.G f) = -(∫ τ in (0:ℝ)..u, g τ) + R.G f
  rw [eqi]
  exact eq_add_of_sub_eq hi

/-- Characterize the unbounded generator graph by the right derivative at zero. -/
theorem ShiftFamily.generator_iff (R : ShiftFamily H)
    (x f : H) : x = R.G f ↔
    HasDerivWithinAt (fun t => R.homogeneous t x) (-f) (Icc (0:ℝ) 1) 0 := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  constructor
  · intro h
    rw [h]
    simpa [R.homogeneous_zero] using R.homogeneous_derivative zero_le_one h₀ f
  · intro hd
    have dh := R.G.hasFDerivAt.comp_hasDerivWithinAt 0 hd
    have h' : HasDerivWithinAt (fun t => R.homogeneous t (R.G x)) (R.G (-f)) (Icc (0:ℝ) 1) 0 :=
      dh.congr_of_mem (fun t ht => R.homogeneous_commute ht.1 x) h₀
    have dx := R.homogeneous_derivative zero_le_one h₀ x
    have uq := uniqueDiffOn_Icc zero_lt_one 0 h₀
    have eq := (h'.derivWithin uq).symm.trans (dx.derivWithin uq)
    rw [R.homogeneous_zero,map_neg] at eq
    exact (neg_injective eq).symm

end PDEControl.Duality
