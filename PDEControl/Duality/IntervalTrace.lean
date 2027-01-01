module
public import PDEControl.Duality.IntervalSobolev
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set Filter PDEControl.KdV
variable {L M : ℝ} {u v : ℝ → ℝ}

/-- Squared L² norm on the interval. -/
def intervalMass (L : ℝ) (u : ℝ → ℝ) := ∫ t in Ioc 0 L, u t ^ 2

/-- Sharp one-dimensional increment bound for continuous Sobolev representatives. -/
theorem interval_increment (hL : 0 < L) (hu : ContinuousOn u (Icc 0 L))
    (h : IntervalH1 L u v) {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    (u b-u a)^2 ≤ |b-a| * intervalMass L v := by
  have hv : MemLp v 2 (volume.restrict (Ioc 0 L)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]; exact h.2.1
  have hi : IntegrableOn v (Ioc 0 L) := hv.integrable one_le_two
  have hc := (interval_h1_iff hL hu h.2.1).mp h
  have step {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hst : s ≤ t) :
      (u t-u s)^2 ≤ (t-s)*intervalMass L v := by
    have sub := Ioc_subset_Ioc hs.1 ht.2
    have hm := Measure.restrict_mono (μ := volume) sub le_rfl
    have e := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr (hi.mono_set (Ioc_subset_Ioc_right hs.2)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (hi.mono_set sub))
    rw [rod_increment hL.le hc hs,rod_increment hL.le hc ht] at e
    rw [show u t-u s = ∫ z in s..t, v z by linarith]
    apply (interval_integral_sq hst (hv.mono_measure hm)).trans
    rw [intervalIntegral.integral_of_le hst]
    exact mul_le_mul_of_nonneg_left (integral_mono_measure hm
      (ae_of_all _ (fun _ => sq_nonneg _)) ((memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv))
      (sub_nonneg.mpr hst)
  rcases le_total a b with hab|hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]; exact step ha hb hab
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab),sub_sq_comm]; exact step hb ha hab

/-- Uniform trace inequality, including both endpoints, without a zero boundary hypothesis. -/
theorem interval_trace (hL : 0 < L) (hu : ContinuousOn u (Icc 0 L))
    (h : IntervalH1 L u v) {x : ℝ} (hx : x ∈ Icc 0 L) :
    u x ^ 2 ≤ 2 * (intervalMass L u / L + L * intervalMass L v) := by
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) (hu.pow 2)
  have he : u r ^ 2 ≤ intervalMass L u / L := by
    rw [le_div_iff₀ hL]
    have e := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => u r ^ 2)
      (g := fun t => u t ^ 2) hL.le intervalIntegrable_const
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hL.le]; exact hu.pow 2))
      (fun _ ht => hm ht)
    simpa [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_of_le hL.le,
      intervalMass,max_eq_left hL.le,mul_comm] using e
  have hd := (interval_increment hL hu h hr hx).trans (mul_le_mul_of_nonneg_right
    (show |x-r| ≤ L from abs_le.mpr ⟨by linarith [hx.1,hr.2],by linarith [hx.2,hr.1]⟩)
    (show 0 ≤ intervalMass L v from integral_nonneg (fun _ => sq_nonneg _)))
  nlinarith only [hd,he,sq_nonneg (u x-2*u r)]

/-- A bounded Sobolev family of continuous representatives on the closed interval. -/
def intervalFamily (L M : ℝ) : Set (BoundedContinuousFunction (Icc (0:ℝ) L) ℝ) :=
  {f | ∃ u v : ℝ → ℝ, ContinuousOn u (Icc 0 L) ∧ IntervalH1 L u v ∧
    intervalMass L u ≤ M ∧ intervalMass L v ≤ M ∧ ∀ x, f x = u x}

/-- Compact embedding of bounded one-dimensional H¹ families into the uniform topology. -/
theorem interval_compact (hL : 0 < L) (hM : 0 ≤ M) :
    IsCompact (closure (intervalFamily L M)) := by
  let R := Real.sqrt (2*(M/L+L*M))
  apply BoundedContinuousFunction.arzela_ascoli (Icc (-R) R) isCompact_Icc
  · rintro f x ⟨u,v,hu,h,h₁,h₂,e⟩
    rw [e]
    apply abs_le.mp
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt (by positivity : 0 ≤ 2*(M/L+L*M))]
    apply (interval_trace hL hu h x.property).trans
    gcongr
  · intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε^2/(M+1),by positivity,fun y hy f => ?_⟩
    obtain ⟨u,v,hu,h,_,h₂,e⟩ := f.property
    rw [e,e,Real.dist_eq]
    have hxy : |(x:ℝ)-y| *(M+1) < ε^2 := by
      rw [abs_sub_comm,← Real.dist_eq]
      exact (lt_div_iff₀ (by positivity : 0 < M+1)).mp hy
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    rw [sq_abs]
    exact (interval_increment hL hu h y.property x.property).trans_lt
      ((mul_le_mul_of_nonneg_left (h₂.trans (le_add_of_nonneg_right zero_le_one))
        (abs_nonneg _)).trans_lt hxy)

/-- Every distributional class with both masses bounded has a representative in the compact family. -/
theorem interval_family_member (hL : 0 < L) (h : IntervalH1 L u v)
    (hu : intervalMass L u ≤ M) (hv : intervalMass L v ≤ M) :
    ∃ f ∈ intervalFamily L M, ∃ z : ℝ → ℝ, u =ᵐ[intervalMeasure L] z ∧
      ContinuousOn z (Icc 0 L) ∧ ∀ t : Icc (0:ℝ) L, f t = z t := by
  obtain ⟨z,he,ha⟩ := interval_representative hL h
  have hc : ContinuousOn z (Icc 0 L) := by simpa [uIcc_of_le hL.le] using ha.1.continuousOn
  have hz := (interval_h1_iff hL hc h.2.1).mpr ha
  have hm : intervalMass L u = intervalMass L z := by
    unfold intervalMass
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact integral_congr_ae (he.mono fun _ e => congrArg (fun r : ℝ => r^2) e)
  let f := BoundedContinuousFunction.mkOfCompact
    (⟨fun t : Icc (0:ℝ) L => z t,continuousOn_iff_continuous_domRestrict.mp hc⟩ :
      ContinuousMap (Icc (0:ℝ) L) ℝ)
  exact ⟨f,⟨z,v,hc,hz,hm ▸ hu,hv,fun _ => rfl⟩,z,he,hc,fun _ => rfl⟩

end PDEControl.Duality
