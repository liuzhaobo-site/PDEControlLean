module
public import PDEControl.Vendor.Heat
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace PDEControl.Duality
open MeasureTheory Real Set Papers.arxiv_2008_02094

/-- High Dirichlet frequencies have a uniform amount of mass on an interval. -/
theorem sine_mass_lower {a b k : ℝ} (hab : a < b) (hk : 0 < k) (hl : 2/(b-a) ≤ k) :
    (b-a)/4 ≤ ∫ x in a..b, sin (k*x)^2 := by
  have hi : IntervalIntegrable (fun x => cos ((2*k)*x)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have he : (fun x => sin (k*x)^2) = fun x => (1/2:ℝ) * (1 - cos ((2*k)*x)) := by
    funext x
    rw [mul_assoc,cos_two_mul']
    nlinarith [sin_sq_add_cos_sq (k*x)]
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    intervalIntegrable_const hi,intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_comp_mul_left cos (by positivity : 2*k ≠ 0),integral_cos,smul_eq_mul]
  have hp := (div_le_iff₀ (sub_pos.mpr hab)).mp hl
  have hz : (2*k)⁻¹ * (sin (2*k*b) - sin (2*k*a)) ≤ (b-a)/2 := by
    rw [inv_mul_le_iff₀ (by positivity : 0 < 2*k)]
    nlinarith [sin_le_one (2*k*b),neg_one_le_sin (2*k*a)]
  linarith

/-- A positive sequence bounded below on a tail is bounded away from zero. -/
theorem positive_tail_bound (f : ℕ → ℝ) (hf : ∀ n, 0 < f n)
    (N : ℕ) {c : ℝ} (hc : 0 < c) (ht : ∀ n ≥ N, c ≤ f n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ f n := by
  induction N generalizing c with
  | zero => exact ⟨c,hc,fun n => ht n (Nat.zero_le _)⟩
  | succ k ih =>
    apply ih (lt_min hc (hf k))
    intro n hn
    rcases hn.eq_or_lt with h|h
    · subst n; exact min_le_right _ _
    · exact (min_le_left _ _).trans (ht n h)

/-- Uniform visibility of the entire sine basis from any interior observation interval. -/
theorem interval_visibility {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ π) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ ‖controlOp (Ioo a b) measurableSet_Ioo (sineBasis n)‖ := by
  have hsub : Ioo a b ⊆ Ioo 0 π := Ioo_subset_Ioo ha hb
  have hθ : IsControlRegion (Ioo a b) :=
    ⟨hsub.trans Ioo_subset_Icc_self,nonempty_Ioo.mpr hab,
      isOpen_Ioo.preimage continuous_subtypeVal⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (2/(b-a))
  have pc : 0 < 2 / π * ((b-a)/4) := by have := sub_pos.mpr hab; positivity
  refine positive_tail_bound _ (fun n => norm_pos_iff.mpr (controlOp_sineBasis_ne_zero hθ n))
    N (sqrt_pos.mpr pc) ?_
  intro n hn
  let u := controlOp (Ioo a b) measurableSet_Ioo (sineBasis n)
  let k : ℝ := ((n+1 : ℕ) : ℝ)
  have hk : 2/(b-a) ≤ k := hN.le.trans (by unfold k; exact_mod_cast Nat.le_succ_of_le hn)
  apply (sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩)
  change _ ≤ ‖u‖^2
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  have he : (∫ x in Ioo 0 π, inner ℝ (u x) (u x)) =
      ∫ x in Ioo 0 π, (Ioo a b).indicator (fun y => 2/π * sin (k*y)^2) x := by
    apply integral_congr_ae
    filter_upwards [controlOp_ae_eq (Ioo a b) measurableSet_Ioo (sineBasis n),
      sineBasis_ae_eq n] with x hx hy
    unfold u
    rw [hx,real_inner_self_eq_norm_sq]
    by_cases h : x ∈ Ioo a b
    · rw [indicator_of_mem h,indicator_of_mem h,hy,Real.norm_eq_abs,sq_abs,mul_pow,
        sq_sqrt (by positivity)]
    · simp [h]
  rw [he,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left hsub,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le,intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (sine_mass_lower hab (by unfold k; positivity) hk) (by positivity)

end PDEControl.Duality
