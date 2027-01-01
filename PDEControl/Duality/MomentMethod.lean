module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace PDEControl.Duality
open MeasureTheory Set Real
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Synthesize a summable family of biorthogonal vectors with prescribed moments. -/
theorem moment_synthesis (v w : ℕ → H) (a : ℕ → ℝ)
    (hd : ∀ m n, inner ℝ (v m) (w n) = if m = n then 1 else 0)
    (hs : Summable fun n => |a n| * ‖w n‖) :
    ∃ u : H, (∀ m, inner ℝ (v m) u = a m) ∧ ‖u‖ ≤ ∑' n, |a n| * ‖w n‖ := by
  have h : Summable (fun n => ‖a n • w n‖) := by simpa [norm_smul] using hs
  refine ⟨∑' n, a n • w n,fun m => ?_,by simpa [norm_smul] using norm_tsum_le_tsum_norm h⟩
  change innerSL ℝ (v m) _ = _
  rw [ContinuousLinearMap.map_tsum _ h.of_norm]
  simp [innerSL_apply_apply,hd]

omit [CompleteSpace H] in
/-- A continuous time profile times a fixed direction defines a square-integrable input. -/
theorem profile_memLp {T : ℝ} {q : ℝ → ℝ} (h : Continuous q) (v : H) :
    MemLp (fun t => q t • v) 2 (volume.restrict (Ioc 0 T)) := by
  have hc := h.smul (continuous_const (y := v))
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    ((hc.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

omit [CompleteSpace H] in
/-- Exact L² cost of a separated time and space profile. -/
theorem profile_norm {T : ℝ} {q : ℝ → ℝ} (h : Continuous q) (v : H) :
    ‖(profile_memLp (T := T) h v).toLp _‖ = √(∫ t in Ioc 0 T, q t ^ 2) * ‖v‖ := by
  rw [← sqrt_sq (norm_nonneg ((profile_memLp (T := T) h v).toLp _)),
      ← real_inner_self_eq_norm_sq,L2.inner_def]
  have he : (∫ t in Ioc 0 T, inner ℝ (((profile_memLp (T := T) h v).toLp _) t)
        (((profile_memLp (T := T) h v).toLp _) t)) =
      ∫ t in Ioc 0 T, q t ^ 2 * ‖v‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [(profile_memLp (T := T) h v).coeFn_toLp] with t ht
    rw [ht,real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [he,integral_mul_const,sqrt_mul' _ (sq_nonneg _),sqrt_sq (norm_nonneg _)]

/-- Solve vector-valued L² moment equations from scalar duals and uniformly visible modes. -/
theorem vector_moments {T : ℝ} (f q : ℕ → ℝ → ℝ) (v : ℕ → H) (a : ℕ → ℝ)
    (hf : ∀ n, Continuous (f n)) (hq : ∀ n, Continuous (q n))
    (hd : ∀ m n, (∫ t in Ioc 0 T, q n t * f m t) = if m = n then 1 else 0)
    (hs : Summable fun n => √(∫ t in Ioc 0 T, q n t ^ 2))
    {δ M : ℝ} (hp : 0 < δ) (hv : ∀ n, δ ≤ ‖v n‖) (ha : ∀ n, |a n| ≤ M) :
    ∃ u : Lp H 2 (volume.restrict (Ioc 0 T)),
      ∀ m, (∫ t in Ioc 0 T, f m t * inner ℝ (v m) (u t)) = a m := by
  let V := fun m => (profile_memLp (T := T) (hf m) (v m)).toLp _
  let W := fun n => (‖v n‖^2)⁻¹ • (profile_memLp (T := T) (hq n) (v n)).toLp _
  have hpos (n : ℕ) := hp.trans_le (hv n)
  have hdual (m n : ℕ) : inner ℝ (V m) (W n) = if m = n then 1 else 0 := by
    unfold V W
    rw [real_inner_smul_right,L2.inner_def]
    have he : (∫ t in Ioc 0 T, inner ℝ (V m t)
        (((profile_memLp (T := T) (hq n) (v n)).toLp _) t)) =
        ∫ t in Ioc 0 T, q n t * f m t * inner ℝ (v m) (v n) := by
      apply integral_congr_ae
      filter_upwards [(profile_memLp (T := T) (hf m) (v m)).coeFn_toLp,
        (profile_memLp (T := T) (hq n) (v n)).coeFn_toLp] with t hm hn
      unfold V
      rw [hm,hn,real_inner_smul_left,real_inner_smul_right]
      ring
    unfold V at he
    rw [he,integral_mul_const,hd]
    split
    · subst n
      rw [one_mul,real_inner_self_eq_norm_sq,inv_mul_cancel₀ (pow_ne_zero _ (hpos m).ne')]
    · ring
  have hsum : Summable fun n => |a n| * ‖W n‖ := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (hs.mul_left (M/δ))
    intro n
    unfold W
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (sq_nonneg ‖v n‖),profile_norm (hq n)]
    have e := div_le_div₀ ((abs_nonneg _).trans (ha n)) (ha n) hp (hv n)
    convert mul_le_mul_of_nonneg_right e (sqrt_nonneg (∫ t in Ioc 0 T, q n t ^ 2)) using 1
    have := hpos n
    field_simp
  obtain ⟨u,hu,_⟩ := moment_synthesis V W a hdual hsum
  refine ⟨u,fun m => ?_⟩
  rw [← hu m,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(profile_memLp (T := T) (hf m) (v m)).coeFn_toLp] with t ht
  unfold V
  rw [ht,real_inner_smul_left]

end PDEControl.Duality
