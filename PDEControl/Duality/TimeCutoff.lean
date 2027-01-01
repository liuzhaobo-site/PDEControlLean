module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open Set MeasureTheory
open scoped ContDiff
variable {a b : ℝ}

/-- A smooth switch from one to zero on an arbitrary time window with a < b. -/
def timeCutoff (a b t : ℝ) : ℝ := Real.smoothTransition ((b-t)/(b-a))

/-- Smoothness of the time cutoff. -/
theorem timeCutoff_smooth (a b : ℝ) : ContDiff ℝ ∞ (timeCutoff a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The cutoff is a convex weight. -/
theorem timeCutoff_range (a b t : ℝ) : timeCutoff a b t ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Later times have smaller cutoff weight. -/
theorem timeCutoff_antitone (h : a < b) : Antitone (timeCutoff a b) :=
  fun _ _ hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left hxy b) (sub_nonneg.mpr h.le))

/-- The input is unchanged before the switch. -/
theorem timeCutoff_left (h : a < b) {t : ℝ} (ht : t ≤ a) : timeCutoff a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr h)).2 (sub_le_sub_left ht b))

/-- The input vanishes after the switch. -/
theorem timeCutoff_right (h : a < b) {t : ℝ} (ht : b ≤ t) : timeCutoff a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht) (sub_nonneg.mpr h.le))

/-- Exact L1 derivative mass for any decreasing C1 switch on a covering interval. -/
theorem switch_mass {χ : ℝ → ℝ} (hc : ContDiff ℝ 1 χ) (hd : Antitone χ)
    (h : a ≤ b) (ha : χ a = 1) (hb : χ b = 0) :
    (∫ t in Icc a b, |deriv χ t|) = 1 := by
  have D : (fun t => |deriv χ t|) = fun t => -deriv χ t :=
    funext fun _ => abs_of_nonpos hd.deriv_nonpos
  have F := intervalIntegral.integral_deriv_eq_sub
    (f := χ) (a := a) (b := b) (fun t _ => hc.differentiable (by simp) t)
    ((hc.continuous_deriv le_rfl).intervalIntegrable a b)
  rw [D, integral_neg, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
    F, ha, hb, zero_sub, neg_neg]

/-- Switching a bounded forcing costs at most its uniform bound in L1. -/
theorem switch_cost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : ℝ → ℝ} (hc : ContDiff ℝ 1 χ) (hd : Antitone χ)
    (h : a ≤ b) (ha : χ a = 1) (hb : χ b = 0)
    {F : ℝ → E} (hf : ContinuousOn F (Icc a b)) {M : ℝ}
    (hm : ∀ t ∈ Icc a b, ‖F t‖ ≤ M) :
    (∫ t in Icc a b, ‖deriv χ t • F t‖) ≤ M := by
  have d : ContinuousOn (deriv χ) (Icc a b) := (hc.continuous_deriv le_rfl).continuousOn
  have H := setIntegral_mono_on (μ := volume) ((d.smul hf).norm.integrableOn_compact isCompact_Icc)
    ((d.abs.mul (continuousOn_const (c := M))).integrableOn_compact isCompact_Icc)
    measurableSet_Icc (fun t ht => by
      change ‖deriv χ t • F t‖ ≤ |deriv χ t| * M
      simpa only [norm_smul, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_left (hm t ht) (abs_nonneg (deriv χ t)))
  change _ ≤ ∫ t in Icc a b, |deriv χ t| * M at H
  rwa [integral_mul_const, switch_mass hc hd h ha hb, one_mul] at H

/-- The cost estimate is independent of the position and width of the transition. -/
theorem timeCutoff_cost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : ℝ} (hs : s ≤ a) (h : a < b) (ht : b ≤ t)
    {F : ℝ → E} (hf : ContinuousOn F (Icc s t)) {M : ℝ}
    (hm : ∀ r ∈ Icc s t, ‖F r‖ ≤ M) :
    (∫ r in Icc s t, ‖deriv (timeCutoff a b) r • F r‖) ≤ M :=
  switch_cost ((timeCutoff_smooth a b).of_le (by simp)) (timeCutoff_antitone h)
    (hs.trans (h.le.trans ht)) (timeCutoff_left h hs) (timeCutoff_right h ht) hf hm
end PDEControl.Duality
