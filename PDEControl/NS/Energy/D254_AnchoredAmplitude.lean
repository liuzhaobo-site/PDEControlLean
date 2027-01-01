/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D249_EnergyIntegrable
public import PDEControl.NS.Energy.D252_MeanBound
public import PDEControl.NS.Energy.D253_ShiftedSquares
public import PDEControl.NS.Energy.D209_EnergyBound
public import PDEControl.NS.Energy.D231_UniformAmplitude
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory Filter
set_option autoImplicit false

/-- D11 + D12 applied to the actual energy z ↦ ‖u z - u r‖².
    The anchor is any good time whose square lies below the mean square. -/
theorem d13_anchored_amplitude
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b M : ℝ} (hab : a < b) (u : ℝ → H)
    (hw : d13WeakContinuousOn u (Icc a b))
    (hM : ∀ x ∈ Icc a b, ‖u x‖ ≤ M)
    (F G : ℝ → ℝ) (P : ℝ → Prop)
    (hF : IntegrableOn F (Ioc a b) volume)
    (hG : IntegrableOn G (Ioc a b) volume)
    (hF2 : IntegrableOn (fun x => F x ^ 2) (Ioc a b) volume)
    (hG2 : IntegrableOn (fun x => G x ^ 2) (Ioc a b) volume)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x)
    (hP : ∀ᵐ x ∂(volume.restrict (Ioc a b)), P x)
    (htest : d13TestEstimate a b u F G P)
    {r : ℝ} (hr : r ∈ Icc a b) (hPr : P r)
    (hrgood : (b-a)*F r ^ 2 ≤ ∫ x in Ioc a b, F x ^ 2) :
    ∀ z ∈ Icc a b,
      d13DistanceSq u (u r) z ≤
        16*(∫ x in Ioc a b, F x ^ 2+G x ^ 2) := by
  let E : ℝ → ℝ := d13DistanceSq u (u r)
  let F' : ℝ → ℝ := fun x => F x+F r
  let Q : ℝ := ∫ x in Ioc a b, F x ^ 2+G x ^ 2
  have hEi : IntegrableOn E (Ioc a b) volume :=
    d13_distanceSq_integrable hab.le hw hM (u r)
  have hlsc : LowerSemicontinuousOn E (Icc a b) :=
    d13_distanceSq_lsc hw (u r)
  have hF'i : IntegrableOn (fun x => F' x ^ 2) (Ioc a b) volume :=
    d13_shifted_square_integrable hab.le hF hF2
  have hq : 0 ≤ Q := by
    exact integral_nonneg (fun x => add_nonneg (sq_nonneg (F x)) (sq_nonneg (G x)))
  have hmean := d13_distanceSq_mean_bound hab hG hF2 hG2 hFn hGn
    hP htest hr hPr hEi hrgood
  have hmean' : (∫ z in Ioc a b, E z) ≤ (b-a)*(8*Q) := by
    apply hmean.trans
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab.le)
    dsimp only [Q]
    rw [integral_add hF2 hG2]
    have hA : 0 ≤ ∫ x in Ioc a b, F x ^ 2 :=
      integral_nonneg (fun x => sq_nonneg (F x))
    have hB : 0 ≤ ∫ x in Ioc a b, G x ^ 2 :=
      integral_nonneg (fun x => sq_nonneg (G x))
    linarith
  have henergy : ∀ s t : ℝ, P s → P t → a ≤ s → s ≤ t → t ≤ b →
      |E t-E s| ≤ (F' s+F' t)*(∫ x in Ioc s t, G x) :=
    d13_distanceSq_oscillation htest hr hPr
  have hbudget : (∫ x in Ioc a b, 2*(F' x)^2+G x ^ 2) ≤ 8*Q :=
    d13_shifted_budget_bound hab.le hF hF2 hG2 hrgood
  have hosc := d12_uniform_window_amplitude hEi hF'i hG2 hG
    hP henergy hbudget
  have hbound := d11_energy_pointwise_bound a b E (8*Q) hab
    (mul_nonneg (by norm_num) hq) hEi
    (fun x _ => sq_nonneg ‖u x-u r‖) hlsc hmean' hosc
  intro z hz
  have h := hbound z hz
  change d13DistanceSq u (u r) z ≤ 2*(8*Q) at h
  change d13DistanceSq u (u r) z ≤ 16*Q
  linarith

end PDEControl.NS.Energy
