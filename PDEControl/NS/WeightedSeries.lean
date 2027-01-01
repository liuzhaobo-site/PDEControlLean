/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr

@[expose] public section

open Set Filter
open scoped Topology BigOperators InnerProductSpace

namespace PDEControl.NS.Cutoff

noncomputable section

set_option maxHeartbeats 2000000

section InfiniteSpectralSeries

variable {ι κ : Type*}

def highWeight (ε eig : ℝ) : ℝ :=
  if ε^2 * eig ≤ 1 then 0 else 1

def lowWeight (ε eig : ℝ) : ℝ :=
  if ε^2 * eig ≤ 1 then ε^2 * eig else 0

theorem highWeight_bounds (ε eig : ℝ) :
    0 ≤ highWeight ε eig ∧ highWeight ε eig ≤ 1 := by
  unfold highWeight
  split_ifs <;> norm_num

theorem lowWeight_bounds
    (ε eig : ℝ) (heig : 0 ≤ eig) :
    0 ≤ lowWeight ε eig ∧ lowWeight ε eig ≤ 1 := by
  unfold lowWeight
  split_ifs with h
  · exact ⟨mul_nonneg (sq_nonneg ε) heig, h⟩
  · norm_num

theorem highWeight_tendsto_zero
    (l : Filter ι)
    (ε : ι → ℝ)
    (hε : Tendsto ε l (𝓝 0))
    (eig : ℝ) :
    Tendsto (fun i => highWeight (ε i) eig) l (𝓝 0) := by

  have hp :
      Tendsto (fun i => (ε i)^2 * eig) l (𝓝 0) := by
    simpa using
      (hε.pow 2).mul
        (tendsto_const_nhds :
          Tendsto (fun _ : ι => eig) l (𝓝 eig))

  have hsmall : ∀ᶠ i in l, (ε i)^2 * eig < 1 :=
    (tendsto_order.mp hp).2 1 zero_lt_one

  apply (tendsto_const_nhds :
    Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0)).congr'

  filter_upwards [hsmall] with i hi
  simp [highWeight, hi.le]

theorem lowWeight_tendsto_zero
    (l : Filter ι)
    (ε : ι → ℝ)
    (hε : Tendsto ε l (𝓝 0))
    (eig : ℝ) :
    Tendsto (fun i => lowWeight (ε i) eig) l (𝓝 0) := by

  have hp :
      Tendsto (fun i => (ε i)^2 * eig) l (𝓝 0) := by
    simpa using
      (hε.pow 2).mul
        (tendsto_const_nhds :
          Tendsto (fun _ : ι => eig) l (𝓝 eig))

  have hsmall : ∀ᶠ i in l, (ε i)^2 * eig < 1 :=
    (tendsto_order.mp hp).2 1 zero_lt_one

  apply hp.congr'
  filter_upwards [hsmall] with i hi
  simp [lowWeight, hi.le]

theorem weighted_energy_summable
    (a m : κ → ℝ)
    (ha : Summable a)
    (ha0 : ∀ k, 0 ≤ a k)
    (hm0 : ∀ k, 0 ≤ m k)
    (hm1 : ∀ k, m k ≤ 1) :
    Summable (fun k => m k * a k) := by

  apply ha.of_norm_bounded
  intro k

  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hm0 k) (ha0 k))]

  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (hm1 k) (ha0 k)

theorem weighted_energy_tsum_le
    (a m : κ → ℝ)
    (ha : Summable a)
    (ha0 : ∀ k, 0 ≤ a k)
    (hm0 : ∀ k, 0 ≤ m k)
    (hm1 : ∀ k, m k ≤ 1) :
    (∑' k, m k * a k) ≤ ∑' k, a k := by

  have hs :=
    weighted_energy_summable a m ha ha0 hm0 hm1

  apply hs.tsum_le_tsum _ ha
  intro k

  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (hm1 k) (ha0 k)

theorem weighted_energy_tsum_zero
    (l : Filter ι)
    (a : κ → ℝ)
    (m : ι → κ → ℝ)
    (ha : Summable a)
    (ha0 : ∀ k, 0 ≤ a k)
    (hm0 : ∀ i k, 0 ≤ m i k)
    (hm1 : ∀ i k, m i k ≤ 1)
    (hlim : ∀ k,
      Tendsto (fun i => m i k) l (𝓝 0)) :
    Tendsto (fun i => ∑' k, m i k * a k) l (𝓝 0) := by

  have hterm (k : κ) :
      Tendsto (fun i => m i k * a k) l (𝓝 0) := by
    simpa using
      (hlim k).mul
        (tendsto_const_nhds :
          Tendsto (fun _ : ι => a k) l (𝓝 (a k)))

  have hdom :
      ∀ᶠ i in l, ∀ k, ‖m i k * a k‖ ≤ a k := by

    apply Filter.Eventually.of_forall
    intro i k

    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hm0 i k) (ha0 k))]

    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hm1 i k) (ha0 k)

  have hh :=
    tendsto_tsum_of_dominated_convergence
      (g := fun _ : κ => (0 : ℝ)) ha hterm hdom

  simpa using hh

theorem infinite_high_energy_zero
    (l : Filter ι)
    (ε : ι → ℝ)
    (eig a : κ → ℝ)
    (hε : Tendsto ε l (𝓝 0))
    (ha : Summable a)
    (ha0 : ∀ k, 0 ≤ a k) :
    Tendsto
      (fun i => ∑' k, highWeight (ε i) (eig k) * a k)
      l (𝓝 0) := by

  apply weighted_energy_tsum_zero l a
    (fun i k => highWeight (ε i) (eig k)) ha ha0
  · intro i k
    exact (highWeight_bounds (ε i) (eig k)).1
  · intro i k
    exact (highWeight_bounds (ε i) (eig k)).2
  · intro k
    exact highWeight_tendsto_zero l ε hε (eig k)

theorem infinite_low_energy_zero
    (l : Filter ι)
    (ε : ι → ℝ)
    (eig a : κ → ℝ)
    (hε : Tendsto ε l (𝓝 0))
    (heig : ∀ k, 0 ≤ eig k)
    (ha : Summable a)
    (ha0 : ∀ k, 0 ≤ a k) :
    Tendsto
      (fun i => ∑' k, lowWeight (ε i) (eig k) * a k)
      l (𝓝 0) := by

  apply weighted_energy_tsum_zero l a
    (fun i k => lowWeight (ε i) (eig k)) ha ha0
  · intro i k
    exact (lowWeight_bounds (ε i) (eig k) (heig k)).1
  · intro i k
    exact (lowWeight_bounds (ε i) (eig k) (heig k)).2
  · intro k
    exact lowWeight_tendsto_zero l ε hε (eig k)

end InfiniteSpectralSeries

theorem real_le_of_sq_le
    {a b : ℝ}
    (_ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (h : a^2 ≤ b^2) :
    a ≤ b := by

  by_contra! hbad

  have hp : 0 < (a - b) * (a + b) :=
    mul_pos (sub_pos.mpr hbad) (by linarith)

  nlinarith only [hp, h]

theorem tendsto_zero_of_norm_sq_zero
    {ι E : Type*}
    [NormedAddCommGroup E]
    (l : Filter ι)
    (f : ι → E)
    (h : Tendsto (fun i => ‖f i‖^2) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by

  apply Metric.tendsto_nhds.mpr
  intro η hη

  have hh :=
    (Metric.tendsto_nhds.mp h) (η^2) (by positivity)

  filter_upwards [hh] with i hi

  have hi' : ‖f i‖^2 < η^2 := by
    simpa only [dist_eq_norm, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖f i‖)] using hi

  rw [dist_eq_norm, sub_zero]

  by_contra! hbad

  have hp :
      0 ≤ (‖f i‖ - η) * (‖f i‖ + η) :=
    mul_nonneg (sub_nonneg.mpr hbad)
      (add_nonneg (norm_nonneg _) hη.le)

  nlinarith only [hp, hi']

end

end PDEControl.NS.Cutoff
