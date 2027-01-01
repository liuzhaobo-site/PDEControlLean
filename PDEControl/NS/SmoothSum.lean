/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace PDEControl.NS.FlatControl

noncomputable section

open Set Filter Function Asymptotics
open scoped Topology ContDiff BigOperators

section SmoothSeries

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [CompleteSpace F]

variable {f : ℕ → E → F}
variable {v : ℕ → ℕ → ℝ}

-- ============================================================

-- ============================================================

theorem derivative_summable
    (hv : ∀ m : ℕ, Summable (v m))
    (hb : ∀ (m n : ℕ) (x : E),
      ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n)
    (m : ℕ) (x : E) :
    Summable (fun n => iteratedFDeriv ℝ m (f n) x) :=
  (hv m).of_norm_bounded (fun n => hb m n x)

theorem value_summable
    (hv : ∀ m : ℕ, Summable (v m))
    (hb : ∀ (m n : ℕ) (x : E),
      ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n)
    (x : E) :
    Summable (fun n => f n x) := by
  refine (hv 0).of_norm_bounded ?_
  intro n
  simpa only [norm_iteratedFDeriv_zero] using hb 0 n x

-- ============================================================

-- ============================================================

theorem smooth_tsum
    (hf : ∀ n : ℕ, ContDiff ℝ ∞ (f n))
    (hv : ∀ m : ℕ, Summable (v m))
    (hb : ∀ (m n : ℕ) (x : E),
      ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n) :
    ContDiff ℝ ∞ (fun x : E => ∑' n, f n x) := by
  exact contDiff_tsum
    (N := (⊤ : ℕ∞)) (v := v)
    hf
    (fun m _ => hv m)
    (fun m n x _ => hb m n x)

-- ============================================================

-- ============================================================

theorem derivative_tsum
    (hf : ∀ n : ℕ, ContDiff ℝ ∞ (f n))
    (hv : ∀ m : ℕ, Summable (v m))
    (hb : ∀ (m n : ℕ) (x : E),
      ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n)
    (m : ℕ) :
    iteratedFDeriv ℝ m (fun x : E => ∑' n, f n x) =
      (fun x => ∑' n, iteratedFDeriv ℝ m (f n) x) := by
  exact iteratedFDeriv_tsum
    (N := (⊤ : ℕ∞)) (v := v)
    hf
    (fun j _ => hv j)
    (fun j n x _ => hb j n x)
    (k := m) le_top

theorem derivative_tsum_at
    (hf : ∀ n : ℕ, ContDiff ℝ ∞ (f n))
    (hv : ∀ m : ℕ, Summable (v m))
    (hb : ∀ (m n : ℕ) (x : E),
      ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n)
    (m : ℕ) (x : E) :
    iteratedFDeriv ℝ m (fun y : E => ∑' n, f n y) x =
      ∑' n, iteratedFDeriv ℝ m (f n) x :=
  congrFun (derivative_tsum hf hv hb m) x

-- ============================================================

-- ============================================================

theorem derivative_uniform_convergence
    (hf : ∀ n : ℕ, ContDiff ℝ ∞ (f n))
    (hv : ∀ m : ℕ, Summable (v m))
    (hb : ∀ (m n : ℕ) (x : E),
      ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n)
    (m : ℕ) :
    TendstoUniformly
      (fun N : ℕ => fun x : E =>
        ∑ n ∈ Finset.range N, iteratedFDeriv ℝ m (f n) x)
      (iteratedFDeriv ℝ m (fun x : E => ∑' n, f n x))
      atTop := by
  rw [derivative_tsum hf hv hb m]
  exact tendstoUniformly_tsum_nat (hv m)
    (fun n x => hb m n x)

theorem derivative_norm_bound
    (hf : ∀ n : ℕ, ContDiff ℝ ∞ (f n))
    (hv : ∀ m : ℕ, Summable (v m))
    (hb : ∀ (m n : ℕ) (x : E),
      ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n)
    (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m
      (fun y : E => ∑' n, f n y) x‖ ≤ ∑' n, v m n := by
  rw [derivative_tsum_at hf hv hb m x]
  exact tsum_of_norm_bounded (hv m).hasSum
    (fun n => hb m n x)

-- ============================================================

-- ============================================================

omit [CompleteSpace F] in

theorem derivative_zero_of_locally_zero
    {u : E → F} {x₀ : E}
    (hu : u =ᶠ[𝓝 x₀] (0 : E → F))
    (m : ℕ) :
    iteratedFDeriv ℝ m u x₀ = 0 := by
  have he := (hu.iteratedFDeriv ℝ m).eq_of_nhds
  simpa only [iteratedFDeriv_zero, Pi.zero_apply] using he

theorem tsum_flat_at
    (hf : ∀ n : ℕ, ContDiff ℝ ∞ (f n))
    (hv : ∀ m : ℕ, Summable (v m))
    (hb : ∀ (m n : ℕ) (x : E),
      ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n)
    (x₀ : E)
    (hflat : ∀ n : ℕ, f n =ᶠ[𝓝 x₀] (0 : E → F)) :
    ∀ m : ℕ,
      iteratedFDeriv ℝ m
        (fun x : E => ∑' n, f n x) x₀ = 0 := by
  intro m
  rw [derivative_tsum_at hf hv hb m x₀]
  have hz : ∀ n : ℕ, iteratedFDeriv ℝ m (f n) x₀ = 0 :=
    fun n => derivative_zero_of_locally_zero (hflat n) m
  simp only [hz, tsum_zero]

theorem tsum_flat_of_flat_terms
    (hf : ∀ n : ℕ, ContDiff ℝ ∞ (f n))
    (hv : ∀ m : ℕ, Summable (v m))
    (hb : ∀ (m n : ℕ) (x : E),
      ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n)
    (x₀ : E)
    (hflat : ∀ m n : ℕ,
      iteratedFDeriv ℝ m (f n) x₀ = 0) :
    ∀ m : ℕ,
      iteratedFDeriv ℝ m
        (fun x : E => ∑' n, f n x) x₀ = 0 := by
  intro m
  rw [derivative_tsum_at hf hv hb m x₀]
  simp only [hflat, tsum_zero]

-- ============================================================

-- ============================================================

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in

theorem tsum_zero_outside
    {K : Set E}
    (hs : ∀ n : ℕ, Function.support (f n) ⊆ K)
    {x : E} (hx : x ∉ K) :
    (∑' n, f n x) = 0 := by
  classical
  have hz : ∀ n : ℕ, f n x = 0 := by
    intro n
    by_contra hn
    exact hx (hs n
      (show x ∈ Function.support (f n) from hn))
  simp only [hz, tsum_zero]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
theorem support_tsum_subset
    {K : Set E}
    (hs : ∀ n : ℕ, Function.support (f n) ⊆ K) :
    Function.support (fun x : E => ∑' n, f n x) ⊆ K := by
  classical
  intro x hx
  by_contra hK
  exact
    (show (∑' n, f n x) ≠ 0 from hx)
      (tsum_zero_outside hs hK)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
theorem tsupport_tsum_subset
    {K : Set E}
    (hK : IsClosed K)
    (hs : ∀ n : ℕ, Function.support (f n) ⊆ K) :
    tsupport (fun x : E => ∑' n, f n x) ⊆ K := by
  change closure
    (Function.support (fun x : E => ∑' n, f n x)) ⊆ K
  exact closure_minimal (support_tsum_subset hs) hK

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
theorem tsum_hasCompactSupport
    {K : Set E}
    (hK : IsCompact K)
    (hs : ∀ n : ℕ, Function.support (f n) ⊆ K) :
    HasCompactSupport (fun x : E => ∑' n, f n x) := by
  change IsCompact
    (closure (Function.support (fun x : E => ∑' n, f n x)))
  exact hK.of_isClosed_subset isClosed_closure
    (tsupport_tsum_subset hK.isClosed hs)

omit [CompleteSpace F] in
theorem derivative_tsupport_subset
    {K : Set E}
    (hK : IsCompact K)
    (hs : ∀ n : ℕ, Function.support (f n) ⊆ K)
    (m : ℕ) :
    tsupport
      (iteratedFDeriv ℝ m (fun x : E => ∑' n, f n x)) ⊆ K :=
  (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) m).trans
    (tsupport_tsum_subset hK.isClosed hs)

-- ============================================================

-- ============================================================

theorem smooth_compact_flat_tsum
    (hf : ∀ n : ℕ, ContDiff ℝ ∞ (f n))
    (hv : ∀ m : ℕ, Summable (v m))
    (hb : ∀ (m n : ℕ) (x : E),
      ‖iteratedFDeriv ℝ m (f n) x‖ ≤ v m n)
    (K : Set E)
    (hK : IsCompact K)
    (hs : ∀ n : ℕ, Function.support (f n) ⊆ K)
    (x₀ : E)
    (hflat : ∀ n : ℕ, f n =ᶠ[𝓝 x₀] (0 : E → F)) :
    ContDiff ℝ ∞ (fun x : E => ∑' n, f n x) ∧
    HasCompactSupport (fun x : E => ∑' n, f n x) ∧
    tsupport (fun x : E => ∑' n, f n x) ⊆ K ∧
    (∀ m : ℕ,
      iteratedFDeriv ℝ m
        (fun x : E => ∑' n, f n x) x₀ = 0) ∧
    (∀ (m : ℕ) (x : E),
      iteratedFDeriv ℝ m
        (fun y : E => ∑' n, f n y) x =
          ∑' n, iteratedFDeriv ℝ m (f n) x) := by
  exact ⟨smooth_tsum hf hv hb,
    tsum_hasCompactSupport hK hs,
    tsupport_tsum_subset hK.isClosed hs,
    tsum_flat_at hf hv hb x₀ hflat,
    derivative_tsum_at hf hv hb⟩

end SmoothSeries

-- ============================================================

-- ============================================================

theorem summable_exp_poly_sub_geom
    (C a r : ℝ) (k : ℕ)
    (ha : 0 < a) (hr : 1 < r) :
    Summable (fun n : ℕ =>
      Real.exp (C * ((n : ℝ) + 1) ^ k - a * r ^ n)) := by

  let D : ℝ := |C| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hCD : C ≤ D := by
    dsimp [D]
    linarith [le_abs_self C]
  have hr0 : 0 < r := by linarith

  have hp :
      ∀ᶠ n : ℕ in atTop,
        ‖(n : ℝ) ^ k‖ ≤
          (a / (2 * D * r)) * ‖r ^ n‖ :=
    (isLittleO_pow_const_const_pow_of_one_lt
      (R := ℝ) k hr).def (by positivity)

  have hn :
      ∀ᶠ n : ℕ in atTop,
        ‖(n : ℝ)‖ ≤ (a / 2) * ‖r ^ n‖ :=
    (isLittleO_coe_const_pow_of_one_lt
      (R := ℝ) hr).def (by positivity)

  obtain ⟨N, hN⟩ := eventually_atTop.1 hp

  refine Real.summable_exp_neg_nat.of_norm_bounded_eventually_nat ?_

  filter_upwards [eventually_ge_atTop N, hn] with n hnN hlin

  have hpoly := hN (n + 1) (hnN.trans (Nat.le_succ n))

  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (pow_nonneg hr0.le _),
      Nat.cast_succ, pow_succ r n] at hpoly

  rw [Real.norm_of_nonneg (Nat.cast_nonneg n),
      Real.norm_of_nonneg (pow_nonneg hr0.le n)] at hlin

  have hterm :
      C * ((n : ℝ) + 1) ^ k ≤ (a / 2) * r ^ n := by
    calc
      _ ≤ D * ((n : ℝ) + 1) ^ k :=
        mul_le_mul_of_nonneg_right hCD (by positivity)
      _ ≤ D * ((a / (2 * D * r)) * (r ^ n * r)) :=
        mul_le_mul_of_nonneg_left hpoly hD.le
      _ = (a / 2) * r ^ n := by
        field_simp [ne_of_gt hD, ne_of_gt hr0]

  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  linarith only [hterm, hlin]

-- ============================================================

-- ============================================================

theorem summable_paper_majorant
    (A C₀ : ℝ) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) :
    Summable (fun n : ℕ =>
      Real.exp (-(n : ℝ) ^ 18 / 100 +
        A * (n : ℝ) ^ 17 + C₀ * (n : ℝ) ^ 16)) := by

  obtain ⟨N, hN⟩ := exists_nat_gt (100 * (A + C₀ + 1))

  refine Real.summable_exp_neg_nat.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop N] with n hn

  have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx : 100 * (A + C₀ + 1) ≤ (n : ℝ) :=
    hN.le.trans hn'
  have hx1 : 1 ≤ (n : ℝ) := by linarith
  have hx0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n

  have hp16 : 1 ≤ (n : ℝ) ^ 16 := by
    simpa only [one_pow] using
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hx1 16)

  have hp : (n : ℝ) ^ 16 ≤ (n : ℝ) ^ 17 := by
    rw [show (17 : ℕ) = 16 + 1 by decide, pow_succ]
    calc
      (n : ℝ) ^ 16 = (n : ℝ) ^ 16 * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx1 (by positivity)

  have hp' : (n : ℝ) ≤ (n : ℝ) ^ 17 := by
    rw [show (17 : ℕ) = 16 + 1 by decide, pow_succ]
    calc
      (n : ℝ) = 1 * (n : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp16 hx0

  have hlarge :
      (A + C₀ + 1) * (n : ℝ) ^ 17 ≤ (n : ℝ) ^ 18 / 100 := by
    calc
      _ ≤ ((n : ℝ) / 100) * (n : ℝ) ^ 17 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

  have hc := mul_le_mul_of_nonneg_left hp hC₀

  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  linarith only [hlarge, hc, hp']

theorem summable_paper_majorant_mul
    (M A C₀ : ℝ) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) :
    Summable (fun n : ℕ =>
      M * Real.exp (-(n : ℝ) ^ 18 / 100 +
        A * (n : ℝ) ^ 17 + C₀ * (n : ℝ) ^ 16)) :=
  (summable_paper_majorant A C₀ hA hC₀).mul_left M

end

end PDEControl.NS.FlatControl
