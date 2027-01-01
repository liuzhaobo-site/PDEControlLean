/- Modified by PDEControlLean. Includes adapted material. See NOTICE.md for attribution and changes. -/
module
public import PDEControl.Duality.LocalMass
public import PDEControl.Duality.HeatMoments
public import PDEControl.NS.HilbertCut
public import PDEControl.Duality.Bochner

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set Real Filter Papers.arxiv_2008_02094 PDEControl.NS.Cutoff
open scoped Topology RealInnerProductSpace

/-- Heat multiplier, with identity extension for negative times. -/
def heatWeight (t : ℝ) (n : ℕ) := exp (-heatRate n * max t 0)

/-- Dirichlet heat evolution on the entire real L² space of (0,π). -/
def sineHeat (t : ℝ) (x : HeatState) : HeatState :=
  ∑' n, (heatWeight t n * ⟪sineBasis n,x⟫) • sineBasis n

/-- The scalar multiplier is positive and contractive. -/
theorem heat_weight_bounds (t : ℝ) (n : ℕ) : heatWeight t n ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (le_max_right _ _))⟩

/-- Strong convergence of the sine series for arbitrary L² data. -/
theorem sine_heat_sum (t : ℝ) (x : HeatState) :
    HasSum (fun n => (heatWeight t n * ⟪sineBasis n,x⟫) • sineBasis n) (sineHeat t x) := by
  apply Summable.hasSum
  apply (sineBasis.orthonormal.orthogonalFamily.summable_iff_norm_sq_summable
    (fun n => heatWeight t n * ⟪sineBasis n,x⟫)).mpr
  simp only [Real.norm_eq_abs,sq_abs,mul_pow]
  exact weighted_energy_summable (spectralEnergy sineBasis x) (fun n => heatWeight t n ^ 2)
    (spectralEnergy_summable _ _) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun n => pow_le_one₀ (heat_weight_bounds t n).1 (heat_weight_bounds t n).2)

/-- Fourier coefficient of the heat flow, adapted from the Google heat semigroup proof. -/
theorem sine_heat_coeff (t : ℝ) (x : HeatState) (k : ℕ) :
    ⟪sineBasis k,sineHeat t x⟫ = heatWeight t k * ⟪sineBasis k,x⟫ := by
  have h := (sine_heat_sum t x).mapL (innerSL ℝ (sineBasis k))
  have g : HasSum (fun n : ℕ => if k = n then heatWeight t k * ⟪sineBasis k,x⟫ else 0)
      (heatWeight t k * ⟪sineBasis k,x⟫) := hasSum_ite_eq' k _
  apply HasSum.unique _ g
  convert h using 1
  case e'_6 => exact (innerSL_apply_apply ..).symm
  funext n
  simp only [innerSL_apply_apply,inner_smul_right,orthonormal_iff_ite.1 sineBasis.orthonormal k n]
  split_ifs with hkn
  · subst n; simp
  · simp

/-- Equality in the state space follows from equality of all sine moments. -/
theorem sine_ext {x y : HeatState} (h : ∀ n, ⟪sineBasis n,x⟫ = ⟪sineBasis n,y⟫) : x = y := by
  apply sineBasis.repr.injective
  ext n
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,h]

/-- No evolution takes place before time zero in the extended flow. -/
theorem sine_heat_initial {t : ℝ} (ht : t ≤ 0) (x : HeatState) : sineHeat t x = x := by
  apply sine_ext
  intro n
  simp [sine_heat_coeff,heatWeight,max_eq_right ht]

/-- Semigroup law on nonnegative times. -/
theorem sine_heat_add {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : HeatState) :
    sineHeat (t+s) x = sineHeat t (sineHeat s x) := by
  apply sine_ext
  intro n
  simp only [sine_heat_coeff,heatWeight,max_eq_left ht,max_eq_left hs,
    max_eq_left (add_nonneg ht hs),mul_add,exp_add,mul_assoc]

/-- Energy contraction at all times. -/
theorem sine_heat_bound (t : ℝ) (x : HeatState) : ‖sineHeat t x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← spectralEnergy_tsum sineBasis,← spectralEnergy_tsum sineBasis x]
  apply (spectralEnergy_summable _ _).tsum_le_tsum _ (spectralEnergy_summable _ _)
  intro n
  change ⟪sineBasis n,sineHeat t x⟫ ^ 2 ≤ ⟪sineBasis n,x⟫ ^ 2
  rw [sine_heat_coeff,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (heat_weight_bounds t n).1 (heat_weight_bounds t n).2)

/-- Strong continuity follows by dominated convergence of the squared coefficients. -/
theorem sine_heat_continuous (x : HeatState) : Continuous fun t => sineHeat t x := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_zero_of_norm_sq_zero
  simp only [norm_norm,← spectralEnergy_tsum sineBasis]
  change Tendsto (fun t => ∑' n, ⟪sineBasis n,sineHeat t x - sineHeat s x⟫ ^ 2) (𝓝 s) (𝓝 0)
  simp only [inner_sub_right,
    sine_heat_coeff,← sub_mul, mul_pow]
  apply weighted_energy_tsum_zero (𝓝 s) (spectralEnergy sineBasis x)
    (fun t n => (heatWeight t n - heatWeight s n)^2) (spectralEnergy_summable _ _)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
  · intro t n
    obtain ⟨h1,h2⟩ := heat_weight_bounds t n
    obtain ⟨h3,h4⟩ := heat_weight_bounds s n
    nlinarith
  · intro n
    have hc : Continuous fun t => (heatWeight t n - heatWeight s n)^2 := by unfold heatWeight; fun_prop
    simpa using hc.tendsto s

/-- Joint continuity of the heat flow in time and L² state. -/
theorem sine_heat_joint : Continuous (fun z : ℝ × HeatState => sineHeat z.1 z.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1 _ sine_heat_continuous
  intro t
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have e : sineHeat t x - sineHeat t y = sineHeat t (x-y) := by
    apply sine_ext
    intro n
    simp only [inner_sub_right,sine_heat_coeff,mul_sub]
  simp only [NNReal.coe_one,one_mul,dist_eq_norm,e]
  exact sine_heat_bound _ _

end PDEControl.Duality
