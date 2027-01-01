/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.Coordinates
public import PDEControl.Domain.D.Tonelli
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Scalar squares on a countable spectral index set. In both directions
the series is justified before its real-valued sum is used. -/
namespace NoSlip.Series
noncomputable section
open NoSlip.Form Filter Set MeasureTheory
open scoped RealInnerProductSpace ENNReal Topology
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : Measure ℝ} {q : ι → ℝ → ℝ}

def density (q : ι → ℝ → ℝ) (t : ℝ) : ℝ≥0∞ := ∑' i, ENNReal.ofReal ((q i t)^2)

def cost (μ : Measure ℝ) (q : ι → ℝ → ℝ) (i : ι) := ∫ t, (q i t)^2 ∂μ

theorem square_int {x : ℝ → ℝ} (hx : MemLp x 2 μ) : Integrable (fun t => (x t)^2) μ := by
  simpa only [Real.norm_eq_abs,sq_abs] using
    (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx

theorem square_meas {x : ℝ → ℝ} (hx : MemLp x 2 μ) :
    AEMeasurable (fun t => ENNReal.ofReal ((x t)^2)) μ :=
  (square_int hx).aestronglyMeasurable.aemeasurable.ennreal_ofReal

variable [Countable ι]

theorem density_cost (hh : ∀ i, MemLp (q i) 2 μ) :
    (∫⁻ t, density q t ∂μ) = ∑' i, ENNReal.ofReal (cost μ q i) := by
  unfold density
  rw [lintegral_tsum (fun i => square_meas (hh i))]
  apply tsum_congr
  intro i
  exact (ofReal_integral_eq_lintegral_ofReal (square_int (hh i))
    (Eventually.of_forall fun _ => sq_nonneg _)).symm

theorem finite_density (hh : ∀ i, MemLp (q i) 2 μ) :
    (∫⁻ t, density q t ∂μ) ≠ ⊤ ↔ Summable (cost μ q) := by
  rw [density_cost hh]
  exact (Kinematic.summable_iff_ennreal_sum_finite _ (fun _ =>
    integral_nonneg fun _ => sq_nonneg _)).symm

theorem summable_ae (hh : ∀ i, MemLp (q i) 2 μ) (hs : Summable (cost μ q)) :
    ∀ᵐ t ∂μ, Summable (fun i => (q i t)^2) := by
  have hm : AEMeasurable (density q) μ := AEMeasurable.tsum fun i => square_meas (hh i)
  filter_upwards [ae_lt_top' hm ((finite_density hh).mpr hs)] with t ht
  exact Kinematic.summable_of_ennreal_sum_finite _ (fun _ => sq_nonneg _) ht.ne

theorem cost_sum (hh : ∀ i, MemLp (q i) 2 μ) (hs : Summable (cost μ q)) :
    HasSum (cost μ q) (∫ t, ∑' i, (q i t)^2 ∂μ) := by
  apply hasSum_integral_of_summable_integral_norm (F := fun i t => (q i t)^2)
    (fun i => square_int (hh i))
  simp only [Real.norm_eq_abs,abs_pow,sq_abs]
  exact hs

end
end NoSlip.Series
