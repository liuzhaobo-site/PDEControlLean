/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.UrysohnsLemma
public section

open Filter Set Topology
open scoped BoundedContinuousFunction NNReal

namespace MeasureTheory

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [HasOuterApproxClosed X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f g : X → E}

/-- **Integrable functions are determined by their integrals against bounded continuous
functions.** If `f` is integrable and `∫ x, φ x • f x ∂μ = 0` for every bounded continuous
`φ : X → ℝ`, then `f = 0` almost everywhere. -/
theorem Integrable.ae_eq_zero_of_forall_integral_smul_eq_zero (hf : Integrable f μ)
    (h : ∀ φ : X →ᵇ ℝ, ∫ x, φ x • f x ∂μ = 0) : f =ᵐ[μ] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf fun F hF ↦ ?_
  -- The real-valued versions of the continuous approximations of the indicator of `F`.
  let φ (n : ℕ) : X →ᵇ ℝ := (hF.apprSeq n).comp _ NNReal.isometry_coe.lipschitzWith
  have hφ (n : ℕ) (x : X) : φ n x = hF.apprSeq n x := rfl
  have hlim : Tendsto (fun n ↦ ∫ x, φ n x • f x ∂μ) atTop (𝓝 (∫ x in F, f x ∂μ)) := by
    rw [← integral_indicator hF.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
      (fun n ↦ (φ n).continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable) hf.norm
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [norm_smul, hφ, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (NNReal.coe_le_one.2 (HasOuterApproxClosed.apprSeq_apply_le_one hF n x))
    · have hx := (NNReal.continuous_coe.tendsto _).comp
        (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hF) x)
      by_cases hxF : x ∈ F
      · simpa [hφ, hxF] using hx.smul_const (f x)
      · simpa [hφ, hxF] using hx.smul_const (f x)
  simp only [h] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds
section DenseSpan

variable {X 𝕜 E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] {f : X → E}

/-- **Integrals against a dense family of test functions.** On a compact space, if `f` is
integrable and `∫ x, φ x • f x ∂μ = 0` for every `φ` in a set `S` of continuous `𝕜`-valued
functions whose span is uniformly dense, then the same holds for every continuous `φ`: integration
against `f` is an `E`-valued continuous linear map on `C(X, 𝕜)` of norm at most `‖f‖₁`, so it
vanishes on the closure of the span of `S`. -/
theorem Integrable.integral_smul_eq_zero_of_span_closure_eq_top (hf : Integrable f μ)
    {S : Set C(X, 𝕜)} (hS : (Submodule.span 𝕜 S).topologicalClosure = ⊤)
    (h : ∀ φ ∈ S, ∫ x, φ x • f x ∂μ = 0) (φ : C(X, 𝕜)) : ∫ x, φ x • f x ∂μ = 0 := by
  have hint (φ : C(X, 𝕜)) : Integrable (fun x ↦ φ x • f x) μ :=
    hf.bdd_smul ‖φ‖ φ.continuous.aestronglyMeasurable_of_compactSpace
      (ae_of_all _ φ.norm_coe_le_norm)
  -- Integration against `f`, as an `E`-valued continuous linear map on `C(X, 𝕜)`.
  let L : C(X, 𝕜) →ₗ[𝕜] E :=
    { toFun := fun φ ↦ ∫ x, φ x • f x ∂μ
      map_add' := fun φ ψ ↦ by
        simp only [add_apply, add_smul]
        exact integral_add (hint φ) (hint ψ)
      map_smul' := fun c φ ↦ by
        simp only [smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact MeasureTheory.integral_smul c _ }
  let Lc := L.mkContinuous (∫ x, ‖f x‖ ∂μ) fun φ ↦ by
    refine (norm_integral_le_of_norm_le (hf.norm.const_mul ‖φ‖) (ae_of_all _ fun x ↦ ?_)).trans_eq
      (by rw [integral_const_mul, mul_comm])
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm x) (norm_nonneg _)
  have hLc (φ : C(X, 𝕜)) : Lc φ = ∫ x, φ x • f x ∂μ := by
    simp [Lc, L]
  -- It vanishes on `S`, hence everywhere, since the span of `S` is dense.
  have hL0 : Lc = 0 :=
    ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hS) fun ψ hψ ↦ by
      rw [hLc, h ψ hψ, zero_apply]
  rw [← hLc, hL0, zero_apply]

end DenseSpan
end MeasureTheory
