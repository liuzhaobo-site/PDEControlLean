/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.CompactOpen
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

open Set MeasureTheory Bornology

namespace PDEControl.NS.Interchange

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

abbrev CK (K : Type*) [TopologicalSpace K] :=
  C(K, ℂ)

-- ============================================================

-- ============================================================

section Dominated

variable {X : Type*}
variable [TopologicalSpace X] [SecondCountableTopology X]
variable [MeasurableSpace X] [BorelSpace X]

theorem integrable_of_common_bound
    (μ : Measure X)
    (f : X → CK K)
    (B : X → ℝ)
    (hf : Continuous f)
    (hB : Integrable B μ)
    (hbound : ∀ᵐ x ∂μ, ∀ k : K, ‖f x k‖ ≤ B x) :
    Integrable f μ := by
  apply hB.mono hf.stronglyMeasurable.aestronglyMeasurable
  filter_upwards [hbound] with x hx
  apply (ContinuousMap.norm_le (f x) (norm_nonneg (B x))).mpr
  intro k
  calc
    ‖f x k‖ ≤ B x := hx k
    _ ≤ ‖B x‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _

end Dominated

-- ============================================================

-- ============================================================

section Interchange

variable {X : Type*} [MeasurableSpace X]
variable {μ : Measure X}
variable {f : X → CK K}

theorem integrable_eval
    (hf : Integrable f μ) (k : K) :
    Integrable (fun x => f x k) μ := by
  exact
    (ContinuousMap.evalCLM ℂ k :
      CK K →L[ℂ] ℂ).integrable_comp hf

theorem integrable_functional
    (hf : Integrable f μ)
    (L : CK K →L[ℂ] ℂ) :
    Integrable (fun x => L (f x)) μ :=
  L.integrable_comp hf

-- ============================================================

-- ============================================================

theorem integral_eval
    (hf : Integrable f μ)
    (k : K) :
    (∫ x, f x ∂μ) k = ∫ x, f x k ∂μ :=
  ContinuousMap.integral_apply hf k

theorem integral_functional
    (hf : Integrable f μ)
    (L : CK K →L[ℂ] ℂ) :
    (∫ x, L (f x) ∂μ) = L (∫ x, f x ∂μ) :=
  L.integral_comp_comm hf

-- ============================================================

--

-- ============================================================

theorem existsUnique_integral_representation
    (hf : Integrable f μ)
    (L : CK K →L[ℂ] ℂ) :
    ∃! g : CK K,
      (∀ k : K, g k = (∫ x, f x k ∂μ)) ∧
      (∫ x, L (f x) ∂μ) = L g := by
  refine ⟨(∫ x, f x ∂μ), ?_, ?_⟩
  · exact ⟨integral_eval hf, integral_functional hf L⟩
  · intro g hg
    apply ContinuousMap.ext
    intro k
    exact (hg.1 k).trans (integral_eval hf k).symm

theorem integral_functional_of_representation
    (hf : Integrable f μ)
    (L : CK K →L[ℂ] ℂ)
    (g : CK K)
    (hg : ∀ k : K, g k = (∫ x, f x k ∂μ)) :
    (∫ x, L (f x) ∂μ) = L g := by
  have heq : (∫ x, f x ∂μ) = g := by
    apply ContinuousMap.ext
    intro k
    exact (integral_eval hf k).trans (hg k).symm
  rw [integral_functional hf L, heq]

end Interchange

-- ============================================================

-- ============================================================

theorem dominated_integral_interchange
    {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X)
    (f : X → CK K)
    (B : X → ℝ)
    (L : CK K →L[ℂ] ℂ)
    (hf : Continuous f)
    (hB : Integrable B μ)
    (hbound : ∀ᵐ x ∂μ, ∀ k : K, ‖f x k‖ ≤ B x) :
    Integrable f μ ∧
    (∀ k : K, Integrable (fun x => f x k) μ) ∧
    Integrable (fun x => L (f x)) μ ∧
    (∃! g : CK K,
      (∀ k : K, g k = (∫ x, f x k ∂μ)) ∧
      (∫ x, L (f x) ∂μ) = L g) := by
  have hi := integrable_of_common_bound μ f B hf hB hbound
  exact ⟨hi, integrable_eval hi, integrable_functional hi L,
    existsUnique_integral_representation hi L⟩

-- ============================================================

--

-- ============================================================

omit [CompactSpace K] in
theorem compactSupport_multiplier
    (φ : ℝ → ℂ)
    (H : ℝ → CK K)
    (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun x => φ x • H x) := by
  exact hφ.smul_right (f' := H)

theorem integrable_continuous_multiplier
    (ν : Measure ℝ) [IsFiniteMeasureOnCompacts ν]
    (φ : ℝ → ℂ)
    (H : ℝ → CK K)
    (hφ : Continuous φ)
    (hs : HasCompactSupport φ)
    (hH : Continuous H) :
    Integrable (fun x => φ x • H x) ν := by
  exact (hφ.smul hH).integrable_of_hasCompactSupport
    (compactSupport_multiplier φ H hs)

-- ============================================================

--

-- ============================================================

theorem integrable_L1_multiplier
    (ν : Measure ℝ)
    (φ : ℝ → ℂ)
    (H : ℝ → CK K)
    (hφ : Integrable φ ν)
    (hs : HasCompactSupport φ)
    (hH : Continuous H) :
    Integrable (fun x => φ x • H x) ν := by

  have hcompact : IsCompact (tsupport φ) := hs

  obtain ⟨M, hM⟩ :
      ∃ M : ℝ, ∀ y ∈ H '' tsupport φ, ‖y‖ ≤ M :=
    IsBounded.exists_norm_le (hcompact.image hH).isBounded

  let C : ℝ := max M 0

  have hC : ∀ x ∈ tsupport φ, ‖H x‖ ≤ C := by
    intro x hx
    exact (hM (H x) (mem_image_of_mem H hx)).trans
      (le_max_left M 0)

  have hmeas :
      AEStronglyMeasurable (fun x => φ x • H x) ν :=
    hφ.aestronglyMeasurable.smul
      hH.stronglyMeasurable.aestronglyMeasurable

  apply (hφ.norm.const_mul C).mono' hmeas

  apply Filter.Eventually.of_forall
  intro x

  by_cases hx : x ∈ tsupport φ
  · rw [norm_smul]
    calc
      ‖φ x‖ * ‖H x‖ ≤ ‖φ x‖ * C :=
        mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)
      _ = C * ‖φ x‖ := mul_comm _ _
  · have hz : φ x = 0 := by
      by_contra hn
      exact hx (subset_tsupport φ
        (show x ∈ Function.support φ from hn))
    simp [hz]

-- ============================================================

-- ============================================================

theorem multiplier_integral_interchange
    (ν : Measure ℝ)
    (φ : ℝ → ℂ)
    (H : ℝ → CK K)
    (L : CK K →L[ℂ] ℂ)
    (hφ : Integrable φ ν)
    (hs : HasCompactSupport φ)
    (hH : Continuous H) :
    Integrable (fun x => φ x • H x) ν ∧
    (∀ k : K, Integrable (fun x => φ x * H x k) ν) ∧
    Integrable (fun x => φ x * L (H x)) ν ∧
    (∃! g : CK K,
      (∀ k : K, g k = (∫ x, φ x * H x k ∂ν)) ∧
      (∫ x, φ x * L (H x) ∂ν) = L g) := by

  have hi := integrable_L1_multiplier ν φ H hφ hs hH

  refine ⟨hi, ?_, ?_, ?_⟩

  · intro k
    simpa only [smul_apply, smul_eq_mul] using
      (integrable_eval hi k)

  · simpa only [map_smul, smul_eq_mul] using
      (integrable_functional hi L)

  · simpa only [smul_apply, map_smul, smul_eq_mul] using
      (existsUnique_integral_representation hi L)

-- ============================================================

-- ============================================================

theorem compact_multiplier_integral_interchange
    (φ : ℝ → ℂ)
    (H : ℝ → CK K)
    (L : CK K →L[ℂ] ℂ)
    (hφ : Continuous φ)
    (hs : HasCompactSupport φ)
    (hH : Continuous H) :
    Integrable (fun x => φ x • H x) volume ∧
    (∀ k : K, Integrable (fun x => φ x * H x k) volume) ∧
    Integrable (fun x => φ x * L (H x)) volume ∧
    (∃! g : CK K,
      (∀ k : K, g k = (∫ x, φ x * H x k)) ∧
      (∫ x, φ x * L (H x)) = L g) :=
  multiplier_integral_interchange volume φ H L
    (hφ.integrable_of_hasCompactSupport hs) hs hH

-- ============================================================

--

-- ============================================================

section Curry

variable {X : Type*} [TopologicalSpace X]

def curryKernel
    (F : X × K → ℂ)
    (hF : Continuous F) : X → CK K :=
  (⟨F, hF⟩ : C(X × K, ℂ)).curry

omit [CompactSpace K] in
@[simp]
theorem curryKernel_apply
    (F : X × K → ℂ)
    (hF : Continuous F)
    (x : X) (k : K) :
    curryKernel F hF x k = F (x, k) :=
  rfl

omit [CompactSpace K] in
theorem curryKernel_continuous
    (F : X × K → ℂ)
    (hF : Continuous F) :
    Continuous (curryKernel F hF) :=
  (⟨F, hF⟩ : C(X × K, ℂ)).curry.continuous

end Curry

-- ============================================================

-- ============================================================

theorem jointKernel_integral_interchange
    {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X)
    (F : X × K → ℂ)
    (hF : Continuous F)
    (B : X → ℝ)
    (hB : Integrable B μ)
    (hbound : ∀ᵐ x ∂μ, ∀ k : K, ‖F (x, k)‖ ≤ B x)
    (L : CK K →L[ℂ] ℂ) :
    Integrable (curryKernel F hF) μ ∧
    (∀ k : K, Integrable (fun x => F (x, k)) μ) ∧
    Integrable (fun x => L (curryKernel F hF x)) μ ∧
    (∃! g : CK K,
      (∀ k : K, g k = (∫ x, F (x, k) ∂μ)) ∧
      (∫ x, L (curryKernel F hF x) ∂μ) = L g) := by
  simpa only [curryKernel_apply] using
    (dominated_integral_interchange
      μ (curryKernel F hF) B L
      (curryKernel_continuous F hF) hB
      (by simpa only [curryKernel_apply] using hbound))

end PDEControl.NS.Interchange
end
