module
public import PDEControl.Duality.IntervalSpectrum
public import PDEControl.Duality.Terminal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace PDEControl.Duality
open Real Set MeasureTheory
noncomputable section
variable {N : ℕ} {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (x t : C(Ω, ℝ))

/-- Finite Dirichlet heat observation at position x and elapsed adjoint time t. -/
def heatTrace (N : ℕ) : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] C(Ω, ℝ) where
  toFun c := ⟨fun z => ∑ i : Fin N, c i * exp (-((i.val+1:ℝ)^2)*t z) * dirichletWave i (x z),
    by unfold dirichletWave; fun_prop⟩
  map_add' c d := by ext z; simp [add_mul,Finset.sum_add_distrib]
  map_smul' k c := by ext z; simp [Finset.mul_sum,mul_assoc]

/-- Observation in L² of a compact sensor set with a finite measure. -/
def heatSensor (N : ℕ) : EuclideanSpace ℝ (Fin N) →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).comp (heatTrace x t N).toContinuousLinearMap

/-- A full-support measure detects every mode when the zero-time section covers an interval. -/
theorem sensor_injective [μ.IsOpenPosMeasure] {a b : ℝ} (hab : a < b)
    (h : ∀ y ∈ Ioo a b, ∃ z, x z = y ∧ t z = 0) :
    Function.Injective (heatSensor μ x t N) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  have he : heatTrace x t N c = 0 := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ
    rw [map_zero]
    exact hc
  apply sine_unique hab
  intro y hy
  obtain ⟨z,rfl,hz⟩ := h y hy
  simpa [heatTrace,hz,sineBand] using DFunLike.congr_fun he z

/-- Bounded inverse on the observed range of an injective finite-dimensional map. -/
theorem finite_observation_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] F) (h : Function.Injective B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c, ‖c‖ ≤ C * ‖B c‖ := by
  let e := (LinearEquiv.ofInjective B.toLinearMap h).toContinuousLinearEquiv
  refine ⟨‖e.symm.toContinuousLinearMap‖,e.symm.toContinuousLinearMap.opNorm_nonneg,fun c => ?_⟩
  have he := e.symm.toContinuousLinearMap.le_opNorm (e c)
  rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at he
  exact he

/-- L² spectral inequality on every nondegenerate subinterval for each finite cutoff. -/
theorem interval_spectral (N : ℕ) {a b : ℝ} (hab : a < b)
    (ν : Measure (Icc a b)) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : EuclideanSpace ℝ (Fin N),
      ‖c‖ ≤ C * ‖heatSensor ν ⟨Subtype.val,continuous_subtypeVal⟩ 0 N c‖ :=
  finite_observation_bound _ (sensor_injective _ _ _ hab fun y hy =>
    ⟨⟨y,hy.1.le,hy.2.le⟩,rfl,rfl⟩)

/-- Linear null control for finite heat bands from a local space-time observation. -/
theorem local_heat_null [μ.IsOpenPosMeasure] {a b : ℝ} (hab : a < b)
    (h : ∀ y ∈ Ioo a b, ∃ z, x z = y ∧ t z = 0)
    (S : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    ∃ L : EuclideanSpace ℝ (Fin N) →L[ℝ] Lp ℝ 2 μ,
      ∀ c, S c + (heatSensor μ x t N).adjoint (L c) = 0 := by
  obtain ⟨C,hC,hbnd⟩ := finite_observation_bound (heatSensor μ x t N)
    (sensor_injective μ x t hab h)
  have hi : ∀ c, ‖S.adjoint c‖ ≤ (‖S.adjoint‖ * C) *
      ‖(heatSensor μ x t N).adjoint.adjoint c‖ := by
    intro c
    rw [ContinuousLinearMap.adjoint_adjoint,mul_assoc]
    exact (S.adjoint.le_opNorm c).trans (mul_le_mul_of_nonneg_left (hbnd c) (norm_nonneg _))
  obtain ⟨L,_,hl,_⟩ := linear_null_control S _ (mul_nonneg (norm_nonneg _) hC) hi
  exact ⟨L,hl⟩

/-- Free heat flow on the first N Dirichlet modes of (0,π). -/
def dirichletFlow (N : ℕ) (T : ℝ) : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun c => WithLp.toLp 2 fun i : Fin N => exp (-((i.val+1:ℝ)^2)*T) * c i
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intros; ext; simp [mul_left_comm] }

/-- Local null control on the space-time rectangle for every finite Dirichlet heat truncation. -/
theorem rectangle_heat_null (N : ℕ) {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    (ν : Measure (Icc a b × Icc 0 T)) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] :
    ∃ L : EuclideanSpace ℝ (Fin N) →L[ℝ] Lp ℝ 2 ν,
      ∀ c, dirichletFlow N T c +
        (heatSensor ν ⟨fun z => z.1.val,by fun_prop⟩
          ⟨fun z => T - z.2.val,by fun_prop⟩ N).adjoint (L c) = 0 := by
  apply local_heat_null _ _ _ hab
  intro y hy
  exact ⟨(⟨y,hy.1.le,hy.2.le⟩,⟨T,hT.le,le_rfl⟩),rfl,sub_self T⟩

end
end PDEControl.Duality
