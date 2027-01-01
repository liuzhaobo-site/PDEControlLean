/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.UniformApprox
public import PDEControl.Domain.A.SamplingBounds
public import PDEControl.Domain.A.FiniteSampling

@[expose] public section

/-! A single finite table suffices for any family of smoothed tests with
energy at most one. The error is measured in the restricted L² quotient. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS NoSlip.Push Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)}

theorem sup_to_l2 (hd : Regular D) (n : ℕ) (a b : Test D) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ closure D, dist (average n a x) (average n b x) < δ) :
    dist (averageField hd n a) (averageField hd n b) ≤ Real.sqrt (volume.real D) * δ := by
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hd.bounded.measure_lt_top.ne
  apply le_of_sq_le_sq _ (by positivity)
  unfold averageField
  rw [l2_dist_sq,mul_pow,Real.sq_sqrt measureReal_nonneg]
  have hi := integrable_bounded hd (((average_cont n a).sub (average_cont n b)).norm.pow 2)
  calc
    _ ≤ ∫ _ in D, δ^2 := by
      apply setIntegral_mono_on hi (integrable_const _) hd.isOpen.measurableSet
      intro x hx
      change ‖average n a x - average n b x‖^2 ≤ δ^2
      rw [← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (h x (subset_closure hx)).le 2
    _ = _ := by rw [setIntegral_const,smul_eq_mul]

theorem average_samples [NeZero d] (hd : Regular D) (n : ℕ)
    {Y : Type} (a : Y → Test D) (ha : ∀ y, diss (a y).gradient ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (β : Type) (_ : Fintype β) (F : Y → β),
      ∀ u v, F u = F v → dist (averageField hd n (a u)) (averageField hd n (a v)) < ε := by
  obtain ⟨B,L,hL,h⟩ := sampling_bounds hd n
  let M := Real.sqrt (volume.real D)
  let δ := ε/(M+1)
  have hm : 0 ≤ M := Real.sqrt_nonneg _
  have hp : 0 < δ := by unfold δ; positivity
  have hk (y : Y) (x : Space d) (_ : x ∈ closure D) :
      average n (a y) x ∈ Metric.closedBall (0 : Space d) B := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (h _ (ha y)).1 x
  obtain ⟨β,hβ,F,hF⟩ := finite_samples hd.bounded.isCompact_closure
    (isCompact_closedBall (0 : Space d) B) (fun y => average n (a y)) hk hL
      (fun y => (h _ (ha y)).2) hp
  refine ⟨β,hβ,F,?_⟩
  intro u v he
  apply (sup_to_l2 hd n (a u) (a v) hp (hF u v he)).trans_lt
  have heq : δ*(M+1) = ε := div_mul_cancel₀ ε (by positivity)
  change M * δ < ε
  nlinarith

end
end NoSlip.Form
