/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.AverageSampling
public import PDEControl.Domain.A.EnergySpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

/-! A constructive compactness proof at the level of finite covers.
Use the open energy ball so the smooth approximations may also be
chosen inside the unit ball. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS NoSlip.Push Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)}

variable [NeZero d]

theorem near_test (hd : Regular D) (x : Energy D) (hx : x ∈ Metric.ball 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Test D, diss a.gradient ≤ 1 ∧ dist a.value (inclusion hd x).val < ε := by
  rw [Metric.mem_ball,dist_zero_right] at hx
  obtain ⟨u,hu,hq⟩ := Analysis.D.inward_pushforward hd
  have hl := (continuous_diss D).continuousAt.tendsto.comp
    (hq _ _ (inclusion_graph hd x))
  have he : diss (deriv x) < 1 := by
    rw [← norm_energy]
    nlinarith [norm_nonneg x]
  obtain ⟨n,hn,hb⟩ := ((hl.eventually (gt_mem_nhds he)).and
    ((hu (inclusion hd x)).eventually (Metric.ball_mem_nhds _ hε))).exists
  exact ⟨u n (inclusion hd x),hn.le,hb⟩

theorem compact_inclusion (hd : Regular D) : IsCompactOperator (inclusion hd) := by
  apply (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image (inclusion hd)).mpr
  refine ⟨Metric.ball 0 1,Metric.ball_mem_nhds _ zero_lt_one,?_⟩
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  have hp : 0 < ε/6 := by positivity
  let Y := (inclusion hd) '' Metric.ball (0 : Energy D) 1
  have hex (y : Y) : ∃ a : Test D, diss a.gradient ≤ 1 ∧ dist a.value y.val.val < ε/6 := by
    obtain ⟨x,hx,he⟩ := y.property
    rw [← he]
    exact near_test hd x hx hp
  choose a ha hb using hex
  obtain ⟨n,hn⟩ := ((radius_limit d).eventually (gt_mem_nhds hp)).exists
  obtain ⟨β,hβ,F,hF⟩ := average_samples hd n a ha hp
  have hclose (y : Y) : dist (averageField hd n (a y)) y.val.val < ε/6 + ε/6 :=
    (dist_triangle _ (a y).value _).trans_lt
      (add_lt_add ((average_gap hd n (a y) (ha y)).trans_lt hn) (hb y))
  refine ⟨β,hβ,F,?_⟩
  intro u v h
  change dist u.val.val v.val.val < ε
  apply (dist_triangle4 _ (averageField hd n (a u)) (averageField hd n (a v)) _).trans_lt
  rw [dist_comm u.val.val]
  linarith only [hclose u,hclose v,hF u v h,hε]

end
end NoSlip.Form
