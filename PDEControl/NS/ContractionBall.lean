/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! Banach's theorem on the closed unit ball of the forcing space.
A single short length is chosen before the initial time or forcing. -/
@[expose] public section
namespace PDEControl.NS.ContractionBall
open Set Filter
open scoped Topology NNReal
variable {E : Type} [NormedAddCommGroup E] [CompleteSpace E]

theorem unit_fixed (F : E → E) (h1 : ∀ x, ‖x‖ ≤ 1 → ‖F x‖ ≤ 1)
    (h2 : ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → ‖F x - F y‖ ≤ 1/2 * ‖x - y‖) :
    ∃ x, ‖x‖ ≤ 1 ∧ F x = x := by
  let S : Set E := {x | ‖x‖ ≤ 1}
  have hc : IsClosed S := isClosed_le continuous_norm continuous_const
  let _ : CompleteSpace S := hc.completeSpace_coe
  let _ : Nonempty S := ⟨⟨0,by simp [S]⟩⟩
  let G : S → S := fun x => ⟨F x.val,h1 _ x.property⟩
  have hg : ContractingWith (1/2 : ℝ≥0) G := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm,NNReal.coe_div,
      NNReal.coe_one,NNReal.coe_ofNat]
    exact h2 _ x.property _ y.property
  let x := ContractingWith.fixedPoint G hg
  exact ⟨x.val,x.property,congrArg Subtype.val (show G x = x from hg.fixedPoint_isFixedPt)⟩

theorem short_length (C M K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s : ℝ, 0 ≤ s → s ≤ δ →
      3 * (C * s^(1/4:ℝ) * M * M) ≤ 1 ∧
      4 * (C * s^(1/4:ℝ) * M * K) ≤ 1/2 := by
  let g (s : ℝ) := 3 * (C * s^(1/4:ℝ) * M * M)
  let f (s : ℝ) := 4 * (C * s^(1/4:ℝ) * M * K)
  have hc : Continuous (fun s : ℝ => s^(1/4:ℝ)) :=
    continuous_id.rpow_const fun _ => Or.inr (by norm_num)
  have hg : Continuous g :=
    continuous_const.mul (((continuous_const.mul hc).mul continuous_const).mul continuous_const)
  have hf : Continuous f :=
    continuous_const.mul (((continuous_const.mul hc).mul continuous_const).mul continuous_const)
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), g s < 1 ∧ f s < 1/2 :=
    (hg.continuousAt.eventually (gt_mem_nhds (by norm_num [g,Real.zero_rpow]))).and
      (hf.continuousAt.eventually (gt_mem_nhds (by norm_num [f,Real.zero_rpow])))
  obtain ⟨e,he',hh⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min 1 (e/2),by positivity,min_le_left _ _,?_⟩
  intro s hs ht
  have ha : dist s 0 < e := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hs]
    linarith only [ht.trans (min_le_right 1 (e/2)),he']
  exact ⟨(hh ha).1.le,(hh ha).2.le⟩

end PDEControl.NS.ContractionBall
