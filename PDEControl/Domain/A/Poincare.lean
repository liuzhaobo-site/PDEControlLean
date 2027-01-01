/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.TranslationEnergy
public import PDEControl.Domain.D.Density

@[expose] public section

/-! From the zero-extension estimate to the full solenoidal Dirichlet graph.
The constant is independent of the tested state and its choice of gradient. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)}

theorem far_test (hd : Regular D) (a : Test D) {h : Space d} (hh : Metric.diam D < ‖h‖)
    {x : Space d} (hx : x ∈ D) : a.field (x+h) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hz
  have hb := Metric.dist_le_diam_of_mem hd.bounded (a.inside hz) hx
  rw [dist_eq_norm,add_sub_cancel_left] at hb
  exact hh.not_ge hb

theorem test_poincare (hd : Regular D) (a : Test D) {h : Space d} (hh : Metric.diam D < ‖h‖) :
    ‖a.value‖^2 ≤ ‖h‖^2 * diss a.gradient := by
  rw [test_square]
  refine le_trans (le_of_eq ?_) (translation_energy hd a h)
  apply setIntegral_congr_fun hd.isOpen.measurableSet
  intro x hx
  simp only [far_test hd a hh hx,zero_sub,norm_neg]

theorem continuous_diss (D : Set (Space d)) : Continuous (diss (D := D)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

theorem poincare [NeZero d] (hd : Regular D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (v : State D) (q : Grad D), Dirichlet v.val q →
      ‖v‖^2 ≤ K^2 * diss q := by
  obtain ⟨h,hh⟩ := NormedSpace.exists_lt_norm ℝ (Space d) (Metric.diam D)
  obtain ⟨u,hu,hq⟩ := Analysis.D.inward_pushforward hd
  refine ⟨‖h‖,lt_of_le_of_lt Metric.diam_nonneg hh,?_⟩
  intro v q hqv
  exact le_of_tendsto_of_tendsto ((hu v).norm.pow 2)
    (((continuous_diss D).continuousAt.tendsto.comp (hq v q hqv)).const_mul (‖h‖^2))
    (Eventually.of_forall fun n => test_poincare hd (u n v) hh)

end
end NoSlip.Form
