/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.NS.Space
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! A compact set stays in the open set after adding sufficiently
small vectors. Normalization and support of a fixed mollifying sequence. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter MeasureTheory Metric
open scoped Topology Pointwise
variable {d : ℕ} {D K : Set (Space d)}

theorem inside_tube (hd : IsOpen D) (hk : IsCompact K) (hi : K ⊆ D) :
    ∃ r > (0:ℝ), closedBall 0 r + K ⊆ D := by
  have he : ∀ᶠ v in 𝓝 (0 : Space d), ∀ x ∈ K, v+x ∈ D := by
    apply hk.eventually_forall_of_forall_eventually
    intro x hx
    exact (continuous_fst.add continuous_snd).continuousAt.eventually
      (hd.eventually_mem (by simpa using hi hx : (0 : Space d) + x ∈ D))
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp he
  refine ⟨r,hr,?_⟩
  rintro _ ⟨v,hv,x,hx,rfl⟩
  exact hr' hv x hx

def kernel (d n : ℕ) : ContDiffBump (0 : Space d) where
  rIn := (1 / ((n:ℝ) + 1)) / 2
  rOut := 1 / ((n:ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

theorem radius_limit (d : ℕ) :
    Tendsto (fun n => (kernel d n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem radius_ratio (d n : ℕ) : (kernel d n).rOut ≤ 2 * (kernel d n).rIn := by
  change (1 / ((n:ℝ) + 1)) ≤ 2 * ((1 / ((n:ℝ) + 1)) / 2)
  linarith

def bump (d n : ℕ) : Space d → ℝ := (kernel d n).normed volume

theorem bump_test (d n : ℕ) : ScalarTest (bump d n) :=
  ⟨(kernel d n).contDiff_normed,(kernel d n).hasCompactSupport_normed⟩

theorem bump_inside (hd : IsOpen D) (hk : IsCompact K) (hi : K ⊆ D) :
    ∀ᶠ n in atTop, tsupport (bump d n) + K ⊆ D := by
  obtain ⟨r,hr,hs⟩ := inside_tube hd hk hi
  filter_upwards [(radius_limit d).eventually (gt_mem_nhds hr)] with n hn
  rw [bump,ContDiffBump.tsupport_normed_eq]
  exact (add_subset_add (closedBall_subset_closedBall hn.le) Subset.rfl).trans hs

end
end NoSlip.Push
