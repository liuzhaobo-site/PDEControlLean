/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open Set

/-- A full window of length h can always be placed in [a,b] around x.
    This construction includes x=a and x=b without an interior assumption. -/
theorem d11_window_near_point
    {a b x h δ : ℝ}
    (hx : x ∈ Icc a b) (hh : 0 < h)
    (hLen : h ≤ b - a) (hδ : h < δ) :
    ∃ s : ℝ, a ≤ s ∧ s + h ≤ b ∧ x ∈ Icc s (s + h) ∧
      ∀ y ∈ Icc s (s + h), y ∈ Icc a b ∧ y ∈ Metric.ball x δ := by
  let s : ℝ := min x (b - h)
  have has : a ≤ s := le_min hx.1 (by linarith)
  have hsb : s + h ≤ b := by
    have hsle : s ≤ b - h := min_le_right _ _
    linarith
  have hsx : s ≤ x := min_le_left _ _
  have hxs : x ≤ s + h := by
    dsimp [s]
    rcases le_total x (b - h) with hle | hle
    · rw [min_eq_left hle]
      linarith
    · rw [min_eq_right hle]
      linarith [hx.2]
  refine ⟨s, has, hsb, ⟨hsx, hxs⟩, ?_⟩
  intro y hy
  refine ⟨⟨has.trans hy.1, hy.2.trans hsb⟩, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2, hsx, hxs]

end PDEControl.NS.Energy
