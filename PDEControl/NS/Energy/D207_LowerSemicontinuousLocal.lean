/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace PDEControl.NS.Energy

open Set Filter
open scoped Topology

/-- Relative lower semicontinuity yields a uniform strict lower bound
    on a small relative neighborhood, even at endpoints of a closed interval. -/
theorem d11_lsc_local_lower
    {E : ℝ → ℝ} {a b x c : ℝ}
    (hlsc : LowerSemicontinuousOn E (Icc a b))
    (hx : x ∈ Icc a b) (hc : c < E x) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ Icc a b, y ∈ Metric.ball x δ → c < E y := by
  have he : ∀ᶠ y in 𝓝[Icc a b] x, c < E y :=
    (lowerSemicontinuousWithinAt_iff.mp
      (hlsc.lowerSemicontinuousWithinAt hx)) c hc
  have hmem : {y : ℝ | c < E y} ∈ 𝓝[Icc a b] x := he
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyball
  exact hsub ⟨hyball, hy⟩

end PDEControl.NS.Energy
