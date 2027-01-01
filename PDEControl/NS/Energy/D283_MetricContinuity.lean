/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

set_option autoImplicit false

/-- The epsilon-delta step, independent of integration and Hilbert spaces.
    The bound controls the square of the metric distance. -/
theorem d14_continuousOn_of_sq_dist_control
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {S : Set X} {u : X → Y} {A : X → ℝ} {K : ℝ}
    (hK : 0 < K) (hA : ContinuousOn A S)
    (hbound : ∀ s ∈ S, ∀ t ∈ S,
      dist (u t) (u s) ^ 2 ≤ K * |A t - A s|) :
    ContinuousOn u S := by
  rw [Metric.continuousOn_iff] at hA ⊢
  intro s hs ε hε
  have htol : 0 < ε ^ 2 / K := div_pos (pow_pos hε 2) hK
  obtain ⟨δ, hδ, hclose⟩ := hA s hs (ε ^ 2 / K) htol
  refine ⟨δ, hδ, ?_⟩
  intro t ht hts
  have hsmall := hclose t ht hts
  rw [Real.dist_eq] at hsmall
  have hmul : K * |A t - A s| < ε ^ 2 := by
    have h := (lt_div_iff₀ hK).mp hsmall
    simpa only [mul_comm] using h
  have hsq : dist (u t) (u s) ^ 2 < ε ^ 2 :=
    (hbound s hs t ht).trans_lt hmul
  apply lt_of_not_ge
  intro hge
  exact (not_le_of_gt hsq) (pow_le_pow_left₀ hε.le hge 2)

end PDEControl.NS.Energy
