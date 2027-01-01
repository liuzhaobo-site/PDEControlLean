/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.Energy

open Set
set_option autoImplicit false

/-- An intermediate anchor splits the primitive budget exactly into two
    pieces. The estimate does not spend the full budget twice. -/
theorem d19_two_anchor_distances
    {X : Type*} [PseudoMetricSpace X]
    {a b K : ℝ} {u : ℝ → X} {A : ℝ → ℝ}
    (hmono : MonotoneOn A (Icc a b))
    (hmod : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      dist (u t) (u s) ^ 2 ≤ K * |A t - A s|)
    {s r t : ℝ} (hs : s ∈ Icc a b) (hr : r ∈ Icc a b)
    (ht : t ∈ Icc a b) (hsr : s ≤ r) (hrt : r ≤ t) :
    dist (u t) (u r) ^ 2 + dist (u s) (u r) ^ 2 ≤
      K * (A t - A s) := by
  have htr := hmod r hr t ht
  have hrs := hmod s hs r hr
  rw [abs_of_nonneg (sub_nonneg.mpr (hmono hr ht hrt))] at htr
  rw [dist_comm (u r) (u s),
    abs_of_nonneg (sub_nonneg.mpr (hmono hs hr hsr))] at hrs
  calc
    _ ≤ K * (A t - A r) + K * (A r - A s) :=
      add_le_add htr hrs
    _ = _ := by ring

end PDEControl.NS.Energy
