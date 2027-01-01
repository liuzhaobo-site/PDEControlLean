/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Finite value sampling on compact sets. The index set of the family
can be arbitrary, and no continuity of its parametrization is needed. -/
namespace NoSlip.Form
open Set Metric

theorem finite_samples {X E Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace E]
    {K : Set X} {S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    (f : Y → X → E) (hf : ∀ y, ∀ x ∈ K, f y x ∈ S)
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ y x z, dist (f y x) (f y z) ≤ L * dist x z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (β : Type) (_ : Fintype β) (F : Y → β),
      ∀ u v, F u = F v → ∀ x ∈ K, dist (f u x) (f v x) < ε := by
  classical
  let δ := ε/4/(L+1)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨t,ht,htf,hcov⟩ := finite_cover_balls_of_compact hK hp
  obtain ⟨s,_,hsf,himg⟩ := finite_cover_balls_of_compact hS (show 0 < ε / 4 by positivity)
  have hc (y : Y) (z : t) : ∃ w : s, dist (f y z) w.val < ε / 4 := by
    obtain ⟨w,hw,h⟩ := mem_iUnion₂.mp (himg (hf y _ (ht z.property)))
    exact ⟨⟨w,hw⟩,h⟩
  choose F hF using hc
  let _ := htf.fintype
  let _ := hsf.fintype
  refine ⟨t → s,inferInstance,F,?_⟩
  intro u v he x hx
  obtain ⟨z,hz,hd⟩ := mem_iUnion₂.mp (hcov hx)
  have he' (y : Y) : dist (f y x) (f y z) < ε/4 := by
    have ht' := (lt_div_iff₀ (by positivity : 0 < L+1)).mp (show dist x z < δ from hd)
    exact (hl y x z).trans_lt (by nlinarith [dist_nonneg (x := x) (y := z)])
  let p : t := ⟨z,hz⟩
  have hu := hF u p
  rw [he] at hu
  have hmid : dist (f u z) (f v z) < ε / 2 := by
    have hm := dist_triangle_right (f u z) (f v z) (F v p).val
    exact hm.trans_lt (by
      have hv := hF v p
      change dist (f v z) _ < _ at hv
      change dist (f u z) _ < _ at hu
      linarith)
  linarith [he' u,he' v,dist_triangle (f u x) (f u z) (f v z),
    dist_triangle_right (f u x) (f v x) (f v z)]

end NoSlip.Form
