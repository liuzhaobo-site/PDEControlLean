/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.BoundaryChart
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-! A finite cover with a positive margin inside every chart.
The empty-boundary case needs no nonempty index type. -/
namespace NoSlip.Charts
noncomputable section
open NoSlip.NS Set Metric
open scoped ContDiff
variable {d : ℕ} {D : Set (Space d)}

structure Patch (D : Set (Space d)) where
  c : WallChart D
  x : Space d
  wall : x ∈ frontier D
  centred : c.e x = 0
  bump : ContDiffBump x
  withinChart : tsupport bump ⊆ c.e.source

def Patch.core (p : Patch D) : Set (Space d) := ball p.x p.bump.rIn

theorem Patch.one_on_core (p : Patch D) (y : Space d) (hy : y ∈ p.core) :
    p.bump y = 1 := p.bump.one_of_mem_closedBall (ball_subset_closedBall hy)

theorem Patch.core_subset (p : Patch D) : p.core ⊆ p.c.e.source := by
  intro y hy
  apply p.withinChart
  exact subset_tsupport _ (by rw [Function.mem_support,p.one_on_core y hy]; exact one_ne_zero)

theorem exists_patch (h : Regular D) (x : Space d) (hx : x ∈ frontier D) :
    ∃ p : Patch D, x ∈ p.core := by
  obtain ⟨c,hc,hz,_⟩ := chart_at h x hx
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.e.open_source.mem_nhds hc)
  let f : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hf : tsupport f ⊆ c.e.source := by rw [f.tsupport_eq]; exact hs
  exact ⟨⟨c,x,hx,hz,f,hf⟩,mem_ball_self f.rIn_pos⟩

def zone (s : Finset (Patch D)) := ⋃ p ∈ s, p.core

theorem zone_open (s : Finset (Patch D)) : IsOpen (zone s) :=
  isOpen_biUnion (fun _ _ => isOpen_ball)

theorem finite_patches (h : Regular D) :
    ∃ s : Finset (Patch D), frontier D ⊆ zone s := by
  have hK : IsCompact (frontier D) :=
    h.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  exact hK.elim_finite_subcover Patch.core (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr (exists_patch h x hx))

end
end NoSlip.Charts
