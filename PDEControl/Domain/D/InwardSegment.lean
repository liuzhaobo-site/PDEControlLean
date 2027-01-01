/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.BoundaryCharts
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! TeX 776–778. A whole straight segment remains in the chart
and the defining function decreases strictly along it. -/
namespace NoSlip.Push
open NoSlip.NS NoSlip.Charts Set Filter
open scoped Topology
variable {d : ℕ} {D : Set (Space d)} (c : WallChart D)

theorem closed_side (hd : IsOpen D) {x : Space d} (hc : x ∈ c.e.source)
    (hx : x ∈ closure D) : c.ρ x ≤ 0 := by
  by_cases h : x ∈ D
  · exact ((c.domain _ hc).mp h).le
  · exact (c.vanishes hd hc (by rw [hd.frontier_eq];exact ⟨hx,h⟩)).le

theorem segment_inside (hd : IsOpen D) {x v : Space d} (hx : x ∈ closure D)
    {t : ℝ} (ht : 0 < t) (hg : ∀ r ∈ Icc (0 : ℝ) t, x + r • v ∈ c.e.source ∧
      fderiv ℝ c.ρ (x + r • v) v < 0) : x + t • v ∈ D := by
  let f (r : ℝ) := x + r • v
  have h (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) :
      HasDerivAt (c.ρ ∘ f) (fderiv ℝ c.ρ (f r) v) r := by
    have hf : HasDerivAt f v r := by
      simpa [f] using (((hasDerivAt_id r).smul_const v).const_add x)
    exact (c.deriv_at (hg r hr).1).comp_hasDerivAt r hf
  have hm : StrictAntiOn (c.ρ ∘ f) (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun r hr => (h r hr).continuousAt.continuousWithinAt
    · intro r hr
      rw [(h r (interior_subset hr)).deriv]
      exact (hg r (interior_subset hr)).2
  have h0 : x ∈ c.e.source := by simpa using (hg 0 (left_mem_Icc.mpr ht.le)).1
  have h1 := right_mem_Icc.mpr ht.le
  apply (c.domain _ (hg t h1).1).mpr
  have hlt := hm (left_mem_Icc.mpr ht.le) h1 ht
  simpa [f] using hlt.trans_le (show (c.ρ ∘ f) 0 ≤ 0 by simpa [f] using closed_side c hd h0 hx)

end NoSlip.Push
