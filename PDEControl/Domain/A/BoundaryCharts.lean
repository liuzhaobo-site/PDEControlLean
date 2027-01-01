/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.GlobalNormal

@[expose] public section

/-! Finite smooth wall atlas with compactly subordinate nonnegative
weights, two-sided local flattening, and a smooth ambient unit normal
on the boundary. The atlas is derived from Regular, not a new input. -/
namespace NoSlip.Analysis.A
open NoSlip.NS NoSlip.Charts Set Filter
open scoped Topology ContDiff
variable {d : ℕ} {D : Set (Space d)}

theorem boundary_finite_charts (hd : Regular D) :
    ∃ s : Finset (Patch D),
      IsOpen (zone s) ∧ frontier D ⊆ zone s ∧
      (∀ p ∈ s, tsupport (weight s p) ⊆ p.c.e.source ∧
        HasCompactSupport (weight s p) ∧ ContDiff ℝ ∞ (weight s p) ∧
        (∀ x, 0 ≤ weight s p x) ∧
        (∀ z ∈ p.c.e.target, (p.c.e.symm z ∈ D ↔ p.c.L z < 0) ∧
          (p.c.e.symm z ∈ frontier D ↔ p.c.L z = 0))) ∧
      (∀ x ∈ zone s, ∑ p ∈ s, weight s p x = 1) ∧
      ContDiff ℝ ∞ (outwardField s) ∧ HasCompactSupport (outwardField s) ∧
      (∀ x ∈ frontier D, ‖outwardField s x‖ = 1) ∧
      (∀ (c : WallChart D) x, x ∈ frontier D → x ∈ c.e.source → outwardField s x = c.normal x) ∧
      ∀ x ∈ frontier D, ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (-outwardField s x) ∈ D := by
  obtain ⟨s,hs⟩ := finite_patches hd
  refine ⟨s,zone_open s,hs,?_,fun _ hx => weight_sum s hx,outward_smooth s,outward_compact s,
    fun _ hx => outward_unit s hd.isOpen hs hx,
    fun c _ hx hc => outward_agrees s hd.isOpen hs c hx hc,
    fun _ hx => inward_ray s hd.isOpen hs hx⟩
  exact fun p _ => ⟨weight_support s p,weight_compact s p,weight_smooth s p,
    weight_nonneg s p,fun z hz => ⟨p.c.halfspace z hz,p.c.plane hd.isOpen z hz⟩⟩

end NoSlip.Analysis.A
