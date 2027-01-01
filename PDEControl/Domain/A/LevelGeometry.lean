/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.BoundaryChart
public import PDEControl.Domain.A.ConeOrder
public import PDEControl.Domain.A.RaySign

@[expose] public section

/-! The local wall is the zero set, and the differential has the
correct orientation on every overlap. The proof uses one-sided rays
and the topology of the open domain. -/
namespace NoSlip.Charts.WallChart
open NoSlip.NS Set Filter
open scoped ContDiff Topology
variable {d : ℕ} {D : Set (Space d)} (c : WallChart D) {x : Space d}

theorem deriv_at (hx : x ∈ c.e.source) :
    HasFDerivAt c.ρ (fderiv ℝ c.ρ x) x :=
  ((c.smooth.contDiffAt (c.e.open_source.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt

theorem vanishes (hd : IsOpen D) (hx : x ∈ c.e.source) (hw : x ∈ frontier D) : c.ρ x = 0 := by
  rw [hd.frontier_eq] at hw
  apply le_antisymm _ (le_of_not_gt (fun h => hw.2 ((c.domain x hx).mpr h)))
  by_contra! h
  have he : ∀ᶠ y in 𝓝 x, y ∈ c.e.source ∧ 0 < c.ρ y :=
    (c.e.open_source.eventually_mem hx).and
      ((c.deriv_at hx).continuousAt.eventually (lt_mem_nhds h))
  obtain ⟨y,hy,hs,hp⟩ := ((mem_closure_iff_frequently.mp hw.1).and_eventually he).exists
  exact hp.not_ge ((c.domain y hs).mp hy).le

theorem ray_inside (hx : x ∈ c.e.source) (hz : c.ρ x = 0)
    {v : Space d} (hv : fderiv ℝ c.ρ x v < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ D := by
  have hs := (ray_limit x v).eventually (c.e.open_source.eventually_mem hx)
  filter_upwards [hs,ray_neg (c.deriv_at hx) hz hv] with t ht hn
  exact (c.domain _ ht).mpr hn

theorem ray_outside (hx : x ∈ c.e.source) (hz : c.ρ x = 0)
    {v : Space d} (hv : 0 < fderiv ℝ c.ρ x v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∉ D := by
  have hs := (ray_limit x v).eventually (c.e.open_source.eventually_mem hx)
  filter_upwards [hs,ray_pos (c.deriv_at hx) hz hv] with t ht hp
  exact fun hy => hp.not_ge ((c.domain _ ht).mp hy).le

theorem level_iff (hd : IsOpen D) (hx : x ∈ c.e.source) :
    x ∈ frontier D ↔ c.ρ x = 0 := by
  refine ⟨c.vanishes hd hx,fun hz => ?_⟩
  obtain ⟨v,hv⟩ := transverse_vector (c.submersion x hx)
  have hn : fderiv ℝ c.ρ x (-v) < 0 := by rw [map_neg,hv];norm_num
  rw [hd.frontier_eq]
  refine ⟨mem_closure_of_tendsto (ray_limit x (-v)) (c.ray_inside hx hz hn),?_⟩
  exact fun hy => (c.domain _ hx |>.mp hy).ne hz

theorem plane (hd : IsOpen D) (z : Space d) (hz : z ∈ c.e.target) :
    c.e.symm z ∈ frontier D ↔ c.L z = 0 := by
  rw [c.level_iff hd (c.e.map_target hz),← c.coordinate,c.e.right_inv hz]

theorem same_direction (b : WallChart D) (hd : IsOpen D) (hw : x ∈ frontier D)
    (hc : x ∈ c.e.source) (hb : x ∈ b.e.source) :
    ∃ a : ℝ, 0 < a ∧ fderiv ℝ b.ρ x = a • fderiv ℝ c.ρ x := by
  apply cone_orientation (c.submersion _ hc) (b.submersion _ hb)
  intro v hv
  by_contra! hp
  obtain ⟨t,hi,ho⟩ := ((b.ray_inside hb (b.vanishes hd hb hw) hv).and
    (c.ray_outside hc (c.vanishes hd hc hw) hp)).exists
  exact ho hi

end NoSlip.Charts.WallChart
