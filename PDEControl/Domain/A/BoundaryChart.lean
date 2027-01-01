/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.Flatten
public import PDEControl.Domain.NS.Space

@[expose] public section

/-! Genuine boundary charts constructed directly from the boundary
clause of Regular. A nonzero linear functional is the vertical
coordinate; it need not be a preselected Euclidean axis. -/
namespace NoSlip.Charts
noncomputable section
open NoSlip.NS Set Filter
open scoped Topology ContDiff
variable {d : ℕ} {D : Set (Space d)}

structure WallChart (D : Set (Space d)) where
  e : OpenPartialHomeomorph (Space d) (Space d)
  L : Space d →L[ℝ] ℝ
  nonzero : L ≠ 0
  ρ : Space d → ℝ
  smooth : ContDiffOn ℝ ∞ ρ e.source
  submersion : ∀ y ∈ e.source, fderiv ℝ ρ y ≠ 0
  forward : ContDiffOn ℝ ∞ e e.source
  inverse : ContDiffOn ℝ ∞ e.symm e.target
  coordinate : ∀ y, L (e y) = ρ y
  domain : ∀ y ∈ e.source, y ∈ D ↔ ρ y < 0

theorem chart_at (h : Regular D) (x : Space d) (hx : x ∈ frontier D) :
    ∃ c : WallChart D, x ∈ c.e.source ∧ c.e x = 0 ∧
      HasFDerivAt c.e (ContinuousLinearMap.id ℝ (Space d)) x := by
  obtain ⟨r,ρ,hr,hc,hz,hd,hs⟩ := h.boundary x hx
  have hb := Metric.ball_mem_nhds x hr
  have hf := hc.contDiffAt hb
  have he := (hc.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).continuousAt hb
  have hne : ∀ᶠ y in 𝓝 x, fderiv ℝ ρ y ≠ 0 :=
    (he.ne_iff_eventually_ne continuousAt_const).mp hd
  obtain ⟨U,hU,ho,hx'⟩ := mem_nhds_iff.mp (inter_mem hb hne)
  have hu : U ⊆ Metric.ball x r := fun _ hy => (hU hy).1
  let L := fderiv ℝ ρ x
  obtain ⟨v,hv⟩ := transverse_vector hd
  have hdd := flatten_deriv v (hf.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨a,ha,haU,heq,hfwd,hinv⟩ := smooth_inverse_patch ho hx'
    (flatten_smooth x v L (hc.mono hu)) hdd
  refine ⟨⟨a,L,hd,ρ,hc.mono (haU.trans hu),fun _ hy => (hU (haU hy)).2,
    hfwd,hinv,?_,fun y hy => hs y (hu (haU hy))⟩,ha,?_,?_⟩
  · intro y
    rw [heq]
    exact flatten_coord x hv ρ y
  · change a x = 0
    rw [heq]
    exact flatten_center hz
  · change HasFDerivAt a _ x
    rw [heq]
    exact hdd

theorem WallChart.halfspace (c : WallChart D) (z : Space d) (hz : z ∈ c.e.target) :
    c.e.symm z ∈ D ↔ c.L z < 0 := by
  rw [c.domain _ (c.e.map_target hz),← c.coordinate,c.e.right_inv hz]

end
end NoSlip.Charts
