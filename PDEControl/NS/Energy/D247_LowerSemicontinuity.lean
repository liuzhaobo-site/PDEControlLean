/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D245_WeakTest
public import PDEControl.NS.Energy.D246_HilbertAlgebra
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

namespace PDEControl.NS.Energy

open Set Filter
open scoped Topology
set_option autoImplicit false

/-- Weak continuity, without separability of H, implies relative lower
    semicontinuity of the squared distance to every fixed vector. -/
theorem d13_distanceSq_lsc
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℝ → H} {S : Set ℝ}
    (hw : d13WeakContinuousOn u S) (w : H) :
    LowerSemicontinuousOn (d13DistanceSq u w) S := by
  intro z hz
  apply lowerSemicontinuousWithinAt_iff.mpr
  intro c hc
  let v : H := u z - w
  let g : ℝ → ℝ := fun y =>
    2 * inner ℝ v (u y - w) - ‖v‖ ^ 2
  have hlin : ContinuousOn (fun y => inner ℝ v (u y - w)) S := by
    simpa only [inner_sub_right] using!
      (d13_test_inner_continuousOn hw v).sub
        (continuousOn_const : ContinuousOn (fun _ : ℝ => inner ℝ v w) S)
  have hg : ContinuousOn g S := by
    exact (continuousOn_const.mul hlin).sub continuousOn_const
  have hgz : g z = d13DistanceSq u w z := by
    change 2 * inner ℝ (u z - w) (u z - w) -
      ‖u z - w‖ ^ 2 = ‖u z - w‖ ^ 2
    exact d13_affine_support_eq _
  have hcg : c < g z := by rw [hgz]; exact hc
  have he : ∀ᶠ y in 𝓝[S] z, c < g y :=
    (hg z hz).tendsto (Ioi_mem_nhds hcg)
  filter_upwards [he] with y hy
  exact lt_of_lt_of_le hy (d13_affine_support v (u y - w))

end PDEControl.NS.Energy
