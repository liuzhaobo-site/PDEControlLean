/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.FixedTransport

@[expose] public section

/-! Strong L² convergence for moving coefficients and moving data.
No pointwise convergence of the moving inputs is used. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter MeasureTheory
open scoped Topology
variable {d : ℕ} {D : Set (Space d)} {G : Space d → Space d}
variable {M : ℕ → Motion D G} {A : MatrixField d} {c : ℝ}

theorem restricted_smul_dist {f g : Space d → Space d}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (D : Set (Space d)) (hc : ‖c‖ ≤ 1) :
    dist (c • (hf.restrict D).toLp f) (c • (hg.restrict D).toLp g) ≤ dist (hf.toLp f) (hg.toLp g) := by
  refine le_trans ?_ (l2_restrict_dist hf hg D)
  rw [dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hc

set_option maxHeartbeats 1000000 in
theorem Family.moving_limit (h : Family M A c) (hd : Regular D)
    (hg : Continuous G) (hc : HasCompactSupport G)
    (ht : Tendsto (fun n => (M n).t) atTop (𝓝 0))
    {u : ℕ → Space d → Space d} {f : Space d → Space d}
    (hu : ∀ n, Continuous (u n)) (hu2 : ∀ n, MemLp (u n) 2 volume) (hf : MemLp f 2 volume)
    (hl : Tendsto (fun n => (hu2 n).toLp (u n)) atTop (𝓝 (hf.toLp f))) :
    Tendsto (fun n => (h.transport_mem hd (hu n) n).toLp _) atTop
      (𝓝 (c • (hf.restrict D).toLp f)) := by
  let L (n k : ℕ) := (h.transport_mem hd (hu k) n).toLp _
  let Z (n : ℕ) := (hu2 n).toLp _
  let w := hf.toLp f
  let W := c • (hf.restrict D).toLp f
  let V (n : ℕ) := c • ((hu2 n).restrict D).toLp _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear : ∀ᶠ n in atTop, dist (Z n) w < ε/9 :=
    (Metric.tendsto_nhds.mp hl) _ (by positivity)
  obtain ⟨k,hk⟩ := hnear.exists
  have hclose : dist (V k) W < ε/9 := lt_of_le_of_lt
    (restricted_smul_dist (hu2 k) hf D h.small) hk
  have hfixed : ∀ᶠ n in atTop, dist (L n k) (V k) < ε/9 :=
    Metric.tendsto_nhds.mp (h.fixed_limit hd hg hc ht (hu k)) _ (by positivity)
  filter_upwards [h.eventually_bound hd hc ht,hnear,hfixed] with n hn hn' hs
  have h1 : dist (L n n) (L n k) ≤ 3 * dist (Z n) (Z k) :=
    transport_lipschitz (M n) hd.isOpen A hn (hu2 n) (hu2 k)
      (h.transport_mem hd (hu n) n) (h.transport_mem hd (hu k) n)
  have h2 := dist_triangle_right (Z n) (Z k) w
  change dist (L n n) W < ε
  linarith only [hε,hk,hclose,hn',hs,h1,h2,dist_triangle (L n n) (L n k) W,
    dist_triangle (L n k) (V k) W]

end
end NoSlip.Push
