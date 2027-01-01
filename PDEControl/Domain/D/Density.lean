/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.EnergyDensity
public import PDEControl.Domain.D.TrialGradient

@[expose] public section

/-! TeX 778 and 799. One sequence of approximation maps, independent
of the input, works both in H and on the Dirichlet graph. The order is
ambient smoothing followed by inward Piola transport. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS MeasureTheory Set Filter
open scoped ContDiff Topology
variable {d : ℕ} {D : Set (Space d)} {G : Space d → Space d}
variable {M : ℕ → Motion D G} {k : ℕ → ℕ}

theorem column_limit (hd : Regular D) (hg : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (ht : Tendsto (fun n => (M n).t) atTop (𝓝 0)) (hk : Tendsto k atTop atTop)
    (v : NS.Field D) (q : Grad D) (i : Fin d) :
    Tendsto (columns hd hg M k v q i) atTop (𝓝 (q i)) := by
  have h₀ := weightedTrial_limit (orderZero_family hg M i) hd hg.continuous hc ht hk v
  have h₁ := tendsto_finsetSum Finset.univ fun j _ =>
    weightedTrial_limit (orderOne_family hg M i j) hd hg.continuous hc ht hk (q j)
  have he : (∑ j : Fin d, (if j = i then (1:ℝ) else 0) • q j) = q i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [he] at h₁
  have h := h₀.add h₁
  rw [zero_smul,zero_add] at h
  exact h

end
end NoSlip.Push

namespace NoSlip.Analysis.D
noncomputable section
open NoSlip.NS NoSlip.Push Set Filter
open scoped Topology
variable {d : ℕ} {D : Set (Space d)}

theorem inward_pushforward (hd : Regular D) :
    ∃ u : ℕ → State D → Test D,
      (∀ v, Tendsto (fun n => (u n v).value) atTop (𝓝 v.val)) ∧
      (∀ (v : State D) (q : Grad D), Dirichlet v.val q →
        Tendsto (fun n => (u n v).gradient) atTop (𝓝 q)) := by
  obtain ⟨G,hg,hc,M,ht⟩ := exists_motions hd
  obtain ⟨k,hk,hfits⟩ := choose_scales hd M
  refine ⟨fun n v => trialTest hd hg (M n) (k n) (hfits n) v.property,?_,?_⟩
  · intro v
    simp_rw [trial_value hd hg M k]
    exact trial_limit hd hg hc ht hk v.val
  · intro v q h
    apply tendsto_pi_nhds.mpr
    intro i
    simp_rw [trial_gradient hd hg M k _ _ v.property h i]
    exact column_limit hd hg hc ht hk v.val q i

theorem dirichlet_density (hd : Regular D) (v : State D) {q : Grad D}
    (h : Dirichlet v.val q) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : Test D, ‖u.value - v.val‖^2 + diss (u.gradient - q) < ε := by
  obtain ⟨u,hu,hq⟩ := inward_pushforward hd
  have h0 := ((hu v).sub_const v.val).norm.pow 2
  have h1 := tendsto_finsetSum Finset.univ (fun i _ =>
    (((tendsto_pi_nhds.mp (hq v q h) i).sub_const (q i)).norm.pow 2))
  have he : Tendsto (fun n => ‖(u n v).value - v.val‖^2 + diss ((u n v).gradient - q))
      atTop (𝓝 0) := by
    simpa only [diss,Pi.sub_apply,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      Finset.sum_const_zero,zero_add] using h0.add h1
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hε)).exists
  exact ⟨u n v,hn⟩

end
end NoSlip.Analysis.D
