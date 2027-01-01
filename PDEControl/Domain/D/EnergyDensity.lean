/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.TrialLimit
public import PDEControl.Domain.D.TestGraph

@[expose] public section

/-! Density of V in the solenoidal energy space H, for arbitrary
finite-energy data with weak zero normal component. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter MeasureTheory
open scoped ContDiff Topology
variable {d : ℕ} {D : Set (Space d)} {G : Space d → Space d}

theorem trial_value (hd : Regular D) (hg : ContDiff ℝ ∞ G)
    (M : ℕ → Motion D G) (k : ℕ → ℕ) (n : ℕ) (hk : Fits (M n) (k n))
    {v : NS.Field D} (hv : v ∈ sol D) :
    (trialTest hd hg (M n) (k n) hk hv).value =
      weightedTrial (weight_family hg M) hd k v n := by
  apply Lp.ext
  exact (NS.Test.value_ae _).trans (weightedTrial_ae (weight_family hg M) hd k v n).symm

theorem energy_density (hd : Regular D) (v : State D) :
    ∃ u : ℕ → Test D, Tendsto (fun n => (u n).value) atTop (𝓝 v.val) := by
  obtain ⟨G,hg,hc,M,ht⟩ := exists_motions hd
  obtain ⟨k,hk,hfits⟩ := choose_scales hd M
  refine ⟨fun n => trialTest hd hg (M n) (k n) (hfits n) v.property,?_⟩
  simp_rw [trial_value hd hg M k]
  exact trial_limit hd hg hc ht hk v.val

theorem dense_V_in_H (hd : Regular D) :
    Dense {v : State D | ∃ e : ℝ, V D v e} := by
  intro v
  obtain ⟨u,hu⟩ := energy_density hd v
  let w := fun n => (⟨(u n).value,(u n).value_sol⟩ : State D)
  have h : Tendsto w atTop (𝓝 v) := tendsto_subtype_rng.mpr hu
  exact mem_closure_of_tendsto h (Eventually.of_forall fun n => ⟨_,(u n).in_V⟩)

end
end NoSlip.Push
