/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.MovingLimit
public import PDEControl.Domain.D.TestMotion

@[expose] public section

/-! Diagonal strong convergence. All finite-energy fields have
this limit; the solenoidal condition is used only to make the trials
divergence-free. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter MeasureTheory
open scoped ContDiff Topology
variable {d : ℕ} {D : Set (Space d)} {G : Space d → Space d}
variable {M : ℕ → Motion D G} {A : MatrixField d} {c : ℝ} {k : ℕ → ℕ}

def sample (k : ℕ → ℕ) (v : NS.Field D) (n : ℕ) := regularize (extendZero v) (k n)

theorem sample_cont (hd : Regular D) (k : ℕ → ℕ) (v : NS.Field D) (n : ℕ) :
    Continuous (sample k v n) := (regularize_smooth (extend_mem hd.isOpen v) (k n)).continuous

def weightedTrial (h : Family M A c) (hd : Regular D) (k : ℕ → ℕ) (v : NS.Field D)
    (n : ℕ) : NS.Field D := (h.transport_mem hd (sample_cont hd k v n) n).toLp _

theorem weightedTrial_ae (h : Family M A c) (hd : Regular D) (k : ℕ → ℕ)
    (v : NS.Field D) (n : ℕ) :
    (fun x => weightedTrial h hd k v n x) =ᵐ[volume.restrict D]
      transport (M n) A (sample k v n) :=
  (h.transport_mem hd (sample_cont hd k v n) n).coeFn_toLp

theorem weightedTrial_limit (h : Family M A c) (hd : Regular D)
    (hg : Continuous G) (hc : HasCompactSupport G)
    (ht : Tendsto (fun n => (M n).t) atTop (𝓝 0))
    (hk : Tendsto k atTop atTop) (v : NS.Field D) :
    Tendsto (weightedTrial h hd k v) atTop (𝓝 (c • v)) := by
  have h0 := extend_mem hd.isOpen v
  have he := h.moving_limit hd hg hc ht (sample_cont hd k v)
    (fun n => regularize_mem h0 (k n)) h0 ((regularize_limit h0).comp hk)
  rw [extend_back hd.isOpen] at he
  exact he

theorem trial_limit (hd : Regular D) (hg : ContDiff ℝ ∞ G) (hc : HasCompactSupport G)
    (ht : Tendsto (fun n => (M n).t) atTop (𝓝 0)) (hk : Tendsto k atTop atTop)
    (v : NS.Field D) :
    Tendsto (weightedTrial (weight_family hg M) hd k v) atTop (𝓝 v) := by
  simpa only [one_smul] using
    weightedTrial_limit (weight_family hg M) hd hg.continuous hc ht hk v

end
end NoSlip.Push
