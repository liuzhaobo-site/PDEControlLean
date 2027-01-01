/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.TrialLimit
public import PDEControl.Domain.D.TestGraph
public import PDEControl.Domain.D.PiolaGradient
public import PDEControl.Domain.D.RegularizeDerivative

@[expose] public section

/-! Finite expansion of all derivative columns in the actual L² space. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set MeasureTheory Filter
open scoped ContDiff Topology
variable {d : ℕ} {D : Set (Space d)} {G : Space d → Space d}
variable {v : NS.Field D} {q : Grad D}

theorem trial_column (hd : Regular D) (hg : ContDiff ℝ ∞ G)
    (m : Motion D G) (k : ℕ) (h : Dirichlet v q) (i : Fin d) (y : Space d) :
    fderiv ℝ (trial m k v) y (axis i) =
      transport m (orderZero G i) (regularize (extendZero v) k) y +
      ∑ j : Fin d, transport m (orderOne G i j) (regularize (extendZero (q j)) k) y := by
  rw [trial,piola_gradient hg m (regularize_smooth (extend_mem hd.isOpen v) k)]
  simp_rw [regularize_derivative hd.isOpen h]

def columns (hd : Regular D) (hg : ContDiff ℝ ∞ G) (M : ℕ → Motion D G) (k : ℕ → ℕ)
    (v : NS.Field D) (q : Grad D) (i : Fin d) (n : ℕ) : NS.Field D :=
  weightedTrial (orderZero_family hg M i) hd k v n +
    ∑ j : Fin d, weightedTrial (orderOne_family hg M i j) hd k (q j) n

set_option maxHeartbeats 1000000 in
theorem columns_ae (hd : Regular D) (hg : ContDiff ℝ ∞ G)
    (M : ℕ → Motion D G) (k : ℕ → ℕ) (n : ℕ) (h : Dirichlet v q) (i : Fin d) :
    (fun y => columns hd hg M k v q i n y) =ᵐ[volume.restrict D]
      fun y => fderiv ℝ (trial (M n) (k n) v) y (axis i) := by
  let B := fun j => weightedTrial (orderOne_family hg M i j) hd k (q j) n
  let Z := weightedTrial (orderZero_family hg M i) hd k v n
  have he : ∀ᵐ y ∂volume.restrict D, ∀ j, B j y =
      transport (M n) (orderOne G i j) (sample k (q j) n) y :=
    ae_all_iff.mpr (fun j => weightedTrial_ae (orderOne_family hg M i j) hd k (q j) n)
  filter_upwards [Lp.coeFn_add Z (∑ j, B j),
    Lp.coeFn_fun_finsetSum Finset.univ B, weightedTrial_ae (orderZero_family hg M i) hd k v n,
    he] with y hs hsum hz hb
  change (Z + ∑ j, B j) y = _
  rw [hs,Pi.add_apply,hsum]
  unfold Z
  rw [hz]
  simp only [hb]
  exact (trial_column hd hg (M n) (k n) h i y).symm

theorem trial_gradient (hd : Regular D) (hg : ContDiff ℝ ∞ G)
    (M : ℕ → Motion D G) (k : ℕ → ℕ) (n : ℕ) (hk : Fits (M n) (k n))
    (hv : v ∈ sol D) (h : Dirichlet v q) (i : Fin d) :
    (trialTest hd hg (M n) (k n) hk hv).gradient i = columns hd hg M k v q i n :=

  Lp.ext (((trialTest hd hg (M n) (k n) hk hv).gradient_ae i).trans
    (columns_ae hd hg M k n h i).symm)

end
end NoSlip.Push
