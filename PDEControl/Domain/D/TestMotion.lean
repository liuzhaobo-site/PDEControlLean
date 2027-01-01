/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.PiolaWeight
public import PDEControl.Domain.D.PiolaSol
public import PDEControl.Domain.D.ZeroExtension
public import PDEControl.Domain.D.ScaleChoice
public import PDEControl.Domain.D.WholeWeak

@[expose] public section

/-! First regularize the zero extension on the ambient space, then
push it, with a smoothing radius chosen to fit this motion. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter MeasureTheory
open scoped ContDiff Topology
variable {d : ℕ} {D : Set (Space d)} {G : Space d → Space d} {v : NS.Field D}

def trial (m : Motion D G) (k : ℕ) (v : NS.Field D) := piola m (regularize (extendZero v) k)

theorem trial_smooth (hd : Regular D) (hg : ContDiff ℝ ∞ G)
    (m : Motion D G) (k : ℕ) (v : NS.Field D) : ContDiff ℝ ∞ (trial m k v) :=
  piola_smooth hg m (regularize_smooth (extend_mem hd.isOpen v) k)

theorem trial_support (hd : Regular D) (m : Motion D G) (k : ℕ) (v : NS.Field D) :
    tsupport (trial m k v) ⊆ m.e '' tsupport (regularize (extendZero v) k) :=
  piola_support m (regularize_compact hd (extend_support v) k).isCompact subset_closure

theorem trial_compact (hd : Regular D) (m : Motion D G) (k : ℕ) (v : NS.Field D) :
    HasCompactSupport (trial m k v) :=
  ((regularize_compact hd (extend_support v) k).isCompact.image m.e.continuous).of_isClosed_subset
    (isClosed_tsupport _) (trial_support hd m k v)

theorem trial_inside (hd : Regular D) {m : Motion D G} {k : ℕ}
    (hk : Fits m k) (v : NS.Field D) : tsupport (trial m k v) ⊆ D := by
  refine (trial_support hd m k v).trans ?_
  rintro _ ⟨x,hx,rfl⟩
  exact hk.support hd (extend_support v) hx

theorem trial_sol (hd : Regular D) (hg : ContDiff ℝ ∞ G)
    (m : Motion D G) (k : ℕ) (hv : v ∈ sol D) :
    ∀ x, divergence (trial m k v) x = 0 :=
  pointwise_of_weak (trial_smooth hd hg m k v) (trial_compact hd m k v)
    (piola_weak m (regularize_weak (extend_mem hd.isOpen v) (extend_sol hd.isOpen hv) k))

def trialTest (hd : Regular D) (hg : ContDiff ℝ ∞ G) (m : Motion D G) (k : ℕ)
    (hk : Fits m k) (hv : v ∈ sol D) : Test D where
  field := trial m k v
  smooth := trial_smooth hd hg m k v
  compact := trial_compact hd m k v
  inside := trial_inside hd hk v
  solenoidal x _ := trial_sol hd hg m k hv x

end
end NoSlip.Push
