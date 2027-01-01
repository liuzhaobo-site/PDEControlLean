/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.WholeMollifier
public import PDEControl.Domain.D.Motions

@[expose] public section

/-! Choose the smoothing radius separately for each inward motion.
No uniform margin is asserted as the motions approach the identity. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter MeasureTheory
open scoped Pointwise Topology
variable {d : ℕ} {D : Set (Space d)} {G : Space d → Space d}

def Fits (m : Motion D G) (k : ℕ) : Prop :=
  tsupport (bump d k) + closure D ⊆ m.e ⁻¹' D

theorem choose_scales (hd : Regular D) (M : ℕ → Motion D G) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ n, Fits (M n) (k n) := by
  have h (n : ℕ) : ∃ k, n ≤ k ∧ Fits (M n) k := by
    have hu : IsOpen ((M n).e ⁻¹' D) := hd.isOpen.preimage (M n).e.continuous
    have hi : closure D ⊆ (M n).e ⁻¹' D := (M n).inside
    exact ((eventually_ge_atTop n).and (bump_inside hu hd.bounded.isCompact_closure hi)).exists
  choose k hk using h
  exact ⟨k,tendsto_atTop_mono (fun n => (hk n).1) tendsto_id,fun n => (hk n).2⟩

theorem Fits.support {m : Motion D G} {k : ℕ} (h : Fits m k) (hd : Regular D)
    {f : Space d → Space d} (hf : Function.support f ⊆ closure D) :
    tsupport (regularize f k) ⊆ m.e ⁻¹' D :=
  (regularize_supp hd.bounded.isCompact_closure hf k).trans h

theorem regularize_compact (hd : Regular D) {f : Space d → Space d}
    (hf : Function.support f ⊆ closure D) (k : ℕ) : HasCompactSupport (regularize f k) :=
  ((bump_test d k).2.isCompact.add hd.bounded.isCompact_closure).of_isClosed_subset
    (isClosed_tsupport _) (regularize_supp hd.bounded.isCompact_closure hf k)

end
end NoSlip.Push
