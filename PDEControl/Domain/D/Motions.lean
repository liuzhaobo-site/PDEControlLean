/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.JacobianBounds
public import PDEControl.Domain.D.UniformPush
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

@[expose] public section

/-! A sequence of smooth orientation-preserving inward diffeomorphisms.
The estimates include the inverse and hold without a lower bound on d. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS NoSlip.Charts Set Filter
open scoped Topology ContDiff
variable {d : ℕ} {D : Set (Space d)} {G : Space d → Space d}

structure Motion (D : Set (Space d)) (G : Space d → Space d) where
  t : ℝ
  pos : 0 < t
  e : Space d ≃ₜ Space d
  formula : ⇑e = perturb G t
  smooth : ContDiff ℝ ∞ e
  inverse : ContDiff ℝ ∞ e.symm
  deriv : ∀ x, HasFDerivAt e (differential G t x) x
  inside : MapsTo e (closure D) D
  bound : ∀ x, Controlled (differential G t x)

theorem exists_motions (hd : Regular D) :
    ∃ G : Space d → Space d, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      ∃ M : ℕ → Motion D G, Tendsto (fun n => (M n).t) atTop (𝓝 0) := by
  obtain ⟨s,hs⟩ := finite_patches hd
  let G := fun x => -outwardField s x
  have hg : ContDiff ℝ ∞ G := (outward_smooth s).neg
  have hc : HasCompactSupport G := (outward_compact s).comp_left (g := fun v => -v) (neg_zero (G := Space d))
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ m : Motion D G, m.t = t := by
    filter_upwards [uniform_move hd s hs, self_mem_nhdsWithin,
      (small_diffeomorphism hg hc).filter_mono nhdsWithin_le_nhds,
      (uniform_control hg hc).filter_mono nhdsWithin_le_nhds] with t ht hp he hA
    obtain ⟨e,he,h1,h2,h3⟩ := he
    have hi : MapsTo e (closure D) D := by rw [he]; exact ht
    exact ⟨⟨t,hp,e,he,h1,h2,fun x => (h3 x).1,hi,hA⟩,rfl⟩
  obtain ⟨u,hu,h⟩ := exists_seq_forall_of_frequently hm.frequently
  choose M hM using h
  exact ⟨G,hg,hc,M,by simp_rw [hM]; exact hu.mono_right nhdsWithin_le_nhds⟩

theorem Motion.det_pos (m : Motion D G) (x) : 0 < (differential G m.t x).det :=
  lt_trans (by norm_num : (0:ℝ) < 1/2) (m.bound x).1

end
end NoSlip.Push
