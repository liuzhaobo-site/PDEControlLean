/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.MulAction

@[expose] public section

/-! A small globally Lipschitz displacement of the identity is
a homeomorphism on the *whole* ambient space, not just on the domain. -/
namespace NoSlip.Push
noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def perturb (G : E → E) (t : ℝ) (x : E) := x + t • G x

theorem homeomorph_of_lipschitz {G : E → E} {K : ℝ≥0}
    (hg : LipschitzWith K G) {t : ℝ} (ht : ‖t‖₊ * K < 1) :
    ∃ e : E ≃ₜ E, ⇑e = perturb G t := by
  let A := ContinuousLinearEquiv.refl ℝ E
  have h : ApproximatesLinearOn (perturb G t) (A : E →L[ℝ] E) univ (‖t‖₊ * K) := by
    apply LipschitzOnWith.approximatesLinearOn
    have he : perturb G t - ⇑(A : E →L[ℝ] E) = (t • · : E → E) ∘ G := by
      funext x
      change x + t • G x - x = t • G x
      exact add_sub_cancel_left _ _
    rw [he]
    exact ((lipschitzWith_smul t).comp hg).lipschitzOnWith
  have hc : Subsingleton E ∨ ‖t‖₊ * K < ‖(A.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with he|he
    · exact .inl he
    right
    change ‖t‖₊ * K < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    rwa [ContinuousLinearMap.nnNorm_id,inv_one]
  exact ⟨h.toHomeomorph _ hc,rfl⟩

theorem small_homeomorphism {G : E → E} (hg : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ e : E ≃ₜ E, ⇑e = perturb G t := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg (by simp)
  have h : Continuous (fun t : ℝ => ‖t‖₊ * K) := continuous_nnNorm.mul continuous_const
  have hs : ‖(0 : ℝ)‖₊ * K < 1 := by simp
  exact ((h.tendsto 0).eventually (gt_mem_nhds hs)).mono fun _ ht =>
    homeomorph_of_lipschitz hK ht

end
end NoSlip.Push
