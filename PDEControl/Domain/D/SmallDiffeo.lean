/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.SmallHomeomorphism
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-! An open-neighborhood argument on the compact support of DG
gives uniform invertibility of the derivative even on an unbounded
ambient space. -/
namespace NoSlip.Push
noncomputable section
open Set Filter
open scoped Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : E → E}

def differential (G : E → E) (t : ℝ) (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + t • fderiv ℝ G x

theorem perturb_deriv (hg : ContDiff ℝ ∞ G) (t : ℝ) (x : E) :
    HasFDerivAt (perturb G t) (differential G t x) x :=
  (hasFDerivAt_id x).add (((hg.differentiable (by simp)) x).hasFDerivAt.const_smul t)

theorem perturb_smooth (hg : ContDiff ℝ ∞ G) (t : ℝ) :
    ContDiff ℝ ∞ (perturb G t) := contDiff_id.add (contDiff_const.smul hg)

theorem differential_continuous (hg : ContDiff ℝ ∞ G) :
    Continuous (fun z : ℝ × E => differential G z.1 z.2) :=
  continuous_const.add (continuous_fst.smul ((hg.continuous_fderiv (by simp)).comp continuous_snd))

theorem differential_zero (G : E → E) (x : E) :
    differential G 0 x = ContinuousLinearMap.id ℝ E := by simp [differential]

variable [CompleteSpace E]
theorem uniform_invertible (hg : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x, (differential G t x).IsInvertible := by
  have hk : IsCompact (tsupport (fderiv ℝ G)) := hc.fderiv ℝ
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ tsupport (fderiv ℝ G),
      (differential G t x).IsInvertible := by
    apply hk.eventually_forall_of_forall_eventually
    intro x _
    have h0 : (differential G 0 x).IsInvertible :=
      ⟨ContinuousLinearEquiv.refl ℝ E,(differential_zero _ _).symm⟩
    exact ((differential_continuous hg).tendsto (0,x)).eventually h0.eventually_nhds
  filter_upwards [h] with t ht x
  by_cases hx : x ∈ tsupport (fderiv ℝ G)
  · exact ht x hx
  · rw [differential,image_eq_zero_of_notMem_tsupport hx,smul_zero,add_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩

theorem small_diffeomorphism (hg : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ e : E ≃ₜ E, ⇑e = perturb G t ∧
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ x, HasFDerivAt e (differential G t x) x ∧ (differential G t x).IsInvertible) := by
  filter_upwards [small_homeomorphism hg hc,uniform_invertible hg hc] with t ht hi
  obtain ⟨e,he⟩ := ht
  have hs : ContDiff ℝ ∞ e := by rw [he]; exact perturb_smooth hg t
  have hd (x) : HasFDerivAt e (differential G t x) x := by rw [he]; exact perturb_deriv hg t x
  refine ⟨e,he,hs,?_,fun x => ⟨hd x,hi x⟩⟩
  have hinv (x) := (show ∃ A : E ≃L[ℝ] E, (A : E →L[ℝ] E) = differential G t x from hi x)
  choose A hA using hinv
  exact e.contDiff_symm (f₀' := A) (fun x => by rw [hA]; exact hd x) hs

end
end NoSlip.Push
