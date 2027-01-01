/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.NS.GraphUnique
public import PDEControl.Domain.NS.Momentum
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-! Spatial consistency on an open domain, without a boundary extension
assumption for the classical representative. The test is compactly
supported strictly inside the domain. -/
namespace NoSlip.NS
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
variable {d : ℕ} {D : Set (Space d)} {f : Space d → Space d}
    {φ : Space d → ℝ} {v : Field D} {q : Grad D}

theorem weight_integrable_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Space d → E} (hu : ContinuousOn u D) (hf : Weight φ) (hs : tsupport φ ⊆ D) :
    Integrable (fun x => φ x • u x) volume := by
  have hc : ContinuousOn (fun x => φ x • u x) (tsupport φ) :=
    hf.1.continuousOn.smul (hu.mono hs)
  apply (hc.integrableOn_compact hf.2).integrable_of_forall_notMem_eq_zero
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem classical_ibp (hd : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    (hφ : ScalarTest φ) (hs : tsupport φ ⊆ D) (i : Fin d) :
    (∫ x in D, fderiv ℝ φ x (axis i) • f x) =
      - ∫ x in D, φ x • fderiv ℝ f x (axis i) := by
  have hw : Weight φ := ⟨hφ.1.continuous,hφ.2⟩
  have ht := (tsupport_fderiv_apply_subset ℝ (f := φ) (axis i)).trans hs
  have hc : ContinuousOn (fun x => fderiv ℝ f x (axis i)) D :=
    (hf.continuousOn_fderiv_of_isOpen hd (by simp)).clm_apply continuousOn_const
  have ha := weight_integrable_open hf.continuousOn (hφ.partialWeight i) ht
  have hb := weight_integrable_open hc hw hs
  have hp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (f := φ) (g := f) (v := axis i) ha hb (weight_integrable_open hf.continuousOn hw hs)
    (fun x _ => hφ.1.differentiable (by simp) x)
    (fun x hx => (hf.differentiableOn (by simp) x (hs hx)).differentiableAt
      (hd.mem_nhds (hs hx)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_),hp,neg_neg]
  · rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from fun h => hx (hs h)),
      zero_smul]
  · have hz :=
      image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (fun z => fderiv ℝ φ z (axis i)) from fun h => hx (ht h))
    exact (congrArg (fun r : ℝ => r • f x) hz).trans (zero_smul _ _)

theorem Sobolev.classical (h : Sobolev v q) (hd : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    (he : (fun x => v x) =ᵐ[volume.restrict D] f) (i : Fin d) :
    (fun x => q i x) =ᵐ[volume.restrict D] fun x => fderiv ℝ f x (axis i) := by
  let g := fun x => fderiv ℝ f x (axis i)
  have hc : ContinuousOn g D :=
    (hf.continuousOn_fderiv_of_isOpen hd (by simp)).clm_apply continuousOn_const
  have hq := (field_locally_integrable (q i)).locallyIntegrableOn D
  have hl : LocallyIntegrableOn g D (volume.restrict D) :=
    hc.locallyIntegrableOn hd.measurableSet
  have hv : ∀ᵐ x ∂volume.restrict D, x ∈ D → q i x - g x = 0 := by
    refine hd.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hq.sub hl) ?_
    intro ψ hψ hcomp hs
    have hp : ScalarTest ψ := ⟨hψ,hcomp⟩
    have hw : Weight ψ := ⟨hψ.continuous,hcomp⟩
    have ha : (∫ x in D, fderiv ℝ ψ x (axis i) • v x) =
        ∫ x in D, fderiv ℝ ψ x (axis i) • f x := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      exact congrArg (fun z => fderiv ℝ ψ x (axis i) • z) hx
    rw [h ψ hp hs i,classical_ibp hd hf hp hs i] at ha
    simp only [smul_sub]
    rw [integral_sub (hw.integrable (q i)) (weight_integrable_open hc hw hs).integrableOn,
      neg_inj.mp ha]
    exact sub_self _
  filter_upwards [hv,ae_restrict_mem hd.measurableSet] with x hx hm
  exact sub_eq_zero.mp (hx hm)

theorem axis_expansion (w : Space d) : ∑ i : Fin d, w i • axis i = w := by
  change ∑ i : Fin d, w i • (EuclideanSpace.single i 1 : Space d) = w
  simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w

theorem Sobolev.advect_classical (h : Sobolev v q) (hd : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    (he : (fun x => v x) =ᵐ[volume.restrict D] f) :
    ∀ᵐ x ∂volume.restrict D, ∀ w : Space d, advect w q x = fderiv ℝ f x w := by
  have hh : ∀ᵐ x ∂volume.restrict D, ∀ i, q i x = fderiv ℝ f x (axis i) :=
    ae_all_iff.mpr (h.classical hd hf he)
  filter_upwards [hh] with x hx
  intro w
  have ha := congrArg (fderiv ℝ f x) (axis_expansion w)
  simpa only [map_sum,map_smul,advect,hx] using ha

end
end NoSlip.NS
