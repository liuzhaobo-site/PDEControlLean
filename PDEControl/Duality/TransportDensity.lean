module
public import PDEControl.Duality.TransportFlux
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open Set MeasureTheory
variable {D : Set (ℝ × ℝ)} {V u f φ : ℝ × ℝ → ℝ}

/-- Local L¹ assumptions for the state, its conservative flux and the source on an open region. -/
def TransportData (D : Set (ℝ × ℝ)) (V u f : ℝ × ℝ → ℝ) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn u D volume ∧ LocallyIntegrableOn (u*V) D volume ∧
    LocallyIntegrableOn f D volume

/-- Function-valued conservative transport on an open region, tested by iterated Lebesgue integrals. -/
def TransportDensity (D : Set (ℝ × ℝ)) (V u f : ℝ × ℝ → ℝ) : Prop :=
  TransportData D V u f ∧ ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    tsupport φ ⊆ D →
      (∫ t, ∫ x, u (x,t) * materialDerivative V φ (x,t) + f (x,t) * φ (x,t)) = 0

/-- A tested residual vanishes off the test support, including the derivative term. -/
theorem transport_residual_zero (V u f φ : ℝ × ℝ → ℝ) {z : ℝ × ℝ} (hz : z ∉ tsupport φ) :
    u z * materialDerivative V φ z + f z * φ z = 0 := by
  have hd : z ∉ tsupport (fderiv ℝ φ) := fun h => hz (tsupport_fderiv_subset ℝ h)
  simp [materialDerivative, image_eq_zero_of_notMem_tsupport hd, image_eq_zero_of_notMem_tsupport hz]

/-- Separate local integrability of the three coefficients implies integrability of every tested residual. -/
theorem transport_residual_integrable (h : TransportData D V u f) (hp : ContDiff ℝ 1 φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    Integrable (fun z => u z * materialDerivative V φ z + f z * φ z) volume := by
  obtain ⟨hd,hu,hv,hf⟩ := h
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp ?_
  · intro z hz
    exact by_contra fun hn => hz (transport_residual_zero V u f φ hn)
  have c (v : ℝ × ℝ) : Continuous (fun z => fderiv ℝ φ z v) :=
    (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  have i := ((hu.mul_continuousOn (c (0,1)).continuousOn hd.isLocallyClosed).add
    (hv.mul_continuousOn (c (1,0)).continuousOn hd.isLocallyClosed)).add
    (hf.mul_continuousOn hp.continuous.continuousOn hd.isLocallyClosed)
  have e : (fun z => u z * materialDerivative V φ z + f z * φ z) =
      ((fun z => u z * fderiv ℝ φ z (0,1)) + (fun z => (u*V) z * fderiv ℝ φ z (1,0))) +
        (fun z => f z * φ z) := by
    funext z
    have hvz : (V z, (1:ℝ)) = ((0,1) : ℝ × ℝ) + V z • ((1,0) : ℝ × ℝ) := by ext <;> simp
    simp only [Pi.add_apply, materialDerivative, hvz, map_add, map_smul, smul_eq_mul, Pi.mul_apply]
    ring
  rw [e]
  exact i.integrableOn_compact_subset hs hk

/-- The iterated formulation is exactly the Lebesgue weak balance together with local L¹ data. -/
theorem transport_density_iff :
    TransportDensity D V u f ↔ TransportData D V u f ∧ WeakTransport volume D V u f := by
  constructor
  · rintro ⟨h,e⟩
    refine ⟨h,fun ψ hp hk hs => ?_⟩
    have hi := transport_residual_integrable h hp hk hs
    exact ⟨hi,(integral_prod_symm _ hi).trans (e ψ hp hk hs)⟩
  · rintro ⟨h,e⟩
    refine ⟨h,fun ψ hp hk hs => ?_⟩
    obtain ⟨hi,hz⟩ := e ψ hp hk hs
    exact (integral_prod_symm _ hi).symm.trans hz

/-- Classical flux balance gives a locally integrable weak solution for a continuous source. -/
theorem transport_density_of_flux (hd : IsOpen D) (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 (u*V)) (hf : Continuous f)
    (he : ∀ z ∈ D, f z = fderiv ℝ u z (0,1) + fderiv ℝ (u*V) z (1,0)) :
    TransportDensity D V u f :=
  transport_density_iff.mpr ⟨⟨hd,hu.continuous.locallyIntegrable.locallyIntegrableOn D,
    hv.continuous.locallyIntegrable.locallyIntegrableOn D,hf.locallyIntegrable.locallyIntegrableOn D⟩,
    transport_of_flux hu hv he⟩
end PDEControl.Duality
