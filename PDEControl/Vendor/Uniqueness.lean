/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import PDEControl.Vendor.Continuous
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public section

open AddCircle Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace MeasureTheory

variable {T : ℝ} [Fact (0 < T)]

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f g : AddCircle T → E}

/-- **Uniqueness of Fourier coefficients for integrable functions.** An integrable function on the
circle whose Fourier coefficients all vanish is zero almost everywhere. -/
theorem Integrable.ae_eq_zero_of_forall_fourierCoeff_eq_zero (hf : Integrable f haarAddCircle)
    (h : ∀ n, AddCircle.fourierCoeff f n = 0) : f =ᵐ[haarAddCircle] 0 :=
  hf.ae_eq_zero_of_forall_integral_smul_eq_zero fun φ ↦ by
    simpa [Complex.coe_smul] using hf.integral_smul_eq_zero_of_span_closure_eq_top
      AddCircle.span_fourier_closure_eq_top (forall_mem_range.2 fun n ↦ by
        simpa [AddCircle.fourierCoeff, -AddCircle.fourier_apply] using h (-n))
      ⟨fun t ↦ (φ t : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩

/-- Integrable functions on the circle with the same Fourier coefficients agree almost
everywhere. -/
theorem Integrable.ae_eq_of_forall_fourierCoeff_eq (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle) (h : ∀ n,
        AddCircle.fourierCoeff f n = AddCircle.fourierCoeff g n) :
    f =ᵐ[haarAddCircle] g := by
  have hfg := (hf.sub hg).ae_eq_zero_of_forall_fourierCoeff_eq_zero fun n ↦ by
    have hn := h n
    simp only [AddCircle.fourierCoeff, Pi.sub_apply, smul_sub] at hn ⊢
    rw [integral_sub (hf.fourier_smul _) (hg.fourier_smul _), hn, sub_self]
  filter_upwards [hfg] with t ht
  simpa [sub_eq_zero] using ht

/-- **Uniqueness of Fourier coefficients on an interval.** A function integrable on `(a, b]` whose
Fourier coefficients on `[a, b]` all vanish is zero almost everywhere on `(a, b]`. -/
theorem IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero {a b : ℝ} (hab : a < b)
    {f : ℝ → E} (hf : IntegrableOn f (Ioc a b)) (h : ∀ n : ℤ,
        AddCircle.fourierCoeffOn hab f n = 0) :
    f =ᵐ[volume.restrict (Ioc a b)] 0 := by
  have : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
  have hIoc : Ioc a (a + (b - a)) = Ioc a b := by rw [add_sub_cancel]
  have hc : ENNReal.ofReal (b - a) ≠ 0 := by simpa using hab
  -- Transport `f` to the circle of length `b - a`. By definition, `fourierCoeffOn` is the
  -- Fourier coefficient of this lift.
  have hlift : (fun x : ℝ ↦ liftIoc (b - a) a f x) =ᵐ[volume.restrict (Ioc a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact liftIoc_coe_apply (hIoc ▸ hx)
  have hint : Integrable (liftIoc (b - a) a f) haarAddCircle := by
    rw [← integrable_smul_measure hc ENNReal.ofReal_ne_top, ← volume_eq_smul_haarAddCircle]
    exact ((measurePreserving_subtypeVal measurableSet_Ioc).comp
      (measurePreserving_equivIoc _)).integrable_comp_of_integrable (hIoc ▸ hf)
  have hzero := hint.ae_eq_zero_of_forall_fourierCoeff_eq_zero fun n ↦ by
    simpa only [AddCircle.fourierCoeffOn] using h n
  rw [Filter.EventuallyEq, ← Measure.ae_ennreal_smul_measure_eq hc,
    ← volume_eq_smul_haarAddCircle] at hzero
  exact hlift.symm.trans
    ((hIoc ▸ AddCircle.measurePreserving_mk (b - a) a).quasiMeasurePreserving.ae_eq_comp hzero)

end Uniqueness

end MeasureTheory
