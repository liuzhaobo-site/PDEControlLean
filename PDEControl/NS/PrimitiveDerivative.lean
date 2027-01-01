/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.Restrict

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology Interval

namespace PDEControl.NS.PrimitiveDerivative

/-- Local L¹ is sufficient for the a.e. ordinary derivative of the
actual set-integral primitive. The result also works for Banach-valued
G; the set and oriented integrals agree locally at every t>a. -/
theorem c15_ae_hasDerivAt_setIntegral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} (hab : a < b) (G : ℝ → F)
    (hG : IntegrableOn G (Ioc a b) volume) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      HasDerivAt (fun s => ∫ r in Ioc a s, G r) (G t) t := by
  have hI : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 hG
  have hdiff := hI.ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hdiff] with t ht
  intro htmem
  have ha : a ∈ uIcc a b := by
    rw [uIcc_of_le hab.le]
    exact ⟨le_rfl, hab.le⟩
  have ht' : t ∈ uIcc a b := by
    rw [uIcc_of_le hab.le]
    exact ⟨htmem.1.le, htmem.2⟩
  have hder := ht ht' a ha
  apply hder.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds htmem.1] with s hs
  exact (intervalIntegral.integral_of_le (show a < s from hs).le).symm

/-- The scalar derivative-function formulation. -/
theorem c15_ae_deriv_setIntegral
    {a b : ℝ} (hab : a < b) (G : ℝ → ℝ)
    (hG : IntegrableOn G (Ioc a b) volume) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      deriv (fun s => ∫ r in Ioc a s, G r) t = G t := by
  filter_upwards [c15_ae_hasDerivAt_setIntegral hab G hG] with t ht
  exact ht.deriv

end PDEControl.NS.PrimitiveDerivative
