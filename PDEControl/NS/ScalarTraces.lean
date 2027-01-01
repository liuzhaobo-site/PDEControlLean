/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology Interval

namespace PDEControl.NS.ScalarTraces

/-- The scalar trajectory is only constrained on the time slab.
Exclude the singleton right endpoint, and use the local function
identity on an open neighborhood to obtain a two-sided derivative. -/
theorem c15_ae_hasDerivAt_of_integral_identity
    {a b : ℝ} (hab : a < b) (A G : ℝ → ℝ)
    (hG : IntegrableOn G (Ioc a b) volume)
    (hA : ∀ r ∈ Icc a b,
      A r - A a = ∫ s in Ioc a r, G s) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt A (G t) t := by
  have hI : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).2 hG
  have hdiff := hI.ae_hasDerivAt_integral
  have hnotb : ∀ᵐ t ∂volume, t ≠ b := by
    simp [ae_iff, measure_singleton]
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hdiff, hnotb] with t ht htb
  intro hmem
  have hlt : t < b := lt_of_le_of_ne hmem.2 htb
  have ha : a ∈ uIcc a b := by
    rw [uIcc_of_le hab.le]
    exact ⟨le_rfl, hab.le⟩
  have ht' : t ∈ uIcc a b := by
    rw [uIcc_of_le hab.le]
    exact ⟨hmem.1.le, hmem.2⟩
  have hd := (ht ht' a ha).add_const (A a)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hmem.1 hlt] with r hr
  change A r = (∫ s in a..r, G s) + A a
  rw [intervalIntegral.integral_of_le hr.1.le]
  exact sub_eq_iff_eq_add.mp (hA r ⟨hr.1.le, hr.2.le⟩)

/-- Countably many scalar trajectories have a common full-measure
time set. No intersection indexed by an arbitrary uncountable type
is taken. -/
theorem c15_ae_countable_integral_identities
    {κ : Type*} [Countable κ]
    {a b : ℝ} (hab : a < b) (A G : κ → ℝ → ℝ)
    (hG : ∀ j, IntegrableOn (G j) (Ioc a b) volume)
    (hA : ∀ j r, r ∈ Icc a b →
      A j r - A j a = ∫ s in Ioc a r, G j s) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      ∀ j, HasDerivAt (A j) (G j t) t := by
  exact ae_all_iff.2 (fun j =>
    c15_ae_hasDerivAt_of_integral_identity hab (A j) (G j)
      (hG j) (hA j))

end PDEControl.NS.ScalarTraces
