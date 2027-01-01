/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D204_WindowAverageBound
public import PDEControl.NS.Energy.D205_ArbitrarilyFineGrid
public import PDEControl.NS.Energy.D208_PointwiseFromWindows

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory

/-- Core version. Nonnegativity of E and M is not needed for this implication.
    All window estimates used below are derived from the two integral hypotheses. -/
theorem d11_energy_pointwise_bound_core
    {a b M : ℝ} {E : ℝ → ℝ}
    (hab : a < b)
    (hE : IntegrableOn E (Ioc a b))
    (hlsc : LowerSemicontinuousOn E (Icc a b))
    (havg : (∫ r in Ioc a b, E r) ≤ (b - a) * M)
    (hosc : d11WindowOscillation E a b M) :
    ∀ x ∈ Icc a b, E x ≤ 2 * M := by
  apply d11_pointwise_le_of_small_windows hE hlsc
  intro δ hδ
  obtain ⟨n, h, hn, hh, hhδ, hhLen, hlen⟩ :=
    d11_choose_equal_step hab hδ
  refine ⟨h, hh, hhδ, hhLen, ?_⟩
  intro s has hsb
  exact d11_equal_window_bound hab.le hn hh hlen hE havg hosc has hsb

/-- The requested statement, in the original Ioc-integral notation.
    The redundant sign assumptions are retained for the energy application. -/
theorem d11_energy_pointwise_bound
    (a b : ℝ) (E : ℝ → ℝ) (M : ℝ)
    (hab : a < b) (_hM : 0 ≤ M)
    (hE : IntegrableOn E (Ioc a b))
    (_hE_nonneg : ∀ x ∈ Icc a b, 0 ≤ E x)
    (hlsc : LowerSemicontinuousOn E (Icc a b))
    (havg : (∫ r in Ioc a b, E r) ≤ (b - a) * M)
    (hosc : ∀ s t h : ℝ, 0 < h → a ≤ s → s + h ≤ b →
      a ≤ t → t + h ≤ b →
      |(∫ r in Ioc s (s + h), E r) -
        (∫ r in Ioc t (t + h), E r)| ≤ h * M) :
    ∀ x ∈ Icc a b, E x ≤ 2 * M := by
  have hosc' : d11WindowOscillation E a b M := by
    intro s t h hh has hsb hat htb
    exact hosc s t h hh has hsb hat htb
  exact d11_energy_pointwise_bound_core hab hE hlsc havg hosc'

end PDEControl.NS.Energy
