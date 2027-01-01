/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D200_WindowIntegral
public import PDEControl.NS.Energy.D206_EndpointWindow
public import PDEControl.NS.Energy.D207_LowerSemicontinuousLocal
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory

/-- An arbitrarily fine family of uniform window upper bounds, together with
    relative lower semicontinuity, controls every point, including endpoints.
    This lemma is a pure real-analysis bridge, not a pointwise assumption. -/
theorem d11_pointwise_le_of_small_windows
    {E : ℝ → ℝ} {a b K : ℝ}
    (hE : IntegrableOn E (Ioc a b))
    (hlsc : LowerSemicontinuousOn E (Icc a b))
    (hsmall : ∀ δ : ℝ, 0 < δ →
      ∃ h : ℝ, 0 < h ∧ h < δ ∧ h ≤ b - a ∧
        ∀ s : ℝ, a ≤ s → s + h ≤ b →
          d11WindowIntegral E s h ≤ h * K) :
    ∀ x ∈ Icc a b, E x ≤ K := by
  intro x hx
  by_contra hnot
  have hgt : K < E x := lt_of_not_ge hnot
  let c : ℝ := (K + E x) / 2
  have hKc : K < c := by dsimp [c]; linarith
  have hcE : c < E x := by dsimp [c]; linarith
  obtain ⟨δ, hδ, hlocal⟩ := d11_lsc_local_lower hlsc hx hcE
  obtain ⟨h, hh, hhδ, hhLen, hbound⟩ := hsmall δ hδ
  obtain ⟨s, has, hsb, _hxs, hnear⟩ :=
    d11_window_near_point hx hh hhLen hhδ
  have hlower : h * c ≤ d11WindowIntegral E s h := by
    apply d11_window_integral_lower hE hh.le has hsb
    intro y hy
    obtain ⟨hyIcc, hyball⟩ := hnear y hy
    exact (hlocal y hyIcc hyball).le
  have hupper : d11WindowIntegral E s h ≤ h * K :=
    hbound s has hsb
  have hcK : c ≤ K := le_of_mul_le_mul_left (hlower.trans hupper) hh
  exact (not_le_of_gt hKc) hcK

end PDEControl.NS.Energy
