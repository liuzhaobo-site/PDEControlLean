/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory
set_option autoImplicit false

def d13WeakContinuousOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u : ℝ → H) (S : Set ℝ) : Prop :=
  ∀ L : H →L[ℝ] ℝ, ContinuousOn (fun t => L (u t)) S

def d13TestEstimate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (a b : ℝ) (u : ℝ → H)
    (F G : ℝ → ℝ) (P : ℝ → Prop) : Prop :=
  ∀ r s t : ℝ, r ∈ Icc a b → s ∈ Icc a b → t ∈ Icc a b →
    P r → s ≤ t →
    |inner ℝ (u r) (u t - u s)| ≤
      F r * (∫ x in Ioc s t, G x)

noncomputable def d13DistanceSq {H : Type*} [NormedAddCommGroup H]
    (u : ℝ → H) (w : H) (z : ℝ) : ℝ := ‖u z - w‖ ^ 2

theorem d13_test_inner_continuousOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℝ → H} {S : Set ℝ} (hw : d13WeakContinuousOn u S)
    (w : H) :
    ContinuousOn (fun t => inner ℝ w (u t)) S := by
  exact hw (innerSL ℝ w)

end PDEControl.NS.Energy
