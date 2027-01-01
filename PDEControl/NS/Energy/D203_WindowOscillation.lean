/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D200_WindowIntegral
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

/-- The hypothesis comparing integrals of two windows of equal positive length. -/
def d11WindowOscillation (E : ℝ → ℝ) (a b M : ℝ) : Prop :=
  ∀ s t h : ℝ, 0 < h → a ≤ s → s + h ≤ b →
    a ≤ t → t + h ≤ b →
    |d11WindowIntegral E s h - d11WindowIntegral E t h| ≤ h * M

/-- The first window minus h*M is a lower bound for the second window. -/
theorem d11_window_lower_from_comparison
    {E : ℝ → ℝ} {a b M s t h : ℝ}
    (hosc : d11WindowOscillation E a b M)
    (hh : 0 < h) (has : a ≤ s) (hsb : s + h ≤ b)
    (hat : a ≤ t) (htb : t + h ≤ b) :
    d11WindowIntegral E s h - h * M ≤ d11WindowIntegral E t h := by
  have hle := (abs_le.mp (hosc s t h hh has hsb hat htb)).2
  linarith only [hle]

end PDEControl.NS.Energy
