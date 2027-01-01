/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D456_EnergyIncrement
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory Filter
set_option autoImplicit false

/-- Main result for the scalar energy of a weakly continuous Hilbert
    trajectory. The hypotheses are exactly those of
    d14_hilbert_primitive_control; no additional regularity of u. -/
theorem d19_hilbert_energy_absolutelyContinuousOnInterval
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {a b M : ℝ} (hab : a < b) (u : ℝ → H)
    (hw : d13WeakContinuousOn u (Icc a b))
    (hM : ∀ x ∈ Icc a b, ‖u x‖ ≤ M)
    (F G : ℝ → ℝ) (P : ℝ → Prop)
    (hF : IntegrableOn F (Ioc a b) volume)
    (hG : IntegrableOn G (Ioc a b) volume)
    (hF2 : IntegrableOn (fun x => F x ^ 2) (Ioc a b) volume)
    (hG2 : IntegrableOn (fun x => G x ^ 2) (Ioc a b) volume)
    (hFn : ∀ x, 0 ≤ F x) (hGn : ∀ x, 0 ≤ G x)
    (hP : ∀ᵐ x ∂(volume.restrict (Ioc a b)), P x)
    (htest : d13TestEstimate a b u F G P) :
    AbsolutelyContinuousOnInterval (fun t => ‖u t‖ ^ 2) a b := by
  let q : ℝ → ℝ := fun x => F x ^ 2 + G x ^ 2
  have hq : IntegrableOn q (Ioc a b) volume := hF2.add hG2
  have hqn : ∀ x, 0 ≤ q x := by
    intro x
    exact add_nonneg (sq_nonneg (F x)) (sq_nonneg (G x))
  apply d19_ac_of_integral_increments (q := q) (K := 65)
    hab.le (by norm_num) hq hqn
  intro s t has hst htb
  rw [Real.dist_eq]
  exact d19_hilbert_energy_increment_65 hab u hw hM F G P
    hF hG hF2 hG2 hFn hGn hP htest s t has hst htb

end PDEControl.NS.Energy
