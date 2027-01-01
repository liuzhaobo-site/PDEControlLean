/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D451_IntegralYoung
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory Filter
set_option autoImplicit false

/-- Average a constant upper bound valid almost everywhere on a
    nondegenerate interval. Only the right-hand scalar function is
    required to be integrable; no measurable choice of test vector. -/
theorem d19_average_constant_le
    {s t c D : ℝ} (hst : s < t) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc s t) volume)
    (hpoint : ∀ᵐ r ∂(volume.restrict (Ioc s t)),
      c ≤ (t - s) * f r + D) :
    c ≤ (∫ r in Ioc s t, f r) + D := by
  have hc := d13_Ioc_const_integrable hst.le c
  have hD := d13_Ioc_const_integrable hst.le D
  have hscaled : IntegrableOn (fun r => (t - s) * f r)
      (Ioc s t) volume := hf.const_mul (t - s)
  have hright : IntegrableOn (fun r => (t - s) * f r + D)
      (Ioc s t) volume := hscaled.add hD
  have hmul : (t - s) * c ≤ (t - s) * ((∫ r in Ioc s t, f r) + D) := by
    calc
      (t - s) * c = ∫ _ in Ioc s t, c :=
        (d13_Ioc_const_integral hst.le c).symm
      _ ≤ ∫ r in Ioc s t, (t - s) * f r + D :=
        integral_mono_ae hc hright hpoint
      _ = _ := by
        rw [integral_add hscaled hD, integral_const_mul,
          d13_Ioc_const_integral hst.le D]; ring
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr hst)).1 hmul

end PDEControl.NS.Energy
