/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D248_IntervalMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PDEControl.NS.Energy

open MeasureTheory Set Filter
set_option autoImplicit false

/-- A good representative of a time function can be selected at or below
    its exact mean square. The zero-integral case needs no division by A:
    equality in the integral monotonicity theorem handles it. -/
theorem d13_exists_good_time
    {a b : ℝ} (hab : a < b) {F : ℝ → ℝ} {P : ℝ → Prop}
    (hF2 : IntegrableOn (fun z => F z ^ 2) (Ioc a b) volume)
    (hP : ∀ᵐ z ∂(volume.restrict (Ioc a b)), P z) :
    ∃ r ∈ Ioc a b, P r ∧
      (b - a) * F r ^ 2 ≤ ∫ z in Ioc a b, F z ^ 2 := by
  let A : ℝ := ∫ z in Ioc a b, F z ^ 2
  let c : ℝ := A / (b-a)
  have hlen : 0 < b-a := sub_pos.mpr hab
  by_contra hbad
  have hstrict : ∀ᵐ z ∂(volume.restrict (Ioc a b)), c < F z ^ 2 := by
    filter_upwards [hP, ae_restrict_mem (μ := volume) measurableSet_Ioc] with z hp hz
    have hgt : A < (b-a) * F z ^ 2 := by
      apply lt_of_not_ge
      intro hle
      exact hbad ⟨z, hz, hp, hle⟩
    change A / (b-a) < F z ^ 2
    apply (div_lt_iff₀ hlen).2
    simpa only [mul_comm] using hgt
  have hc : IntegrableOn (fun _ : ℝ => c) (Ioc a b) volume :=
    d13_Ioc_const_integrable hab.le c
  have heq : (∫ _ in Ioc a b, c) = ∫ z in Ioc a b, F z ^ 2 := by
    rw [d13_Ioc_const_integral hab.le]
    change (b-a) * (A / (b-a)) = A
    field_simp [ne_of_gt hlen]
  have hle : (fun _ : ℝ => c) ≤ᵐ[volume.restrict (Ioc a b)]
      (fun z => F z ^ 2) :=
    hstrict.mono (fun _ hz => hz.le)
  have hae := (integral_eq_iff_of_ae_le hc hF2 hle).1 heq
  have hfalse : ∀ᵐ z : ℝ ∂(volume.restrict (Ioc a b)), False := by
    filter_upwards [hstrict, hae] with z hz he
    exact (ne_of_lt hz) he
  exact d13_Ioc_not_ae_false hab hfalse

end PDEControl.NS.Energy
