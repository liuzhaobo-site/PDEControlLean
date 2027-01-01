/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.NS.Energy.D281_PrimitiveDifference
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

namespace PDEControl.NS.Energy

open Set MeasureTheory
set_option autoImplicit false

/-- An ordered interval budget gives a symmetric scalar modulus, for any
    metric-valued curve. No continuity of that curve is assumed. -/
theorem d14_primitive_control_of_ordered
    {X : Type*} [PseudoMetricSpace X]
    {a b K : ℝ} {u : ℝ → X} {q : ℝ → ℝ}
    (hK : 0 ≤ K)
    (hq : IntegrableOn q (Ioc a b) volume)
    (horder : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b →
      dist (u t) (u s) ^ 2 ≤ K * (∫ x in Ioc s t, q x)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      dist (u t) (u s) ^ 2 ≤
        K * |d14Primitive a q t - d14Primitive a q s| := by
  intro s hs t ht
  rcases lt_trichotomy s t with hst | heq | hts
  · have h := horder s t hs.1 hst.le ht.2
    rw [← d14_primitive_sub hq hs.1 hst.le ht.2] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hK)
  · subst t
    simp
  · have h := horder t s ht.1 hts.le hs.2
    rw [← d14_primitive_sub hq ht.1 hts.le hs.2] at h
    rw [dist_comm (u s) (u t)] at h
    calc
      _ ≤ K * (d14Primitive a q s - d14Primitive a q t) := h
      _ ≤ K * |d14Primitive a q s - d14Primitive a q t| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hK
      _ = _ := by rw [abs_sub_comm
        (d14Primitive a q s) (d14Primitive a q t)]

end PDEControl.NS.Energy
