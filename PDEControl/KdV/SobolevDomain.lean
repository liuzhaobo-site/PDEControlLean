/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module

public import PDEControl.KdV.WeakDerivative

@[expose] public section
noncomputable section
namespace PDEControl.KdV
open Set MeasureTheory

/-- Interval W^{3,2} specified by distributional derivatives of orders 1, 2
and 3, each represented by a real L² function on the open interval. -/
def HasH3WeakJet (L : ℝ) (v p q d : ℝ → ℝ) : Prop :=
  MemLp v 2 (intervalMeasure L) ∧ MemLp p 2 (intervalMeasure L) ∧
  MemLp q 2 (intervalMeasure L) ∧ MemLp d 2 (intervalMeasure L) ∧
  HasIntervalWeakDeriv L v p ∧ HasIntervalWeakDeriv L p q ∧ HasIntervalWeakDeriv L q d

theorem weakDeriv_unique {L : ℝ} {u v w : ℝ → ℝ}
    (hv : MemLp v 2 (intervalMeasure L)) (hw : MemLp w 2 (intervalMeasure L))
    (dv : HasIntervalWeakDeriv L u v) (dw : HasIntervalWeakDeriv L u w) :
    v =ᵐ[intervalMeasure L] w := by
  have hloc := ((hv.sub hw).locallyIntegrable (by norm_num : (1:ENNReal) ≤ 2)).locallyIntegrableOn (Ioo 0 L)
  have H := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro g hg hc hs
    let G : SmoothInput L := ⟨g,hg,hc,hs⟩
    change (∫ x, g x*(v x-w x) ∂intervalMeasure L) = 0
    simp_rw [mul_sub]
    rw [integral_sub (f := fun x => g x*v x) (g := fun x => g x*w x)
      ((smooth_memLp G).integrable_mul hv) ((smooth_memLp G).integrable_mul hw),sub_eq_zero]
    exact neg_injective ((dv G).symm.trans (dw G)))
  filter_upwards [H,ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hi
  exact sub_eq_zero.mp (hx hi)

private theorem equal_primitives {L t : ℝ} (ht : t ∈ Icc 0 L) {u v : ℝ → ℝ}
    (h : u =ᵐ[intervalMeasure L] v) : (∫ x in 0..t, u x) = ∫ x in 0..t, v x := by
  simp only [intervalIntegral.integral_of_le ht.1,integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) h)

/-- The traces required in the Sobolev graph always exist: before imposing any
boundary conditions, all three lower-order weak derivatives have AC representatives. -/
theorem h3_representatives {L : ℝ} (hL : 0 < L) {v p q d : ℝ → ℝ}
    (H : HasH3WeakJet L v p q d) :
    ∃ V P Q : ℝ → ℝ, v =ᵐ[intervalMeasure L] V ∧ p =ᵐ[intervalMeasure L] P ∧
      q =ᵐ[intervalMeasure L] Q ∧ AbsolutelyContinuousOnInterval V 0 L ∧
      AbsolutelyContinuousOnInterval P 0 L ∧ AbsolutelyContinuousOnInterval Q 0 L ∧
      ∀ b ∈ Icc 0 L, V b - V 0 = ∫ t in 0..b, P t ∧
        P b - P 0 = ∫ t in 0..b, Q t ∧ Q b - Q 0 = ∫ t in 0..b, d t := by
  obtain ⟨mv,mp,mq,md,dv,dp,dq⟩ := H
  obtain ⟨a,ha⟩ := (weakDeriv_iff_primitive hL mv mp).mp dv
  obtain ⟨b,hb⟩ := (weakDeriv_iff_primitive hL mp mq).mp dp
  obtain ⟨c,hc⟩ := (weakDeriv_iff_primitive hL mq md).mp dq
  refine ⟨_,_,_,ha,hb,hc,weakPrimitive_ac hL mp a,weakPrimitive_ac hL mq b,
    weakPrimitive_ac hL md c,?_⟩
  intro t ht
  simp only [weakPrimitive,intervalIntegral.integral_same,add_zero,add_sub_cancel_left]
  exact ⟨equal_primitives ht hb,equal_primitives ht hc,trivial⟩

end PDEControl.KdV
