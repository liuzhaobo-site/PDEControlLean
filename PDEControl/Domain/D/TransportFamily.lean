/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.TransportBound
public import PDEControl.Domain.D.MotionLimit

@[expose] public section

/-! Uniform bounds are required only on the actual inverse image of D.
This inverse image lies in a fixed compact set, even before taking a limit. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS Set Filter MeasureTheory
open scoped Topology
variable {d : ℕ} {D : Set (Space d)} {G : Space d → Space d}
variable {M : ℕ → Motion D G} {A : MatrixField d} {c : ℝ}

structure Family (M : ℕ → Motion D G) (A : MatrixField d) (c : ℝ) : Prop where
  near : ∀ x, ContinuousAt (fun z : ℝ × Space d => A z.1 z.2) (0,x)
  zero : ∀ x, A 0 x = c • ContinuousLinearMap.id ℝ (Space d)
  small : ‖c‖ ≤ 1
  along : ∀ n, Continuous (A (M n).t)

theorem Motion.inverse_region (m : Motion D G) {x} (hx : m.e x ∈ D) :
    x ∈ closure D ∪ tsupport G := by
  by_cases h : x ∈ tsupport G
  · exact .inr h
  left
  rw [m.formula,perturb,image_eq_zero_of_notMem_tsupport h,smul_zero,add_zero] at hx
  exact subset_closure hx

theorem Family.eventually_bound (h : Family M A c) (hd : Regular D) (hc : HasCompactSupport G)
    (ht : Tendsto (fun n => (M n).t) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x, (M n).e x ∈ D → ‖A (M n).t x‖ ≤ 2 := by
  have hK := hd.bounded.isCompact_closure.union hc.isCompact
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ closure D ∪ tsupport G, ‖A t x‖ < 2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have h0 : ‖A 0 x‖ < 2 := by
      rw [h.zero,norm_smul]
      exact lt_of_le_of_lt ((mul_le_of_le_one_left (norm_nonneg _) h.small).trans
        ContinuousLinearMap.norm_id_le) one_lt_two
    exact (h.near x).norm.eventually (gt_mem_nhds h0)
  filter_upwards [ht.eventually he] with n hn x hx
  exact (hn x ((M n).inverse_region hx)).le

theorem Family.transport_continuous (h : Family M A c) {f : Space d → Space d}
    (hf : Continuous f) (n : ℕ) : Continuous (transport (M n) A f) :=
  ((h.along n).comp (M n).e.symm.continuous).clm_apply (hf.comp (M n).e.symm.continuous)

theorem Family.point_limit (h : Family M A c) (hg : Continuous G) (hc : HasCompactSupport G)
    (ht : Tendsto (fun n => (M n).t) atTop (𝓝 0)) {f : Space d → Space d}
    (hf : Continuous f) (x : Space d) :
    Tendsto (fun n => transport (M n) A f x) atTop (𝓝 (c • f x)) := by
  have hx := inverse_limit hg hc ht x
  have ha := (h.near x).tendsto.comp (ht.prodMk_nhds hx)
  have he : Continuous (fun z : (Space d →L[ℝ] Space d) × Space d => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hl := (he.tendsto _).comp (ha.prodMk_nhds ((hf.tendsto _).comp hx))
  simpa only [Function.comp_def,h.zero,smul_apply,
    ContinuousLinearMap.id_apply,transport] using hl

end
end NoSlip.Push
