/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.InwardSegment

@[expose] public section

/-! TeX 776–778. A single displacement works at *all* points of
the closed domain. The two compact sets are the segment parameter
interval and the closed domain itself. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS NoSlip.Charts Set Filter
open scoped Topology ContDiff
variable {d : ℕ} {D : Set (Space d)} {x : Space d}

theorem eventually_segment {P : ℝ → Space d → Prop}
    (he : ∀ᶠ z : ℝ × Space d in 𝓝 (0,x), P z.1 z.2) :
    ∀ᶠ z : ℝ × Space d in 𝓝 (0,x), 0 < z.1 → ∀ r ∈ Icc 0 z.1, P r z.2 := by
  have h1 : ∀ᶠ z : ℝ × Space d in 𝓝 (0,x), ∀ u ∈ Icc (0 : ℝ) 1, P (z.1*u) z.2 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u _
    have hc : Continuous (fun w : (ℝ × Space d) × ℝ => (w.1.1*w.2,w.1.2)) := by fun_prop
    have ht : Tendsto (fun w : (ℝ × Space d) × ℝ => (w.1.1*w.2,w.1.2))
        (𝓝 ((0,x),u)) (𝓝 (0,x)) := by simpa using hc.tendsto ((0,x),u)
    exact ht.eventually he
  filter_upwards [h1] with z hz ht r hr
  have h := hz (r/z.1) ⟨div_nonneg hr.1 ht.le,(div_le_one ht).mpr hr.2⟩
  rwa [mul_div_cancel₀ _ ht.ne'] at h

def move (N : Space d → Space d) (t : ℝ) (y : Space d) := y + t • (-N y)

theorem move_cont {N : Space d → Space d} (h : Continuous N) :
    Continuous (fun z : ℝ × Space d => move N z.1 z.2) := by
  unfold move
  fun_prop

theorem local_move (hd : IsOpen D) (c : WallChart D) (hc : x ∈ c.e.source)
    {N : Space d → Space d} (hN : Continuous N) (he : N x = c.normal x) :
    ∀ᶠ z : ℝ × Space d in 𝓝 (0,x), z.2 ∈ closure D → 0 < z.1 → move N z.1 z.2 ∈ D := by
  let m := fun z : ℝ × Space d => move N z.1 z.2
  have h0 : m (0,x) = x := by simp [m,move]
  have hm : Continuous m := move_cont hN
  have hh : m (0,x) ∈ c.e.source := by rwa [h0]
  have hs := (hm.continuousAt (x := (0,x))).eventually (c.e.open_source.eventually_mem hh)
  have ha := (c.smooth.continuousOn_fderiv_of_isOpen c.e.open_source
    (by simp)).continuousAt (c.e.open_source.mem_nhds hh)
  have hj : ContinuousAt (fun z : ℝ × Space d => fderiv ℝ c.ρ (m z) (-N z.2)) (0,x) :=
    (ha.comp hm.continuousAt).clm_apply ((hN.comp continuous_snd).neg.continuousAt)
  have hn : fderiv ℝ c.ρ (m (0,x)) (-N x) < 0 := by
    rw [h0,he,map_neg,neg_lt_zero]
    exact c.outward hc
  have hg : ∀ᶠ z : ℝ × Space d in 𝓝 (0,x), move N z.1 z.2 ∈ c.e.source ∧
      fderiv ℝ c.ρ (move N z.1 z.2) (-N z.2) < 0 :=
    hs.and (hj.eventually (gt_mem_nhds hn))
  filter_upwards [eventually_segment (P := fun t y => move N t y ∈ c.e.source ∧
    fderiv ℝ c.ρ (move N t y) (-N y) < 0) hg] with z hz hcl ht
  exact segment_inside c hd hcl ht (hz ht)

theorem uniform_move (hd : Regular D) (s : Finset (Patch D)) (hc : frontier D ⊆ zone s) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, MapsTo (move (outwardField s) t) (closure D) D := by
  let N := outwardField s
  have hN : Continuous N := (outward_smooth s).continuous
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ closure D,
      y ∈ closure D → 0 < t → move N t y ∈ D := by
    apply hd.bounded.isCompact_closure.eventually_forall_of_forall_eventually
    intro y hy
    by_cases h : y ∈ D
    · have he : move N 0 y ∈ D := by simpa [move] using h
      have hu := (move_cont hN).continuousAt (x := (0,y))
      filter_upwards [hu.eventually (hd.isOpen.eventually_mem he)] with z hz
      exact fun _ _ => hz
    · have hw : y ∈ frontier D := by rw [hd.isOpen.frontier_eq]; exact ⟨hy,h⟩
      obtain ⟨p,_,hp⟩ := mem_iUnion₂.mp (hc hw)
      exact local_move hd.isOpen p.c (p.core_subset hp) hN
        (outward_agrees s hd.isOpen hc p.c hw (p.core_subset hp))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
  exact fun y hy => ht y hy hy hp

end
end NoSlip.Push
