/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.BumpWeights
public import PDEControl.Domain.A.WallNormal

@[expose] public section

/-! Glue the local unit normals into an everywhere smooth compactly
supported vector field. Its norm is prescribed only on the boundary. -/
namespace NoSlip.Charts
noncomputable section
open NoSlip.NS Set Filter
open scoped ContDiff Topology
variable {d : ℕ} {D : Set (Space d)} (s : Finset (Patch D))

theorem product_patch_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : Patch D) {f : Space d → F} (hf : ContDiffOn ℝ ∞ f p.c.e.source) :
    ContDiff ℝ ∞ (fun x => weight s p x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ p.c.e.source
  · exact (weight_smooth s p).contDiffAt.smul (hf.contDiffAt (p.c.e.open_source.mem_nhds hx))
  · have hs : x ∉ tsupport (weight s p) := fun h => hx (weight_support s p h)
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport (weight s p)).isOpen_compl.eventually_mem hs] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

def outwardField (x : Space d) : Space d := ∑ p ∈ s, weight s p x • p.c.normal x

theorem outward_smooth : ContDiff ℝ ∞ (outwardField s) :=
  ContDiff.sum (fun p _ => product_patch_smooth s p p.c.normal_smooth)

theorem outward_compact : HasCompactSupport (outwardField s) := by
  have hc : IsCompact (⋃ p ∈ s, tsupport (weight s p)) :=
    s.finite_toSet.isCompact_biUnion (fun p _ => weight_compact s p)
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hc.isClosed
  intro x hx
  by_contra hn
  apply hx
  apply Finset.sum_eq_zero
  intro p hp
  have hs : x ∉ tsupport (weight s p) := fun h => hn (mem_iUnion₂.mpr ⟨p,hp,h⟩)
  rw [image_eq_zero_of_notMem_tsupport hs,zero_smul]

theorem outward_agrees (hd : IsOpen D) (hc : frontier D ⊆ zone s)
    (b : WallChart D) {x : Space d} (hw : x ∈ frontier D) (hb : x ∈ b.e.source) :
    outwardField s x = b.normal x := by
  calc
    _ = ∑ p ∈ s, weight s p x • b.normal x := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : x ∈ p.c.e.source
      · rw [b.normal_agrees p.c hd hw hb hp]
      · have hz : x ∉ tsupport (weight s p) := fun h => hp (weight_support s p h)
        rw [image_eq_zero_of_notMem_tsupport hz,zero_smul,zero_smul]
    _ = _ := by rw [← Finset.sum_smul,weight_sum s (hc hw),one_smul]

theorem outward_unit (hd : IsOpen D) (hc : frontier D ⊆ zone s)
    {x : Space d} (hw : x ∈ frontier D) : ‖outwardField s x‖ = 1 := by
  obtain ⟨p,_,hp⟩ := mem_iUnion₂.mp (hc hw)
  rw [outward_agrees s hd hc p.c hw (p.core_subset hp),p.c.normal_unit (p.core_subset hp)]

theorem inward_ray (hd : IsOpen D) (hc : frontier D ⊆ zone s)
    {x : Space d} (hw : x ∈ frontier D) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (-outwardField s x) ∈ D := by
  obtain ⟨p,_,hp⟩ := mem_iUnion₂.mp (hc hw)
  have hs := p.core_subset hp
  apply p.c.ray_inside hs (p.c.vanishes hd hs hw)
  rw [map_neg,outward_agrees s hd hc p.c hw hs,neg_lt_zero]
  exact p.c.outward hs

end
end NoSlip.Charts
