module
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section
namespace PDEControl.Duality
open MeasureTheory Filter Set
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ} {w : ℝ → E} {ρ : ℝ → ℝ}

/-- A nonzero left trace forces the weighted norm to diverge. The weight may change sign. -/
theorem weighted_norm_diverges (hw : Tendsto w (𝓝[<] b) (𝓝 (w b)))
    (hr : Tendsto (fun t => |ρ t|) (𝓝[<] b) atTop) (hn : w b ≠ 0) :
    Tendsto (fun t => ‖ρ t • w t‖) (𝓝[<] b) atTop := by
  simp only [norm_smul, Real.norm_eq_abs]
  exact hr.atTop_mul_pos (norm_pos_iff.mpr hn) hw.norm

/-- An essential bound on the open time window forces a zero terminal trace. -/
theorem weighted_trace_zero (hab : a < b) (hw : Tendsto w (𝓝[<] b) (𝓝 (w b)))
    (hr : Tendsto (fun t => |ρ t|) (𝓝[<] b) atTop)
    {M : ℝ} (hm : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖ρ t • w t‖ ≤ M) :
    w b = 0 := by
  by_contra hn
  obtain ⟨c,hc,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((weighted_norm_diverges hw hr hn).eventually (eventually_gt_atTop M))
  have h : max a c < b := max_lt hab hc
  have pos : volume (Ioo (max a c) b) ≠ 0 := by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'
  have sub : Ioo (max a c) b ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left _ _) le_rfl
  obtain ⟨x,hx,hbound⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos
    (ae_mono (Measure.restrict_mono sub le_rfl) hm)
  exact (hs ⟨(le_max_right a c).trans_lt hx.1, hx.2⟩).not_ge hbound

/-- A diverging positive weight and weighted L-infinity control imply a zero endpoint. -/
theorem terminal_zero_of_weighted_memLp (hab : a < b)
    (hc : ContinuousWithinAt w (Icc a b) b) (hr : Tendsto ρ (𝓝[<] b) atTop)
    (h : MemLp (fun t => ρ t • w t) ⊤ (volume.restrict (Icc a b))) :
    w b = 0 := by
  have hw : Tendsto w (𝓝[<] b) (𝓝 (w b)) :=
    hc.mono_left (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Icc_self))
  have ht := h.eLpNorm_lt_top
  rw [eLpNorm_exponent_top h.aestronglyMeasurable] at ht
  obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp ht
  refine weighted_trace_zero hab hw (ρ := ρ) (tendsto_atTop_mono (fun t => le_abs_self _) hr)
    (M := C) ?_
  filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) hC] with t ht'
  exact ht'
end PDEControl.Duality
