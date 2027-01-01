/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.StokesHeat
public import PDEControl.Domain.A.SeriesContinuity

@[expose] public section

/-! Strong continuity on all H data, including the initial time.
It also gives joint continuity in time and the velocity datum. -/
namespace NoSlip.Form.Spectrum
noncomputable section
open NoSlip.NS NoSlip.Series Set Filter
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)} (s : Spectrum D)

theorem heat_continuous (x : State D) : Continuous (fun t => s.heat t x) := by
  rw [← continuousOn_univ]
  have he (i : s.Index) (t : ℝ) :
      ⟪s.basis i,s.heat t x⟫ = Real.exp (-(max t 0 * s.rate i)) * ⟪s.basis i,x⟫ :=
    multiplier_coeff _ _ _ _ _ _
  refine continuous_series s.basis _ ?_ (parseval s.basis x).summable ?_
  · intro i
    simp_rw [he]
    fun_prop
  · intro t _ i
    rw [he,mul_pow]
    apply mul_le_of_le_one_left (sq_nonneg _)
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (s.heat_factor t i) 2

theorem heat_joint : Continuous (fun z : ℝ × State D => s.heat z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hu := (s.heat_continuous p.2).continuousAt (x := p.1)
  have ht : Tendsto (fun z : ℝ × State D => s.heat z.1 p.2) (𝓝 p) (𝓝 (s.heat p.1 p.2)) :=
    hu.tendsto.comp continuousAt_fst
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (continuousAt_snd (p := p)).tendsto
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp ht
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ h3
  intro z
  apply (norm_sub_le_norm_sub_add_norm_sub _ (s.heat z.1 p.2) _).trans
  rw [← map_sub]
  exact add_le_add (s.heat_norm _ _) le_rfl

end
end NoSlip.Form.Spectrum
