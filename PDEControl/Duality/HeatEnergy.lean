module
public import PDEControl.Duality.HeatSpace
public import PDEControl.Duality.HeatModes

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set Real Filter Papers.arxiv_2008_02094 PDEControl.NS.Cutoff
open scoped Topology RealInnerProductSpace
variable {T : ℝ} {x : HeatState} {y f g : ℝ → HeatState}

/-- Tonelli for nonnegative summable energies, including pointwise finiteness. -/
theorem rod_tonelli {μ : Measure ℝ} {F : ℕ → ℝ → ℝ} (hn : ∀ n t, 0 ≤ F n t)
    (hi : ∀ n, Integrable (F n) μ) (hs : Summable fun n => ∫ t, F n t ∂μ) :
    (∀ᵐ t ∂μ, Summable fun n => F n t) ∧ Integrable (fun t => ∑' n, F n t) μ := by
  have hm (n : ℕ) := (hi n).1.aemeasurable.ennreal_ofReal
  have h : (∫⁻ t, ∑' n, ENNReal.ofReal (F n t) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    have e (n : ℕ) := ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hn n))
    simp_rw [← e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hn n)) hs]
    exact ENNReal.ofReal_ne_top
  have ha : ∀ᵐ t ∂μ, Summable fun n => F n t := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) h] with t ht
    simpa only [ENNReal.toReal_ofReal (hn _ _)] using ENNReal.summable_toReal ht.ne
  refine ⟨ha,(integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum hm) h).congr ?_⟩
  filter_upwards [ha] with t ht
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => hn n t) ht,
    ENNReal.toReal_ofReal (tsum_nonneg (fun n => hn n t))]

/-- Space-time Bessel bound for the forcing. -/
theorem rod_forcing (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    Summable fun n => ∫ t in Ioc 0 T, ⟪sineBasis n,f t⟫^2 := by
  have hi (n : ℕ) := (memLp_two_iff_integrable_sq
    (hf.const_inner (𝕜 := ℝ) (sineBasis n)).aestronglyMeasurable).mp (hf.const_inner (sineBasis n))
  apply summable_of_sum_le (c := ∫ t in Ioc 0 T, ‖f t‖^2)
    (fun n => integral_nonneg (fun _ => sq_nonneg _))
  intro s
  rw [← integral_finsetSum s (fun n _ => hi n)]
  apply integral_mono (integrable_finsetSum _ (fun n _ => hi n))
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  intro t
  exact ((spectralEnergy_summable sineBasis (f t)).sum_le_tsum s
    (fun _ _ => sq_nonneg _)).trans_eq (spectralEnergy_tsum _ _)

/-- Total integrated gradient energy is finite for general square integrable sources. -/
theorem rod_energy (ht : 0 ≤ T) (hf : MemLp f 2 (volume.restrict (Ioc 0 T)))
    (hy : EqOn y (heatPath x f) (Icc 0 T)) :
    Summable fun n => ∫ t in Ioc 0 T, (rodFreq n*⟪sineBasis n,y t⟫)^2 := by
  apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _
    ((spectralEnergy_summable sineBasis (y 0)).add (rod_forcing hf))
  intro n
  have hr : 1 ≤ heatRate n := by
    unfold heatRate
    exact one_le_pow₀ (by simp)
  have e := rod_dissipation ht hr (((rod_modes ht hf).mp hy).2 n)
    ((memLp_two_iff_integrable_sq (hf.const_inner (𝕜 := ℝ) (sineBasis n)).aestronglyMeasurable).mp
      (hf.const_inner (sineBasis n)))
  simp only [mul_pow]
  exact e

end PDEControl.Duality
