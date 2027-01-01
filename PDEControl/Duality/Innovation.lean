module
public import PDEControl.Duality.ConditionalPolarization
public import PDEControl.Duality.IndependentMoments

@[expose] public section
namespace PDEControl.Duality
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace MeasureTheory
variable {Ω H : Type*} {m n m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {U Z : Ω → H}

/-- Conditional centering implies orthogonality to every square-integrable past state. -/
theorem innovation_orthogonal [IsFiniteMeasure μ]
    (hu : MemLp U 2 μ) (hz : MemLp Z 2 μ) (hp : AEStronglyMeasurable[m] U μ)
    (hc : μ[Z | m] =ᵐ[μ] 0) : conditionalPairing μ m U Z =ᵐ[μ] 0 := by
  have hi : Integrable (fun ω => ⟪U ω, Z ω⟫) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hu.toLp U) (hz.toLp Z)).congr ?_
    filter_upwards [hu.coeFn_toLp, hz.coeFn_toLp] with ω e f
    simp only [e, f]
  refine (condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hp hi
    (hz.integrable (by norm_num))).trans ?_
  filter_upwards [hc] with ω e
  simp [e]

/-- The conditional energy of a state plus a centered increment splits without an independence assumption. -/
theorem innovation_energy [IsFiniteMeasure μ]
    (hu : MemLp U 2 μ) (hz : MemLp Z 2 μ) (hp : AEStronglyMeasurable[m] U μ)
    (hc : μ[Z | m] =ᵐ[μ] 0) :
    conditionalEnergy μ m (U+Z) =ᵐ[μ] conditionalEnergy μ m U + conditionalEnergy μ m Z :=
  (conditional_pythagoras_iff m hu hz).mpr (innovation_orthogonal hu hz hp hc)

omit [CompleteSpace H] in
/-- A past scalar gain scales the conditional energy of independent noise by its square. -/
theorem independent_gain_energy (hm : m ≤ m₀) (hn : n ≤ m₀) [SigmaFinite (μ.trim hm)]
    (hi : Indep n m μ) {X : Ω → ℝ} (hp : AEStronglyMeasurable[m] X μ)
    (hf : StronglyMeasurable[n] Z) (hz : MemLp Z 2 μ) (hg : MemLp (X • Z) 2 μ) :
    conditionalEnergy μ m (X • Z) =ᵐ[μ] fun ω => (X ω)^2 * (∫ u, ‖Z u‖ ^ 2 ∂μ) := by
  have e : (fun ω => ‖(X • Z) ω‖ ^ 2) = (X * X) * (fun ω => ‖Z ω‖ ^ 2) := by
    funext ω
    change ‖X ω • Z ω‖ ^ 2 = X ω * X ω * ‖Z ω‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, pow_two]
  have g := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  rw [e] at g
  unfold conditionalEnergy
  rw [e]
  have hq : StronglyMeasurable[n] (fun ω => ‖Z ω‖ ^ 2) := by simp only [pow_two]; exact hf.norm.mul hf.norm
  have h := independent_gain_mean hm hn hi (hp.mul hp) hq
    ((memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz) g
  simpa only [Pi.mul_apply, smul_eq_mul, pow_two] using h

/-- One-step conditional energy balance for an adapted Hilbert state driven by centered independent noise. -/
theorem independent_update_energy [IsProbabilityMeasure μ] (hm : m ≤ m₀) (hn : n ≤ m₀)
    (hi : Indep n m μ) {X : Ω → ℝ} (hp : AEStronglyMeasurable[m] X μ)
    (hu : MemLp U 2 μ) (ha : StronglyMeasurable[m] U) (hf : StronglyMeasurable[n] Z)
    (hz : MemLp Z 2 μ) (hg : MemLp (X • Z) 2 μ) (h0 : ∫ ω, Z ω ∂μ = 0) :
    conditionalEnergy μ m (U + X • Z) =ᵐ[μ] fun ω =>
      ‖U ω‖ ^ 2 + (X ω)^2 * (∫ u, ‖Z u‖ ^ 2 ∂μ) := by
  have hc := independent_gain_centered hm hn hi hp hf
    (hz.integrable (by norm_num)) (hg.integrable (by norm_num)) h0
  have he : conditionalEnergy μ m U = fun ω => ‖U ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable hm (by simp only [pow_two]; exact ha.norm.mul ha.norm)
      ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
  refine (innovation_energy hu hg ha.aestronglyMeasurable hc).trans ?_
  rw [he]
  filter_upwards [independent_gain_energy hm hn hi hp hf hz hg] with ω e
  exact congrArg (‖U ω‖ ^ 2 + ·) e
end PDEControl.Duality
