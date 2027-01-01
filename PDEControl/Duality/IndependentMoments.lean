module
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Tactic.Ring

@[expose] public section
namespace PDEControl.Duality
open MeasureTheory ProbabilityTheory Filter
open scoped MeasureTheory
variable {Ω E : Type*} {m n m₀ : MeasurableSpace Ω} {μ : @Measure Ω m₀}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (hm : m ≤ m₀) (hn : n ≤ m₀) [SigmaFinite (μ.trim hm)] (hi : Indep n m μ)
  {X Y : Ω → ℝ}

include hm hn hi

/-- A past scalar gain acting on independent Banach-valued noise factors out of the conditional mean. -/
theorem independent_gain_mean {Z : Ω → E}
    (hx : AEStronglyMeasurable[m] X μ) (hz : StronglyMeasurable[n] Z)
    (iz : Integrable Z μ) (ip : Integrable (X • Z) μ) :
    μ[X • Z | m] =ᵐ[μ] fun ω => X ω • (∫ u, Z u ∂μ) := by
  refine (condExp_smul_of_aestronglyMeasurable_left hx ip iz).trans ?_
  exact (condExp_indep_eq hn hm hz hi).mono fun ω e => congrArg (X ω • ·) e

/-- Centered independent noise has zero conditional mean after multiplication by a past gain. -/
theorem independent_gain_centered {Z : Ω → E}
    (hx : AEStronglyMeasurable[m] X μ) (hz : StronglyMeasurable[n] Z)
    (iz : Integrable Z μ) (ip : Integrable (X • Z) μ) (h0 : ∫ u, Z u ∂μ = 0) :
    μ[X • Z | m] =ᵐ[μ] fun _ => (0 : E) := by
  simpa only [h0, smul_zero] using independent_gain_mean hm hn hi hx hz iz ip

/-- A centered innovation leaves the conditional mean of an adapted state unchanged. -/
theorem independent_update_mean {Z U : Ω → E}
    (hu : StronglyMeasurable[m] U) (iu : Integrable U μ)
    (hx : AEStronglyMeasurable[m] X μ) (hz : StronglyMeasurable[n] Z)
    (iz : Integrable Z μ) (ip : Integrable (X • Z) μ) (h0 : ∫ u, Z u ∂μ = 0) :
    μ[U + X • Z | m] =ᵐ[μ] U := by
  refine (condExp_add iu ip m).trans ?_
  rw [condExp_of_stronglyMeasurable hm hu iu]
  filter_upwards [independent_gain_centered hm hn hi hx hz iz ip h0] with ω hω
  exact (congrArg (U ω + ·) hω).trans (add_zero _)

/-- Scalar mixed second moments with two past gains. The two future variables may be correlated. -/
theorem independent_gain_cross {Z W : Ω → ℝ}
    (hx : AEStronglyMeasurable[m] X μ) (hy : AEStronglyMeasurable[m] Y μ)
    (hz : StronglyMeasurable[n] Z) (hw : StronglyMeasurable[n] W)
    (iz : Integrable (Z * W) μ) (ip : Integrable ((X * Y) * (Z * W)) μ) :
    μ[(X * Z) * (Y * W) | m] =ᵐ[μ] fun ω => X ω * Y ω * (∫ u, Z u * W u ∂μ) := by
  rw [mul_mul_mul_comm X Z Y W]
  refine (condExp_mul_of_aestronglyMeasurable_left (hx.mul hy) ip iz).trans ?_
  exact (condExp_indep_eq hn hm (hz.mul hw) hi).mono fun ω e => congrArg (X ω * Y ω * ·) e

/-- The conditional second moment of a scaled scalar innovation uses its raw second moment. -/
theorem independent_gain_second {Z : Ω → ℝ} {v : ℝ}
    (hx : AEStronglyMeasurable[m] X μ) (hz : StronglyMeasurable[n] Z)
    (iz : Integrable (Z * Z) μ) (ip : Integrable ((X * X) * (Z * Z)) μ)
    (hv : (∫ u, Z u * Z u ∂μ) = v) :
    μ[(X * Z) ^ 2 | m] =ᵐ[μ] fun ω => (X ω)^2 * v := by
  simpa only [pow_two, hv] using independent_gain_cross hm hn hi hx hx hz hz iz ip

/-- Orthogonality of future scalar inputs persists after predictable scaling. -/
theorem independent_gain_orthogonal {Z W : Ω → ℝ}
    (hx : AEStronglyMeasurable[m] X μ) (hy : AEStronglyMeasurable[m] Y μ)
    (hz : StronglyMeasurable[n] Z) (hw : StronglyMeasurable[n] W)
    (iz : Integrable (Z * W) μ) (ip : Integrable ((X * Y) * (Z * W)) μ)
    (ho : (∫ u, Z u * W u ∂μ) = 0) :
    μ[(X * Z) * (Y * W) | m] =ᵐ[μ] fun _ => (0 : ℝ) := by
  simpa only [ho, mul_zero] using independent_gain_cross hm hn hi hx hy hz hw iz ip
end PDEControl.Duality
