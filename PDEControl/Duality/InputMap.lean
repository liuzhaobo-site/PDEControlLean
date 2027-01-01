module
public import PDEControl.Duality.Bochner
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open MeasureTheory Set
variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup U] [NormedSpace ℝ U]
  (R : ShiftFamily H) {T : ℝ}

/-- Input functions modulo almost everywhere equality on the time window. -/
abbrev Inputs (U : Type*) [NormedAddCommGroup U] (T : ℝ) :=
  Lp U 1 (volume.restrict (Ioc (0:ℝ) T))

omit [NormedSpace ℝ U] in
/-- Every L¹ input representative is integrable over its horizon. -/
theorem input_integrable (hT : 0 ≤ T) (u : Inputs U T) : IntervalIntegrable u volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact (Lp.memLp u).integrable (by norm_num)

omit [CompleteSpace H] in
/-- The terminal response depends only on the almost everywhere class of a source. -/
theorem ShiftFamily.response_ae (hT : 0 ≤ T) {f g : ℝ → H}
    (he : f =ᵐ[volume.restrict (Ioc 0 T)] g) : R.response hT f 0 T = R.response hT g 0 T := by
  unfold response
  rw [intervalIntegral.integral_of_le hT,intervalIntegral.integral_of_le hT]
  apply integral_congr_ae
  filter_upwards [he] with s hs
  simp only [hs]

/-- Superposition at the terminal time for integrable sources. -/
theorem ShiftFamily.response_add (hT : 0 ≤ T) {f g : ℝ → H}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) :
    R.response hT (f+g) 0 T = R.response hT f 0 T + R.response hT g 0 T := by
  unfold response
  rw [← intervalIntegral.integral_add (R.source_integrable hT hf T) (R.source_integrable hT hg T)]
  apply intervalIntegral.integral_congr
  intro s _
  exact (R.solutionOperator (projIcc 0 T hT (T-s)).property.1).map_add (f s) (g s)

/-- Scalar multiplication commutes with terminal response. -/
theorem ShiftFamily.response_smul (hT : 0 ≤ T) (c : ℝ) (f : ℝ → H) :
    R.response hT (c • f) 0 T = c • R.response hT f 0 T := by
  unfold response
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s _
  exact (R.solutionOperator (projIcc 0 T hT (T-s)).property.1).map_smul c (f s)

/-- Contractive endpoint estimate on the Bochner L¹ space. -/
theorem ShiftFamily.endpoint_bound (hT : 0 ≤ T) (u : Inputs H T) :
    ‖R.response hT u 0 T‖ ≤ ‖u‖ := by
  have h := R.response_bound hT hT (input_integrable hT u)
  rwa [intervalIntegral.integral_of_le hT,← L1.norm_eq_integral_norm] at h

/-- The bounded input-to-state map at the final time. -/
def ShiftFamily.endpoint (hT : 0 ≤ T) : Inputs H T →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u => R.response hT u 0 T
      map_add' := fun u v => (R.response_ae hT (Lp.coeFn_add u v)).trans
        (R.response_add hT (input_integrable hT u) (input_integrable hT v))
      map_smul' := fun c u => (R.response_ae hT (Lp.coeFn_smul c u)).trans (R.response_smul hT c u) }
    1 (fun u => (R.endpoint_bound hT u).trans_eq (one_mul _).symm)

/-- Integrate a bounded actuator against the contraction semigroup. -/
def ShiftFamily.actuator (hT : 0 ≤ T) (B : U →L[ℝ] H) : Inputs U T →L[ℝ] H :=
  (R.endpoint hT).comp (B.compLpL 1 (volume.restrict (Ioc 0 T)))

/-- Identify the actuator endpoint with the physical Duhamel integral. -/
theorem ShiftFamily.actuator_apply (hT : 0 ≤ T) (B : U →L[ℝ] H) (u : Inputs U T) :
    R.actuator hT B u = R.response hT (fun s => B (u s)) 0 T :=
  R.response_ae hT (B.coeFn_compLpL u)

/-- A bounded actuator is L¹ admissible with a horizon independent bound. -/
theorem ShiftFamily.actuator_norm (hT : 0 ≤ T) (B : U →L[ℝ] H) :
    ‖R.actuator hT B‖ ≤ ‖B‖ := by
  apply (R.actuator hT B).opNorm_le_bound (norm_nonneg B)
  intro u
  exact (R.endpoint_bound hT _).trans (((B.compLpL 1 _).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right B.norm_compLpL_le (norm_nonneg u)))

end PDEControl.Duality
