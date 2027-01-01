module
public import PDEControl.Duality.InputMap

@[expose] public section
noncomputable section
namespace PDEControl.Duality
open Set MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] (R : ShiftFamily H) {T : ℝ}

/-- Full-state control following the free trajectory with constant negative gain. -/
def ShiftFamily.distributed (T : ℝ) (x : H) (s : ℝ) := (-T⁻¹) • R.homogeneous s x

/-- The distributed control is continuous on the entire time window. -/
theorem ShiftFamily.distributed_continuous (ht : 0 ≤ T) (x : H) :
    ContinuousOn (R.distributed T x) (Icc 0 T) :=
  continuousOn_const.smul (R.homogeneous_continuous ht x)

/-- Pointwise control cost for a positive horizon. -/
theorem ShiftFamily.distributed_cost (ht : 0 < T) (x : H) {s : ℝ} (hs : 0 ≤ s) :
    ‖R.distributed T x s‖ ≤ T⁻¹ * ‖x‖ := by
  unfold distributed
  rw [norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  exact mul_le_mul_of_nonneg_left (R.homogeneous_contraction hs x) (inv_nonneg.mpr ht.le)

/-- The forced contribution along the free orbit is an explicit scalar multiple of that orbit. -/
theorem ShiftFamily.distributed_response (ht : 0 ≤ T) (x : H) {t : ℝ} (h : t ∈ Icc 0 T) :
    R.response ht (R.distributed T x) 0 t = (t * (-T⁻¹)) • R.homogeneous t x := by
  unfold response
  calc
    _ = ∫ _ in (0:ℝ)..t, (-T⁻¹) • R.homogeneous t x := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le h.1] at hs
      dsimp only
      rw [R.orbitExtension_eq ht _ (show t-s ∈ Icc 0 T from
        ⟨sub_nonneg.mpr hs.2,by linarith [hs.1,h.2]⟩)]
      have he := R.homogeneous_add_time (sub_nonneg.mpr hs.2) hs.1 x
      rw [sub_add_cancel] at he
      exact ((R.solutionOperator (sub_nonneg.mpr hs.2)).map_smul (-T⁻¹)
        (R.homogeneous s x)).trans (congrArg (fun y => (-T⁻¹) • y) he.symm)
    _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_smul]

/-- The mild solution is the free orbit multiplied by a linear ramp to zero. -/
theorem ShiftFamily.distributed_path (ht : 0 ≤ T) (x : H) {t : ℝ} (h : t ∈ Icc 0 T) :
    R.mild ht x (R.distributed T x) t = (1-t/T) • R.homogeneous t x := by
  rw [mild,R.distributed_response ht x h,div_eq_mul_inv,mul_neg,neg_smul,sub_smul,one_smul,sub_eq_add_neg]

/-- Null controllability for the identity actuator on any positive time interval. -/
theorem ShiftFamily.distributed_null (ht : 0 < T) (x : H) :
    ∃ f : ℝ → H, IntervalIntegrable f volume 0 T ∧
      (∀ t ∈ Icc 0 T, ‖f t‖ ≤ T⁻¹ * ‖x‖) ∧ R.mild ht.le x f T = 0 := by
  refine ⟨R.distributed T x,(R.distributed_continuous ht.le x).intervalIntegrable_of_Icc ht.le,
    fun t h => R.distributed_cost ht x h.1,?_⟩
  rw [R.distributed_path ht.le x (right_mem_Icc.mpr ht.le),div_self ht.ne',sub_self,zero_smul]

end PDEControl.Duality
