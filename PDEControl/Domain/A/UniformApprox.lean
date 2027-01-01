/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.MollifierDifference

@[expose] public section

/-! A quantitative common approximation of the entire unit energy ball.
Mollification need not preserve the boundary condition in this argument. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS NoSlip.Push Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)}

theorem shift_bound (hd : Regular D) (n : ℕ) (a : Test D)
    {y : Space d} (hy : y ∈ shifts d n) :
    (∫ x in D, discrepancy n a x y) ≤ bump d n y * ((kernel d n).rOut^2 * diss a.gradient) := by
  have hr : ‖y‖ ≤ (kernel d n).rOut := by
    simpa only [shifts,bump,ContDiffBump.tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right]
      using hy
  have h := translation_energy hd a (-y)
  rw [norm_neg] at h
  simp only [discrepancy,integral_const_mul,sub_eq_add_neg]
  apply mul_le_mul_of_nonneg_left _ ((kernel d n).nonneg_normed y)
  apply le_trans (by simpa only [sub_eq_add_neg] using h)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hr 2) (diss_nonneg _)

theorem mass_shifts (d n : ℕ) : (∫ y in shifts d n, bump d n y) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact (kernel d n).integral_normed
  · exact fun _ h => image_eq_zero_of_notMem_tsupport h

theorem mean_gap (hd : Regular D) (n : ℕ) (a : Test D) :
    (∫ x in D, ‖average n a x - a.field x‖^2) ≤ (kernel d n).rOut^2 * diss a.gradient := by
  have hp := discrepancy_integrable hd n a
  have hi := integrable_bounded hd (((average_cont n a).sub a.smooth.continuous).norm.pow 2)
  calc
    _ ≤ ∫ x in D, ∫ y in shifts d n, discrepancy n a x y :=
      integral_mono hi hp.integral_prod_left (pointwise_difference n a)
    _ = ∫ y in shifts d n, ∫ x in D, discrepancy n a x y := integral_integral_swap hp
    _ ≤ ∫ y in shifts d n, bump d n y * ((kernel d n).rOut^2 * diss a.gradient) :=
      setIntegral_mono_on hp.integral_prod_right
        ((kernel d n).integrable_normed.integrableOn.mul_const _)
        (isClosed_tsupport _).measurableSet fun _ hy => shift_bound hd n a hy
    _ = _ := by rw [integral_mul_const,mass_shifts,one_mul]

def averageField (hd : Regular D) (n : ℕ) (a : Test D) : NS.Field D :=
  (mem_restricted hd (average_cont n a)).toLp _

theorem average_gap (hd : Regular D) (n : ℕ) (a : Test D) (ha : diss a.gradient ≤ 1) :
    dist (averageField hd n a) a.value ≤ (kernel d n).rOut := by
  apply le_of_sq_le_sq _ (le_trans (norm_nonneg (0:Space d))
    (by rw [norm_zero]; exact ((kernel d n).rIn_pos.trans (kernel d n).rIn_lt_rOut).le))
  unfold averageField Test.value
  rw [l2_dist_sq]
  exact (mean_gap hd n a).trans (mul_le_of_le_one_right (sq_nonneg _) ha)

end
end NoSlip.Form
