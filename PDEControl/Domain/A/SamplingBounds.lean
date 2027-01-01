/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.Poincare
public import PDEControl.Domain.A.MollifierDifference
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-! The translates of a fixed smooth kernel give a bounded, equi-Lipschitz
family on the entire ambient space for inputs of bounded energy. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS NoSlip.Push Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)}

theorem test_mass_bound [NeZero d] (hd : Regular D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Test D, diss a.gradient ≤ 1 → ∫ y, ‖a.field y‖ ≤ C := by
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hd.bounded.measure_lt_top.ne
  obtain ⟨K,_,hk⟩ := poincare hd
  refine ⟨volume.real D + K^2,by positivity,?_⟩
  intro a ha
  have hv : ‖a.value‖^2 ≤ K^2 :=
    (hk ⟨a.value,a.value_sol⟩ _ a.graph).trans (mul_le_of_le_one_right (sq_nonneg _) ha)
  have hi : IntegrableOn (fun y => ‖a.field y‖^2) D :=
    integrable_bounded hd (a.smooth.continuous.norm.pow 2)
  calc
    _ = ∫ y in D, ‖a.field y‖ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport a.field from
        fun hs => hx (a.inside hs)),norm_zero]
    _ ≤ ∫ y in D, (1:ℝ) + ‖a.field y‖^2 := by
      apply integral_mono (integrable_bounded hd a.smooth.continuous.norm)
        ((integrable_const _).add hi)
      intro x
      change ‖a.field x‖ ≤ 1 + ‖a.field x‖^2
      nlinarith [sq_nonneg (‖a.field x‖ - 1/2)]
    _ ≤ _ := by
      rw [integral_add (integrable_const _) hi,setIntegral_const,smul_eq_mul,mul_one,← test_square]
      exact add_le_add le_rfl hv

theorem average_formula (n : ℕ) (a : Test D) (x : Space d) :
    average n a x = ∫ y, bump d n (x-y) • a.field y := by
  rw [average,smoothBy,convolution_eq_swap]
  rfl

theorem weighted_bound (a : Test D) {C : ℝ} (ha : ∫ y, ‖a.field y‖ ≤ C)
    {r : ℝ} (hr : 0 ≤ r) (g : Space d → ℝ) (hg : ∀ y, ‖g y‖ ≤ r) :
    ‖∫ y, g y • a.field y‖ ≤ r * C := by
  have hi : Integrable (fun y => ‖a.field y‖) volume :=
    (a.smooth.continuous.integrable_of_hasCompactSupport a.compact).norm
  calc
    _ ≤ ∫ y, r * ‖a.field y‖ := by
      apply norm_integral_le_of_norm_le (hi.const_mul r)
      filter_upwards with y
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hg y) (norm_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ha hr

theorem sampling_bounds [NeZero d] (hd : Regular D) (n : ℕ) :
    ∃ B L : ℝ, 0 ≤ L ∧ ∀ a : Test D, diss a.gradient ≤ 1 →
      (∀ x, ‖average n a x‖ ≤ B) ∧
      ∀ x z, dist (average n a x) (average n a z) ≤ L * dist x z := by
  obtain ⟨C,hC,h⟩ := test_mass_bound hd
  have hφ := bump_test d n
  obtain ⟨B,hB⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hφ.2 hφ.1 (by simp)
  refine ⟨B * C,L * C,by positivity,?_⟩
  intro a he
  constructor
  · intro x
    rw [average_formula]
    exact weighted_bound a (h a he) ((norm_nonneg _).trans (hB 0))
      (fun y => bump d n (x-y)) (fun _ => hB _)
  · intro x z
    have hi (w : Space d) : Integrable (fun y => bump d n (w-y) • a.field y) volume :=
      ((reflected_test hφ w).1.continuous.smul a.smooth.continuous).integrable_of_hasCompactSupport
        (reflected_test hφ w).2.smul_right
    rw [dist_eq_norm,average_formula,average_formula,← integral_sub (hi x) (hi z),
      mul_right_comm]
    simp_rw [← sub_smul]
    apply weighted_bound a (h a he) (by positivity)
    intro y
    rw [← dist_eq_norm]
    simpa only [dist_sub_right] using hL.dist_le_mul (x-y) (z-y)

end
end NoSlip.Form
