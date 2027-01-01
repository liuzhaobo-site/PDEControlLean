/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.TranslationEnergy
public import PDEControl.Domain.D.MollifierSquare
public import PDEControl.Domain.D.FixedTransport

@[expose] public section

/-! The Jensen remainder has compact support in the shift variable.
The bound below is uniform in the test field and its support margin. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS NoSlip.Push Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)}

def average (n : ℕ) (a : Test D) : Space d → Space d := smoothBy (bump d n) a.field

theorem average_cont (n : ℕ) (a : Test D) : Continuous (average n a) :=
  (smoothBy_smooth (bump_test d n) a.smooth.continuous.locallyIntegrable).continuous

def discrepancy (n : ℕ) (a : Test D) (x y : Space d) :=
  bump d n y * ‖a.field (x-y) - a.field x‖^2

def shifts (d n : ℕ) := tsupport (bump d n)

theorem discrepancy_integrable (hd : Regular D) (n : ℕ) (a : Test D) :
    Integrable (Function.uncurry (discrepancy n a))
      ((volume.restrict D).prod (volume.restrict (shifts d n))) := by
  rw [Measure.prod_restrict]
  have hc : Continuous (Function.uncurry (discrepancy n a)) :=
    ((bump_test d n).1.continuous.comp continuous_snd).mul
      (((a.smooth.continuous.comp (continuous_fst.sub continuous_snd)).sub
        (a.smooth.continuous.comp continuous_fst)).norm.pow 2)
  exact (hc.continuousOn.integrableOn_compact
    (hd.bounded.isCompact_closure.prod (bump_test d n).2.isCompact)).mono_set
      (Set.prod_mono subset_closure Subset.rfl)

theorem pointwise_difference (n : ℕ) (a : Test D) (x : Space d) :
    ‖average n a x - a.field x‖^2 ≤ ∫ y in shifts d n, discrepancy n a x y := by
  let f := fun y => a.field (x-y) - a.field x
  have hc : Continuous f :=
    (a.smooth.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const
  have h := bump_test d n
  have he : (∫ y, bump d n y • f y) = average n a x - a.field x := by
    have hi : Integrable (fun y => bump d n y • a.field (x-y)) volume :=
      h.2.convolutionExists_left (scalarOp d) h.1.continuous
        a.smooth.continuous.locallyIntegrable x
    simp only [f,smul_sub]
    have hbi : Integrable (bump d n) volume := (kernel d n).integrable_normed
    rw [integral_sub hi (hbi.smul_const (a.field x)),integral_smul_const]
    have hm : (∫ y, bump d n y) = 1 := (kernel d n).integral_normed
    rw [hm,one_smul]
    rfl
  rw [← he, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact square_jensen (a := bump d n) (f := f) (kernel d n).integrable_normed
      (kernel d n).nonneg_normed (kernel d n).integral_normed
      ((h.1.continuous.smul hc).integrable_of_hasCompactSupport h.2.smul_right)
      ((h.1.continuous.mul (hc.norm.pow 2)).integrable_of_hasCompactSupport h.2.mul_right)
  · intro y hy
    simp only [discrepancy,image_eq_zero_of_notMem_tsupport
      (show y ∉ tsupport (bump d n) from hy),zero_mul]

end
end NoSlip.Form
