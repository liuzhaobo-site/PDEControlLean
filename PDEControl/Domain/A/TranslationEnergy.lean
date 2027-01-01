/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.LineSquare
public import PDEControl.Domain.A.DirichletMass
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-! Translation on the zero extension measures Dirichlet energy without
requiring the original domain to be convex. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
variable {d : ℕ} {D : Set (Space d)}

theorem integrable_bounded (hd : Regular D) {f : Space d → ℝ} (h : Continuous f) :
    IntegrableOn f D := (h.continuousOn.integrableOn_compact hd.bounded.isCompact_closure).mono_set
      subset_closure

theorem along_integrable (hd : Regular D) (a : Test D) (h : Space d) :
    Integrable (Function.uncurry fun x t => density a.field (line x h t))
      ((volume.restrict D).prod (volume.restrict (Icc (0:ℝ) 1))) := by
  rw [Measure.prod_restrict]
  have hc : Continuous (Function.uncurry fun x t => density a.field (line x h t)) :=
    (density_cont a.smooth).comp (continuous_fst.add (continuous_snd.smul continuous_const))
  exact (hc.continuousOn.integrableOn_compact
    (hd.bounded.isCompact_closure.prod isCompact_Icc)).mono_set
      (Set.prod_mono subset_closure Subset.rfl)

theorem shift_mass (a : Test D) (h : Space d) :
    (∫ x in D, density a.field (x + h)) ≤ diss a.gradient := by
  have hi := (density_integrable a).comp_add_right h
  calc
    _ ≤ ∫ x, density a.field (x+h) := setIntegral_le_integral hi
      (Eventually.of_forall fun _ => density_nonneg _ _)
    _ = _ := by rw [integral_add_right_eq_self,density_mass]

theorem translation_energy (hd : Regular D) (a : Test D) (h : Space d) :
    (∫ x in D, ‖a.field (x+h) - a.field x‖^2) ≤ ‖h‖^2 * diss a.gradient := by
  have hp := along_integrable hd a h
  have hi : IntegrableOn (fun x => ‖a.field (x+h) - a.field x‖^2) D :=
    integrable_bounded hd (((a.smooth.continuous.comp (continuous_id.add continuous_const)).sub
      a.smooth.continuous).norm.pow 2)
  calc
    _ ≤ ∫ x in D, ‖h‖^2 * ∫ t in Icc (0:ℝ) 1, density a.field (line x h t) :=
      integral_mono hi (hp.integral_prod_left.const_mul _) fun x => segment_square a.smooth x h
    _ = ‖h‖^2 * ∫ t in Icc (0:ℝ) 1, ∫ x in D, density a.field (line x h t) := by
      rw [integral_const_mul,integral_integral_swap hp]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hle := integral_mono hp.integral_prod_right
        (integrable_const (diss a.gradient)) (fun t => shift_mass a (t • h))
      simpa only [Function.uncurry_apply_pair, setIntegral_const, Real.volume_real_Icc,
        sub_zero, max_eq_left zero_le_one, one_smul] using hle

end
end NoSlip.Form
