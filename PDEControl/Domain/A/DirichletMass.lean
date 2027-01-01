/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.A.SegmentEnergy
public import PDEControl.Domain.D.TestGraph
public import PDEControl.Domain.D.TwoNorm

@[expose] public section

/-! The full-space mass of an interior test and its gradients equals
the energy measured on the restricted domain. -/
namespace NoSlip.Form
noncomputable section
open NoSlip.NS NoSlip.Push Set MeasureTheory
open scoped ContDiff
variable {d : ℕ} {D : Set (Space d)}

theorem test_square (a : Test D) :
    ‖a.value‖^2 = ∫ x in D, ‖a.field x‖^2 := by
  rw [NoSlip.D.d3_L2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [a.value_ae] with x hx
  rw [hx]

theorem column_integrable (a : Test D) (i : Fin d) :
    Integrable (fun x => ‖a.column i x‖^2) volume := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := D)
    (l2_sq_int (a.column_mem i)) ?_
  intro x hx
  have hz : x ∉ tsupport (a.column i) := fun h => hx (a.inside (a.column_supp i h))
  simp [image_eq_zero_of_notMem_tsupport hz]

theorem column_square (a : Test D) (i : Fin d) :
    ‖a.gradient i‖^2 = ∫ x, ‖a.column i x‖^2 := by
  change ‖(a.column_mem i).toLp _‖^2 = _
  rw [l2_square]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : x ∉ tsupport (a.column i) := fun h => hx (a.inside (a.column_supp i h))
  simp [image_eq_zero_of_notMem_tsupport hz]

theorem density_integrable (a : Test D) : Integrable (density a.field) volume :=
  integrable_finsetSum _ fun i _ => column_integrable a i

theorem density_mass (a : Test D) :
    (∫ x, density a.field x) = diss a.gradient := by
  change (∫ x, ∑ i : Fin d, ‖a.column i x‖^2) = _
  rw [integral_finsetSum _ fun i _ => column_integrable a i]
  simp_rw [← column_square]
  rfl

end
end NoSlip.Form
