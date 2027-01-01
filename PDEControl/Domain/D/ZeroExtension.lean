/- Modified by PDEControlLean. Adapted for this library. See NOTICE.md for sources and changes. -/
module
public import PDEControl.Domain.D.WeakSol
public import PDEControl.Domain.NS.Dirichlet

@[expose] public section

/-! Zero extension for every L² datum. On the Dirichlet graph,
every spatial derivative is extended by zero without a wall measure. -/
namespace NoSlip.Push
noncomputable section
open NoSlip.NS MeasureTheory Set Filter
variable {d : ℕ} {D : Set (Space d)} {v : NS.Field D} {q : Grad D}

def extendZero (v : NS.Field D) := D.indicator (fun x => v x)

theorem extend_mem (hd : IsOpen D) (v : NS.Field D) : MemLp (extendZero v) 2 volume :=
  (memLp_indicator_iff_restrict hd.measurableSet.nullMeasurableSet).mpr (Lp.memLp v)

theorem extend_back (hd : IsOpen D) (v : NS.Field D) :
    ((extend_mem hd v).restrict D).toLp _ = v := by
  apply Lp.ext
  apply ((extend_mem hd v).restrict D).coeFn_toLp.trans
  filter_upwards [ae_restrict_mem hd.measurableSet] with x hx
  exact indicator_of_mem hx _

theorem extend_support (v : NS.Field D) : Function.support (extendZero v) ⊆ closure D := by
  intro x hx
  apply subset_closure
  by_contra h
  exact hx (indicator_of_notMem h _)

theorem extend_sol (hd : IsOpen D) (hv : v ∈ sol D) :
    Weak univ (extendZero v) :=
  ((weak_iff (v := v) (f := fun x => v x) EventuallyEq.rfl).mpr hv).extend hd.measurableSet

theorem integral_extend (hd : IsOpen D) (v : NS.Field D) (φ : Space d → ℝ) :
    (∫ x, φ x • extendZero v x) = ∫ x in D, φ x • v x := by
  have h : (fun x => φ x • extendZero v x) = D.indicator (fun x => φ x • v x) := by
    funext x
    by_cases hx : x ∈ D <;> simp [extendZero,hx]
  rw [h,integral_indicator hd.measurableSet]

theorem extend_derivative (hd : IsOpen D) (hv : Dirichlet v q)
    {φ : Space d → ℝ} (hp : ScalarTest φ) (i : Fin d) :
    (∫ x, fderiv ℝ φ x (axis i) • extendZero v x) = - ∫ x, φ x • extendZero (q i) x := by
  rw [integral_extend hd v (fun x => fderiv ℝ φ x (axis i)),integral_extend hd]
  exact hv φ hp trivial i

end
end NoSlip.Push
