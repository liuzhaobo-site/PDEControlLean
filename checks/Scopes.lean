import PDEControl
import Lean
open Lean Meta Elab Command
private partial def inspectScopes (n : Name) (e : Expr) : MetaM Unit := do
  if e.isForall then
    forallTelescope e fun xs body => do
      for x in xs do inspectScopes n (← inferType x)
      inspectScopes n body
  else if e.isApp then
    let fn := e.getAppFn.constName?.getD .anonymous
    let args := e.getAppArgs
    let ix := if fn == `MeasurableSet then 1 else 3
    if [`MeasureTheory.AEStronglyMeasurable, `MeasureTheory.StronglyMeasurable, `MeasurableSet].contains fn then
      let some m := args[ix]? | throwError "missing measurable space"
      unless m.isFVar do throwError "unsupported measurable space in {n}"
      IO.println s!"SCOPE|{n}|{fn}|{(← m.fvarId!.getDecl).userName}"
    else
      for x in args do inspectScopes n x
run_cmd do
  liftTermElabM do
    for n in [
        `PDEControl.Duality.conditional_mean_iff_events,
        `PDEControl.Duality.conditional_equal_iff_events,
        `PDEControl.Duality.conditional_restrict,
        `PDEControl.Duality.conditional_observation,
        `PDEControl.Duality.conditional_superposition,
        `PDEControl.Duality.independent_gain_mean,
        `PDEControl.Duality.independent_gain_centered,
        `PDEControl.Duality.independent_update_mean,
        `PDEControl.Duality.independent_gain_cross,
        `PDEControl.Duality.independent_gain_second,
        `PDEControl.Duality.independent_gain_orthogonal,
        `PDEControl.Duality.conditionalEnergy,
        `PDEControl.Duality.conditionalPairing,
        `PDEControl.Duality.conditional_polarization,
        `PDEControl.Duality.conditional_pairing_from_moments,
        `PDEControl.Duality.conditional_energy_add,
        `PDEControl.Duality.conditional_pythagoras_iff,
        `PDEControl.Duality.conditional_energy_iff_events,
        `PDEControl.Duality.conditional_cross_transfer,
        `PDEControl.Duality.conditional_adjoint,
        `PDEControl.Duality.conditional_orthogonal_restrict,
        `PDEControl.Duality.innovation_orthogonal,
        `PDEControl.Duality.innovation_energy,
        `PDEControl.Duality.independent_gain_energy,
        `PDEControl.Duality.independent_update_energy,
        `PDEControl.Duality.probability_polarization,
        `PDEControl.Duality.probability_pythagoras_iff,
        `PDEControl.Duality.probability_energy_event,
        `PDEControl.Duality.probability_pairing_event,
        `PDEControl.Duality.probability_orthogonal_iff_events,
        `PDEControl.Duality.probability_mean_iff_events] do
      inspectScopes n (← getConstInfo n).type
      IO.println s!"INSPECTED|{n}"
