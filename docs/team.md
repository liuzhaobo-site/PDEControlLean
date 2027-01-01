# Analysis and control tools from Navier–Stokes and KdV

Use [the full signatures](../API.md) and [four worked uses at the end of Example.lean](../checks/Example.lean). Each entry in the [catalog](../theorem-index.jsonl) provides the exact import and namespace. For example, `python3 search.py "ray obstruction" --json -n 1` finds a result in namespace `PDEControl.KdV.Endpoint` imported from `PDEControl.KdV.EndpointLogic`.

## Construct a smooth time control

For positive c and length l, [WeightedPole](../PDEControl/NS/WeightedPole.lean) uses the zero extension of exp(−c/[t(l−t)]⁴) on (0,l). Positive real powers rescale c. All derivatives vanish at both endpoints, including after multiplication by the prescribed inverse powers of the gap. To sum such controls use [SmoothSum](../PDEControl/NS/SmoothSum.lean). Supply a summable sequence of uniform bounds for each derivative order, including order zero. Flatness and common support can then pass to the sum.

## Represent and transform observations

[JetExtension](../PDEControl/NS/JetExtension.lean) turns domination by a finite family of continuous profiles on a compact space into a functional representation. The sum of coordinate norms is controlled by the operator norm. [Interchange](../PDEControl/NS/Interchange.lean) moves functionals through integrals under the stated integrability or domination hypotheses. [FourierJet](../PDEControl/NS/FourierJet.lean) provides inversion with directional multipliers and an integrable majorant uniform in the evaluation point for Schwartz data.

For a continuous function bounded on positive times by C(1+s)ᵐ exp(hs), [Laplace](../PDEControl/NS/Laplace.lean) gives analyticity for Re z > h. [Moment](../PDEControl/NS/Moment.lean) evaluates exponential moments. [Resolvent](../PDEControl/NS/Resolvent.lean) treats the regular set of a continuous real profile. Its zero convention at poles does not extend the analyticity conclusion there. [Wave](../PDEControl/NS/Wave.lean) supplies entire functions and uniqueness from real values.

## Test an obstruction to control

[EndpointLogic](../PDEControl/KdV/EndpointLogic.lean) accepts an abstract reachability relation. Fix a positive control radius η. If every reachable terminal state from ρψ has norm at least cρ for all sufficiently small positive ρ and all controls of norm below η, with c positive, local null control fails. The application must establish this uniform lower bound.

[IntegralBounds](../PDEControl/KdV/IntegralBounds.lean), [Sobolev](../PDEControl/KdV/Sobolev.lean) and [Taylor](../PDEControl/KdV/Taylor.lean) give explicit interval estimates. The pointwise estimate requires a derivative continuous on the closed interval of positive length. Applying it to a weak Sobolev class requires a suitable representative.

## Estimates with fixed coefficients

[Propagation](../PDEControl/KdV/Propagation.lean) propagates the gap from 1/4 by the factor exp(4∫B) under the scalar balance λ′ = (4λ−1)B and the stated continuity assumptions. [Monotone](../PDEControl/KdV/Monotone.lean) compares endpoint moments. [Initial](../PDEControl/KdV/Initial.lean), [TerminalBounds](../PDEControl/KdV/TerminalBounds.lean), [Absorption](../PDEControl/KdV/Absorption.lean) and [Remainder](../PDEControl/KdV/Remainder.lean) retain explicit smallness conditions and constants. Check these before transferring to a different equation.

[Affine](../PDEControl/KdV/Affine.lean) uses clamped boundary data for double integration by parts. [Cubic](../PDEControl/KdV/Cubic.lean) contains Wronskian cancellations and [Nonlinear](../PDEControl/KdV/Nonlinear.lean) contains lift identities. These algebraic steps alone establish no PDE existence theorem.
