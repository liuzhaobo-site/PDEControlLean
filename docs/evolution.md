# Evolution and endpoint control

## From observation to quadratic reachability

Let K map controls U into the terminal space X, both real Hilbert spaces. Let Q be a bounded bilinear map from U × U to X. Assume ‖φ‖ ≤ C ‖K*φ‖ for all φ, with C ≥ 0. Given R ≥ 0, the two conditions

- C ‖Q‖ R ≤ 1/4
- C ‖z‖ ≤ R/2

give a control u satisfying ‖u‖ ≤ R and K u + Q(u,u) = z. For C positive, the target ball has radius R/(2C). No symmetry assumption on Q is needed.

[QuadraticControl](../PDEControl/Duality/QuadraticControl.lean) constructs a bounded right inverse L of K from [linear null control](../PDEControl/Duality/Terminal.lean) applied to the negative identity. The fixed point map is u ↦ Lz − LQ(u,u). The radius conditions bound its image by 3R/4 and its Lipschitz constant by 1/2 on the ball. [QuadraticFlow](../PDEControl/KdV/QuadraticFlow.lean) proves existence and stability. The conclusion concerns this exact quadratic map. An application with a higher-order remainder needs an additional estimate and argument.

## Bounded generators

[Semigroup](../PDEControl/Duality/Semigroup.lean) defines S(t) = exp(−tA) for a bounded linear operator A on a real Hilbert space. Differentiation yields S′(t)x = −AS(t)x. If ⟨Ax,x⟩ ≥ 0 for every x, the squared norm is nonincreasing and ‖S(t)x‖ ≤ ‖x‖ for t ≥ 0. The proof adapts the bounded approximation step of the KdV Yosida construction. Passage to an unbounded generator needs separate convergence and domain arguments.

## Energy and traces

- [StokesModes](../PDEControl/NS/StokesModes.lean) sums scalar energy identities for positive modal rates. Supply absolutely continuous orbits, square-integrable forcing, the almost everywhere evolution equation and summable initial and forcing energies. Constructing an eigenbasis remains an application step.
- [EnergyChain](../PDEControl/NS/EnergyChain.lean) gives integral chain rules for quadratic and corrected energies. [Gronwall](../PDEControl/NS/D47_GronwallAC.lean) retains the dissipation term.
- [TraceRank](../PDEControl/NS/TraceRank.lean) bounds the codimension inside the closure of the full trace range by the number of linear constraints. [TimeDilationTrace](../PDEControl/NS/TimeDilationTrace.lean) recovers one-sided derivatives from a scaling identity. Neither constructs a Sobolev trace operator.
- [Green](../PDEControl/KdV/Green.lean) and [Weight](../PDEControl/KdV/Weight.lean) reduce boundary fluxes using specified endpoint identities. [TwoTimeGreen](../PDEControl/KdV/TwoTimeGreen.lean) compares Dirichlet profiles without differentiating them in time.

## Observation estimates

[ObserveTime](../PDEControl/NS/ObserveTime.lean) eliminates an interior time derivative with a weight vanishing at both endpoints. [ObserveAverage](../PDEControl/NS/ObserveAverage.lean) averages an assumed observation bound over a subinterval. [F21Resolvent](../PDEControl/NS/F21Resolvent.lean) studies the regularized Gram operator V*V + t²I for t positive. These tools require application-specific estimates to obtain a PDE observability inequality.

See [checked examples](../checks/Example.lean), the [API](../API.md) and [source attribution](../NOTICE.md).
