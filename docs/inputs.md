# Forced evolution, admissibility and energy spaces

## Bochner forcing

Use [Bochner](../PDEControl/Duality/Bochner.lean) with the [ShiftFamily hypotheses](generators.md). On a real Hilbert space H, let S be the resulting contraction semigroup. For 0 ≤ t ≤ T and an interval integrable H-valued function f the trajectory is

    u(t) = S(t)x + ∫₀ᵗ S(t−s)f(s) ds.

`ShiftFamily.mild_continuous` gives continuity on the closed interval. `mild_restart` expresses the trajectory at t using u(b) and the integral from b to t for any 0 ≤ b ≤ t. The integral uses the clamped propagator only to extend the integrand outside the interval of interest. On the physical time triangle clamping leaves the propagator unchanged.

`mild_stability` bounds the distance between two trajectories by the distance of their initial states plus the integral of the norm of the source difference. No time differentiability or separation of variables is required. These conclusions are about mild trajectories. For strong differentiability with a separable causal source see [Duhamel](../PDEControl/Duality/Duhamel.lean).

## Control operators

[InputMap](../PDEControl/Duality/InputMap.lean) uses `Inputs U T`, the Bochner L¹ space on (0,T] modulo almost everywhere equality. For a bounded map B from U to H, `ShiftFamily.actuator` sends a control to its terminal response from zero. Its norm is at most ‖B‖ for every nonnegative T. The zero horizon is allowed.

[Admissible](../PDEControl/Duality/Admissible.lean) treats a general input space X. Fix a dense subspace D and a linear endpoint map F on D. For C ≥ 0, the bound ‖Fu‖ ≤ C‖u‖ is equivalent to a unique continuous extension of norm at most C. In Hilbert spaces the equivalent observation criterion uses a bounded O with ⟨Fu,y⟩ = ⟨u,Oy⟩.

For an extrapolated endpoint W from X to Z, give an injective bounded embedding J from H to Z and prove J(Fu) = Wu on D. Then `admissible_iff_lift` gives the equivalence between the core estimate and a unique bounded K from X to H satisfying JK = W with the same bound. Establishing the core estimate for a particular boundary actuator remains a PDE problem.

## Energy constraints and weak continuity

[EnergySpace](../PDEControl/Duality/EnergySpace.lean) generalizes a KdV state-gradient construction. Supply a bounded trajectory map J into L², a reconstruction operator P and a trace operator B. The pairs (x,g) satisfying Jx = Pg and Bg = 0 almost everywhere form a closed subspace of the product. Completeness, preservation under strong limits and uniqueness of g under injectivity on ker B are separate results.

The [NS energy chain](../PDEControl/NS/Energy/D458_EnergyAC.lean) uses a weakly continuous, uniformly bounded trajectory on [a,b] with a < b. For nonnegative integrable F and G with integrable squares, assume that for almost every r the following estimate holds simultaneously for every ordered pair s,t in the interval.

    |⟨u(r),u(t)−u(s)⟩| ≤ F(r) ∫ₛᵗ G.

The common exceptional set matters. [Strong continuity](../PDEControl/NS/Energy/D285_StrongContinuity.lean) and [the energy increment estimate](../PDEControl/NS/Energy/D456_EnergyIncrement.lean) then yield

    |‖u(t)‖² − ‖u(s)‖²| ≤ 65 ∫ₛᵗ (F² + G²).

The squared norm is absolutely continuous. This result does not assume an H-valued time derivative. Check the exact integrability and time conditions in the [API](../API.md).

[Checked examples](../checks/Example.lean) · [Provenance](../NOTICE.md)
