# Weak equations and smooth controls

Import `PDEControl` and open `PDEControl.Duality`. The [checked examples](../checks/Example.lean) at the end of the file illustrate the interfaces. See [attribution](../NOTICE.md#weak-equations-and-smooth-controls).

## Positive Dirichlet Laplacian on an interval

[WeakLaplacian](../PDEControl/Duality/WeakLaplacian.lean) works on (0,L) for L > 0 with real L² classes. The graph `DirichletGradient u g` consists of limits of pairs (φ,φ′) with φ smooth and compactly supported in the open interval. Convergence takes place in both L² coordinates. This encodes the zero trace of u.

The definition `WeakDirichletLaplace u f` asks for a graph pair (u,g) satisfying

    ⟨h,g⟩ = ⟨v,f⟩   for every graph pair (v,h).

The theorem `weak_laplacian_iff_second_derivative` proves that this holds precisely when u has such a graph derivative g and the distributional identities u′ = g and g′ = −f hold. In particular, the operator is −d²/dx². There is no zero boundary condition on g. In the reverse implication the test identity extends to all energy tests by continuity. The library also proves uniqueness, symmetry and ⟨u,f⟩ = ‖g‖².

[RodDirichlet](../PDEControl/Duality/RodDirichlet.lean) maps these pairs on (0,π) into the existing heat rod graph. Its cosine expansion follows from `rod_test_sum`. This is a one-way graph inclusion. The results do not assume a multidimensional elliptic regularity theorem.

## Conservative transport

[WeakTransport](../PDEControl/Duality/WeakTransport.lean) uses coordinates (x,t). The material derivative of a test is Dφ(x,t)[V(x,t),1]. For each C¹ test with compact support inside D the residual u Dφ[V,1] + f φ must be integrable with respect to μ and have zero integral. For Lebesgue measure this is the interior formulation of

    ∂ₜ u + divₓ(u V) = f.

No initial trace or boundary flux is specified. For a C¹ weight q, the new source is q f + u Dq[V,1]. The time cutoff theorem specializes this rule to the smooth switch in [TimeCutoff](../PDEControl/Duality/TimeCutoff.lean).

[TransportFlux](../PDEControl/Duality/TransportFlux.lean) proves the weak identity in one spatial dimension from globally C¹ density and flux and the classical balance on D. It uses integration by parts separately in time and space.

[Characteristic](../PDEControl/Duality/Characteristic.lean) gives a second construction. Push forward Lebesgue measure on (a,b] by a continuous characteristic with derivative (V,1) on the closed interval. For continuous V and endpoints outside D, unit density against this occupation measure solves the homogeneous equation. Such a measure can be singular. This construction does not assert existence of characteristics for arbitrary velocities.

## Smooth controls and reachable states

[SmoothControls](../PDEControl/Duality/SmoothControls.lean) uses the KdV real L² input space. Smooth controls supported strictly inside the interval separate signals and are dense. For a bounded linear terminal map K into a real Hilbert space, continuity yields

    closure(K(C∞c(0,T))) = closure(range K).

Consequently smooth inputs give approximate controllability exactly when the Hilbert adjoint of K is injective. This does not guarantee exact reachability by a smooth input or uniform bounds for a sequence of approximating controls.

## Locally integrable densities

[TransportDensity](../PDEControl/Duality/TransportDensity.lean) treats one space coordinate and one time coordinate. On an open D the state u, flux uV and source f must each be locally L¹ for Lebesgue measure. Compactly supported C¹ tests give an integrable residual by `transport_residual_integrable`. Fubini then identifies the iterated balance (space first) with the spacetime identity in `transport_density_iff`, retaining `TransportData` on the right. An occupation measure alone supplies no such density. Tests inside D impose no initial or boundary values.
