# Heat observation and null control

There are three independent routes. The time Carleman estimate uses no observation operator. The spectral route takes low frequency observation as an input or derives it from a reconstruction. The full-state example constructs a control without spectral assumptions.

## Time weights and heat modes

The [NoSlip weights](../PDEControl/NS/CarlemanWeights.lean) compare two Oseen observation weights with a flat time cutoff. [Parameter selection](../PDEControl/NS/OseenParameters.lean) gives the strict margins and [pole absorption](../PDEControl/NS/WeightedPoleBounds.lean) controls inverse powers of the endpoint gap.

[Carleman](../PDEControl/Duality/Carleman.lean) proves an independent estimate for a real scalar rate λ. Take a twice continuously differentiable time phase φ and a continuously differentiable mode u with u(a) = u(b) = 0. With w = exp(φ)u, the cross term in |w′ + (λ−φ′)w|² equals the derivative of (λ−φ′)w² plus φ″w². Integrating gives

    ∫ φ″ |exp(φ)u|² ≤ ∫ |exp(φ)(u′ + λu)|².

The quadratic phase φ(t) = st² gives gain 2s for s > 0. The same gain holds for a finite sum over arbitrary real modal rates. The estimate is useful for positive curvature. No spatial observation term, boundary Carleman theorem or passage to infinitely many modes is implicit.

## Spectral inequality and heat tails

Use [SpectralObservation](../PDEControl/Duality/SpectralObservation.lean) with the [Hilbert basis projections](../PDEControl/NS/HilbertCut.lean). For a finite index set I let P be its orthogonal cutoff. If dᵢ are bounded linear functionals satisfying dᵢ(B bⱼ) = δᵢⱼ on I, then

    ‖Px‖ ≤ (∑ᵢ∈I ‖dᵢ‖) ‖B Px‖.

Alternatively supply a bounded left inverse on the observed subspace. Outside I, diagonal heat decay over time Δ with Δλᵢ ≥ R gives a squared tail bound exp(−2R)‖y‖² by Parseval, where y is the previous state. The construction and cost of local biorthogonal tests depend on the geometry.

## Lebeau–Robbiano iteration

[LebeauRobbiano](../PDEControl/Duality/LebeauRobbiano.lean) numbers windows backwards from the observed endpoint. Put Rₙ = A·2ⁿ with A > 0. Each observation Bₙ has norm at most one. Assume the low band satisfies the spectral inequality with constant Lₙ ≥ 1 and 8Lₙ² ≤ exp(Rₙ). The diagonal evolution outside this band must have Δₙλᵢ ≥ Rₙ. The step proved by `lr_step` is

    exp(−Rₙ) ‖xₙ‖² ≤ ‖Bₙ xₙ‖² + exp(−Rₙ₊₁) ‖xₙ₊₁‖².

Finite telescoping keeps the remainder explicit. A uniform bound on ‖xₙ‖² makes it vanish. For windows Δₙ = T/2ⁿ⁺¹ the partial durations equal T − T/2ᴺ. A cutoff retaining all rates below (2A/T)4ⁿ suffices. For Lₙ = exp(c·2ⁿ), c ≥ 0, take A ≥ log 8 + 2c.

For a bounded free terminal operator S and control map K, `heat_null_control` requires an adjoint path for each φ, with ‖S*φ‖ ≤ ‖x₀‖ and all partial observation sums bounded by ‖K*φ‖². The result is a bounded linear map F with Sz + K(Fz) = 0 for each initial datum z and ‖F‖ ≤ exp(A/2). It selects the unique least-norm control. The user must establish the path, window bounds and low frequency inequality for a specific observation region.

## Full distributed control

[DistributedControl](../PDEControl/Duality/DistributedControl.lean) uses the [ShiftFamily](generators.md) contraction semigroup with identity actuator. For T > 0 the input f(s) = −S(s)x/T yields the exact mild trajectory (1−t/T)S(t)x and ‖f(s)‖ ≤ ‖x‖/T. This example acts on the full state. It does not establish localized or boundary control.

[Checked examples](../checks/Example.lean) · [Full Lean signatures](../API.md) · [Sources](../NOTICE.md)
