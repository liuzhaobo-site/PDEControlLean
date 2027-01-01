# Local control of Dirichlet heat bands

Import `PDEControl.Duality.LocalHeat` for the control theorem and `PDEControl.Duality.SpatialCarleman` for the weighted estimates.

For a direct proof covering all frequencies, see [the moment method](moments.md).

## What the control theorem solves

Use `rectangle_heat_null` with any finite cutoff N, T > 0 and a < b. Choose 0 < a < b < π for an interior actuator. For mode j = 1,…,N the free multiplier is exp(−j²T). The adjoint of the input map sends coefficients c to

    (x,s) ↦ Σ cⱼ exp(−j²(T−s)) sin(jx).

The control space is real L² on [a,b] × [0,T] for any finite measure with full support. The conclusion gives one bounded linear control selector for all initial coefficient vectors. With ordinary area measure the coefficients represent sine moments, so the input map uses unnormalized sine functions. If using orthonormal coefficients, include the corresponding normalization factor.

1. `wave_orthogonal` and `sine_moment` compute the full interval pairing with factor π/2.
2. `sine_unique` extends vanishing on a nonempty open interval by real analyticity, then recovers all coefficients.
3. `sensor_injective` lifts almost everywhere equality to equality of continuous representatives by full support. Only then does the proof use the terminal time section. No trace of an arbitrary L² function is taken.
4. `finite_observation_bound` bounds the inverse on the observed range. With zero lag it gives `interval_spectral` on [a,b]. With varying lag the same argument yields space-time observability, and `local_heat_null` applies `linear_null_control` to the adjoint input map.

The bound may depend on N. No exponential growth rate in N has been established. The dyadic assumptions of [the infinite-dimensional argument](parabolic.md) remain separate. Vanishing terminal moments up to N does not control the higher modes.

## Spatial weights

`spatial_carleman` applies the existing quadratic weight twice on [a,b] to a C² function with both u and u′ zero at both ends. The first application controls u by (∂ + l)u. The second controls this derivative by (∂ + r)(∂ + l)u. Choosing r = −l gives `spatial_laplacian_carleman` for u″ − l²u with gain (2s)² in the squared norm weighted by exp(2sx²), s ≥ 0.

`PDEControl.NS.HeatConjugation.heat_conjugation_identity` expands the multidimensional conjugated backward heat operator using actual Fréchet derivatives. The identity alone supplies no coercivity or boundary observation inequality. `PDEControl.NS.WindowB.modeC_heat` and `modeS_heat` provide explicit half-line profiles. The interval argument above uses analyticity independently of these results.
