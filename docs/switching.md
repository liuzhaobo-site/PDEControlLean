# Control families, time cutoffs and BV sampling

All names below belong to `PDEControl.Duality`. Import `PDEControl` or the specific module linked here.

## Full row rank

[RankOpen](../PDEControl/Duality/RankOpen.lean) treats real rectangular matrices. The witness in `matrix_surjective_iff_right_minor` is a **right factor** B for which AB has nonzero determinant. B need not select columns. For a continuous family, fixing the witness at one parameter proves openness of surjectivity. This argument gives no uniform inverse bound over the full parameter space.

## Switching a forcing

[TimeCutoff](../PDEControl/Duality/TimeCutoff.lean) supplies a smooth decreasing weight on a window from a to b with a < b. It equals one before a and zero after b. On any covering interval the derivative has L¹ norm one. If F is continuous there and bounded in norm by M, then the L¹ cost of the extra forcing χ′F is at most M, independently of the width. Use `switch_cost` for an arbitrary antitone C¹ switch with the prescribed endpoint values.

## Weighted terminal traces

[WeightedEndpoint](../PDEControl/Duality/WeightedEndpoint.lean) combines a left limit of w with an essential bound on ρw and divergence of |ρ|. The endpoint must vanish. An essential bound alone cannot fix an arbitrary value at the endpoint. The [checked example](../checks/Example.lean) applies this to a trajectory with endpoint S z + K u and invokes `terminal_zero_iff` to obtain the adjoint identity.

## Approximation of BV data

[BVSampling](../PDEControl/Duality/BVSampling.lean) treats finite-dimensional real normed spaces. Consistent samples converge almost everywhere. For L¹ convergence the samples must stay inside the interval and the sampled values must be measurable up to null sets. Countable measurable cells suffice.

[MidpointSampling](../PDEControl/Duality/MidpointSampling.lean) constructs the midpoint rule on (0,1). With n+1 cells the spatial displacement is at most 1/(2(n+1)). This bounds the displacement of sampling points, not the pointwise error of a discontinuous BV function. The reconstruction converges in L¹.
