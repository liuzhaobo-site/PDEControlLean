# From a bounded inverse to a contraction semigroup

## Sign convention and domain

Work on a real Hilbert space H. Start with a bounded linear map G on H, injective, with dense range and ⟨Gx,x⟩ ≥ 0 for every x. Define A on range G by A(Gf) = f. The generator is **−A**. Start with `PDEControl.Duality.shifts_exist` in [Generator](../PDEControl/Duality/Generator.lean). It constructs the family of shifts from these assumptions by coercivity. Existence of the shifts is a conclusion.

For r positive the shift K(r) is (I + rG)⁻¹. The resolvent (rI + A)⁻¹ is GK(r), and the bounded Yosida approximation Aᵣ is rK(r). The library proves an integrable weighted resolvent bound for fractional orders strictly between zero and one. It does not identify a fractional Sobolev domain.

## Finding the proof you need

All names below are in `PDEControl.Duality.ShiftFamily`.

| Declaration | Conclusion |
|---|---|
| `yosida_comparison` | Compare approximate trajectories for initial data Gf. |
| `uniform_cauchy` | Extend convergence to arbitrary data using density and contractivity. |
| `homogeneous_uniform` | Uniform convergence on [0,T] for each initial datum along r = n+1. |
| `homogeneous_add_time` | S(s+t)x = S(s)S(t)x for s,t ≥ 0. |
| `homogeneous_integral` | S(t)Gf − Gf = −∫₀ᵗ S(s)f ds. |
| `generator_iff` | x = Gf exactly when the derivative at zero within [0,1] is −f. |

The convergence is strong for each datum. No convergence in operator norm is claimed. The construction requires a bounded inverse on all H and does not cover all generators.

## Forcing and uniqueness

[Duhamel](../PDEControl/Duality/Duhamel.lean) treats a separable source a(t)f. On [0,T] the fixed-interval convolution integrates a(t−s)S(s)f for 0 ≤ s ≤ T. The integrand vanishes for s ≥ t when a vanishes at nonpositive arguments. For a continuously differentiable on ℝ with this vanishing condition, `forcedOrbit_deriv`, `forcedOrbit_initial` and `forcedOrbit_graph` give zero initial data and u(t) = G(a(t)f − u′(t)). This yields u′ + Au = a(t)f. The derivative is computed through the time profile.

[WeakOrbit](../PDEControl/Duality/WeakOrbit.lean) tests against G*φ. Its separate `weak_unique` theorem allows continuous trajectories for which only Gu and Gv have derivatives on the open interval. If (Gu)′ = Gf − u and (Gv)′ = Gf − v, then ‖G(u−v)‖² is nonincreasing. Equal initial values imply equality by injectivity. A distributional solution must first be shown to have these properties.

[DenseTests](../PDEControl/NS/DenseTests.lean), [ScalarTraces](../PDEControl/NS/ScalarTraces.lean) and [PrimitiveDerivative](../PDEControl/NS/PrimitiveDerivative.lean) support weak formulations. A common full-measure set is obtained for countably many scalar identities. Extending from dense tests to all tests requires continuity.

## HUM and exact control

[HUM](../PDEControl/Duality/HUM.lean) takes a bounded control map K from U to X. Here K is unrelated to the shifts above. If ‖φ‖ ≤ C‖K*φ‖ for all φ and C > 0, then KK* is coercive and invertible. The explicit control Lz = K*(KK*)⁻¹z reaches z with ‖L‖ ≤ C. For any Ku = z the exact excess is ‖u‖² − ‖Lz‖² = ‖u−Lz‖². Use `hum_reaches` and `hum_cost` with the observation hypothesis. The total inverse operation alone gives no reachability guarantee. For the weaker null-control inequality use [Terminal](../PDEControl/Duality/Terminal.lean).

[Lean examples](../checks/Example.lean) · [Full signatures](../API.md) · [Sources](../NOTICE.md)
