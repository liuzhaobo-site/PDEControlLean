# Conditional moments in control

Import `PDEControl` and open `PDEControl.Duality`, or import the individual modules below. These results concern random variables at a single update. They require no construction of a stochastic integral.

## Information and event tests

In [ConditionalTests](../PDEControl/Duality/ConditionalTests.lean), m is the past σ-algebra, m₀ the ambient σ-algebra and μ the measure. The finite-event characterizations require m ≤ m₀ and σ-finiteness of the trimmed measure. The signals are integrable and take values in a real Banach space. An integrable candidate Y must be almost everywhere strongly measurable relative to m.

* `conditional_mean_iff_events` characterizes Y = E[X | m] almost everywhere by equality of the integrals of X and Y on every m-measurable set of finite measure.
* `conditional_equal_iff_events` tests equality of two conditional means without assuming either signal is past measurable.
* `conditional_observation`, `conditional_superposition` and `conditional_restrict` transport equality through bounded linear operators, finite sums and reduction of information.

## Past gains and independent noise

In [IndependentMoments](../PDEControl/Duality/IndependentMoments.lean), the scalar gain X is almost everywhere strongly measurable relative to m. The noise Z is strongly measurable relative to n, a σ-algebra independent of m. The required products must be integrable. For two future variables Z and W the same n suffices. They may be correlated with one another.

The scalar formula uses the raw second moment E[Z²]. It coincides with the variance for centered noise on a probability space. The mixed formula uses E[ZW]. Check the source for the measurable spaces, which Lean may hide when printing implicit arguments.

## Polarization and control duality

[ConditionalPolarization](../PDEControl/Duality/ConditionalPolarization.lean) defines Q(X) as the conditional expectation of ‖X‖² and B(X,Y) as that of the real inner product. For square-integrable signals,

    B(X,Y) = (Q(X+Y) − Q(X) − Q(Y)) / 2     almost everywhere.

Use `conditional_pairing_from_moments` for given representatives of the three energies. Use `conditional_cross_transfer` when the energies agree across two real inner product spaces. Equality of the two individual energies alone does not determine the cross term. The result `conditional_adjoint` moves a deterministic control operator across B. The [checked examples](../checks/Example.lean) use the same Hilbert space operator convention as terminal duality.

## One-step energy balance

In [Innovation](../PDEControl/Duality/Innovation.lean), a centered increment means that its conditional expectation given the past vanishes. On a finite measure space this implies conditional orthogonality to every past square-integrable state. No independence is required for this step.

On a probability space let U be a past-measurable state, X a past scalar gain, and Z centered independent noise as above. Assume U, Z and XZ are square-integrable. Then `independent_update_energy` gives

    Q(U + XZ) = ‖U‖² + X² E[‖Z‖²]     almost everywhere.

This is a conditional second moment identity. It does not establish a stochastic heat equation, an Itô isometry or a controllability conclusion. For probabilistic use, ensure the conditioning σ-algebra is subordinate to the ambient one, the trimmed measure is σ-finite and the integrated variables are integrable. Mathlib defines conditional expectation even outside these hypotheses.

## Probability spaces

Use [ProbabilityMoments](../PDEControl/Duality/ProbabilityMoments.lean) for probabilistic interpretations. All six results require a probability measure and m ≤ m₀. The general algebraic identities also hold for Mathlib's total conditional expectation operator, which can return zero for an invalid conditioning field. Those identities alone cannot certify a probabilistic interpretation. The event formulas test against m-measurable sets. In the independent increment formulas m represents past information and n the independent field. The API reads these fields from Lean expressions.
