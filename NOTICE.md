# Attribution and reuse

PDEControlLean contributions are released under the [Apache License 2.0](LICENSE). The same license text covers NoSlip v1.0.0. Upstream notices and terms remain applicable. Paper attribution does not imply software authorship.

[NoSlip v1.0.0](https://github.com/liuzhaobo-site/noslip-ns-lean/releases/tag/v1.0.0) supplies RangeFactor, ObservationFunctional, Duality and TestDual from NoSlip/A, and ofSub and ofBiSub from FlowBoundedLinear. See [source digests](sources.json) and [terms](LICENSE). Imports, visibility, documentation and namespaces changed. The linear selection proof constructs controls in the closure of the observation range.

## Analysis estimates and control duality

The four files under PDEControl/Estimates are unmodified copies from [Google DeepMind Formal Papers, PaperLib](https://github.com/google-deepmind/formal-papers/tree/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib), distributed under [Apache 2.0](PaperLib-LICENSE.txt). See [paperlib.json](paperlib.json) for original paths, Git blob identifiers, hashes and theorem names. Their original namespaces are retained. Only import paths in the consuming library change. Do not count these 133 theorems as original PDEControlLean results.

Terminal duality and the unreachable-space identity generalize the operator argument used in KdVFull.Spectrum.ObservationDuality in *Obstructions to local null controllability of the KdV equation at all critical lengths* by Yuesheng Zhuo and Zhaobo Liu. The terminal module uses Mathlib adjoints and the present library's control selection results. No KdV-specific equation, solution or spectral hypothesis is imported.

## Navier–Stokes and KdV sources

- Feizheng Huang, Zhaobo Liu and Yuesheng Zhuo, *Global controllability of the Navier–Stokes equations with no-slip walls*, [NoSlip v1.0.0](https://github.com/liuzhaobo-site/noslip-ns-lean/releases/tag/v1.0.0). [License](LICENSE).
- Yuesheng Zhuo and Zhaobo Liu, *Obstructions to local null controllability of the KdV equation at all critical lengths*, kdv-all-critical-lean v1.0.1, including its bundled KdV base. [License](KdV-LICENSE.txt).

All files under PDEControl/NS and PDEControl/KdV are adaptations. Changes include namespaces, module visibility, imports, comments, formatting, updated continuous map lemma names and a redundant tactic removal. [Module provenance](team-sources.json) records archive names and SHA-256 digests, original paths, namespaces and adapted source digests. Counts refer to exported declarations by source, including supporting lemmas. They do not measure mathematical novelty.

## Semigroups and traces

TimeDilationTrace exposes the scalar dilation used in a public type. TraceRank uses the current name for closedness of a finite-dimensional submodule. See [source hashes](team-sources.json).

[Semigroup](PDEControl/Duality/Semigroup.lean) generalizes the derivative and contraction arguments in `ShiftFamily.yosida_deriv` and `ShiftFamily.yosida_contraction` from `deps/kdv_base/KdV/Control/Yosida.lean` (KdV v1.0.1, source SHA-256 `3e2de6d568c5538373ca3e699bf7f5d64c9c13f71410ce3ec7393ba837004075`, [license](KdV-LICENSE.txt)). It replaces the concrete approximation by a bounded operator with explicit accretivity for the estimates. [QuadraticControl](PDEControl/Duality/QuadraticControl.lean) combines the library's linear selection with KdV quadratic existence. These two modules are library developments, counted separately from direct extractions.

## Generators and resolvents

The generator modules adapt NoSlip v1.0.0 and KdV v1.0.1 with namespace and formatting changes. See [team sources](team-sources.json), [NoSlip terms](LICENSE) and [KdV terms](KdV-LICENSE.txt).

[Generator](PDEControl/Duality/Generator.lean) generalizes the KdV inverse, shifts, Balakrishnan kernel, Yosida limit and generator proofs to real Hilbert spaces. Concrete spatial density and energy proofs are replaced by explicit operator hypotheses. [Duhamel](PDEControl/Duality/Duhamel.lean) adapts ForcedOrbit to the bounded inverse and causal continuously differentiable scalar inputs. [HUM](PDEControl/Duality/HUM.lean) adapts the NoSlip F21Resolvent coercivity argument to an unregularized observable Gramian and uses the library's terminal duality. [WeakOrbit](PDEControl/Duality/WeakOrbit.lean) develops the tested equation and uniqueness from the new abstract interface. [Source digests](evolution-sources.json) identify the original files used in these adaptations. These library developments are separate from direct module extractions.

## Evolution equations

The 47 modules in PDEControl/NS/Energy adapt the NoSlip v1.0.0 Leray estimates through D458. Namespaces and imports have changed. D249 unfolds squared distance by definitional equality to avoid generating a duplicate equation theorem. D451 and its users reuse the two equivalent D248 constant integral lemmas. The upstream files, original hashes and adapted hashes are in [team sources](team-sources.json). See the [NoSlip license](LICENSE).

[Bochner](PDEControl/Duality/Bochner.lean) generalizes the integrable action and variation of constants in LinearDuhamel. [InputMap](PDEControl/Duality/InputMap.lean) builds a bounded actuator endpoint on the resulting L¹ theory. [Admissible](PDEControl/Duality/Admissible.lean) develops the extension argument for dense control domains using Mathlib. [EnergySpace](PDEControl/Duality/EnergySpace.lean) abstracts the reconstruction and boundary constraints in the KdV energy pair and its almost everywhere characterization. See [adaptation sources](evolution-sources.json) and the [KdV license](KdV-LICENSE.txt). The 29 theorems in these four modules are counted separately from the 83 direct extractions.

## Spectral estimates

Six modules adapt the NoSlip v1.0.0 release under its [Apache license](LICENSE). WeightedPoleBounds, OseenParameters and CarlemanWeights use the existing time weights. WeightedSeries, HilbertCut and SpectralOperators give spectral cutoff estimates. Changes cover imports, public visibility, namespaces, comments, formatting and the current exponential lemma name. [Source hashes](team-sources.json) identify the original files and adaptations.

The time Carleman inequality, spectral reconstruction and decay estimates, Lebeau–Robbiano argument and explicit distributed input are library developments. They are counted separately from the 57 extracted theorems. The spectral argument uses the adapted projection identities and the existing minimum norm selection theorem. The [mathematical guide](docs/parabolic.md) specifies the assumptions needed for PDE applications.

## Heat operators

HeatConjugation and HeatModes adapt 28 theorems from NoSlip v1.0.0 under the [Apache license](LICENSE). Imports, visibility and namespaces changed. HeatConjugation includes the Euclidean Space abbreviation and axis definition from NoSlip/NS/Space.lean to avoid importing the entire fluid state space. See [module provenance](team-sources.json). The ten theorems in SpatialCarleman, IntervalSpectrum and LocalHeat are library developments.

## Moment methods and Fourier analysis

The [moment sources](moment-sources.json) identify the upstream revisions, source digests and local digests of eleven adapted supporting modules. They are included in the kernel and transitive axiom audits and excluded from the count of new PDEControlLean API theorems.

- [Google DeepMind Formal Papers](https://github.com/google-deepmind/formal-papers/tree/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib) supplies the heat exponential biorthogonal family, Paley–Wiener analysis and complex sinc estimates. Imports were redirected to the local copies. See the [Apache 2.0 license](PaperLib-LICENSE.txt).
- The [Google heat formalization](https://github.com/google-deepmind/formal-papers-2020/blob/de9e00702beb677229bd1134aabfdf49be910caf/arxiv/2008.02094/Papers/arxiv_2008_02094/HeatSemigroup.lean) uses [Apache 2.0 for code](PaperLib-LICENSE.txt). The underlying article by [Leiva, Zouhair, Entekhabi and Delgado](https://arxiv.org/abs/2008.02094) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Heat.lean retains the original credit, L² state, complete sine basis and control projection. The integrability lemma was adapted. SineHeat.lean uses their spectral representation and adapts the coefficient proof to a direct series construction in place of the upstream elliptic operator transport. The exact null-control argument is separate from the source paper's approximate controllability result.
- Copyright © 2026 The Tau Ceti contributors. [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8) supplies Fourier uniqueness, sine orthogonality, tests against continuous functions and complex analysis. Selected sections were extracted, local imports substituted, and a lemma on exponential factors included in Truncated.lean. See the [Apache 2.0 license](PaperLib-LICENSE.txt).
- Yu Wang's [Carleman formalization](https://github.com/MrGodfrey/LeanTransferDiscreteCarleman) appears in [external references](external-references.json) and [citations](CITATION.cff). No code from this project is included.

## Weak derivatives and compactness

The [team manifest](team-sources.json) records source archives, file digests, adapted digests and namespace changes. Spaces, TestOperator, Direction, WeakDerivative and the selected SobolevDomain declarations come from the KdV base library in the critical-length release. SobolevDomain uses source lines 1–16, 25–40 and 68–90. Three qualified names were flattened. UniformCompact and CompactEmbedding come from NoSlip/C. The KdV and NoSlip notices and licenses continue to apply to their respective files.

IntervalSobolev adapts the quadratic discriminant argument of KdV/Estimates/IntegralBounds to square integrable data. IntervalTrace uses Mathlib's bounded continuous function version of Arzelà–Ascoli. DualEvolution uses the interval weak derivative and Mathlib's Bochner integral evaluation theorem. These Mathlib results are imported from the pinned dependency.

## Domains and boundary traces

Modules under PDEControl/Domain come from Feizheng Huang, Zhaobo Liu and Yuesheng Zhuo's [NoSlip release](https://github.com/liuzhaobo-site/noslip-ns-lean/releases/tag/v1.0.0). See [LICENSE](LICENSE) and the [source manifest](domain-sources.json). Changes cover module visibility, import paths, a comment, deprecated Mathlib names and a definitional expansion in ClassicalSlice to avoid duplicate generated equations. Original declaration namespaces are preserved.

DomainTrace uses the NoSlip probes and the Sobolev inequality from the pinned Mathlib source Mathlib/Analysis/FunctionalSpaces/SobolevInequality. CylinderTrace builds on the existing KdV interval theory and Mathlib product integration.

## Stokes operators

The Stokes adaptations include revised imports and visibility and an explicit final `rfl` in the proof of `realize` in Coordinates for Lean 4.37.1. PDEControlLean supplies the connecting theorems in PDEControl/Duality/StokesEvolution.

## Interval estimates and trajectory comparison

[Source file hashes](extraction-sources.json) include six modules under PDEControl/Duality. CompactRows adapts selected NoSlip v1.0.0 proofs under [LICENSE](LICENSE). IntervalProfiles, EnergySlices and ComplexJets adapt the KdV base sources in the critical-length v1.0.1 archive under [KdV-LICENSE.txt](KdV-LICENSE.txt). Changes include imports, namespace and name changes, selecting independent declarations and using this library's weak derivative uniqueness theorem. ComplexJets isolates the component argument at the Sobolev graph level. The energy_slice_h1 theorem and StokesEhrling module connect these results to existing library definitions. The [domain manifest](domain-sources.json) also indexes 28 more NoSlip theorems without changing their sources.

TrajectoryComparison retains the three mathematical statements motivated by the Glass Euler project. The proofs were written anew using NoSlip D47 and difference quotients. No Euler source files are distributed.

## Tau Ceti analysis library

The Tau Ceti contributors, copyright 2026, supplied 588 modules from [TauCeti at 8da081f](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8), distributed under the [Apache License 2.0](TauCeti-LICENSE.txt). The [manifest](tauceti-sources.json) records original and bundled digests. Ten files carry notices identifying changes to comments. The Lean proof bodies and import paths remain unchanged. The upstream snapshot targets Lean 4.37.0. This package builds the selected files against its fixed Lean 4.37.1 and Mathlib revision.

Gelfand, VectorTests, LionsMagenes and AubinLions in PDEControl/Duality use the upstream pivot, vector derivative, evolution and compactness results with the existing PDEControlLean scalar tests, weak evolution and Stokes theory. Credit the Tau Ceti contributors for the underlying formalizations. The [external Sobolev references](external-sobolev.json) link to separate modules of the same revision. Their proof files are not bundled.

## Matrix surjectivity

[RankOpen](PDEControl/Duality/RankOpen.lean) adapts Feedback/RankOpen.lean from the 14 December 2026 NoSlip formalization by Feizheng Huang, Zhaobo Liu and Yuesheng Zhuo, *Global controllability of the Navier–Stokes equations with no-slip walls*. The source is licensed under [Apache 2.0](LICENSE). Changes cover the module header, public imports, namespace and documentation. The [source manifest](extraction-sources.json) records both digests.

## Time cutoffs, weighted traces and BV sampling

The time cutoff and weighted endpoint questions arise in Feizheng Huang, Zhaobo Liu, Peng Zhang and Yuesheng Zhuo, *Global controllability of the Navier–Stokes equations with a scalar control*, in particular the cutoff in Lemma 2.2 and the terminal tracking argument. TimeCutoff and WeightedEndpoint develop general versions for arbitrary switching windows and left traces. BVSampling and MidpointSampling address the approximation problem in the Glass Euler formalization (SampleStep and SampleLimit). These four modules use new proofs in PDEControlLean. The references identify mathematical motivation and do not grant a license to redistribute the source projects.

## Conditional moments

The motivating mathematical questions come from *A Counterexample to Single-Control Null Controllability of Stochastic Heat Equations*. They concern testing conditional duality on past events, one-step moments of independent increments, and recovery of cross terms from square moments. The corresponding mathematical references in the companion formalization are ConditionalDuality, ConditionalMoments, HeatConditionalCross and HeatHilbertCross.

ConditionalTests, IndependentMoments, ConditionalPolarization and Innovation contain new proofs written for PDEControlLean using Mathlib. No source files, proof bodies or stochastic integral packages from the companion project are distributed. The [manifest](extraction-sources.json) records module digests. See the [mathematical guide](docs/conditional.md) for the scope of each result.

## Weak equations and smooth controls

The six modules SmoothControls, WeakLaplacian, RodDirichlet, WeakTransport, Characteristic and TransportFlux in [the guide](docs/transport.md) contain new proofs for PDEControlLean. The following references identify mathematical questions and related formalizations.

- The interval gradient closure and variational characterization address the question in *A Counterexample to Single-Control Null Controllability of Stochastic Heat Equations* (HeatWeakSecondDerivative). Here the operator has the positive sign convention. RodDirichlet uses the existing heat rod graph.
- The weighted conservative transport identity is motivated by the formalization of Coron problem 7.1, ClosedLipschitzWeakTransport. The package treats compactly supported tests, including the integrability of each tested residual.
- The question of smooth input density arises in Yuesheng Zhuo and Zhaobo Liu, *Failure of small-time local null controllability for the KdV equation at critical lengths with L2 Neumann controls* (Control/Density). SmoothControls uses the existing PDEControlLean KdV spaces and the Mathlib fundamental lemma for test functions.

No additional companion source files or proof bodies are bundled. The existing KdV, heat and Mathlib attributions remain applicable. The [manifest](extraction-sources.json) records the new module digests.

## Sources for switching, conditional moments and weak equations

The [module register](provenance.json) identifies the reference files by SHA-256. The hashes identify the snapshots consulted. They do not establish permission to distribute a reference project.

- **Adaptation** — RankOpen retains NoSlip proof code under Apache-2.0, with the changes identified above and in the file header.
- **New proofs** — the fourteen other modules described in the three preceding sections address mathematical questions from the listed references. The reference hashes identify mathematical sources only.
- **Original interfaces** — ProbabilityMoments and TransportDensity build on the library modules listed in the register.
- **Verbatim copies** — none in these seventeen modules. Other dependencies retain their individual notices and manifests above.
