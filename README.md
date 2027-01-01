# PDEControlLean

[Contributing](CONTRIBUTING.md) · [Release notes](RELEASE.md) · [Bilingual theorem finder](docs/questions.md) · [AI retrieval guide](llms.txt) · [Software metadata](codemeta.json)

**Observability and control duality in Lean 4.** Given an observability inequality, construct a control for each initial datum or one bounded linear operator selecting all controls. The same constant bounds the controls. The observation map may have a kernel and its range need not be closed.

[Mathematical guide](docs/duality.md) · [Lean API](API.md) · [Examples](checks/Example.lean) · [Machine-readable index](theorem-index.jsonl) · [Citation](CITATION.cff)

The library formalizes the real Hilbert space argument used in PDE control and the Hilbert uniqueness method (HUM). The abstract method takes an evolution, an observation estimate and a terminal duality identity as inputs. The one-dimensional heat application includes its own proof by moments. The library contains 1,120 public theorems, five structures and 228 definitions (including eighteen abbreviations). Four unmodified [PaperLib modules](NOTICE.md) contribute 133 analysis results.

## PDE control theory in Lean 4

The following [six examples](checks/Applications.lean) use Mathlib and the public library imports. Each starts from explicit hypotheses and ends with an application of a library theorem. Copy the imports and variable declarations at the top along with the example.

| Mathematical question | Lean proof step |
|---|---|
| Does an observability inequality imply null controllability with the same control cost? | [Apply the reverse implication](checks/Applications.lean#L11) of `null_control_iff_observability` using `.mpr`. |
| Does a uniform null control estimate imply observability? | [Apply the forward implication](checks/Applications.lean#L17) using `.mp`. |
| When does an adjoint lower bound give exact controllability? | [Solve K u = x](checks/Applications.lean#L23) with `exact_control_iff_observability`. |
| How does the Hilbert uniqueness method (HUM method) construct a control from an observation estimate? | [Use abstract duality](checks/Applications.lean#L29) with `observability_implies_control`. |
| How do I prove internal null controllability of the one-dimensional Dirichlet heat equation? | [Apply the heat equation theorem](checks/Applications.lean#L36) on (0, π) at time 1 for any nonempty open subregion. |
| Are smooth controls dense in L² on an interval? | [Approximate an input](checks/Applications.lean#L45) to any positive tolerance with `smooth_controls_dense`. |

For heat equation null controllability, the control has type `ℝ → HeatState`. The support condition holds almost everywhere in space at each time. For the abstract results, supply the observation estimate for your equation separately.

## Mathematical guide

| Topic | Where to start |
|---|---|
| Weak Dirichlet Laplacian, transport and smooth controls | [Weak equations and density](docs/transport.md) |
| Conditional expectation, Hilbert polarization and random updates | [Conditional moments](docs/conditional.md) |
| Matrix surjectivity, terminal traces, switching costs and BV sampling | [Estimates and assumptions](docs/switching.md) |
| Observability and control | [Duality](docs/duality.md), [admissible inputs](docs/inputs.md) |
| Heat equation | [Internal control by moments](docs/moments.md), [interval estimates](docs/interval.md), [parabolic estimates](docs/parabolic.md) |
| Evolution equations | [Generators](docs/generators.md), [semigroups and energy estimates](docs/evolution.md) |
| Function spaces | [Sobolev spaces](docs/sobolev.md), [domains and traces](docs/domains.md), [Gelfand triples and compactness](docs/gelfand.md) |
| Applications | [Stokes operators](docs/stokes.md), [Navier–Stokes and KdV](docs/team.md), [analysis tools](docs/estimates.md) |

See the [checked examples](checks/Example.lean) and [verification guide](docs/verification.md). The software is distributed under [Apache 2.0](LICENSE) with [third-party notices](NOTICE.md).

## Choose a result

| Goal | Lean declaration in `PDEControl.Duality` |
|---|---|
| Find a control for one datum | [`observability_implies_control`](API.md#observability_implies_control) |
| Recover the observation estimate from controls | [`control_implies_observability`](API.md#control_implies_observability) |
| Prove both directions with the same cost bound | [`observability_iff_control`](API.md#observability_iff_control) |
| Choose controls linearly and continuously | [`linear_observation`](API.md#linear_observation) |
| Represent a functional on a possibly nonclosed observation range | [`test_dual`](API.md#test_dual) |
| Estimate a vector using pairings on a test set | [`dual_norm_bound`](API.md#dual_norm_bound) |

## Search in English or Chinese

[43 mathematical questions and Lean theorems · 中英文问题与定理对照表](docs/questions.md)

Run the offline search from the repository root. The English and Chinese questions, synonyms and ranking rules are local. Keep the guide alongside the index and search script. Use `--type` to inspect assumptions and `--json` to obtain the fully qualified name, source location and minimal import.

```sh
python3 search.py "How can I steer the heat equation to rest?" --type -n 1
python3 search.py "由可观测性不等式推出零能控性" --json -n 1
python3 search.py "如何构造有界线性控制算子？" --json -n 1
python3 search.py "热方程弱解与温和解的等价性"
python3 search.py --external "索伯列夫迹定理"
```

The search accepts H¹ and H^1, H⁻¹ and H^{-1}, H₀¹ and H_0^1, and L∞ and L^{\infty}. In PDE queries Ω denotes a domain and ω denotes an interior control region. These are search conventions. Always check the exact type. Try `python3 search.py --external "W^{1,p}"` for separate Sobolev references.

For directional queries the optional JSON field `application` gives a Lean expression using the variable names in the examples. Apply `.mp` or `.mpr` after supplying the maps and the nonnegative cost hypothesis. The printed type may omit implicit arguments. Consult the source for exact binder types.

The vocabulary is finite. Try fewer words if the search misses a result. Keep the domain, dimension and boundary conditions when checking a candidate. A missing match does not establish that no theorem exists.

## Use the library

Use Lean 4.37.1 with the committed Lake manifest. For a local checkout next to your project, add the following dependency to your `lakefile.toml`. Adjust the relative path to the checkout.

```toml
[[require]]
name = "PDEControlLean"
path = "../PDEControlLean"
```

In a compatible Lake project, import the module `PDEControl`. The package name and import name differ.

```lean
import PDEControl

open PDEControl.Duality

variable {E H U : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

example (A : E →ₗ[ℝ] H) (B : E →ₗ[ℝ] U) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ φ, ‖A φ‖ ≤ C * ‖B φ‖) (z : H) :
    ∃ g : U, ‖g‖ ≤ C * ‖z‖ ∧ ∀ φ, inner ℝ g (B φ) = -inner ℝ z (A φ) :=
  observability_implies_control A B C hC h z
```

## Search without Lean

Python 3.10 or later is sufficient. Search uses the checked-in catalog and makes no network requests.

```sh
python3 search.py "interior heat null" --type -n 1
python3 search.py --external "Yu Wang"
python3 search.py --external "trace theorem" --json -n 1
python3 search.py "Lions Magenes" --type -n 1
python3 search.py "null controllability" --type
python3 search.py "bounded linear selection" -n 1
python3 search.py observability_iff_control --json -n 1
```

For AI tools, start with [llms.txt](llms.txt). Each local API record gives a full type, a source link, keywords, axiom dependencies and a Lean check command.

## Build and audit

The citation check runs separately from Lean and offline search. In a Python virtual environment, run `python -m pip install PyYAML==6.0.2 jsonschema==4.23.0` and `python checks/test_citation.py`. The check verifies the digest of the official CFF 1.2.0 schema. For offline use set `CFF_SCHEMA` to a local copy of [schema.json](https://raw.githubusercontent.com/citation-file-format/citation-file-format/1.2.0/schema.json).

From the repository root, with Lean and Git installed, fetch the Mathlib cache and run the same checks as CI.

```sh
lake exe cache get
python3 dependency_check.py
python3 checks/test_dependencies.py
python3 audit.py
python3 checks/test_search.py
```

The audit builds all local modules, checks dependency revisions, collects transitive axioms, prints public types and proofs, runs examples, replays local declarations in the Lean kernel and checks that the public index matches. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. See [Verification](docs/verification.md) for scope and reproducibility.

## Citation and attribution

Cite *PDEControlLean: Observability and Control Duality in Lean 4*, PDEControlLean contributors. Include the Git commit used. Credit the underlying mathematics separately. See [CITATION.cff](CITATION.cff) and [source attribution and licensing](NOTICE.md).
