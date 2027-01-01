# PDEControlLean

[Weak equations and smooth controls](docs/transport.md) covers the interval Dirichlet Laplacian, conservative transport, characteristic measures and smooth control density.

PDEControlLean connects observability estimates to control constructions in Lean 4. Its 1,353 public declarations include 1,120 theorems, 228 definitions and 5 structures.

## Mathematical scope

- **Control duality.** Construct individual controls, bounded linear selections and minimum norm controls. The abstract results expose the observation and evolution hypotheses.
- **Heat equation.** For the Dirichlet problem on (0, π), use any nonempty open interior region and any positive final time. The library gives null control for square integrable initial data, a weak formulation and a cost bound uniform in the datum. The constant can depend on the time and region.
- **Analysis.** Search for moment methods, semigroups, Stokes operators, energy estimates, Sobolev spaces, Gelfand triples, Lions–Magenes and Aubin–Lions results. General domain references marked external are separate from the checked library.

## Getting started

Use Lean 4.37.1 and the included Lake manifest. For a first example, import PDEControl.Duality.HeatWeak and run `#check PDEControl.Duality.interior_heat_weak_cost`. The README explains how to depend on the library from another Lake project.

Run `python3 search.py "热方程零能控性" --json -n 3` or ask a question in English. The local search includes a bilingual guide to 43 mathematical questions. Read the full type before applying a result.

## Citation and license

PDEControlLean contributors. *PDEControlLean: Observability and Control Duality in Lean 4*. Cite the underlying mathematics separately. See CITATION.cff, LICENSE and NOTICE.md for citation and third-party terms.
