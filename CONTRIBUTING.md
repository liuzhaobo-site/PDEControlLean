# Contributing to PDEControlLean

Start with a mathematical question or a small example. For a new theorem, search the [catalog](theorem-index.jsonl) and [bilingual guide](docs/questions.md) first. For a correction, give the declaration name, an example that exposes the issue and the expected statement.

## Prepare a change

1. Use the pinned Lean toolchain and Lake manifest. Run `lake exe cache get` in a fresh checkout. Keep dependency revisions fixed.
2. State the spaces, quantifiers, domain, boundary conditions and dependence of constants explicitly. Identify any hypotheses supplied by the caller. Include a minimal example in [checks/Example.lean](checks/Example.lean).
3. Give a proof checked by Lean. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Keep incomplete arguments out of audited modules.
4. Document the source, license, attribution and changes for adapted code. Preserve copyright notices. Include only material you may distribute under the applicable terms. See [NOTICE.md](NOTICE.md).
5. Follow the [catalog maintenance guide](docs/verification.md). For an API change, review the inventory and regenerate the catalog with `python3 audit.py --generate`. Inspect the generated diff and add a retrieval example. Keep external references separate from checked declarations.

## Check a contribution

Run the dependency check and the relevant tests during development.

```sh
python3 dependency_check.py
python3 checks/test_dependencies.py
python3 checks/test_search.py
```

For mathematical changes run `python3 audit.py` before submission. CI also performs the full audit. Report the commands you actually ran, any outstanding limitations and any changes to mathematical assumptions. Do not commit build caches, logs, private paths or credentials.

## Pull requests

Keep one mathematical or tooling change per pull request. Explain what users can now prove or find, link supporting sources and list changes to public names or types. For search changes include both a query that should match and a closely related query that should not.
