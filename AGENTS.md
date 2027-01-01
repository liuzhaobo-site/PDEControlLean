# Finding and using PDEControlLean results

Start with [43 bilingual questions](docs/questions.md) or run an offline search from the repository root.

```sh
python3 search.py "bounded linear control selection" --json -n 3
python3 search.py "一维热方程内部局部零能控性" --json -n 3
```

Read each JSON line independently. Compare lean_type with the target, including spaces, quantifiers, geometry, regularity, cost dependence and time. Inspect source and use minimal_import and check_command in the consuming Lean project. A missing match can reflect vocabulary. Retry with short terms while checking all restrictions manually.

The local catalog is [theorem-index.jsonl](theorem-index.jsonl). External results returned by --external are pointers only. Preserve attribution from origin, source_context and [NOTICE.md](NOTICE.md). Cite the exact declaration and software version from [CITATION.cff](CITATION.cff). See [verification](docs/verification.md) for the audit procedure.

Read [compiled applications](checks/Applications.lean) for the direction of duality, control cost, heat control type and smooth approximation. Try `python3 search.py "derive null controllability from observability" --json`. The optional `application` uses example variables. Check the source before copying a pretty-printed type.
