"""Generate the public reference and JSON Lines from a successful audit."""
import json
import re
from pathlib import Path

KEYWORDS = {
    "Gelfand": ["Gelfand triple", "pivot space", "dual embedding", "Stokes"],
    "VectorTests": ["vector weak derivative", "scalar tests", "Gelfand triple"],
    "LionsMagenes": ["Lions Magenes", "continuous representative", "energy identity", "Gelfand triple"],
    "AubinLions": ["Aubin Lions", "compact embedding", "strong convergence", "Bochner L2"],
    "StokesEvolution": ["Stokes heat semigroup", "Yosida", "generator", "Duhamel", "full state control"],
    "DomainTrace": ["multidimensional Sobolev", "Green identity", "boundary trace", "weak derivative"],
    "CylinderTrace": ["trace inequality", "cylinder", "boundary values", "Sobolev slices"],
    "IntervalSobolev": ["H1", "Sobolev space", "weak derivative", "absolute continuity"],
    "IntervalTrace": ["Sobolev trace", "compact embedding", "Arzela Ascoli", "H1"],
    "DualEvolution": ["weak evolution", "distributional derivative", "dual space", "Bochner integral"],

    "HeatTime": ["Dirichlet heat equation", "time derivative", "H-1", "dual space"],
    "HeatWeak": ["Dirichlet heat equation", "weak solution", "mild solution", "null controllability", "control cost"],
    "HeatCost": ["Dirichlet heat equation", "control cost", "moment method", "local control"],
    "HeatEnergy": ["Dirichlet heat equation", "energy estimate", "Tonelli"],
    "HeatSpace": ["Dirichlet heat equation", "Sobolev space", "H01", "weak derivative"],
    "HeatGraph": ["Dirichlet heat equation", "Fourier series", "Sobolev density"],
    "HeatScalar": ["Dirichlet heat equation", "absolute continuity", "dissipation"],
    "HeatModes": ["Dirichlet heat equation", "variation of constants", "Fourier modes"],
    "HeatBalance": ["Dirichlet heat equation", "variational formulation", "weak solution"],

    "InteriorHeat": ["internal null controllability", "Dirichlet heat equation", "moment method", "interior local control", "infinite dimensional", "Duhamel"],
    "HeatEigenfunctions": ["Dirichlet Laplacian", "heat eigenfunction", "boundary traces"],
    "SineHeat": ["heat semigroup", "Dirichlet", "sine series", "strong continuity"],
    "LocalMass": ["sine mass", "uniform visibility", "subinterval"],
    "MomentMethod": ["moment method", "biorthogonal family", "L2 synthesis"],
    "HeatMoments": ["Fattorini Russell", "biorthogonal heat exponentials", "time rescaling", "PaperLib"],
    "SpatialCarleman": ["spatial Carleman", "weighted Laplacian", "clamped boundary"],
    "IntervalSpectrum": ["Dirichlet spectrum", "sine orthogonality", "unique continuation"],
    "LocalHeat": ["interval spectral inequality", "local heat null control", "Galerkin", "Dirichlet"],
    "Carleman": ["Carleman estimate", "time weight", "heat equation", "parabolic"],
    "SpectralObservation": ["spectral inequality", "low frequency observation", "Hilbert basis"],
    "LebeauRobbiano": ["Lebeau Robbiano iteration", "heat equation", "parabolic null controllability", "observability"],
    "DistributedControl": ["distributed control", "identity actuator", "null controllability", "parabolic"],
    "Bochner": ["Bochner integral", "Duhamel formula", "inhomogeneous evolution", "mild solution"],
    "InputMap": ["admissible control operator", "L1 input", "terminal map", "Bochner integral"],
    "Admissible": ["admissibility", "control operator", "dense core", "extrapolation space"],
    "EnergySpace": ["energy space", "weak solution", "L2", "boundary trace"],
    "Generator": ["unbounded generator", "Yosida approximation", "contraction semigroup", "resolvent"],
    "Duhamel": ["Duhamel formula", "forced orbit", "mild solution", "convolution"],
    "WeakOrbit": ["weak solution", "adjoint test", "evolution equation"],
    "HUM": ["Hilbert uniqueness method", "controllability Gramian", "exact observability", "minimum norm control"],
    "Semigroup": ["contraction semigroup", "bounded generator", "accretive operator", "energy estimate"],
    "QuadraticControl": ["observability", "nonlinear controllability", "quadratic perturbation", "exact reachability"],
    "Terminal": ["terminal map", "adjoint", "reachability", "controllability", "observation"],
    "SingularGronwall": ["singular Gronwall", "Volterra", "singular kernel", "Picard iteration"],
    "ParametricContraction": ["parametric contraction", "fixed point", "uniform radius"],
    "GaussianMoment": ["Gaussian moments", "Gaussian tail", "exponential decay"],
    "PeriodicMollifier": ["periodic mollifier", "convolution", "periodic smoothing"],
    "RangeFactor": ["kernel inclusion", "operator factorization", "observability inequality"],
    "ObservationFunctional": ["observation functional", "Hahn-Banach extension", "control cost"],
    "Duality": ["observability inequality", "null controllability", "PDE control", "HUM", "Hilbert uniqueness method",
                "control cost", "duality", "Riesz representation"],
    "Selection": ["bounded linear selection", "observation range", "linear controller"],
    "TestDual": ["dual norm", "closure of range", "test functional"],
}


def scoped_type(name, signature, scopes):
    if scopes.splitlines().count("INSPECTED|" + name) != 1:
        raise ValueError("Missing or duplicate scope inspection for " + name)
    fields = [line.split("|")[2:] for line in scopes.splitlines()
              if line.startswith("SCOPE|" + name + "|")]
    def annotate(match):
        if not fields:
            raise ValueError("Missing measurable space for " + name)
        predicate, field = fields.pop(0)
        if predicate != match[0] or field not in ("m", "n"):
            raise ValueError("Unexpected measurable space in " + name)
        return predicate.split(".")[-1] + "[" + field + "]"
    result = re.sub(r"\b(?:MeasureTheory\.(?:AE)?StronglyMeasurable|MeasurableSet)\b", annotate, signature)
    if fields:
        raise ValueError("Unmatched scope data for " + name)
    return result


def render(names, log, qa, scopes, write=False):
    checks = {}
    for line in qa.splitlines():
        if line.startswith("CHECK|"):
            _, module, _, name, axioms = line.split("|")
            checks[name] = (module, re.findall(r"[\w.]+", axioms))
    team = json.loads(Path('team-sources.json').read_text())
    extracted = json.loads(Path('extraction-sources.json').read_text())
    team.update(extracted)
    domain = json.loads(Path('domain-sources.json').read_text())
    for mod, rec in domain['modules'].items():
        if rec.get('summaries'):
            team[mod] = dict(rec,archive=domain['archive'])
    starts = {m[1]:m.start() for m in re.finditer(r"(?m)^@?([\w.']+) :", log)}
    evolution = json.loads(Path("evolution-sources.json").read_text())
    def attribution(module, short, info):
        unit = module.split(".")[-1]
        if unit in ("RangeFactor","ObservationFunctional","Duality","TestDual","Selection") and short != "linear_observation":
            return "noslip-ns-lean-v1.0.0.zip", ["NoSlip/A/"+("FlowBoundedLinear" if unit=="Selection" else unit)+".lean"]
        if short == "energy_slice_h1":
            return "PDEControlLean", ["EnergySlices"]
        if info:
            return info["archive"], list(info.get("source_files",[])) or ([info["source"]] if "source" in info else [])
        if ".Estimates." in module:
            return "Google DeepMind PaperLib", [unit]
        if unit == "HeatModes":
            return "PDEControlLean", ["PDEControl.Duality.HeatSpace", "PDEControl.Duality.HeatScalar"]
        if unit == "SineHeat":
            return "Google DeepMind formal-papers-2020 / PDEControlLean", ["Papers.arxiv_2008_02094.HeatSemigroup"]
        if unit == "Semigroup":
            return "KdV / PDEControlLean", ["deps/kdv_base/KdV/Control/Yosida.lean"]
        refs = [k for k,v in evolution.items() if v["adaptation"]==module]
        if refs:
            return "PDEControlLean / "+", ".join(sorted({evolution[k]["archive"] for k in refs})), refs
        if unit in ("Gelfand","VectorTests","AubinLions","LionsMagenes"):
            return "PDEControlLean", re.findall(r"^public import (TauCeti\S+)",source,re.M)
        return "PDEControlLean", []
    records = []
    for name, kind in sorted(names.items()):
        module, axioms = checks[name]
        path = Path(module.replace(".", "/") + ".lean")
        source = path.read_text()
        short = name.split(".")[-1]
        if module in extracted:
            if name != 'PDEControl.Duality.' + short:
                raise ValueError("Unexpected extraction namespace "+name)
        if module in domain['modules']:
            keys = [k for k in team[module]['summaries'] if
                    team[module].get('namespaces',{}).get(k,team[module]['namespace'])+'.'+k == name]
            if len(keys)!=1:
                raise ValueError("Ambiguous domain source "+name)
            short = keys[0]
        decl = re.search(r'(?m)^(?:noncomputable )?(?:theorem|lemma|def|abbrev|structure) '+re.escape(name.removeprefix("PDEControl.Duality.") if module.startswith("PDEControl.Duality.") else short)+r'(?=\s)',source)
        if not decl:
            raise ValueError('Missing declaration '+name)
        doc = source[:decl.start()].rsplit('/--',1)[-1].split('-/',1)
        info = team.get(module)
        if info:
            summary = info['summaries'][short]
        elif len(doc)!=2 or len(doc[1])>80:
            raise ValueError('Missing docstring '+name)
        else:
            summary = ' '.join(doc[0].split())
        line = source.count('\n',0,decl.start())+1
        match = re.search(r'(?m)^@?'+re.escape(name)+r' :([\s\S]*?)\n(?:@\[[^\n]+\] )?'+kind+' '+re.escape(name)+r'(?=\.|\s)',log[starts[name]:starts[name]+6000])
        if not match:
            raise ValueError("Missing Lean type for "+name)
        signature = match[1]
        if module.split(".")[-1] in ("ConditionalTests", "IndependentMoments",
                                    "ConditionalPolarization", "Innovation", "ProbabilityMoments"):
            signature = scoped_type(name, signature, scopes)
        if len(signature) > 5000 or "depends on axioms" in signature or "…" in signature:
            raise ValueError("Inspect type extraction for " + name)
        scope = module.split(".")[-1]
        tags = info["keywords"] if info else KEYWORDS[scope] if short not in ("ofSub","ofBiSub") else ["bounded linear map", "additive map"]
        if short=="ofBiSub":
            tags=["bounded bilinear map", "nonlinear perturbation"]
        if scope=="Terminal":
            tags=tags+["control operator"]
            if short.startswith(("exact_", "approximate_")):
                tags+=[short.split("_")[0]+" controllability"]
            if "null_control" in short:
                tags+=["null controllability","control cost"]
            if "minimal" in short or "pythagoras" in short:
                tags+=["minimum norm control","least norm control","HUM"]
        origin, refs = attribution(module, short, info)
        records.append(dict(name=name, kind=kind, module=module, summary=summary,
                            keywords=tags, lean_type="@"+name+" :"+signature,
                            source=f"{path}#L{line}", axioms=axioms, lean_version="4.37.1",
                            import_command="import PDEControl", check_command="#check @"+name,
                            verification="kernel replay and transitive axiom check",
                            scope="See lean_type for the full assumptions. No equation-specific estimate is implicit.",
                            origin=origin, source_context=refs, license_notice="NOTICE.md",
                            minimal_import="import "+module))
    lines = ["# Lean API", "", "Generated from Lean output. Lean may hide implicit arguments. Conditional moment predicates show their information fields.",
             "", "[Mathematical guide](docs/duality.md) · [Checked examples](checks/Example.lean)", ""]
    for r in records:
        lines.extend(["## "+(r["name"] if r["module"] in team else r["name"].split(".")[-1]), "", r["summary"], "",
                      f'[{r["module"]}]({r["source"]}) · {r["kind"]}', "",
                      "```lean", r["lean_type"], "```", ""])
    index = "".join(json.dumps(r, ensure_ascii=False)+"\n" for r in records)
    for file, data in [("theorem-index.jsonl", index), ("API.md", "\n".join(lines))]:
        if write:
            Path(file).write_text(data)
        elif not Path(file).is_file() or Path(file).read_text() != data:
            raise SystemExit(f"Stale {file}. Run python3 audit.py --generate and review the diff.")
