"""Audit the standalone package. Never run a paper build."""
import datetime, hashlib, json, re, subprocess, sys
from pathlib import Path
from os import chdir
from catalog import render
from dependency_check import check_dependencies

chdir(Path(__file__).resolve().parent)
run = Path('reports') / datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
run.mkdir(parents=True)
print(run, flush=True)

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def command(label, *args):
    path = run / (label+'.log')
    with path.open('w') as f:
        rc = subprocess.call(args, stdout=f, stderr=subprocess.STDOUT)
    (run/(label+'.json')).write_text(json.dumps({'argv':args,'exit':rc}))
    log = path.read_text()
    require(rc == 0, label+' failed\n'+log[-1200:])
    return log

def hashes():
    paths = [Path(x) for x in ('LICENSE','dependency_check.py','NOTICE.md','lean-toolchain','lakefile.toml','lake-manifest.json','PDEControl.lean','audit.py','catalog.py','sources.json','paperlib.json','moment-sources.json','team-sources.json','domain-sources.json','extraction-sources.json','provenance.json','evolution-sources.json','KdV-LICENSE.txt','PaperLib-LICENSE.txt','TauCeti-LICENSE.txt','tauceti-sources.json')]
    for folder in ['PDEControl','checks','TauCeti']:
        paths.extend(sorted(Path(folder).rglob('*.lean')))
    return {str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}

require(sys.argv[1:] in ([], ['--generate']), 'usage: python3 audit.py [--generate]')
before = hashes()
(run/'inputs.json').write_text(json.dumps(before,indent=2))
require('version 4.37.1,' in command('version','lean','--version'),'Wrong Lean version')
modules = {}
names = {}
upstream = json.loads(Path('paperlib.json').read_text())
team = json.loads(Path('team-sources.json').read_text())
vendor = json.loads(Path('moment-sources.json').read_text())
domain = json.loads(Path('domain-sources.json').read_text())['modules']
by_module = {m.split('.')[-1]: rec for m, rec in upstream.items()}
tau = json.loads(Path('tauceti-sources.json').read_text())['modules']
for file in before:
    if not file.endswith('.lean') or file.startswith('checks/'):
        continue
    src = Path(file).read_text()
    require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|sorryAx)\b',src),file)
    mod = file[:-5].replace('/','.')
    modules[mod] = file
    if mod.startswith('TauCeti.'):
        require(mod in tau and before[file] == tau[mod]['adapted_sha256'], 'Review TauCeti module '+file)
        continue
    if mod.startswith('PDEControl.Vendor.'):
        require(mod in vendor and before[file] == vendor[mod]['adapted_sha256'], 'Review imported source '+file)
        continue
    if mod.startswith('PDEControl.Domain.'):
        require(mod in domain and before[file]==domain[mod]['adapted_sha256'],'Changed domain module '+mod)
        for short in domain[mod].get('summaries',{}):
            decl = re.search(r'^(?:noncomputable )?(theorem|def|structure|abbrev) '+re.escape(short)+r'\s',src,re.M)
            name = domain[mod].get('namespaces',{}).get(short,domain[mod]['namespace'])+'.'+short
            require(decl and name not in names,'Missing or duplicate '+name)
            names[name] = 'def' if decl[1]=='abbrev' else decl[1]
        continue
    rec = by_module.get(Path(file).stem)
    prefix = team[mod]['namespace'] if mod in team else 'PDEControl.Duality'
    if rec:
        require(before[file] == rec['sha256'], 'Changed upstream source '+file)
        prefix = rec['names'][0].split('.')[0]
    if mod in team:
        require(before[file] == team[mod]['adapted_sha256'], 'Review adaptation '+file)
    found = set()
    for kind, short in re.findall(r'^(?:noncomputable )?(theorem|lemma|def|abbrev|structure) (\S+)',src,re.M):
        name = prefix+'.'+short
        require(name not in names,'Duplicate '+name)
        names[name] = 'structure' if kind=='structure' else 'def' if kind in ('def','abbrev') else 'theorem'
        if names[name]=='theorem':
            found.add(name)
    if rec:
        require(found==set(rec['names']),'Upstream API mismatch '+file)
require(len(tau)==588 and tau.keys()=={m for m in modules if m.startswith('TauCeti.')},'TauCeti coverage')
require(domain.keys()=={m for m in modules if m.startswith('PDEControl.Domain.')},'Domain module mismatch')
require(team.keys() == {m for m in modules if m.startswith(('PDEControl.NS.', 'PDEControl.KdV.'))}, 'Team module mismatch')
require(vendor.keys() == {m for m in modules if m.startswith('PDEControl.Vendor.')}, 'Vendor inventory mismatch')
extractions = json.loads(Path('extraction-sources.json').read_text())
provenance = json.loads(Path("provenance.json").read_text())
require(len(provenance) == 17, "Unexpected provenance inventory")
for unit in ("RankOpen", "TimeCutoff", "WeightedEndpoint", "BVSampling", "MidpointSampling",
             "ConditionalTests", "IndependentMoments", "ConditionalPolarization", "Innovation",
             "SmoothControls", "WeakLaplacian", "RodDirichlet", "WeakTransport", "Characteristic", "TransportFlux", "TransportDensity", "ProbabilityMoments"):
    require("PDEControl.Duality." + unit in extractions, "Missing provenance for " + unit)
    mod = "PDEControl.Duality." + unit
    row = provenance[mod]
    category = ("adaptation" if unit == "RankOpen" else
                "original-interface" if unit in ("TransportDensity", "ProbabilityMoments") else "new-proof")
    refs = row["reference_sha256"]
    require(row["category"] == category and row["reference"] and refs and
            all(re.fullmatch("[0-9a-f]{64}", h) for h in refs.values()) and
            row["distributed_sha256"] == before[modules[mod]], "Invalid provenance for " + unit)
    if category == "original-interface":
        require(all(before[f] == h for f,h in refs.items()), "Changed interface source " + unit)
    if category == "adaptation":
        require(refs == extractions[mod]["source_files"] and
                Path(modules[mod]).read_text().startswith("/- Modified by PDEControlLean from NoSlip"),
                "Review NoSlip modification notice")
for mod, entry in extractions.items():
    require(mod in modules and before[modules[mod]] == entry['adapted_sha256'], 'Review extraction '+mod)
require(len(names)==1353 and list(names.values()).count('theorem')==1120,'Review changed API inventory')
for example in ('Example', 'Applications'):
    require(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|sorryAx)\b',Path(f'checks/{example}.lean').read_text()),'Invalid example '+example)
check_dependencies(command, 'before')
command('build','lake','build','PDEControl')
check_dependencies(command, 'built')
lean = ['lake','env','lean']
api = run/'API.lean'
api.write_text('import PDEControl\nset_option maxRecDepth 8192\nset_option pp.proofs true\nset_option pp.fullNames true\n'+
               ''.join(f'#check @{n}\n#print {n}\n#print axioms {n}\n' for n in names))
imports = ['Fourier.exists_biorthogonal_heatExponential','Fourier.exists_biorthogonal_heatExponentialLp',
           'Papers.arxiv_2008_02094.sineBasis_ae_eq','Papers.arxiv_2008_02094.controlOp_ae_eq',
           'Papers.arxiv_2008_02094.controlOp_adjoint','Papers.arxiv_2008_02094.controlOp_sineBasis_ne_zero']
imports += ['ContinuousLinearMap.gelfandDual','ContinuousLinearMap.gelfandDual_injective',
            'TauCeti.hasWeakLineDerivOn_iff_testFunction',
            'IsCompactOperator.exists_subseq_tendsto_eLpNorm_of_hasWeakLineDerivOn']
imports += ['TauCeti.HasWeakLineDerivOn.'+n+'_of_gelfandDual' for n in
            ('exists_continuousOn_ae_eq','norm_sq_sub_norm_sq_eq','inner_sub_inner_eq_integral','norm_sq_le')]
with api.open('a') as out:
    for n in imports:
        out.write(f'#check @{n}\n#print {n}\n#print axioms {n}\n')
qa = command('QA',*lean,'checks/QA.lean')
require('skipped_by_replay=0' in qa and 'PASS modules=' in qa,'Incomplete QA')
checked = {s.split('|')[3] for s in qa.splitlines() if s.startswith('CHECK|')}
require(names.keys()<=checked, str(names.keys()-checked))
types = command('types',*lean,str(api))
for n in [*names,*imports]:
    require("'"+n+"' depends on axioms:" in types or "'"+n+"' does not depend on any axioms" in types,'Missing axiom output '+n)
command('example',*lean,'checks/Example.lean')
command('applications',*lean,'checks/Applications.lean')
kernel = command('kernel',*lean,'checks/Kernel.lean')
require('PASS Lean kernel replay PDEControl' in kernel and 'skipped=0 ' in kernel,'Incomplete replay')
def inventory(log):
    return dict(re.findall(r'^MODULE\|([^|]+)\|(\d+)$',log,re.M))
require(inventory(qa)==inventory(kernel) and inventory(qa).keys()==modules.keys(),'Module coverage mismatch')
check_dependencies(command, 'after')
require(before==hashes(),'Inputs changed')
# Match every occurrence by module and name. Only pinned, generated theorem
# collisions are permitted. Each additional proof gets its own kernel replay.
from collections import Counter, defaultdict
occurrences = defaultdict(list)
per_module = Counter()
for line in qa.splitlines():
    if not line.startswith('CHECK|'):
        continue
    _, mod, kind, name, _ = line.split('|')
    occurrences[name].append((mod, kind))
    per_module[mod] += 1
require(all(per_module[m] == int(k) for m,k in inventory(qa).items()), 'Incomplete module coverage')
repeated = {n:rows for n,rows in occurrences.items() if len(rows)>1}
allowed = json.loads(Path('tauceti-sources.json').read_text())['generated_theorems']
require(repeated.keys()==allowed.keys(), 'Generated theorem inventory changed')
aliases = [(m,n) for m,n in re.findall(r'^LOCAL_DUPLICATE[|]([^|]+)[|](.+)$',kernel,re.M)]
require(len(aliases)==len(set(aliases)) and all(n in repeated for m,n in aliases), 'Invalid alias')
for n, rows in repeated.items():
    owners = {m for m,k in rows}
    require(n.endswith(('.eq_1','.congr_simp')) and sorted(owners)==allowed[n]
            and len(owners)==len(rows) and all(k=='thm' and m in tau for m,k in rows),
            'Unapproved duplicate '+n)
    replayed = {m for m,name in aliases if name==n}
    require(replayed<=owners and len(owners-replayed)==1,'Missing duplicate replay '+n)
total = sum(map(int,inventory(qa).values()))
require(len(checked)+len(aliases)==total and f'constants={total} skipped=0 ' in kernel,
        'Incomplete declaration coverage')
scopes = command('scopes',*lean,'checks/Scopes.lean')
render(names,types,qa,scopes,write='--generate' in sys.argv)
result = dict(files=before,modules=inventory(qa),declarations=total,unique_names=len(checked),aliases=len(aliases),api=names,
              logs={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in run.glob('*.log')})
(run/'pass.json').write_text(json.dumps(result,indent=2)+'\n')
print(qa.strip().splitlines()[-1], kernel.strip().splitlines()[-1],len(names),'API declarations')
