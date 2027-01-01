"""Repository tests using only Python's standard library."""
import json
import re
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from search import INDEX, search, external_search


class TestPublicInterface(unittest.TestCase):
    def test_switching_and_sampling(self):
        for query, target in [
            ("光滑时间截断", "timeCutoff_smooth"),
            ("光滑时间截断的切换代价是多少？", "timeCutoff_cost"),
            ("switching cost", "timeCutoff_cost"),
            ("加权终端迹", "terminal_zero_of_weighted_memLp"),
            ("matrix surjectivity open", "isOpen_surjective_mulVec"),
            ("有界变差函数中点采样", "bv_midpoint_L1"),
        ]:
            with self.subTest(query=query):
                self.assertEqual(search(query)[0]["name"], "PDEControl.Duality." + target)

    def test_conditional_moments(self):
        for query, name in [
            ("条件期望", "conditional_mean_iff_events"),
            ("条件二阶矩", "independent_gain_second"),
            ("条件正交", "conditional_pythagoras_iff"),
            ("Hilbert space conditional polarization", "conditional_polarization"),
            ("conditional adjoint", "conditional_adjoint"),
            ("独立噪声 随机更新", "independent_update_energy"),
        ]:
            self.assertEqual(search(query)[0]["name"], "PDEControl.Duality." + name)

    def test_weak_equations(self):
        for query, name in [
            ("弱Laplace算子", "weak_laplacian_iff_second_derivative"),
            ("weak Laplacian second derivative", "weak_laplacian_iff_second_derivative"),
            ("光滑控制稠密性", "smooth_controls_dense"),
            ("smooth controls reachable closure", "smooth_reachable_closure"),
            ("输运方程 乘权", "transport_weight"),
            ("特征线 占用测度", "characteristic_transport"),
            ("transport equation flux", "transport_of_flux"),
        ]:
            with self.subTest(query=query):
                self.assertEqual(search(query)[0]["name"], "PDEControl.Duality." + name)

    def test_records(self):
        records = list(map(json.loads, INDEX.read_text().splitlines()))
        self.assertEqual(len(records), 1353)
        self.assertEqual(len({r['name'] for r in records}), 1353)
        self.assertEqual(sum(r['kind'] == 'theorem' for r in records), 1120)
        for r in records:
            self.assertEqual(search(r['name'])[0], r)
            self.assertTrue(r['lean_type'].startswith('@' + r['name'] + ' :'))
            self.assertLessEqual(set(r['axioms']), {'propext', 'Classical.choice', 'Quot.sound'})
            file, line = r['source'].split('#L')
            src = (ROOT / file).read_text().splitlines()[int(line) - 1]
            tokens = src.replace('noncomputable ', '').split()
            self.assertIn(tokens[0], ['theorem','lemma'] if r['kind']=='theorem' else ['structure'] if r['kind']=='structure' else ['def','abbrev'])
            if r['module'].startswith('PDEControl.Domain.'):
                self.assertTrue(r['name'].endswith('.'+tokens[1]))
            self.assertEqual(tokens[1].split(".")[-1], r['name'].split('.')[-1])
            self.assertEqual(r['minimal_import'], 'import ' + r['module'])

    def test_external(self):
        out = subprocess.check_output([sys.executable, str(ROOT/"search.py"), "--external", "Yu Wang", "--json"])
        rows = [json.loads(line) for line in out.splitlines()]
        self.assertEqual(len(rows), 3)
        for item in rows:
            self.assertIn("External reference", item["verification"])
            self.assertNotIn("lean_type", item)
            self.assertFalse(search(item["name"]))
        self.assertIn("box_cartesian_controls_null_limits", rows[0]["name"])

    def test_external_sobolev(self):
        rows = json.loads((ROOT / "external-sobolev.json").read_text())
        meta = json.loads((ROOT / "tauceti-sources.json").read_text())
        self.assertEqual(len({r["name"] for r in rows}), 22)
        for r in rows:
            self.assertIn("External reference", r["verification"])
            self.assertNotIn("lean_type", r)
            self.assertNotIn(r["module"], meta["modules"])
            self.assertEqual(r["commit"], meta["commit"])
            self.assertTrue(r["source"].startswith(meta["repository"]+"/blob/"+meta["commit"]+"/"+
                                                   r["module"].replace(".", "/")+".lean#L"))
            self.assertRegex(r["source_sha256"], r"^[0-9a-f]{64}$")
            self.assertIn(r, list(external_search(r["name"])))
            self.assertFalse(search(r["name"]))
        for query, name in [("trace theorem", "exists_frontierTrace_of_isLipschitzDomain"),
                            ("zero trace", "mem_w1p0Submodule_iff_frontierTraceOfIsLipschitzDomain_eq_zero"),
                            ("Rellich compact embedding", "isCompactOperator_value_of_isLipschitzDomain"),
                            ("Sobolev gradient", "gradient")]:
            self.assertIn("TauCeti.W1p."+name, [r["name"] for r in external_search(query)])

    def test_queries(self):
        for query, name in [('bounded linear selection', 'linear_observation'),
                            ('HUM', 'observability_iff_control'),
                            ('null controllability', 'null_control_iff_observability'),
                            ('Hahn Banach', 'exists_extended_control_functional'),
                            ('dual norm', 'dual_norm_bound')]:
            self.assertIn('PDEControl.Duality.' + name, [r['name'] for r in search(query)[:5]])
        for query, name in [
            ("pivot injective","pivot_injective"),
            ("dual tests iff","dual_tests_iff"),
            ("Lions Magenes energy","lions_magenes_energy"),
            ("Aubin Lions L2","aubin_lions_L2"),
            ("Stokes Aubin Lions","stokes_aubin_lions"),
            ("stokes ehrling L2","stokes_ehrling_L2"),
            ("d3 ehrling finite","d3_ehrling_finite"),
            ("norm zeroExtend","norm_zeroExtend"),
            ("complexH3 iff components","complexH3_iff_components"),
            ("energy time slice","energy_time_slice"),
            ("compact adjoint","compact_adjoint"),
            ("trial gronwall","trial_gronwall"),
            ("compact positive basis","compact_positive_basis"),
            ("Stokes inverse compact","inverse_compact"),
            ("energy series","energy_series"),
            ("Stokes heat eq","stokes_heat_eq"),
            ("Stokes distributed null","stokes_distributed_null"),
            ("Rellich compact embedding", "compact_inclusion"),
            ("cylinder trace", "cylinder_trace"),
            ("Poincare inequality", "poincare"),
            ("Green trace kernel", "green_trace_kernel"),
            ("weakDeriv iff primitive", "weakDeriv_iff_primitive"),
            ("h3 representatives", "h3_representatives"),
            ("interval trace", "interval_trace"),
            ("interval compact", "interval_compact"),
            ("weak evolution iff", "weak_evolution_iff"),
            ("compact embedding opNorm zero", "compact_embedding_opNorm_zero"),
            ("heat weak iff", "heat_weak_iff"),
            ("interior heat weak cost", "interior_heat_weak_cost"),
            ("rod time derivative", "rod_time_derivative"),
            ("interior heat null", "interior_heat_null"),
            ("moment synthesis", "moment_synthesis"),
            ("heat time duals", "heat_time_duals"),
            ("Dirichlet eigenfunction", "dirichlet_eigenfunction"),
            ("sine heat sum", "sine_heat_sum"),
            ("spatial Laplacian Carleman","spatial_laplacian_carleman"),
            ("interval spectral","interval_spectral"),
            ("rectangle heat null","rectangle_heat_null"),
            ("heat conjugation identity","heat_conjugation_identity"),
            ('Carleman estimate','heat_carleman_sum'),
            ('Carleman weights comparison','compare_weights'),
            ('spectral inequality biorthogonal','spectral_biorthogonal'),
            ('Lebeau Robbiano iteration','lr_step'),
            ('heat null control','heat_null_control'),
            ('distributed null','distributed_null'),
            ('Bochner restart','mild_restart'),
            ('mild stability','mild_stability'),
            ('actuator norm','actuator_norm'),
            ('admissible lift','admissible_iff_lift'),
            ('weak solution energy limit','energy_limit'),
            ('energy absolute continuity','d19_hilbert_energy_absolutelyContinuousOnInterval'),
            ('weak strong continuity','d14_hilbert_strong_continuousOn'),
            ('unbounded generator graph','generator_iff'),
            ('yosida comparison','yosida_comparison'),
            ('Duhamel graph','forcedOrbit_graph'),
            ('weak solution uniqueness','weak_unique'),
            ('HUM cost','hum_cost'),
            ('countable tests','c15_ae_countable_integral_identities'),
            ('nonlinear controllability','quadratic_reachability'),
            ('contraction semigroup','evolution_contraction'),
            ('trace codimension','trace_codimension'),
            ('spectral maximal regularity','spectral_maximal_regularity'),
            ('observability time elimination','time_elimination'),
            ('boundary flux endpoint','greenFlux_endpoint'),
            ('ray obstruction','not_locallyNull_of_ray'),
            ('interval Sobolev','sobolev_interval'),
            ('Fourier inversion','iteratedFDeriv_fourier_inversion'),
            ('spectral gap threshold','propagateGap'),
            ('jet Hahn Banach','jet_hahn_banach'),
            ('flat time cutoff','poleWeight_flat'),
            ('minimum norm control','unique_minimal_null_control'),
            ('Gaussian tail','gaussianTailMoment_antitone'),
            ('singular Grönwall','eq_zero_of_le_mul_integral_div_sqrt'),
            ('periodic mollifier','tendsto_realPeriodicMollify_uniform'),
            ('parametric contraction','parametricFixedPt_lip')]:
            self.assertIn(name, [r['name'].split('.')[-1] for r in search(query)])
        self.assertFalse(search('Bessel vortex tomography'))
        out = subprocess.check_output([sys.executable, str(ROOT/'search.py'), 'test_dual', '--json', '-n', '1'])
        self.assertEqual(json.loads(out)['name'], 'PDEControl.Duality.test_dual')

    def test_notation(self):
        from search import concepts
        for forms in [("H¹", "H^1", "H^{1}"), ("H⁻¹", "H^-1", "H^{-1}"),
                      ("H₀¹", "H¹₀", "H_0^1", "H^1_0"), ("L²", "L^2", "L^{2}"),
                      ("L∞", "L^∞", r"L^{\infty}", "Linf"),
                      ("Ω", r"\Omega"), ("ω", r"\omega")]:
            first = search(forms[0])
            self.assertTrue(first, forms)
            for form in forms[1:]:
                self.assertEqual(search(form), first, form)
        self.assertEqual(len({frozenset(concepts(q)) for q in
                              ["H¹", "H⁻¹", "H₀¹", "L∞", "L²", "Ω", "ω"]}), 7)
        self.assertIn("rod_weak_evolution", search("H^-1")[0]["name"])
        self.assertIn("rodSpace", search("H_0^1")[0]["name"])
        self.assertIn("abs_realPeriodicMollify_le", search("L∞")[0]["name"])
        self.assertIn("interior_heat_null", search("热方程 ω 零能控性")[0]["name"])
        self.assertFalse(search("heat null control L∞"))
        self.assertTrue(list(external_search("W^{1,p}")))
        self.assertEqual(list(external_search("W^{1,p}")), list(external_search("W1p")))

    def test_space_orders(self):
        from search import concepts
        for group in [("H²", "H^2", "H^{2}"), ("H₀²", "H²₀", "H_0^2", "H^{2}_{0}"),
                      ("H^1/2", "H^{1/2}", "H¹⁄²", "H½", r"H^{\frac{1}{2}}"),
                      ("H^{-1/2}", "H⁻¹⁄²", r"H^{-\frac{1}{2}}")]:
            self.assertEqual(len({frozenset(concepts(q)) for q in group}), 1)
            for query in group:
                with self.subTest(query=query):
                    self.assertFalse(search(query))
        orders = ["h²", "H²", "H₀²", "H¹", "H₀¹", "H⁻¹", "H^{1/2}", "H^{-1/2}", "H_0^10"]
        self.assertEqual(len({frozenset(concepts(q)) for q in orders}), len(orders))
        self.assertIn("density_comparison", search("h²")[0]["name"])
        self.assertIn("IntervalH1", search("H^1")[0]["name"])

    def test_boundaries(self):
        from search import concepts
        for boundary, region, tex in [("∂Ω", "Ω", r"\partial\Omega"),
                                      ("∂ω", "ω", r"\partial {\omega}")]:
            self.assertNotEqual(concepts(boundary), concepts(region))
            self.assertEqual(concepts(boundary), concepts(tex))
            self.assertTrue(search("L²(" + region + ")"))
            for query in ("L²(" + boundary + ")", "L^2(" + tex + ")",
                          "heat null control on " + boundary, "热方程 " + tex + " 零能控性"):
                with self.subTest(query=query):
                    self.assertFalse(search(query))
                    self.assertFalse(list(external_search(query)))
        self.assertFalse(search("heat null control on Γ"))
        self.assertIn("interior_heat_null", search(r"heat null control on \omega")[0]["name"])
        self.assertTrue(list(external_search(r"W^{1,p}(\Omega)")))
        self.assertFalse(search(r"W^{1,p}(\Omega)"))

    def test_geometry(self):
        self.assertEqual(search("H¹(Ω)")[0]["name"], "NoSlip.NS.Sobolev")
        self.assertNotIn("NoSlip.Kinematic.ScalarH1", {r["name"] for r in search("H¹(Ω)")})
        self.assertEqual(search("H¹(0,1)")[0]["name"], "NoSlip.Kinematic.ScalarH1")
        self.assertIn("rodSpace", search(r"H_0^1(0,\pi)")[0]["name"])
        for query in ["H₀¹(0,1)", "H₀¹(Ω)", "heat null control on (0,1)"]:
            self.assertFalse(search(query), query)
        self.assertIn("interior_heat_null", search("heat null control on (0,π)")[0]["name"])

    def test_control_region_relations(self):
        from search import concepts
        prefix = "heat null control on "
        for condition in ("ω ≠ ∅", "∅ ≠ ω", "ω != {}", "¬(ω = ∅)",
                          r"\omega \neq \varnothing", r"\omega \ne \emptyset",
                          "ω ⊂ (0,π)", "ω ⊆ (0,π)", "(0,π) ⊇ ω",
                          r"\omega \subseteq (0,\pi)", "∅ ≠ ω ⊆ (0,π)",
                          "ω ≠ ∅ ∧ ω ⊆ (0,π)", "ω 非空且 ω 包含于 (0,π)"):
            with self.subTest(condition=condition):
                hits = search(prefix + condition)
                self.assertEqual(hits[0]["name"], "PDEControl.Duality.interior_heat_null")
                for hit in hits:
                    self.assertIn("ω.Nonempty", hit["lean_type"])
                    self.assertIn("ω ⊆ Set.Ioo 0 Real.pi", hit["lean_type"])
        self.assertNotEqual(concepts("ω = ∅"), concepts("ω ≠ ∅"))
        self.assertNotEqual(concepts("ω ⊆ (0,π)"), concepts("ω ⊄ (0,π)"))

    def test_reject_unsupported_conditions(self):
        for condition in ("∅", "ω = ∅", "∅ = ω", "ω = {}", "ω 为空集",
                          r"\omega = \emptyset", r"\omega=\varnothing",
                          "ω ⊄ (0,π)", "ω ⊈ (0,π)", "ω ⊃ (0,π)", "(0,π) ⊆ ω",
                          r"\omega \not\subseteq (0,\pi)", r"\omega \nsubset (0,\pi)",
                          "¬ω", "¬(ω ≠ ∅)", "!ω", r"\neg(\omega \subset (0,\pi))",
                          "ω ≠ Ω", "ω ∉ Ω", "ω = ∅, ω ⊆ (0,π)", "ω ≠ ∅ ∧ ω ⊈ (0,π)"):
            with self.subTest(condition=condition):
                q = "heat null control on " + condition
                self.assertFalse(search(q))
                self.assertFalse(list(external_search(q)))

    def test_product_spaces(self):
        from search import concepts
        self.assertTrue(search("L²(Ω)"))
        self.assertNotEqual(concepts("L²(Ω×Ω)"), concepts("L²(Ω)"))
        for q in ("L²(Ω×Ω)", "L^2(Ω x Ω)", r"L^2(\Omega\times\Omega)",
                  "L²(ω×ω)", "L²(Ω∩Ω)", "L²(Ω∪Ω)", r"L²(Ω\Ω)",
                  "heat null control on ω×ω", r"W^{1,p}(\Omega\times\Omega)"):
            with self.subTest(query=q):
                self.assertFalse(search(q))
                self.assertFalse(list(external_search(q)))
        for q in ("L² × L²", r"L^2 \times L^{2}"):
            self.assertEqual(search(q)[0]["name"], "PDEControl.Duality.rod_closed")

    def test_conjunction_permutations(self):
        from itertools import permutations
        from search import concepts
        prefix = "heat null control on "
        parts = ("ω ≠ ∅", "ω ⊆ (0,π)", "T > 0")
        target = search(prefix + ", ".join(parts))
        self.assertEqual({r["name"].split(".")[-1] for r in target},
                         {"interior_heat_null", "interior_heat_cost", "interior_heat_weak_cost"})
        for r in target:
            for premise in ("0 < T →", "ω.Nonempty", "ω ⊆ Set.Ioo 0 Real.pi"):
                self.assertIn(premise, r["lean_type"])
        for order in permutations(parts):
            for sep in (" ∧ ", " 且 ", " and ", " && ", r" \land ", r" \wedge ", "，"):
                condition = sep.join(order)
                with self.subTest(condition=condition):
                    self.assertEqual(concepts(condition), concepts(", ".join(parts)))
                    self.assertEqual(search(prefix + condition), target)
        for condition in ("(0<T) ∧ (ω⊆(0,π)) ∧ (ω≠∅)", "ω包含于(0,π)且ω非空且T＞0",
                          r"0 \lt T \land \omega\subseteq(0,\pi) \land \emptyset\ne\omega"):
            self.assertEqual(search(prefix + condition), target)

    def test_time_and_negation(self):
        prefix = "heat null control on ω "
        target = search(prefix + "T>0")
        self.assertTrue(target)
        for time in ("0<T", "T ＞ 0", "0＜T", "positive time", "正时间", r"T \gt 0"):
            self.assertEqual(search(prefix + time), target)
        for condition in ("T≥0", "T<0", "T=0", "T ≤ 0", "T>0 ∧ T<0",
                          "T>0 ∧ ω=∅", "T>0 且 ω⊄(0,π)", "¬(T>0)", "not T>0",
                          "T>0.5", "10<T", "T>0 or T=0", "T>0 ∧ ¬(ω≠∅)"):
            self.assertFalse(search(prefix + condition), condition)
        self.assertEqual(search("heat null control!"), search("heat null control"))
        self.assertFalse(search("heat null control on !ω"))

    def test_disjunction_is_not_conjunction(self):
        for sep in (" or ", " OR ", " 或 ", " 或者 ", " ∨ ", " || ", r" \lor ", r" \vee "):
            query = "heat null control on ω≠∅" + sep + "ω⊆(0,π)"
            self.assertFalse(search(query), query)
            self.assertFalse(list(external_search(query)), query)

    def test_product_variants(self):
        for sep in ("×", "⨯", "∗", "✕", " x ", " * ", r" \times ", r" \ast "):
            self.assertEqual(search("L²" + sep + "L²"), search("L² × L²"))
            for pair in (("L²(Ω", "Ω)"), ("L²(Ω)", "L²(Ω)"), ("heat null control on ω", "ω")):
                q = sep.join(pair)
                self.assertFalse(search(q), q)
                self.assertFalse(list(external_search(q)), q)

    def test_nested_condition_order(self):
        from itertools import permutations
        prefix = "heat null control on "
        expected = search(prefix + "ω≠∅, ω⊆(0,π), T>0")
        self.assertEqual(len(expected), 3)
        for a, b, c in permutations(("ω≠∅", "ω⊆(0,π)", "T>0")):
            for join in (" ∧ ", " and ", " 且 ", r" \land ", " && "):
                for formula in (f"({a}{join}{b}){join}{c}", f"{a}{join}({b}{join}{c})"):
                    with self.subTest(formula=formula):
                        self.assertEqual(search(prefix + formula), expected)
        for formula in ("((ω≠∅ ∧ (ω⊆(0,π) ∧ IsOpen ω)) ∧ (0<T))",
                        "（ω非空且ω包含于（0，π））并且T＞0",
                        r"\left(\omega \ne \emptyset \land \omega\subseteq(0,\pi)\right) \land T>0",
                        "¬(ω=∅) ∧ (ω⊆(0,π) ∧ ¬(T≤0))",
                        "¬¬(T>0) ∧ (ω≠∅ ∧ ω⊆(0,π))"):
            self.assertEqual(search(prefix + formula), expected, formula)

    def test_operator_precedence(self):
        from search import parse_condition
        tree = parse_condition("not empty and inside or open implies positive iff inside".split())
        self.assertEqual(tree, ("iff", ("implies", ("or", ("and", ("not", "empty"), "inside"),
                                                 "open"), "positive"), "inside"))
        self.assertEqual(parse_condition("empty implies open implies inside".split()),
                         ("implies", "empty", ("implies", "open", "inside")))
        self.assertEqual(parse_condition("not left open or inside right and positive".split()),
                         ("and", ("not", ("or", "open", "inside")), "positive"))

    def test_unsupported_logic(self):
        from search import concepts, UnsupportedCondition
        variants = {"implication": ["⇒", "→", "->", "=>", "implies", "蕴含", r"\implies", r"\to"],
                    "equivalence": ["↔", "⇔", "<=>", "<->", "iff", "当且仅当", r"\iff", r"\Leftrightarrow"],
                    "disjunction": ["∨", "||", "|", "or", "或者", r"\vee"]}
        for reason, operators in variants.items():
            for op in operators:
                q = "heat null control on (ω≠∅ " + op + " T>0) ∧ ω⊆(0,π)"
                with self.subTest(q=q):
                    with self.assertRaisesRegex(UnsupportedCondition, reason):
                        concepts(q, query=True)
                    self.assertFalse(search(q))
                    self.assertFalse(list(external_search(q)))

    def test_invalid_or_signed_condition(self):
        from search import concepts, UnsupportedCondition
        for expr in ("- T>0", "− T > 0", "−T>0", "-   T > 0", "0 < − T", "- (T>0)", "T>0 + 0", "－ T＞0", "¬(T>0)",
                     "T>0 ∧ ¬(ω≠∅ ∧ ω⊆(0,π))", "(ω≠∅ ∧ T>0", "T>0)", "T>0 and",
                     "T>0 ∧ ()", "T>0 ∧ ∧ ω≠∅", "T>0 ∧ X ∧ ω≠∅", "T>0 ∧ T≤0",
                     "(" * 70 + "T>0" + ")" * 70):
            with self.subTest(expr=expr):
                q = "heat null control on " + expr
                with self.assertRaises(UnsupportedCondition):
                    concepts(q, query=True)
                self.assertFalse(search(q))
        for query in ("dual tests iff", "complexH3 iff components",
                      "observability_implies_control", "PDEControl.Duality.observability_iff_control"):
            self.assertTrue(search(query), query)

    def test_condition_diagnostics(self):
        for args in ([], ["--json"], ["--external", "--json"]):
            result = subprocess.run([sys.executable, str(ROOT/"search.py"), *args,
                                     "heat null control on ω≠∅ ⇒ T>0"],
                                    text=True, capture_output=True, check=True)
            message = result.stderr if "--json" in args else result.stdout
            self.assertIn("Unsupported condition", message)
            self.assertIn("implication", message)
            if "--json" in args:
                self.assertEqual(result.stdout, "")

    def test_terminal_period(self):
        prefix = "heat null control T>"
        target = search(prefix + "0")
        self.assertTrue(target)
        for suffix in ("0.", "0.0.", "0.00.  "):
            self.assertEqual(search(prefix + suffix), target)
        for suffix in ("0.5", "0.5.", "0.01.", "0..", "0.0.1"):
            self.assertFalse(search(prefix + suffix), suffix)
        self.assertFalse(search("heat null control T≤0."))

    def test_with_conditions(self):
        prefix = "heat null control on "
        expected = search(prefix + "ω≠∅ ∧ T>0")
        self.assertEqual(len(expected), 3)
        for query in ("ω≠∅ with T>0", "0<T WITH ω≠∅", "(ω≠∅) with (T>0).",
                      "ω≠∅ with T>0 and ω⊆(0,π)"):
            self.assertEqual(search(prefix + query), expected, query)
        for query in ("ω=∅ with T>0", "ω≠∅ with T≤0", "ω≠∅ with - T>0",
                      "ω≠∅ with T>0 or T≤0", "ω≠∅ without T>0", "ω≠∅ with"):
            self.assertFalse(search(prefix + query), query)

    def test_case_sensitive_short_names(self):
        from collections import Counter
        names = [json.loads(line)["name"] for line in INDEX.read_text().splitlines()]
        counts = Counter(name.rsplit(".", 1)[-1] for name in names)
        for full in names:
            short = full.rsplit(".", 1)[-1]
            if counts[short] == 1:
                self.assertEqual(search(short)[0]["name"], full, short)
        self.assertEqual(search("sobolev")[0]["kind"], "theorem")
        self.assertEqual(search("Sobolev")[0]["kind"], "def")
        self.assertTrue({"NoSlip.NS.Dirichlet.sobolev", "NoSlip.NS.Sobolev"}
                        <= {r["name"] for r in search("SObolev")})

    def test_links(self):
        def anchors(path):
            titles = re.findall(r"^#+ (.+)$", path.read_text(), re.M)
            return [re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in titles]

        api = anchors(ROOT/"API.md")
        self.assertEqual(len(api), len(set(api)))
        for file in [*ROOT.glob('*.md'), *ROOT.glob('docs/*.md'), ROOT/'llms.txt']:
            for link in re.findall(r'\]\(([^)]+)\)', file.read_text()):
                if link.startswith('https://'):
                    continue
                path, _, anchor = link.partition('#')
                self.assertTrue((file.parent/path).is_file(), link)
                if anchor and path.endswith(".md"):
                    targets = api if path.endswith("API.md") else anchors(file.parent/path)
                    self.assertIn(anchor, targets, link)

    def test_attribution(self):
        self.assertTrue(any(r["name"].endswith(".lions_magenes") for r in search("TauCeti lions_magenes")))
        self.assertEqual(search("linear_observation")[0]["origin"], "PDEControlLean")
        self.assertIn("noslip", search("ofBiSub")[0]["origin"])
        self.assertEqual(search("trial_increment")[0]["origin"], "PDEControlLean")

    def test_information_fields(self):
        pattern = r"(?:AEStronglyMeasurable|StronglyMeasurable|MeasurableSet)\[\w+\]"
        checked = 0
        for r in map(json.loads, INDEX.read_text().splitlines()):
            if r["module"].split(".")[-1] not in ("IndependentMoments", "ConditionalTests",
                    "ConditionalPolarization", "Innovation", "ProbabilityMoments"):
                continue
            source = (ROOT / r["source"].split("#")[0]).read_text()
            name = r["name"].split(".")[-1]
            if r["kind"] != "theorem":
                continue
            statement = source.split("theorem " + name, 1)[1].split(":=", 1)[0]
            expected = re.findall(pattern, statement)
            self.assertEqual(re.findall(pattern, r["lean_type"]), expected, name)
            checked += bool(expected)
            if name.startswith("probability_"):
                self.assertIn("IsProbabilityMeasure", r["lean_type"])
                self.assertIn("m ≤ m₀", r["lean_type"])
        self.assertEqual(checked, 17)

    def test_incomplete_inspection(self):
        from catalog import scoped_type
        for log in ["", "INSPECTED|x", "INSPECTED|x\nSCOPE|x|MeasurableSet|bad",
                    "INSPECTED|x\nSCOPE|x|MeasureTheory.StronglyMeasurable|n"]:
            with self.assertRaises(ValueError):
                scoped_type("x", "MeasurableSet s", log)

    def test_probability_and_density(self):
        for q, name in [("概率空间 条件极化", "probability_polarization"),
                        ("probability conditional pythagoras", "probability_pythagoras_iff"),
                        ("局部可积 输运方程", "transport_density_iff"),
                        ("条件极化", "conditional_polarization")]:
            self.assertEqual(search(q)[0]["name"], "PDEControl.Duality." + name)
        result = search("transport_density_iff")[0]["lean_type"]
        for term in ("TransportData", "WeakTransport", "TransportDensity", "↔", "∧"):
            self.assertIn(term, result)

    def test_source_register(self):
        import hashlib
        rows = json.loads((ROOT / "provenance.json").read_text())
        self.assertEqual(len(rows), 17)
        for mod, row in rows.items():
            data = (ROOT / (mod.replace(".", "/") + ".lean")).read_bytes()
            self.assertEqual(hashlib.sha256(data).hexdigest(), row["distributed_sha256"])
            if mod.endswith(".RankOpen"):
                self.assertIn(b"Modified by PDEControlLean from NoSlip", data.split(b"module")[0])
                self.assertEqual(row["category"], "adaptation")

    def test_chinese_conditional_and_rank_queries(self):
        for query, name in [
            ("概率空间 条件期望", "probability_mean_iff_events"),
            ("概率空间条件期望", "probability_mean_iff_events"),
            ("条件极化公式", "conditional_polarization"),
            ("概率空间 条件极化公式", "probability_polarization"),
            ("矩阵满秩的开性", "isOpen_surjective_mulVec"),
            ("矩阵满行秩的开性", "isOpen_surjective_mulVec"),
        ]:
            with self.subTest(query=query):
                self.assertEqual(search(query)[0]["name"], "PDEControl.Duality." + name)
        self.assertFalse(search("矩阵满列秩的开性"))
        self.assertFalse(search("条件极化公式 T ≤ 0"))

    def test_control_directions(self):
        for query, theorem, direction in [
            ("由可观测性不等式推出零能控性", "null_control_iff_observability", ".mpr"),
            ("如何从零能控性推导出可观测性不等式？", "null_control_iff_observability", ".mp"),
            ("observability inequality implies null controllability", "null_control_iff_observability", ".mpr"),
            ("null controllability implies observability", "null_control_iff_observability", ".mp"),
            ("HUM observability implies null controllability", "null_control_iff_observability", ".mpr"),
            ("derive null controllability from observability", "null_control_iff_observability", ".mpr"),
            ("derive observability from null controllability", "null_control_iff_observability", ".mp"),
            ("does observability imply exact controllability?", "exact_control_iff_observability", ".mpr"),
            ("精确能控性蕴含可观测性", "exact_control_iff_observability", ".mp"),
            ("observability → control", "observability_implies_control", ""),
            ("control implies observability", "control_implies_observability", ""),
        ]:
            with self.subTest(query=query):
                result, = search(query)
                name = "PDEControl.Duality." + theorem
                self.assertEqual(result["name"], name)
                if direction:
                    maps = "K" if theorem.startswith("exact_") else "S K"
                    self.assertEqual(result["application"], f"({name} {maps} hc){direction} h")
                else:
                    self.assertEqual(result["application"], name + " A B C hc h")
                self.assertNotIn("application", search(name)[0])

    def test_control_direction_limits(self):
        for query in ["observability does not imply null controllability",
                      "weak observability implies null controllability",
                      "observability implies approximate controllability",
                      "observability implies null controllability for heat equation",
                      "可观测性不等式推出零能控性 T ≤ 0", "可观测性不能推出零能控性",
                      "二维热方程零能控性", "可观测性推出零能控性 ω = ∅"]:
            with self.subTest(query=query):
                self.assertFalse(search(query))

    def test_hum_synonyms(self):
        for query in ["HUM method", "HUM approach", "HUM方法", "HUM 方法",
                      "Hilbert uniqueness method", "希尔伯特唯一性方法"]:
            self.assertEqual(search(query)[0]["name"], "PDEControl.Duality.observability_iff_control")

    def test_direction_cli(self):
        for query, suffix in [("由可观测性不等式推出零能控性", ".mpr h"),
                              ("null controllability implies observability", ".mp h")]:
            output = subprocess.check_output([sys.executable, str(ROOT/"search.py"), query, "--json"])
            self.assertTrue(json.loads(output)["application"].endswith(suffix))

    def test_application_links(self):
        examples = (ROOT / "checks/Applications.lean").read_text().splitlines()
        links = re.findall(r"checks/Applications\.lean#L(\d+)", (ROOT / "README.md").read_text())
        self.assertEqual(list(map(int, links)), [i for i, line in enumerate(examples, 1)
                                                if line.startswith("example ")])
        self.assertEqual(len(links), 6)

    def test_bilingual_guide(self):
        from search import guide
        self.assertEqual(len(guide()), 43)
        for name, (_, en, zh) in guide().items():
            for query in (en, zh):
                with self.subTest(query=query):
                    record = search(query)[0]
                    self.assertEqual(record["name"], name)
                    self.assertEqual(record["kind"], "theorem")

    def test_questions(self):
        cases = [
            ("bounded linear control selection", "linear_observation"),
            ("如何构造有界线性控制算子？", "linear_observation"),
            ("how to prove null controllability of the heat equation", "interior_heat_null"),
            ("热方程零能控性", "interior_heat_null"),
            ("热方程弱解与温和解的等价性", "heat_weak_iff"),
            ("Aubin Lions compactness", "aubin_lions"),
            ("Stokes Aubin Lions compactness", "stokes_aubin_lions"),
            ("Which result gives strong compactness in L²?", "aubin_lions_L2"),
        ]
        for query, target in cases:
            self.assertEqual(search(query)[0]["name"], "PDEControl.Duality." + target)
        self.assertTrue(list(external_search("索伯列夫迹定理")))
        for query in ("三维热方程零能控性", "热方程边界零能控性",
                      "nonlinear heat equation null control", "heat equation null control in 3D",
                      "Navier Stokes global regularity", "exact controllability Schrödinger"):
            self.assertFalse(search(query), query)

    def test_readme(self):
        readme = (ROOT/'README.md').read_text()
        code = readme.split('```lean\n')[1].split('```')[0]
        examples = (ROOT/'checks/Example.lean').read_text()
        self.assertIn(code[code.index('example '):].strip(), examples)


if __name__ == '__main__':
    unittest.main()
