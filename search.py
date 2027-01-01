"""Search the portable Lean catalog. No network, model or Lean installation required."""
from functools import lru_cache
import argparse
import sys
import json
import re
import unicodedata
from pathlib import Path

INDEX = Path(__file__).with_name("theorem-index.jsonl")


def tokens(value):
    value = "".join(c for c in unicodedata.normalize("NFD", value) if not unicodedata.combining(c))
    return re.findall(r"[a-z0-9]+", re.sub("([a-z])([A-Z])", r"\1 \2", value).lower())


# Normalize both catalog text and questions. Keep mathematical restrictions.
STOP = set("""a an the of for in lean to how can could would should i we you please
do does gives provide provides is are be by with using use what which when where whether show prove find
get give obtain establish apply there any on from at that this it have has me about
and or via result results theorem lemma""".split())
ALIASES = {
    "linearly": "linear", "continuously": "continuous",
    "controls": "control", "controllability": "control", "controllable": "control",
    "controlling": "control", "solutions": "solution", "estimates": "estimate",
    "observability": "observation", "observable": "observation",
    "select": "selection", "choose": "selection", "choice": "selection",
    "selecting": "selection", "selector": "selection", "interior": "internal",
    "moments": "moment", "compactness": "compact", "equivalent": "equivalence",
    "traces": "trace", "bounds": "bound", "equations": "equation",
    "trajectories": "trajectory", "operators": "operator", "coincide": "equivalence",
}
ZH = {
    "弱拉普拉斯算子": "weak Laplacian", "弱拉普拉斯": "weak Laplacian",
    "弱Laplace算子": "weak Laplacian", "二阶弱导数": "second weak derivative",
    "输运方程": "transport equation", "特征线": "characteristic",
    "占用测度": "occupation measure", "守恒型": "conservative", "通量": "flux",
    "光滑控制": "smooth controls", "稠密性": "density", "稠密": "dense",
    "可达集闭包": "reachable closure", "乘权": "weight",
    "条件极化公式": "conditional polarization",
    "矩阵满秩的开性": "full row rank open", "矩阵满行秩": "full row rank",
    "条件期望": "conditional expectation", "条件均值": "conditional mean",
    "条件二阶矩": "conditional second moment", "二阶矩": "second moment",
    "条件极化": "conditional polarization", "条件正交": "conditional orthogonality",
    "概率空间": "probability space", "局部可积": "locally integrable",
    "条件能量": "conditional energy", "条件交叉矩": "conditional cross moment",
    "独立噪声": "independent noise", "随机更新": "random update",
    "勾股恒等式": "pythagoras", "过去事件": "past events", "极化恒等式": "polarization",
    "光滑时间截断": "smooth time cutoff", "有界变差函数": "bounded variation",
    "矩阵满射性": "matrix surjectivity", "满射性": "surjectivity", "开性": "open",
    "时间截断": "time cutoff", "光滑截断": "smooth cutoff", "切换代价": "switching cost",
    "加权终端迹": "weighted terminal trace", "终端消失": "terminal vanishing",
    "有界变差": "bounded variation", "中点采样": "midpoint sampling",
    "中点重构": "midpoint reconstruction", "采样": "sampling", "网格": "mesh",
    "空间卡勒曼":"spatial Carleman", "空间Carleman":"spatial Carleman",
    "控制区域":"controlregion", "控制区":"controlregion", "区域":"domain",
    "等价性":"equivalence", "观测性":"observation", "观测不等式":"observation inequality",
    "方法":"method", "紧致性":"compact", "热扩散":"heat",
    "开子集":"open subset", "边界控制":"boundary control", "分布控制":"distributed control",
    "庞加莱":"Poincare", "可容许性":"admissible", "希尔伯特唯一性方法":"HUM",
    "热方程":"heat equation", "热传导方程":"heat equation", "热扩散方程":"heat equation",
    "零能控性":"null control", "零能控":"null control", "零可控性":"null control",
    "零可控":"null control", "零控制":"null control", "终态为零":"null", "控制到零":"null control",
    "可观测性":"observability", "能观性":"observability", "观测":"observation",
    "可控性":"control", "能控性":"control", "控制":"control", "有界":"bounded",
    "选取":"selection", "选择":"selection", "构造":"construct", "单个":"each",
    "线性":"linear", "非线性":"nonlinear", "算子":"operator", "连续":"continuous",
    "内部":"internal", "内控":"internal control", "局部":"local", "边界":"boundary",
    "外部":"external", "一维":"one dimensional", "二维":"two dimensional", "三维":"three dimensional",
    "多维":"multidimensional", "高维":"multidimensional", "区间":"interval", "子区间":"interval",
    "开集":"open subset", "代价":"cost", "成本":"cost", "估计":"estimate",
    "弱解":"weak solution", "温和解":"mild solution", "缓和解":"mild solution",
    "等价":"equivalence", "矩量":"moment", "矩方法":"moment method", "向量":"vector",
    "能量":"energy", "恒等式":"identity", "分部积分":"integration by parts",
    "斯托克斯":"Stokes", "奥宾":"Aubin", "利翁斯":"Lions", "紧性":"compact",
    "紧嵌入":"compact embedding", "强收敛":"strong convergence", "子列":"subsequence",
    "半群":"semigroup", "杜哈梅尔":"Duhamel", "公式":"formula", "迹":"trace",
    "端点":"endpoint", "空间":"space", "枢轴":"pivot", "代表元":"representative",
    "卡勒曼":"Carleman", "时间":"time", "谱":"spectral", "不等式":"inequality",
    "格朗沃尔":"Gronwall", "标量":"scalar", "积分":"integral", "弱导数":"weak derivative",
    "稳定性":"stability", "唯一性":"uniqueness", "存在性":"existence", "方程":"equation",
    "极小范数":"minimum norm", "最小范数":"minimum norm", "零迹":"zero trace",
    "索伯列夫":"Sobolev", "齐次":"homogeneous", "非齐次":"inhomogeneous",
}
for word in "使 让 通过 如何 怎么 怎样 证明 何时 什么 哪些 是否 能否 有没有 有什么 关系 应用 得到 使用 求解 定理 引理 问题 请问 请 帮我 查找 给出 的 地 在 与 和 及 对 对应 由 从 用 上 中 下 了 吗 有 能 法".split():
    ZH[word] = ""
CHINESE = re.compile("|".join(sorted(ZH, key=len, reverse=True)))
PHRASES = {
    r"\blean 4\b": "lean",
    r"\bhow much does it cost\b": "cost",
    r"\bdriven to (?:zero|rest)\b": "null control",
    r"\b(?:drive|steer|bring) (?:the )?(.+?) to (?:zero|rest)\b": r"\1 null control",
    r"\b(?:null|zero)[ -]controll?ability\b": "null control",
    r"\b(?:hilbert uniqueness method|hum(?: method| approach))\b": "HUM",
    r"\bvariation of constants\b": "Duhamel",
    r"\b1[ -]?d\b": "one dimensional",
    r"\bl\^?2\b": "L2",
}


# Parse exponents before case folding. A scalar h² is not a Sobolev space.
_SUPERSCRIPT = re.compile(r"([HLWh](?:_0)?)([⁻⁰¹²³⁴⁵⁶⁷⁸⁹ᵖˢ]+(?:[/⁄][⁰¹²³⁴⁵⁶⁷⁸⁹]+)?)")
_ORDER = r"(?:-?(?:\d+(?:/\d+|\.\d+)?|s)|p|infty)"
_SPACE = re.compile(
    r"(?<![A-Za-z])(?P<space>[HLWh])(?P<before>_0)?\^"
    rf"(?P<order>{_ORDER}(?:,(?:\d+|p|infty))?)(?![A-Za-z0-9/])(?P<after>_0)?"
)


def _space_token(match):
    space, before, order, after = match.groups()
    order = order.replace("-", "neg").replace("/", "over").replace(".", "point")
    if space == "W" and order == "1,p":
        return " w1p "
    if space == "h":
        space = "scalarh"
    if before or after:
        space += "zero"
    return " " + space + order.replace(",", "x") + " "


def notation(text):
    """Keep domain, boundary, sign, derivative order and zero trace distinct."""
    text = text.replace("Ω", "Ω").replace("−", "-").replace("₀", "_0")
    text = re.sub(r"\\Omega(?![a-zA-Z])", "Ω", text)
    text = re.sub(r"\\omega(?![a-zA-Z])", "ω", text)
    text = re.sub(r"\\partial(?![a-zA-Z])", "∂", text)
    text = re.sub(r"∂\s*\{?\s*Ω\s*\}?", " domainboundary ", text)
    text = re.sub(r"∂\s*\{?\s*ω\s*\}?", " controlboundary ", text)
    text = text.replace("∂", " partial ").replace("Ω", " spatialdomain ").replace("ω", " controlregion ")
    text = re.sub(r"\\infty\b|∞", "infty", text)
    text = re.sub(r"\(\s*0\s*,\s*(?:π|\\pi)\s*\)", " rodinterval ", text)
    text = re.sub(r"\(\s*0\s*,\s*1\s*\)", " unitinterval ", text)
    text = re.sub(r"\\(?:d|t)?frac\{(\d+)\}\{(\d+)\}", r"\1/\2", text)
    text = re.sub(r"_\s*\{0\}", "_0", text)
    text = re.sub(r"([HLWh](?:_0)?)½", r"\1^1/2", text.replace("ᐟ", "⁄"))
    text = _SUPERSCRIPT.sub(r"\1^\2", text)
    text = unicodedata.normalize("NFKC", text).replace("−", "-").replace("⁄", "/")
    text = re.sub(r"\s*\^\s*\{([^{}]*)\}", lambda m: "^" + "".join(m[1].split()), text)
    text = re.sub(r"([HLWh](?:_0)?)\s*\^\s*", r"\1^", text)
    text = _SPACE.sub(_space_token, text)
    text = re.sub(r"(?i)\bW1,\s*p\b", " w1p ", text)
    return re.sub(r"(?i)\bl(?:inf|infinity|infty)\b", " linfty ", text)


# Only discharge a relation when its operands and direction are known.
# Other predicates remain constraints, never punctuation or generic keywords.
_SET_COMMANDS = {
    "implies": "⇒", "to": "→", "iff": "↔", "Rightarrow": "⇒", "rightarrow": "→",
    "Leftrightarrow": "⇔", "leftrightarrow": "↔", "Longrightarrow": "⇒", "Longleftrightarrow": "⇔",
    "wedge": "∧", "vee": "∨", "gt": ">", "lt": "<", "ge": "≥", "le": "≤",
    "geq": "≥", "leq": "≤", "ast": "×", "cross": "×", "cdot": "×",
    "emptyset": "∅", "varnothing": "∅", "ne": "≠", "neq": "≠",
    "subset": "⊂", "subseteq": "⊆", "subsetneq": "⊊", "supset": "⊃",
    "supseteq": "⊇", "nsubset": "⊄", "nsubseteq": "⊈", "not": "¬",
    "neg": "¬", "lnot": "¬", "times": "×", "in": "∈", "notin": "∉",
    "setminus": "∖", "smallsetminus": "∖", "land": "∧", "lor": "∨",
    "omega": "ω", "Omega": "Ω", "pi": "π", "partial": "∂",
}
_ROD = r"\(\s*0\s*,\s*π\s*\)"
_L2 = r"L(?:²|\^\{?2\}?|2)"


class UnsupportedCondition(ValueError):
    """The query cannot safely be represented by the catalog filters."""


# Longest operators first. Parentheses inside a recognized interval belong
# to that operand, not to the surrounding Boolean expression.
_ZERO = r"0(?:\.0+)?(?![.\dA-Za-z_])"
_TOKENS = {
    "iff": r"<=>|<->|⇔|↔|⟺|⟷|当且仅当|(?i:\b(?:iff|if and only if)\b)",
    "implies": r"=>|->|⇒|→|⟹|⟶|蕴含|推出|(?i:\bimplies\b)",
    "nonempty": r"ω\s*(?:≠\s*∅|非空|不为空|(?:is\s+)?(?:non[- ]?|not\s+)empty)|"
                r"(?:∅\s*≠|非空(?:开集)?|non[- ]?empty(?: open (?:set|subset))?)\s*ω",
    "empty": r"ω\s*=\s*∅|∅\s*=\s*ω",
    "inside": rf"ω\s*(?:⊂|⊆|⊊|包含于)\s*{_ROD}|{_ROD}\s*[⊃⊇⊋]\s*ω",
    "outside": rf"ω\s*⊈\s*{_ROD}",
    "open": r"IsOpen\s+ω|ω\s*(?:is open|为开集)",
    "negative_sign": r"[-−+]\s*(?=T\s*[<>≤≥=]|0\s*[<>≤≥=])",
    "positive": rf"(?<![a-zA-Z0-9_.])(?:T\s*>\s*{_ZERO}|0(?:\.0+)?\s*<\s*T(?![a-zA-Z0-9_]))"
                r"|\b(?:positive (?:final )?time|T is positive)\b|正时间|T大于零",
    "nonpositive": rf"(?<![a-zA-Z0-9_.])(?:T\s*≤\s*{_ZERO}|0(?:\.0+)?\s*≥\s*T(?![a-zA-Z0-9_]))",
    "not": r"¬|!|~|并非|不是|(?i:\bnot\b)",
    "and": r"∧|&&|&|并且|而且|且|同时|(?i:\b(?:and|with)\b)",
    "or": r"∨|\|\|?|或者|或是|或|(?i:\b(?:or|either)\b)",
    "left": r"\(", "right": r"\)", "comma": ",",
}
_LEXER = re.compile("|".join(f"(?P<{kind}>{pattern})" for kind, pattern in _TOKENS.items()))
_PRECEDENCE = {"iff": 1, "implies": 2, "or": 3, "and": 4}
_FILTERS = {"positive": "positivetime", "inside": "controlregion rodinterval regioninrod",
            "nonempty": "controlregion regionnonempty", "open": "controlregion regionopen"}
_COMPLEMENTS = {"empty": "nonempty", "nonpositive": "positive", "outside": "inside"}
_REASONS = {"iff": "equivalence (等价)", "implies": "implication (蕴含)",
            "or": "disjunction (析取)", "not": "negation (否定)"}


def parse_condition(parts):
    """Precedence climbing. Implication associates to the right."""
    if len(parts) > 128:
        raise UnsupportedCondition("expression too long")
    pos = 0

    def expression(minimum):
        nonlocal pos
        if pos == len(parts):
            raise UnsupportedCondition("missing operand")
        part = parts[pos]
        pos += 1
        if part == "left":
            node = expression(1)
            if pos == len(parts) or parts[pos] != "right":
                raise UnsupportedCondition("unbalanced parentheses")
            pos += 1
        elif part == "not":
            node = ("not", expression(5))
        elif part in _FILTERS or part in _COMPLEMENTS:
            node = part
        else:
            raise UnsupportedCondition("expected a complete condition")
        while pos < len(parts) and _PRECEDENCE.get(parts[pos], 0) >= minimum:
            op = parts[pos]
            pos += 1
            rhs = expression(_PRECEDENCE[op] + (op != "implies"))
            node = (op, node, rhs)
        return node

    tree = expression(1)
    if pos != len(parts):
        raise UnsupportedCondition("unbalanced parentheses or missing connective")
    return tree


def _constraints(node, negate=False):
    if isinstance(node, str):
        key = _COMPLEMENTS.get(node) if negate else node
        if key not in _FILTERS:
            raise UnsupportedCondition("negation (否定)" if negate else node)
        return {_FILTERS[key]}
    op = node[0]
    if op == "not":
        return _constraints(node[1], not negate)
    if op != "and" or negate:
        raise UnsupportedCondition(_REASONS["not" if negate else op])
    return _constraints(node[1]) | _constraints(node[2])


def conditions(text):
    # Expand the shared operand only in the supported chain.
    text = re.sub(r"∅\s*≠\s*ω(?=\s*[⊂⊆⊊])", "ω≠∅ ∧ ω", text)
    matches = list(_LEXER.finditer(text))
    if any(m.lastgroup == "negative_sign" for m in matches):
        raise UnsupportedCondition("signed time expression (带符号时间条件)")
    atoms = [i for i, m in enumerate(matches)
             if m.lastgroup in _FILTERS or m.lastgroup in _COMPLEMENTS]
    if not atoms:
        for m in matches:
            # Declaration keywords such as "dual tests iff" are not formulas.
            if m[0].lower() in ("iff", "implies") and not _UNRESOLVED.intersection(text):
                continue
            if m.lastgroup in _REASONS:
                raise UnsupportedCondition(_REASONS[m.lastgroup])
        return text
    start, end = atoms[0], atoms[-1]
    if matches[-1].lastgroup == "and" and not text[matches[-1].end():].strip():
        raise UnsupportedCondition("missing operand after conjunction")
    # A keyword phrase can precede or follow the condition block. Non-whitespace
    # inside it must be consumed by the lexer, never dropped.
    while start and matches[start-1].lastgroup in ("left", "not"):
        if text[matches[start-1].end():matches[start].start()].strip():
            break
        start -= 1
    while end+1 < len(matches) and matches[end+1].lastgroup == "right":
        if text[matches[end].end():matches[end+1].start()].strip():
            break
        end += 1
    for m in matches[:start] + matches[end+1:]:
        if m.lastgroup in _REASONS:
            raise UnsupportedCondition(_REASONS[m.lastgroup])
    prefix, suffix = text[:matches[start].start()], text[matches[end].end():]
    if re.search(r"[+−*/^\-]\s*$", prefix) or re.match(r"\s*[+−*/^\-]", suffix):
        raise UnsupportedCondition("arithmetic outside a predicate")
    block = matches[start:end+1]
    if any(text[a.end():b.start()].strip() for a,b in zip(block, block[1:])):
        raise UnsupportedCondition("unknown operand between conditions")
    parts = ["and" if m.lastgroup == "comma" else m.lastgroup for m in block]
    filters = _constraints(parse_condition(parts))
    return prefix + " " + " ".join(sorted(filters)) + " " + suffix


def relations(text):
    # Remove one sentence-final period, never a decimal point before digits.
    text = re.sub(r"(?<=\d)\.\s*$", "", text)
    text = text.translate(str.maketrans("＞＜＝（），＆｜－＋", "><=(),&|-+"))
    text = re.sub(r"(?<=[a-zA-Z0-9πΩω)])!+$", "", text)
    text = re.sub(r"\\([A-Za-z]+)", lambda m: _SET_COMMANDS.get(m[1], m[0]), text)
    text = re.sub(r"\\(?:left|right|,|;|!|quad)(?![A-Za-z])", " ", text)
    text = text.replace("Ω", "Ω").replace(r"\(", "").replace(r"\)", "")
    text = re.sub(r"([Ωω])\s*\\\s*([Ωω])", r"\1∖\2", text)
    text = re.sub(r"\\?\{\s*\\?\}|空集", "∅", text)
    text = re.sub(r"!=|<>|≠|不等于|¬\s*=", "≠", text)
    text = text.replace("<=>", "⇔").replace("<=", "≤").replace(">=", "≥")
    # Preserve product structure before the term set merges repeated factors.
    text = re.sub(r"[⨯∗✕✖⨉]", "×", text)
    text = re.sub(r"(?<=[Ωω²2)])\s*[xX*·⋅]\s*(?=[ΩωL(])", "×", text)
    text = re.sub(_L2 + r"\s*×\s*" + _L2 + r"(?![0-9])", " ltwojointspace ", text)
    return text


_UNRESOLVED = set("∅≠=⊂⊆⊊⊃⊇⊋⊄⊈⊅⊉∈∉∋∌¬!~×∪∩∖⊗∧∨≤≥<>≮≯⊬∄")


def concepts(text, *, query=False):
    text = relations(text)
    if query:
        depth = 0
        for char in text:
            depth += (char == "(") - (char == ")")
            if depth < 0:
                raise UnsupportedCondition("unexpected closing parenthesis")
        if depth:
            raise UnsupportedCondition("missing closing parenthesis")
        text = conditions(text)
    else:
        # Free text, including catalog descriptions, need not be a formula.
        try:
            text = conditions(text)
        except UnsupportedCondition:
            pass
    operators = _UNRESOLVED.intersection(text)
    if query and operators:
        raise UnsupportedCondition("unrecognized relation " + " ".join(sorted(operators)))
    text = notation(text)
    text = re.sub(r"(?i)\bhum\s*方法", " HUM ", text)
    text = CHINESE.sub(lambda m: " " + ZH[m[0]] + " ", text)
    for pattern, replacement in PHRASES.items():
        text = re.sub(pattern, replacement, text, flags=re.I)
    # Retain untranslated terms and unrecognized Greek symbols as constraints.
    unknown = re.findall(r"[一-鿿]+|[Α-Ωα-ω]", text)
    return {ALIASES.get(t, t) for t in tokens(text) if t not in STOP} | set(unknown) | operators


@lru_cache(maxsize=1)
def guide():
    rows = {}
    for line in INDEX.with_name("docs").joinpath("questions.md").read_text().splitlines():
        if "](../API.md#" in line:
            en, zh, link, tags = (v.strip() for v in line.strip("|").split("|"))
            name = "PDEControl.Duality." + link.split("]")[0][1:]
            rows[name] = (concepts(en + " " + tags), en, zh)
    return rows


@lru_cache(maxsize=1)
def catalog():
    records = {}
    for line in INDEX.read_text().splitlines():
        r = json.loads(line)
        short = r["name"].split(".")[-1]
        fields = [short, r["summary"], " ".join(r["keywords"]), r["module"],
                  r["name"].rsplit(".", 1)[0], r["origin"], " ".join(r["source_context"])]
        groups = [concepts(field) for field in fields]
        if short == "probability_mean_iff_events":
            groups[2].add("expectation")
        if re.search(r"\b0 < T →", r["lean_type"]):
            groups[2].add("positivetime")
        if short in {"interior_heat_null", "interior_heat_cost", "interior_heat_weak_cost"}:
            groups[2].add("controlregion")
            for premise, tag in (("IsOpen ω →", "regionopen"), ("ω.Nonempty →", "regionnonempty"),
                                 ("ω ⊆ Set.Ioo 0 Real.pi →", "regioninrod")):
                if premise in r["lean_type"]:
                    groups[2].add(tag)
        # Module paths containing "Domain" also include abstract and interval results.
        # Only tag geometries supported by the declaration.
        if r["name"].startswith(("NoSlip.NS.", "NoSlip.Form.")):
            groups[2].add("spatialdomain")
        if short == "ScalarH1" or "unit interval" in r["summary"].lower():
            groups[2].add("unitinterval")
        if short in {"rodSpace", "RodGradient", "rod_closed", "heat_weak_iff",
                     "interior_heat_null", "interval_heat_null", "interior_heat_cost",
                     "interior_heat_weak_cost", "heat_null_iff_moments"}:
            groups[2].add("rodinterval")
        extra = guide().get(r["name"], (set(),))[0]
        records[r["name"]] = (r, groups, set.union(extra, *groups))
    return records


# Match whole questions only. Extra conditions must reach the condition parser.
_OBS = r"observability(?: inequality| estimate)?|可观测性(?:不等式|估计)?|能观性(?:不等式)?"
_CONTROL = r"(?:(?:null|zero|exact)[ -])?control(?:lability)?|(?:零|精确)?(?:能控性|可控性|控制)"
_SIDE = rf"(?:the )?(?:{_OBS}|{_CONTROL})"
_FORWARD = re.compile(
    rf"(?:由|从)?\s*({_SIDE})\s*(?:implies|imply|yields|gives|leads to|⇒|→|->|=>|推出|蕴含|得到|推导出|证明)\s*({_SIDE})")
_BACKWARD = re.compile(rf"({_SIDE}) (?:from|follows from|is implied by) ({_SIDE})")


def directed_application(query):
    text = " ".join(query.lower().split()).rstrip("?.？。")
    text = re.sub(r"^(?:please |how (?:can i |do we |to )?|does |can |prove |show |"
                  r"derive |deduce |that |请问|请|如何|证明|怎么)+", "", text)
    text = re.sub(r"^(?:hum(?: method)?|hilbert uniqueness method|希尔伯特唯一性方法)[:： ]+", "", text)
    match = _FORWARD.fullmatch(text)
    if match:
        premise, goal = match.groups()
    elif (match := _BACKWARD.fullmatch(text)):
        goal, premise = match.groups()
    else:
        return None
    forward = bool(re.fullmatch(_OBS, premise.removeprefix("the ")))
    if forward == bool(re.fullmatch(_OBS, goal.removeprefix("the "))):
        return None
    control = goal if forward else premise
    if re.search("null|zero|零|exact|精确", control):
        kind = "exact" if re.search("exact|精确", control) else "null"
        return kind + "_control_iff_observability", ".mpr" if forward else ".mp"
    return ("observability_implies_control" if forward else "control_implies_observability"), ""


def search(query):
    query = query.strip()
    entries = catalog()
    if query in entries:
        return [entries[query][0]]
    direction = directed_application(query)
    if direction:
        short, projection = direction
        name = "PDEControl.Duality." + short
        if projection:
            maps = "K" if short.startswith("exact_") else "S K"
            application = f"({name} {maps} hc){projection} h"
        else:
            application = f"{name} A B C hc h"
        return [dict(entries[name][0], application=application)]
    # Do not rank an unsupported implication as an unordered pair of topics.
    if (re.search(r"\b(?:imply|implies|implied)\b|推出|蕴含", query, re.I)
            and re.search(_OBS, query, re.I) and re.search(_CONTROL, query, re.I)):
        return []
    try:
        terms = concepts(query, query=True)
    except UnsupportedCondition:
        return []
    if not terms:
        return []
    matches = []
    for full, (record, groups, available) in entries.items():
        name = full.split(".")[-1]
        topic, en, zh = guide().get(full, (set(), "", ""))
        exact = query.lower() == name.lower() or query.rstrip("?？").lower() in (
            en.rstrip("?").lower(), zh.rstrip("？").lower())
        if not exact and not terms <= available:
            continue
        score = sum(w * len(terms & g) for w, g in zip([8, 4, 2, 1, 1, 1, 1], groups))
        if terms <= topic:
            score += 10
        # A bare space symbol should lead to the space before its graph predicates.
        if terms == {"hzero1"} and name == "rodSpace":
            score += 10
        # Prefer a general statement unless the request specifies the application.
        if "spatialdomain" in terms and (
            (full == "NoSlip.NS.Sobolev" and "h1" in terms) or
            (full == "NoSlip.NS.State" and "l2" in terms)
        ):
            score += 25
        if "domain" in terms and record["module"].startswith("PDEControl.Domain."):
            score += 10
        if "stokes" in groups[0] and "stokes" not in terms:
            score -= 18
        if {"zero", "trace"} <= terms and "zero" not in groups[0]:
            if "without a zero" in record["summary"]:
                continue
            if "zero normal trace" in record["summary"]:
                score += 12
        if name == "aubin_lions" and {"aubin", "lions"} <= terms and "l2" not in terms:
            score += 12
        if name == "linear_observation" and "selection" in terms:
            score += 15
        if name == "observability_iff_control" and terms in ({"hum"}, {"observation", "control"}):
            score += 20
        if name == "null_control_iff_observability" and terms == {"null", "control"}:
            score += 24
        if name == "interior_heat_null" and {"heat", "null"} <= terms:
            score += 16
        if "probability" in terms and name.startswith("probability_"):
            score += 20
        matches.append((query != name, -(score + 1000 * exact), full, record))
    return [row[-1] for row in sorted(matches)]


def external_search(query):
    ref = json.loads(INDEX.with_name("external-references.json").read_text())
    try:
        terms = concepts(query, query=True)
    except UnsupportedCondition:
        return
    results = []
    for row in json.loads(INDEX.with_name("external-sobolev.json").read_text()):
        fields = [row["name"], row["summary"], " ".join(row["keywords"]), row["module"]]
        groups = [concepts(field) for field in fields]
        if "domain" in groups[2] or "open set" in row["keywords"]:
            groups[2].add("spatialdomain")
        if terms and terms <= set.union(*groups):
            score = sum(w * len(terms & group) for w, group in zip([8, 4, 2, 1], groups))
            results.append((score, row))
    yield from (row for _, row in sorted(results, key=lambda pair: -pair[0]))
    shared = ref["title"] + " " + " ".join(ref["authors"])
    for item in ref["entries"]:
        if terms and terms <= concepts(shared+" "+item["name"]+" "+item["summary"]):
            source = ref["code"].replace("/tree/", "/blob/") + "/Carleman/Control/" + item["file"]
            yield dict(item, source=source, verification=ref["verification"], authors=ref["authors"],
                       paper=ref["paper"], port=ref["port"], formalization_author=ref["formalization_author"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", nargs="+")
    parser.add_argument("-n", type=int, default=5, choices=range(1, 1262), metavar="COUNT")
    parser.add_argument("--json", action="store_true", help="Print one complete JSON record per match")
    parser.add_argument("--type", action="store_true", help="Show implicit arguments and assumptions")
    parser.add_argument("--external", action="store_true", help="Search cited external results separately")
    args = parser.parse_args()
    if args.external and args.type:
        parser.error("--type is available for the local Lean catalog only")
    query = " ".join(args.query).strip()
    if args.external or (query not in catalog() and not directed_application(query)):
        try:
            concepts(query, query=True)
        except UnsupportedCondition as error:
            print(f"Unsupported condition / 暂不支持该条件 ({error}). Check the full Lean type.",
                  file=sys.stderr if args.json else sys.stdout)
            sys.exit(0)
    lookup = external_search if args.external else search
    results = list(lookup(query))[:args.n]
    for record in results:
        if args.json:
            print(json.dumps(record, ensure_ascii=False))
        else:
            if args.external:
                print(record["verification"], record["formalization_author"])
            print(record["name"], " — ", record["source"], sep="")
            print(record["summary"])
            if "application" in record:
                print("Use", record["application"])
            if args.type:
                print(record["lean_type"])
    if not results and not args.json:
        print("No reliable match in this index. Check notation and scope, or use a Lean declaration name.")
