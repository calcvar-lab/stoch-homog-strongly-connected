#!/usr/bin/env python3
"""One-off adaptation of build.sychev.py (the build of the Sychev visual paper, itself adapted from
calcvar-lab/membrane-det-positive) to the article "Stochastic homogenization of nonconvex singular
integrals in strongly connected sets". Writes build.py. Lean data: lean_map.json (made from the Lean sources: declarations and lines)."""
import re

s = open("build.sychev.py", encoding="utf-8").read()


def rep(a, b, n=1):
    global s
    c = s.count(a)
    assert c == n, (c, a[:100])
    s = s.replace(a, b)


def cut(a, b, new):
    """Replace s[index(a):index(b)] by new."""
    global s
    i = s.index(a)
    j = s.index(b, i)
    s = s[:i] + new + s[j:]


rep('''"""Build the visual companion of `paper/main.tex` ("Sychev's conjecture and Tonelli's partial
regularity for one-dimensional obstacle problems").''',
    '''"""Build the visual companion of the article "Stochastic homogenization of nonconvex singular
integrals in strongly connected sets" (O. Anza Hafsa, M. L. Leghmizi, J.-P. Mandallena).''')

# ---------------------------------------------------------------- paths
rep('''PROJECT = os.path.join(ROOT, "paper")
if not os.path.isdir(PROJECT):
    PROJECT = os.path.join(ROOT, "paper-public")
PAPER = "main"''', '''PROJECT = os.path.join(ROOT, "paper")  # paper/main.tex, main.aux, main.bbl
PAPER = "main"''')
rep('''LEAN_PROJECT = os.path.join(ROOT, "lean")
REGISTRY = os.path.join(LEAN_PROJECT, "REGISTRY.md")
LEAN_DIR = "https://github.com/calcvar-lab/Sychev-Conjecture/blob/main/lean"  # Lean files of the repository''',
    '''LEAN_DIR = "https://github.com/calcvar-lab/stoch-homog-strongly-connected/blob/main/lean"  # Lean files of the repository
LIB_URL = ("https://github.com/calcvar-lab/homogenization-beyond-convex-growth/blob/"
           "edaa82167e1a1fa5f16afe88b16b151bae2c8913/lean/")  # the library required by lakefile.toml''')
rep('''HYP_SECTION = "Subsect-setting"  # the subsection holding the list (H1)-(H2)''',
    '''HYP_SECTION = "Sect-Gamma-Lp(Oeps-O)-Cvg"  # the first subsection of the main results''')

# ---------------------------------------------------------------- environments and lists
rep('''STMT_ENVS = ["theorem", "proposition", "corollary", "lemma", "definition", "remark"]''',
    '''STMT_ENVS = ["theorem", "proposition", "corollary", "lemma", "definition", "remark"]
# hypotheses tracked as nodes: the labelled items of these lists (the lists local to one statement,
# (A), (M), (E_det), (R), (R^Z), stay in the text)
HYP_ENVS = ["HypComega", "HypC", "HypP", "HypCZ", "HypH", "HypI", "HypIZ", "HypE"]''')
i = s.index("LIST_LABELS = {")
j = s.index("NICK = {")
s = s[:i] + r'''LIST_LABELS = {  # enumitem lists of the preamble: math template of the label
    "HypComega": r"\mathrm{C}^\omega_{%d}", "HypA": r"\mathrm{A}_{%d}", "HypI": r"\mathrm{I}_{%d}",
    "HypAA": r"\widetilde{\mathrm{A}}_{%d}", "HypEdet": ["\\mathrm{E}_{\\rm det}"], "HypM": ["\\mathrm{M}"],
    "HypBB": r"\widehat{\mathrm{B}}_{%d}", "HypB": r"\mathrm{B}_{%d}", "HypR": r"\mathrm{R}_{%d}",
    "HypC": r"\mathrm{C}_{%d}", "HypW": r"\mathrm{W}_{%d}", "HypCZ": r"\mathrm{C}^{\mathpzc{Z}}_{%d}",
    "HypRZ": r"\mathrm{R}^{\mathpzc{Z}}_{%d}", "HypIZ": r"\mathrm{I}^{\mathpzc{Z}}_{%d}",
    "HypE": r"\mathrm{E}_{%d}", "HypG": r"\mathrm{G}_{%d}", "HypH": r"\mathrm{H}_{%d}",
    "HypHprime": r"\mathrm{H}'_{%d}", "HypP": ["\\mathrm{P}_\\Lambda"], "Hypa": r"\mathrm{a}_{%d}",
    "Hypaa": r"\widetilde{\mathrm{a}}_{%d}",
    "enumerate": "arabic", "itemize": "bullet", "description": "bullet",
}
''' + s[j:]

# ---------------------------------------------------------------- nicknames, main results, Lean
cut("NICK = {", "warnings = []", r'''NICK = {
    # hypotheses
    "HypComega1": "density of the perforated sets", "HypComega2": "uniform extension and locality",
    "HypC1": "(Cω₁) almost surely", "HypC2": "(Cω₂) almost surely", "HypC3": "p-coercivity of Wε",
    "HypC4": "p-growth of Wε", "HypC5": "liminf and limsup of the cell problems agree",
    "HypC6": "continuity in x of Wε through Λ", "HypP": "the property defining Λ",
    "HypCZ4": "p-growth of 𝒵Wε", "HypCZ5": "cell problems for 𝒵Wε agree",
    "HypH0": "holes bi-Lipschitz to a reference hole", "HypH1": "measurability of the holes",
    "HypI0": "stationarity of W", "HypI1": "p-coercivity of W", "HypI2": "p-growth of W",
    "HypI3": "p-Lipschitz continuity in ξ", "HypI4": "continuity in x through Λ",
    "HypIZ2": "p-growth of 𝒵W", "HypE1": "a(ω,·) ∈ Λ", "HypE2": "bounds on a",
    "HypE3": "stationarity of a", "HypE4": "conditions on h", "HypE7": "stationarity of W̃",
    "HypE8": "p-growth and coercivity of W̃", "HypE9": "continuity in x of W̃ through a",
    # Section 2
    "Remark-Locality": "Where locality is used", "Lemma-KM-density-condition": "Khruslov–Marchenko density condition",
    "remark-2.3": "Consistency with Khruslov–Marchenko", "Def-LpO-O-eps-cvg": "Lᵖ(Oε, O)-convergence",
    "Lemma-Uniqueness-LpO-O-eps-cvg": "Uniqueness of the limit", "Def-strong-connectedness": "p-strong connectedness",
    "Th-Compactness-wrt-LpO-Oeps-cvg": "Compactness", "Lemma-Poincare-Perforated": "Poincaré inequality in perforated cubes",
    "Def-Gamma-LpO-Oeps-cvg": "Almost sure Γ(Lᵖ(Oε, O))-convergence", "remark-2.10": "Lower semicontinuity of the Γ-limits",
    "Prop-Gamma-Cvg-Cvg-infimum": "Convergence of minimum problems", "remark-2.12": "Effect of the perforations",
    "ProPerTy-oF-Gamma-CVg": "Stability under the lsc envelope",
    # Section 3
    "MainResult-Prop1": "Lower bound", "MainResult-Prop2": "Upper bound",
    "Main-Gamma-CVG-Theorem": "Γ-convergence, p-growth", "Remark-Measurability-Th33": "Measurability used",
    "Def-Class-Lambda": "The class Λ", "Continuity-a.e.-implies-(P)": "Sufficient conditions for Λ",
    "Remark-Continuity-a.e.-implies-(P)-Weps": "Consequences of (C₆)",
    "Second-Main-Gamma-CVG-Theorem": "Γ-convergence, singular integrands",
    "Remark-on-H0": "Meaning of (H₀)", "remark-3.10": "The random perforated set E(ω)",
    "Lemma-Oeps-Properties": "Properties of the perforated domains", "Lemma-Random-Grid-Stationarity": "Stationarity of E",
    "Extension-Theorem": "Extension from a perforated cell", "Lemma-Cell-Extension": "(H₀) implies (C₂)",
    "Lemma-Random-Grid": "(H₀)–(H₁) imply (C₁)–(C₂)", "MainHomogenizatioN-TheoreM1": "Stochastic homogenization, p-growth",
    "Prop-Properties-Whom": "Properties of Wₕₒₘ", "remark-3.18": "Consequences of (I₄)",
    "Stochastic-Homog-Theorem": "Stochastic homogenization, singular integrands",
    "Remark-Properties-Whom-Sing": "Properties of Wₕₒₘ, singular case",
    # Section 4
    "SpEcIal-ReMArk-spt-mu": "Singular part of the limit measure", "RemaRk-StEp3-UppERbOUn-BiS": "Upper bound at a point",
    # Section 5
    "Coro-Stochastic-Homog-Theorem": "Application: determinant constraints", "Remark-Det-Constraint": "The constraint det ∇u ≠ 0",
    # Appendix
    "FonsecaProperties": "Properties of 𝒵L", "FonsecaPropertiesRemark": "The same with 𝒵̂L",
    "DacorognaTheorem": "𝒬L = 𝒵̂L = 𝒵L for finite L", "DacorognaTheorem-bis": "𝒬L = 𝒵L when 𝒵L is finite",
    "remark-A.5": "A generalization", "Appendix-Singular-relax-Theorem": "Relaxation of singular integrals",
    "Appendix-Remark-Equiv-Coercivity-ZL": "Coercivity of L and of 𝒵L", "VitaliEnvelopeDef": "The Vitali envelope",
    "Vitali-Envelope-Prop2": "Integral representation of the Vitali envelope", "Def-Subadditive-Process": "Subadditive processes",
    "AK-Subadd-Theorem": "Akcoglu–Krengel subadditive ergodic theorem", "BenBelgacem-lemma": "Ben Belgacem lemma",
    "Lemma-Finiteness-ZL-det": "Finiteness of 𝒵L under det ≠ 0", "Lemma-Measurability-ZW": "Measurability of 𝒵W",
    "Remark-Measurability-ZW": "Measurability of x ↦ 𝒵L(x, ξ + g(x))",
}
MAIN_RESULTS = ["Main-Gamma-CVG-Theorem", "Second-Main-Gamma-CVG-Theorem", "MainHomogenizatioN-TheoreM1",
                "Stochastic-Homog-Theorem", "Coro-Stochastic-Homog-Theorem"]

FIGURES = []  # no interactive figure: the three TikZ figures of the article are placed as images

# Lean declarations of each numbered statement: lean_map.json, read from the
# Lean sources (StochHomog/ and the library homogenization-beyond-convex-growth)
LEAN = {k: tuple(v) for k, v in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                            "lean_map.json"), encoding="utf-8")).items()}

''')

# ---------------------------------------------------------------- macros for KaTeX
rep('''        "\\\\then": "\\\\Rightarrow", "\\\\boldmath": "", "\\\\unboldmath": "",''',
    '''        "\\\\then": "\\\\Rightarrow", "\\\\boldmath": "", "\\\\unboldmath": "",
        "\\\\mathpzc": "\\\\mathcal", "\\\\Small": "", "\\\\modif": "", "\\\\eps": "\\\\varepsilon",
        "\\\\det": "{\\\\rm det}", "\\\\ell": "l",
        "\\\\limsup": "\\\\mathop{\\\\overline{\\\\lim}}", "\\\\liminf": "\\\\mathop{\\\\underline{\\\\lim}}",
        "\\\\dto": "\\\\rightrightarrows", "\\\\xrightharpoonup": "\\\\xrightarrow",
        "\\\\mint": "\\\\fint", "\\\\mmint": "\\\\fint", "\\\\Q": "Q_\\\\rho(x_0)",''')
rep('''    for k in ["\\\\rouge", "\\\\bleu", "\\\\com", "\\\\reallywidehat", "\\\\bfseries", "\\\\qedsymbol",
              "\\\\liminf", "\\\\limsup", "\\\\mlongmapsto", "\\\\medcup", "\\\\medcap"]:''',
    '''    for k in ["\\\\rouge", "\\\\bleu", "\\\\com", "\\\\reallywidehat", "\\\\bfseries", "\\\\qedsymbol",
              "\\\\liminf", "\\\\limsup", "\\\\mlongmapsto", "\\\\medcup", "\\\\medcap", "\\\\suppr",
              "\\\\mnote", "\\\\proofname", "\\\\appendixname", "\\\\theenumi", "\\\\labelenumi"]:''')

# ---------------------------------------------------------------- source preparation
rep('''    pre_nc = re.sub(r"\\\\newcommand\\{\\\\(Of|Og|Rv|Rh)\\}\\{[^\\n]*", "", pre_nc)
''', '')
cut("def prepare(body):", "\n\n\ndef ", r'''def prepare(body):
    r"""Normalize the source of this article for the converter: the red marks of the revision
    (\modif, modifblock, \suppr, \mnote) are removed, keeping the revised text."""
    def unwrap(body, cmd, keep=True):
        out, i = [], 0
        pat = re.compile(r"\\" + cmd + r"\s*\{")
        while True:
            m = pat.search(body, i)
            if not m:
                out.append(body[i:])
                return "".join(out)
            j = match_brace(body, m.end() - 1)
            out.append(body[i:m.start()] + (body[m.end():j] if keep else ""))
            i = j + 1
    body = unwrap(body, "modif")
    body = unwrap(body, "suppr", keep=False)
    body = re.sub(r"\\mnote\{[^{}]*\}\{[^{}]*\}", "", body)
    body = body.replace("\\begin{modifblock}", "").replace("\\end{modifblock}", "")
    body = re.sub(r"\\renewcommand\{\\(?:thesection|thesubsection|appendixname)\}\{(?:[^{}]|\{[^{}]*\})*\}", "", body)
    body = re.sub(r"\\begin\{multline(\*?)\}(.*?)\\end\{multline\1\}", r"\\begin{gather\1}\2\\end{gather\1}", body, flags=re.S)
    body = re.sub(r"\\Tiny\s*", "", body)
    body = re.sub(r"\\pmb\{(\$[^$]*\$)\}", r"\\textbf{\1}", body)
    body = re.sub(r"\\needspace\{[^}]*\}|\\FloatBarrier|\\phantomsection|\\newpage|\\clearpage", "", body)
    body = re.sub(r"\\(?:begin|end)\{appendices\}|\\renewcommand\{\\appendixname\}\{\}|"
                  r"\\addappheadtotoc|\\appendixpage", "", body)
    # {\bf ...} -> \textbf{...}, {\sf ...} -> \textsf{...}, {\em ...} -> \emph{...}, outside math
    for cmd, new in (("bf", "textbf"), ("sf", "textsf"), ("em", "emph"), ("it", "textit")):
        out = []
        i = 0
        pat = re.compile(r"\{\\" + cmd + r"(?![A-Za-z])\s*")
        while True:
            m = pat.search(body, i)
            if not m:
                out.append(body[i:])
                break
            j = match_brace(body, m.start())
            out.append(body[i:m.start()] + "\\" + new + "{" + body[m.end():j] + "}")
            i = j + 1
        body = "".join(out)
    # eqnarray -> align (the middle column of eqnarray becomes part of the right column)
    def eqn(m):
        rows = m.group(2).split("\\\\")
        rows = [re.sub(r"&\s*([^&]*?)\s*&", r"&\1", r, count=1) for r in rows]
        env = "align" + m.group(1)
        return "\\begin{%s}" % env + "\\\\".join(rows) + "\\end{%s}" % env
    body = re.sub(r"\\begin\{eqnarray(\*?)\}(.*?)\\end\{eqnarray\1\}", eqn, body, flags=re.S)
    return body''')

# ---------------------------------------------------------------- aux labels of the hypotheses
rep('''    # the hypotheses and the symmetries, renamed as in prepare()
    for old, new, tex in (("HypH1", "H1", r"$(\\mathrm{H}_1)$"), ("HypH2", "H2", r"$(\\mathrm{H}_2)$"),
                          ("HypOf", "Of", r"$(\\mathrm{O}_f)$"), ("HypOg", "Og", r"$(\\mathrm{O}_g)$"),
                          ("HypS1", "HypS1", r"$(\\mathrm{R}_{\\rm v})$"), ("HypS2", "HypS2", r"$(\\mathrm{R}_{\\rm h})$")):
        if old in labels:
            labels[new] = dict(labels[old], num=tex)
''', '''    # the labels of the items of the hypothesis lists: "{\\sf ({C}$_1$)}" -> $(\\mathrm{C}_1)$
    for k, v in labels.items():
        if "\\\\sf" in v["num"]:
            labels[k] = dict(v, num="$" + hyp_tex(v["num"]) + "$")
''')
rep('''def prepare(body):''', r'''def hyp_tex(raw):
    r"""KaTeX form of the aux number of a hypothesis: {\sf ({C}$^\omega _1$)} -> (\mathrm{C}^\omega_1)."""
    t = re.sub(r"\\sf\s*", "", raw).replace("$", "").replace(" ", "")
    t = re.sub(r"\\mathpzc\{?Z\}?", r"\\mathcal{Z}", t)
    t = re.sub(r"\(\{([A-Za-z])\}", r"(\\mathrm{\1}", t)          # ({C}...
    t = re.sub(r"\(\{([A-Za-z])(_[^}]*)\}\)", r"(\\mathrm{\1}\2)", t)  # ({P_\Lambda})
    t = re.sub(r"\(([A-Za-z])\)", r"(\\mathrm{\1})", t)            # (M)
    t = t.replace("\\rm", "\\rm ")
    t = re.sub(r"^\{+", "", t)
    t = re.sub(r"\}+$", "", t)
    return t


SUB = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")


def hyp_short(tex):
    r"""Plain text form of a hypothesis: (\mathrm{C}^\omega_1) -> (Cω₁), (\mathrm{C}^{\mathscr{Z}}_4) -> (C𝒵₄)."""
    t = tex.replace("\\mathcal{Z}", "𝒵").replace("\\omega", "ω").replace("\\Lambda", "Λ")
    t = re.sub(r"_\{?(\d)\}?", lambda m: m.group(1).translate(SUB), t)
    t = re.sub(r"\\mathrm\{([A-Za-z])\}", r"\1", t)
    t = t.replace("_", "").replace("^", "").replace("{", "").replace("}", "").replace("\\rm", "")
    return t.replace(" ", "")


def prepare(body):''')

# ---------------------------------------------------------------- sections: starred, appendix
rep('''    appendix_pos = body.find("\\\\appendix")
    for m in re.finditer(r"\\\\(section|subsection)\\*?\\{", body):''',
    '''    appendix_pos = body.find("\\\\appendix")
    if appendix_pos == -1:
        appendix_pos = body.find("\\\\section{Auxiliary results}")
        appendix_pos = appendix_pos - 1 if appendix_pos > 0 else -1
    for m in re.finditer(r"\\\\(section|subsection)(\\*?)\\{", body):''')
rep('''        events.append((m.start(), m.group(1), {"title": title, "label": lab, "end": k}))''',
    '''        events.append((m.start(), m.group(1), {"title": title, "label": lab, "end": k,
                                               "star": m.group(2) == "*"}))''')
rep('''        if kind == "section":
            if appendix_pos != -1 and pos > appendix_pos and not in_app:
                in_app = True
                sec_n = 0
            sec_n += 1''', '''        if kind == "section" and d.get("star"):
            sid = d["label"] or "sec-" + re.sub(r"[^A-Za-z]+", "-", d["title"]).strip("-")
            cur_sec = {"id": sid, "num": "", "title": d["title"], "level": 1, "start": d["end"],
                       "pos": pos, "parent": None}
            sections.append(cur_sec)
            cur_sub = None
            continue
        if kind == "section":
            if appendix_pos != -1 and pos > appendix_pos and not in_app:
                in_app = True
                sec_n = 0
            sec_n += 1''')

# ---------------------------------------------------------------- hypotheses as nodes
cut("    # hypotheses as nodes:", "    # attach proofs", r'''    # hypotheses as nodes: the labelled items of the lists HYP_ENVS
    hyp_ids = []
    hyp_spans = []
    sec_spans0 = sorted(sections, key=lambda s: s["pos"])
    for m in re.finditer(r"\\begin\{(" + "|".join(HYP_ENVS) + r")\}", body):
        env = m.group(1)
        a, b = find_env_end(body, env, m.end())
        _, k0 = read_opt(body, m.end())
        sec = None
        for s0 in sec_spans0:
            if s0["pos"] <= m.start():
                sec = s0["id"]
        for it in top_items(body[k0:a]):
            lab = re.match(r"\s*\\label\{([^}]*)\}", it)
            if not lab:
                continue
            hid = lab.group(1)
            tex = re.sub(r"^\$|\$$", "", labels[hid]["num"])
            nodes[hid] = {"id": hid, "kind": "hypothesis", "num": str(len(hyp_ids) + 1), "opt": None,
                          "label": hid, "body": it[lab.end():], "short": hyp_short(tex), "tex": tex,
                          "section": sec, "pos": m.start(), "end": b}
            hyp_ids.append(hid)
        hyp_spans.append((m.start(), b))

''')
rep('''        if kind == "hypothesis":
            short = n["short"]
            display = short''', '''        if kind == "hypothesis":
            short = n["short"]
            display = conv.mathspan(n["tex"])''')

# ---------------------------------------------------------------- Lean: library files as links
rep('''        lean[key] = {"status": st, "decls": [d["name"] for d in decls],''',
    '''        for d in decls:
            if d["file"].startswith("lib:"):
                d["label"] = "homogenization/" + d["file"][4:]
                d["file"] = LIB_URL + d["file"][4:]
        lean[key] = {"status": st, "decls": [d["name"] for d in decls],''')

# ---------------------------------------------------------------- output
rep('''    title = plain(title_tex.replace("--", "–").replace(r"\\det\\nabla u>0", "det ∇u > 0"), bib)''',
    '''    title = plain(title_tex.replace("--", "–"), bib)''')
rep('''"pdf": "article.pdf",''', '''"pdf": "article.pdf",''')
rep('''        "repo": "https://github.com/calcvar-lab/Sychev-Conjecture",''',
    '''        "repo": "https://github.com/calcvar-lab/stoch-homog-strongly-connected", "leanMain": "StochHomog.lean",''')

# lists: label=... options of enumerate
rep('''            m = re.search(r"start=(\\d+)", opt)
            if m:
                start = int(m.group(1))''', '''            m = re.search(r"start=(\\d+)", opt)
            if m:
                start = int(m.group(1))
            m = re.search(r"label=\\{?\\(?\\\\(roman|alph|arabic)\\*", opt)
            if m:
                kind = {"roman": "roman", "alph": "alpha", "arabic": "arabic"}[m.group(1)]''')

# accents of the bibliography
rep('''                                "~": {"n": "ñ"}}[cmd].get(arg.strip("{}"), arg))''',
    '''                                "~": {"n": "ñ"}, "u": {"g": "ğ", "a": "ă"}}[cmd].get(arg.strip("{}"), arg))''')
rep('''                if cmd in ("'", '"', "^", "`", "~", "v"):''', '''                if cmd == "i":
                    buf.append("ı")
                    i = j
                    continue
                if cmd in ("'", '"', "^", "`", "~", "v", "u"):''')

open("build.py", "w", encoding="utf-8").write(s)
print("build.py written")
