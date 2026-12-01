#!/usr/bin/env python3
"""Build the visual companion of the article "Stochastic homogenization of nonconvex singular
integrals in strongly connected sets" (O. Anza Hafsa, M. L. Leghmizi, J.-P. Mandallena).

Reads the source of the paper in ../../paper (main.tex and the files it inputs, main.aux for the
numbers, main.bbl for the bibliography), and ../../lean/REGISTRY.md (Lean status). Writes ../data.js,
consumed by ../js/*.js. All formulas are rendered ahead of time with KaTeX, run by Node or, if Node
is absent, by macOS's JavaScriptCore (`jsc`); rendering errors are reported. The interactive figures
(js/figures.js) are placed in the text by FIGURES below; their captions are LaTeX, converted here.
"""
import json
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SITE = os.path.dirname(HERE)
ROOT = os.path.dirname(SITE)  # the folder holding paper/ (or paper-public/), visual-paper/ and lean/
PROJECT = os.path.join(ROOT, "paper")  # paper/main.tex, main.aux, main.bbl
PAPER = "main"
TEX = os.path.join(PROJECT, PAPER + ".tex")
AUX = os.path.join(PROJECT, PAPER + ".aux")
LEAN_DIR = "https://github.com/calcvar-lab/stoch-homog-strongly-connected/blob/main/lean"  # Lean files of the repository
LIB_URL = ("https://github.com/calcvar-lab/homogenization-beyond-convex-growth/blob/"
           "edaa82167e1a1fa5f16afe88b16b151bae2c8913/lean/")  # the library required by lakefile.toml
BBL = os.path.join(PROJECT, PAPER + ".bbl")
HYP_SECTION = "Sect-Gamma-Lp(Oeps-O)-Cvg"  # the first subsection of the main results
JSC = "/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc"


def js_engine():
    """The JavaScript engine that runs render.js: $VP_JS if set, else Node, else macOS jsc."""
    engine = os.environ.get("VP_JS") or shutil.which("node")
    if engine:
        return engine
    if os.path.exists(JSC):
        return JSC
    sys.exit("build.py needs Node (https://nodejs.org) or macOS JavaScriptCore to run KaTeX")

STMT_ENVS = ["theorem", "proposition", "corollary", "lemma", "definition", "remark"]
# hypotheses tracked as nodes: the labelled items of these lists (the lists local to one statement,
# (A), (M), (E_det), (R), (R^Z), stay in the text)
HYP_ENVS = ["HypComega", "HypC", "HypP", "HypCZ", "HypH", "HypI", "HypIZ", "HypE"]
ENV_NAME = {"theorem": "Theorem", "proposition": "Proposition", "corollary": "Corollary",
            "lemma": "Lemma", "definition": "Definition", "remark": "Remark"}
LIST_LABELS = {  # enumitem lists of the preamble: math template of the label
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
NICK = {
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

warnings = []


def warn(msg):
    warnings.append(msg)


# ---------------------------------------------------------------- low-level parsing helpers

def strip_comments(s):
    out = []
    for line in s.split("\n"):
        i = 0
        cut = None
        while i < len(line):
            c = line[i]
            if c == "\\":
                i += 2
                continue
            if c == "%":
                cut = i
                break
            i += 1
        out.append(line if cut is None else line[:cut])
    return "\n".join(out)


def match_brace(s, i, open_="{", close="}"):
    """s[i] == open_; return index of the matching close."""
    depth = 0
    j = i
    while j < len(s):
        c = s[j]
        if c == "\\":
            j += 2
            continue
        if c == open_:
            depth += 1
        elif c == close:
            depth -= 1
            if depth == 0:
                return j
        elif open_ == "[" and c == "{":
            j = match_brace(s, j) + 1
            continue
        j += 1
    raise ValueError("unbalanced %s at %d: %r" % (open_, i, s[i:i + 80]))


def read_group(s, i):
    """Skip spaces; if s[i] == '{' return (content, end_index_after)."""
    while i < len(s) and s[i] in " \t\n":
        i += 1
    if i < len(s) and s[i] == "{":
        j = match_brace(s, i)
        return s[i + 1:j], j + 1
    # single token argument
    if i < len(s) and s[i] == "\\":
        m = re.match(r"\\[A-Za-z]+|\\.", s[i:])
        return m.group(0), i + len(m.group(0))
    return s[i:i + 1], i + 1


def read_opt(s, i):
    j = i
    while j < len(s) and s[j] in " \t":
        j += 1
    if j < len(s) and s[j] == "[":
        k = match_brace(s, j, "[", "]")
        return s[j + 1:k], k + 1
    return None, i


def find_env_end(s, name, start):
    """start is just after \\begin{name}; return (end_of_body, after_end)."""
    pat = re.compile(r"\\(begin|end)\{" + re.escape(name) + r"\}")
    depth = 1
    for m in pat.finditer(s, start):
        depth += 1 if m.group(1) == "begin" else -1
        if depth == 0:
            return m.start(), m.end()
    raise ValueError("unterminated env " + name)


# ---------------------------------------------------------------- aux, bbl, macros

def parse_aux():
    if not os.path.exists(AUX):
        sys.exit("no " + AUX + ": compile the article in ../paper first (pdflatex, bibtex, pdflatex)")
    labels = {}
    for line in open(AUX, encoding="utf-8", errors="replace"):
        if not line.startswith("\\newlabel{"):
            continue
        i = len("\\newlabel")
        key, i = read_group(line, i)
        body, _ = read_group(line, i)
        parts = []
        j = 0
        while j < len(body):
            if body[j] == "{":
                k = match_brace(body, j)
                parts.append(body[j + 1:k])
                j = k + 1
            else:
                j += 1
        if len(parts) >= 4:
            labels[key] = {"num": parts[0], "page": parts[1], "anchor": parts[3]}
    return labels


def parse_bbl():
    """The bibliography is the `thebibliography` environment of main.bbl, made by BibTeX."""
    if not os.path.exists(BBL):
        sys.exit("no " + BBL + ": run pdflatex and bibtex in ../paper first")
    s = strip_comments(open(BBL, encoding="utf-8", errors="replace").read())
    items = {}
    for m in re.finditer(r"\\bibitem\[([^\]]*)\]\{([^}]*)\}(.*?)(?=\\bibitem|\\end\{thebibliography\})",
                         s, re.S):
        alpha, key, text = m.group(1), m.group(2), m.group(3)
        alpha = re.sub(r"\{\\`([A-Za-z])\}", lambda x: {"E": "È", "e": "è"}.get(x.group(1), x.group(1)), alpha)
        items[key] = {"alpha": alpha.replace("{", "").replace("}", ""), "tex": text.strip()}
    return items


def expand_inputs(tex, folder):
    """Replace each \\input{file} by the content of folder/file.tex."""
    def one(m):
        f = os.path.join(folder, m.group(1))
        if not f.endswith(".tex"):
            f += ".tex"
        return open(f, encoding="utf-8").read()
    return re.sub(r"^\\input\{([^}]*)\}", one, tex, flags=re.M)


def parse_macros(pre):
    macros = {}
    for m in re.finditer(r"\\def\\([A-Za-z]+)\s*\{", pre):
        j = match_brace(pre, m.end() - 1)
        macros["\\" + m.group(1)] = pre[m.end():j]
    for m in re.finditer(r"\\(?:newcommand|renewcommand|DeclareRobustCommand)\*?\s*\{?\\([A-Za-z]+)\}?"
                         r"(?:\[(\d)\])?\s*\{", pre):
        j = match_brace(pre, m.end() - 1)
        macros["\\" + m.group(1)] = pre[m.end():j]
    for m in re.finditer(r"\\DeclareMathOperator\{\\([A-Za-z]+)\}\{(.*?)\}\s*$", pre, re.M):
        macros["\\" + m.group(1)] = r"\operatorname{" + m.group(2).strip("{}") + "}"
    # KaTeX-specific replacements and removals
    for k in ["\\rouge", "\\bleu", "\\com", "\\reallywidehat", "\\bfseries", "\\qedsymbol",
              "\\liminf", "\\limsup", "\\mlongmapsto", "\\medcup", "\\medcap", "\\suppr",
              "\\mnote", "\\proofname", "\\appendixname", "\\theenumi", "\\labelenumi"]:
        macros.pop(k, None)
    macros.update({
        "\\mathds": "\\mathbb", "\\mathbbm": "\\mathbb", "\\reallywidehat": "\\widehat",
        "\\fint": "\\mathop{\\rlap{\\hspace{0.18em}\\raisebox{0.05em}{$-$}}\\int}\\nolimits",
        "\\ind": "\\mathbf{1}", "\\mlongmapsto": "\\longmapsto", "\\phi": "\\varphi",
        "\\medcup": "\\bigcup", "\\medcap": "\\bigcap", "\\qedhere": "",
        "\\BM": "{\\mathcal{H}_{\\rm om}}", "\\swto": "\\overset{*}{\\rightharpoonup}",
        "\\niton": "\\not\\ni", "\\jk": "\\operatorname{P_k}",
        "\\then": "\\Rightarrow", "\\boldmath": "", "\\unboldmath": "",
        "\\mathpzc": "\\mathcal", "\\Small": "", "\\modif": "", "\\eps": "\\varepsilon",
        "\\det": "{\\rm det}", "\\ell": "l",
        "\\limsup": "\\mathop{\\overline{\\lim}}", "\\liminf": "\\mathop{\\underline{\\lim}}",
        "\\dto": "\\rightrightarrows", "\\xrightharpoonup": "\\xrightarrow",
        "\\mint": "\\fint", "\\mmint": "\\fint", "\\Q": "Q_\\rho(x_0)",
    })
    return macros


# ---------------------------------------------------------------- registry (Lean status)

STATUS_MAP = [  # prefixes of the status column of REGISTRY.md
    ("counterpart proved", "partial"),
    ("proved", "proved"),
    ("not formalized", "none"),
]
STATUS_OVERRIDE = {}
STATUS_TEXT = {
    "proved": "Proved in Lean",
    "def": "Definition formalized",
    "comment": "Not formalized (comment)",
    "conditional": "Proved in Lean under cited results",
    "partial": "Lean counterpart proved (statement differs)",
    "started": "Statements formalized; proofs in progress",
    "cited": "Cited hypothesis",
    "none": "Not formalized in this form",
}


def parse_registry():
    rows = []
    for line in open(REGISTRY, encoding="utf-8"):
        if not line.startswith("| ") or line.startswith("| Label") or line.startswith("| ---"):
            continue
        cols = [c.strip() for c in line.strip().strip("|").split(" | ")]
        if len(cols) < 4:
            continue
        cols += [""] * (5 - len(cols))  # tolerate a row with a missing cost column
        rows.append(cols)
    return rows


def status_of(text):
    for key, val in STATUS_MAP:
        if text.startswith(key):
            return val
    return None


def decls_of(col):
    names = re.findall(r"`([^`]+)`", col)
    links = re.findall(r"\[`([A-Za-z0-9]+\.lean)`\]\(((?:MembraneDetPos|BenBelgacemBennequin|Det3D2D|Homogenization)/[^)]+)\)", col)
    files = [base for base, _ in links]
    names = [n for n in names if not n.endswith(".lean") and n not in files
             and not re.match(r"^[a-z]+:[A-Za-z-]+$", n)]
    return names[:14], sorted(set(path for _, path in links))


# ---------------------------------------------------------------- LaTeX -> HTML

class Converter:
    def __init__(self, labels, bib, owner_of):
        self.labels = labels
        self.bib = bib
        self.owner_of = owner_of  # label -> (kind, id)
        self.math = []  # list of [tex, display]

    # --- refs
    def ref_tex(self, key):
        """Return the math (KaTeX) form of a reference number, or None for plain text."""
        lab = self.labels.get(key)
        if not lab:
            warn("unknown ref " + key)
            return None, "??"
        raw = lab["num"]
        if "$" in raw:
            t = raw.replace("$", "")
            return t, None
        txt = re.sub(r"\\rm\s*", "", raw)
        txt = txt.replace("{", "").replace("}", "").strip()
        return None, txt

    def mathspan(self, tex, display=False):
        self.math.append([tex, display])
        return "\x00M%d\x00" % (len(self.math) - 1)

    def ref_html(self, key, paren=False):
        t, txt = self.ref_tex(key)
        inner = self.mathspan(t) if t is not None else esc(txt)
        if paren:
            inner = "(" + inner + ")"
        kind, target = self.owner_of.get(key, ("none", ""))
        return ('<a class="ref" href="#" data-goto="%s" data-kind="%s" data-label="%s">%s</a>'
                % (esc(target), kind, esc(key), inner))

    def ref_in_math(self, key, paren=False):
        t, txt = self.ref_tex(key)
        s = t if t is not None else r"\text{%s}" % txt
        return "(" + s + ")" if paren else s

    def cite_html(self, keys, opt):
        parts = []
        for k in [k.strip() for k in keys.split(",")]:
            b = self.bib.get(k)
            if not b:
                warn("unknown cite " + k)
                parts.append(esc(k))
                continue
            parts.append('<a class="cite" href="#" data-bib="%s">%s</a>' % (esc(k), esc(b["alpha"])))
        s = ", ".join(parts)
        if opt:
            s += ", " + self.text(opt)
        return "[" + s + "]"

    # --- math
    def prep_math(self, m):
        m = re.sub(r"\\eqref\{([^}]*)\}", lambda x: self.ref_in_math(x.group(1), True), m)
        m = re.sub(r"\\ref\{([^}]*)\}", lambda x: self.ref_in_math(x.group(1)), m)
        m = re.sub(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}",
                   lambda x: r"\text{[%s]}" % ", ".join(self.bib.get(k.strip(), {"alpha": k})["alpha"]
                                                        for k in x.group(1).split(",")), m)
        m = m.replace(r"\nonumber", r"\notag").replace(r"\qedhere", "").replace(r"\mbox{}", "")
        m = re.sub(r"\\(rouge|bleu)\{", "{", m)
        return m

    def display(self, env, body):
        """Return HTML for a display environment."""
        star = env.endswith("*")
        base = env.rstrip("*")
        labels_here = re.findall(r"\\label\{([^}]*)\}", body)
        anchor = ' id="lbl-%s"' % esc(labels_here[0]) if labels_here else ""
        if base in ("equation", "displaymath", "bracket"):
            tex = body
            if not star and base == "equation":
                if labels_here and r"\tag" not in tex:
                    num = self.labels.get(labels_here[0], {}).get("num", "")
                    tex = re.sub(r"\\label\{[^}]*\}", "", tex) + r"\tag{%s}" % num
                else:
                    tex = re.sub(r"\\label\{[^}]*\}", "", tex)
            else:
                tex = re.sub(r"\\label\{[^}]*\}", "", tex)
            tex = self.prep_math(tex.strip())
        else:  # align / gather families
            rows = re.split(r"\\\\", body)
            out_rows = []
            for r in rows:
                labs = re.findall(r"\\label\{([^}]*)\}", r)
                r = re.sub(r"\\label\{[^}]*\}", "", r)
                if not star and r.strip():
                    if labs and r"\tag" not in r:
                        r += r"\tag{%s}" % self.labels.get(labs[0], {}).get("num", "")
                    elif r"\tag" not in r and r"\notag" not in r and r"\nonumber" not in r:
                        r += r"\notag"
                out_rows.append(r)
            inner = "\\\\".join(out_rows)
            tex = self.prep_math(r"\begin{%s*}%s\end{%s*}" % (base, inner, base) if star or True else "")
            if not star:
                tex = self.prep_math(r"\begin{%s}%s\end{%s}" % (base, inner, base))
        # every label of a multi-line display gets an anchor, not only the first one
        extra = "".join('<span class="anchor" id="lbl-%s"></span>' % esc(l) for l in labels_here[1:])
        return '<div class="dmath"%s>%s%s</div>' % (anchor, extra, self.mathspan(tex, True))

    # --- text
    def text(self, s):
        """Convert a LaTeX text fragment (may contain math, lists, displays) to HTML."""
        out = []
        i = 0
        n = len(s)
        buf = []

        def flush():
            if buf:
                out.append(esc_text("".join(buf)))
                buf.clear()

        while i < n:
            c = s[i]
            if c == "$":
                flush()
                if s.startswith("$$", i):
                    j = s.index("$$", i + 2)
                    out.append(self.display("bracket", s[i + 2:j]))
                    i = j + 2
                else:
                    j = i + 1
                    while s[j] != "$":
                        j += 2 if s[j] == "\\" else 1
                    out.append(self.mathspan(self.prep_math(s[i + 1:j])))
                    i = j + 1
                continue
            if c == "\\":
                m = re.match(r"\\([A-Za-z]+\*?|.)", s[i:])
                cmd = m.group(1)
                j = i + len(m.group(0))
                if cmd == "[":
                    flush()
                    k = s.index("\\]", j)
                    out.append(self.display("bracket", s[j:k]))
                    i = k + 2
                    continue
                if cmd == "(":
                    flush()
                    k = s.index("\\)", j)
                    out.append(self.mathspan(self.prep_math(s[j:k])))
                    i = k + 2
                    continue
                if cmd == "begin":
                    flush()
                    env, j = read_group(s, j)
                    if env in ("equation", "equation*", "align", "align*", "gather", "gather*",
                               "multline", "multline*", "alignat", "alignat*"):
                        a, b = find_env_end(s, env, j)
                        out.append(self.display(env, s[j:a]))
                        i = b
                        continue
                    if env in STMT_ENVS:
                        # a statement stated inside a proof: its own paragraph, without its
                        # optional title, so that the page can rebuild it as a statement block
                        a, b = find_env_end(s, env, j)
                        _, k = read_opt(s, j)
                        out.append("\n\n" + self.text(s[k:a]) + "\n\n")
                        i = b
                        continue
                    if env == "lstlisting":
                        a, b = find_env_end(s, env, j)
                        out.append('<pre class="code"><code>%s</code></pre>' % esc_text(s[j:a].strip("\n")))
                        i = b
                        continue
                    if env in LIST_LABELS:
                        a, b = find_env_end(s, env, j)
                        out.append(self.list_html(env, s[j:a]))
                        i = b
                        continue
                    if env == "cases":
                        warn("text-mode cases")
                    a, b = find_env_end(s, env, j)
                    out.append(self.text(s[j:a]))
                    i = b
                    continue
                if cmd in ("ref", "eqref"):
                    flush()
                    key, j = read_group(s, j)
                    out.append(self.ref_html(key, paren=(cmd == "eqref")))
                    i = j
                    continue
                if cmd == "cite":
                    flush()
                    opt, j = read_opt(s, j)
                    keys, j = read_group(s, j)
                    out.append(self.cite_html(keys, opt))
                    i = j
                    continue
                if cmd == "label":
                    flush()
                    key, j = read_group(s, j)
                    out.append('<span class="anchor" id="lbl-%s"></span>' % esc(key))
                    i = j
                    continue
                if cmd in ("emph", "textit", "em"):
                    flush()
                    if cmd == "em":
                        i = j
                        continue
                    arg, j = read_group(s, j)
                    out.append("<em>" + self.text(arg) + "</em>")
                    i = j
                    continue
                if cmd == "url":
                    flush()
                    arg, j = read_group(s, j)
                    out.append('<a class="url" href="%s" rel="noopener">%s</a>' % (esc(arg), esc(arg)))
                    i = j
                    continue
                if cmd == "lean":
                    flush()
                    arg, j = read_group(s, j)
                    out.append("<code>" + esc_text(arg) + "</code>")
                    i = j
                    continue
                if cmd == "texttt":
                    flush()
                    arg, j = read_group(s, j)
                    out.append("<code>" + self.text(arg) + "</code>")
                    i = j
                    continue
                if cmd in ("textbf",):
                    flush()
                    arg, j = read_group(s, j)
                    out.append("<strong>" + self.text(arg) + "</strong>")
                    i = j
                    continue
                if cmd in ("textrm", "text", "mbox", "textsf", "textup", "textnormal", "rouge",
                           "bleu", "ensuremath", "rev", "boldmath", "hbox"):
                    if cmd == "boldmath":
                        i = j
                        continue
                    flush()
                    arg, j = read_group(s, j)
                    out.append(self.text(arg))
                    i = j
                    continue
                if cmd == "texorpdfstring":
                    flush()
                    a1, j = read_group(s, j)
                    _, j = read_group(s, j)
                    out.append(self.text(a1))
                    i = j
                    continue
                if cmd in ("com", "footnote"):
                    flush()
                    arg, j = read_group(s, j)
                    if cmd == "footnote":
                        out.append('<span class="fn">(' + self.text(arg) + ")</span>")
                    i = j
                    continue
                if cmd in ("textcolor", "color"):
                    _, j = read_group(s, j)
                    i = j
                    continue
                if cmd in ("rm", "bf", "noindent", "medskip", "smallskip", "bigskip", "qedhere",
                           "newblock", "maketitle", "it", "small", "footnotesize", "normalsize",
                           "centering", "hfill", "par", "relax", "indent", "allowbreak",
                           "nobreak", "newline", "linebreak", "displaystyle", "appendix",
                           "begingroup", "endgroup", "raggedright", "sloppy", "unboldmath",
                           "sc", "sf", "em", "tableofcontents"):
                    if cmd in ("medskip", "bigskip", "par"):
                        buf.append("\n\n")
                    i = j
                    continue
                if cmd == "S":
                    buf.append("§")
                    i = j
                    continue
                if cmd in ("dots", "ldots"):
                    buf.append("…")
                    i = j
                    continue
                if cmd == "item":
                    i = j
                    continue
                if cmd == "qed":
                    buf.append(" ∎")
                    i = j
                    continue
                if cmd == "i":
                    buf.append("ı")
                    i = j
                    continue
                if cmd in ("'", '"', "^", "`", "~", "v", "u"):
                    arg, j = read_group(s, j)
                    buf.append({"'": {"e": "é", "E": "É", "a": "á", "o": "ó", "i": "í"},
                                '"': {"o": "ö", "u": "ü", "a": "ä", "e": "ë"},
                                "^": {"i": "î", "\\i": "î", "e": "ê", "o": "ô", "a": "â"},
                                "`": {"e": "è", "a": "à", "E": "È"}, "v": {"s": "š", "c": "č", "z": "ž"},
                                "~": {"n": "ñ"}, "u": {"g": "ğ", "a": "ă"}}[cmd].get(arg.strip("{}"), arg))
                    i = j
                    continue
                if cmd in ("&", "%", "_", "#", "{", "}", "$"):
                    buf.append(cmd)
                    i = j
                    continue
                if cmd == ",":
                    buf.append("\u2009")
                    i = j
                    continue
                if cmd in (" ", "\\"):
                    buf.append(" ")
                    i = j
                    continue
                if cmd == "Gamma":
                    buf.append("Γ")
                    i = j
                    continue
                warn("text command \\" + cmd)
                i = j
                continue
            if c == "~":
                buf.append("\u00a0")
                i += 1
                continue
            if c in "{}":
                i += 1
                continue
            if s.startswith("---", i):
                buf.append("—")
                i += 3
                continue
            if s.startswith("--", i):
                buf.append("–")
                i += 2
                continue
            if s.startswith("``", i):
                buf.append("“")
                i += 2
                continue
            if s.startswith("''", i):
                buf.append("”")
                i += 2
                continue
            buf.append(c)
            i += 1
        flush()
        return "".join(out)

    def list_html(self, env, body):
        kind = LIST_LABELS[env]
        start = 1
        opt, k = read_opt(body, 0)
        if opt:
            m = re.search(r"start=(\d+)", opt)
            if m:
                start = int(m.group(1))
            m = re.search(r"label=\{?\(?\\(roman|alph|arabic)\*", opt)
            if m:
                kind = {"roman": "roman", "alph": "alpha", "arabic": "arabic"}[m.group(1)]
            body = body[k:]
        items = top_items(body)
        lis = []
        for idx, it in enumerate(items, start):
            ilab, kk = read_opt(it, 0)
            if ilab is not None:
                it = it[kk:]
                lab_html = self.text(ilab)
            elif isinstance(kind, list):
                lab_html = self.mathspan("(" + kind[idx - 1] + ")")
            elif kind == "roman":
                lab = "(" + roman(idx) + ")"
                lab_html = esc(lab)
            elif kind == "alpha":
                lab_html = "(" + "abcdefghij"[idx - 1] + ")"
            elif kind == "bullet":
                lab_html = "•"
            elif kind == "arabic":
                lab_html = "%d." % idx
            elif ilab is None:
                lab_html = self.mathspan("(" + kind % idx + ")")
            labs = re.findall(r"\\label\{([^}]*)\}", it)
            aid = ' id="lbl-%s"' % esc(labs[0]) if labs else ""
            body_html = self.text(re.sub(r"\\label\{[^}]*\}", "", it, count=1) if labs else it)
            lis.append('<li%s><span class="li-label">%s</span><div class="li-body">%s</div></li>'
                       % (aid, lab_html, paragraphs(body_html, inline=True)))
        return '<ol class="tlist">' + "".join(lis) + "</ol>"


def top_items(body):
    """The \\item pieces of a list body, ignoring the items of nested lists."""
    out, depth, cur = [], 0, None
    for m in re.finditer(r"\\(begin|end)\{[^}]*\}|\\item\b", body):
        tok = m.group(0)
        if tok.startswith("\\begin"):
            depth += 1
        elif tok.startswith("\\end"):
            depth -= 1
        elif depth == 0:
            if cur is not None:
                out.append(body[cur:m.start()])
            cur = m.end()
    if cur is not None:
        out.append(body[cur:])
    return out


def roman(n):
    return ["", "i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix", "x", "xi", "xii"][n]


def esc(s):
    return (s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
            .replace('"', "&quot;"))


def esc_text(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def paragraphs(html, inline=False):
    parts = [p.strip() for p in re.split(r"\n\s*\n", html) if p.strip()]
    if inline and len(parts) <= 1:
        return parts[0] if parts else ""
    return "".join("<p>%s</p>" % p for p in parts)


# ---------------------------------------------------------------- document structure

def main():
    raw = expand_inputs(open(TEX, encoding="utf-8").read(), PROJECT)
    pre, rest = raw.split("\\begin{document}", 1)
    body = rest.split("\\end{document}", 1)[0]
    # the bibliography is included in the .tex (arXiv source); it is rendered from parse_bbl()
    body = re.sub(r"\\begin\{thebibliography\}.*?\\end\{thebibliography\}", "", body, flags=re.S)
    body = strip_comments(body)
    body = prepare(body)
    # TikZ figures cannot be rendered by KaTeX: each is replaced by a marker, and by the image that
    # build/figures.sh makes from the same TikZ code (figures/<label>.png), with its caption.
    figs = {}

    def figure_marker(m):
        env = m.group(0)
        lab = re.search(r"\\label\{([^}]*)\}", env)
        cap = re.search(r"\\caption\{", env)
        if not lab:
            return ""
        figs[lab.group(1)] = env[cap.end():match_brace(env, cap.end() - 1)] if cap else ""
        return "\n\n@@VPFIG:%s@@\n\n" % lab.group(1)
    body = re.sub(r"\\begin\{figure\}.*?\\end\{figure\}", figure_marker, body, flags=re.S)
    body = re.sub(r"\\bibliographystyle\{[^}]*\}|\\bibliography\{[^}]*\}|\\tableofcontents|"
                  r"\\setcounter\{[^}]*\}\{[^}]*\}|\\maketitle", "", body)
    pre_nc = strip_comments(pre)
    macros = parse_macros(pre_nc)
    labels = parse_aux()
    # the labels of the items of the hypothesis lists: "{\sf ({C}$_1$)}" -> $(\mathrm{C}_1)$
    for k, v in labels.items():
        if "\\sf" in v["num"]:
            labels[k] = dict(v, num="$" + hyp_tex(v["num"]) + "$")
    bib = parse_bbl()

    # abstract
    abstract = ""
    m = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", body, re.S)
    if m:
        abstract = m.group(1)
        body = body[:m.start()] + body[m.end():]

    # ---- pass 1: locate sections, statements, proofs
    events = []  # (pos, kind, data)
    appendix_pos = body.find("\\appendix")
    if appendix_pos == -1:
        appendix_pos = body.find("\\section{Auxiliary results}")
        appendix_pos = appendix_pos - 1 if appendix_pos > 0 else -1
    for m in re.finditer(r"\\(section|subsection)(\*?)\{", body):
        j = match_brace(body, m.end() - 1)
        title = body[m.end():j]
        k = j + 1
        lab = None
        mm = re.match(r"\s*\\label\{([^}]*)\}", body[k:])
        if mm:
            lab = mm.group(1)
            k += mm.end()
        events.append((m.start(), m.group(1), {"title": title, "label": lab, "end": k,
                                               "star": m.group(2) == "*"}))
    for env in STMT_ENVS + ["proof"]:
        for m in re.finditer(r"\\begin\{" + env + r"\}", body):
            a, b = find_env_end(body, env, m.end())
            opt, k = read_opt(body, m.end())
            content = body[k:a]
            lab = None
            mm = re.match(r"\s*\\label\{([^}]*)\}", content)
            if mm:
                lab = mm.group(1)
                content = content[mm.end():]
            events.append((m.start(), env, {"opt": opt, "label": lab, "body": content, "end": b}))
    events.sort(key=lambda e: e[0])

    # numbering
    counters = {e: 0 for e in STMT_ENVS}
    shared = [0]
    sec_n = 0
    sub_n = 0
    in_app = False
    sections = []
    nodes = {}
    order = []
    cur_sec = None
    cur_sub = None
    last_stmt = None
    blocks = []  # (start, end, kind, id) top-level spans for prose extraction
    for pos, kind, d in events:
        if kind == "section" and d.get("star"):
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
            sec_n += 1
            sub_n = 0
            shared[0] = 0
            num = chr(64 + sec_n) if in_app else str(sec_n)
            sid = d["label"] or "sec-%s" % num
            cur_sec = {"id": sid, "num": num, "title": d["title"], "level": 1, "start": d["end"],
                       "pos": pos, "parent": None}
            sections.append(cur_sec)
            cur_sub = None
            continue
        if kind == "subsection":
            sub_n += 1
            num = "%s.%d" % (cur_sec["num"], sub_n)
            sid = d["label"] or "sec-%s" % num
            cur_sub = {"id": sid, "num": num, "title": d["title"], "level": 2, "start": d["end"],
                       "pos": pos, "parent": cur_sec["id"]}
            sections.append(cur_sub)
            continue
        sec_here = (cur_sub or cur_sec)["id"]
        if kind == "proof":
            target = None
            if d["opt"]:
                r = re.search(r"\\ref\{([^}]*)\}", d["opt"])
                if r:
                    target = r.group(1)
            d["target_label"] = target
            d["fallback"] = last_stmt
            d["section"] = sec_here
            d["pos"] = pos
            pid = "proof-%d" % pos
            nodes[pid] = {"id": pid, "kind": "proof", **d}
            blocks.append((pos, d["end"], "proof", pid))
            continue
        shared[0] += 1
        num = "%s.%d" % (cur_sec["num"], shared[0])
        if d["label"] and d["label"] in labels and labels[d["label"]]["num"] != num:
            warn("numbering mismatch %s: aux %s vs %s" % (d["label"], labels[d["label"]]["num"], num))
        nid = d["label"] or "%s-%s" % (kind, num)
        nodes[nid] = {"id": nid, "kind": kind, "num": num, "opt": d["opt"], "label": d["label"],
                      "body": d["body"], "section": sec_here, "pos": pos, "end": d["end"]}
        order.append(nid)
        last_stmt = nid
        blocks.append((pos, d["end"], "stmt", nid))

    # hypotheses as nodes: the labelled items of the lists HYP_ENVS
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

    # attach proofs
    proofs = [n for n in nodes.values() if n["kind"] == "proof"]

    # label owners
    label_pos = [(m.start(), m.group(1)) for m in re.finditer(r"\\label\{([^}]*)\}", body)]
    sec_spans = sorted(sections, key=lambda s: s["pos"])

    def section_at(p):
        cur = None
        for s in sec_spans:
            if s["pos"] <= p:
                cur = s
        return cur["id"] if cur else None

    stmt_spans = [(n["pos"], n["end"], n["id"]) for n in nodes.values()
                  if n["kind"] in STMT_ENVS]
    owner_of = {}
    for p, lab in label_pos:
        own = None
        if any(a0 <= p < b0 for a0, b0 in hyp_spans):
            for h in hyp_ids:
                if lab == h:
                    own = ("node", h)
        if not own:
            for a, b, nid in stmt_spans:
                if a <= p < b:
                    own = ("node", nid)
        if not own:
            for pr in proofs:
                if pr["pos"] <= p < pr["end"]:
                    own = ("proofof", pr["id"])
        if not own:
            own = ("section", section_at(p))
        owner_of[lab] = own
    for s in sections:
        owner_of[s["id"]] = ("section", s["id"])

    # resolve proof parents
    for pr in proofs:
        t = pr["target_label"]
        parent = None
        if t:
            k, v = owner_of.get(t, (None, None))
            parent = v if k == "node" else None
        if not parent:
            parent = pr["fallback"]
        pr["parent"] = parent
        nodes[parent].setdefault("proofs", []).append(pr["id"])
    for lab, (k, v) in list(owner_of.items()):
        if k == "proofof":
            owner_of[lab] = ("node", nodes[v]["parent"])

    conv = Converter(labels, bib, {k: (("node" if a == "node" else "section"), v)
                                   for k, (a, v) in owner_of.items()})
    fig_caps = {k: conv.text(v) for k, v in figs.items()}

    # ---- dependencies
    def refs_in(s):
        out = []
        for m in re.finditer(r"\\(?:eq)?ref\{([^}]*)\}", s):
            k, v = owner_of.get(m.group(1), (None, None))
            if k == "node" and v not in out:
                out.append(v)
        return out

    def cites_in(s):
        out = []
        for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}", s):
            for k in m.group(1).split(","):
                k = k.strip()
                if k not in out:
                    out.append(k)
        return out

    edges = []
    graph_nodes = [nid for nid, n in nodes.items() if n["kind"] != "proof"]
    for nid in graph_nodes:
        n = nodes[nid]
        st = refs_in(n["body"] + (n["opt"] or ""))
        pf = []
        for pid in n.get("proofs", []):
            pf += [r for r in refs_in(nodes[pid]["body"]) if r not in pf]
        n["uses_stmt"] = [r for r in st if r != nid]
        n["uses_proof"] = [r for r in pf if r != nid and r not in st]
        n["cites"] = cites_in(n["body"] + (n["opt"] or "") +
                              "".join(nodes[p]["body"] for p in n.get("proofs", [])))
        for r in n["uses_stmt"]:
            edges.append({"source": r, "target": nid, "via": "statement"})
        for r in n["uses_proof"]:
            edges.append({"source": r, "target": nid, "via": "proof"})

    # ---- Lean (the table LEAN above)
    lean = {}
    for key, (st, decls, note) in LEAN.items():
        if key not in nodes:
            warn("LEAN: unknown statement " + key)
            continue
        for d in decls:
            if d["file"].startswith("lib:"):
                d["label"] = "homogenization/" + d["file"][4:]
                d["file"] = LIB_URL + d["file"][4:]
        lean[key] = {"status": st, "decls": [d["name"] for d in decls],
                     "files": sorted(set(d["file"] for d in decls)), "locs": decls, "note": note,
                     "parts": [], "status_text": STATUS_TEXT[st]}

    # ---- HTML conversion
    def title_html(n):
        opt = n.get("opt")
        if not opt:
            return ""
        return conv.text(opt)

    out_nodes = {}
    for nid in graph_nodes:
        n = nodes[nid]
        kind = n["kind"]
        name = ENV_NAME.get(kind, "Hypothesis")
        if kind == "hypothesis":
            short = n["short"]
            display = conv.mathspan(n["tex"])
        else:
            display = "%s %s" % (name, n["num"])
            short = display
        proofs_html = []
        for pid in n.get("proofs", []):
            p = nodes[pid]
            proofs_html.append({"id": pid, "title": conv.text(p["opt"]) if p["opt"] else "Proof",
                                "steps": split_steps(conv, p["body"]),
                                "section": p["section"]})
        cited = bool(n.get("opt") and "\\cite" in n["opt"])
        out_nodes[nid] = {
            "id": nid, "kind": kind, "num": n["num"], "name": display, "short": short,
            "nick": NICK.get(nid, ""),
            "title": title_html(n), "title_plain": plain(n.get("opt") or "", bib),
            "body": paragraphs(conv.text(n["body"])), "section": n["section"],
            "proofs": proofs_html, "uses_stmt": n["uses_stmt"], "uses_proof": n["uses_proof"],
            "cites": n["cites"], "external": cited, "lean": lean.get(nid),
            "main": nid in MAIN_RESULTS, "search": plain(n["body"], bib)[:600],
        }

    # sections: prose with statement placeholders
    sec_sorted = sorted(sections, key=lambda s: s["pos"])
    out_sections = []
    top_blocks = sorted([b for b in blocks], key=lambda b: b[0])
    for idx, s in enumerate(sec_sorted):
        end = sec_sorted[idx + 1]["pos"] if idx + 1 < len(sec_sorted) else len(body)
        start = s["start"]
        pieces = []
        cur = start
        for a, b, kind, bid in top_blocks:
            if a < start or a >= end:
                continue
            if a < cur:
                continue
            seg = body[cur:a]
            if seg.strip():
                pieces.append({"t": "prose", "html": prose_with_hyp(conv, seg, hyp_ids, nodes)})
            if kind == "stmt":
                pieces.append({"t": "stmt", "id": bid})
            else:
                pieces.append({"t": "proof", "id": bid, "parent": nodes[bid]["parent"]})
            cur = b
        seg = body[cur:end]
        if seg.strip():
            pieces.append({"t": "prose", "html": prose_with_hyp(conv, seg, hyp_ids, nodes)})
        # interactive figures: after a statement (and its proofs), or at the end of the section
        for f in FIGURES:
            if f.get("end") == s["id"]:
                pieces.append({"t": "fig", "id": f["id"]})
            elif f.get("after"):
                for k, pc in enumerate(pieces):
                    if pc["t"] == "stmt" and pc["id"] == f["after"]:
                        k2 = k + 1
                        while k2 < len(pieces) and pieces[k2]["t"] == "proof" and pieces[k2].get("parent") == f["after"]:
                            k2 += 1
                        pieces.insert(k2, {"t": "fig", "id": f["id"]})
                        break
        out_sections.append({"id": s["id"], "num": s["num"], "level": s["level"],
                             "parent": s["parent"], "title": conv.text(s["title"]),
                             "title_plain": plain(s["title"], bib), "pieces": pieces})

    placed = {pc["id"] for sec in out_sections for pc in sec["pieces"] if pc["t"] == "fig"}
    for f in FIGURES:
        if f["id"] not in placed:
            warn("figure not placed: " + f["id"])
    out_figs = {f["id"]: {"title": conv.text(f["title"]), "caption": paragraphs(conv.text(f["caption"])),
                          "note": paragraphs(conv.text(f["note"])) if f["note"] else ""} for f in FIGURES}
    out_labels = {k: v["num"] for k, v in labels.items()}
    out_bib = {k: {"alpha": v["alpha"], "html": conv.text(v["tex"])} for k, v in bib.items()}
    abstract_html = paragraphs(conv.text(abstract))
    title_tex = re.search(r"\\title(?:\[[^\n]*?\])?\{(.*?)\}\s*$", pre_nc, re.M).group(1)
    title = plain(title_tex.replace("--", "–"), bib)
    title_html = conv.text(title_tex)

    # ---- render math with KaTeX (jsc)
    os.makedirs(os.path.join(HERE, "tmp"), exist_ok=True)
    mpath = os.path.join(HERE, "tmp", "math.json")
    json.dump(conv.math, open(mpath, "w"))
    json.dump(macros, open(os.path.join(HERE, "tmp", "macros.json"), "w"))
    res = subprocess.run([js_engine(), os.path.join(HERE, "render.js")], cwd=HERE,
                         capture_output=True, text=True)
    if res.returncode != 0:
        print(res.stderr, file=sys.stderr)
        sys.exit(1)
    rendered = json.loads(res.stdout)
    errors = [(conv.math[i][0], r["err"]) for i, r in enumerate(rendered) if not r["ok"]]

    def figure_html(lab):
        num = labels.get(lab, {}).get("num", "")
        img = "figures/%s.png" % re.sub(r"[^A-Za-z0-9]+", "-", lab)
        return ('<figure class="fig" id="lbl-%s"><img src="%s" alt="Figure %s of the paper">'
                '<figcaption><span class="fig-n">Figure %s.</span> %s</figcaption></figure>'
                % (esc(lab), img, num, num, fig_caps.get(lab, "")))

    def fill(html):
        html = re.sub(r"(?:<p>\s*)?@@VPFIG:([^@]+)@@(?:\s*</p>)?", lambda m: figure_html(m.group(1)), html)
        return re.sub("\x00M(\\d+)\x00", lambda m: rendered[int(m.group(1))]["html"], html)

    def fill_obj(o):
        if isinstance(o, str):
            return fill(o)
        if isinstance(o, list):
            return [fill_obj(x) for x in o]
        if isinstance(o, dict):
            return {k: fill_obj(v) for k, v in o.items()}
        return o

    data = fill_obj({
        "title": title, "titleHtml": title_html, "figures": out_figs, "labels": out_labels,
        "pdf": "article.pdf", "hypSection": HYP_SECTION, "authors": ", ".join(re.sub(r"\\sc\s*", "", a).strip() for a in re.findall(r"\\author(?:\[[^\]]*\])?\{([^{}]*)\}", pre_nc)),
        "repo": "https://github.com/calcvar-lab/stoch-homog-strongly-connected", "leanMain": "StochHomog.lean",
        "abstract": abstract_html, "sections": out_sections, "nodes": out_nodes,
        "order": [o for o in order] + hyp_ids, "edges": edges, "bib": out_bib,
        "main": MAIN_RESULTS, "leanDir": LEAN_DIR, "statusText": STATUS_TEXT,
    })
    with open(os.path.join(SITE, "data.js"), "w", encoding="utf-8") as f:
        f.write("window.PAPER = ")
        json.dump(data, f, ensure_ascii=False)
        f.write(";\n")

    print("sections %d, nodes %d, edges %d, formulas %d, katex errors %d, warnings %d"
          % (len(out_sections), len(out_nodes), len(edges), len(conv.math), len(errors),
             len(warnings)))
    for t, e in errors[:40]:
        print("KATEX:", e[:160], "|", t[:160].replace("\n", " "))
    seen = set()
    for w in warnings:
        if w not in seen:
            print("WARN:", w)
            seen.add(w)


def prose_with_hyp(conv, seg, hyp_ids, nodes):
    return paragraphs(conv.text(seg))


def split_steps(conv, body):
    """Split a proof body at the bold headers \textbf{Step ...}, \textbf{Proof of ...} and
    \textbf{Case ...} (the article writes them {\bf ...}; prepare() converts them)."""
    pat = re.compile(r"(?:\\(?:med|small|big)skip\s*)?(?:\\noindent\s*)?\\textbf\{\s*(?:Step|Proof of|Case)")
    starts = [m.start() for m in pat.finditer(body)]
    if not starts:
        return [{"title": "", "html": paragraphs(conv.text(body))}]
    steps = []
    if body[:starts[0]].strip():
        steps.append({"title": "", "html": paragraphs(conv.text(body[:starts[0]]))})
    for k, a in enumerate(starts):
        b = starts[k + 1] if k + 1 < len(starts) else len(body)
        seg = body[a:b]
        m = re.search(r"\\textbf\{", seg)
        j = match_brace(seg, m.end() - 1)
        head = seg[m.end():j].strip()
        rest = seg[j + 1:]
        steps.append({"title": conv.text(head.rstrip(".:")), "sub": "",
                      "html": paragraphs(conv.text(rest))})
    return steps


def hyp_tex(raw):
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


def prepare(body):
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
    return body


def plain(s, bib):
    s = re.sub(r"\\cite(?:\[([^\]]*)\])?\{([^}]*)\}",
               lambda m: "[" + ", ".join(bib.get(k.strip(), {"alpha": k})["alpha"]
                                         for k in m.group(2).split(",")) +
               (", " + m.group(1) if m.group(1) else "") + "]", s)
    s = re.sub(r"\\label\{[^}]*\}", "", s)
    s = re.sub(r"\\(?:eq)?ref\{([^}]*)\}", "", s)
    s = re.sub(r"\\[A-Za-z]+", " ", s)
    s = re.sub(r"[{}$\\]", "", s)
    return re.sub(r"\s+", " ", s).strip()


if __name__ == "__main__":
    main()
