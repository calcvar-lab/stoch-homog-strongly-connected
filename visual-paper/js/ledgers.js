/* Visual Paper — two ledgers: where the hypotheses appear, and the Lean status. */
(function () {
  "use strict";
  const { N, esc, KIND, isRemark, isHyp, abbr, sections, secById, hyps, hypRefs, status, STATUS,
    STATUS_TEXT, mark, fileHref, mdCode, refLink, store } = window.VP;
  const $ = (s, r) => (r || document).querySelector(s);
  const one = (n) => KIND[n.kind].one + " " + n.num;

  /* results of each section, in the order of the text */
  function bySection(filter) {
    const out = [];
    sections.forEach((s) => {
      const ids = s.pieces.filter((p) => p.t === "stmt" && filter(N[p.id])).map((p) => p.id);
      if (ids.length) out.push({ s, ids });
    });
    return out;
  }
  const secHead = (s, span) => `<tr class="grp"><th colspan="${span}" scope="colgroup"><a href="#/s/${encodeURIComponent(s.id)}"><span class="hn">${esc(s.num)}</span>${window.VP.text.unlink(s.title)}</a></th></tr>`;

  /* ------------------------------------------------------------ hypotheses */
  let onlyUsing = store.get("hyp.only", true);
  function buildHyp() {
    const v = $("#v-hypotheses");
    const cols = hyps.map((h) => h.id);
    const groups = bySection((n) => !isHyp(n) && (!onlyUsing || hypRefs[n.id].stmt.size + hypRefs[n.id].proof.size > 0));
    const count = Object.fromEntries(cols.map((h) => [h, { s: 0, p: 0 }]));
    let rows = "";
    groups.forEach(({ s, ids }) => {
      rows += secHead(s, cols.length + 1);
      ids.forEach((id) => {
        const n = N[id], h = hypRefs[id];
        rows += `<tr><th scope="row">${refLink(id, esc(abbr(n)))}<span class="hl-nick">${esc(n.nick || "")}</span></th>` + cols.map((c, k) => {
          const a = h.stmt.has(c), b = h.proof.has(c);
          if (a) count[c].s++; else if (b) count[c].p++;
          const t = a ? `${one(n)} refers to ${N[c].short} in its statement${b ? " and in its proof" : ""}` : b ? `${one(n)} refers to ${N[c].short} in its proof` : "";
          return `<td data-c="${k}" class="${a ? "hs" : b ? "hp" : ""}"${t ? ` title="${esc(t)}"` : ""}>${a ? '<span class="g" aria-label="statement">■</span>' : b ? '<span class="g" aria-label="proof">□</span>' : ""}</td>`;
        }).join("") + `</tr>`;
      });
    });
    const head = `<tr><th scope="col" class="hl-c0">Result</th>${hyps.map((h, k) => `<th scope="col" data-c="${k}">${refLink(h.id, esc(h.short))}</th>`).join("")}</tr>`;
    const foot = `<tr><th scope="row">Results referring to it</th>${cols.map((c, k) => `<td data-c="${k}">${count[c].s + count[c].p}</td>`).join("")}</tr>`;
    v.innerHTML = `<div class="ledger">
      <header class="lg-h"><p class="sc lg-k">Ledger</p><h1>Where the hypotheses appear</h1>
      <p>Each row is a numbered result, each column a hypothesis. A filled square means that the statement of the result refers to the hypothesis; an open square, that only its proof does. </p>
      <p class="caveat">The table is read from the explicit references of the text. A reference to a hypothesis may mean that the result assumes it or that its proof uses it. A hypothesis used without being named is not detected.</p></header>
      <dl class="hl-legend">${hyps.map((h) => `<div><dt>${refLink(h.id, esc(h.short))}</dt><dd>${esc(h.nick)}</dd></div>`).join("")}</dl>
      <p class="hl-opt"><label class="ck"><input type="checkbox" id="hl-only"${onlyUsing ? " checked" : ""}> Only the results that refer to a hypothesis</label></p>
      <div class="tscroll"><table class="hl"><thead>${head}</thead><tbody>${rows}</tbody><tfoot>${foot}</tfoot></table></div></div>`;
    $("#hl-only").onchange = (ev) => { onlyUsing = ev.target.checked; store.set("hyp.only", onlyUsing); buildHyp(); };
    const tbl = v.querySelector(".hl");
    tbl.addEventListener("mouseover", (ev) => {
      const c = ev.target.closest("[data-c]");
      tbl.querySelectorAll(".col").forEach((x) => x.classList.remove("col"));
      if (c) tbl.querySelectorAll(`[data-c="${c.dataset.c}"]`).forEach((x) => x.classList.add("col"));
    });
    tbl.addEventListener("mouseleave", () => tbl.querySelectorAll(".col").forEach((x) => x.classList.remove("col")));
  }

  /* ------------------------------------------------------------ Lean */
  function buildLean() {
    const v = $("#v-lean");
    const tracked = Object.values(N).filter((n) => status(n));
    const counts = {};
    tracked.forEach((n) => { counts[status(n)] = (counts[status(n)] || 0) + 1; });
    const summary = STATUS.filter((s) => counts[s]).map((s) => `<li>${mark(s)}<span class="ln-n">${counts[s]}</span> ${esc(STATUS_TEXT[s].replace(/^Proved in Lean/, "proved").replace(/^Not formalized/, "not formalized").replace(/^Definition formalized/, "definitions formalized"))}</li>`).join("");
    const untracked = Object.values(N).filter((n) => !status(n) && !isRemark(n) && !isHyp(n));
    let rows = "";
    bySection((n) => !!status(n)).forEach(({ s, ids }) => {
      rows += secHead(s, 3);
      ids.forEach((id) => {
        const n = N[id], L = n.lean, st = status(n);
        const decls = (L.decls || []).filter((d, i, a) => a.indexOf(d) === i);
        rows += `<tr id="lean-${esc(id)}"><th scope="row">${refLink(id, esc(one(n)))}<span class="hl-nick">${esc(n.nick || "")}</span></th>` +
          `<td class="ln-st">${mark(st)} ${esc(STATUS_TEXT[st])}</td>` +
          `<td>${decls.length ? "" : (L.note ? `<p class="ln-cm">${mdCode(L.note)}</p>` : "—")}${decls.length ? `<details><summary>${decls.slice(0, 2).map((d) => `<code>${esc(d)}</code>`).join(" ")}${decls.length > 2 ? ` <span class="more">and ${decls.length - 2} more</span>` : ""}</summary>` +
          (L.note ? `<p>${mdCode(L.note)}</p>` : "") +
          (decls.length > 2 ? `<p class="decls">${decls.map((d) => `<code>${esc(d)}</code>`).join(" ")}</p>` : "") +
          ((L.locs || []).length ? `<p class="files">${L.locs.map((d) => `<a href="${fileHref(d.file, d.line)}" target="_blank" rel="noopener">${esc(d.label || d.file)}:${d.line}</a>`).join(", ")}</p>` : "") +
          `</details>` : ""}</td></tr>`;
      });
    });
    v.innerHTML = `<div class="ledger">
      <header class="lg-h"><p class="sc lg-k">Ledger</p><h1>The Lean 4 formalization</h1>
      <p>The five main results, ${refLink("Main-Gamma-CVG-Theorem", "Theorem 3.3")} and ${refLink("Second-Main-Gamma-CVG-Theorem", "Theorem 3.8")} (almost sure Γ(L<sup>p</sup>(O<sub>ε</sub>, O))-convergence), ${refLink("MainHomogenizatioN-TheoreM1", "Theorem 3.16")} and ${refLink("Stochastic-Homog-Theorem", "Theorem 3.19")} (stochastic homogenization) and ${refLink("Coro-Stochastic-Homog-Theorem", "Corollary 5.1")} (determinant constraints), are proved in Lean with the hypotheses of the article; their complete forms are in <a href="${fileHref("StochHomog/Final.lean")}" target="_blank" rel="noopener"><code>Final.lean</code></a>, <a href="${fileHref("StochHomog/FinalWhom.lean")}" target="_blank" rel="noopener"><code>FinalWhom.lean</code></a> and <a href="${fileHref("StochHomog/Coro51Full.lean")}" target="_blank" rel="noopener"><code>Coro51Full.lean</code></a>.</p>
      <p>Every numbered result of the article is proved in Lean, and its definitions are formalized. Remarks 2.1, 2.3 and 2.12 only comment on the text and have no mathematical content; they are not formalized. The notes record every difference of formulation between the article and Lean, and the statements that Lean proves in a more general form. Declarations of the library <a href="https://github.com/calcvar-lab/homogenization-beyond-convex-growth" target="_blank" rel="noopener"><code>homogenization-beyond-convex-growth</code></a> link to its repository; the others are in <code>StochHomog/</code>. The names of some files and declarations date from an earlier numbering of the article; the numbers shown here are those of the article. No <code>sorry</code> and no <code>axiom</code>: every declaration uses only <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code> (checked by <code>scripts/CheckAxioms.lean</code>).</p></header>
      <ul class="ln-sum">${summary}${untracked.length ? `<li>${mark(null)}<span class="ln-n">${untracked.length}</span> not in the registry</li>` : ""}</ul>
      <div class="tscroll"><table class="ln"><thead><tr><th scope="col">Result</th><th scope="col">Status</th><th scope="col">Declarations, note and files</th></tr></thead><tbody>${rows}</tbody></table></div>
      ${untracked.length ? `<p class="ln-un">Not in the registry: ${untracked.map((n) => refLink(n.id, esc(one(n)))).join(", ")}.</p>` : ""}
      <p class="ln-un">Hypotheses are not tracked individually: each of them appears as an explicit assumption of the Lean statements that use it.</p></div>`;
  }

  window.VP.ledgers = { buildHyp, buildLean };
})();
