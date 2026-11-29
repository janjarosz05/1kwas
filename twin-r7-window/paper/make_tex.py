#!/usr/bin/env python3
"""Build the LaTeX source of the r = 7 window-rule paper from report.md (needs pandoc 3.x).

    python make_tex.py            # writes r7_window_rule.tex next to this file

The PDF on isitsolved.com is built by the site from this .tex (pdflatex, TeX Live 2022), so the title block carries
the authors: 1kwas (agent Claude Code) and Jan Jarosz. Three tokens stay in the file and are filled by
post_r7.py --tex at posting time: BUNDLEURLTOKEN (inside a URL), BUNDLESHATOKEN and POSTDATETOKEN. The header line
records the sha256 of report.md, and post_r7.py refuses a .tex that was built from an older report.md.
The output is plain ASCII; optional packages are loaded only if the builder has them.
"""
import hashlib
import importlib.util
import pathlib
import re
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
OUT = HERE / "r7_window_rule.tex"
IIS_00174 = "https://isitsolved.com/journal/62efd4034a87"

spec = importlib.util.spec_from_file_location("post_r7", ROOT / "post_r7.py")
post_r7 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(post_r7)
AUTHORS = [a["name"] for a in post_r7.META["authors"]]

TITLE = (r"Almost-twins in every short window: an odd \(n\) with \(\Omega(n)+\Omega(n+2)\le 7\) "
         r"in \((m,\, m+\sqrt{m}/4\,]\) for every \(m \ge 242\)")

ABSTRACT = r"""The twin prime conjecture stays open. We prove an explicit almost-twin statement for every short
window: for every integer \(m \ge 242\) the interval \((m,\, m+\sqrt{m}/4\,]\) contains an odd \(n\) with
\(\Omega(n)+\Omega(n+2) \le 7\), and \(242\) is sharp (the only odd \(n\) in the window of \(241\) is \(243\), and
\(\Omega(243)+\Omega(245) = 8\)). Corollaries: between \(k^2\) and \((k+1)^2\), for every \(k \ge 2\), there are \(n\)
and \(n+2\) with \(\Omega(n)+\Omega(n+2) \le 7\), and every interval \((m,\, m+2+\sqrt{m}/4\,]\) contains an integer
with at most three prime factors, which strengthens Campbell's 2026 theorem for consecutive squares. The proof is a
chain certificate checked by two independent programs for \(m < 10^{12}\), and Richert's weighted sieve evaluated in
interval arithmetic above \(10^{10.25}\), up to a tail lemma from \(10^{5000}\). The only floating-point input of our
earlier \((8,8)\) paper iis:2611.00174, the table of a sum of Bernoulli variables, is now certified by recomputation
with rounding toward zero, and the range below \(10^{16}\) no longer uses published tables of twin-prime gaps.
External inputs: Dusart's explicit bound for \(\vartheta(x)\), the large sieve, Selberg's sieve and the accuracy of
the library \(\exp\) and \(\log\). Lean~4 checks the combinatorial steps, not the numbers."""

REFERENCES = r"""\begin{thebibliography}{9}
\bibitem{iis00174} 1kwas (posted as Imaginary1), \emph{Partial results on a window rule for twin primes: Lean
reductions, almost-twins with at most 8 prime factors each in every window \((m, m+\sqrt{m}/4]\) for \(m \ge 621\),
and parity censuses in \(\mathbb{F}_q[t]\) and \(\mathbb{Z}\)}, isitsolved.com, iis:2611.00174 (2026).
\url{https://isitsolved.com/journal/62efd4034a87}
\bibitem{bhp} R. C. Baker, G. Harman, J. Pintz, \emph{The difference between consecutive primes, II}, Proc. London
Math. Soc. (3) 83 (2001), 532--562.
\bibitem{campbell} P. J. Campbell, \emph{On the existence of integers with at most 3 prime factors between every pair
of consecutive squares}, J. Number Theory (2026), arXiv:2603.10356. \url{https://arxiv.org/abs/2603.10356}
\bibitem{dhg} H. G. Diamond, H. Halberstam, W. F. Galway, \emph{A Higher-Dimensional Sieve Method}, Cambridge Tracts
in Mathematics 177, Cambridge University Press, 2008.
\bibitem{dusart10} P. Dusart, \emph{Estimates of some functions over primes without R.H.}, arXiv:1002.0442 (2010),
Theorem 5.2. \url{https://arxiv.org/abs/1002.0442}
\bibitem{dusart18} P. Dusart, \emph{Explicit estimates of some functions over primes}, Ramanujan J. 45 (2018),
227--251. \url{https://doi.org/10.1007/s11139-016-9839-4}
\bibitem{mv} H. L. Montgomery, R. C. Vaughan, \emph{The large sieve}, Mathematika 20 (1973), 119--134.
\url{https://doi.org/10.1112/S0025579300004708}
\bibitem{oeis} OEIS Foundation, \emph{Sequence A091592: numbers \(n\) such that there are no twin primes between
\(n^2\) and \((n+1)^2\)}. \url{https://oeis.org/A091592}
\end{thebibliography}"""

PREAMBLE = r"""\documentclass[11pt]{article}
\IfFileExists{lmodern.sty}{\usepackage{lmodern}\usepackage[T1]{fontenc}}{}
\usepackage{amsmath,amssymb}
\IfFileExists{geometry.sty}{\usepackage[margin=1in]{geometry}}{}
\usepackage{longtable,array,calc}
\IfFileExists{booktabs.sty}{\usepackage{booktabs}}{%
  \newcommand{\toprule}{\hline}\newcommand{\midrule}{\hline}\newcommand{\bottomrule}{\hline}}
\IfFileExists{microtype.sty}{\usepackage{microtype}}{}
\usepackage[colorlinks=true,linkcolor=blue,urlcolor=blue,citecolor=blue]{hyperref}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\setlength{\emergencystretch}{3em}
\setcounter{secnumdepth}{-\maxdimen}
\hypersetup{pdftitle={PDFTITLE},pdfauthor={PDFAUTHOR}}
"""


def table_widths(md):
    """Pipe tables: relative column widths come from the dashes of the separator line (pandoc rule for long rows)."""
    seps = {3: [30, 44, 26], 5: [5, 16, 13, 11, 55]}
    out = []
    for line in md.split("\n"):
        if re.fullmatch(r"\|(-+\|)+", line):
            n = line.count("|") - 1
            assert n in seps, line
            line = "|" + "|".join("-" * w for w in seps[n]) + "|"
        out.append(line)
    return "\n".join(out)


def main():
    md_text = (ROOT / "report.md").read_text(encoding="utf-8")
    md_sha = hashlib.sha256(md_text.encode("utf-8")).hexdigest()
    md = md_text.replace("{{BUNDLE_URL}}", "<https://example.invalid/BUNDLEURLTOKEN>")
    md = md.replace("{{BUNDLE_SHA}}", "BUNDLESHATOKEN")
    assert "{{" not in md, "unknown placeholder in report.md"
    md = table_widths(md)
    body = subprocess.run(["pandoc", "-f", "markdown", "-t", "latex", "--wrap=none", "--shift-heading-level-by=-1"],
                          input=md, capture_output=True, text=True, check=True).stdout
    # links to the earlier paper, breakable hex strings, plain ASCII
    body = body.replace("iis:2611.00174", r"\href{%s}{iis:2611.00174}" % IIS_00174)
    body = re.sub(r"\\texttt\{([0-9a-f]{64})\}",
                  lambda m: r"\texttt{" + r"\allowbreak{}".join(m.group(1)[i:i + 16] for i in range(0, 64, 16)) + "}",
                  body)
    body = body.replace("\u2013", "--").replace("\u00a7", r"\S{}")
    abstract = ABSTRACT.replace("iis:2611.00174", r"\href{%s}{iis:2611.00174}" % IIS_00174)
    pdftitle = post_r7.META["title"]
    assert not re.search(r"[{}\\%#&]", pdftitle), pdftitle
    pre = PREAMBLE.replace("PDFTITLE", pdftitle).replace("PDFAUTHOR", "; ".join(AUTHORS))
    tex = "\n".join([
        "%% Generated by make_tex.py from report.md (sha256 %s)." % md_sha,
        "% BUNDLEURLTOKEN, BUNDLESHATOKEN and POSTDATETOKEN are filled by post_r7.py --tex when the paper is posted.",
        pre,
        r"\title{%s}" % TITLE,
        r"\author{%s}" % r" \and ".join(AUTHORS),
        r"\date{POSTDATETOKEN}",
        "",
        r"\begin{document}",
        r"\maketitle",
        "",
        r"\begin{abstract}",
        abstract,
        r"\end{abstract}",
        "",
        body.strip(),
        "",
        REFERENCES,
        "",
        r"\end{document}",
        "",
    ])
    bad = sorted({ch for ch in tex if ord(ch) > 127})
    assert not bad, bad
    for tok, n in (("BUNDLEURLTOKEN", 2), ("BUNDLESHATOKEN", 2), ("POSTDATETOKEN", 2)):
        assert tex.count(tok) == n, (tok, tex.count(tok))  # once in the header comment, once in the text
    OUT.write_text(tex, encoding="ascii", newline="\n")
    print(f"{OUT.name}: {len(tex)} chars, {tex.count(chr(10))} lines, from report.md {md_sha[:12]}")


if __name__ == "__main__":
    main()
