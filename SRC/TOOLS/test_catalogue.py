#!/usr/bin/env python3
"""Rebuild the list of automated checks in SRC/DOC/LeanWrite.tex.

usage: test_catalogue.py MAKE_TEST_LOG [GUI_LOG]

MAKE_TEST_LOG is the saved output of `make test`; GUI_LOG is the saved output
of the desktop run (`make test-gui`). Every line beginning `PASS:` becomes one
bullet, grouped by the program that printed it. The list replaces the text
between the BEGIN/END TEST CATALOGUE markers in the guide.
"""
import pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
GROUPS = [  # (text that starts the group in the log, title, how it runs)
    ("SRC/TOOLS/check_proofs.py", "Proof and repository checks",
     "\\texttt{check\\_proofs.py}, \\texttt{specs\\_csv.py --check} and \\texttt{check\\_reads.py}. These are audits of the proofs and sources, not tests of behaviour."),
    (".lake/build/bin/leanwriteTests", "Lean engine tests",
     "\\path{SRC/LEAN/CODE/Tests.lean}, compiled and run. They call the engine's functions directly."),
    ("SRC/TEST/integration.py", "Protocol tests",
     "\\path{SRC/TEST/integration.py}. They start the compiled engine and talk to it as the app does, in JSON requests and replies."),
    ("SRC/TEST/extended.py", "Extended protocol tests", "\\path{SRC/TEST/extended.py}. Structured documents, page settings, tracked changes, older files."),
    ("SRC/TEST/interchange.py", "Interchange protocol tests", "\\path{SRC/TEST/interchange.py}. Imported styling and refused input."),
    ("SRC/TEST/rename.py", "Rename compatibility tests", "\\path{SRC/TEST/rename.py}. Files and recovery folders from the app's earlier names."),
    ("tmp/native-tests ", "Native headless tests",
     "\\path{SRC/NATIVE/HeadlessTests.m}. The Mac text system and the engine together, without a window."),
    ("tmp/extended-tests ", "Extended native tests", "\\path{SRC/NATIVE/ExtendedTests.m}. Layout, PDF, saving, ODT, without a window."),
    ("SRC/TEST/odt_package.py", "Independent ODT reader", "\\path{SRC/TEST/odt_package.py}. Python's ZIP and XML libraries read an exported file."),
    ("tmp/beta/controller-tests ", "Controller tests",
     "\\path{SRC/NATIVE/ControllerTests.m}. The app's own menu and toolbar handlers, run with stand-in controls and the real engine. No mouse or keyboard is involved."),
]
GUI = ("Desktop checks", "\\path{SRC/NATIVE/Smoke.m}, run by \\texttt{make test-gui} in a real window of the built app. "
       "The program calls the app's actions itself; nobody moves the mouse or types.")

def tex(s):
    out = []
    for c in s:
        if c in "&%$#_{}": out.append("\\" + c)
        elif c == "\\": out.append("\\textbackslash{}")
        elif c == "~": out.append("\\textasciitilde{}")
        elif c == "^": out.append("\\textasciicircum{}")
        elif c == "<": out.append("\\textless{}")
        elif c == ">": out.append("\\textgreater{}")
        elif c == "|": out.append("\\textbar{}")
        elif c == '"': out.append("\\textquotedbl{}")
        elif ord(c) > 126 or ord(c) < 32: out.append("?")
        else: out.append(c)
    return "".join(out)

def read(path):
    return pathlib.Path(path).read_text(errors="replace").splitlines()

def main():
    groups = [[t, d, []] for _, t, d in GROUPS]
    current = None
    for line in read(sys.argv[1]):
        for i, (start, _, _) in enumerate(GROUPS):
            if line.startswith(start) or line.startswith("python3 " + start): current = i
        if line.startswith("PASS: ") and current is not None: groups[current][2].append(line[6:].strip())
    if len(sys.argv) > 2:
        groups.append([GUI[0], GUI[1], [l[6:].strip() for l in read(sys.argv[2]) if l.startswith("PASS: ")]])
    body = []
    for title, how, names in groups:
        body.append("\\subsection{%s (%d)}\n%s\n\\begin{multicols}{2}\\footnotesize\\raggedright\n\\begin{itemize}[leftmargin=1.1em,itemsep=0pt,parsep=0pt,topsep=0pt]" % (title, len(names), how))
        body += ["\\item " + tex(n[0].upper() + n[1:]) for n in names]
        body.append("\\end{itemize}\n\\end{multicols}\n")
    p = ROOT / "SRC/DOC/LeanWrite.tex"; s = p.read_text()
    a, b = "% BEGIN TEST CATALOGUE\n", "% END TEST CATALOGUE\n"
    i, j = s.index(a) + len(a), s.index(b)
    p.write_text(s[:i] + "\n".join(body) + "\n" + s[j:])
    print("; ".join("%s %d" % (t, len(n)) for t, _, n in groups), "; total", sum(len(n) for _, _, n in groups))

if __name__ == "__main__":
    main()
