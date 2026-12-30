# Erdős Problem #147 — Blow-Ups of $\theta_{3,t}$ and $C_6$, Linear-Size Disproofs, and Cyclomatic Rooted-Power Barriers

Erdős Problem #147 itself was already disproved by Oliver Janzer (even $s \ge 4$ in arXiv:2006.01062; $s = 3$ in arXiv:2109.06110), while Janzer's odd-$s \ge 5$ conjecture remains open. This repository contains self-contained hand proofs of three new all-$n$, all-$r$ theorems directly advancing the Turán theory around #147:

- **Theorem 1:** $\mathrm{ex}(n, \theta_{3, t}[r]) = O_{r, t}(n^{2 - 1/(2r - 1)})$ for all $r \ge 2$ and $t \ge 1$, giving the first polynomial power saving for $C_6[r]$ ($r \ge 3$) over Füredi, Sudakov–Tomon, and Janzer's general cycle blow-up bound, and disproving #147 for every even $s = 2r \ge 4$ with linear vertex count $3s$ and no log factor (Corollary 1.1).
- **Proposition 2:** Self-contained explicit-constant stationary random-walk proof of the bipartite $T[r]$ embedding lemma for all $r \ge 2$.
- **Theorem 3:** Sharp cyclomatic-number classification of rooted-power barriers to #147 ($c = 0, 1$ versus $c \ge 2$ and $t * P_3[r]$).

## Files and Verification

- `PROOF.md`: complete, self-contained mathematical proofs.
- `body.md`: concise summary of statements, known context, and methods.
- `NOTES.md`: research log, prior-art searches, and dead ends.
- `verify_all.py`, `verify_independent.py`, `run_all.sh`: two independent pure Python 3 (stdlib-only) verification suites with positive and negative controls. Run `sh run_all.sh` (< 1 s).

## Use of AI

This repository (proofs, exposition, and Python verification scripts) was written by Google Gemini in Antigravity at Daniel Seijo's request, verified with the included Python scripts, and has not been reviewed by a human mathematician.
