# Research Notes — Erdős Problem #147

## 1. Live Triage & Problem Selection (30 December 2026)

Candidate cluster evaluated: #147 ($500 prize, 0 counted partials), #182 ($100, 2 counted partials, in `reserva`), #86 ($100, 6 counted partials, in `atascados`), #552 ($100, 8 counted partials, in `atascados`).

- `ops/mm.py 147`: `open for partials | counted partials: 0 | set aside: 0`.
- `ops/status.py 147`: `status: solved | claim: disproved | updated 2026-10-08 | claims 2: 2020_06_01_janzer, 2021_09_13_janzer`.
- `erdosproblemaday.com/problem/147`: confirms #147 is disproved (Janzer [Ja23] for even $r \ge 4$, [Ja23b] for $r = 3$; formalized in Lean by `plby/lean-proofs`), and notes Janzer's open conjecture for odd $r \ge 5$.
- `erdosproblemaday.com/report/147`: `Not found`.
- `FormalConjectures/ErdosProblems/147.lean`: formalizes `erdos_147`, `janzer_even`, `cubic`, and `janzer_conjecture`.
- Zero overlap with existing local kits (`146`, `166`, `500`, `74`, `78`, `183`).

Decision: **#147** is the clear top target ($500 prize, 0 counted partials, rich open questions directly in the papers that answered it).

## 2. Prior-Art Searches (Before and After Result)

All mandatory checks were run and logged:

1. `ops/ghtree.py 147`:
   - `grandchallenge/MATH-PROGRAMME` (`editorial/0147.md`): editorial summary of Janzer's $r = 3$ and even $r \ge 4$ disproofs.
   - `lefttosolve2/open-math-agents`: Lean proofs of `janzer_even`, `cubic`, and partial reductions on `janzer_conjecture`.
   - `plby/lean-proofs`: Lean formalization of `erdos_147` (checked all branches: `main`, `Erdos119`, `Erdos990`, `cdc`, `favorite`, `mw`, `other`, `other2`, `unit-fractions` — none touches $C_6[r]$ or $\theta_{3, t}[r]$).
   - `rjwalters/lean-genius`: metadata/stub.
2. `sh ops/ghprior.sh 147`:
   - `tobygodat/theorem-proofs` (`main` branch only): Lean 4 backbone for Janzer's even $r$ and $r = 3$, plus extensive conditional partial regimes for Janzer's odd-$r$ conjecture using $C_{2k}[t] \square K_2$ (bounded codegree hosts, $Q_4 \ge n^{49/20}$ for balanced $r = 5$, $Q_4 \ge n^{8927/3087}$ for balanced $r = 7$). Completely disjoint from our theorems on $\theta_{3, t}[r]$, $C_6[r]$, and cyclomatic rooted-power barriers.
   - `vibemathing/problem-erdosproblems-147` (`main` branch only): harness template.
3. `ops/prior.py 'Erdos Problem 147' 'Janzer bipartite minimum degree Turan' 'regular bipartite graph Turan number'`:
   - DataCite: 0 relevant records on #147 or $C_6[r]$ / $\theta_{3, t}[r]$. (OpenAlex returned HTTP 429.)
4. `ops/hexagrep.py`:
   - `'147' 'minimum degree' 'Janzer'`: `matches 0`.
   - `'hexagon|C_6\[|C6\[' 'blow-?up.*cycle|theta.*blow-?up'`: `matches 0`.
5. `grep -iE "(147|janzer|minimum degree)" ops/nistal.txt`: no matches related to #147, Janzer, or blow-ups.
6. `sh ops/ghname.sh 'Janzer Methuku' 'Janzer Nagy' 'Grzesik Janzer' 'hexagon blowup' 'theta blowup' 'C6 blowup'`:
   - 0 relevant math repositories (`Agastya-201707185/THE_HEXAGON_BLOWUP` empty/unrelated; `linh-math-proofs/tang-zhao-2504-03950-c63` about independent transversals).
7. `gh api -X GET search/issues` (both `repo:1337isnot1337/solved-conjectures 147` and global `Erdos 147`):
   - 0 relevant issues or PRs on #147 or $\theta_{3, t}[r] / C_6[r]$.
8. `ops/dcs.py` (`descriptions.description:"hexagon"`, `descriptions.description:"blow-up"`, `descriptions.description:"Erdos 147"`, `creators.name:Janzer`):
   - Listed all 121 DataCite records by Janzer through Dec 2026 (including `arXiv:2006.01062`, `arXiv:2006.05897`, `arXiv:2109.06110`, etc.). No paper establishes $\mathrm{ex}(n, C_6[r]) = O(n^{2 - 1/(2r-1)})$ or $\mathrm{ex}(n, \theta_{3, t}[r]) = O(n^{2 - 1/(2r-1)})$ for $r \ge 3$.
   - Note: Zenodo `10.5281/zenodo.25539100` (Quintero, Dec 2026) studies unblown-up even theta graphs $\theta_{k, t}$ (dependence on $t$), not $r$-blow-ups $\theta_{3, t}[r]$.
9. `ops/ztitle.py 147`: found 3 December 2026 Zenodo notes by Yi Yu on Janzer's odd-$r$ conjecture — completely disjoint from our even-$r$ / $\theta_{3, t}[r]$ / $C_6[r]$ / cyclomatic rooted-power theorems.
10. Opened primary papers via `ops/axget.py`:
   - `2006.01062` (Janzer [Ja23]), `2109.06110` (Janzer [Ja23b]), `2006.05897` (Janzer–Methuku–Nagy [JMN22]).

## 3. Failed Attempts & Obstructions Discovered

1. **Unconditional odd-$r \ge 5$ bound via $C_{2\ell}[t] \square K_2$ and $K_{t+1, M}$-freeness:**
   At $e(G) = n^{2 - \alpha}$, the auxiliary matching graph $\mathcal{A}$ handles $(t+1)$-codegrees up to $M_{\mathrm{allowed}} = n^{2 - (2t+1)\alpha - \delta}$, while $K_{t+2, s}$-freeness only bounds $(t+1)$-codegrees by $O(n / d) = O(n^\alpha)$. Comparing exponents: $2 - (2t+1)\alpha < \alpha \iff \alpha > \frac{1}{t+1} = \frac{2}{r+1}$. Thus naive $K_{t+2, s}$-freeness meets the trivial even-$(r+1)$ barrier $\frac{2}{r+1}$ exactly.
2. **Blow-up of Janzer's $3$-regular graph $H_{k, \ell}[s]$ for odd $s \ge 3$ ($r = 3s \in \{9, 15, 21, \dots\}$):**
   Although $e(G_0) \ge \gamma N^{4/3 + \varepsilon s}$ matches the exact edge density of Janzer [Ja23b] on $N = \binom{n}{s}$ vertices, two obstructions block transferring [Ja23b] directly to $G_0$: (a) dyadic subgraphs of $G_0$ can have arbitrarily unbalanced degrees $D_1 \ll D_2$, breaking Subcase B2; and (b) pairs of $s$-sets sharing $s - 1$ ground vertices generate overwhelming numbers of non-disjoint $C_4$'s in $G_0$ even in random graphs $G(n, n^{-2/(3s)})$.
3. **Spanning $(2t+1)$-regular subgraphs of $C_{2k}[t+1]$:**
   For $t = 2$, any $5$-regular subgraph of $C_{2k}[3]$ has every vertex in $V_{i+1}$ missing at most $1$ of the $6$ vertices in $V_i \cup V_{i+2}$, so the $3$ vertices of $V_{i+1}$ miss at most $3$ vertices combined and always share $\ge 3$ common neighbors, forcing $K_{3, 3}$ (hence $\mathrm{ex} = \Omega(n^{5/3})$).
4. **Unbalanced blow-ups $\theta_{3, t}[a, b]$ ($a < b$):**
   The analogous $P_3[a, b]$ method hits $\alpha = \frac{1}{a + b - 1} \le \frac{1}{2a}$, which does not improve Füredi's bound $2 - \frac{1}{2a}$ when $b > a$. Only the balanced case $a = b = r$ beats Füredi ($\frac{1}{2r - 1} > \frac{1}{2r}$).
5. **Pushing $\theta_{3, t}[r]$ past $\alpha = \frac{1}{2r - 1}$ for $r \ge 3$:**
   Although Lemmas 9 and 10 retain a spare factor $n^{(r - 2)/(2r - 1)}$ at $\alpha = \frac{1}{2r - 1}$, both Lemma 7 Substep 2b ($\beta \ge (r - 1)\alpha$) and Lemma 8 Case (z) ($2r\beta - r \ge -r\alpha$) tighten simultaneously at $\alpha = \frac{1}{2r - 1}$, making $2 - \frac{1}{2r - 1}$ the exact natural barrier of the $P_3[r]$-degeneracy method.

## 4. Verification Plan & Bug Caught During Verification

- `verify_all.py`: exact `Fraction` exponent verification ($r = 2..50$ + barrier negative control), constructive Lemma 1 execution (+ star negative control), exact rational Markov stationarity/reversibility/Lemma 2 checks (+ sparse matching negative control), explicit $C_6[r]$ and $\theta_{3, t}[r]$ construction and $K_{2r, 2r}$-freeness (+ $C_4[r]$ and collision negative controls), exhaustive Theorem 3 checks on $a \le 4$, $F_s$ ($s = 3..12$), and $P_3[r]$ ($r = 2..4$) (+ negative controls).
- `verify_independent.py`: independent explicit log-scale finite $M_0(r, t)$ gate solver ($r = 2..5, t = 1..3$ + low-$M_0$ negative control), exhaustive weighted $P_3[2]$ homomorphism enumeration (+ sparse negative control), cyclic $\mathbb{Z}/6\mathbb{Z}$ $C_6[r]$ $K_{r+1, r+1}$-freeness + algebraic $(p, q)$ check (+ $r = 1$ negative control), and exhaustive check of all 728 connected labeled 5-vertex internal graphs with both deg-1 and deg-2 roots (+ root-edge negative control).
- **Bug caught by `verify_all.py`:** In an earlier draft of Corollary 1.1, we wrote $k \ge 5$ for $r = 2$ in [Ja23, Thm. 1.15]; `verify_all.py` caught that at $r = 2, k = 5$, $2 - 1/2 + 1/6 = 5/3$ is equality (with an extra log factor), so strict inequality requires $k \ge 6$ ($24$ vertices). Fixed in both `PROOF.md` and `body.md`.
