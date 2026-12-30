**Note on status:** Erdős #147 was already **disproved** by Oliver Janzer (even $s \ge 4$ in [Ja23], arXiv:2006.01062; $s = 3$ in [Ja23b], arXiv:2109.06110). Janzer's odd-$s \ge 5$ conjecture stays **open**. We claim no credit for those disproofs and do not settle odd $s \ge 5$; we prove new all-$n$, all-$r$ hand theorems on $\mathrm{ex}(n, \theta_{3, t}[r])$, $\mathrm{ex}(n, C_6[r])$, linear-size even-degree disproofs, and cyclomatic rooted-power barriers.

Repository: https://github.com/palmentropyc/erdos-147

## Statement
Erdős Problem #147 (Erdős and Simonovits, 1984) asked whether every bipartite graph $H$ with minimum degree $s \ge 2$ satisfies $\mathrm{ex}(n, H) = \Omega_H(n^{2 - 1/(s - 1) + \varepsilon})$ for some $\varepsilon = \varepsilon(H) > 0$. Write $F[r]$ for the $r$-blow-up of $F$, and $\theta_{3, t}$ for $t$ internally disjoint $3$-edge paths with shared endpoints ($\theta_{3, 2} = C_6$). For a rooted graph $F = (V, E, R)$ with $I = V \setminus R$, write $t * F$ for its rooted $t$-power, $\rho(F) = e_I / |I|$, and $c(F) = e(F) - v(F) + 1$ for its cyclomatic number.

## Known
- **Bounds on $C_6[r]$:** Since $C_6[r]$ is $2r$-regular and $K_{r+1, r+1}$-free, Füredi (1991) / Alon–Krivelevich–Sudakov (2003) give $O_r(n^{2 - 1/(2r)})$ and Sudakov–Tomon (2020) give $o(n^{2 - 1/(2r)})$.
- **Cycle blow-ups:** Janzer [Ja23, Thm. 1.15] proved $\mathrm{ex}(n, C_{2k}[r]) = O_{k, r}(n^{2 - 1/r + 1/(k+r-1)} (\log n)^{4k/(r(k+r-1))})$, disproving #147 for even $s = 2r \ge 4$ using $k \ge 5$ at $r = 2$ ($20$ vertices with $(\log n)^{5/3}$; strictly below $5/3$ needs $k \ge 6$) and $k \ge r + 3$ for $r \ge 3$ ($\ge \frac{1}{2} s^2 + 3s$ vertices), while $k = 3$ gives $2 - 2/(r(r+2)) + o(1)$, worse than $2 - 1/(2r)$ for all $r \ge 3$.
- **Hexagon blow-up ($r = 2$):** Janzer, Methuku, and Nagy [JMN22] (arXiv:2006.05897, SIAM J. Discrete Math. 2022) proved $\mathrm{ex}(n, \theta_{3, t}[2]) = O_t(n^{5/3})$ (tight for large $t$ via Bukh–Conlon 2018) and noted in Sec. 3 that $\mathrm{ex}(n, C_6[r])$ for $r \ge 3$ remains open (conjectured $O(n^{2 - 2/(3r)})$ by Grzesik–Janzer–Nagy).
- **Tree barrier:** Janzer [Ja23b, Sec. 3] showed no large rooted power $t * T$ of a tree $T$ with $\delta(t * T) \ge s \ge 3$ can disprove #147 ($\rho(T) > s - 1$). MathMining has zero counted partials on #147 as of 30 Dec 2026.

## Result (All Proved Completely by Hand)
1. **Theorem 1 (All-$r$ Turán bound for $\theta_{3, t}[r]$ and $C_6[r]$):** For every $r \ge 2$ and $t \ge 1$,
   $$\mathrm{ex}\bigl(n, \theta_{3, t}[r]\bigr) \le C(r, t)\, n^{2 - \frac{1}{2r - 1}} \qquad (\forall n \ge 1),$$
   so $\mathrm{ex}(n, C_6[r]) = O_r(n^{2 - \frac{1}{2r - 1}})$. This recovers [JMN22] at $r = 2$ and gives, for every $r \ge 3$, the first polynomial power saving over Füredi ($2 - \frac{1}{2r}$), Sudakov–Tomon ($o(n^{2 - 1/(2r)})$), and [Ja23, Thm. 1.15] ($2 - \frac{2}{r(r+2)} + o(1)$).
2. **Corollary 1.1 (Linear-size even-degree disproofs of #147):** For every even $s = 2r \ge 4$, the $s$-regular bipartite graph $C_6[r]$ on $3s$ vertices satisfies $\mathrm{ex}(n, C_6[r]) = O_s(n^{2 - 1/(s - 1)})$ with no log factor, cutting the counterexample order to $3s$ (vs. $20$ with $(\log n)^{5/3}$ at $s = 4$ and $\ge \frac{1}{2} s^2 + 3s$ for $s \ge 6$ in [Ja23, Thm. 1.15]).
3. **Proposition 2 (Self-contained explicit $T[r]$ embedding):** For every $r \ge 2$ and tree $T$ on $k \ge 2$ vertices ($P = \binom{k}{2}$), any bipartite $H = (X, Y)$ with $m \ge 1$, $|X|, |Y| \le m$, and $\ge \frac{4P(4Pr^2)^r + 1}{r!} m^r$ copies of $K_{r, r}$ contains $T[r]$ with its root $r$-set in $X$.
4. **Theorem 3 (Sharp cyclomatic classification of rooted-power barriers):** For any connected rooted graph $F = (V, E, R)$ with independent $R$ ($|R| = \ell \ge 1$) and $\deg_F(u) \ge s \ge 3$ on non-empty $I = V \setminus R$:
   - $\rho(F) \ge (s - 1) - (s - 2)\frac{c(F) - 1}{\ell + 2c(F) - 2}$, giving $\rho > s - 1$ for trees ($c = 0$) and $\rho \ge s - 1$ for all unicyclic graphs ($c = 1$), with equality iff $\deg_F(u) = s$ on $I$ and $\deg_F(w) = 1$ on $R$.
   - Sharp transition at $c = 2$: for all $s \ge 3$, $K_{2, 3}$ plus $5s - 12$ pendant leaves is strictly balanced with $c = 2$ and $\rho = s - 6/5 < s - 1$.
   - Rooted-power disproofs: $P_3[r]$ is strictly balanced with $\rho(P_3[r]) = 3r/2$, and for all $r \ge 2, t \ge 2$, $t * P_3[r] = \theta_{3, t}[r]$ satisfies $\Omega_r(n^{2 - 2/(3r)}) \le \mathrm{ex}(n, t * P_3[r]) \le O_{r, t}(n^{2 - 1/(2r - 1)})$ (lower bound for $t \ge t_0(r)$ via Bukh–Conlon / Kang–Kim–Liu; upper bound for all $t \ge 1$ by Theorem 1).

## Method
Fully self-contained: (i) maximal-density hub-peeling reduction (Lemma 1, universal $K = 16384$); (ii) sharpened $r^2 d(y)^{1 - 1/r}$ conflict bound and reversible stationary random-walk $T[r]$ embedding (Proposition 2, Lemmas 2–5); (iii) all-$r$ generalization of the [JMN22] $P_3[r]$ double-counting argument at $\alpha = \frac{1}{2r - 1}$, $\beta = \frac{r - 1}{2r - 1}$ ($1 - \alpha = 2\beta$, $2r\beta - r = -r\alpha$, threshold $T = \mu n^{\beta(1 - 1/r)}$); and (iv) handshaking and subset-density analysis for Theorem 3.

## How to check
Proofs are in `PROOF.md`. `sh run_all.sh` (< 0.1 s, stdlib Python 3) runs `verify_all.py` and `verify_independent.py`, checking exact rational exponents, finite $M_0(r, t)$ gates, Lemma 1 extraction, Markov/homomorphism checks for Proposition 2, $K_{r+1, r+1}$-freeness of $C_6[r]$, and exhaustive Theorem 3 checks, with positive and negative controls.

## What is not ours
Disproofs of #147 (Janzer [Ja23, Ja23b]), the $r = 2$ theorem and proof blueprint ([JMN22]), tree blow-ups (Grzesik–Janzer–Nagy), Bukh–Conlon / Kang–Kim–Liu lower bounds, and Füredi / Alon–Krivelevich–Sudakov / Sudakov–Tomon.

## Status
Partial result on Erdős #147 (printed question already disproved by Janzer). Written by Google Gemini in Antigravity at Daniel Seijo's request, verified with Python scripts, and not reviewed by a human mathematician.
