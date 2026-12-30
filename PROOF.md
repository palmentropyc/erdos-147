# Erdős Problem #147: All-$r$ Turán Bounds for Blow-Ups of $\theta_{3,t}$ and $C_6$, Linear-Size Even-Degree Disproofs, and Cyclomatic Rooted-Power Barriers

**Status of the printed problem:** Erdős Problem #147 itself was already **disproved** by Oliver Janzer: first for all even $s \ge 4$ in [Ja23] (using $C_{2k}[s/2]$ for large $k$) and then for $s = 3$ in [Ja23b]. Janzer's subsequent conjecture ([Ja23, Conjecture 6.3]; [Ja23b, Conjecture 3.1]) that for every odd $s \ge 5$ and $\varepsilon > 0$ there exists an $s$-regular graph $H$ with $\mathrm{ex}(n, H) = O(n^{2 - 2/s + \varepsilon})$ remains **open**. Nothing in this note resolves Janzer's odd-$s \ge 5$ conjecture or changes the known status of the printed question.

Instead, we prove by hand three genuinely new all-$n$, all-$r$ theorems directly advancing the Turán theory around Erdős Problem #147, the blow-up conjecture of Grzesik–Janzer–Nagy, the hexagon blow-up open problem of Janzer–Methuku–Nagy [JMN22, Section 3], and Janzer's rooted-power barrier remark [Ja23b, Section 3].

---

## 1. Statement and Context

For a graph $H$ and integer $n \ge 1$, the Turán number $\mathrm{ex}(n, H)$ is the maximum number of edges in an $n$-vertex $H$-free graph. **Erdős Problem #147** (conjectured by Erdős and Simonovits; see [Ja23, Conjecture 1.16] and [Ja23b, Section 1]) asked whether every bipartite graph $H$ with minimum degree $s \ge 2$ satisfies
$$\mathrm{ex}(n, H) = \Omega_H\!\left(n^{2 - \frac{1}{s - 1} + \varepsilon}\right)$$
for some $\varepsilon = \varepsilon(H) > 0$. By the standard probabilistic deletion method, every bipartite graph $H$ with minimum degree $s \ge 2$ satisfies $\mathrm{ex}(n, H) = \Omega_H(n^{2 - \frac{2}{s} + \delta})$ for some $\delta = \delta(H) > 0$.

For a graph $F$ and positive integer $r$, the **$r$-blow-up** $F[r]$ is obtained by replacing each vertex of $F$ by an independent set of size $r$ and each edge of $F$ by a complete bipartite graph $K_{r, r}$. Let $\theta_{k, t}$ denote the theta graph consisting of $t$ internally vertex-disjoint paths of length $k$ sharing the same two endpoints; in particular $\theta_{3, 2} = C_6$, and $C_6[r] = \theta_{3, 2}[r]$ is a $2r$-regular bipartite graph on $6r$ vertices.

### What Was Known

1. **General maximum-degree bounds:** Since every vertex in one part of $\theta_{3, t}[r]$ (and of $C_6[r]$) has degree $2r$ (for $C_6[r]$, both parts are $2r$-regular), the Füredi (1991) / Alon–Krivelevich–Sudakov (2003) theorem (cited in [Ja23b, Theorem 1.1] and [JMN22, Section 1]) gives $\mathrm{ex}(n, C_6[r]) = O_r(n^{2 - \frac{1}{2r}})$. Since $C_6[r]$ is $K_{2r, 2r}$-free, Sudakov–Tomon (2020) (cited in [JMN22, Section 1]) improved this to $\mathrm{ex}(n, C_6[r]) = o(n^{2 - \frac{1}{2r}})$ without a power saving.
2. **Janzer's cycle blow-up bound [Ja23, Theorem 1.15]:** For all $r \ge 1$ and $k \ge 2$,
   $$\mathrm{ex}(n, C_{2k}[r]) = O_{k, r}\!\left(n^{2 - \frac{1}{r} + \frac{1}{k + r - 1}} (\log n)^{\frac{4k}{r(k + r - 1)}}\right).$$
   For fixed $s = 2r \ge 4$, disproving Erdős Problem #147 via [Ja23, Theorem 1.15] requires $\frac{1}{r} - \frac{1}{k + r - 1} \ge \frac{1}{2r - 1}$, i.e., $k \ge 5$ when $r = 2$ ($20$ vertices, giving $O(n^{5/3}(\log n)^{5/3}) = o(n^{5/3+\varepsilon})$ for all $\varepsilon > 0$; strictly lowering the polynomial exponent below $5/3$ requires $k \ge 6$, $24$ vertices) and $k \ge r + 3$ when $r \ge 3$ (at least $2r(r + 3) = \frac{1}{2} s^2 + 3s$ vertices, quadratic in $s$). At $k = 3$ ($C_6[r]$), Janzer's exponent $2 - \frac{2}{r(r + 2)}$ is strictly *worse* than Füredi's $2 - \frac{1}{2r}$ for every $r \ge 3$.
3. **The $r = 2$ hexagon blow-up [JMN22, Theorems 1.3–1.4]:** Janzer, Methuku, and Nagy proved $\mathrm{ex}(n, \theta_{3, t}[2]) = O_t(n^{5/3})$ for every $t \ge 1$ (tight for sufficiently large $t$ via Bukh–Conlon 2018), matching the Grzesik–Janzer–Nagy conjecture $\mathrm{ex}(n, C_{2k}[r]) = O(n^{2 - \frac{1}{r} + \frac{1}{kr}})$ at $k = 3, r = 2$. In [JMN22, Section 3] they explicitly noted that proving the conjectured upper bound for $\mathrm{ex}(n, C_6[r])$ for general $r \ge 3$ remains open.
4. **Rooted-power barrier for trees [Ja23b, Section 3]:** For a rooted graph $F = (V, E, R)$ with root set $R \subsetneq V$ and non-root set $I = V \setminus R$, write $t * F$ for the rooted $t$-power obtained by taking $t$ vertex-disjoint copies of $F$ and identifying the $t$ copies of each root, and put $\rho_F(S) := e_S / |S|$ for non-empty $S \subseteq I$ (where $e_S$ counts edges incident to $S$) and $\rho(F) := \rho_F(I)$. $F$ is *balanced* if $\rho(F) \le \rho_F(S)$ for all non-empty $S \subseteq I$. Bukh and Conlon (2018) and Kang, Kim, and Liu (2021) (cited in [JMN22, Theorem 1.5]) proved that if $F$ is balanced then $\mathrm{ex}(n, t * F) = \Omega_F(n^{2 - 1/\rho(F)})$ for all sufficiently large $t \ge t_0(F)$. In [Ja23b, Section 3], Janzer proved that if $T$ is a tree (with leaves as roots) and $t * T$ has minimum degree at least $s \ge 3$, then $\rho(T) > s - 1$, so no large rooted power of a tree can disprove Erdős Problem #147.

---

## 2. Main Results (All Proved Completely by Hand)

**Theorem 1 (All-$r$ Turán Bound for $\theta_{3, t}[r]$ and $C_6[r]$).**
*For every integer $r \ge 2$ and every integer $t \ge 1$, there exists a constant $C = C(r, t) > 0$ such that for every integer $n \ge 1$,*
$$\mathrm{ex}\bigl(n, \theta_{3, t}[r]\bigr) \le C \, n^{2 - \frac{1}{2r - 1}}.$$
*In particular, for the $2r$-regular $6r$-vertex bipartite graph $C_6[r] = \theta_{3, 2}[r]$,*
$$\mathrm{ex}\bigl(n, C_6[r]\bigr) = O_r\!\left(n^{2 - \frac{1}{2r - 1}}\right).$$

**Corollary 1.1 (Linear-Size Disproof of Erdős Problem #147 for Every Even Degree $s \ge 4$).**
*For every even integer $s = 2r \ge 4$, the $s$-regular bipartite graph $C_6[r]$ on $3s$ vertices satisfies $\mathrm{ex}(n, C_6[r]) = O_s(n^{2 - \frac{1}{s - 1}})$ (with no logarithmic factor). This disproves the Erdős–Simonovits #147 conjecture for every even $s \ge 4$ with linear vertex count $3s$ (compared to $20$ vertices with a $(\log n)^{5/3}$ factor at $s = 4$, and $\ge \frac{1}{2} s^2 + 3s$ vertices for all even $s \ge 6$, in [Ja23, Theorem 1.15]), and for every $r \ge 3$ provides the first polynomial power saving on $\mathrm{ex}(n, C_6[r])$ and $\mathrm{ex}(n, \theta_{3, t}[r])$ over Füredi's $2 - \frac{1}{2r}$, Sudakov–Tomon's $o(n^{2 - \frac{1}{2r}})$, and [Ja23, Theorem 1.15]'s $2 - \frac{2}{r(r+2)} + o(1)$.*

To make the proof of Theorem 1 completely self-contained (requiring neither Jiang–Seiver regularization nor Grzesik–Janzer–Nagy as black boxes), we prove both a universal almost-regular bipartite reduction (Lemma 1) and an explicit-constant general-$r$ tree-blow-up embedding theorem (Proposition 2).

**Proposition 2 (Self-Contained Explicit-Constant Tree-Blow-Up Embedding, All $r \ge 2$).**
*Let $r \ge 2$, let $T$ be a tree on $k \ge 2$ vertices with root $v_0 \in V(T)$, and set $P := \binom{k}{2}$ and*
$$C_1(T, r) := \frac{4 P (4 P r^2)^r + 1}{r!}.$$
*If $H = (X, Y)$ is a bipartite graph with $m \ge 1$ and $|X|, |Y| \le m$ containing at least $C_1(T, r) m^r$ copies of $K_{r, r}$, then $H$ contains a copy of $T[r]$ whose $r$-set corresponding to $v_0$ lies in $X$.*

**Theorem 3 (Sharp Cyclomatic-Number Classification of Rooted-Power Barriers to #147).**
*Let $s \ge 3$ be an integer, and let $F = (V, E, R)$ be a connected rooted graph with non-empty non-root set $I = V \setminus R$ and non-empty independent root set $R$ ($e(F[R]) = 0$) such that $\deg_F(u) \ge s$ for every $u \in I$. Write $\ell := |R|$, $a := |I|$, and let $c(F) := e(F) - v(F) + 1 \ge 0$ be the cyclomatic number (first Betti number) of $F$.*
1. *(Universal cyclomatic lower bound).* We have $\ell + 2c(F) - 2 \ge s - 2 \ge 1$ and
   $$\rho(F) \ge (s - 1) - (s - 2)\frac{c(F) - 1}{\ell + 2c(F) - 2}.$$
   In particular:
   - *Trees ($c(F) = 0$):* $\rho(F) \ge (s - 1) + \frac{s - 2}{\ell - 2} > s - 1$ (recovering [Ja23b, Section 3]).
   - *Unicyclic graphs ($c(F) = 1$):* $\rho(F) \ge s - 1$, with equality if and only if $\deg_F(u) = s$ for every $u \in I$ and $\deg_F(w) = 1$ for every $w \in R$ (equivalently, $F[I]$ is a connected unicyclic graph and $R$ consists of pendant leaves). Thus no balanced unicyclic rooted graph can produce a Bukh–Conlon exponent polynomially below $2 - \frac{1}{s - 1}$.
2. *(Sharp transition at $c(F) = 2$).* For every $s \ge 3$, let $F_s$ be the connected bipartite rooted graph obtained from $K_{2, 3}$ (vertex set $I$, $|I| = 5$) by attaching $s - \deg_{K_{2, 3}}(u)$ pendant leaves to each $u \in I$ (forming $R$, $|R| = 5s - 12$). Then $c(F_s) = 2$, $R$ is an independent set, every $u \in I$ has degree $s$, and $F_s$ is strictly balanced with $\rho(F_s) = s - \frac{6}{5} < s - 1$.
3. *(Unconditional rooted-power disproofs of #147).* For every $r \ge 2$, the rooted graph $P_3[r]$ (with its two endpoint $r$-sets as roots $R$, $|R| = |I| = 2r$, $c(P_3[r]) = 3r^2 - 4r + 1$) is connected, bipartite, has $R$ independent, has every $u \in I$ of degree $2r$, and is strictly balanced with $\rho(P_3[r]) = \frac{3r}{2}$ (which is strictly less than $2r - 1$ for every $r \ge 3$). Combining Theorem 1 with the Bukh–Conlon / Kang–Kim–Liu lower bound yields, for every $r \ge 2$ and $t \ge 2$, that $t * P_3[r] = \theta_{3, t}[r]$ has minimum degree $2r$ and satisfies
   $$\Omega_r\!\left(n^{2 - \frac{2}{3r}}\right) \le \mathrm{ex}\bigl(n, t * P_3[r]\bigr) \le O_{r, t}\!\left(n^{2 - \frac{1}{2r - 1}}\right)$$
   (where the lower bound holds for $t \ge t_0(r)$ and the upper bound holds for all $t \ge 1$). Thus Janzer's no-counterexample barrier for rooted powers of trees fails completely for rooted graphs with cycles.

---

## 3. Notation and Preliminaries

For a graph $G = (V, E)$ and vertices $v_1, \dots, v_q \in V$, write $N(v_1, \dots, v_q) := \bigcap_{j=1}^q N_G(v_j)$ for their common neighborhood and $d(v_1, \dots, v_q) := |N(v_1, \dots, v_q)|$ for their codegree; for a set $A \subseteq V$ we write $N(A)$ and $d(A)$ identically. For $S \subseteq V$ and $v \in V$, write $d_S(v) := |N_G(v) \cap S|$. For a finite set $S$ and integer $r \ge 1$, let $\binom{S}{r}$ be the family of $r$-element subsets of $S$ and $S^{(r)}$ be the set of ordered $r$-tuples of pairwise distinct elements of $S$.

We use the standard convex extension of the binomial coefficient: for integer $r \ge 2$, define $f_r : [0, \infty) \to [0, \infty)$ by $f_r(x) := 0$ for $0 \le x < r - 1$ and $f_r(x) := \frac{1}{r!} \prod_{j=0}^{r-1} (x - j)$ for $x \ge r - 1$. Then $f_r$ is continuous on $[0, \infty)$, agrees with $\binom{k}{r}$ on all integers $k \ge 0$, satisfies $f_r'((r-1)^-) = 0 < \frac{1}{r} = f_r'((r-1)^+)$, and has $f_r''(x) = \frac{1}{r!} \sum_{i \neq j} \prod_{\ell \notin \{i, j\}} (x - \ell) > 0$ for $x > r - 1$. Hence $f_r$ is convex on $[0, \infty)$, so by Jensen's inequality any non-negative integers $d_1, \dots, d_N$ with mean $\bar{d} = \frac{1}{N} \sum_{i=1}^N d_i$ satisfy
$$\sum_{i=1}^N \binom{d_i}{r} = \sum_{i=1}^N f_r(d_i) \ge N f_r(\bar{d}).$$
Moreover, for any real $x \ge 2r$ and $0 \le j \le r - 1$ we have $x - j \ge x - r + 1 > x / 2$, giving
$$f_r(x) \ge \frac{(x/2)^r}{r!} \qquad (x \ge 2r).$$

---

## 4. Self-Contained Almost-Regular Bipartite Reduction

**Lemma 1 (Universal Almost-Regular Bipartite Reduction).**
*Let $\alpha \in (0, 1/2]$ and $C \ge 16$. Every $n$-vertex graph $G$ with $e(G) \ge C n^{2 - \alpha}$ contains a non-empty bipartite subgraph $G^*$ on $m$ vertices such that*
$$m > \left(\frac{C}{8}\right)^{1/\alpha}, \qquad \delta(G^*) \ge \frac{C}{8} m^{1 - \alpha}, \qquad \Delta(G^*) \le 16384 \, \delta(G^*).$$

*Proof.* Among all subgraphs $F \subseteq G$ with $v(F) \ge 1$, choose $G_1$ maximizing $e(F) / v(F)^{2 - \alpha}$. Set $m_1 := v(G_1)$ and $\gamma := e(G_1) / m_1^{2 - \alpha} \ge C \ge 16$. Since $e(G_1) \le \binom{m_1}{2} < \frac{1}{2} m_1^2$, we have $m_1^\alpha > 2\gamma \ge 32$, so $m_1 > 32^{1/\alpha} \ge 1024$.

Define the set of high-degree vertices
$$A := \left\{v \in V(G_1) : d_{G_1}(v) > 2048 \gamma m_1^{1 - \alpha}\right\}, \qquad a := |A|.$$
By handshaking, $2048 \gamma m_1^{1 - \alpha} a \le \sum_{v \in A} d_{G_1}(v) \le 2 e(G_1) = 2 \gamma m_1^{2 - \alpha}$ (strict if $a \ge 1$), whence $a < m_1 / 1024$ (since $m_1 > 1024$). Let $G_2 := G_1 - A$. Clearly $\Delta(G_2) \le 2048 \gamma m_1^{1 - \alpha}$. We claim that $e(G_2) \ge \frac{1}{2} e(G_1)$.

If $a = 0$, this is trivial. Suppose $a \ge 1$. Since $a < m_1 / 1024$, we have $m_1 - a > a$. By maximality of $G_1$ and $\alpha \le 1/2$,
$$e(G_1[A]) \le \gamma a^{2 - \alpha} = \left(\frac{a}{m_1}\right)^{2 - \alpha} e(G_1) < \left(\frac{1}{1024}\right)^{3/2} e(G_1) = \frac{1}{32768} e(G_1).$$
Now let $B$ be a uniformly random $a$-element subset of $V(G_1) \setminus A$. Every edge between $A$ and $V(G_1) \setminus A$ lies in $G_1[A \cup B]$ with probability $\frac{a}{m_1 - a} \ge \frac{a}{m_1}$, so
$$\frac{a}{m_1} e\bigl(G_1[A, V(G_1) \setminus A]\bigr) \le \mathbb{E}\bigl[e(G_1[A \cup B])\bigr].$$
On the other hand, $|A \cup B| = 2a$ always, so by maximality of $G_1$, every realization satisfies $e(G_1[A \cup B]) \le \gamma (2a)^{2 - \alpha} = (2a / m_1)^{2 - \alpha} e(G_1)$. Dividing by $a / m_1$ and using $2 - \alpha \le 2$, $1 - \alpha \ge 1/2$, and $a / m_1 < 1/1024$ gives
$$e\bigl(G_1[A, V(G_1) \setminus A]\bigr) \le 2^{2 - \alpha} \left(\frac{a}{m_1}\right)^{1 - \alpha} e(G_1) < 4 \left(\frac{1}{1024}\right)^{1/2} e(G_1) = \frac{1}{8} e(G_1).$$
Consequently, $e(G_2) = e(G_1) - e(G_1[A]) - e(G_1[A, V(G_1) \setminus A]) > (1 - \frac{1}{32768} - \frac{1}{8}) e(G_1) > \frac{1}{2} e(G_1)$.

Next, a uniformly random $2$-coloring of $V(G_2)$ keeps each edge with probability $1/2$, so $G_2$ has a bipartite subgraph $G_3$ with $e(G_3) \ge \frac{1}{2} e(G_2) \ge \frac{1}{4} e(G_1) = \frac{1}{4} \gamma m_1^{2 - \alpha}$. Iteratively delete any vertex of degree strictly less than $\frac{1}{8} \gamma m_1^{1 - \alpha}$ from $G_3$. Since $v(G_3) \le m_1$, fewer than $m_1 \cdot \frac{1}{8} \gamma m_1^{1 - \alpha} = \frac{1}{8} \gamma m_1^{2 - \alpha} < e(G_3)$ edges are deleted in total. Thus the remaining bipartite subgraph $G^*$ is non-empty, has $m := v(G^*) \le m_1$ vertices, and satisfies
$$\delta(G^*) \ge \frac{1}{8} \gamma m_1^{1 - \alpha} \ge \frac{C}{8} m^{1 - \alpha}, \qquad \Delta(G^*) \le \Delta(G_2) \le 2048 \gamma m_1^{1 - \alpha} \le 16384 \, \delta(G^*).$$
Finally, $m > \delta(G^*) \ge \frac{C}{8} m^{1 - \alpha}$ yields $m^\alpha > C / 8$, i.e., $m > (C / 8)^{1/\alpha}$. $\square$

---

## 5. Proof of Proposition 2 and Local Codegree Lemmas

We first prove the conflict-degree bound for the $r$-set auxiliary graph (sharpening the constant from $r^{r + 1}$ in [Ja23, Lemma 5.2] to $r^2$) and deduce Proposition 2.

**Lemma 2 (Conflict Degree in the $r$-Set Auxiliary Graph).**
*Let $r \ge 2$ and let $H = (X, Y)$ be a bipartite graph. Define the bipartite auxiliary graph $\mathcal{G}$ on parts $\binom{X}{r}$ and $\binom{Y}{r}$ by joining $A \in \binom{X}{r}$ and $B \in \binom{Y}{r}$ if and only if $H[A, B] = K_{r, r}$. Then for any $x, y \in V(\mathcal{G})$, the number of neighbors $z \in N_{\mathcal{G}}(y)$ such that $z \cap x \neq \emptyset$ (as subsets of $X \cup Y$) is at most $r^2 \, d_{\mathcal{G}}(y)^{1 - 1/r}$.*

*Proof.* If $x$ and $y$ lie in the same part of $\mathcal{G}$, then every $z \in N_{\mathcal{G}}(y)$ lies in the opposite part, so $z \cap x = \emptyset$ and the count is $0$. Otherwise, let $d := |N_H(y)|$, so $d_{\mathcal{G}}(y) = \binom{d}{r}$. If $d < r$, then $d_{\mathcal{G}}(y) = 0$ and the bound holds trivially. If $d \ge r$, then $\binom{d}{r} = \frac{d(d-1)\cdots(d-r+1)}{r!} \le \frac{d^r}{r!} \le d^r$, whence $d \ge \binom{d}{r}^{1/r}$. For any single vertex $v \in x$, the number of $z \in N_{\mathcal{G}}(y)$ containing $v$ is at most $\binom{d - 1}{r - 1} = \frac{r}{d} \binom{d}{r} \le r \binom{d}{r}^{1 - 1/r} = r \, d_{\mathcal{G}}(y)^{1 - 1/r}$. Summing over all $r$ vertices $v \in x$ gives at most $r^2 \, d_{\mathcal{G}}(y)^{1 - 1/r}$. $\square$

*Proof of Proposition 2.* Following the stationary random-walk tree-blow-up embedding method of [JMN22, Lemma 2.5] and Grzesik–Janzer–Nagy, let $\mathcal{G}$ be the auxiliary bipartite graph on $\binom{X}{r} \sqcup \binom{Y}{r}$ from Lemma 2. Since $m \ge 1$, we have $e(\mathcal{G}) = \# K_{r, r}(H) \ge C_1 m^r > 0$, while $|V(\mathcal{G})| = \binom{|X|}{r} + \binom{|Y|}{r} \le \frac{2 m^r}{r!}$. Hence the average half-degree $D := e(\mathcal{G}) / |V(\mathcal{G})|$ satisfies
$$D \ge \frac{r!}{2} C_1 > 2 P (4 P r^2)^r.$$
Define the stationary distribution $\mu$ on $V(\mathcal{G})$ by $\mu(x) := \frac{d_{\mathcal{G}}(x)}{2 e(\mathcal{G})}$. Since $\mathcal{G}$ is bipartite with parts $\binom{X}{r}$ and $\binom{Y}{r}$, we have $\sum_{x \in \binom{X}{r}} d_{\mathcal{G}}(x) = e(\mathcal{G})$, so $\mu\bigl(\binom{X}{r}\bigr) = \frac{1}{2}$.

Construct a random graph homomorphism $f : V(T) \to V(\mathcal{G})$ as follows. Fix a BFS ordering $v_0, v_1, \dots, v_{k - 1}$ of $V(T)$ rooted at $v_0$. Sample $f(v_0) \sim \mu$. For each $i = 1, \dots, k - 1$, let $p(v_i)$ be the unique parent of $v_i$ in the rooted tree $(T, v_0)$, and sample $f(v_i)$ uniformly at random from $N_{\mathcal{G}}(f(p(v_i)))$ (note that $d_{\mathcal{G}}(f(p(v_i))) \ge 1$ almost surely since $\mu$ is supported on vertices of positive degree), conditionally independently of all earlier choices given $f(p(v_i))$.

Consider any two distinct vertices $u, u' \in V(T)$ and let $u = w_0, w_1, \dots, w_\ell = u'$ ($\ell \ge 1$) be the unique path between them in $T$, with lowest common ancestor $w_q$ ($0 \le q \le \ell$). Let $P(x, y) := \mathbf{1}_{xy \in E(\mathcal{G})} / d_{\mathcal{G}}(x)$ be the simple random walk transition kernel on $\mathcal{G}$. It satisfies the detailed balance (reversibility) identity $\mu(x) P(x, y) = \frac{1}{2 e(\mathcal{G})} \mathbf{1}_{xy \in E(\mathcal{G})} = \mu(y) P(y, x)$, and hence stationarity $\sum_x \mu(x) P(x, y) = \mu(y)$. By induction along the tree path from $v_0$ to $w_q$, $f(w_q) \sim \mu$. Conditioned on $f(w_q)$, the sequences $(f(w_q), f(w_{q-1}), \dots, f(w_0))$ and $(f(w_q), f(w_{q+1}), \dots, f(w_\ell))$ are independent simple random walks starting at $f(w_q)$. By reversibility, for any $(x_0, \dots, x_\ell) \in V(\mathcal{G})^{\ell + 1}$,
$$\mathbb{P}\bigl(f(w_0) = x_0, \dots, f(w_\ell) = x_\ell\bigr) = \mu(x_q) \prod_{j=1}^q P(x_j, x_{j-1}) \prod_{j=q}^{\ell - 1} P(x_j, x_{j+1}) = \mu(x_0) \prod_{j=0}^{\ell - 1} P(x_j, x_{j+1}).$$
Thus $(f(w_0), \dots, f(w_\ell))$ is a stationary simple random walk of length $\ell$ on $\mathcal{G}$. In particular, $f(w_{\ell - 1}) \sim \mu$, and conditioned on $(f(w_0), f(w_{\ell - 1})) = (x, y)$, $f(w_\ell)$ is uniform on $N_{\mathcal{G}}(y)$.

Set $\varepsilon_0 := \frac{1}{2P}$. By Lemma 2, conditioned on $f(w_0) = x$ and $f(w_{\ell - 1}) = y$,
$$\mathbb{P}\bigl(f(u') \cap f(u) \neq \emptyset \;\big|\; f(w_0) = x, f(w_{\ell - 1}) = y\bigr) \le \min\!\left(1,\, r^2 d_{\mathcal{G}}(y)^{-1/r}\right).$$
Splitting according to whether $d_{\mathcal{G}}(y) \le \varepsilon_0 D$ or $d_{\mathcal{G}}(y) > \varepsilon_0 D$, we obtain
$$\mathbb{P}\bigl(f(u') \cap f(u) \neq \emptyset\bigr) \le \sum_{\substack{y \in V(\mathcal{G}) \\ d_{\mathcal{G}}(y) \le \varepsilon_0 D}} \frac{d_{\mathcal{G}}(y)}{2 e(\mathcal{G})} + r^2 (\varepsilon_0 D)^{-1/r} \le \frac{|V(\mathcal{G})| \varepsilon_0 D}{2 e(\mathcal{G})} + r^2 (\varepsilon_0 D)^{-1/r} = \frac{\varepsilon_0}{2} + r^2 (\varepsilon_0 D)^{-1/r}.$$
Since $\varepsilon_0 = \frac{1}{2P}$ and $D > 2P (4 P r^2)^r$, we have $r^2 (\varepsilon_0 D)^{-1/r} < \frac{1}{4P}$, so $\mathbb{P}(f(u) \cap f(u') \neq \emptyset) < \frac{1}{2P}$. By the union bound over all $P = \binom{k}{2}$ unordered pairs $\{u, u'\} \in \binom{V(T)}{2}$,
$$\mathbb{P}\bigl(\exists\, u \neq u' : f(u) \cap f(u') \neq \emptyset\bigr) < P \cdot \frac{1}{2P} = \frac{1}{2}.$$
Because $\mathbb{P}(f(v_0) \in \binom{X}{r}) = \frac{1}{2}$, with strictly positive probability we simultaneously have $f(v_0) \in \binom{X}{r}$ and $f(u) \cap f(u') = \emptyset$ for all distinct $u, u' \in V(T)$. Such a realization yields a genuine copy of $T[r]$ in $H$ with $f(v_0) \subseteq X$. $\square$

We next derive the two local codegree lemmas (generalizing Lemmas 2.3, 2.6, and 2.4 of [JMN22] to arbitrary $r \ge 2$).

**Lemma 3 (Bounding $2r$-Tuples with Large Codegree).**
*Let $r \ge 2$, $t \ge 1$, and let $G$ be a $\theta_{3, t}[r]$-free graph. Let $X, Y \in \binom{V(G)}{r}$ be disjoint $r$-sets and let $R \subseteq N(Y) \setminus X$. Then the number of ordered $r$-tuples $(z_1, \dots, z_r) \in R^{(r)}$ such that $d(X \cup \{z_1, \dots, z_r\}) \ge (2t + 2)r$ is at most $r^2 (t - 1) |R|^{r - 1}$.*

*Proof.* Choose a maximal family of pairwise disjoint $r$-sets $Z^{(1)}, \dots, Z^{(m)} \subseteq R$ such that $d(X \cup Z^{(i)}) \ge (2t + 2)r$ for every $1 \le i \le m$. If $m \ge t$, then we can greedily choose pairwise disjoint $r$-sets $W^{(1)}, \dots, W^{(t)}$ such that $W^{(i)} \subseteq N(X \cup Z^{(i)})$ and $W^{(i)}$ is disjoint from $X \cup Y \cup Z^{(1)} \cup \dots \cup Z^{(t)} \cup W^{(1)} \cup \dots \cup W^{(i-1)}$: at step $i \le t$, the union of already-used vertices has size $2r + tr + (i - 1)r \le (2t + 1)r$, leaving at least $(2t + 2)r - (2t + 1)r = r$ available vertices in $N(X \cup Z^{(i)})$. Then the $t$ paths $Y - Z^{(i)} - W^{(i)} - X$ ($1 \le i \le t$) of $r$-sets form a copy of $\theta_{3, t}[r]$ in $G$, a contradiction.

Hence $m \le t - 1$, so $U := \bigcup_{i=1}^m Z^{(i)}$ has size $mr \le (t - 1)r$. By maximality, every $(z_1, \dots, z_r) \in R^{(r)}$ with $d(X \cup \{z_1, \dots, z_r\}) \ge (2t + 2)r$ contains at least one vertex in $U$. There are at most $r$ choices for the coordinate landing in $U$, at most $(t - 1)r$ choices for that vertex, and at most $|R|^{r - 1}$ choices for the remaining $r - 1$ coordinates, giving at most $r^2 (t - 1) |R|^{r - 1}$ tuples. $\square$

**Lemma 4 (Embedding $T[r]$ from Large Degrees and $(r + 1)$-Stars).**
*Let $r \ge 2$, let $T$ be a tree on $k \ge 2$ vertices with root $v_0 \in V(T)$, and let $C_1 := C_1(T, r)$ from Proposition 2. Set*
$$C_2(T, r) := \max\!\left(4r,\; 4 (r!)^{2/r} C_1^{1/r},\; 8 \bigl(C_1 (r!)^2\bigr)^{1/r^2}\right).$$
*Let $H = (X, Y)$ be a bipartite graph such that $d_H(y) \ge C_2 |X|^{1 - 1/r}$ for every $y \in Y$, and suppose the number of $(r + 1)$-tuples $(y, x_1, \dots, x_r) \in Y \times X^{(r)}$ with $x_1, \dots, x_r \in N_H(y)$ is strictly greater than $C_2 |X|^r$. Then $H$ contains a copy of $T[r]$ with the $r$-set of $v_0$ embedded in $X$.*

*Proof.* Since the tuple count is strictly positive, $Y \neq \emptyset$. Picking any $y \in Y$ gives $|X| \ge d_H(y) \ge C_2 |X|^{1 - 1/r}$, so $|X| \ge C_2^r \ge (4r)^r \ge 2r$. Let $M := \sum_{A \in \binom{X}{r}} d_H(A) = \sum_{y \in Y} \binom{d_H(y)}{r}$.

*Case 1: $|Y| \le |X|$.* By hypothesis, $M > \frac{C_2}{r!} |X|^r$. Since $\binom{|X|}{r} \le \frac{|X|^r}{r!}$, the mean $r$-codegree $\bar{c} := M / \binom{|X|}{r}$ satisfies $\bar{c} > C_2 \ge 2r$. By Jensen's inequality for $f_r$, $|X| \ge 2r$, and $C_2 \ge 4 (r!)^{2/r} C_1^{1/r}$,
$$\# K_{r, r}(H) = \sum_{A \in \binom{X}{r}} \binom{d_H(A)}{r} \ge \binom{|X|}{r} f_r(\bar{c}) \ge \frac{|X|^r}{2^r r!} \cdot \frac{C_2^r}{2^r r!} = \frac{C_2^r}{(2^r r!)^2} |X|^r \ge C_1 |X|^r.$$
Since $|Y| \le |X|$, Proposition 2 with $m = |X|$ yields $T[r]$ with $v_0$ in $X$.

*Case 2: $|Y| > |X|$.* Every $y \in Y$ has $d_H(y) \ge C_2 |X|^{1 - 1/r} \ge C_2 \ge 2r$, so
$$M = \sum_{y \in Y} \binom{d_H(y)}{r} \ge |Y| \frac{(C_2 |X|^{1 - 1/r} / 2)^r}{r!} = \frac{C_2^r}{2^r r!} |Y| |X|^{r - 1}.$$
Hence $\bar{c} = M / \binom{|X|}{r} \ge (C_2 / 2)^r (|Y| / |X|) > (C_2 / 2)^r \ge (2r)^r \ge 2r$. By Jensen's inequality for $f_r$ and $C_2 \ge 8 (C_1 (r!)^2)^{1/r^2} \ge 2^{1 + 2/r} (C_1 (r!)^2)^{1/r^2}$,
$$\# K_{r, r}(H) \ge \binom{|X|}{r} f_r(\bar{c}) \ge \frac{|X|^r}{2^r r!} \cdot \frac{(\bar{c} / 2)^r}{r!} \ge \frac{C_2^{r^2}}{2^{r^2 + 2r} (r!)^2} |Y|^r \ge C_1 |Y|^r.$$
Since $|X| < |Y|$, Proposition 2 with $m = |Y|$ yields $T[r]$ with $v_0$ in $X$. $\square$

**Lemma 5 (Bounding $(r + 1)$-Tuples with Large Common Neighborhood).**
*For every $r \ge 2$ and $t \ge 1$, let $S_{2, t}$ be the subdivided star on $2t + 1$ vertices obtained by attaching $t$ disjoint paths of length $2$ to a central root $v_0$, and set $C_3(r, t) := C_2(S_{2, t}, r)$ from Lemma 4. Let $G$ be a $\theta_{3, t}[r]$-free bipartite graph, let $Z \in \binom{V(G)}{r}$ have $\ell := d(Z)$, and put*
$$R := \left\{v \in V(G) \setminus Z : d(Z \cup \{v\}) \ge C_3 \ell^{1 - 1/r}\right\}.$$
*Then the number of $(r + 1)$-tuples $(z', w_1, \dots, w_r)$ of distinct vertices with $z' \in R$ and $w_1, \dots, w_r \in N(Z \cup \{z'\})$ is at most $C_3 \ell^r$.*

*Proof.* Suppose for contradiction that the number of such $(r + 1)$-tuples exceeds $C_3 \ell^r$. Set $X := N(Z)$ ($|X| = \ell$) and $Y := R$. Since $G$ is bipartite and every $v \in R$ has at least one neighbor in $X = N(Z)$, all vertices of $R$ lie in the same bipartition class of $G$ as $Z$; hence $X \cap Y = \emptyset$, and $H := G[X, Y]$ satisfies $d_H(y) = d(Z \cup \{y\}) \ge C_3 |X|^{1 - 1/r}$ for every $y \in Y$. By Lemma 4, $H$ contains a copy of $S_{2, t}[r]$ with the root $v_0$ embedded as an $r$-set $U \subseteq X = N(Z)$, the $t$ internal vertices of $S_{2, t}$ embedded as pairwise disjoint $r$-sets $V^{(1)}, \dots, V^{(t)} \subseteq Y = R$ (all disjoint from $Z$ by definition of $R$), and the $t$ leaves embedded as pairwise disjoint $r$-sets $W^{(1)}, \dots, W^{(t)} \subseteq X = N(Z)$ (disjoint from $U$). Then the $t$ paths $U - V^{(i)} - W^{(i)} - Z$ ($1 \le i \le t$) of pairwise disjoint $r$-sets form a copy of $\theta_{3, t}[r]$ in $G$, a contradiction. $\square$

---

## 6. Proof of Theorem 1

Fix integers $r \ge 2$ and $t \ge 1$. Since $\theta_{3, 1}[r] \subseteq \theta_{3, 2}[r]$, replacing $t = 1$ by $t = 2$ only strengthens the theorem, so we assume without loss of generality that $t \ge 2$. Set
$$\alpha := \frac{1}{2r - 1}, \qquad \beta := \frac{r - 1}{2r - 1}, \qquad K := 16384, \qquad B := (2t + 2)r.$$
Observe the exact algebraic identities that govern all exponents below:
$$1 - r\alpha = \beta, \qquad (r - 1)\alpha = \beta, \qquad 1 - \alpha = 2\beta, \qquad 2r\beta - r = -r\alpha, \qquad \beta - \alpha = 2\beta - r\alpha = \frac{r - 2}{2r - 1} \ge 0.$$

By Lemma 1 (since $\alpha \le 1/3 \le 1/2$), to prove Theorem 1 with $C(r, t) := 8 M_0$ it suffices to prove that there exists a constant $M_0 = M_0(r, t) \ge 2$ such that every $K$-almost-regular bipartite graph $G$ on $n$ vertices with minimum degree $\delta = \delta(G) \ge M_0 n^{1 - \alpha} = M_0 n^{2\beta}$ (and hence $n > M_0^{1/\alpha}$) contains a copy of $\theta_{3, t}[r]$.

Suppose for contradiction that $G$ is a $\theta_{3, t}[r]$-free $K$-almost-regular bipartite graph on $n$ vertices with $\delta \ge M_0 n^{2\beta}$ (with $M_0 = M_0(r, t)$ chosen sufficiently large in terms of $r$ and $t$; each lemma below records its explicit threshold requirement on $M_0$).

### Step 1: Dyadic Degree-Density Lemma

**Lemma 6.** *For any subset $S \subseteq V(G)$ of size $s \ge n^\beta$, there exists $\lambda = \lambda(S) = 2^i$ (with integer $i \ge 1$) satisfying $(M_0 / 15)^{10/11} \le \lambda < 2 n^\alpha$ such that the set*
$$U(S) := \left\{v \in V(G) : \frac{\lambda}{2} s n^{-\alpha} < d_S(v) \le \lambda s n^{-\alpha}\right\}$$
*has size $|U(S)| \ge \frac{1}{15} \delta n^\alpha \lambda^{-11/10} \ge \frac{M_0}{15} n \lambda^{-11/10}$.*

*Proof.* Partition $V(G)$ into $U_0 := \{v : d_S(v) \le s n^{-\alpha}\}$ and $U_i := \{v : 2^{i - 1} s n^{-\alpha} < d_S(v) \le 2^i s n^{-\alpha}\}$ for $i \ge 1$. Double counting edges between $S$ and $V(G)$ yields
$$s \delta \le \sum_{i \ge 0} |U_i| \cdot 2^i s n^{-\alpha} \implies \sum_{i \ge 0} |U_i| 2^i \ge \delta n^\alpha.$$
Since $\sum_{i = 0}^\infty 2^{-i / 10} = (1 - 2^{-1/10})^{-1} < 15$, there exists $i \ge 0$ with $|U_i| 2^i \ge \frac{1}{15} 2^{-i / 10} \delta n^\alpha$, i.e., $|U_i| \ge \frac{1}{15} \delta n^\alpha 2^{-11i/10} \ge \frac{M_0}{15} n \cdot 2^{-11i/10}$ (using $\delta n^\alpha \ge M_0 n$). Since $|U_i| \le n$, we obtain $2^{11i/10} \ge M_0 / 15$, so $\lambda := 2^i \ge (M_0 / 15)^{10/11}$. For $M_0 \ge 34$ this forces $\lambda \ge 2$, hence $i \ge 1$. Since $U_i \neq \emptyset$, picking $v \in U_i$ gives $\frac{\lambda}{2} s n^{-\alpha} < d_S(v) \le s$, so $\lambda < 2 n^\alpha$. $\square$

### Step 2: Controlled Copies of $P_2[r]$ with Uniform Codegrees

**Lemma 7.** *For $M_0$ sufficiently large in terms of $r$ and $t$, there exist $X \in \binom{V(G)}{r}$, a subset $S \subseteq N(X)$ of size $s := |S| \ge n^\beta$, real numbers $\lambda \ge (M_0 / 15)^{10/11}$ and $\mu \ge \lambda^{r - 6/5}$, and a family $Q$ of $2r$-tuples $(y_1, \dots, y_r, z_1, \dots, z_r)$ of vertices of $G$ with size*
$$q := |Q| \ge \frac{4^{-r^2 - r}}{3360} \cdot \frac{s^r n^{r\beta} \lambda^{(r + 1)(r - 11/10)}}{\mu^{11/10}}$$
*such that every $(y_1, \dots, y_r, z_1, \dots, z_r) \in Q$ satisfies:*
1. *$y_1, \dots, y_r \in S$ are distinct, $z_1, \dots, z_r \in V(G) \setminus X$ are distinct, and $y_a z_b \in E(G)$ for all $a, b \in [r]$;*
2. *$d_S(z_b) \le \lambda s n^{-\alpha}$ for all $b \in [r]$;*
3. *$d(X \cup \{z_1, \dots, z_r\}) < B = (2t + 2)r$;*
4. *$\mu n^\beta \le d(z_1, \dots, z_r) < 2 \mu n^\beta$.*
*Moreover, $Q$ is closed under arbitrary permutations of $(y_1, \dots, y_r)$ and of $(z_1, \dots, z_r)$.*

*Proof.* First, we verify that there exists $X \in \binom{V(G)}{r}$ with $d(X) \ge n^\beta$. For $M_0 \ge 2r$, $\delta \ge M_0 n^{2\beta} \ge 2r$, so
$$\sum_{X \in \binom{V(G)}{r}} d(X) = \sum_{v \in V(G)} \binom{d(v)}{r} \ge n \frac{(\delta / 2)^r}{r!} \ge \frac{M_0^r}{2^r r!} n^{1 + 2r\beta}.$$
Dividing by $\binom{n}{r} \le n^r / r!$ and using $1 + 2r\beta - r = 1 + r(1 - \alpha) - r = 1 - r\alpha = \beta$ shows that some $X \in \binom{V(G)}{r}$ satisfies $d(X) \ge (M_0 / 2)^r n^\beta \ge n^\beta$.

Among all pairs $(X, S)$ with $X \in \binom{V(G)}{r}$, $S \subseteq N(X)$, and $|S| \ge n^\beta$, choose one minimizing the discrete value $\lambda(S) \in \{2^i : i \ge 1\}$ from Lemma 6. Write $\lambda := \lambda(S)$ and $s := |S| \ge n^\beta$.

*Substep 2a.* Set $U := U(S) \setminus X$. By Lemma 6, $\lambda < 2 n^\alpha$ and $\alpha \le 1/3$, so
$$|U(S)| \ge \frac{M_0}{15} n \lambda^{-11/10} \ge \frac{M_0}{15} \cdot 2^{-11/10} n^{1 - \frac{11}{10}\alpha} \ge \frac{M_0}{33} n^{19/30} \ge 2r$$
for $M_0 \ge 66r$. Thus $|U| \ge \frac{M_0}{30} n \lambda^{-11/10} \ge n \lambda^{-11/10}$ (for $M_0 \ge 30$). For every $v \in U$, since $s \ge n^\beta$ and $\beta - \alpha = \frac{r - 2}{2r - 1} \ge 0$, we have $d_S(v) > \frac{\lambda}{2} s n^{-\alpha} \ge \frac{\lambda}{2} \ge 2r$ (for $\lambda \ge 4r$). Hence the number of ordered $r$-tuples $Y = (y_1, \dots, y_r) \in S^{(r)}$ with $Y \subseteq N(v)$ is at least $(d_S(v) / 2)^r \ge (\frac{\lambda}{4} s n^{-\alpha})^r$. For each $Y \in S^{(r)}$, define
$$N^*(Y) := \left\{v \in N(Y) \setminus X : d_S(v) \le \lambda s n^{-\alpha}\right\}.$$
Summing over $v \in U$ and using $1 - r\alpha = \beta$ gives
$$\sum_{Y \in S^{(r)}} |N^*(Y)| \ge |U| \cdot 4^{-r} \lambda^r s^r n^{-r\alpha} \ge 4^{-r} s^r n^\beta \lambda^{r - 11/10}.$$
Since $|S^{(r)}| \le s^r$, Jensen's inequality (for the convex function $x \mapsto x^r$) yields
$$\sum_{Y \in S^{(r)}} |N^*(Y)|^r \ge s^r \left(4^{-r} n^\beta \lambda^{r - 11/10}\right)^r = 4^{-r^2} s^r n^{r\beta} \lambda^{r(r - 11/10)}.$$
Tuples $Y \in S^{(r)}$ with $|N^*(Y)| < n^\beta$ contribute at most $s^r n^{r\beta}$. Since $r - 11/10 \ge 9/10 > 0$, choosing $M_0$ large enough that $\lambda^{r(r - 11/10)} \ge 2 \cdot 4^{r^2}$ gives
$$\sum_{\substack{Y \in S^{(r)} \\ |N^*(Y)| \ge n^\beta}} |N^*(Y)|^r \ge \frac{1}{2} 4^{-r^2} s^r n^{r\beta} \lambda^{r(r - 11/10)}.$$

*Substep 2b.* Fix any $Y = (y_1, \dots, y_r) \in S^{(r)}$ with $R := N^*(Y)$ satisfying $|R| \ge n^\beta$. Since $R \subseteq N(Y)$, the minimality of $\lambda = \lambda(S)$ implies $\lambda(R) \ge \lambda$. By Lemma 6 applied to $R$, $|U(R)| \ge \frac{1}{15} \delta n^\alpha \lambda(R)^{-11/10}$, and every $w \in U(R)$ has $d_R(w) > \frac{\lambda(R)}{2} |R| n^{-\alpha} \ge \frac{\lambda}{2} \ge 2r$. Hence the number of ordered $(r + 1)$-tuples $(z_1, \dots, z_r, w) \in R^{(r)} \times V(G)$ with $w \in N(z_1, \dots, z_r)$ is at least
$$\frac{1}{15} \delta n^\alpha \lambda(R)^{-11/10} \cdot 4^{-r} \lambda(R)^r |R|^r n^{-r\alpha} = \frac{4^{-r}}{15} |R|^r \delta n^{-\beta} \lambda(R)^{r - 11/10} \ge \frac{4^{-r}}{15} |R|^r \delta n^{-\beta} \lambda^{r - 11/10},$$
using $(r - 1)\alpha = \beta$ and $\lambda(R) \ge \lambda$. We discard three bad subcollections of $(z_1, \dots, z_r, w)$:
1. *$w \in Y$:* at most $r |R|^r$. Since $\delta n^{-\beta} \ge M_0 n^\beta \ge M_0$, this is at most $\frac{1}{6}$ of the lower bound once $M_0 \ge 90 r \cdot 4^r$.
2. *$d(X \cup \{z_1, \dots, z_r\}) \ge B$:* by Lemma 3 (applicable since $R \subseteq N(Y) \setminus X$), there are at most $r^2 (t - 1) |R|^{r - 1}$ such $(z_1, \dots, z_r) \in R^{(r)}$, and each has at most $\Delta(G) \le K \delta$ choices for $w$. Since $|R| \ge n^\beta$, the ratio of this count to the lower bound is at most
   $$\frac{r^2 t K \delta |R|^{r - 1}}{\frac{4^{-r}}{15} |R|^r \delta n^{-\beta} \lambda^{r - 11/10}} = \frac{15 \cdot 4^r r^2 t K}{(|R| n^{-\beta}) \lambda^{r - 11/10}} \le \frac{15 \cdot 4^r r^2 t K}{\lambda^{r - 11/10}} \le \frac{1}{6}$$
   once $\lambda^{r - 11/10} \ge 90 \cdot 4^r r^2 t K$.
3. *$d(z_1, \dots, z_r) < n^\beta \lambda^{r - 6/5}$:* at most $|R|^r \cdot n^\beta \lambda^{r - 6/5}$. Using $\delta \ge M_0 n^{2\beta}$, the ratio to the lower bound is at most $\frac{15 \cdot 4^r}{M_0 \lambda^{1/10}} \le \frac{1}{6}$ once $M_0 \ge 90 \cdot 4^r$.

Thus at least $\frac{4^{-r}}{30} |R|^r \delta n^{-\beta} \lambda^{r - 11/10} \ge \frac{4^{-r}}{30} |R|^r n^\beta \lambda^{r - 11/10}$ tuples $(z_1, \dots, z_r, w)$ survive for this $Y$. Note that since $G$ is bipartite, $S \subseteq N(X)$ lies on the opposite side from $X$, $R \subseteq N(Y)$ lies on the same side as $X$, and $w \in N(R)$ lies on the same side as $Y$; hence $X, Y, Z$ are automatically pairwise disjoint (as $Z \subseteq R \subseteq V(G) \setminus X$).

Summing over all $Y \in S^{(r)}$ with $|N^*(Y)| \ge n^\beta$ produces at least
$$c_1 s^r n^{(r + 1)\beta} \lambda^{(r + 1)(r - 11/10)}, \qquad c_1 := \frac{4^{-r^2 - r}}{60},$$
tuples $(Y, Z, w)$ satisfying properties 1–3 and $d(Z) \ge n^\beta \lambda^{r - 6/5}$. Partition these tuples into buckets $j \ge 1$ according to $n^\beta \lambda^{r - 6/5} 2^{j - 1} \le d(Z) < n^\beta \lambda^{r - 6/5} 2^j$. Since $\sum_{j = 1}^\infty 2^{-j / 10} = 2^{-1/10} / (1 - 2^{-1/10}) < 14$, some $j \ge 1$ contains at least $\frac{c_1}{14} 2^{-j / 10} s^r n^{(r + 1)\beta} \lambda^{(r + 1)(r - 11/10)}$ tuples. Put $\mu := \lambda^{r - 6/5} 2^{j - 1} \ge \lambda^{r - 6/5}$ (and note $\mu \ge 2^{j - 1}$, so $2^{j / 10} \le 2^{1/10} \mu^{1/10} < 2 \mu^{1/10}$). Let $Q$ be the set of all $(Y, Z)$ satisfying properties 1–4 for this $\mu$. Each $(Y, Z) \in Q$ extends to at most $2 \mu n^\beta$ choices of $w \in N(Z)$, so
$$|Q| \ge \frac{c_1}{28} \cdot \frac{s^r n^{r\beta} \lambda^{(r + 1)(r - 11/10)}}{2^{j / 10} \mu} \ge \frac{c_1}{56} \cdot \frac{s^r n^{r\beta} \lambda^{(r + 1)(r - 11/10)}}{\mu^{11/10}} = \frac{4^{-r^2 - r}}{3360} \cdot \frac{s^r n^{r\beta} \lambda^{(r + 1)(r - 11/10)}}{\mu^{11/10}}.$$
Since conditions 1–4 depend only on the underlying sets $Y$ and $Z$, $Q$ is closed under permutations of $Y$ and of $Z$. $\square$

### Step 3: Many Pairs of $P_3[r]$'s Sharing Exactly One Internal Vertex in $Y$

**Lemma 8.** *In the setting of Lemma 7, for $M_0$ sufficiently large in terms of $r$ and $t$, there exists a set $\mathcal{A}$ of $(5r - 1)$-tuples $(y_1, y_2, \dots, y_r, z_1, \dots, z_r, w_1, \dots, w_r, y'_2, \dots, y'_r, z'_1, \dots, z'_r)$ of vertices of $G$ with size*
$$|\mathcal{A}| \ge \frac{\mu^{2r} n^{-r\alpha} q^2}{512 r^5 t^2}$$
*such that every tuple in $\mathcal{A}$ satisfies:*
- *(a) $(y_1, y_2, \dots, y_r, z_1, \dots, z_r) \in Q$ and $(y_1, y'_2, \dots, y'_r, z'_1, \dots, z'_r) \in Q$;*
- *(b) $w_1, \dots, w_r \in N(z_1, \dots, z_r, z'_1, \dots, z'_r)$;*
- *(c) $d(y_1, y_2, \dots, y_r, w_1, \dots, w_r) < B$ and $d(y_1, y'_2, \dots, y'_r, w_1, \dots, w_r) < B$;*
- *(d) all $6r - 1$ vertices in $X \cup \{y_1, y_2, \dots, y_r, z_1, \dots, z_r, w_1, \dots, w_r, y'_2, \dots, y'_r, z'_1, \dots, z'_r\}$ are distinct.*

*Proof.* Let $R_{\mathrm{ext}}$ be the set of $3r$-tuples $(Y, Z, W)$ such that $(Y, Z) \in Q$, $W = (w_1, \dots, w_r) \in (N(Z) \setminus Y)^{(r)}$, and $d(Y \cup W) < B$. (In bipartite $G$, $W \subseteq N(Z)$ is automatically disjoint from $X$ and $Z$.) Fix $(Y, Z) \in Q$. By property 4 of Lemma 7, $|N(Z) \setminus Y| \ge \mu n^\beta - r \ge \frac{1}{2} \mu n^\beta$ (for $\mu \ge 2r$), so the number of ordered $r$-tuples $W \in (N(Z) \setminus Y)^{(r)}$ is at least $\prod_{j=0}^{r-1} (\mu n^\beta - r - j) \ge \frac{3}{4} (\mu n^\beta)^r$ for $\mu$ sufficiently large. By Lemma 3 (with roles of $X, Y, R$ replaced by $Y, Z, N(Z) \setminus Y$), at most $r^2 (t - 1) (2 \mu n^\beta)^{r - 1}$ of these fail $d(Y \cup W) < B$. For $\mu \ge 4 r^2 t \cdot 2^{r - 1}$, this is at most $\frac{1}{4} (\mu n^\beta)^r$, so every $(Y, Z) \in Q$ extends to at least $\frac{1}{2} (\mu n^\beta)^r$ tuples in $R_{\mathrm{ext}}$. Thus
$$|R_{\mathrm{ext}}| \ge \frac{1}{2} q \mu^r n^{r\beta}.$$

For each $W \in V(G)^{(r)}$, let $h(W)$ be the number of $(Y, Z)$ with $(Y, Z, W) \in R_{\mathrm{ext}}$. The average value $\bar{h} := |R_{\mathrm{ext}}| / n^r$ satisfies (using $2r\beta - r = -r\alpha$):
$$\bar{h} \ge \frac{q \mu^r n^{r\beta}}{2 n^r} \ge \frac{4^{-r^2 - r}}{6720} \cdot (s n^{-\alpha})^r \cdot \lambda^{(r + 1)(r - 11/10)} \mu^{r - 11/10}.$$
Notice the exponent of $\lambda$ compared to $r$:
$$(r + 1)\!\left(r - \frac{11}{10}\right) - r = r^2 - \frac{11}{10} r - \frac{11}{10} \ge \frac{7}{10} > 0 \qquad (\forall r \ge 2),$$
and $r - 11/10 \ge 9/10 > 0$.

Fix any $W \in V(G)^{(r)}$ with $h := h(W) \ge \bar{h} / 2$. Choose a maximal family of pairwise disjoint $2r$-tuples $(Y^{(1)}, Z^{(1)}), \dots, (Y^{(m)}, Z^{(m)})$ extending $W$ in $R_{\mathrm{ext}}$. If $m \ge t$, then the $t$ paths $X - Y^{(i)} - Z^{(i)} - W$ ($1 \le i \le t$) of pairwise disjoint $r$-sets form a copy of $\theta_{3, t}[r]$ in $G$ (note $X \cap W = \emptyset$ by bipartiteness), a contradiction. Hence $m \le t - 1$, so the union $U_W := \bigcup_{i=1}^m (Y^{(i)} \cup Z^{(i)})$ has size $2rm < 2rt$. By maximality, every $(Y, Z)$ extending $W$ intersects $U_W$, so by the pigeonhole principle there exist $v \in U_W$ and a coordinate index $j \in \{1, \dots, 2r\}$ such that at least $\frac{h}{4 r^2 t}$ extensions $(Y, Z)$ of $W$ have their $j$-th coordinate equal to $v$.

*Case (z): The $j$-th coordinate lies in $Z$ (say $z_a = v$).* Then $y_1, \dots, y_r \in S \cap N(v)$ gives at most $d_S(v)^r \le (\lambda s n^{-\alpha})^r$ choices (by property 2 of Lemma 7), and given $Y$ and $W$, the remaining $r - 1$ coordinates of $Z$ lie in $N(Y \cup W)$ (size $< B$), giving at most $B^{r - 1}$ choices. Thus the number of such extensions is at most $B^{r - 1} (\lambda s n^{-\alpha})^r$. Comparing with $\frac{h}{4 r^2 t} \ge \frac{\bar{h}}{8 r^2 t}$, the ratio is at least
$$\frac{4^{-r^2 - r}}{53760 r^2 t B^{r - 1}} \cdot \lambda^{r^2 - \frac{11}{10} r - \frac{11}{10}} \mu^{r - 11/10} > 1$$
for $M_0$ sufficiently large, so Case (z) is impossible.

*Case (y): The $j$-th coordinate lies in $Y$ (say $y_a = v$).* Let $\mathcal{F}_W$ be the set of extensions $(Y, Z)$ of $W$ with $y_a = v$, so $M_W := |\mathcal{F}_W| \ge \frac{h}{4 r^2 t}$. Fix any $(Y, Z) \in \mathcal{F}_W$ and count how many $(Y', Z') \in \mathcal{F}_W$ intersect $\{y_b : b \neq a\} \cup Z$ in at least one vertex $u$:
- There are $2r - 1$ choices for $u \in (\{y_b : b \neq a\} \cup Z)$.
- If $y'_c = u$ for some $c \neq a$ ($r - 1$ choices for $c$): $y'_a = v$ and $y'_c = u$ are fixed, leaving at most $s^{r - 2}$ choices for the remaining $r - 2$ coordinates of $Y'$ in $S$, and at most $B^r$ choices for $Z' \subseteq N(Y' \cup W)$.
- If $z'_c = u$ for some $c \in [r]$ ($r$ choices for $c$): $y'_a = v$ and $z'_c = u$ are fixed, leaving at most $(\lambda s n^{-\alpha})^{r - 1}$ choices for $\{y'_b : b \neq a\} \subseteq S \cap N(u)$, and at most $B^{r - 1}$ choices for the remaining $r - 1$ coordinates of $Z'$ in $N(Y' \cup W)$.

Let us check that both counts are $o(M_W)$ as $M_0 \to \infty$:
1. Since $s \ge n^\beta$ and $2\beta - r\alpha = \frac{r - 2}{2r - 1} \ge 0$, we have $\frac{(s n^{-\alpha})^r}{s^{r - 2}} = s^2 n^{-r\alpha} \ge n^{2\beta - r\alpha} \ge 1$, so
   $$\frac{M_W}{s^{r - 2}} \ge \frac{4^{-r^2 - r}}{53760 r^2 t} \cdot \lambda^{(r + 1)(r - 11/10)} \mu^{r - 11/10} \gg (2r - 1)(r - 1) B^r.$$
2. Since $s n^{-\alpha} \ge n^{\beta - \alpha} \ge 1$, we have $\frac{(s n^{-\alpha})^r}{(\lambda s n^{-\alpha})^{r - 1}} = s n^{-\alpha} \lambda^{-(r - 1)} \ge \lambda^{-(r - 1)}$, so
   $$\frac{M_W}{(\lambda s n^{-\alpha})^{r - 1}} \ge \frac{4^{-r^2 - r}}{53760 r^2 t} \cdot \lambda^{r(r - 1) - \frac{r + 1}{10}} \mu^{r - 11/10} \gg (2r - 1) r B^{r - 1},$$
   where $r(r - 1) - \frac{r + 1}{10} \ge \frac{17}{10} > 0$ for all $r \ge 2$.

Hence for $M_0$ sufficiently large, each $(Y, Z) \in \mathcal{F}_W$ conflicts with at most $\frac{1}{2} M_W$ elements of $\mathcal{F}_W$, yielding at least $\frac{1}{2} M_W^2 \ge \frac{h(W)^2}{32 r^4 t^2}$ ordered pairs $((Y, Z), (Y', Z')) \in \mathcal{F}_W^2$ that are pairwise disjoint outside $\{y_a\} \cup W$. Swapping coordinates $1$ and $a$ simultaneously in both $Y$ and $Y'$ (which preserves $Q$ and $R_{\mathrm{ext}}$ by Lemma 7) maps these pairs into $\mathcal{A}$ with multiplicity at most $r$ (corresponding to the $r$ possible indices $a \in [r]$).

Finally, vertices $W$ with $h(W) < \bar{h} / 2$ contribute strictly less than $\frac{1}{2} |R_{\mathrm{ext}}|$ to $\sum_W h(W)$, so $\sum_{W : h(W) \ge \bar{h}/2} h(W) \ge \frac{1}{2} |R_{\mathrm{ext}}|$. By Cauchy–Schwarz,
$$|\mathcal{A}| \ge \frac{1}{r} \sum_{W : h(W) \ge \bar{h}/2} \frac{h(W)^2}{32 r^4 t^2} \ge \frac{1}{32 r^5 t^2} \cdot \frac{(\frac{1}{2} |R_{\mathrm{ext}}|)^2}{n^r} = \frac{|R_{\mathrm{ext}}|^2}{128 r^5 t^2 n^r} \ge \frac{\mu^{2r} n^{2r\beta - r} q^2}{512 r^5 t^2} = \frac{\mu^{2r} n^{-r\alpha} q^2}{512 r^5 t^2}.$$
Distinctness of all $6r - 1$ vertices in (d) follows directly from bipartiteness, $Z, Z' \subseteq V(G) \setminus X$, $W \cap (Y \cup Y') = \emptyset$, and disjointness of $\{y_2, \dots, y_r\} \cup Z$ from $\{y'_2, \dots, y'_r\} \cup Z'$. $\square$

### Step 4: Splitting $\mathcal{A}$ by $(r + 1)$-Codegrees and Deriving a Contradiction

Set the codegree threshold
$$T := \mu \, n^{\beta(1 - 1/r)}.$$
Partition $\mathcal{A} = \mathcal{A}_{\mathrm{high}} \sqcup \mathcal{A}'$, where $\mathcal{A}_{\mathrm{high}}$ consists of those tuples in $\mathcal{A}$ for which $d(z_i, z'_1, \dots, z'_r) \ge T$ for at least one $i \in [r]$, and $\mathcal{A}' := \mathcal{A} \setminus \mathcal{A}_{\mathrm{high}}$ consists of those with $d(z_i, z'_1, \dots, z'_r) < T$ for every $i \in [r]$.

**Lemma 9 (Upper Bound on $|\mathcal{A}_{\mathrm{high}}|$).**
*For $M_0$ sufficiently large in terms of $r$ and $t$, $|\mathcal{A}_{\mathrm{high}}| < \frac{1}{2} |\mathcal{A}|$.*

*Proof.* By symmetry among $i = 1, \dots, r$, it suffices to bound the number $E_1$ of tuples in $\mathcal{A}$ with $d(z_1, z'_1, \dots, z'_r) \ge T$, and show $r E_1 < \frac{1}{2} |\mathcal{A}|$.
1. Choose $(y_1, y'_2, \dots, y'_r, z'_1, \dots, z'_r) \in Q$: at most $q$ choices.
2. Put $Z' := \{z'_1, \dots, z'_r\}$ and $\ell := d(Z')$. By property 4 of Lemma 7, $\mu n^\beta \le \ell < 2 \mu n^\beta$, so
   $$C_3 \ell^{1 - 1/r} \le 2 C_3 \mu^{1 - 1/r} n^{\beta(1 - 1/r)} \le \mu n^{\beta(1 - 1/r)} = T$$
   once $\mu^{1/r} \ge 2 C_3$ (which holds for $M_0$ sufficiently large since $\mu \ge \lambda^{4/5} \ge (M_0 / 15)^{8/11}$). Thus Lemma 5 applies to $Z'$ and gives at most $C_3 \ell^r \le C_3 (2 \mu n^\beta)^r$ choices for $(z_1, w_1, \dots, w_r)$.
3. Choose $y_2, \dots, y_r \in S \cap N(z_1)$: by property 2 of Lemma 7, at most $(\lambda s n^{-\alpha})^{r - 1}$ choices.
4. Choose $z_2, \dots, z_r \in N(y_1, \dots, y_r, w_1, \dots, w_r)$: by property (c) of Lemma 8, at most $B^{r - 1}$ choices.

Multiplying yields $E_1 \le C_3 2^r B^{r - 1} \cdot q \mu^r n^{r\beta} (\lambda s n^{-\alpha})^{r - 1}$. Using Lemma 8 and Lemma 7,
$$\frac{|\mathcal{A}|}{r E_1} \ge \frac{\mu^{2r} n^{-r\alpha} q}{512 r^6 t^2 C_3 2^r B^{r - 1} \mu^r n^{r\beta} \lambda^{r - 1} s^{r - 1} n^{-(r - 1)\alpha}} \ge c_E(r, t) \cdot (s n^{-\alpha}) \cdot \lambda^{(r + 1)(r - 11/10) - (r - 1)} \cdot \mu^{r - 11/10},$$
where $c_E(r, t) := \frac{4^{-r^2 - r}}{3360 \cdot 512 r^6 t^2 C_3 2^r B^{r - 1}} > 0$. Here:
- $s n^{-\alpha} \ge n^{\beta - \alpha} = n^{\frac{r - 2}{2r - 1}} \ge 1$;
- $(r + 1)(r - 11/10) - (r - 1) = r(r - 1) - \frac{r + 1}{10} \ge 2 - \frac{3}{10} = \frac{17}{10} > 0$;
- $r - 11/10 \ge 9/10 > 0$.

Therefore $|\mathcal{A}| / (r E_1) > 2$ for $M_0$ sufficiently large, so $|\mathcal{A}_{\mathrm{high}}| \le r E_1 < \frac{1}{2} |\mathcal{A}|$. $\square$

**Lemma 10 (Upper Bound on $|\mathcal{A}'|$).**
*For $M_0$ sufficiently large in terms of $r$ and $t$, $|\mathcal{A}'| < \frac{1}{2} |\mathcal{A}|$.*

*Proof.* Fix any base tuple $(y_1, y_2, \dots, y_r, y'_2, \dots, y'_r, z'_1, \dots, z'_r)$ appearing in $\mathcal{A}'$, and let $g$ be the number of extensions $(Z, W) = (z_1, \dots, z_r, w_1, \dots, w_r)$ completing it to an element of $\mathcal{A}'$.

Choose a maximal family of pairwise disjoint $2r$-tuples $(Z^{(1)}, W^{(1)}), \dots, (Z^{(m)}, W^{(m)})$ extending this base in $\mathcal{A}'$. If $m \ge t$, then the $t$ paths $Y - Z^{(i)} - W^{(i)} - Z'$ ($1 \le i \le t$) of pairwise disjoint $r$-sets (where $Y = \{y_1, \dots, y_r\}$ and $Z' = \{z'_1, \dots, z'_r\}$) form a copy of $\theta_{3, t}[r]$ in $G$, a contradiction. Hence $m \le t - 1$, so the union of the maximal family has size $2rm < 2rt$. By the pigeonhole principle, there exist a vertex $v$ in this union and a coordinate index in $\{1, \dots, 2r\}$ such that at least $\frac{g}{4 r^2 t}$ extensions share $v$ at that coordinate:
- *If $z_a = v$ for some $a \in [r]$:* since the tuple lies in $\mathcal{A}'$, we have $d(v, Z') < T = \mu n^{\beta(1 - 1/r)}$, giving at most $T^r = \mu^r n^{(r - 1)\beta}$ choices for $W \subseteq N(v, Z')$. Given $W$, the remaining $r - 1$ coordinates of $Z$ lie in $N(Y \cup W)$ (size $< B$), giving at most $B^{r - 1}$ choices. Thus $\frac{g}{4 r^2 t} \le B^{r - 1} \mu^r n^{(r - 1)\beta}$.
- *If $w_a = v$ for some $a \in [r]$:* since $d(Z') < 2 \mu n^\beta$, there are at most $(2 \mu n^\beta)^{r - 1}$ choices for the remaining $r - 1$ coordinates of $W$ in $N(Z')$, and given $W$ there are at most $B^r$ choices for $Z \subseteq N(Y \cup W)$. Thus $\frac{g}{4 r^2 t} \le 2^{r - 1} B^r \mu^{r - 1} n^{(r - 1)\beta} \le 2^{r - 1} B^r \mu^r n^{(r - 1)\beta}$ (as $\mu \ge 1$).

In both cases, $g \le 4 r^2 t \cdot 2^{r - 1} B^r \mu^r n^{(r - 1)\beta}$. On the other hand, the number of base tuples is at most $q s^{r - 1}$ (since $(y_1, y'_2, \dots, y'_r, z'_1, \dots, z'_r) \in Q$ has at most $q$ choices and $y_2, \dots, y_r \in S$ has at most $s^{r - 1}$ choices). Hence
$$|\mathcal{A}'| \le 4 r^2 t \cdot 2^{r - 1} B^r \cdot q s^{r - 1} \mu^r n^{(r - 1)\beta}.$$
Comparing with $|\mathcal{A}|$ from Lemma 8 and substituting $q$ from Lemma 7 gives
$$\frac{|\mathcal{A}|}{|\mathcal{A}'|} \ge \frac{\mu^{2r} n^{-r\alpha} q}{512 r^5 t^2 \cdot 4 r^2 t \cdot 2^{r - 1} B^r s^{r - 1} \mu^r n^{(r - 1)\beta}} \ge c_F(r, t) \cdot (s n^{\beta - r\alpha}) \cdot \lambda^{(r + 1)(r - 11/10)} \cdot \mu^{r - 11/10},$$
where $c_F(r, t) := \frac{4^{-r^2 - r}}{3360 \cdot 2048 r^7 t^3 \cdot 2^{r - 1} B^r} > 0$. Here:
- $s n^{\beta - r\alpha} \ge n^{2\beta - r\alpha} = n^{\frac{r - 2}{2r - 1}} \ge 1$;
- $(r + 1)(r - 11/10) \ge 3 \cdot \frac{9}{10} = \frac{27}{10} > 0$;
- $r - 11/10 \ge \frac{9}{10} > 0$.

Therefore $|\mathcal{A}| / |\mathcal{A}'| > 2$ for $M_0$ sufficiently large, so $|\mathcal{A}'| < \frac{1}{2} |\mathcal{A}|$. $\square$

*Completion of the proof of Theorem 1.* Combining Lemmas 9 and 10 yields $|\mathcal{A}| = |\mathcal{A}_{\mathrm{high}}| + |\mathcal{A}'| < \frac{1}{2} |\mathcal{A}| + \frac{1}{2} |\mathcal{A}| = |\mathcal{A}|$, contradicting $|\mathcal{A}| > 0$ (from Lemma 8 and $q > 0$). Thus every $n$-vertex graph with at least $8 M_0(r, t) n^{2 - \frac{1}{2r - 1}}$ edges contains $\theta_{3, t}[r]$. $\square$

*Proof of Corollary 1.1.* For any even $s = 2r \ge 4$, $C_6[r] = \theta_{3, 2}[r]$ is a $2r$-regular bipartite graph on $6r = 3s$ vertices, and Theorem 1 gives $\mathrm{ex}(n, C_6[r]) \le C(r, 2) n^{2 - \frac{1}{2r - 1}} = C(r, 2) n^{2 - \frac{1}{s - 1}}$. Hence no $\varepsilon > 0$ can satisfy $\mathrm{ex}(n, C_6[r]) = \Omega(n^{2 - \frac{1}{s - 1} + \varepsilon})$. Comparing exponents with [Ja23, Theorem 1.15] at $k = 3$:
$$\frac{1}{2r - 1} - \left(\frac{1}{r} - \frac{1}{r + 2}\right) = \frac{r^2 - 2r + 2}{r(r + 2)(2r - 1)} = \frac{(r - 1)^2 + 1}{r(r + 2)(2r - 1)} > 0 \qquad (\forall r \ge 2),$$
and to achieve $\frac{k - 1}{r(k + r - 1)} \ge \frac{1}{2r - 1}$ in [Ja23, Theorem 1.15] one needs $(r - 1)k \ge r^2 + r - 1$, i.e., $k \ge 5$ for $r = 2$ ($20$ vertices with an extra $(\log n)^{5/3}$ factor; strictly beating $5/3$ requires $k \ge 6$, $24$ vertices) and $k \ge r + 3$ for $r \ge 3$ (giving at least $2kr \ge 2r(r + 3) = \frac{1}{2} s^2 + 3s$ vertices for all even $s = 2r \ge 6$). $\square$

---

## 7. Proof of Theorem 3 (Cyclomatic Rooted-Power Classification)

*Proof of Theorem 3.*
**(1)** Let $F = (V, E, R)$ be connected with $I = V \setminus R$ ($|I| = a \ge 1$), $R$ non-empty and independent ($|R| = \ell \ge 1$, $e(F[R]) = 0$), and $\deg_F(u) \ge s$ for all $u \in I$ ($s \ge 3$). Let $c := c(F) = e(F) - (a + \ell) + 1 \ge 0$, so $e(F) = a + \ell + c - 1$. Since $F$ is connected, $I \neq \emptyset$, and $e(F[R]) = 0$, every $w \in R$ has $\deg_F(w) \ge 1$, so $e(I, R) = \sum_{w \in R} \deg_F(w) \ge \ell$. Also $e_I = e(F) = e(I, I) + e(I, R)$. Summing degrees over $I$:
$$s a \le \sum_{u \in I} \deg_F(u) = 2 e(I, I) + e(I, R) = 2 e(F) - e(I, R) \le 2(a + \ell + c - 1) - \ell = 2a + \ell + 2c - 2.$$
Rearranging yields
$$(s - 2) a \le \ell + 2c - 2.$$
Since $s \ge 3$ and $a \ge 1$, this implies $\ell + 2c - 2 \ge s - 2 \ge 1$. Moreover, since $\ell \ge 1$ and $c \ge 0$, we have $\ell + c - 1 \ge 0$, so substituting the upper bound $a \le \frac{\ell + 2c - 2}{s - 2}$ yields
$$\rho(F) = \frac{e(F)}{a} = 1 + \frac{\ell + c - 1}{a} \ge 1 + (s - 2)\frac{\ell + c - 1}{\ell + 2c - 2} = (s - 1) - (s - 2)\frac{c - 1}{\ell + 2c - 2}.$$
- When $c = 0$ (trees), $\ell - 2 \ge s - 2 \ge 1$, so $\rho(F) \ge (s - 1) + \frac{s - 2}{\ell - 2} > s - 1$.
- When $c = 1$ (unicyclic), $\frac{c - 1}{\ell + 2c - 2} = 0$, so $\rho(F) \ge s - 1$. Equality holds if and only if both inequalities in the handshaking chain are equalities: $\sum_{u \in I} \deg_F(u) = s a$ (so $\deg_F(u) = s$ for every $u \in I$) and $e(I, R) = \ell$ (so $\deg_F(w) = 1$ for every $w \in R$). When every $w \in R$ has degree $1$, deleting $R$ from the connected unicyclic graph $F$ leaves a connected subgraph $F[I]$ with $e(F[I]) = e(F) - \ell = a = |I|$, i.e., a connected unicyclic graph; conversely, attaching $s - \deg_{F[I]}(u)$ pendant leaves to each $u \in I$ (note $\deg_{F[I]}(u) \le s$ is needed for non-negative leaf counts) yields $e(F) = (s - 1)a$ and $\rho(F) = s - 1$.

**(2)** Fix $s \ge 3$ and form $F_s$ by taking $I = V(K_{2, 3})$ ($|I| = 5$, $e(K_{2, 3}) = 6$, degrees $3, 3, 2, 2, 2$) and attaching $s - \deg_{K_{2, 3}}(u) \ge 0$ distinct pendant leaves to each $u \in I$, forming the independent root set $R$ of size $\ell = 2(s - 3) + 3(s - 2) = 5s - 12$. Then $F_s$ is connected and bipartite, $e(F_s) = 6 + (5s - 12) = 5s - 6$, $c(F_s) = (5s - 6) - (5 + 5s - 12) + 1 = 2$, and $\rho(F_s) = \frac{5s - 6}{5} = s - \frac{6}{5} < s - 1$. For any non-empty subset $S \subseteq I$, since every $u \in I$ has degree $s$ in $F_s$,
$$\rho_{F_s}(S) = \frac{e_S}{|S|} = \frac{s |S| - e(K_{2, 3}[S])}{|S|} = s - \frac{e(K_{2, 3}[S])}{|S|}.$$
For proper non-empty subsets $S \subsetneq I$, $K_{2, 3}[S]$ is bipartite and has at most $0, 1, 2, 4$ edges for $|S| = 1, 2, 3, 4$ respectively, so $e(K_{2, 3}[S]) / |S| \le 1 < \frac{6}{5}$. Thus $\rho_{F_s}(S) \ge s - 1 > s - \frac{6}{5} = \rho(F_s)$ for every non-empty $S \subsetneq I$, proving $F_s$ is strictly balanced.

**(3)** For $r \ge 2$ (extending the $r = 2$ observation of [JMN22, Section 1]), let $P_3[r]$ have parts $X, Y, Z, W$ of size $r$ each, with $K_{r, r}$ between $(X, Y)$, $(Y, Z)$, and $(Z, W)$, and root set $R := X \cup W$ ($|R| = 2r$, independent since $X$ and $W$ are non-adjacent) and $I := Y \cup Z$ ($|I| = 2r$). Then $e(P_3[r]) = 3r^2$, $c(P_3[r]) = 3r^2 - 4r + 1$, every $u \in I$ has degree $2r$, and $\rho(P_3[r]) = \frac{3r^2}{2r} = \frac{3r}{2}$ (with $\frac{3r}{2} < 2r - 1$ for all $r \ge 3$). For any non-empty $S \subseteq I$ with $p := |S \cap Y|$ and $q := |S \cap Z|$ ($0 \le p, q \le r$, $p + q \ge 1$),
$$e_S = r p + r q + (r p + r q - p q) = 2r(p + q) - p q,$$
so by AM–GM ($p q \le \frac{1}{4}(p + q)^2$) and $p + q \le 2r$,
$$\rho_{P_3[r]}(S) = 2r - \frac{p q}{p + q} \ge 2r - \frac{p + q}{4} \ge 2r - \frac{2r}{4} = \frac{3r}{2} = \rho(P_3[r]),$$
with equality if and only if $p = q$ and $p + q = 2r$, i.e., $S = I$. Thus $P_3[r]$ is strictly balanced. Applying the Bukh–Conlon / Kang–Kim–Liu lower bound ([JMN22, Theorem 1.5]) gives $\mathrm{ex}(n, t * P_3[r]) = \Omega_r(n^{2 - \frac{2}{3r}})$ for $t \ge t_0(r)$, while Theorem 1 gives $\mathrm{ex}(n, t * P_3[r]) = O_{r, t}(n^{2 - \frac{1}{2r - 1}})$ for every $t \ge 1$. $\square$

---

## 8. Computational Verification and Limits

### What Is Proved by Hand vs. Verified Computationally
- **All theorems, propositions, lemmas, and corollaries** (Lemma 1, Proposition 2, Lemmas 2–10, Theorem 1, Corollary 1.1, and Theorem 3) are proved **completely by hand**.
- Two independently written pure-Python 3 (standard library only, zero `assert`) verification suites (`verify_all.py` and `verify_independent.py`) cross-check:
  1. Exact rational (`fractions.Fraction`) verification of every exponent identity and $\lambda, \mu$ inequality across Lemmas 6–10 for $2 \le r \le 50$, plus exact exponent comparisons against Füredi and [Ja23, Theorem 1.15], with negative controls showing $\alpha = \frac{1}{2r - 1} + 10^{-3}$ breaks both Step 2b and Lemma 8.
  2. Explicit finite-threshold solvability of $M_0(r, t)$ across all inequality gates of Theorem 1 for $r \in \{2, 3, 4, 5\}$ and $t \in \{2, 3\}$, with negative controls.
  3. Constructive execution of Lemma 1's hub-peeling and bipartite-core extraction on concrete non-regular graphs, with sparse negative controls.
  4. Exact rational stationary-distribution, reversibility, and collision-probability verification of Proposition 2 and Lemma 2 on explicit bipartite graphs (by both transition-matrix algebra and exhaustive homomorphism enumeration), with sparse negative controls.
  5. Explicit construction and isomorphism/freeness verification of $C_6[r]$, $\theta_{3, t}[r]$, and the subgraph embeddings in Lemmas 3, 5, 8, and 10, including $K_{2r, 2r}$-freeness of $C_6[r]$ versus $K_{2r, 2r} = C_4[r]$ as a negative control.
  6. Exhaustive verification of Theorem 3's cyclomatic bound, equality cases at $c = 1$, and strict balancedness of $F_s$ and $P_3[r]$, with negative controls violating $e(F[R]) = 0$ or $\delta_I(F) \ge s$.

### Honest Limits and Remaining Open Problems
1. **Erdős Problem #147 itself** was already disproved by Janzer [Ja23, Ja23b]; Corollary 1.1 provides a sharper (linear-size, log-free) even-degree disproof, not the first disproof.
2. **Janzer's odd-$r$ conjecture** ([Ja23, Conjecture 6.3]; [Ja23b, Conjecture 3.1]) for odd $r \ge 5$ remains open.
3. **The Grzesik–Janzer–Nagy conjectured exponent** $\mathrm{ex}(n, C_6[r]) = O(n^{2 - \frac{2}{3r}})$ remains open for $r \ge 3$ (our Theorem 1 narrows the gap from $[2 - \frac{2}{3r}, 2 - \frac{1}{2r})$ to $[2 - \frac{2}{3r}, 2 - \frac{1}{2r - 1}]$). As shown in our verification scripts, $\alpha = \frac{1}{2r - 1}$ is the exact natural barrier of the $P_3[r]$-degeneracy method (both Lemma 7 Step 2b and Lemma 8 Case (z) tighten simultaneously at $\alpha = \frac{1}{2r - 1}$).

---

## References (Opened and Verified)

- **[Ja23]** O. Janzer, *Rainbow Turán number of even cycles, repeated patterns and blow-ups of cycles*, Israel J. Math. **253** (2023), 813–840; arXiv:2006.01062v3.
- **[Ja23b]** O. Janzer, *Disproof of a conjecture of Erdős and Simonovits on the Turán number of graphs with minimum degree 3*, Int. Math. Res. Not. IMRN (2023), 8478–8494; arXiv:2109.06110v2.
- **[JMN22]** O. Janzer, A. Methuku, and Z. L. Nagy, *On the Turán number of the blow-up of the hexagon*, SIAM J. Discrete Math. **36** (2022), 1187–1199; arXiv:2006.05897v2.
- *(Cited via [Ja23], [Ja23b], and [JMN22]):* Füredi (1991), Alon–Krivelevich–Sudakov (2003), Bukh–Conlon (2018), Sudakov–Tomon (2020), Kang–Kim–Liu (2021), Grzesik–Janzer–Nagy (2022).
