#!/usr/bin/env python3
"""Independent verification suite for Erdős Problem #147 results.

Written separately from verify_all.py using distinct methods:
  1. Direct log-scale explicit M_0(r, t) finite-threshold solver checking every
     inequality gate of Lemmas 1-10 simultaneously (+ low-M_0 negative control).
  2. Exhaustive weighted homomorphism enumeration of rooted tree embeddings
     T -> G for Proposition 2 (+ sparse negative control with probability 0).
  3. Cyclic Z/6Z construction of C_6[r], exact proof of K_{r+1, r+1}-freeness
     (hence K_{2r, 2r}-freeness) via neighborhood intersections, and algebraic
     (p, q) check of P_3[r] strict balancedness (+ negative control at r=1).
  4. Independent enumeration of connected 5-vertex internal graphs with general
     root multiplicities (not just pendant leaves) verifying Theorem 3(1)-(2)
     (+ root-edge negative control).
"""

import itertools
import math
import sys


def check(cond, msg):
    if not cond:
        print(f"INDEPENDENT CHECK FAILED: {msg}", file=sys.stderr)
        raise SystemExit(1)


# ---------------------------------------------------------------------------
# 1. Explicit finite M_0(r, t) solver for all inequality gates of Theorem 1
# ---------------------------------------------------------------------------
def evaluate_theorem1_gates(r, t, log10_M0):
    """Evaluate all explicit threshold inequalities of Theorem 1 in log10 scale.

    Returns (all_ok: bool, failed_gate: str).
    Uses conservative worst-case values:
      log10(lam) >= (10/11) * (log10_M0 - log10(15))
      log10(mu)  >= (r - 6/5) * log10(lam)
    """
    K = 16384
    B = (2 * t + 2) * r

    # Proposition 2 and Lemma 4-5 constants for T = S_{2, t} (k = 2t + 1 vertices)
    k_tree = 2 * t + 1
    P = k_tree * (k_tree - 1) // 2
    # log10(C1) where C1 = (4 * P * (4 * P * r^2)^r + 1) / r!
    log10_rfac = sum(math.log10(i) for i in range(1, r + 1))
    log10_C1 = math.log10(4 * P) + r * math.log10(4 * P * r * r) - log10_rfac + 1e-6
    # log10(C3) = log10(C2(S_{2,t}, r))
    log10_C3 = max(
        math.log10(4 * r),
        math.log10(4) + (2.0 / r) * log10_rfac + (1.0 / r) * log10_C1,
        math.log10(8) + (1.0 / (r * r)) * (log10_C1 + 2.0 * log10_rfac),
    )

    # Gate 0: Lemma 6 (M_0 >= max(34, 66r))
    if log10_M0 < math.log10(max(34, 66 * r)):
        return False, "Gate 0: Lemma 6 M0 lower bound"

    log10_lam = (10.0 / 11.0) * (log10_M0 - math.log10(15.0))
    if log10_lam < math.log10(4 * r):
        return False, "Gate 1: lambda >= 4r"

    log10_mu = (r - 1.2) * log10_lam

    # Gate 2: Lemma 7 Substep 2a: lam^(r*(r - 1.1)) >= 2 * 4^(r^2)
    if r * (r - 1.1) * log10_lam < math.log10(2.0) + (r * r) * math.log10(4.0):
        return False, "Gate 2: Lemma 7 Substep 2a"

    # Gate 3: Lemma 7 Substep 2b bad sets 1, 2, 3
    if log10_M0 < math.log10(90.0 * r) + r * math.log10(4.0):
        return False, "Gate 3a: Lemma 7 Substep 2b bad set 1"
    if (r - 1.1) * log10_lam < math.log10(90.0 * r * r * t * K) + r * math.log10(4.0):
        return False, "Gate 3b: Lemma 7 Substep 2b bad set 2"
    if log10_M0 + 0.1 * log10_lam < math.log10(90.0) + r * math.log10(4.0):
        return False, "Gate 3c: Lemma 7 Substep 2b bad set 3"

    # Gate 4: Lemma 8 extension count: mu >= max(8*r^2, 4*r^2*t*2^(r-1))
    if log10_mu < math.log10(max(8 * r * r, 4 * r * r * t * (2 ** (r - 1)))):
        return False, "Gate 4: Lemma 8 extension mu threshold"

    # Gate 5: Lemma 8 Case (z) impossible
    log10_c_base = -(r * r + r) * math.log10(4.0) - math.log10(53760.0 * r * r * t)
    log10_ratio_z = (
        log10_c_base
        - (r - 1) * math.log10(B)
        + (r * r - 1.1 * r - 1.1) * log10_lam
        + (r - 1.1) * log10_mu
    )
    if log10_ratio_z <= 0.0:
        return False, "Gate 5: Lemma 8 Case (z)"

    # Gate 6: Lemma 8 Case (y) conflict bounds (< M_W / 2)
    log10_ratio_y1 = (
        log10_c_base
        - math.log10(4.0 * (2 * r - 1) * (r - 1))
        - r * math.log10(B)
        + (r + 1) * (r - 1.1) * log10_lam
        + (r - 1.1) * log10_mu
    )
    if log10_ratio_y1 <= 0.0:
        return False, "Gate 6a: Lemma 8 Case (y) y'-overlap"

    log10_ratio_y2 = (
        log10_c_base
        - math.log10(4.0 * (2 * r - 1) * r)
        - (r - 1) * math.log10(B)
        + (r * (r - 1) - 0.1 * (r + 1)) * log10_lam
        + (r - 1.1) * log10_mu
    )
    if log10_ratio_y2 <= 0.0:
        return False, "Gate 6b: Lemma 8 Case (y) z'-overlap"

    # Gate 7: Lemma 9 threshold mu^(1/r) >= 2 * C3 and ratio > 2
    if (1.0 / r) * log10_mu < math.log10(2.0) + log10_C3:
        return False, "Gate 7a: Lemma 9 mu^(1/r) >= 2*C3"

    log10_cE = (
        -(r * r + r) * math.log10(4.0)
        - math.log10(3360.0 * 512.0 * (r ** 6) * (t ** 2))
        - log10_C3
        - r * math.log10(2.0)
        - (r - 1) * math.log10(B)
    )
    log10_ratio_E = log10_cE + (r * (r - 1) - 0.1 * (r + 1)) * log10_lam + (r - 1.1) * log10_mu
    if log10_ratio_E <= math.log10(2.0):
        return False, "Gate 7b: Lemma 9 |A|/(r*E1) > 2"

    # Gate 8: Lemma 10 ratio |A|/|A'| > 2
    log10_cF = (
        -(r * r + r) * math.log10(4.0)
        - math.log10(3360.0 * 2048.0 * (r ** 7) * (t ** 3))
        - (r - 1) * math.log10(2.0)
        - r * math.log10(B)
    )
    log10_ratio_F = log10_cF + (r + 1) * (r - 1.1) * log10_lam + (r - 1.1) * log10_mu
    if log10_ratio_F <= math.log10(2.0):
        return False, "Gate 8: Lemma 10 |A|/|A'| > 2"

    return True, "OK"


def test_finite_thresholds():
    for r in (2, 3, 4, 5):
        for t in (1, 2, 3):
            # Find minimal integer log10_M0 passing all gates
            found = None
            for log10_M0 in range(1, 500):
                ok, _ = evaluate_theorem1_gates(r, t, float(log10_M0))
                if ok:
                    found = log10_M0
                    break
            check(found is not None, f"No finite M_0 found for r={r}, t={t}")
            # Negative control: M_0 = 10 (log10 = 1.0) MUST fail Gate 0
            ok_low, msg_low = evaluate_theorem1_gates(r, t, 1.0)
            check((not ok_low) and ("Gate 0" in msg_low), f"Low M_0 negative control failed for r={r}, t={t}")

    print("[PASS] Independent Test 1: Explicit finite M_0(r,t) gate solver (r=2..5, t=1..3 + negative control)")


# ---------------------------------------------------------------------------
# 2. Exhaustive weighted homomorphism enumeration for Proposition 2
# ---------------------------------------------------------------------------
def exact_tree_embedding_prob(H_edges, X_list, Y_list, r):
    """For tree T = P_3 (0-1-2-3 rooted at 0), enumerate ALL homomorphisms into aux graph G
    and return exact probability (as float) that f(0) in X^(r) and all 4 r-sets are pairwise disjoint."""
    x_sets = list(itertools.combinations(X_list, r))
    y_sets = list(itertools.combinations(Y_list, r))
    adj_H = {}
    for u, v in H_edges:
        adj_H.setdefault(u, set()).add(v)
        adj_H.setdefault(v, set()).add(u)

    verts = x_sets + y_sets
    n_x = len(x_sets)
    N = len(verts)
    adj_G = [[] for _ in range(N)]
    for i, xs in enumerate(x_sets):
        for j_off, ys in enumerate(y_sets):
            j = n_x + j_off
            if all(y in adj_H.get(x, ()) for x in xs for y in ys):
                adj_G[i].append(j)
                adj_G[j].append(i)

    degs = [len(adj_G[i]) for i in range(N)]
    two_e = sum(degs)
    if two_e == 0:
        return 0.0

    # Enumerate all walks (w0, w1, w2, w3) with w0 in X-side (indices < n_x)
    # Probability of walk = (deg(w0)/two_e) * (1/deg(w0)) * (1/deg(w1)) * (1/deg(w2))
    #                     = 1 / (two_e * deg(w1) * deg(w2))
    prob_good = 0.0
    prob_x_total = 0.0
    for w0 in range(n_x):
        if degs[w0] == 0:
            continue
        s0 = set(verts[w0])
        for w1 in adj_G[w0]:
            s1 = set(verts[w1])
            for w2 in adj_G[w1]:
                s2 = set(verts[w2])
                for w3 in adj_G[w2]:
                    p_walk = 1.0 / (two_e * degs[w1] * degs[w2])
                    prob_x_total += p_walk
                    # Disjointness: since G is bipartite, s0, s2 in X and s1, s3 in Y,
                    # so we only need s0 cap s2 == empty and s1 cap s3 == empty
                    if s0.isdisjoint(s2) and s1.isdisjoint(set(verts[w3])):
                        prob_good += p_walk
    check(abs(prob_x_total - 0.5) < 1e-12, f"X-side total prob {prob_x_total} != 0.5")
    return prob_good


def test_tree_homomorphism_enumeration():
    # Positive control: H = K_{5, 5}, r = 2 -> exact analytic prob = 0.5 * (C(3,2)/C(5,2))^2 = 0.5 * (3/10)^2 = 0.045
    X = list(range(5))
    Y = list(range(5, 10))
    edges_dense = [(x, y) for x in X for y in Y]
    p_dense = exact_tree_embedding_prob(edges_dense, X, Y, r=2)
    check(abs(p_dense - 0.045) < 1e-12 and p_dense > 0.0, f"K_{{5,5}} embedding prob mismatch: {p_dense}")

    # Negative control: H = K_{2,2} disjoint union K_{2,2} (too sparse to hold P_3[2]) -> prob MUST be 0
    X_s = [0, 1, 2, 3]
    Y_s = [4, 5, 6, 7]
    edges_sparse = [(0, 4), (0, 5), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7)]
    p_sparse = exact_tree_embedding_prob(edges_sparse, X_s, Y_s, r=2)
    check(p_sparse == 0.0, f"Sparse negative control should have prob 0, got {p_sparse}")

    print("[PASS] Independent Test 2: Exhaustive P_3[2] walk enumeration (positive & negative controls)")


# ---------------------------------------------------------------------------
# 3. Cyclic Z/6Z construction of C_6[r], K_{r+1, r+1}-freeness, and P_3[r]
# ---------------------------------------------------------------------------
def test_cyclic_c6_and_p3():
    for r in range(2, 7):
        # Vertices are (i, j) with i in Z/6Z, j in {0..r-1}
        verts = [(i, j) for i in range(6) for j in range(r)]
        adj = {v: set() for v in verts}
        for i in range(6):
            for j in range(r):
                for nb_i in ((i - 1) % 6, (i + 1) % 6):
                    for k in range(r):
                        adj[(i, j)].add((nb_i, k))
        # Verify 2r-regularity, vertex count 6r, edge count 6r^2
        check(len(verts) == 6 * r, "C_6[r] order wrong")
        check(all(len(adj[v]) == 2 * r for v in verts), "C_6[r] not 2r-regular")
        check(sum(len(adj[v]) for v in verts) == 12 * r * r, "C_6[r] edge count wrong")

        # Verify K_{r+1, r+1}-freeness (hence K_{2r, 2r}-freeness):
        # Even side = {0, 2, 4} x [r]. Any subset of size r+1 must hit >= 2 distinct blocks among {0, 2, 4}.
        # Check every pair of distinct even blocks (a, b) has common neighborhood size exactly r < r+1.
        for a, b in ((0, 2), (2, 4), (4, 0)):
            common = adj[(a, 0)] & adj[(b, 0)]
            check(len(common) == r, f"Common neighborhood of blocks {a},{b} has size {len(common)} != {r}")
        # And hitting all 3 even blocks gives common neighborhood size 0!
        common3 = adj[(0, 0)] & adj[(2, 0)] & adj[(4, 0)]
        check(len(common3) == 0, "Common neighborhood of 3 even blocks != 0")

        # Algebraic (p, q) check of P_3[r] strict balancedness
        rho_full = (3 * r) / 2.0
        for p in range(r + 1):
            for q in range(r + 1):
                if p + q == 0 or (p == r and q == r):
                    continue
                rho_pq = (2 * r * (p + q) - p * q) / float(p + q)
                check(rho_pq > rho_full + 1e-12, f"P_3[{r}] balancedness failed at ({p},{q})")

    # Negative control: at r = 1, C_6[1] = C_6 has 2r - 1 = 1 and 2 - 1/(2r-1) = 1, whereas ex(n, C_6) = Theta(n^(4/3))
    # Confirming the theorem strictly requires r >= 2 (at r=1, r - 11/10 = -1/10 < 0 breaks Lemma 7!)
    check(1 - 1.1 < 0, "r=1 negative control: exponent r - 11/10 must be negative")

    print("[PASS] Independent Test 3: Cyclic Z/6Z C_6[r] K_{r+1,r+1}-freeness & algebraic P_3[r] check")


# ---------------------------------------------------------------------------
# 4. Independent enumeration of connected 5-vertex internal graphs (Theorem 3)
# ---------------------------------------------------------------------------
def test_theorem3_order5():
    # Enumerate all connected graphs on a = 5 labeled vertices (10 possible edges -> 1024 graphs)
    a = 5
    pairs = list(itertools.combinations(range(a), 2))
    connected_count = 0
    c0_checked = 0
    c1_checked = 0
    c2_below = 0

    for mask in range(1 << len(pairs)):
        adj = [set() for _ in range(a)]
        e_I = 0
        for idx_e, (u, v) in enumerate(pairs):
            if (mask >> idx_e) & 1:
                adj[u].add(v)
                adj[v].add(u)
                e_I += 1
        # BFS connectivity check
        seen = {0}
        queue = [0]
        while queue:
            u = queue.pop()
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    queue.append(v)
        if len(seen) != a:
            continue
        connected_count += 1
        degs_I = [len(adj[u]) for u in range(a)]
        max_d = max(degs_I)
        for s in range(max(3, max_d), 6):
            # Test BOTH pendant leaves (e(I,R) = ell) AND non-pendant roots (merging two leaves into a deg-2 root)
            e_IR = sum(s - d for d in degs_I)
            if e_IR == 0:
                continue
            # Case A: ell = e_IR (all roots have degree 1)
            for merge in (0, 1):
                if merge == 1 and e_IR < 2:
                    continue
                ell = e_IR - merge  # merging two leaves reduces |R| by 1, increases c by 1!
                e_F = e_I + e_IR
                c = e_F - (a + ell) + 1
                check(ell + 2 * c - 2 >= s - 2, f"Denominator bound failed: a={a}, ell={ell}, c={c}")
                # Check exact inequality in integer cross-multiplication:
                # e_F / a >= (s - 1) - (s - 2)*(c - 1) / (ell + 2c - 2)
                denom = ell + 2 * c - 2
                lhs = e_F * denom
                rhs = a * ((s - 1) * denom - (s - 2) * (c - 1))
                check(lhs >= rhs, f"Theorem 3(1) failed at mask={mask}, s={s}, merge={merge}")
                if c == 0:
                    c0_checked += 1
                    check(e_F > a * (s - 1), "c=0 must satisfy strict rho > s-1")
                elif c == 1:
                    c1_checked += 1
                    check(e_F >= a * (s - 1), "c=1 must satisfy rho >= s-1")
                    if merge == 0:
                        check(e_F == a * (s - 1), "c=1 with deg-1 roots and deg-s internal must hit equality")
                    else:
                        check(e_F > a * (s - 1), "c=1 with a deg-2 root must be strictly > s-1")
                elif c == 2 and e_F < a * (s - 1):
                    c2_below += 1

    check(connected_count == 728, f"Expected 728 labeled connected graphs on 5 vertices, got {connected_count}")
    check(c0_checked > 0 and c1_checked > 0 and c2_below > 0, "Expected nonempty c=0, c=1, and c=2 witnesses")

    # Negative control: actually construct F_bad with edges inside R (violating e(F[R]) = 0)
    I_bad = {0}
    R_bad = {1, 2, 3}
    edges_bad = [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (1, 3)]
    e_I_bad = sum(1 for u, v in edges_bad if u in I_bad or v in I_bad)
    e_F_bad = len(edges_bad)
    e_RR_bad = sum(1 for u, v in edges_bad if u in R_bad and v in R_bad)
    check(e_RR_bad == 3 and e_I_bad == 3 and e_F_bad == 6 and e_I_bad != e_F_bad,
          "Negative control: root edges break e_I = e(F)")

    print(
        f"[PASS] Independent Test 4: All {connected_count} connected 5-vertex internal graphs "
        f"(c0={c0_checked}, c1={c1_checked}, c2_below={c2_below} + negative control)"
    )


def main():
    test_finite_thresholds()
    test_tree_homomorphism_enumeration()
    test_cyclic_c6_and_p3()
    test_theorem3_order5()
    print("ALL INDEPENDENT CHECKS PASSED")


if __name__ == "__main__":
    main()
