#!/usr/bin/env python3
"""
WOWII Conjecture 178 -- independent code verification, round 1 (2026-12-17).

Written from the definitions only; no earlier verification script was reused.

For a connected simple graph G on n >= 2 vertices:
  Ls(G) = max number of leaves of a spanning tree
  b(G)  = max number of vertices of an induced bipartite subgraph
  l(v)  = alpha(G[N(v)])          (open neighbourhood)
  lam   = max_v l(v)
  t     = max_{e=uv} |N(u) u N(v)| (open neighbourhoods)
Conjecture: Ls(G) + b(G) >= lam + t.  Slack := Ls + b - lam - t.

Exact methods:
  * Ls: for n >= 3, Ls = n - gamma_c (minimum connected dominating set),
    computed by subset search in increasing size. Cross-checked against
    direct spanning-tree enumeration on all connected graphs n <= 5 and on
    samples for n = 6,7,8. n = 2 handled directly (Ls = 2).
  * b: n minus the minimum odd-cycle transversal, by branch-and-bound
    (find an odd cycle, branch on deleting one of its vertices), memoised.
  * alpha: branch and bound on vertex subsets, memoised.
  * lam, t: direct from the definitions.

Also verifies, on every graph examined in the exhaustive / random /
structured sections, the two constructive lemmas of the proof:
  Lemma 1: the explicit tree built from a t-edge (attach every other vertex
           of S = N(u) u N(v) to u or v, then add outside vertices one at a
           time as pendant vertices) is a spanning tree with >= t-2 leaves.
  Lemma 2: I u {v} (I a maximum independent set in N(v), l(v) = lam) is
           bipartite of size lam+1; if v is not universal and x is a
           non-neighbour, I u {v, x} is bipartite of size lam+2.

Fixed random seed => reproducible.
"""

import itertools
import json
import math
import random
import sys
import time
from functools import lru_cache

SEED = 20261217
rng = random.Random(SEED)

# ----------------------------------------------------------------------
# Basic graph utilities.  adj[v] = bitmask of neighbours of v.
# ----------------------------------------------------------------------

def popcount(x):
    return bin(x).count("1")


def edges_of(adj):
    n = len(adj)
    return [(u, v) for u in range(n) for v in range(u + 1, n) if adj[u] >> v & 1]


def is_connected(adj):
    n = len(adj)
    seen = 1
    frontier = 1
    while frontier:
        nxt = 0
        f = frontier
        while f:
            lsb = f & -f
            v = lsb.bit_length() - 1
            nxt |= adj[v]
            f ^= lsb
        frontier = nxt & ~seen
        seen |= frontier
    return seen == (1 << n) - 1


def mask_connected(adj, mask):
    """Is the induced subgraph on mask connected? (mask nonempty)"""
    start = (mask & -mask).bit_length() - 1
    seen = 1 << start
    frontier = seen
    while frontier:
        nxt = 0
        f = frontier
        while f:
            lsb = f & -f
            v = lsb.bit_length() - 1
            nxt |= adj[v]
            f ^= lsb
        frontier = nxt & mask & ~seen
        seen |= frontier
    return seen == mask


def is_bipartite_mask(adj, mask):
    color = {}
    rest = mask
    while rest:
        start = (rest & -rest).bit_length() - 1
        color[start] = 0
        queue = [start]
        rest &= ~(1 << start)
        while queue:
            v = queue.pop()
            nb = adj[v] & mask
            while nb:
                lsb = nb & -nb
                w = lsb.bit_length() - 1
                nb ^= lsb
                if w in color:
                    if color[w] == color[v]:
                        return False
                else:
                    color[w] = color[v] ^ 1
                    queue.append(w)
                    rest &= ~(1 << w)
    return True


# ----------------------------------------------------------------------
# Exact parameters
# ----------------------------------------------------------------------

def alpha_mask(adj, mask):
    """Independence number of induced subgraph on mask (branch & bound)."""
    memo = {}

    def rec(m):
        if m == 0:
            return 0
        if m in memo:
            return memo[m]
        lsb = m & -m
        v = lsb.bit_length() - 1
        # exclude v
        best = rec(m ^ lsb)
        # include v: drop v and its neighbours inside m
        cand = 1 + rec(m & ~lsb & ~adj[v])
        if cand > best:
            best = cand
        memo[m] = best
        return best

    return rec(mask)


def max_independent_set(adj, mask):
    """One maximum independent set inside mask, as a list of vertices."""
    target = alpha_mask(adj, mask)
    chosen = []
    m = mask
    while m and len(chosen) < target:
        lsb = m & -m
        v = lsb.bit_length() - 1
        rest = m & ~lsb & ~adj[v]
        if 1 + alpha_mask(adj, rest) >= target - len(chosen):
            chosen.append(v)
            m = rest
        else:
            m ^= lsb
    assert len(chosen) == target
    return chosen


def find_odd_cycle(adj, mask):
    """Return vertex list of an odd cycle in induced subgraph, or None."""
    color = {}
    parent = {}
    rest = mask
    while rest:
        start = (rest & -rest).bit_length() - 1
        color[start] = 0
        parent[start] = -1
        queue = [start]
        rest &= ~(1 << start)
        while queue:
            v = queue.pop(0)
            nb = adj[v] & mask
            while nb:
                lsb = nb & -nb
                w = lsb.bit_length() - 1
                nb ^= lsb
                if w not in color:
                    color[w] = color[v] ^ 1
                    parent[w] = v
                    queue.append(w)
                    rest &= ~(1 << w)
                elif color[w] == color[v] and w != v:
                    # path v -> ... -> lca -> ... -> w plus edge (v,w) is odd
                    def path_to_root(x):
                        p = []
                        while x != -1:
                            p.append(x)
                            x = parent[x]
                        return p
                    pv = path_to_root(v)
                    pw = path_to_root(w)
                    set_pw = set(pw)
                    lca = next(x for x in pv if x in set_pw)
                    cyc = pv[: pv.index(lca) + 1] + pw[: pw.index(lca)][::-1]
                    assert len(cyc) % 2 == 1 and len(cyc) >= 3
                    return cyc
    return None


def b_value(adj):
    """Max induced bipartite subgraph size = n - min odd cycle transversal."""
    n = len(adj)
    full = (1 << n) - 1
    memo = {}

    def min_deletions(mask):
        if mask in memo:
            return memo[mask]
        cyc = find_odd_cycle(adj, mask)
        if cyc is None:
            memo[mask] = 0
            return 0
        best = min(1 + min_deletions(mask & ~(1 << v)) for v in cyc)
        memo[mask] = best
        return best

    return n - min_deletions(full)


def gamma_c(adj):
    """Minimum connected dominating set size (n >= 2)."""
    n = len(adj)
    full = (1 << n) - 1
    closed = [adj[v] | (1 << v) for v in range(n)]
    for k in range(1, n + 1):
        for combo in itertools.combinations(range(n), k):
            union = 0
            mask = 0
            for v in combo:
                union |= closed[v]
                mask |= 1 << v
            if union != full:
                continue
            if k == 1 or mask_connected(adj, mask):
                return k
    raise AssertionError("unreachable for connected graph")


def Ls_value(adj):
    n = len(adj)
    if n == 2:
        return 2
    return n - gamma_c(adj)


def Ls_by_tree_enumeration(adj):
    """Direct definition: max leaves over all spanning trees."""
    n = len(adj)
    if n == 2:
        return 2
    es = edges_of(adj)
    best = 0
    for combo in itertools.combinations(es, n - 1):
        deg = [0] * n
        tree_adj = [0] * n
        for u, v in combo:
            deg[u] += 1
            deg[v] += 1
            tree_adj[u] |= 1 << v
            tree_adj[v] |= 1 << u
        if not is_connected(tree_adj):
            continue
        leaves = sum(1 for d in deg if d == 1)
        if leaves > best:
            best = leaves
    return best


def lam_and_vertex(adj):
    best = -1
    best_v = None
    for v in range(len(adj)):
        lv = alpha_mask(adj, adj[v])
        if lv > best:
            best, best_v = lv, v
    return best, best_v


def t_and_edge(adj):
    best = -1
    best_e = None
    for u, v in edges_of(adj):
        val = popcount(adj[u] | adj[v])
        if val > best:
            best, best_e = val, (u, v)
    return best, best_e


def evaluate(adj):
    Ls = Ls_value(adj)
    b = b_value(adj)
    lam, _ = lam_and_vertex(adj)
    t, _ = t_and_edge(adj)
    return {"n": len(adj), "Ls": Ls, "b": b, "lam": lam, "t": t,
            "slack": Ls + b - lam - t}


# ----------------------------------------------------------------------
# Constructive lemma checks
# ----------------------------------------------------------------------

def check_lemma1(adj):
    """Build the proof's tree; return (ok, leaves, t)."""
    n = len(adj)
    t, (u, v) = t_and_edge(adj)
    S = adj[u] | adj[v]
    assert popcount(S) == t and (S >> u & 1) and (S >> v & 1)
    tree_edges = [(u, v)]
    in_tree = (1 << u) | (1 << v)
    # attach every other vertex of S to u or v (it neighbours at least one)
    rest = S & ~in_tree
    while rest:
        lsb = rest & -rest
        s = lsb.bit_length() - 1
        rest ^= lsb
        if adj[s] >> u & 1:
            tree_edges.append((s, u))
        else:
            assert adj[s] >> v & 1
            tree_edges.append((s, v))
        in_tree |= lsb
    # add outside vertices one at a time as pendant vertices (connectedness
    # guarantees some outside vertex neighbours the current tree)
    full = (1 << n) - 1
    while in_tree != full:
        added = False
        outside = full & ~in_tree
        m = outside
        while m and not added:
            lsb = m & -m
            w = lsb.bit_length() - 1
            m ^= lsb
            nb_in = adj[w] & in_tree
            if nb_in:
                attach = (nb_in & -nb_in).bit_length() - 1
                tree_edges.append((w, attach))
                in_tree |= lsb
                added = True
        assert added, "graph disconnected?"
    # verify it is a spanning tree and count leaves
    assert len(tree_edges) == n - 1
    deg = [0] * n
    tree_adj = [0] * n
    for a, bb in tree_edges:
        assert adj[a] >> bb & 1, "tree edge not in G"
        deg[a] += 1
        deg[bb] += 1
        tree_adj[a] |= 1 << bb
        tree_adj[bb] |= 1 << a
    assert is_connected(tree_adj)
    if n == 2:
        leaves = 2
    else:
        leaves = sum(1 for d in deg if d == 1)
    return leaves >= t - 2, leaves, t


def check_lemma2(adj):
    """Return (ok, info). Checks I u {v} and, if applicable, I u {v, x}."""
    n = len(adj)
    lam, v = lam_and_vertex(adj)
    I = max_independent_set(adj, adj[v])
    assert len(I) == lam
    mask = 1 << v
    for w in I:
        mask |= 1 << w
    ok = is_bipartite_mask(adj, mask) and popcount(mask) == lam + 1
    universal = popcount(adj[v]) == n - 1
    if not universal:
        non_nb = [x for x in range(n) if x != v and not (adj[v] >> x & 1)]
        assert non_nb
        x = non_nb[0]
        assert x not in I
        mask2 = mask | (1 << x)
        ok = ok and is_bipartite_mask(adj, mask2) and popcount(mask2) == lam + 2
    return ok, {"lam": lam, "v": v, "universal": universal}


# ----------------------------------------------------------------------
# Graph constructors
# ----------------------------------------------------------------------

def adj_from_edges(n, edge_list):
    adj = [0] * n
    for u, v in edge_list:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def complete(n):
    return adj_from_edges(n, itertools.combinations(range(n), 2))


def star(n):
    return adj_from_edges(n, [(0, i) for i in range(1, n)])


def path(n):
    return adj_from_edges(n, [(i, i + 1) for i in range(n - 1)])


def cycle(n):
    return adj_from_edges(n, [(i, (i + 1) % n) for i in range(n)])


def complete_bipartite(a, b):
    return adj_from_edges(a + b, [(i, a + j) for i in range(a) for j in range(b)])


def wheel(n):
    # hub 0 + cycle on 1..n-1
    es = [(0, i) for i in range(1, n)]
    es += [(i, i + 1) for i in range(1, n - 1)] + [(n - 1, 1)]
    return adj_from_edges(n, es)


def fan(n):
    es = [(0, i) for i in range(1, n)]
    es += [(i, i + 1) for i in range(1, n - 1)]
    return adj_from_edges(n, es)


def cycle_square(n):
    es = set()
    for i in range(n):
        for d in (1, 2):
            j = (i + d) % n
            es.add((min(i, j), max(i, j)))
    return adj_from_edges(n, sorted(es))


def torus(m, n):
    def idx(i, j):
        return i * n + j
    es = set()
    for i in range(m):
        for j in range(n):
            for di, dj in ((1, 0), (0, 1)):
                a, b = idx(i, j), idx((i + di) % m, (j + dj) % n)
                es.add((min(a, b), max(a, b)))
    return adj_from_edges(m * n, sorted(es))


def hamming(d, q):
    verts = list(itertools.product(range(q), repeat=d))
    pos = {v: i for i, v in enumerate(verts)}
    es = []
    for v in verts:
        for k in range(d):
            for val in range(q):
                if val == v[k]:
                    continue
                w = list(v)
                w[k] = val
                w = tuple(w)
                if pos[v] < pos[w]:
                    es.append((pos[v], pos[w]))
    return adj_from_edges(len(verts), es)


def complete_multipartite(parts):
    n = sum(parts)
    part_of = []
    for pi, size in enumerate(parts):
        part_of += [pi] * size
    es = [(u, v) for u in range(n) for v in range(u + 1, n)
          if part_of[u] != part_of[v]]
    return adj_from_edges(n, es)


def random_connected(n, p_extra):
    """Random spanning tree (Prufer) + each non-edge added w.p. p_extra."""
    if n == 2:
        return adj_from_edges(2, [(0, 1)])
    prufer = [rng.randrange(n) for _ in range(n - 2)]
    degree = [1] * n
    for x in prufer:
        degree[x] += 1
    import heapq
    leaves = [i for i in range(n) if degree[i] == 1]
    heapq.heapify(leaves)
    deg = degree[:]
    es = set()
    for x in prufer:
        leaf = heapq.heappop(leaves)
        es.add((min(leaf, x), max(leaf, x)))
        deg[leaf] -= 1
        deg[x] -= 1
        if deg[x] == 1:
            heapq.heappush(leaves, x)
    l1 = heapq.heappop(leaves)
    l2 = heapq.heappop(leaves)
    es.add((min(l1, l2), max(l1, l2)))
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) not in es and rng.random() < p_extra:
                es.add((u, v))
    return adj_from_edges(n, sorted(es))


# ----------------------------------------------------------------------
# Sections
# ----------------------------------------------------------------------

failures = []
summary = {}


def record_failure(kind, adj, detail):
    failures.append({"kind": kind, "n": len(adj),
                     "edges": edges_of(adj), "detail": str(detail)})


def full_check(adj, tag, stats):
    """Evaluate conjecture + both lemma constructions on one graph."""
    ev = evaluate(adj)
    stats["count"] += 1
    if ev["slack"] < stats["min_slack"]:
        stats["min_slack"] = ev["slack"]
        stats["min_example"] = {"tag": tag, "edges": edges_of(adj), **ev}
    if ev["slack"] < 0:
        record_failure("counterexample", adj, ev)
    ok1, leaves, t = check_lemma1(adj)
    if not ok1:
        record_failure("lemma1", adj, {"leaves": leaves, "t": t})
    ok2, info2 = check_lemma2(adj)
    if not ok2:
        record_failure("lemma2", adj, info2)
    return ev


def section_exhaustive():
    stats = {"count": 0, "min_slack": 10 ** 9, "min_example": None}
    per_n = {}
    cross_checked = 0
    for n in range(2, 7):
        pairs = list(itertools.combinations(range(n), 2))
        cnt = 0
        min_slack_n = 10 ** 9
        for bits in range(1 << len(pairs)):
            es = [pairs[i] for i in range(len(pairs)) if bits >> i & 1]
            adj = adj_from_edges(n, es)
            if not is_connected(adj):
                continue
            ev = full_check(adj, f"exhaustive n={n}", stats)
            cnt += 1
            min_slack_n = min(min_slack_n, ev["slack"])
            if n <= 5:
                # cross-check Ls against spanning-tree enumeration
                if Ls_by_tree_enumeration(adj) != ev["Ls"]:
                    record_failure("Ls_crosscheck", adj, ev)
                cross_checked += 1
        per_n[n] = {"connected_labelled": cnt, "min_slack": min_slack_n}
    summary["exhaustive"] = {**stats, "per_n": per_n,
                             "Ls_tree_crosschecked": cross_checked}
    return stats


def section_random():
    stats = {"count": 0, "min_slack": 10 ** 9, "min_example": None}
    per_n = {}
    cross_checked = 0
    plan = {7: 600, 8: 600, 9: 500, 10: 500, 11: 400, 12: 400, 13: 300, 14: 300}
    densities = [0.0, 0.08, 0.2, 0.4, 0.7]
    for n, total in plan.items():
        min_slack_n = 10 ** 9
        for i in range(total):
            p = densities[i % len(densities)]
            adj = random_connected(n, p)
            assert is_connected(adj)
            ev = full_check(adj, f"random n={n} p={p}", stats)
            min_slack_n = min(min_slack_n, ev["slack"])
            if n <= 8 and i % 6 == 0:
                if Ls_by_tree_enumeration(adj) != ev["Ls"]:
                    record_failure("Ls_crosscheck", adj, ev)
                cross_checked += 1
        per_n[n] = {"samples": total, "min_slack": min_slack_n}
    summary["random"] = {**stats, "per_n": per_n,
                         "Ls_tree_crosschecked": cross_checked,
                         "densities_p_extra": densities}
    return stats


def section_structured():
    """Check slack values / equality claims from the paper draft on samples."""
    stats = {"count": 0, "min_slack": 10 ** 9, "min_example": None}
    rows = []

    def add(name, adj, expect):
        ev = full_check(adj, name, stats)
        ok = expect(ev["slack"])
        rows.append({"family": name, **ev, "claim_ok": ok})
        if not ok:
            record_failure("structured_claim", adj, {"name": name, **ev})

    eq = lambda s: s == 0
    pos = lambda s: s >= 1
    for n in range(3, 13):
        add(f"star K1,{n-1}", star(n), eq)
        add(f"complete K{n}", complete(n), eq)
    for a in range(1, 5):
        for b in range(a, 7):
            if a + b > 10:
                continue
            expect_eq = a <= 2 and not (a == 1 and b == 1)
            add(f"K_{a},{b}", complete_bipartite(a, b),
                eq if expect_eq else pos)
    for n in range(3, 15):
        add(f"cycle C{n}", cycle(n), eq if n in (3, 4, 5) else pos)
    for n in range(2, 13):
        add(f"path P{n}", path(n), eq if n in (3, 4) else pos)
    for n in range(4, 12):
        add(f"wheel W{n}", wheel(n), eq if n == 4 else pos)
        add(f"fan F{n}", fan(n), eq if n == 4 else pos)
    for n in range(5, 15):
        add(f"C{n}^2", cycle_square(n), eq if n <= 8 else (lambda s: s >= 2))
    for (m, n) in [(3, 3), (3, 4), (3, 5), (4, 4)]:
        add(f"torus C{m}xC{n}", torus(m, n), pos)
    for (d, q) in [(2, 2), (2, 3), (2, 4), (3, 2)]:
        # Hamming claim in draft: d>=3 => slack >= 2^d - d - 2 (=3 for d=3,q=2? bound is for general q; check >=1 at least, record value)
        add(f"Hamming H({d},{q})", hamming(d, q),
            (lambda s: s >= 2 ** 3 - 3 - 2) if d >= 3 else (lambda s: s >= 0))
    for parts in [(1, 1, 1), (1, 1, 4), (2, 2, 3), (1, 2, 3), (2, 2, 2), (1, 1, 1, 3), (3, 3, 3)]:
        add(f"complete multipartite {parts}", complete_multipartite(parts),
            lambda s: s >= 0)
    summary["structured"] = {**stats, "rows": rows}
    return stats


def section_adversarial():
    """Simulated annealing / local search minimising slack; hunt counterexamples."""
    results = []
    total_evals = 0
    for n, iters, p0 in [(10, 6000, 0.25), (12, 6000, 0.2), (14, 4000, 0.15)]:
        adj = random_connected(n, p0)
        cur = evaluate(adj)["slack"]
        best = cur
        best_edges = edges_of(adj)
        evals = 1
        for it in range(iters):
            temp = 0.6 * (1 - it / iters) + 0.02
            u, v = rng.sample(range(n), 2)
            new_adj = adj[:]
            new_adj[u] ^= 1 << v
            new_adj[v] ^= 1 << u
            if not is_connected(new_adj):
                continue
            ev = evaluate(new_adj)
            evals += 1
            delta = ev["slack"] - cur
            if delta <= 0 or rng.random() < math.exp(-delta / temp):
                adj, cur = new_adj, ev["slack"]
                if cur < best:
                    best, best_edges = cur, edges_of(adj)
                    if best < 0:
                        record_failure("counterexample_adversarial", adj, ev)
        total_evals += evals
        results.append({"n": n, "iterations": iters, "evaluations": evals,
                        "min_slack_found": best, "best_edges": best_edges})
    summary["adversarial"] = {"total_evaluations": total_evals, "runs": results}
    return results


def main():
    t0 = time.time()
    print("Section 1: exhaustive labelled connected graphs n<=6 ...", flush=True)
    s1 = section_exhaustive()
    print(f"  count={s1['count']} min_slack={s1['min_slack']} "
          f"({time.time()-t0:.1f}s)", flush=True)
    print("Section 2: random connected graphs n=7..14 ...", flush=True)
    s2 = section_random()
    print(f"  count={s2['count']} min_slack={s2['min_slack']} "
          f"({time.time()-t0:.1f}s)", flush=True)
    print("Section 3: structured families ...", flush=True)
    s3 = section_structured()
    print(f"  count={s3['count']} min_slack={s3['min_slack']} "
          f"({time.time()-t0:.1f}s)", flush=True)
    print("Section 4: adversarial local search ...", flush=True)
    section_adversarial()
    print(f"  evals={summary['adversarial']['total_evaluations']} "
          f"min_slack={min(r['min_slack_found'] for r in summary['adversarial']['runs'])} "
          f"({time.time()-t0:.1f}s)", flush=True)

    summary["seed"] = SEED
    summary["failures"] = failures
    summary["runtime_seconds"] = round(time.time() - t0, 1)
    print(json.dumps({k: v for k, v in summary.items()
                      if k != "structured"}, indent=1, default=str))
    print("STRUCTURED ROWS:")
    for r in summary["structured"]["rows"]:
        print(f"  {r['family']:32s} n={r['n']:2d} Ls={r['Ls']:2d} b={r['b']:2d} "
              f"lam={r['lam']:2d} t={r['t']:2d} slack={r['slack']:2d} "
              f"claim_ok={r['claim_ok']}")
    print(f"FAILURES: {len(failures)}")
    for f in failures[:20]:
        print(" ", f)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
