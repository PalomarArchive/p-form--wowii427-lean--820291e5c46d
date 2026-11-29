#!/usr/bin/env python3
"""Verify the counterexample family G_d to Graffiti.pc / WOWII Conjecture 427.

Conjecture 427 (corrected): for connected G on n > 3 vertices,
    i(G) <= |E(C, V-C)| + floor((2/3) |E(G[V - N(P)])|),
C = cut vertices, P = pendant vertices, i = independent domination number.

G_d: clique on a_1..a_d; each a_i gets a leaf x_i and a path a_i-u_i-v_i-c_i;
each c_i gets a leaf y_i.  n = 6d.  No third-party libraries needed.
"""
import sys

def build(d):
    names, adj = [], {}
    def add(u, v):
        for w in (u, v):
            if w not in adj:
                adj[w] = set(); names.append(w)
        adj[u].add(v); adj[v].add(u)
    for i in range(d):
        for j in range(i + 1, d):
            add(f"a{i}", f"a{j}")
        add(f"a{i}", f"x{i}"); add(f"a{i}", f"u{i}"); add(f"u{i}", f"v{i}")
        add(f"v{i}", f"c{i}"); add(f"c{i}", f"y{i}")
    return names, adj

def cut_vertices(names, adj):
    disc, low, cut, t = {}, {}, set(), [0]
    sys.setrecursionlimit(10000)
    def dfs(u, parent):
        t[0] += 1; disc[u] = low[u] = t[0]; children = 0
        for w in adj[u]:
            if w not in disc:
                children += 1; dfs(w, u); low[u] = min(low[u], low[w])
                if parent is not None and low[w] >= disc[u]: cut.add(u)
            elif w != parent:
                low[u] = min(low[u], disc[w])
        if parent is None and children > 1: cut.add(u)
    dfs(names[0], None)
    return cut

def independent_domination(names, adj):
    idx = {v: k for k, v in enumerate(names)}
    cl = [(1 << idx[v]) | sum(1 << idx[w] for w in adj[v]) for v in names]
    best = [len(names) + 1]
    def rec(cand, undom, size):          # exact branch and bound
        if size >= best[0]: return
        if not undom: best[0] = size; return
        v = (undom & -undom).bit_length() - 1
        opts = cl[v] & cand              # some vertex of N[v] must be chosen
        while opts:
            u = (opts & -opts).bit_length() - 1; opts &= opts - 1
            rec(cand & ~cl[u], undom & ~cl[u], size + 1)
    full = (1 << len(names)) - 1
    rec(full, full, 0)
    return best[0]

if __name__ == "__main__":
    print(" d   n  i(G)  |E(C,V-C)|  |E(G[V-N(P)])|  RHS  i-RHS")
    for d in range(2, 10):
        names, adj = build(d)
        edges = {frozenset((u, w)) for u in adj for w in adj[u]}
        C = cut_vertices(names, adj)
        P = {v for v in names if len(adj[v]) == 1}
        NP = set().union(*(adj[p] for p in P))
        keep = set(names) - NP
        ecv = sum(1 for e in edges if len(e & C) == 1)
        eh = sum(1 for e in edges if e <= keep)
        rhs = ecv + (2 * eh) // 3
        i = independent_domination(names, adj)
        assert i == 3 * d - 1 and ecv == 2 * d and eh == d
        print(f"{d:2d} {len(names):3d} {i:5d} {ecv:11d} {eh:15d} {rhs:4d} {i - rhs:6d}"
              + ("   <-- counterexample" if i > rhs else ""))
