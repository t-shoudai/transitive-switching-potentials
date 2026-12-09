"""Words, pieces, the matroid M_n and the state of a terminal graph (Sections 2 and 4 of the paper), written directly
from the definitions.  Python standard library only.

A word is a string over '+' and '-'.  A cell (x, y) of [n]^2 is the edge a_x b_y; nodes are ('a', x) and ('b', y).
"""
import itertools
from monoid import BOT, make_state


def balanced_words(n, first='+', last='-'):
    """the family D_n: balanced words of length n beginning with '+' and ending with '-'."""
    out = []
    for plus in itertools.combinations(range(n), n // 2):
        w = ''.join('+' if i in plus else '-' for i in range(n))
        if w[0] == first and w[-1] == last:
            out.append(w)
    return out


def path(w):
    """P_w = (i_1, j_1, i_2, j_2, ...), positions counted from 1."""
    ii = [k + 1 for k, c in enumerate(w) if c == '+']
    jj = [k + 1 for k, c in enumerate(w) if c == '-']
    assert len(ii) == len(jj)
    return [v for pair in zip(ii, jj) for v in pair]


def piece(w):
    p = path(w)
    cells = set()
    for x, y in zip(p, p[1:]):
        cells.add((x, y))
        cells.add((y, x))
    return frozenset(cells)


def has_assignment(nodes, edges, roots):
    """a bijection phi from the edges onto the non-root nodes with phi(e) an endpoint of e (bipartite matching).
    edges: list of pairs of nodes (a multigraph; loops are not allowed)."""
    targets = [v for v in nodes if v not in roots]
    if len(edges) != len(targets):
        return False
    owner = {}

    def augment(e, seen):
        for v in edges[e]:
            if v in roots or v in seen:
                continue
            seen.add(v)
            if v not in owner or augment(owner[v], seen):
                owner[v] = e
                return True
        return False
    for e in range(len(edges)):
        if not augment(e, set()):
            return False
    return True


def is_basis(cells, n):
    """Definition 2.4: (V_n, B) with roots {b_1, a_n} has an assignment."""
    nodes = [(s, v) for s in 'ab' for v in range(1, n + 1)]
    edges = [(('a', x), ('b', y)) for x, y in cells]
    return has_assignment(nodes, edges, {('b', 1), ('a', n)})


def graph_state(nodes, edges, terminals):
    """Definition 4.3: the state of a terminal graph (multigraph without loops) with terminals tau_1..tau_4."""
    parent = {v: v for v in nodes}

    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v
    for x, y in edges:
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[ry] = rx
    nv, ne = {}, {}
    for v in nodes:
        nv[find(v)] = nv.get(find(v), 0) + 1
    for x, y in edges:
        ne[find(x)] = ne.get(find(x), 0) + 1
    term_roots = {find(t) for t in terminals}
    rank = {}
    for r in nv:
        g = ne.get(r, 0) - nv[r] + 1
        if g >= 2:
            return BOT
        if g == 0 and r not in term_roots:
            return BOT
        rank[r] = g
    blocks = {}
    for k, t in enumerate(terminals, start=1):
        blocks.setdefault(find(t), []).append(k)
    return make_state((ks, rank[r]) for r, ks in blocks.items())


def window_state(cells, r):
    """st(C) for C a subset of [r]^2: the window graph (V_r, C) with terminals a_1, b_1, a_r, b_r."""
    nodes = [(s, v) for s in 'ab' for v in range(1, r + 1)]
    edges = [(('a', x), ('b', y)) for x, y in cells]
    return graph_state(nodes, edges, [('a', 1), ('b', 1), ('a', r), ('b', r)])
