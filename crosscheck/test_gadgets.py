"""Compare each enabled direction of escape.cnf with the component criterion.
Requires python-sat. The samples below are a test, not a proof of the reduction.
"""
from itertools import combinations
from pathlib import Path
import lzma
from random import Random
from pysat.solvers import Solver
from other_model import pieces

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def roots_work(cells, roots):
    adj = {p: set() for p in range(1, 17)}
    for i, j in cells:
        adj[i].add(j+8)
        adj[j+8].add(i)
    remaining = set(adj)
    while remaining:
        start = remaining.pop()
        stack = [start]
        vertices = 0
        edge_ends = 0
        free = 0
        while stack:
            v = stack.pop()
            vertices += 1
            edge_ends += len(adj[v])
            free += int(v in roots)
            for w in adj[v]:
                if w in remaining:
                    remaining.remove(w)
                    stack.append(w)
        if edge_ends != 2 * (vertices - free):
            return False
    return True


def outside(cells):
    roots = {13: {9, 8, 16}, 14: {9, 8}, 15: {9}}.get(len(cells))
    return roots is not None and roots_work(cells, roots)


def check():
    D = list(reversed(list(pieces())))
    universe = sorted(set.union(*D))
    assert len(universe) == 44 and len(D) == 20
    ids = set(range(1, 45))
    archive = Path(__file__).resolve().parents[1] / "data" / "escape.cnf.xz"
    lines = lzma.decompress(archive.read_bytes()).decode("ascii").splitlines()
    assert lines[0] == "p cnf 17032 54002" and len(lines) == 54003
    groups = {}
    last = 44
    for line in lines[1:]:
        guard, *clause, zero = map(int, line.split())
        assert zero == 0
        groups.setdefault(-guard, []).append(clause)
    keys = sorted(k for k in groups if k > 0)
    assert len(groups) == 380 and len(keys) == 190
    rng = Random(20261214)
    inputs = [set(), set(universe)] + [
        {c for c in universe if rng.getrandbits(1)} for _ in range(98)]
    answers = [0, 0]
    for (A, B), key in zip(combinations(D, 2), keys):
        assert key == last + 1
        last = key
        for active, original, other in ((key, A, B), (-key, B, A)):
            specific = groups[active]
            local = {abs(x) for cl in specific for x in cl} - ids
            assert local == set(range(last+1, last+1+len(local)))
            last += len(local)
            with Solver(name="glucose4", bootstrap_with=specific) as s:
                for chosen in inputs:
                    direct = outside((original & chosen) | (other - chosen))
                    model = s.solve(assumptions=[i if c in chosen else -i
                                                 for i, c in enumerate(universe, 1)])
                    assert direct == model, (active, chosen, direct, model)
                    answers[int(direct)] += 1
    assert last == 17032
    print("All 380 directions checked against the component criterion on 100 selectors")
    print("Agreement", sum(answers), "outside H", answers[1], "inside H", answers[0])


if __name__ == "__main__":
    check()
