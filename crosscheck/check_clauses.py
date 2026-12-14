"""Reconstruct the clause multiset of Definition 6.2 independently of verify/escape.py."""
from collections import Counter
from itertools import combinations
import lzma
from pathlib import Path
from other_model import pieces


def read_saved():
    data = Path(__file__).resolve().parents[1] / "data/escape.cnf.xz"
    rows = lzma.decompress(data.read_bytes()).decode("ascii").splitlines()
    if rows[0] != "p cnf 17032 54002" or len(rows) != 54003:
        raise ValueError("Unexpected header or clause count")
    histogram = Counter()
    for row in rows[1:]:
        *terms, end = map(int, row.split())
        if end or not terms or not all(1 <= abs(l) <= 17032 for l in terms):
            raise ValueError(row)
        histogram[tuple(sorted(terms))] += 1
    return histogram


def expected():
    # The binary strings from pieces() have the opposite order to the plus-position lists.
    family = list(reversed(list(pieces())))
    columns = sorted(set.union(*family))
    first = len(columns) + 1
    for A, B in combinations(family, 2):
        z = first
        first += 1
        union = sorted(A | B)
        # Use node numbers 1,...,16 with b_1 = 9 unavailable.
        slots = [(c, v) for c in union for v in (c[0], c[1]+8) if v != 9]
        for guard, L in ((-z, A), (z, B)):
            at_cell = {c: [] for c in union}
            at_node = {v: [] for v in range(1, 17) if v != 9}
            for i, (c, v) in enumerate(slots, first):
                at_cell[c].append(i)
                at_node[v].append(i)
            first += len(slots)
            for group in list(at_cell.values()) + list(at_node.values()):
                for i, j in combinations(group, 2):
                    yield guard, -i, -j
            for c, group in at_cell.items():
                if c in A ^ B:
                    value = (columns.index(c)+1) * (1 if c in L else -1)
                    yield guard, -value, *group
                    for i in group:
                        yield guard, value, -i
                else:
                    yield guard, *group
            for v in list(range(1, 8)) + list(range(10, 16)):
                yield guard, *at_node[v]
            for i in at_node[8]:
                yield guard, -i, *at_node[16]
    if first != 17033:
        raise ValueError("Variable numbering mismatch")


if __name__ == "__main__":
    saved = read_saved()
    generated = Counter(tuple(sorted(c)) for c in expected())
    if saved != generated:
        raise ValueError(f"Unexpected clauses {(saved-generated).most_common(3)}, "
                         f"missing clauses {(generated-saved).most_common(3)}")
    print("All 54002 clauses agree with a separate reconstruction, including signs and multiplicities")
