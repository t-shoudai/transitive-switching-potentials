"""Definition 6.2. Encode the negation of Proposition 6.1.
Python 3, no third-party packages to regenerate the DIMACS file.
"""
from itertools import combinations
from pathlib import Path
from hashlib import sha256
import sys


def piece(word):
    pos = [i for i, c in enumerate(word, 1) if c == "+"]
    neg = [i for i, c in enumerate(word, 1) if c == "-"]
    path = [i for p in zip(pos, neg) for i in p]
    return {(r, s) for a, b in zip(path, path[1:]) for r, s in [(a, b), (b, a)]}


def words():
    return ["+" + "".join("+" if i in plus else "-" for i in range(2, 8)) + "-"
            for plus in combinations(range(2, 8), 3)]


def build():
    pieces = [piece(u) for u in words()]
    cells = sorted(set.union(*pieces))
    assert len(cells) == 44 and len(pieces) == 20 and all(len(r) == 14 for r in pieces)
    sel = {c: i for i, c in enumerate(cells, 1)}
    num = len(sel)
    clauses = []

    def fresh():
        nonlocal num
        num += 1
        return num

    def direction(A, B, active):
        # Node i is a_i and -j is b_j. Root b_1 is always unfilled.
        incident = {v: [] for v in list(range(1, 9)) + list(range(-8, -1))}

        def require(*literals):
            clauses.append((-active, *literals))

        for i, j in sorted(A | B):
            assignment = []
            for v in (i, -j):
                if v != -1:
                    a = fresh()
                    assignment.append(a)
                    incident[v].append(a)
            # A present cell must be assigned exactly once. An absent cell is unused.
            if (i, j) in A & B:
                require(*assignment)
            else:
                present = sel[i, j] if (i, j) in A else -sel[i, j]
                require(-present, *assignment)
                for a in assignment:
                    require(present, -a)
            if len(assignment) == 2:
                require(-assignment[0], -assignment[1])

        for v, variables in incident.items():
            if abs(v) != 8:
                require(*variables)
            for x, y in combinations(variables, 2):
                require(-x, -y)

        # Forbid the output {2} alone. If a_8 is covered, b_8 must be covered.
        for x in incident[8]:
            require(-x, *incident[-8])

    for A, B in combinations(pieces, 2):
        z = fresh()
        direction(A, B, z)
        direction(B, A, -z)
    return num, clauses


def dimacs(num, clauses):
    return ("p cnf %d %d\n" % (num, len(clauses)) +
            "".join(" ".join(map(str, clause)) + " 0\n" for clause in clauses)).encode("ascii")


if __name__ == "__main__":
    n, clauses = build()
    data = dimacs(n, clauses)
    print("variables", n, "clauses", len(clauses), "SHA-256", sha256(data).hexdigest())
    Path(sys.argv[1] if len(sys.argv) > 1 else "escape.cnf").write_bytes(data)
