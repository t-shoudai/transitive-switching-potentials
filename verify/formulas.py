"""The propositional formulas Phi^=_k and Phi_k of Definition 6.4 of the paper (Section 6.2, "Local forbidden pairs").

The construction follows Definition 6.4 item by item; comments name the item.  The order in which variables are numbered
and clauses are emitted is fixed by this program (Python's iteration order over sets of small integer tuples does not
depend on PYTHONHASHSEED), and the formulas it writes coincide clause by clause with the stored formulas in
data/formulas/ (checked by check_formulas.py).  The cardinality constraints (C) use the sequential counter of PySAT
(CardEnc.equals with EncType.seqcounter); check_formulas.py checks these clauses exhaustively.

Usage: python3 formulas.py k eq  OUT.cnf     write Phi^=_k  (k = 0..13)
       python3 formulas.py k all OUT.cnf     write Phi_k    (k = 0..13; the paper uses k = 4..9)
"""
import itertools, sys
from pysat.card import CardEnc, EncType

K = 8


def words():
    """D_8, each word given by the set of positions of its letters '+' (positions 1..8; 1 always, 8 never)."""
    return [(1,) + r for r in itertools.combinations(range(2, K), K // 2 - 1)]


def path(plus, m):
    minus = [x for x in range(1, m + 1) if x not in plus]
    return [v for pair in zip(plus, minus) for v in pair]


def piece(plus, m):
    s = path(plus, m)
    return {(x, y) for x, y in zip(s, s[1:])} | {(y, x) for x, y in zip(s, s[1:])}


D = words()
N = len(D)
R = [piece(I, K) for I in D]
COLS = sorted(set().union(*R))                       # U_8, the 44 cells of the pieces of D_8


def two(i, j):
    """the word u_i u_j of length 16 (positions of its letters '+')."""
    return tuple(sorted(set(D[i]) | {x + K for x in D[j]}))


R16 = {(i, j): piece(two(i, j), 2 * K) for i in range(N) for j in range(N) if i != j}


def local(c):
    """a cell of the second window of [16]^2 uses the variable of the corresponding cell of [8]^2."""
    x, y = c
    if x <= K and y <= K:
        return c
    if x > K and y > K:
        return (x - K, y - K)
    return None


class Formula:
    def __init__(self):
        self.nvars = 0
        self.clauses = []
        self.l = {c: self.new() for c in COLS}        # the variables l_c, c in U_8

    def new(self):
        self.nvars += 1
        return self.nvars

    def lit16(self, c):
        lc = local(c)
        assert lc is not None and lc in self.l, c
        return self.l[lc]

    def gadget(self, RX, RY, r, g, lit):
        """(G): the basis gadget Gamma(g; R_X, R_Y, r).  Every clause contains -g.  For a cell c in R_X | R_Y, P_c is true
        if c in R_X & R_Y, l_c if c in R_X - R_Y, and -l_c if c in R_Y - R_X; y_{c,z} for every endpoint z of c other than
        the roots b_1, a_r."""
        roots = {('b', 1), ('a', r)}
        nodes = [(s, v) for s in 'ab' for v in range(1, r + 1) if (s, v) not in roots]
        incident = {z: [] for z in nodes}
        for c in RX | RY:
            ys = []
            for z in (('a', c[0]), ('b', c[1])):
                if z in roots:
                    continue
                y = self.new()
                ys.append(y)
                incident[z].append(y)
            if c in RX and c in RY:                       # P_c is true: some y_{c,z}
                self.clauses.append([-g] + ys)
            else:
                P = lit(c) if c in RX else -lit(c)
                self.clauses.append([-g, -P] + ys)         # P_c -> some y_{c,z}
                for y in ys:
                    self.clauses.append([-g, P, -y])       # not P_c -> no y_{c,z}
            if len(ys) == 2:
                self.clauses.append([-g, -ys[0], -ys[1]])  # not both endpoints
        for z in nodes:                                    # every non-root node gets exactly one cell
            self.clauses.append([-g] + incident[z])
            for a, b in itertools.combinations(incident[z], 2):
                self.clauses.append([-g, -a, -b])


def build(k, with_m=True, fam=None):
    """Phi_k (with_m=True) or Phi^=_k (with_m=False); fam restricts D_8 to a subfamily (indices into D), for tests."""
    fam = list(range(N)) if fam is None else list(fam)
    F = Formula()
    h = {u: F.new() for u in fam}                          # the variables h_u
    for u in fam:                                     # (C): exactly k+1 of the l_c (c in R_u) and -h_u are true
        enc = CardEnc.equals(lits=[F.l[c] for c in sorted(R[u])] + [-h[u]], bound=k + 1, top_id=F.nvars,
                             encoding=EncType.seqcounter)
        F.nvars = max(F.nvars, enc.nv)
        F.clauses += enc.clauses
    for i, j in itertools.combinations(fam, 2):             # pairs u < v
        g1, g2 = F.new(), F.new()
        F.clauses.append([h[i], h[j], g1, g2])             # (P), equal weights
        F.clauses.append([-h[i], -h[j], g1, g2])
        F.gadget(R[i], R[j], K, g1, lambda c: F.l[c])     # (G) for g^1_uv with (R_u, R_v, 8)
        F.gadget(R[j], R[i], K, g2, lambda c: F.l[c])     # (G) for g^2_uv with (R_v, R_u, 8)
        if with_m:
            m1, m2 = F.new(), F.new()
            F.clauses.append([h[i], -h[j], m1, m2])        # (P), weights differing by one (Phi_k only)
            F.clauses.append([-h[i], h[j], m1, m2])
            F.gadget(R16[(i, j)], R16[(j, i)], 2 * K, m1, F.lit16)   # (G) for m^1_uv with (R_uv, R_vu, 16)
            F.gadget(R16[(j, i)], R16[(i, j)], 2 * K, m2, F.lit16)   # (G) for m^2_uv with (R_vu, R_uv, 16)
    return F, h


def dimacs_lines(F):
    return ['p cnf %d %d' % (F.nvars, len(F.clauses))] + [' '.join(map(str, c)) + ' 0' for c in F.clauses]


def check_bridges():
    """equation (6.1): R_{uv} = R_u + (R_v + 8) + {(8, 9), (9, 8)} for u != v."""
    for (i, j), r in R16.items():
        assert r == R[i] | {(x + K, y + K) for x, y in R[j]} | {(K, K + 1), (K + 1, K)}, (i, j)


if __name__ == '__main__':
    check_bridges()
    k, kind, out = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    F, h = build(k, with_m=(kind == 'all'))
    with open(out, 'w') as fh:
        fh.write('c %s of Definition 6.4, k=%d; l_c = 1..%d for the cells %s; h_u = %d..%d\n' % (
            'Phi_k' if kind == 'all' else 'Phi^=_k', k, len(COLS), ' '.join('%d,%d' % c for c in COLS),
            len(COLS) + 1, len(COLS) + N))
        fh.write('\n'.join(dimacs_lines(F)) + '\n')
    print('wrote %s: k=%d, %d variables, %d clauses' % (out, k, F.nvars, len(F.clauses)))
