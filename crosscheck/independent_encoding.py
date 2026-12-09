#!/usr/bin/env python3
"""Independent re-encoding of Proposition 6.3 ("Local forbidden pairs") of
main.tex ("Asymptotic Nonexistence of Transitive Switching Potentials").

Written from the statement in the paper only (Sections 2, 4, 6.2); no other code
of the repository is used.  Everything combinatorial is recomputed here from the
definitions: the words D_8, their paths and pieces R_u, the matroid basis test of
Definition 2.4 (bipartite matching of cells to non-root nodes), the exchanges
C_uv and the two-window exchanges B_{uv,vu} (pieces of the concatenated words of
length 16 are computed directly from their paths, not from eq. (6.1)).

Encoding (independent of Definition 6.4 in its details):
  * variables l_c for the cells c of U_8 (numbered 1..44 in lexicographic order);
  * cardinality: a full totalizer (Bailleux-Boufkhad) over the 14 literals l_c,
    c in R_u, written by hand; output o_j <-> "at least j inputs true" (both
    directions).  sigma(u) in {k,k+1} is the unit clauses o_k, -o_{k+2}; and
    h_u := o_{k+1} (so sigma(u) = k + h_u);
  * pair clauses: for u<v: (h_u = h_v) -> g1 v g2, and, in the full formula,
    (h_u != h_v) -> m1 v m2;
  * basis gadget ("orientation gadget"): one orientation bit d_c per present cell
    with two non-root endpoints (d_c true: assigned to a_x, false: to b_y);
    cells with one non-root endpoint are assigned to it; a cell with no non-root
    endpoint must be absent.  For every non-root node z: at most one present cell
    oriented to z (pairwise clauses) and at least one (with auxiliary literals
    s -> P_c, s -> orientation).  All clauses contain -selector.
Correctness of the gadget: with the selector true, a solution yields a map
phi(c) = endpoint the cell is oriented to, defined on the present cells B, into
the non-root nodes; AMO makes it injective and ALO surjective, so it is an
assignment and B is a basis.  Conversely an assignment phi gives orientations
(d_c from phi) and s := [c in B and phi(c)=z], satisfying all clauses.  With the
selector false all gadget clauses are satisfied (s := false).

Needs python-sat (PySAT; CaDiCaL 1.5.3 through PySAT writes the DRAT proofs) and DRAT-trim.  About six minutes.
Run: DRAT_TRIM=/path/to/drat-trim python3 independent_encoding.py      (default: drat-trim on the PATH)
Temporary CNF and DRAT files are written to a temporary directory, which is removed at the end.
"""

import hashlib
import itertools
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time

from pysat.solvers import Solver

SCRATCH = None                                   # set in main(): a temporary directory
DRAT_TRIM = os.environ.get('DRAT_TRIM', 'drat-trim')

N_FAIL = 0


def log(msg=''):
    print(msg, flush=True)


def check(name, ok, t0, extra=''):
    global N_FAIL
    if not ok:
        N_FAIL += 1
    log('[%s] %s%s  (%.2f s)' % ('PASS' if ok else 'FAIL', name,
                                 (' -- ' + extra) if extra else '', time.time() - t0))


# ---------------------------------------------------------------------------
# Words, paths, pieces (Section 2.1)
# ---------------------------------------------------------------------------

def words_D(n):
    """Balanced words of length n over {+,-} beginning with + and ending with -."""
    out = []
    for pos in itertools.combinations(range(n), n // 2):
        w = ['-'] * n
        for p in pos:
            w[p] = '+'
        w = ''.join(w)
        if w[0] == '+' and w[-1] == '-':
            out.append(w)
    return sorted(out)


def path_of(w):
    plus = [i + 1 for i, ch in enumerate(w) if ch == '+']
    minus = [i + 1 for i, ch in enumerate(w) if ch == '-']
    assert len(plus) == len(minus)
    seq = []
    for i, j in zip(plus, minus):
        seq += [i, j]
    return seq


def piece(w):
    v = path_of(w)
    R = set()
    for l in range(len(v) - 1):
        R.add((v[l], v[l + 1]))
        R.add((v[l + 1], v[l]))
    return frozenset(R)


D8 = words_D(8)
R8 = {u: piece(u) for u in D8}
U8 = sorted(set().union(*R8.values()))
R16 = {(u, v): piece(u + v) for u in D8 for v in D8}   # piece of the concatenation uv


# ---------------------------------------------------------------------------
# Matroid basis test (Definition 2.4), two independent implementations
# ---------------------------------------------------------------------------

def is_basis(B, r):
    """B subset of [r]^2 is a basis of M_r iff the cells can be assigned bijectively
    to the non-root nodes (roots b_1, a_r), each cell to one of its endpoints.
    Implemented as bipartite matching (augmenting paths)."""
    roots = {('b', 1), ('a', r)}
    for (x, y) in B:
        assert 1 <= x <= r and 1 <= y <= r
    if len(B) != 2 * r - 2:          # number of non-root nodes
        return False
    owner = {}

    def ends(c):
        return [z for z in (('a', c[0]), ('b', c[1])) if z not in roots]

    def augment(c, seen):
        for z in ends(c):
            if z in seen:
                continue
            seen.add(z)
            if z not in owner or augment(owner[z], seen):
                owner[z] = c
                return True
        return False

    for c in B:
        if not augment(c, set()):
            return False
    return True    # all 2r-2 cells matched injectively into 2r-2 non-root nodes


def is_basis_components(B, r):
    """Second implementation via Lemma 2.3: every component K has e(K)+g(K)=1."""
    nodes = [('a', i) for i in range(1, r + 1)] + [('b', i) for i in range(1, r + 1)]
    parent = {z: z for z in nodes}

    def find(z):
        while parent[z] != z:
            parent[z] = parent[parent[z]]
            z = parent[z]
        return z
    for (x, y) in B:
        a, b = find(('a', x)), find(('b', y))
        if a != b:
            parent[a] = b
    nv, ne, nr = {}, {}, {}
    for z in nodes:
        f = find(z)
        nv[f] = nv.get(f, 0) + 1
        nr[f] = nr.get(f, 0) + (1 if z in (('b', 1), ('a', r)) else 0)
    for (x, y) in B:
        f = find(('a', x))
        ne[f] = ne.get(f, 0) + 1
    for f in nv:
        g = ne.get(f, 0) - nv[f] + 1
        if nr[f] + g != 1:
            return False
    return True


_bcache = {}


def basis(B, r):
    key = (frozenset(B), r)
    if key not in _bcache:
        _bcache[key] = is_basis(key[0], r)
    return _bcache[key]


# ---------------------------------------------------------------------------
# The direct statement (Proposition 6.3)
# ---------------------------------------------------------------------------

def sigma(L0, u):
    return len(R8[u] & L0)


def C_ex(L0, u, v):
    return (R8[u] & L0) | (R8[v] - L0)


def L_two(L0):
    return set(L0) | {(x + 8, y + 8) for (x, y) in L0}


def B16(L0, u, v):
    """B_{uv,vu} = (R_{uv} cap L) cup (R_{vu} minus L), L = L0 cup (L0+8)."""
    L = L_two(L0)
    return (R16[(u, v)] & L) | (R16[(v, u)] - L)


def violates2(L0, fam):
    s = {u: sigma(L0, u) for u in fam}
    for u, v in itertools.combinations(fam, 2):
        if s[u] == s[v] and not (basis(C_ex(L0, u, v), 8) or basis(C_ex(L0, v, u), 8)):
            return False
    return True


def bad3_pairs(L0, fam):
    """Pairs witnessing condition (3)."""
    s = {u: sigma(L0, u) for u in fam}
    out = []
    for u, v in itertools.combinations(fam, 2):
        if abs(s[u] - s[v]) == 1 and not (basis(B16(L0, u, v), 16) or basis(B16(L0, v, u), 16)):
            out.append((u, v))
    return out


def direct_pred(L0, fam, k, with3):
    """'Some L0 ... violates (2) [and (3)]' for this particular L0, family and k."""
    L0 = frozenset(L0)
    if any(not (k <= sigma(L0, u) <= k + 1) for u in fam):
        return False
    if not violates2(L0, fam):
        return False
    if with3 and bad3_pairs(L0, fam):
        return False
    return True


# ---------------------------------------------------------------------------
# CNF construction (own encoding)
# ---------------------------------------------------------------------------

TT, FF = 'T', 'F'      # constant literals


def neg(l):
    if l == TT:
        return FF
    if l == FF:
        return TT
    return -l


class CNF:
    def __init__(self):
        self.nv = 0
        self.clauses = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, lits):
        out = []
        for l in lits:
            if l == TT:
                return
            if l == FF:
                continue
            if -l in out:
                return
            if l not in out:
                out.append(l)
        if not out:
            raise ValueError('empty clause generated')
        self.clauses.append(out)


def totalizer(cnf, lits, mutate=None):
    """Returns R with R[j-1] <-> (at least j of lits are true), both directions.
    `mutate='no_down'` (negative control only) drops the downward clauses."""
    if len(lits) == 1:
        return [lits[0]]
    mid = len(lits) // 2
    A = totalizer(cnf, lits[:mid], mutate)
    Bv = totalizer(cnf, lits[mid:], mutate)
    p, q = len(A), len(Bv)
    R = [cnf.new() for _ in range(p + q)]

    def a(i):
        return TT if i == 0 else (FF if i > p else A[i - 1])

    def b(j):
        return TT if j == 0 else (FF if j > q else Bv[j - 1])
    for i in range(p + 1):
        for j in range(q + 1):
            if i + j >= 1:                       # a_i & b_j -> r_{i+j}
                cnf.add([neg(a(i)), neg(b(j)), R[i + j - 1]])
            if i + j + 1 <= p + q and mutate != 'no_down':   # -a_{i+1} & -b_{j+1} -> -r_{i+j+1}
                cnf.add([a(i + 1), b(j + 1), -R[i + j]])
    return R


def basis_gadget(cnf, g, Pmap, r, mutate=None):
    """g -> {c : P_c true} is a basis of M_r (orientation gadget).
    `mutate` is only used for negative controls ('no_amo' / 'no_alo' drop a clause family)."""
    roots = {('b', 1), ('a', r)}
    nodes = [('a', i) for i in range(1, r + 1)] + [('b', i) for i in range(1, r + 1)]
    terms = {z: [] for z in nodes if z not in roots}
    for c in sorted(Pmap):
        P = Pmap[c]
        if P == FF:
            continue
        E = [z for z in (('a', c[0]), ('b', c[1])) if z not in roots]
        if not E:
            cnf.add([-g, neg(P)])
        elif len(E) == 1:
            terms[E[0]].append([P])
        else:
            d = cnf.new()
            terms[E[0]].append([P, d])
            terms[E[1]].append([P, -d])
    for z in sorted(terms):
        ts = terms[z]
        if mutate != 'no_amo':
            for t1, t2 in itertools.combinations(ts, 2):      # at most one
                cnf.add([-g] + [neg(l) for l in t1] + [neg(l) for l in t2])
        if mutate == 'no_alo':
            continue
        alo = [-g]                                              # at least one
        for t in ts:
            tr = [l for l in t if l != TT]
            if not tr:
                alo = None
                break
            if len(tr) == 1:
                alo.append(tr[0])
            else:
                s = cnf.new()
                for l in tr:
                    cnf.add([-s, l])
                alo.append(s)
        if alo is not None:
            cnf.add(alo)


def new_cnf_with_ell():
    cnf = CNF()
    ell = {c: cnf.new() for c in U8}          # variables 1..44
    return cnf, ell


def P8(ell, u, v):
    """Membership literal of cells in C_uv = (R_u cap L0) cup (R_v minus L0)."""
    P = {}
    for c in R8[u] | R8[v]:
        if c in R8[u] and c in R8[v]:
            P[c] = TT
        elif c in R8[u]:
            P[c] = ell[c]
        else:
            P[c] = -ell[c]
    return P


def lam16(ell, c):
    x, y = c
    if 1 <= x <= 8 and 1 <= y <= 8:
        c0 = (x, y)
    elif 9 <= x <= 16 and 9 <= y <= 16:
        c0 = (x - 8, y - 8)
    else:
        return FF
    assert c0 in ell
    return ell[c0]


def P16(ell, u, v):
    X, Y = R16[(u, v)], R16[(v, u)]
    P = {}
    for c in X | Y:
        lam = lam16(ell, c)
        if c in X and c in Y:
            P[c] = TT
        elif c in X:
            P[c] = lam
        else:
            P[c] = neg(lam)
    return P


def build_formula(k, fam, with3):
    cnf, ell = new_cnf_with_ell()
    h = {}
    for u in fam:
        out = totalizer(cnf, [ell[c] for c in sorted(R8[u])])
        n = len(out)
        if k >= 1:
            cnf.add([out[k - 1]])        # sigma(u) >= k
        if k + 2 <= n:
            cnf.add([-out[k + 1]])       # sigma(u) <= k+1
        h[u] = out[k]                    # sigma(u) >= k+1
    for u, v in itertools.combinations(fam, 2):
        g1, g2 = cnf.new(), cnf.new()
        cnf.add([h[u], h[v], g1, g2])
        cnf.add([-h[u], -h[v], g1, g2])
        basis_gadget(cnf, g1, P8(ell, u, v), 8)
        basis_gadget(cnf, g2, P8(ell, v, u), 8)
        if with3:
            m1, m2 = cnf.new(), cnf.new()
            cnf.add([h[u], -h[v], m1, m2])
            cnf.add([-h[u], h[v], m1, m2])
            basis_gadget(cnf, m1, P16(ell, u, v), 16)
            basis_gadget(cnf, m2, P16(ell, v, u), 16)
    return cnf, ell


def fix_assumptions(ell, L0, cells=None):
    cells = U8 if cells is None else cells
    return [ell[c] if c in L0 else -ell[c] for c in cells]


def decode(model, ell):
    pos = set(l for l in model if l > 0)
    return frozenset(c for c in U8 if ell[c] in pos)


def write_dimacs(nv, clauses, path):
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(clauses)))
        for cl in clauses:
            f.write(' '.join(map(str, cl)) + ' 0\n')
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def solve_with_drat(nv, clauses, name):
    """Write the formula, solve it with CaDiCaL 1.5.3 (PySAT) producing a DRAT proof,
    and, if UNSAT, check the proof with drat-trim.  The solver gets exactly the
    clauses written to the file."""
    path = os.path.join(SCRATCH, name + '.cnf')
    digest = write_dimacs(nv, clauses, path)
    t1 = time.time()
    with Solver(name='cadical153', bootstrap_with=clauses, with_proof=True) as s:
        res = s.solve()
        model = s.get_model() if res else None
        proof = None if res else s.get_proof()
    tsolve = time.time() - t1
    info = {'sha256': digest, 'tsolve': tsolve, 'verified': None, 'drat': 'n/a (SAT)'}
    if not res:
        ppath = os.path.join(SCRATCH, name + '.drat')
        with open(ppath, 'w') as f:
            f.write('\n'.join(proof) + '\n')
        dbytes = os.path.getsize(ppath)
        t3 = time.time()
        try:
            pr = subprocess.run([DRAT_TRIM, path, ppath, '-t', '20000'], capture_output=True,
                                text=True, timeout=25000)
            verified = any(line.strip() == 's VERIFIED' for line in pr.stdout.splitlines())
        except subprocess.TimeoutExpired:
            verified = False
        info['verified'] = verified
        info['drat'] = '%s by drat-trim in %.2f s, proof %d bytes' % (
            'VERIFIED' if verified else 'NOT verified', time.time() - t3, dbytes)
    return res, model, info


def totalizer_exhaustive(mutate=None):
    """For all 2^14 input assignments, unit propagation must force every output o_j to
    [count >= j] without conflict (spot-checked also by full solves)."""
    cnf = CNF()
    ins = [cnf.new() for _ in range(14)]
    outs = totalizer(cnf, ins, mutate)
    ok = len(outs) == 14
    with Solver(name='minisat22', bootstrap_with=cnf.clauses) as s:
        for mask in range(1 << 14):
            ass = [ins[i] if (mask >> i) & 1 else -ins[i] for i in range(14)]
            cntb = bin(mask).count('1')
            st, implied = s.propagate(assumptions=ass)
            imp = set(implied)
            want = [outs[j] if cntb >= j + 1 else -outs[j] for j in range(14)]
            if not st or not all(w in imp for w in want):
                ok = False
                break
            if mask % 1024 == 0:
                ok &= s.solve(assumptions=ass)
    return ok, cnf


def gadget_test(L0s, mutate=None):
    """For every ordered pair u != v, the gadgets for C_uv (r=8) and B_{uv,vu} (r=16),
    each with its own selector, in one CNF; for each L0 and selector g:
    SAT(gadget, g, L0 fixed) must equal the direct basis test."""
    cnf, ell = new_cnf_with_ell()
    sel = {}
    for u in D8:
        for v in D8:
            if u == v:
                continue
            g = cnf.new()
            basis_gadget(cnf, g, P8(ell, u, v), 8, mutate)
            sel[(8, u, v)] = g
            g = cnf.new()
            basis_gadget(cnf, g, P16(ell, u, v), 16, mutate)
            sel[(16, u, v)] = g
    stats = {8: [0, 0], 16: [0, 0]}
    ndis = 0
    with Solver(name='glucose4', bootstrap_with=cnf.clauses) as s:
        for L0 in L0s:
            fa = fix_assumptions(ell, L0)
            for (r, u, v), g in sel.items():
                direct = basis(C_ex(L0, u, v), 8) if r == 8 else basis(B16(L0, u, v), 16)
                if s.solve(assumptions=fa + [g]) != direct:
                    ndis += 1
                stats[r][direct] += 1
    return ndis, stats, (cnf.nv, len(cnf.clauses))


def fmtL(L0):
    return '{' + ' '.join('%d%d' % c for c in sorted(L0)) + '}'


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    global SCRATCH
    SCRATCH = tempfile.mkdtemp()
    try:
        return run()
    finally:
        shutil.rmtree(SCRATCH, ignore_errors=True)


def run():
    T_ALL = time.time()
    rng = random.Random(20261209)
    log('Independent encoding of Proposition 6.3 (local forbidden pairs)')
    log('python-sat solvers: cadical153 (with DRAT proofs), glucose4 (second opinion / validation)')
    log('')

    # ---------------- Step 1: combinatorial objects --------------------------------
    log('== Step 1: words, pieces, basis test ==')
    t0 = time.time()
    check('|D_8| = 20', len(D8) == 20, t0, 'got %d' % len(D8))
    t0 = time.time()
    check('|R_u| = 14 for all u in D_8', all(len(R8[u]) == 14 for u in D8), t0)
    t0 = time.time()
    check('|U_8| = 44', len(U8) == 44, t0, 'got %d' % len(U8))
    t0 = time.time()
    check('no piece R_u (u in D_8) is a basis of M_8',
          not any(is_basis(R8[u], 8) for u in D8), t0)
    t0 = time.time()
    ok = all(len(R16[(u, v)]) == 30 for u in D8 for v in D8)
    ok2 = all(R16[(u, v)] == R8[u] | {(x + 8, y + 8) for (x, y) in R8[v]} | {(8, 9), (9, 8)}
              for u in D8 for v in D8)
    check('pieces of the 400 words uv (computed from their own paths) have 30 cells and equal '
          'R_u + (R_v+8) + {(8,9),(9,8)}', ok and ok2, t0)
    t0 = time.time()
    # two implementations of the basis test agree
    cnt = [0, 0]
    agree = True
    for trial in range(30000):
        r = 8 if trial % 2 == 0 else 16
        if r == 8:
            u, v = rng.choice(D8), rng.choice(D8)
            pool = sorted(R8[u] | R8[v])
        else:
            u, v = rng.choice(D8), rng.choice(D8)
            pool = sorted(R16[(u, v)] | R16[(v, u)])
        if trial % 3 == 0:     # exchanges of random L0
            L0 = frozenset(c for c in U8 if rng.random() < 0.5)
            B = C_ex(L0, u, v) if r == 8 else B16(L0, u, v)
        else:
            B = set(rng.sample(pool, min(len(pool), 2 * r - 2 + rng.choice([-1, 0, 0, 0, 1]))))
        b1, b2 = is_basis(B, r), is_basis_components(B, r)
        agree &= (b1 == b2)
        cnt[b1] += 1
    check('matching basis test == component criterion (Lemma 2.3) on 30000 random cell sets',
          agree, t0, '%d bases, %d non-bases' % (cnt[1], cnt[0]))
    log('')

    # ---------------- Step 3a: cardinality encoding (exhaustive) ---------------------
    log('== Step 3: validation of the encoding ==')
    t0 = time.time()
    ok, tcnf = totalizer_exhaustive()
    check('totalizer over 14 inputs: for all 2^14 inputs, unit propagation forces o_j = [count>=j] '
          'for all j (no conflict)', ok, t0, '%d vars, %d clauses' % (tcnf.nv, len(tcnf.clauses)))
    log('   (every word uses this same template on its 14 cell variables; units o_k, -o_{k+2} give '
        'k <= sigma(u) <= k+1 and h_u = o_{k+1})')
    t0 = time.time()
    okm, _ = totalizer_exhaustive(mutate='no_down')
    check('negative control: the same test detects a mutated totalizer (downward clauses removed)',
          not okm, t0)

    # ---------------- Step 3b: basis gadgets in isolation ----------------------------
    t0 = time.time()
    tests = []
    for i in range(60):
        p = rng.choice([0.3, 0.4, 0.5, 0.6, 0.7])
        tests.append(frozenset(c for c in U8 if rng.random() < p))
    ndis, stats, gsize = gadget_test(tests)
    check('gadgets alone: SAT(gadget & g & L0 fixed) == direct basis test, 60 random L0 x 760 gadgets',
          ndis == 0, t0, 'r=8: %d bases/%d non-bases; r=16: %d bases/%d non-bases; gadget CNF %d vars %d '
          'clauses; %d disagreements' % (stats[8][1], stats[8][0], stats[16][1], stats[16][0], *gsize, ndis))

    # ---------------- Step 4 (main solves, done before the rest of step 3 so that the
    # satisfying column sets can be reused as validation data) ------------------------
    log('')
    log('== Step 4: the 28 formulas (Phi^=_k: violates (2); Phi_k: violates (2) and (3)), full D_8 ==')
    results = {}
    sat_models = {}
    formulas = {}
    for with3 in (False, True):
        for k in range(14):
            name = ('Phi_%d' if with3 else 'PhiEq_%d') % k
            t0 = time.time()
            cnf, ell = build_formula(k, D8, with3)
            formulas[(k, with3)] = (cnf, ell)
            tb = time.time() - t0
            res, model, info = solve_with_drat(cnf.nv, cnf.clauses, name)
            t2 = time.time()
            with Solver(name='glucose4', bootstrap_with=cnf.clauses) as s2:
                res2 = s2.solve()
            tg = time.time() - t2
            verified = info['verified']
            results[(k, with3)] = (res, res2, verified)
            if res:
                sat_models[(k, with3)] = decode(model, ell)
            if not with3:
                expected = 4 <= k <= 9
                claim = 'paper: %s' % ('SAT' if expected else 'UNSAT')
            elif 4 <= k <= 9:
                expected = False
                claim = 'paper: UNSAT'
            else:
                expected = False
                claim = 'paper: not stated; implied UNSAT since Phi_k contains Phi^=_k'
            ok = (res == expected) and (res2 == res) and (res or verified)
            check('%-9s %s (%s)' % (name, 'SAT' if res else 'UNSAT', claim), ok, t0,
                  '%d vars, %d clauses, sha256 %s..; build %.2fs, cadical %.2fs, glucose4 %.2fs (%s); DRAT %s'
                  % (cnf.nv, len(cnf.clauses), info['sha256'][:16], tb, info['tsolve'], tg,
                     'SAT' if res2 else 'UNSAT', info['drat']))

    # ---------------- Step 4b: decode and confirm satisfiable cases ------------------------
    log('')
    log('== Step 4b: satisfiable cases decoded and checked directly ==')
    for k in range(4, 10):
        if (k, False) not in sat_models:
            continue
        t0 = time.time()
        L0 = sat_models[(k, False)]
        sig = sorted(set(sigma(L0, u) for u in D8))
        v2 = violates2(L0, D8)
        bp = bad3_pairs(L0, D8)
        neq = sum(1 for u, v in itertools.combinations(D8, 2) if sigma(L0, u) == sigma(L0, v))
        ok = set(sig) <= {k, k + 1} and v2 and len(bp) > 0
        check('PhiEq_%d model: L0 = %s (|L0|=%d)' % (k, fmtL(L0), len(L0)), ok, t0,
              'sigma values %s, #{u: sigma=k}=%d; violates (2): %s (%d equal-weight pairs, each with a basis); '
              'satisfies (3): %s (%d pairs with |dsigma|=1 and no basis in either direction)'
              % (sig, sum(1 for u in D8 if sigma(L0, u) == k), v2, neq, len(bp) > 0, len(bp)))
        if len(bp) > 0:
            log('      a pair witnessing (3): u=%s v=%s, sigma(u)=%d, sigma(v)=%d'
                % (bp[0][0], bp[0][1], sigma(L0, bp[0][0]), sigma(L0, bp[0][1])))

    # all solutions of PhiEq_k, projected on the cell variables
    log('')
    log('-- enumerating all solutions of PhiEq_k (k=4..9) projected on the 44 cell variables; the final')
    log('   UNSAT (formula + blocking clauses) is certified by DRAT, so the list is complete --')
    all_solutions = {}
    for k in range(4, 10):
        t0 = time.time()
        cnf, ell = formulas[(k, False)]
        sols = []
        blocking = []
        ok = True
        with Solver(name='cadical153', bootstrap_with=cnf.clauses) as s:
            while s.solve():
                L0 = decode(s.get_model(), ell)
                if L0 in sols:
                    ok = False
                    break
                sols.append(L0)
                cl = [-ell[c] if c in L0 else ell[c] for c in U8]
                blocking.append(cl)
                s.add_clause(cl)
                if len(sols) > 200000:
                    ok = False
                    break
        res, _, info = solve_with_drat(cnf.nv, cnf.clauses + blocking, 'PhiEq_%d_blocked' % k)
        n_v2 = sum(1 for L0 in sols if direct_pred(L0, D8, k, False))
        n_3 = sum(1 for L0 in sols if bad3_pairs(L0, D8))
        all_solutions[k] = sols
        ok = ok and (not res) and info['verified'] and n_v2 == len(sols) and n_3 == len(sols)
        check('PhiEq_%d: exactly %d column sets L0 in U_8; all violate (2) with sigma in {%d,%d} (direct), '
              'all satisfy (3) (direct)' % (k, len(sols), k, k + 1), ok, t0,
              'direct: %d/%d violate (2), %d/%d satisfy (3); completeness: PhiEq_%d + %d blocking clauses '
              'UNSAT, DRAT %s' % (n_v2, len(sols), n_3, len(sols), k, len(blocking), info['drat']))
    t0 = time.time()
    U8set = frozenset(U8)
    ok = all({U8set - L0 for L0 in all_solutions[k]} == set(all_solutions[13 - k]) for k in range(4, 10))
    check('symmetry: L0 -> U_8 minus L0 maps the solutions for k bijectively onto those for 13-k',
          ok, t0, 'counts %s' % [len(all_solutions[k]) for k in range(4, 10)])
    t0 = time.time()
    others = [(x, y) for x in range(1, 9) for y in range(1, 9) if (x, y) not in U8set]
    ok = len(others) == 20
    nt = 0
    for k in range(4, 10):
        for L0 in all_solutions[k][:20]:
            extra = frozenset(c for c in others if rng.random() < 0.5)
            L0x = L0 | extra
            ok &= direct_pred(L0x, D8, k, False) and not direct_pred(L0x, D8, k, True)
            ok &= bad3_pairs(L0x, D8) == bad3_pairs(L0, D8)
            nt += 1
    check('cells of [8]^2 outside U_8 are irrelevant: %d solutions plus random cells outside U_8 give the '
          'same direct answers and the same (3)-witness pairs' % nt, ok, t0)
    log('')

    # ---------------- Step 3 continued: negative controls for the gadget ----------------------------
    t0 = time.time()
    ctrl = [all_solutions[k][0] for k in range(4, 10)] + tests[:4]
    nd1, _, _ = gadget_test(ctrl, mutate='no_amo')
    nd2, _, _ = gadget_test(ctrl, mutate='no_alo')
    check('negative control: the gadget test detects mutated gadgets (AMO removed / ALO removed)',
          nd1 > 0 and nd2 > 0, t0, '%d resp. %d disagreements on %d column sets' % (nd1, nd2, len(ctrl)))
    log('')

    # ---------------- Step 3c: whole formulas, L0 completely fixed ------------------------------
    log('== Step 3 (continued): whole formulas vs direct computation ==')
    # families: full D_8 and random subfamilies
    fams = [('D_8', list(D8))]
    for i in range(14):
        size = rng.choice([2, 2, 3, 3, 4, 5, 6, 8, 10, 14])
        fams.append(('sub%d(|F|=%d)' % (i, size), sorted(rng.sample(D8, size))))
    sol_pool = [L0 for k in all_solutions for L0 in all_solutions[k][:50]]

    def random_L0_for(k, fam):
        mode = rng.random()
        if mode < 0.35 and sol_pool:                     # solution, perturbed
            L0 = set(rng.choice(sol_pool))
            for _ in range(rng.choice([0, 0, 1, 1, 2, 3])):
                c = rng.choice(U8)
                L0 ^= {c}
            return frozenset(L0)
        if mode < 0.7:                                   # per-word targeted weights
            cells = sorted(set().union(*[R8[u] for u in fam]))
            p = (k + 0.5) / 14.0
            return frozenset(c for c in cells if rng.random() < p) | frozenset(
                c for c in U8 if c not in cells and rng.random() < 0.5)
        return frozenset(c for c in U8 if rng.random() < rng.random())

    tot = {False: [0, 0, 0], True: [0, 0, 0]}   # [agree_sat, agree_unsat, disagree]
    t0 = time.time()
    for fname, fam in fams:
        for with3 in (False, True):
            for k in range(14):
                if fname == 'D_8':
                    cnf, ell = formulas[(k, with3)]
                else:
                    cnf, ell = build_formula(k, fam, with3)
                with Solver(name='glucose4', bootstrap_with=cnf.clauses) as s:
                    ntest = 25 if fname == 'D_8' else 30
                    for i in range(ntest):
                        L0 = random_L0_for(k, fam)
                        d = direct_pred(L0, fam, k, with3)
                        sres = s.solve(assumptions=fix_assumptions(ell, L0))
                        if sres:
                            ok_model = decode(s.get_model(), ell) == L0
                        else:
                            ok_model = True
                        if d == sres and ok_model:
                            tot[with3][0 if d else 1] += 1
                        else:
                            tot[with3][2] += 1
    for with3 in (False, True):
        a, b, c = tot[with3]
        check('%s with L0 fixed by assumptions (D_8 and 14 random subfamilies, all k): '
              'SAT == direct' % ('violates (2) and (3)' if with3 else 'violates (2)'),
              c == 0, t0, '%d agreements (%d SAT, %d UNSAT), %d disagreements' % (a + b, a, b, c))

    # ---------------- Step 3d: partially fixed L0, projected model counting ----------------------
    log('')
    t0 = time.time()
    tot = {False: [0, 0, 0, 0], True: [0, 0, 0, 0]}  # [inst agree SAT, inst agree UNSAT, disagree, total models]
    n_inst = 0
    for rep in range(400):
        with3 = rep % 2 == 1
        if rep < 80:
            fam = list(D8)
            k = rng.choice(range(4, 10))
            base = set(rng.choice(all_solutions[k])) if all_solutions.get(k) else set()
        else:
            size = rng.choice([2, 3, 3, 4, 4, 5, 6, 7])
            fam = sorted(rng.sample(D8, size))
            k = rng.randrange(14)
            cells = sorted(set().union(*[R8[u] for u in fam]))
            p = (k + 0.5) / 14.0
            base = set(c for c in cells if rng.random() < p)
        cells = sorted(set().union(*[R8[u] for u in fam]))
        nfree = rng.choice([6, 8, 10, 11]) if len(fam) < 20 else rng.choice([6, 8, 10])
        free = sorted(rng.sample(cells, min(nfree, len(cells))))
        if rep < 80 and rep % 4 == 3:            # perturb the fixed part of a solution
            fixed_cells = [c for c in U8 if c not in free]
            for c in rng.sample(fixed_cells, 1):
                base ^= {c}
        fixed = [c for c in U8 if c not in free]
        # direct: count completions
        direct_set = set()
        for mask in range(1 << len(free)):
            L0 = set(c for c in fixed if c in base)
            L0 |= {free[i] for i in range(len(free)) if (mask >> i) & 1}
            if direct_pred(L0, fam, k, with3):
                direct_set.add(frozenset(L0))
        # SAT: enumerate projections on the free cells
        if len(fam) == 20:
            cnf, ell = formulas[(k, with3)]
        else:
            cnf, ell = build_formula(k, fam, with3)
        sat_set = set()
        ok_dec = True
        with Solver(name='glucose4', bootstrap_with=cnf.clauses) as s:
            ass = [ell[c] if c in base else -ell[c] for c in fixed]
            while s.solve(assumptions=ass):
                L0 = decode(s.get_model(), ell)
                if L0 in sat_set:
                    ok_dec = False
                    break
                sat_set.add(L0)
                s.add_clause([-ell[c] if c in L0 else ell[c] for c in free])
        n_inst += 1
        if sat_set == direct_set and ok_dec:
            tot[with3][0 if direct_set else 1] += 1
            tot[with3][3] += len(direct_set)
        else:
            tot[with3][2] += 1
    for with3 in (False, True):
        a, b, c, m = tot[with3]
        check('%s, L0 partially fixed (6-11 free cells): set of solutions enumerated by SAT == '
              'set of completions found by direct enumeration' % ('violates (2) and (3)' if with3 else 'violates (2)'),
              c == 0, t0, '%d instances agree (%d with solutions, %d model in total; %d without), %d disagree'
              % (a + b, a, m, b, c))

    # ---------------- Step 3e: gadgets on column sets near the solutions --------------------------
    t0 = time.time()
    pool = [L0 for k in all_solutions for L0 in all_solutions[k][:8]]
    ndis, stats, _ = gadget_test(pool)
    check('gadgets alone on %d column sets from the solutions of PhiEq_k: SAT == direct basis test' % len(pool),
          ndis == 0, t0, 'r=8: %d bases/%d non-bases; r=16: %d bases/%d non-bases; %d disagreements'
          % (stats[8][1], stats[8][0], stats[16][1], stats[16][0], ndis))

    log('')
    log('== Summary ==')
    for k in range(14):
        r1 = results[(k, False)]
        r2 = results[(k, True)]
        log('k=%2d  PhiEq_k: %-5s (DRAT %s)   Phi_k: %-5s (DRAT %s)' % (
            k, 'SAT' if r1[0] else 'UNSAT', '-' if r1[2] is None else ('verified' if r1[2] else 'FAILED'),
            'SAT' if r2[0] else 'UNSAT', '-' if r2[2] is None else ('verified' if r2[2] else 'FAILED')))
    log('')
    log('total failures: %d; total time %.1f s' % (N_FAIL, time.time() - T_ALL))
    log('OVERALL: %s' % ('PASS' if N_FAIL == 0 else 'FAIL'))
    return 0 if N_FAIL == 0 else 1


if __name__ == '__main__':
    sys.exit(main())
