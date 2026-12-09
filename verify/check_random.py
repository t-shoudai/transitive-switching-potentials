"""Seeded random tests that compare the monoid with direct basis tests in M_n (paper: Proposition 4.8, Lemma 5.2,
Proposition 5.4, Lemma 6.7).  These are tests on samples, not proofs; the proofs in the paper do not depend on them.
  (1) Proposition 4.8 (product formula): in random window configurations with fixed segments, for random x, y and L,
      (R_x & L) + (R_y - L) is a basis of M_n iff the product of the window states is accepted;
  (2) Lemma 5.2 with mixed windows: in P_{8,q} (q = 2, 3) every window gets its own random local column set and its own
      pair (u_j, v_j) whose two states lie in one common set G_k of data/nil_sets.json; no two distinct points of the cube
      have a basis in either direction (cells between windows random);
  (3) control for (2): with pairs taken from three different sets G_k (and in no other one), bases do appear, so the
      common set is needed and (2) is not vacuous;
  (4) Lemma 6.7 on a sample: every sampled L_0 has u != v whose pair of states lies in K and in one of G_1..G_4.
Python standard library only.  Usage: python3 check_random.py
"""
import itertools, json, os, random, sys
import monoid as M
from monoid import accepted, parse
from graphs import balanced_words, piece, is_basis, window_state

ok_all = True


def report(label, ok, detail=''):
    global ok_all
    ok_all &= bool(ok)
    print('%-6s %s%s' % ('OK' if ok else 'FAIL', label, (': ' + detail) if detail else ''), flush=True)


T = M.Table()
D8 = balanced_words(8)
R8 = {u: piece(u) for u in D8}
U8 = sorted(set().union(*R8.values()))
here = os.path.dirname(os.path.abspath(__file__))
G = [{parse(x) for x in json.load(open(os.path.join(here, '..', 'data', 'nil_sets.json')))[k]} for k in ('G1', 'G2', 'G3', 'G4')]
K0, K1, K2 = M.pair_sets(T)
K = K0 | K1 | K2


def product(states):
    out = M.S0
    for s in states:
        out = T(out, s)
    return out


def random_balanced(rng, m):
    """a random nonempty balanced word of length m (any first letter)."""
    while True:
        w = ''.join(rng.choice('+-') for _ in range(m))
        if w.count('+') == w.count('-'):
            return w


# (1) the product formula
rng = random.Random(11)
agree = total = bases = nmax = 0
while total < 3000:
    q = rng.choice((1, 2, 3))
    segs = []                                     # ('W', None) for a window, ('F', word) for a fixed segment
    for j in range(q):
        if rng.random() < 0.6:
            segs.append(('F', random_balanced(rng, rng.choice((2, 4, 6)))))
        segs.append(('W', None))
    if rng.random() < 0.6:
        segs.append(('F', random_balanced(rng, rng.choice((2, 4)))))
    xw = [rng.choice(D8) for _ in range(q)]
    yw = [rng.choice(D8) if rng.random() < 0.5 else xw[j] for j in range(q)]

    def assemble(ws):
        it = iter(ws)
        return ''.join(next(it) if kind == 'W' else word for kind, word in segs)
    x, y = assemble(xw), assemble(yw)
    if not (x[0] == '+' and x[-1] == '-'):
        continue                                  # x and y must lie in D_n (they share the first and last letters)
    n = len(x)
    offsets, pos = [], 0
    for kind, word in segs:
        if kind == 'W':
            offsets.append(pos)
            pos += 8
        else:
            pos += len(word)
    cells = sorted(piece(x) | piece(y))
    dens = rng.choice((0.2, 0.5, 0.8))
    L = {c for c in cells if rng.random() < dens} | {(a, b) for a in range(1, n + 1) for b in range(1, n + 1)
                                                     if rng.random() < 0.05}
    B = (piece(x) & L) | (piece(y) - L)
    states = []
    for j, s in enumerate(offsets):
        Lj = {(a, b) for a in range(1, 9) for b in range(1, 9) if (a + s, b + s) in L}
        states.append(window_state((R8[xw[j]] & Lj) | (R8[yw[j]] - Lj), 8))
    direct, via = is_basis(B, n), accepted(product(states))
    agree += direct == via
    total += 1
    bases += direct
    nmax = max(nmax, n)
report('(1) product formula: %d random exchanges in window configurations with fixed segments (n up to %d): agree %d, '
       'bases %d' % (total, nmax, agree, bases), agree == total and bases > 0)


def states_of(L0):
    return {(u, v): window_state((R8[u] & L0) | (R8[v] - L0), 8) for u in D8 for v in D8 if u != v}


def cube_test(rng, q, group_of_window, exclusive=False):
    """windows with own L_0 and own pair whose states lie in G[group]; returns (pairs tested, pairs with a basis)."""
    n = 8 * q
    L, pairs = set(), []
    for w in range(q):
        k = group_of_window[w]
        for _ in range(300):
            L0 = {c for c in U8 if rng.random() < rng.choice([0.2, 0.35, 0.5, 0.65, 0.8])}
            st = states_of(L0)
            cand = [(u, v) for u, v in itertools.combinations(D8, 2)
                    if frozenset((st[(u, v)], st[(v, u)])) in K and {st[(u, v)], st[(v, u)]} <= G[k]
                    and not (exclusive and any({st[(u, v)], st[(v, u)]} <= G[h] for h in range(4) if h != k))]
            if cand:
                break
        else:
            return None
        pairs.append(rng.choice(cand))
        L |= {(a + 8 * w, b + 8 * w) for a, b in L0}
    L |= {(a, b) for a in range(1, n + 1) for b in range(1, n + 1) if (a - 1) // 8 != (b - 1) // 8 and rng.random() < 0.5}
    points = [''.join(choice) for choice in itertools.product(*pairs)]
    tested = with_basis = 0
    for X, Y in itertools.combinations(points, 2):
        RX, RY = piece(X), piece(Y)
        tested += 1
        with_basis += is_basis((RX & L) | (RY - L), n) or is_basis((RY & L) | (RX - L), n)
    return tested, with_basis


# (2) mixed cubes inside one NIL set
rng = random.Random(47)
cubes = tested = with_basis = 0
for it in range(40):
    q = rng.choice((2, 3))
    k = rng.randrange(4)
    res = cube_test(rng, q, [k] * q)
    if res:
        cubes += 1
        tested += res[0]
        with_basis += res[1]
report('(2) mixed cubes in P_{8,q} (q = 2, 3), pairs from one common G_k: %d cubes, %d pairs of distinct points, %d with '
       'a basis in either direction' % (cubes, tested, with_basis), cubes >= 30 and with_basis == 0)

# (3) control
rng = random.Random(5)
cubes = tested = with_basis = 0
for it in range(40):
    res = cube_test(rng, 3, rng.sample(range(4), 3), exclusive=True)
    if res:
        cubes += 1
        tested += res[0]
        with_basis += res[1]
report('(3) control: three windows with pairs from three different sets G_k: %d cubes, %d pairs, %d with a basis'
       % (cubes, tested, with_basis), with_basis > 0)

# (4) Lemma 6.7 on a sample
rng = random.Random(31)
good = 0
for it in range(300):
    L0 = {c for c in U8 if rng.random() < rng.choice([0.2, 0.35, 0.5, 0.65, 0.8])}
    st = states_of(L0)
    good += any(frozenset((st[(u, v)], st[(v, u)])) in K and any({st[(u, v)], st[(v, u)]} <= g for g in G)
                for u, v in itertools.combinations(D8, 2))
report('(4) sample of 300 random L_0: %d have a pair u != v whose states form a member of K lying in some G_k' % good,
       good == 300)

print('ALL CHECKS PASSED' if ok_all else 'SOME CHECK FAILED')
sys.exit(0 if ok_all else 1)
