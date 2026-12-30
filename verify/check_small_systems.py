"""Checks of the small cases mentioned in the paper; including the length-six example used in Proposition 7.8.
  (1) the introduction: for n = 4, 6, 8, 10 the files data/small_systems/D<n>.json give (S)-systems on D_n
      (Definition 2.5): the words are exactly D_n, every potential lies in {-1, 0, 1}^{[n]^2}, and for every pair of
      distinct words v, w one of the directions is valid, that is, chi_{R_v} + p_v - p_w (or chi_{R_w} + p_w - p_v) is
      the characteristic vector of a basis of M_n; moreover, the archived systems for n = 4, 6, 8 are transitive while
      the archived system for n = 10 is not;
  (2) Section 2 worked example (n = 4): B^L_{xy} is a basis of M_4 and p_w = -chi_{R_w minus L} is transitive on D_4;
  (3) Corollary 7.6, the case n = 6: the six words in the order given there form an exchange chain for the selector L
      given there (Definition 2.6), and p_w = -chi_{R_w minus L} is an (S)-system on D_6, transitive for the displayed order.
Python standard library only.  Usage: python3 check_small_systems.py
"""
import itertools, json, os, sys
from graphs import balanced_words, piece, is_basis

ok_all = True


def report(label, ok, detail=''):
    global ok_all
    ok_all &= bool(ok)
    print('%-6s %s%s' % ('OK' if ok else 'FAIL', label, (': ' + detail) if detail else ''), flush=True)


def valid(n, Rv, pv, pw):
    """the direction v -> w of Definition 2.5: chi_{R_v} + p_v - p_w is the characteristic vector of a basis."""
    B = set()
    for c in itertools.product(range(1, n + 1), repeat=2):
        e = (c in Rv) + pv.get(c, 0) - pw.get(c, 0)
        if e not in (0, 1):
            return False
        if e == 1:
            B.add(c)
    return is_basis(B, n)


here = os.path.dirname(os.path.abspath(__file__))
for n in (4, 6, 8, 10):
    d = json.load(open(os.path.join(here, '..', 'data', 'small_systems', 'D%d.json' % n)))
    words = [e['word'] for e in d['potentials']]
    pot = {}
    entries_ok = d['n'] == n
    for e in d['potentials']:
        p = {}
        for c in e['plus']:
            p[tuple(c)] = p.get(tuple(c), 0) + 1
        for c in e['minus']:
            p[tuple(c)] = p.get(tuple(c), 0) - 1
        entries_ok &= all(1 <= x <= n and 1 <= y <= n for x, y in p) and all(v in (-1, 0, 1) for v in p.values())
        entries_ok &= len(e['plus']) == len({tuple(c) for c in e['plus']}) and len(e['minus']) == len({tuple(c) for c in e['minus']})
        entries_ok &= not ({tuple(c) for c in e['plus']} & {tuple(c) for c in e['minus']})
        pot[e['word']] = p
    R = {w: piece(w) for w in words}
    same = sorted(words) == sorted(balanced_words(n)) and len(set(words)) == len(words)
    pairs = covered = one = 0
    forced = {w: [] for w in words}
    indeg = {w: 0 for w in words}
    for v, w in itertools.combinations(words, 2):
        a, b = valid(n, R[v], pot[v], pot[w]), valid(n, R[w], pot[w], pot[v])
        pairs += 1
        covered += a or b
        one += a != b
        if a and not b:
            forced[v].append(w)
            indeg[w] += 1
        elif b and not a:
            forced[w].append(v)
            indeg[v] += 1
    report('(1) D_%d: the words are exactly D_%d (%d words), the potentials have entries in {-1, 0, 1}, and all %d pairs '
           'have a valid direction (%d of them only one)' % (n, n, len(words), pairs, one),
           same and entries_ok and covered == pairs, '%d of %d pairs covered' % (covered, pairs))
    ready = [w for w in words if indeg[w] == 0]
    topo = []
    while ready:
        u = ready.pop()
        topo.append(u)
        for nxt in forced[u]:
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                ready.append(nxt)
    if n <= 8:
        trans = len(topo) == len(words) and all(valid(n, R[x], pot[x], pot[y]) for x, y in itertools.combinations(topo, 2))
        report('(1) D_%d: the archived system is transitive' % n, trans)
    else:
        report('(1) D_%d: the archived system is not transitive (forced directions contain a cycle)' % n,
               len(topo) < len(words))

# negative control: with all potentials zero no pair of D_6 has a valid direction (a piece is not a basis)
W6 = balanced_words(6)
report('(1) control: with p = 0 no pair of D_6 has a valid direction',
       not any(valid(6, piece(v), {}, {}) or valid(6, piece(w), {}, {}) for v, w in itertools.combinations(W6, 2)))

# Section 2 worked example, n = 4
x4, y4 = '++--', '+-+-'
L4 = {(1, 3), (2, 1)}
Rx4, Ry4 = piece(x4), piece(y4)
B4 = (Rx4 & L4) | (Ry4 - L4)
pot4 = {w: {c: -1 for c in piece(w) - L4} for w in (x4, y4)}
report('(2) Section 2 example (n = 4): B^L_{xy} is a basis of M_4 and p_w = -chi_{R_w minus L} is transitive',
       sorted([x4, y4]) == sorted(balanced_words(4)) and is_basis(B4, 4) and valid(4, Rx4, pot4[x4], pot4[y4]))

# (3) Corollary 7.6, n = 6
order = ['++-+--', '+++---', '+-++--', '++--+-', '+-+-+-', '+--++-']
L = {(2, 1), (2, 4), (2, 5), (3, 1), (3, 5), (3, 6), (4, 1), (4, 3), (4, 5), (4, 6), (5, 4), (6, 5)}
R = {w: piece(w) for w in order}
block = all(is_basis((R[x] & L) | (R[y] - L), 6) for x, y in itertools.combinations(order, 2))
report('(3) Corollary 7.6: the six words are D_6, and B_{x_i x_j} is a basis of M_6 for all 15 pairs i < j',
       sorted(order) == sorted(balanced_words(6)) and block)
pot = {w: {c: -1 for c in R[w] - L} for w in order}
forward = all(valid(6, R[x], pot[x], pot[y]) for x, y in itertools.combinations(order, 2))
report('(3) p_w = -chi_{R_w minus L} is an (S)-system on D_6 with x_i -> x_j valid for all i < j', forward)

print('ALL CHECKS PASSED' if ok_all else 'SOME CHECK FAILED')
sys.exit(0 if ok_all else 1)
