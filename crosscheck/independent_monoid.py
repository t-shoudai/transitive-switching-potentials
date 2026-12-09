#!/usr/bin/env python3
"""Independent re-implementation of the finite computations of the paper
"Asymptotic Nonexistence of Transitive Switching Potentials: A Finite-Monoid Approach"
(its LaTeX source main.tex: the lists of states in Section 6.4, Remark 6.10 and Appendix C are parsed from it).

Written only from the definitions in the paper (Sections 2, 4, 5, 6, Appendices A and C);
no other code of the repository is read or imported.  Python 3, standard library only,
deterministic (fixed seeds; every random choice is made from sorted data).

Internally an element of S_bot is an integer index: 0 is bot, 1..94 are the states.
A state is stored as a tuple of (block, gamma) pairs, block a sorted tuple of terminal
positions, blocks sorted by least position.  It is printed as in the data file: blocks
separated by '|', a trailing '*' marks gamma = 1.

Usage:  python3 independent_monoid.py [PATH/TO/main.tex]        (prints one line per check)
"""

import json
import os
import random
import re
import sys
import time
from collections import Counter
from itertools import combinations, product

T_START = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
# the LaTeX source of the paper: the first argument, else paper/main.tex of this repository
PAPER = os.path.normpath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, '..', 'paper', 'main.tex'))
DATA = os.path.normpath(os.path.join(HERE, '..', 'data', 'nil_sets.json'))

N_PASS = 0
N_FAIL = 0


def check(name, ok, detail=''):
    global N_PASS, N_FAIL
    if ok:
        N_PASS += 1
    else:
        N_FAIL += 1
    print(('PASS  ' if ok else 'FAIL  ') + name + (': ' + detail if detail else ''))


def info(name, detail):
    print('INFO  ' + name + ': ' + detail)


def section(title):
    print()
    print('=== ' + title + ' ===')


# ---------------------------------------------------------------------------
# Part A.  The set S_bot (Definition 4.3) and the product (Definition 4.4)
# ---------------------------------------------------------------------------

def canon(blocks):
    """Canonical state from (positions, gamma) pairs; validates a partition of {1,2,3,4}."""
    bl = sorted((tuple(sorted(b)), int(g)) for b, g in blocks)
    pos = sorted(p for b, _ in bl for p in b)
    if pos != [1, 2, 3, 4] or any(g not in (0, 1) for _, g in bl) or any(len(b) == 0 for b, _ in bl):
        raise ValueError('not a state: %r' % (blocks,))
    return tuple(bl)


def set_partitions(elems):
    if not elems:
        yield []
        return
    first, rest = elems[0], elems[1:]
    for p in set_partitions(rest):
        yield [[first]] + p
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]


PARTITIONS = [tuple(sorted(tuple(sorted(b)) for b in p)) for p in set_partitions([1, 2, 3, 4])]
STATES = sorted({canon(zip(p, gam)) for p in PARTITIONS for gam in product((0, 1), repeat=len(p))})
BOT = 0
ELEMS = [None] + STATES           # index -> state (None for bot)
IDX = {s: i + 1 for i, s in enumerate(STATES)}
NE = len(ELEMS)                   # 95
ALL = list(range(NE))
SIDX = list(range(1, NE))         # the 94 states


def fmt(i):
    if i == BOT:
        return 'BOT'
    return '|'.join(''.join(map(str, b)) + ('*' if g else '') for b, g in ELEMS[i])


def blk(s, k):
    """(index of block, block, gamma) of position k in state tuple s."""
    for j, (b, g) in enumerate(s):
        if k in b:
            return j, b, g
    raise KeyError(k)


def e_of(b):
    return len({2, 3} & set(b))


def is_accepted(i):
    if i == BOT:
        return False
    return all(e_of(b) + g == 1 for b, g in ELEMS[i])


def excess(i):
    return sum(e_of(b) + g - 1 for b, g in ELEMS[i])


def odot_def(i, j):
    """The product of Definition 4.4, evaluated literally with the multigraph H."""
    if i == BOT or j == BOT:
        return BOT
    s, t = ELEMS[i], ELEMS[j]
    nl = len(s)
    nv = nl + len(t)
    parent = list(range(nv))

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    # vertex v < nl is block v of s, vertex nl+w is block w of t
    edges = [(blk(s, 3)[0], nl + blk(t, 2)[0]),     # block of 3 in pi -- block of 2 in pi'
             (blk(s, 4)[0], nl + blk(t, 1)[0])]     # block of 4 in pi -- block of 1 in pi'
    for x, y in edges:
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry
    nV, nE, gsum = Counter(), Counter(), Counter()
    for v in range(nv):
        r = find(v)
        nV[r] += 1
        gsum[r] += s[v][1] if v < nl else t[v - nl][1]
    for x, _ in edges:
        nE[find(x)] += 1
    outer_pos = {1: find(blk(s, 1)[0]), 2: find(blk(s, 2)[0]),
                 3: find(nl + blk(t, 3)[0]), 4: find(nl + blk(t, 4)[0])}
    outer = set(outer_pos.values())
    gY = {}
    for r in nV:
        g = gsum[r] + nE[r] - nV[r] + 1
        gY[r] = g
        if g >= 2:
            return BOT
        if r not in outer and g == 0:
            return BOT
    groups = {}
    for k in (1, 2, 3, 4):
        groups.setdefault(outer_pos[k], []).append(k)
    return IDX[canon((ks, gY[r]) for r, ks in groups.items())]


MUL = [[odot_def(i, j) for j in ALL] for i in ALL]
ACC = [is_accepted(i) for i in ALL]
S0 = IDX[canon([((1, 4), 0), ((2, 3), 0)])]


def mul_word(word):
    r = S0
    for x in word:
        r = MUL[r][x]
    return r


def generated(gens):
    """Subsemigroup generated by gens: closure under all binary products."""
    cur = set(gens)
    while True:
        new = {MUL[x][y] for x in cur for y in cur} - cur
        if not new:
            return cur
        cur |= new


def right_closure(gens):
    """Least set containing gens and closed under x -> x.g (g in gens), i.e. Pi of Prop. 6.1."""
    gens = sorted(set(gens))
    cur = set(gens)
    frontier = list(gens)
    while frontier:
        nxt = []
        for x in frontier:
            for g in gens:
                y = MUL[x][g]
                if y not in cur:
                    cur.add(y)
                    nxt.append(y)
        frontier = nxt
    return cur


def is_nil(gset):
    return not any(ACC[x] for x in generated(gset))


# ---------------------------------------------------------------------------
# Part B.  Graph model: terminal graphs, states of graphs, gluing, assignments
# ---------------------------------------------------------------------------

def graph_state(nv, edges, terms):
    """State of a terminal graph computed directly from Definition 4.3 (index into ELEMS)."""
    parent = list(range(nv))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for x, y in edges:
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry
    nV = Counter(find(v) for v in range(nv))
    nE = Counter(find(x) for x, _ in edges)
    tcomp = [find(t) for t in terms]
    tset = set(tcomp)
    for r in nV:
        rank = nE[r] - nV[r] + 1
        if rank >= 2:
            return BOT
        if rank == 0 and r not in tset:
            return BOT
    groups = {}
    for k, r in enumerate(tcomp):
        groups.setdefault(r, []).append(k + 1)
    return IDX[canon((ks, nE[r] - nV[r] + 1) for r, ks in groups.items())]


def has_assignment(nv, edges, roots):
    """Existence of a bijection edges -> non-root nodes with phi(e) an endpoint of e,
    computed by bipartite matching (augmenting paths), not by the component criterion."""
    roots = set(roots)
    if len(edges) != nv - len(roots):
        return False
    cand = []
    for x, y in edges:
        c = [z for z in (x, y) if z not in roots]
        if not c:
            return False
        cand.append(c)
    owner = {}

    def augment(ei, seen):
        for z in cand[ei]:
            if z in seen:
                continue
            seen.add(z)
            if z not in owner or augment(owner[z], seen):
                owner[z] = ei
                return True
        return False

    for ei in range(len(edges)):
        if not augment(ei, set()):
            return False
    return True


def glue(G, H):
    """G o H: disjoint union plus bridges tau3--tau2' and tau1'--tau4."""
    n1, E1, T1 = G
    n2, E2, T2 = H
    E = list(E1) + [(x + n1, y + n1) for x, y in E2] + [(T1[2], n1 + T2[1]), (n1 + T2[0], T1[3])]
    return n1 + n2, E, (T1[0], T1[1], n1 + T2[2], n1 + T2[3])


def roots_of(G):
    return (G[2][1], G[2][2])          # tau2, tau3


def realize_canonical(i):
    """Realization of the proof of Proposition 4.6: path through each block, triangle if gamma=1."""
    s = ELEMS[i]
    nv, edges = 4, []
    for b, g in s:
        for x, y in zip(b, b[1:]):
            edges.append((x - 1, y - 1))
        if g:
            t = b[0] - 1
            edges += [(t, nv), (nv, nv + 1), (nv + 1, t)]
            nv += 2
    return nv, edges, (0, 1, 2, 3)


def random_tree_edges(nodes, rng):
    order = list(nodes)
    rng.shuffle(order)
    return [(order[k], order[rng.randrange(k)]) for k in range(1, len(order))]


def realize_random(i, rng):
    """A different, randomized realization: random trees with extra nodes per block, one extra
    (possibly parallel) edge for gamma=1, sometimes an extra unicyclic terminal-free component,
    random relabelling of all nodes."""
    s = ELEMS[i]
    nv, edges, terms = 0, [], [None] * 4
    for b, g in s:
        comp = []
        for k in b:
            terms[k - 1] = nv
            comp.append(nv)
            nv += 1
        extra = rng.randint(0, 2)
        if g and len(comp) + extra < 2:
            extra = 1
        comp += list(range(nv, nv + extra))
        nv += extra
        edges += random_tree_edges(comp, rng)
        if g:
            x, y = rng.sample(comp, 2)
            edges.append((x, y))
    if rng.random() < 0.5:
        m = rng.randint(2, 4)
        comp = list(range(nv, nv + m))
        nv += m
        edges += random_tree_edges(comp, rng)
        x, y = rng.sample(comp, 2)
        edges.append((x, y))
    perm = list(range(nv))
    rng.shuffle(perm)
    edges = [(perm[x], perm[y]) if rng.random() < 0.5 else (perm[y], perm[x]) for x, y in edges]
    rng.shuffle(edges)
    return nv, edges, tuple(perm[t] for t in terms)


# ---------------------------------------------------------------------------
# Part C.  Words, paths, pieces (Section 2.1), window graphs, the matroid M_n
# ---------------------------------------------------------------------------

def words_D(n):
    out = []
    for bits in product('+-', repeat=n):
        w = ''.join(bits)
        if w[0] == '+' and w[-1] == '-' and w.count('+') == n // 2:
            out.append(w)
    return out


def path_of(w):
    plus = [k + 1 for k, c in enumerate(w) if c == '+']
    minus = [k + 1 for k, c in enumerate(w) if c == '-']
    assert len(plus) == len(minus)
    v = []
    for i, j in zip(plus, minus):
        v += [i, j]
    return v


def piece(w):
    v = path_of(w)
    R = set()
    for l in range(len(v) - 1):
        R.add((v[l], v[l + 1]))
        R.add((v[l + 1], v[l]))
    return frozenset(R)


def cell_graph(C, r):
    """(V_r, C) with a_x -> x-1, b_y -> r+y-1; terminals a_1, b_1, a_r, b_r."""
    edges = [(x - 1, r + y - 1) for x, y in sorted(C)]
    return 2 * r, edges, (0, r, r - 1, 2 * r - 1)


def st_cells(C, r=8):
    return graph_state(*cell_graph(C, r))


def is_basis(B, n):
    """Definition 2.4: (V_n, B) with roots {b_1, a_n} has an assignment."""
    nv, edges, _ = cell_graph(B, n)
    return has_assignment(nv, edges, (n, n - 1))    # b_1 = node n, a_n = node n-1


D8 = words_D(8)
R8 = {u: piece(u) for u in D8}
U8 = frozenset().union(*R8.values())
U8_LIST = sorted(U8)
CELLS8 = [(x, y) for x in range(1, 9) for y in range(1, 9)]


def C_uv(u, v, L0):
    return (R8[u] & L0) | (R8[v] - L0)


# ---------------------------------------------------------------------------
# Part D.  Parsing the paper (LaTeX) and the data file
# ---------------------------------------------------------------------------

def parse_tex_state(tok):
    tok = re.sub(r'\\\s', ' ', tok).strip().rstrip('.').strip()     # control space '\ ' (also before a newline)
    if tok == '\\bot':
        return BOT
    blocks = []
    for part in tok.split('|'):
        part = part.strip()
        m1 = re.fullmatch(r'\\ol\{(\d+)\}', part)
        m2 = re.fullmatch(r'\\ol\s*(\d)', part)
        if m1:
            digits, g = m1.group(1), 1
        elif m2:
            digits, g = m2.group(1), 1
        elif re.fullmatch(r'\d+', part):
            digits, g = part, 0
        else:
            raise ValueError('cannot parse %r' % tok)
        blocks.append(([int(c) for c in digits], g))
    return IDX[canon(blocks)]


def parse_tex_list(text):
    text = text.replace('\\\\', ' ')                       # line breaks of gather*
    text = re.sub(r'\\\s', ' ', text)                       # control spaces
    toks = [t for t in (x.strip() for x in text.split(',')) if t and t != '.']
    return [parse_tex_state(t) for t in toks]


def parse_data_state(tok):
    if tok == 'BOT':
        return BOT
    blocks = []
    for part in tok.split('|'):
        g = 1 if part.endswith('*') else 0
        blocks.append(([int(c) for c in part.rstrip('*')], g))
    return IDX[canon(blocks)]


with open(PAPER, encoding='utf-8') as fh:
    TEX = fh.read()
with open(DATA, encoding='utf-8') as fh:
    DATAJ = json.load(fh)


def tex_after(anchor, start_pat, end_pat):
    p = TEX.index(anchor)
    a = TEX.index(start_pat, p) + len(start_pat)
    b = TEX.index(end_pat, a)
    return TEX[a:b]


# ===========================================================================
#                                   CHECKS
# ===========================================================================

print('Independent cross-check of the finite computations of main.tex')
print('paper: ' + os.path.relpath(PAPER, HERE) + '   data: ' + os.path.relpath(DATA, HERE))

# ---------------------------------------------------------------------------
section('1. The monoid S_bot (Definitions 4.3, 4.4; Proposition 4.6; Lemma 4.9)')

stirling = Counter(len(p) for p in PARTITIONS)
check('Stirling numbers S(4,1..4) = 1,7,6,1', [stirling[k] for k in (1, 2, 3, 4)] == [1, 7, 6, 1],
      'found %s' % [stirling[k] for k in (1, 2, 3, 4)])
check('|S| = 94, |S_bot| = 95', len(STATES) == 94 and NE == 95, '|S| = %d, |S_bot| = %d' % (len(STATES), NE))
check('odot maps S_bot x S_bot into S_bot', all(0 <= MUL[i][j] < NE for i in ALL for j in ALL),
      '%d products evaluated' % (NE * NE))
check('s_0 = 14|23 is a two-sided identity', all(MUL[S0][x] == x and MUL[x][S0] == x for x in ALL),
      's_0 = %s' % fmt(S0))
others_id = [e for e in ALL if all(MUL[e][x] == x and MUL[x][e] == x for x in ALL)]
info('identities found', ', '.join(fmt(e) for e in others_id))
check('bot is absorbing', all(MUL[BOT][x] == BOT and MUL[x][BOT] == BOT for x in ALL))
assoc_bad = 0
for a in ALL:
    Ma = MUL[a]
    for b in ALL:
        ab = Ma[b]
        Mab = MUL[ab]
        Mb = MUL[b]
        for c in ALL:
            if Mab[c] != Ma[Mb[c]]:
                assoc_bad += 1
check('associativity on all 95^3 triples', assoc_bad == 0, '%d triples, %d failures' % (NE ** 3, assoc_bad))

exc_dist = Counter(excess(i) for i in SIDX)
acc_states = [i for i in SIDX if ACC[i]]
acc0 = sum(1 for i in SIDX if excess(i) == 0 and ACC[i])
check('excess distribution |S^2|,|S^1|,|S^0|,|S^-1|,|S^-2| = 15,37,31,10,1',
      [exc_dist[k] for k in (2, 1, 0, -1, -2)] == [15, 37, 31, 10, 1],
      'found %s' % [exc_dist[k] for k in (2, 1, 0, -1, -2)])
check('S^0 has 10 accepted and 21 non-accepted states', acc0 == 10 and exc_dist[0] - acc0 == 21,
      'accepted %d, non-accepted %d' % (acc0, exc_dist[0] - acc0))
check('exactly 10 accepted states in S_bot', len(acc_states) == 10 and not ACC[BOT],
      ', '.join(fmt(i) for i in acc_states))
check('Lemma 4.9(2): -2 <= omega(s) <= 2 for all s in S', all(-2 <= excess(i) <= 2 for i in SIDX),
      'range [%d, %d]' % (min(exc_dist), max(exc_dist)))
bad3 = [(a, b) for a in SIDX for b in SIDX if MUL[a][b] != BOT and excess(MUL[a][b]) != excess(a) + excess(b)]
nonbot = sum(1 for a in SIDX for b in SIDX if MUL[a][b] != BOT)
check('Lemma 4.9(3): omega(s.s\') = omega(s)+omega(s\') when s.s\' != bot', not bad3,
      '%d non-bot products, %d failures' % (nonbot, len(bad3)))
check('Lemma 4.9(4): accepted states have excess 0', all(excess(i) == 0 for i in acc_states))

# accepted list of Section 6.4 and s_0
tex_acc = parse_tex_list(tex_after('the ten accepted states are', '\\[', '\\]'))
check('Section 6.4: the listed ten accepted states are exactly the accepted states',
      len(tex_acc) == 10 and set(tex_acc) == set(acc_states), 'parsed %d from the paper' % len(tex_acc))

# ---------------------------------------------------------------------------
section('2. Graph model (gluing, Definition 4.3 on graphs, assignments; Lemmas 4.5, 4.7)')

rng_graph = random.Random(20261209)
REAL = {'canonical (proof of Prop. 4.6)': {i: realize_canonical(i) for i in SIDX},
        'randomized (trees, parallel edges, extra unicyclic component)': {i: realize_random(i, rng_graph) for i in SIDX}}
for rname, real in REAL.items():
    ok_state = all(graph_state(*real[i]) == i for i in SIDX)
    check('[%s] each of the 94 realizations has the intended state' % rname, ok_state)
    ok_acc = all(has_assignment(real[i][0], real[i][1], roots_of(real[i])) == ACC[i] for i in SIDX)
    check('[%s] acceptance = assignment (matching, roots tau2,tau3) for all 94 states' % rname, ok_acc)
    ok_exc = all(excess(i) == 2 + len(real[i][1]) - real[i][0] for i in SIDX)
    check('[%s] Lemma 4.9(1): omega(st G) = 2+|E|-|V| for all 94 realizations' % rname, ok_exc)
    bad_prod = bad_ass = n_acc = 0
    for a in SIDX:
        for b in SIDX:
            G = glue(real[a], real[b])
            st = graph_state(*G)
            if st != MUL[a][b]:
                bad_prod += 1
            asg = has_assignment(G[0], G[1], roots_of(G))
            n_acc += asg
            if asg != ACC[MUL[a][b]]:
                bad_ass += 1
    check('[%s] st(G o G\') = st(G) . st(G\') for all 94^2 pairs' % rname, bad_prod == 0,
          '%d mismatches' % bad_prod)
    check('[%s] assignment of glued graph <=> product accepted, all 94^2 pairs' % rname, bad_ass == 0,
          '%d mismatches; %d glued pairs have an assignment' % (bad_ass, n_acc))

# bot realized by graphs: a terminal-free tree component, or a component of cycle rank 2
bot_tree = (5, [(0, 3), (1, 2)], (0, 1, 2, 3))                       # node 4 isolated
bot_rank2 = (4, [(0, 3), (1, 2), (0, 3), (0, 3)], (0, 1, 2, 3))       # triple edge: rank 2
ok_bot = graph_state(*bot_tree) == BOT and graph_state(*bot_rank2) == BOT
real = REAL['canonical (proof of Prop. 4.6)']
for Gb in (bot_tree, bot_rank2):
    for a in SIDX:
        for G in (glue(Gb, real[a]), glue(real[a], Gb)):
            if graph_state(*G) != BOT or has_assignment(G[0], G[1], roots_of(G)):
                ok_bot = False
check('graph realizations of bot glued with all 94 states give bot and no assignment', ok_bot)

# pieces of D_8
check('|D_8| = 20', len(D8) == 20, '%d words' % len(D8))
check('|R_u| = 14 for all u in D_8, |U_8| = 44', all(len(R8[u]) == 14 for u in D8) and len(U8) == 44,
      '|U_8| = %d' % len(U8))
st_R = Counter(st_cells(R8[u]) for u in D8)
check('st(R_u) = s_0 for all 20 u in D_8', st_R == Counter({S0: 20}),
      ', '.join('%s x%d' % (fmt(k), v) for k, v in sorted(st_R.items())))
check('R_u is not a basis of M_8 (u in D_8)', not any(is_basis(R8[u], 8) for u in D8))

# ---------------------------------------------------------------------------
section('3. Proposition 6.1 (monoid lemma): K_0, K_1, K_2, K')

Sexc = {k: [i for i in SIDX if excess(i) == k] for k in range(-2, 3)}
Sb = {k: Sexc[k] + [BOT] for k in range(-2, 3)}
K0 = {frozenset((a, b)) for a in Sb[0] for b in Sb[0] if not ACC[a] and not ACC[b]}
K1_ordered = [(a, b) for a in Sb[1] for b in Sb[-1] if not ACC[MUL[a][b]] and not ACC[MUL[b][a]]]
K1 = {frozenset(p) for p in K1_ordered}
K2 = {frozenset((a, b)) for a in Sb[2] for b in Sb[-2]}
K = K0 | K1 | K2
KL = sorted(K, key=lambda m: sorted(m))
check('|K_0| = 253 = 22*23/2', len(K0) == 253, '|S^0_bot minus accepted| = %d, |K_0| = %d'
      % (sum(1 for a in Sb[0] if not ACC[a]), len(K0)))
check('|K_1| = 303 (of 38*11 = 418 ordered pairs), distinct pairs give distinct sets',
      len(K1) == 303 and len(K1_ordered) == 303 and len(Sb[1]) * len(Sb[-1]) == 418,
      '%d of %d ordered pairs qualify, %d distinct sets' % (len(K1_ordered), len(Sb[1]) * len(Sb[-1]), len(K1)))
check('|K_2| = 32 = 16*2', len(K2) == 32, '%d' % len(K2))
check('|K| = 586, {bot} in K_0, K_1, K_2', len(K) == 586 and all(frozenset([BOT]) in X for X in (K0, K1, K2)),
      '|K| = %d' % len(K))
bad_nil_pi = [m for m in KL if any(ACC[x] for x in right_closure(m))]
bad_nil_gen = [m for m in KL if not is_nil(m)]
check('every member of K is a NIL set (fixed point Pi(a,b) of Prop. 6.1)', not bad_nil_pi,
      '%d members checked, %d with an accepted product' % (len(KL), len(bad_nil_pi)))
check('every member of K is a NIL set (generated subsemigroup)', not bad_nil_gen,
      '%d failures' % len(bad_nil_gen))
check('both closure methods give the same set for all 586 members',
      all(right_closure(m) == generated(m) for m in KL))

pairs370 = [(a, b) for a in Sexc[1] for b in Sexc[-1]]
admit = [(a, b) for a, b in pairs370 if not is_nil((a, b))]
direct = [(a, b) for a, b in admit if ACC[MUL[a][b]] or ACC[MUL[b][a]]]
check('370 pairs (omega=1, omega=-1) in S; 115 admit an accepted nonempty word',
      len(pairs370) == 370 and len(admit) == 115, '%d pairs, %d admit an accepted word' % (len(pairs370), len(admit)))
check('for each of these 115, a.b or b.a is already accepted', len(direct) == len(admit),
      '%d of %d' % (len(direct), len(admit)))

# ---------------------------------------------------------------------------
section('4. Proposition 6.9 (four NIL sets)')


def in_G1(i):
    if i == BOT:
        return True
    s = ELEMS[i]
    _, b1, g1 = blk(s, 1)
    _, b2, g2 = blk(s, 2)
    return g2 == 1 or (b1 == (1,) and g1 == 0)


def in_G2(i):
    if i == BOT:
        return True
    s = ELEMS[i]
    _, b3, g3 = blk(s, 3)
    _, b4, g4 = blk(s, 4)
    return g3 == 1 or (b4 == (4,) and g4 == 0)


G1 = frozenset(i for i in ALL if in_G1(i))
G2 = frozenset(i for i in ALL if in_G2(i))

# data file
data_sets = {}
fmt_ok = True
for key in ('G1', 'G2', 'G3', 'G4'):
    toks = DATAJ[key]
    elems = [parse_data_state(t) for t in toks]
    if len(set(elems)) != len(elems):
        fmt_ok = False
    if any(fmt(e) != t for e, t in zip(elems, toks)):
        fmt_ok = False
    data_sets[key] = frozenset(elems)
check('data file: every entry parses, no duplicates, written in the notation of its description', fmt_ok)

# Appendix C of the paper
appC = TEX[TEX.index('\\section{The sets'):]
g3_excl_tex = parse_tex_list(tex_after('\\section{The sets', '\\begin{gather*}', '\\end{gather*}'))
p2 = appC.index('\\end{gather*}')
g4_tex = parse_tex_list(appC[appC.index('\\begin{gather*}', p2) + len('\\begin{gather*}'):
                             appC.index('\\end{gather*}', appC.index('\\begin{gather*}', p2))])
G3 = frozenset([BOT]) | (frozenset(SIDX) - frozenset(g3_excl_tex))
G4 = frozenset(g4_tex)
check('Appendix C: 23 distinct excluded states for G_3', len(g3_excl_tex) == 23 and len(set(g3_excl_tex)) == 23,
      'parsed %d (%d distinct)' % (len(g3_excl_tex), len(set(g3_excl_tex))))
check('Appendix C: the 23 excluded states include the ten accepted states', set(acc_states) <= set(g3_excl_tex))
check('Appendix C: G_4 lists 26 distinct elements', len(g4_tex) == 26 and len(set(g4_tex)) == 26,
      'parsed %d (%d distinct)' % (len(g4_tex), len(set(g4_tex))))
check('G_3 contains s_0 = 14|23', S0 in G3)

for name, mine, key in (('G_1 (rule of Sec. 6.4)', G1, 'G1'), ('G_2 (rule of Sec. 6.4)', G2, 'G2'),
                        ('G_3 (Appendix C)', G3, 'G3'), ('G_4 (Appendix C)', G4, 'G4')):
    d = data_sets[key]
    check('%s equals data file %s' % (name, key), mine == d,
          'only paper: %s; only data: %s' % (sorted(fmt(x) for x in mine - d) or '-', sorted(fmt(x) for x in d - mine) or '-'))
GS = {1: G1, 2: G2, 3: G3, 4: G4}
check('sizes |G_1|,|G_2|,|G_3|,|G_4| = 59,59,72,26', [len(GS[k]) for k in (1, 2, 3, 4)] == [59, 59, 72, 26],
      'found %s' % [len(GS[k]) for k in (1, 2, 3, 4)])

check('(1) G_1 . S_bot subset G_1 (right ideal)', all(MUL[x][y] in G1 for x in G1 for y in ALL),
      '%d products' % (len(G1) * NE))
check('(1) S_bot . G_2 subset G_2 (left ideal)', all(MUL[y][x] in G2 for x in G2 for y in ALL),
      '%d products' % (NE * len(G2)))
check('(1) G_3 . G_3 subset G_3', all(MUL[x][y] in G3 for x in G3 for y in G3), '%d products' % (len(G3) ** 2))
check('(1) G_4 . G_4 subset G_4', all(MUL[x][y] in G4 for x in G4 for y in G4), '%d products' % (len(G4) ** 2))
info('(1) extra: is G_1 also a left ideal / G_2 a right ideal?',
     'G_1 left ideal: %s, G_2 right ideal: %s' % (all(MUL[y][x] in G1 for x in G1 for y in ALL),
                                                  all(MUL[x][y] in G2 for x in G2 for y in ALL)))
check('(2) no G_k contains an accepted element', not any(ACC[x] for k in GS for x in GS[k]),
      'accepted elements per set: %s' % [sum(ACC[x] for x in GS[k]) for k in (1, 2, 3, 4)])
for k in (1, 2, 3, 4):
    gen = generated(GS[k])
    check('G_%d is a NIL set (generated subsemigroup has %d elements, equal to G_%d: %s, no accepted element)'
          % (k, len(gen), k, gen == GS[k]), not any(ACC[x] for x in gen))

in1 = [m for m in KL if m <= G1]
rest1 = [m for m in KL if not m <= G1]
in2 = [m for m in rest1 if m <= G2]
rest2 = [m for m in rest1 if not m <= G2]
in3 = [m for m in rest2 if m <= G3]
rest3 = [m for m in rest2 if not m <= G3]
in4 = [m for m in rest3 if m <= G4]
uncovered = [m for m in rest3 if not m <= G4]
rest2_in4 = sum(1 for m in rest2 if m <= G4)
check('(3) every member of K lies in some G_k', not uncovered, '%d uncovered' % len(uncovered))
check('(3) counts: 311 in G_1, further 184 in G_2, remaining 91, of which 78 in G_3 and the other 13 in G_4',
      (len(in1), len(in2), len(rest2), len(in3), len(in4)) == (311, 184, 91, 78, 13),
      'found %d, %d, %d, %d, %d (of the 91, %d lie in G_4 in total)'
      % (len(in1), len(in2), len(rest2), len(in3), len(in4), rest2_in4))
info('K_0/K_1/K_2 by first covering set',
     '; '.join('%s: %s' % (nm, [sum(1 for m in X if m <= G1),
                                 sum(1 for m in X if not m <= G1 and m <= G2),
                                 sum(1 for m in X if not m <= G1 and not m <= G2 and m <= G3),
                                 sum(1 for m in X if not m <= G1 and not m <= G2 and not m <= G3 and m <= G4)])
               for nm, X in (('K_0', K0), ('K_1', K1), ('K_2', K2))))
check('Prop. A.3 (App. A): S^2_bot and S^-2_bot lie in G_1, hence every member of K_2 lies in G_1',
      set(Sb[2]) | set(Sb[-2]) <= G1 and all(m <= G1 for m in K2))

# ---------------------------------------------------------------------------
section('5. Remark 6.10')

R1 = frozenset(x for x in ALL if not any(ACC[MUL[x][y]] for y in ALL))
L2 = frozenset(x for x in ALL if not any(ACC[MUL[y][x]] for y in ALL))
check('(1) G_1 = {x : no element of x.S_bot is accepted}', R1 == G1, '|set| = %d' % len(R1))
check('(1) G_2 = {x : no element of S_bot.x is accepted}', L2 == G2, '|set| = %d' % len(L2))
rem_txt = tex_after('contains the four', '\\[', '\\]')
members = []
for mt in re.findall(r'\\\{(.*?)\\\}', rem_txt, flags=re.S):
    members.append(frozenset(parse_tex_state(t) for t in mt.split(',') if t.strip()))
check('(3) four members parsed from the paper, all in K', len(members) == 4 and all(m in K for m in members),
      '; '.join('{%s}' % ', '.join(fmt(x) for x in sorted(m)) for m in members))
which = []
for m in members:
    which.append('K_%s' % ''.join(str(i) for i, X in enumerate((K0, K1, K2)) if m in X))
info('(3) the four members belong to', ', '.join(which))
union_res = []
for i, j in combinations(range(len(members)), 2):
    union_res.append(((i + 1, j + 1), not is_nil(members[i] | members[j])))
check('(3) the union of any two of the four members is not a NIL set', all(r for _, r in union_res),
      ', '.join('%d+%d: %s' % (p[0], p[1], 'not NIL' if r else 'NIL') for p, r in union_res))
info('(3) cover sets of the four members', ', '.join(
    str([k for k in (1, 2, 3, 4) if m <= GS[k]]) for m in members))

# ---------------------------------------------------------------------------
section('6. Random sanity checks against the matroid (Prop. 4.8, Lemma 5.2, Lemma 6.7)')

rng = random.Random(8)
WORD_CELLS = {c: [k for k, u in enumerate(D8) if c in R8[u]] for c in U8_LIST}


def sigma_of(L0):
    return [len(R8[u] & L0) for u in D8]


def random_L0(rng):
    p = rng.choice([0.03, 0.1, 0.2, 0.35, 0.5, 0.65, 0.8, 0.9, 0.97])
    return frozenset(c for c in CELLS8 if rng.random() < p)


def balanced_L0(rng):
    """Local search for a column set of weight width <= 1 (the cases (2), (3) of Prop. 6.3)."""
    p = rng.uniform(0.2, 0.8)
    L = {c for c in U8_LIST if rng.random() < p}
    sig = sigma_of(frozenset(L))

    def obj(sg):
        m = sorted(sg)[len(sg) // 2]
        return (max(sg) - min(sg), sum((x - m) ** 2 for x in sg))

    cur = obj(sig)
    for _ in range(4000):
        if cur[0] <= 1:
            break
        c = rng.choice(U8_LIST)
        d = -1 if c in L else 1
        for k in WORD_CELLS[c]:
            sig[k] += d
        new = obj(sig)
        if new <= cur:
            cur = new
            if d == 1:
                L.add(c)
            else:
                L.discard(c)
        else:
            for k in WORD_CELLS[c]:
                sig[k] -= d
    L |= {c for c in CELLS8 if c not in U8 and rng.random() < 0.5}   # cells outside U_8 are irrelevant
    return frozenset(L)


def pair_states(L0):
    return {(u, v): st_cells(C_uv(u, v, L0)) for u in D8 for v in D8 if u != v}


# --- Lemma 6.7 sample (and Prop. 6.3 sample, and omega(st C_uv) = sigma(u)-sigma(v)) ---
POOL = []
n_rand, n_bal = 400, 150
for t in range(n_rand + n_bal):
    L0 = random_L0(rng) if t < n_rand else balanced_L0(rng)
    POOL.append((L0, pair_states(L0)))
lemma67_fail = 0
omega_fail = 0
case_kind = Counter()
kind_hist = Counter()
spread_hist = Counter()
prop63 = Counter()
prop63_fail = 0
m16_vs_monoid_bad = 0
m8_vs_monoid_bad = 0
for L0, ST in POOL:
    sig = dict(zip(D8, sigma_of(L0)))
    spread = max(sig.values()) - min(sig.values())
    spread_hist[min(spread, 3)] += 1
    for (u, v), s in ST.items():
        if s != BOT and excess(s) != sig[u] - sig[v]:
            omega_fail += 1
    kinds = set()
    for u, v in combinations(D8, 2):
        m = frozenset((ST[u, v], ST[v, u]))
        if m in K:
            if m == frozenset([BOT]):
                kinds.add('{bot}')
            else:
                kinds.add('K_' + ''.join(str(i) for i, X in enumerate((K0, K1, K2)) if m in X))
    if not kinds:
        lemma67_fail += 1
    for kd in kinds:
        kind_hist[kd] += 1
    if kinds == {'{bot}'}:
        kind_hist['only {bot}'] += 1
    case_kind['spread>=2' if spread >= 2 else 'spread<=1'] += 1
    if spread <= 1:
        # Proposition 6.3 checked directly in M_8 and M_16 (matching), plus Prop. 4.8 for these exchanges
        L16 = L0 | frozenset((x + 8, y + 8) for x, y in L0)
        c2 = c3 = False
        for u, v in combinations(D8, 2):
            if sig[u] == sig[v]:
                b1 = is_basis(C_uv(u, v, L0), 8)
                b2 = is_basis(C_uv(v, u, L0), 8)
                if b1 != ACC[ST[u, v]] or b2 != ACC[ST[v, u]]:
                    m8_vs_monoid_bad += 1
                if not b1 and not b2:
                    c2 = True
            elif abs(sig[u] - sig[v]) == 1:
                Ruv, Rvu = piece(u + v), piece(v + u)
                b1 = is_basis((Ruv & L16) | (Rvu - L16), 16)
                b2 = is_basis((Rvu & L16) | (Ruv - L16), 16)
                if b1 != ACC[MUL[ST[u, v]][ST[v, u]]] or b2 != ACC[MUL[ST[v, u]][ST[u, v]]]:
                    m16_vs_monoid_bad += 1
                if not b1 and not b2:
                    c3 = True
        prop63['(2) holds'] += c2
        prop63['(3) holds'] += c3
        prop63['(3) needed, i.e. (2) fails'] += (not c2)
        if not (c2 or c3):
            prop63_fail += 1
check('Lemma 6.7 sample: every sampled L_0 has u != v with {st(C_uv), st(C_vu)} in K', lemma67_fail == 0,
      '%d column sets (%d random density, %d local-search with weight width <= 1), %d failures; '
      'weight width 0/1/2/>=3: %s' % (len(POOL), n_rand, n_bal, lemma67_fail,
                                      [spread_hist[k] for k in (0, 1, 2, 3)]))
check('proof of Lemma 6.7: omega(st C_uv) = sigma(u) - sigma(v) whenever st(C_uv) != bot', omega_fail == 0,
      '%d ordered pairs, %d failures' % (380 * len(POOL), omega_fail))
check('Prop. 6.3 sample (direct matching in M_8, M_16) on the column sets of width <= 1', prop63_fail == 0,
      '%d such sets; %s' % (case_kind['spread<=1'], dict(sorted(prop63.items()))))
info('Lemma 6.7 sample: number of column sets having a pair of each kind', ', '.join(
    '%s: %d' % (kd, kind_hist[kd]) for kd in ('K_0', 'K_1', 'K_2', '{bot}', 'only {bot}')))
check('basis tests in M_8 / M_16 on those sets agree with the monoid (Lemma 4.7, Prop. 4.8)',
      m8_vs_monoid_bad == 0 and m16_vs_monoid_bad == 0,
      'mismatches M_8: %d, M_16: %d' % (m8_vs_monoid_bad, m16_vs_monoid_bad))


# --- Proposition 4.8 in P_{8,q} (and, extra, in P^{(t)}_{8,q}) ---
def window_offsets(t, q):
    return [2 * t + 8 * j for j in range(q)]


def full_word(t, ws):
    return '+-' * t + ''.join(ws)


def local_L(L, s):
    return frozenset((a - s, b - s) for a, b in L if s < a <= s + 8 and s < b <= s + 8)


def prop48_trial(rng, q, t):
    n = 8 * q + 2 * t
    xs = [rng.choice(D8) for _ in range(q)]
    ys = [xj if rng.random() < 0.5 else rng.choice(D8) for xj in xs]
    p = rng.choice([0.1, 0.3, 0.5, 0.7, 0.9])
    L = frozenset((a, b) for a in range(1, n + 1) for b in range(1, n + 1) if rng.random() < p)
    Rx, Ry = piece(full_word(t, xs)), piece(full_word(t, ys))
    B = (Rx & L) | (Ry - L)
    direct = is_basis(B, n)
    prod = S0
    for j, s in enumerate(window_offsets(t, q)):
        Lj = local_L(L, s)
        Cj = (R8[xs[j]] & Lj) | (R8[ys[j]] - Lj)
        prod = MUL[prod][st_cells(Cj)]
    return direct, ACC[prod]


for label, tchoices, rounds, trials in (('P_{8,q}', [0], 8, 250), ('extra: P^(t)_{8,q}, t in {1,2,3}', [1, 2, 3], 4, 150)):
    agree = disagree = nbasis = 0
    qs = []
    for _ in range(rounds):
        q = rng.choice([2, 3])
        qs.append(q)
        for _ in range(trials):
            t = rng.choice(tchoices)
            d, m = prop48_trial(rng, q, t)
            nbasis += d
            if d == m:
                agree += 1
            else:
                disagree += 1
    check('Prop. 4.8 in %s: basis of M_n (matching) <=> product of window states accepted' % label,
          disagree == 0 and nbasis > 0,
          'q per round %s; %d trials, %d bases, %d disagreements' % (qs, agree + disagree, nbasis, disagree))


# --- Lemma 5.2 (one point per cube) ---
def pick_window(rng, Gk):
    """A column set from the pool and a pair whose two states lie in G_k; prefer non-bot states."""
    best = None
    for _ in range(60):
        L0, ST = POOL[rng.randrange(len(POOL))]
        cands = {0: [], 1: [], 2: []}
        for u, v in combinations(D8, 2):
            a, b = ST[u, v], ST[v, u]
            if a in Gk and b in Gk:
                cands[(a != BOT) + (b != BOT)].append((u, v))
        for tier in (2, 1, 0):
            if cands[tier]:
                if best is None or tier > best[0]:
                    best = (tier, L0, rng.choice(cands[tier]))
                break
        if best is not None and best[0] == 2:
            break
    return best


cube_fail = 0
cube_count = 0
pair_count = 0
tiers = Counter()
monoid_cube_fail = 0
for k in (1, 2, 3, 4):
    for _ in range(12):
        q = rng.choice([2, 3])
        t = rng.choice([0, 1, 2, 3])
        n = 8 * q + 2 * t
        offs = window_offsets(t, q)
        Ssel = [j for j in range(q) if rng.random() < 0.75] or [rng.randrange(q)]
        Ls, pairs, fixed = [], {}, {}
        for j in range(q):
            if j in Ssel:
                tier, L0, (u, v) = pick_window(rng, GS[k])
                tiers[tier] += 1
                pairs[j] = (u, v)
            else:
                L0 = POOL[rng.randrange(len(POOL))][0]
                fixed[j] = rng.choice(D8)
            Ls.append(L0)
        L = set()
        for j, s in enumerate(offs):
            L |= {(a + s, b + s) for a, b in Ls[j]}
        win_cells = {(a + s, b + s) for s in offs for a in range(1, 9) for b in range(1, 9)}
        L |= {(a, b) for a in range(1, n + 1) for b in range(1, n + 1)
              if (a, b) not in win_cells and rng.random() < 0.5}
        L = frozenset(L)
        points = []
        for choice in product((0, 1), repeat=len(Ssel)):
            ws = []
            for j in range(q):
                ws.append(pairs[j][choice[Ssel.index(j)]] if j in Ssel else fixed[j])
            points.append(ws)
        cube_count += 1
        for xs in points:
            for ys in points:
                if xs == ys:
                    continue
                pair_count += 1
                B = (piece(full_word(t, xs)) & L) | (piece(full_word(t, ys)) - L)
                if is_basis(B, n):
                    cube_fail += 1
                prod = S0
                for j, s in enumerate(offs):
                    Lj = local_L(L, s)
                    prod = MUL[prod][st_cells((R8[xs[j]] & Lj) | (R8[ys[j]] - Lj))]
                if ACC[prod]:
                    monoid_cube_fail += 1
check('Lemma 5.2 sample: no two distinct cube points have a basis in either direction',
      cube_fail == 0 and monoid_cube_fail == 0,
      '%d cubes (12 per G_k, q in {2,3}, prefix (+-)^t, t in 0..3), %d ordered pairs tested by matching, '
      '%d bases found; cube windows with 2/1/0 non-bot states: %d/%d/%d'
      % (cube_count, pair_count, cube_fail, tiers[2], tiers[1], tiers[0]))

# ---------------------------------------------------------------------------
section('Summary')
print('%d checks passed, %d failed' % (N_PASS, N_FAIL))
sys.stderr.write('elapsed %.1f s\n' % (time.time() - T_START))
