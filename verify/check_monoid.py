"""Checks of the monoid of four-terminal states and of the monoid lemma (paper: Definitions 4.3 and 4.4,
Lemma 4.5, Proposition 4.6, Lemmas 4.7 and 4.9, Proposition 6.1 and Remark 6.2).  Exhaustive; nothing is searched.
Python standard library only.  Usage: python3 check_monoid.py
"""
import itertools, sys
import monoid as M
from monoid import BOT, STATES, ELEMENTS, S0, accepted, excess, name
from graphs import graph_state, has_assignment, balanced_words, piece, window_state

ok_all = True


def report(label, ok, detail=''):
    global ok_all
    ok_all &= bool(ok)
    print('%-6s %s%s' % ('OK' if ok else 'FAIL', label, (': ' + detail) if detail else ''))


T = M.Table()

# --- enumeration (Definition 4.3) ---------------------------------------------------------------------------
stirling = {}
for s in STATES:
    stirling[len(s)] = stirling.get(len(s), 0) + 1
report('|S| = 94 distinct states, |S_bot| = 95', len(set(STATES)) == 94 and len(set(ELEMENTS)) == 95)
report('states by number of blocks k: S(4,k) 2^k = 2, 28, 48, 16', [stirling[k] for k in (1, 2, 3, 4)] == [2, 28, 48, 16],
       str([stirling[k] for k in (1, 2, 3, 4)]))

# --- monoid structure (Proposition 4.6) ----------------------------------------------------------------------
report('the product maps S_bot x S_bot into S_bot', all(T(x, y) in set(ELEMENTS) for x in ELEMENTS for y in ELEMENTS))
report('s_0 = 14|23 is a two-sided identity on all 95 elements', all(T(S0, x) == x == T(x, S0) for x in ELEMENTS))
report('BOT is absorbing on all 95 elements', all(T(BOT, x) == BOT == T(x, BOT) for x in ELEMENTS))
assoc = all(T(T(x, y), z) == T(x, T(y, z)) for x in ELEMENTS for y in ELEMENTS for z in ELEMENTS)
report('associativity on all 95^3 = 857375 triples', assoc)
pieces_ok = all(window_state(piece(u), r) == S0 for r in (2, 4, 6, 8, 10) for u in balanced_words(r))
report('st(R_u) = s_0 for every u in D_r, r = 2, 4, 6, 8, 10', pieces_ok)

# --- excess (Lemma 4.9) and acceptance -------------------------------------------------------------------------
dist = {i: sum(1 for s in STATES if excess(s) == i) for i in range(-2, 3)}
acc = [s for s in STATES if accepted(s)]
report('excess distribution 2: 15, 1: 37, 0: 31, -1: 10, -2: 1', [dist[i] for i in (2, 1, 0, -1, -2)] == [15, 37, 31, 10, 1],
       str([dist[i] for i in (2, 1, 0, -1, -2)]))
report('-2 <= excess <= 2 for all states', all(-2 <= excess(s) <= 2 for s in STATES))
report('ten accepted states, all of excess 0 (21 states of excess 0 are not accepted)',
       len(acc) == 10 and all(excess(s) == 0 for s in acc), ', '.join(sorted(name(s) for s in acc)))
report('excess is additive when the product is not BOT', all(excess(T(x, y)) == excess(x) + excess(y)
                                                             for x in STATES for y in STATES if T(x, y) != BOT))


# --- independent graph model (Remark 6.2; Lemmas 4.5 and 4.7) -----------------------------------
def realize(s, tag):
    """a terminal graph with state s: a path through the terminals of each block, a triangle attached to one terminal of
    each block with gamma = 1, and an extra triangle without terminals."""
    term = [(tag, 't', k) for k in (1, 2, 3, 4)]
    nodes = list(term)
    edges = []
    for b, g in s:
        ts = [(tag, 't', k) for k in sorted(b)]
        edges += list(zip(ts, ts[1:]))
        if g:
            x, y = (tag, 'c', min(b), 1), (tag, 'c', min(b), 2)
            nodes += [x, y]
            edges += [(ts[0], x), (x, y), (y, ts[0])]
    extra = [(tag, 'u', i) for i in range(3)]
    nodes += extra
    edges += [(extra[0], extra[1]), (extra[1], extra[2]), (extra[2], extra[0])]
    return nodes, edges, term


def glue(G, H):
    """G o H: disjoint union with the bridges tau_3(G) - tau_2(H) and tau_1(H) - tau_4(G)."""
    (n1, e1, t1), (n2, e2, t2) = G, H
    return n1 + n2, e1 + e2 + [(t1[2], t2[1]), (t2[0], t1[3])], [t1[0], t1[1], t2[2], t2[3]]


real = {s: realize(s, 'L') for s in STATES}
realR = {s: realize(s, 'R') for s in STATES}
report('every state is the state of its realization', all(graph_state(*real[s]) == s for s in STATES))
glued = all(graph_state(*glue(real[s], realR[t])) == T(s, t) for s in STATES for t in STATES)
report('gluing: st(G o H) = st(G) . st(H) for all 94^2 pairs of realizations', glued)


def assign_ok(G):
    nodes, edges, term = G
    return has_assignment(nodes, edges, {term[1], term[2]})


report('acceptance = existence of an assignment (roots tau_2, tau_3), all 94 realizations',
       all(assign_ok(real[s]) == accepted(s) for s in STATES))
report('acceptance = existence of an assignment, all 94^2 glued pairs',
       all(assign_ok(glue(real[s], realR[t])) == accepted(T(s, t)) for s in STATES for t in STATES))


# --- the monoid lemma (Proposition 6.1) ---------------------------------------------------------------------------
def left_closure(gens):
    """products of nonempty words, built by multiplying on the left (x -> c . x); compare Table.closure (right)."""
    gens = list(gens)
    seen, frontier = set(gens), list(gens)
    while frontier:
        nxt = []
        for x in frontier:
            for c in gens:
                y = T(c, x)
                if y not in seen:
                    seen.add(y)
                    nxt.append(y)
        frontier = nxt
    return seen


K0, K1, K2 = M.pair_sets(T)
K = K0 | K1 | K2
report('|K_0| = 253, |K_1| = 303, |K_2| = 32, |K| = 586', (len(K0), len(K1), len(K2), len(K)) == (253, 303, 32, 586),
       str((len(K0), len(K1), len(K2), len(K))))
report('{BOT} belongs to K_0, K_1 and K_2', all(frozenset([BOT]) in X for X in (K0, K1, K2)))
S1 = [s for s in STATES if excess(s) == 1] + [BOT]
Sm1 = [s for s in STATES if excess(s) == -1] + [BOT]
ordered1 = [(a, b) for a in S1 for b in Sm1 if not accepted(T(a, b)) and not accepted(T(b, a))]
report('K_1: 418 ordered pairs of the stated excesses, 303 with neither product accepted, distinct as sets',
       len(S1) * len(Sm1) == 418 and len(ordered1) == 303 == len({frozenset(p) for p in ordered1}))
nil_right = all(not any(accepted(x) for x in T.closure(p)) for p in K)
nil_left = all(not any(accepted(x) for x in left_closure(p)) for p in K)
same = all(T.closure(p) == left_closure(p) for p in K)
report('Proposition 6.1: every member of K is a NIL set (closure under right multiplication)', nil_right)
report('the same with the closure under left multiplication, and the two closures agree', nil_left and same)

P1 = [s for s in STATES if excess(s) == 1]
M1 = [s for s in STATES if excess(s) == -1]
admits = [(a, b) for a in P1 for b in M1 if any(accepted(x) for x in T.closure((a, b)))]
direct = all(accepted(T(a, b)) or accepted(T(b, a)) for a, b in admits)
report('370 pairs of states of excess 1 and -1: %d admit an accepted nonempty word, and for each of them a.b or b.a is '
       'accepted' % len(admits), len(P1) * len(M1) == 370 and len(admits) == 115 and direct)

print('ALL CHECKS PASSED' if ok_all else 'SOME CHECK FAILED')
sys.exit(0 if ok_all else 1)
