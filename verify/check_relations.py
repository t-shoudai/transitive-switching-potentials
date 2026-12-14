"""Exhaustive checks of Lemma 4.11, Proposition 5.5 and Appendix A."""
from itertools import product, combinations_with_replacement
import monoid as m
from relations import ALPHA, BETA, EMPTY, FULL, CUTS, relation, preserves

if not __debug__:
    raise RuntimeError("Enable Python assertions")

T = m.Table()
R = {s: relation(s) for s in m.ELEMENTS}
assert R[m.S0] == {(i, i) for i in range(4)}
assert R[m.BOT] == set()
assert len(set(R.values())) == 53
for s in R:
    assert m.accepted(s) == ((ALPHA, BETA) in R[s])
    for x, y in R[s]:
        assert y.bit_count() - x.bit_count() == m.excess(s)
    for t in R:
        assert R[T(s, t)] == {(a, d) for a, b in R[s] for c, d in R[t] if b == c}
print("Lemma 4.11:", len(R)**2, "products,", len(set(R.values())), "distinct relations")

K0, K1, K2 = m.pair_sets(T)
K = K0 | K1 | K2
H = [{s for s in R if preserves(R[s], cut)} for cut in CUTS]
assert [len(h) for h in H] == [66, 45, 77, 66]
assert sum(p <= H[0] for p in K) == 444
for cut, h in zip(CUTS, H):
    assert m.S0 in h and not any(map(m.accepted, h))
    assert all(T(s, t) in h for s, t in product(h, repeat=2))
    print("Boundary set", sorted(cut), "size of H_U", len(h), "members of K covered", sum(p <= h for p in K))
assert all(any(p <= h for h in H) for p in K)
for s, t in combinations_with_replacement(R, 2):
    assert T.is_nil([s, t]) == any({s, t} <= h for h in H)
print("All 586 members of K covered. Classification of all 4560 state pairs agrees with closure.")

a, b, z, f = ALPHA, BETA, EMPTY, FULL
rows = [("1|2|3|4*", "124*|3", {(f, b), (z, b)}),
        ("14|2|3", "BOT", {(a, z), (f, b)}),
        ("BOT", "14*|23", {(a, f), (z, b)}),
        ("1*|2|3|4", "134*|2", {(a, z), (a, f)})]
for i, (x, y, expected) in enumerate(rows):
    p = frozenset([m.parse(x), m.parse(y)])
    assert p in K1 and set().union(*(R[s] for s in p)) == expected
    assert [j for j, h in enumerate(H) if p <= h] == [i]
print("Appendix A: each of the four rows belongs to K_1 and forces a different boundary set.")
