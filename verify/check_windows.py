"""Seeded tests of the product, a common H, longer windows and two-ended marking."""
from itertools import combinations, product
from math import comb
from random import Random

import monoid
from graphs import balanced_words, piece, is_basis, window_state
from relations import in_H

if not __debug__:
    raise RuntimeError("Enable Python assertions")

rng = Random(1528)
words = balanced_words(8)
pieces = {w: piece(w) for w in words}
cells = sorted(set().union(*pieces.values()))
table = monoid.Table()


def selector(pool):
    return {c for c in sorted(pool) if rng.getrandbits(1)}


def random_segment():
    letters = list("+-" * rng.randint(1, 3))
    rng.shuffle(letters)
    return "".join(letters)


def test_product():
    # Balanced gaps may start with a minus or end with a plus.
    x = y = rng.choice(["", "+-", "++--"])
    windows = []
    for j in range(rng.randint(1, 3)):
        if j and rng.getrandbits(1):
            gap = random_segment()
            x += gap
            y += gap
        u = rng.choice(words)
        v = rng.choice(words) if rng.getrandbits(1) else u
        windows.append((len(x), u, v))
        x += u
        y += v
    suffix = rng.choice(["", "+-", "-++-", "++--"])
    x += suffix
    y += suffix
    A, B = piece(x), piece(y)
    L = selector(A | B)
    s = monoid.ID
    for offset, u, v in windows:
        local = {(i-offset, j-offset) for i, j in L}
        C = (pieces[u] & local) | (pieces[v] - local)
        s = table(s, window_state(C, 8))
    direct = is_basis((A & L) | (B - L), len(x))
    assert direct == monoid.accepted(s)
    return direct


def test_cube(q):
    pairs = []
    L = set()
    for j in range(q):
        local = selector(cells)
        L.update((i+8*j, h+8*j) for i, h in local)
        order = words.copy()
        rng.shuffle(order)
        for x, y in combinations(order, 2):
            A = (pieces[x] & local) | (pieces[y] - local)
            B = (pieces[y] & local) | (pieces[x] - local)
            if in_H(window_state(A, 8)) and in_H(window_state(B, 8)):
                pairs.append((x, y))
                break
        else:
            raise AssertionError("No pair for a sampled selector")
    nodes = [piece("".join(choices)) for choices in product(*pairs)]
    for A, B in combinations(nodes, 2):
        assert not is_basis((A & L) | (B - L), 8*q)
        assert not is_basis((B & L) | (A - L), 8*q)


def test_extension(m):
    x, y = rng.sample(balanced_words(m), 2)
    A, B = piece(x + "+-"), piece(y + "+-")
    L = selector(A | B)
    for u, v in ((x, y), (y, x)):
        small = (piece(u) & L) | (piece(v) - L)
        large = (piece(u + "+-") & L) | (piece(v + "+-") - L)
        assert window_state(small, m) == window_state(large, m+2)


def mark(s):
    marks = []
    height = t = 0
    while t+8 <= len(s):
        step = 8 if height == 0 else 1
        sub = s[t:t+step]
        if sub in pieces:
            marks.append(t)
        height += 2*sub.count("+") - step
        t += step
    return marks


def both(s):
    m = len(s)//4
    right = s[-m:][::-1].translate(str.maketrans("+-", "-+"))
    return mark(s[:m]) + sorted(len(s)-t-8 for t in mark(right))


def test_ends():
    n = 2*rng.randint(16, 95)
    middle = list("+-" * (n//2-1))
    rng.shuffle(middle)
    s = "+" + "".join(middle) + "-"
    starts = both(s)
    for i in starts:
        assert s[:i].count("+") * 2 == i and s[i:i+8] in pieces
        s = s[:i] + rng.choice(words) + s[i+8:]
    assert both(s) == starts
    return bool(starts and starts[0] < n//4 and starts[-1] >= n-n//4)


bases = sum(test_product() for _ in range(3000))
assert 0 < bases < 3000
print("Product formula: 3000 exchanges agree with direct basis tests,", bases, "bases")
for q in (1, 2, 3):
    for _ in range(50):
        test_cube(q)
print("One pair per window in H: no basis in either direction for any pair in 150 sample cubes")
for m in (4, 6, 8, 10):
    for _ in range(100):
        test_extension(m)
print("Appending +- preserves both states for 400 sample pairs")
two_ends = sum(test_ends() for _ in range(2000))
assert two_ends > 0
print("Simultaneous substitutions preserve marks on 2000 words,", two_ends, "marked at both ends")
for n in range(4, 2001, 2):
    m = n // 4
    assert 2**(2*m-2)*comb(n-2*m, n//2-m) <= 2*comb(n-2, n//2-1)
print("Joint density ratio bounded by 2 for all even n from 4 to 2000")
