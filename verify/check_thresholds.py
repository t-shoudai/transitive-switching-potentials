"""Exact arithmetic for the explicit numbers of the paper: Lemma 3.5 and Corollary 3.6 (the number of common-Q blocks),
the proof of Theorem A and Remark 7.2 (thresholds), the remark after the proof of Theorem C (constants), and the count
95*96/2 of Corollary 6.11.  Integer arithmetic where the paper states an inequality; 60-digit decimal arithmetic only
for the printed decimal values.  Python standard library only.  Usage: python3 check_thresholds.py
"""
import sys
from decimal import Decimal, getcontext
from graphs import balanced_words, piece

getcontext().prec = 60
ok_all = True


def report(label, ok, detail=''):
    global ok_all
    ok_all &= bool(ok)
    print('%-6s %s%s' % ('OK' if ok else 'FAIL', label, (': ' + detail) if detail else ''))


def ceil_div(a, b):
    return -(-a // b)


# Lemma 3.5: |U_8| = 44 and the union of the pieces over P^(t)_{8,q}
D8 = balanced_words(8)
U8 = set().union(*(piece(u) for u in D8))
report('|D_8| = 20 and |U_8| = 44', len(D8) == 20 and len(U8) == 44, '%d, %d' % (len(D8), len(U8)))
ok = True
for q in (1, 2, 3):
    for t in range(4):
        union = set()
        for ws in __import__('itertools').product(D8, repeat=q):
            union |= piece('+-' * t + ''.join(ws))
        ok &= len(union) == 44 * q + 2 * (q - 1) + 4 * t
report('Lemma 3.5: |union of R_w over P^(t)_{8,q}| = 44q + 2(q-1) + 4t for q = 1, 2, 3 and t = 0..3 (direct union)', ok)
report('Corollary 3.6: 2(44q + 2(q-1) + 4t) + 1 = 92q + 8t - 3 (q = 1..1000, t = 0..3)',
       all(2 * (44 * q + 2 * (q - 1) + 4 * t) + 1 == 92 * q + 8 * t - 3 for q in range(1, 1001) for t in range(4)))


# Theorem A and Remark 7.2: (20/19)^y <= 92q + 8t - 3 <= 92 d y + 21 with y = ceil(q/d)
def holds(y, d):
    """the inequality excluded by the proof: 20^y > (92 d y + 21) 19^y."""
    return 20 ** y > (92 * d * y + 21) * 19 ** y


report('92q + 8t - 3 <= 92 d ceil(q/d) + 21 for d = 4, 4560, q = 1..20000, t = 0..3',
       all(92 * q + 8 * t - 3 <= 92 * d * ceil_div(q, d) + 21 for d in (4, 4560) for q in range(1, 20001) for t in range(4)))
report('d = 4: 20^221 > 81349 * 19^221 and 20^220 < 80981 * 19^220',
       92 * 4 * 221 + 21 == 81349 and 92 * 4 * 220 + 21 == 80981 and holds(221, 4) and 20 ** 220 < 80981 * 19 ** 220)
report('d = 4: the inequality 20^y > (368y + 21) 19^y holds for every y = 221..20000 (monotonicity, sampled)',
       all(holds(y, 4) for y in range(221, 20001)))
report('d = 4: n >= 7048 gives q = floor(n/8) >= 881 and y >= 221; n = 7046 = 8*880 + 6 gives y = 220',
       7048 // 8 == 881 and ceil_div(881, 4) == 221 and 8 * 880 + 6 == 7046 and ceil_div(880, 4) == 220)
report('Remark 7.2: (20/19)^ceil(q/4) <= 92q + 8t - 3 for all q = 1..880, t = 0..3 (the argument cannot reach n <= 7046); '
       'the tightest case is q = 877, t = 0, with 92q - 3 = 80681',
       all((92 * q + 8 * t - 3) * 19 ** ceil_div(q, 4) >= 20 ** ceil_div(q, 4) for q in range(1, 881) for t in range(4))
       and min(range(1, 881), key=lambda q: Decimal(92 * q - 3) / (Decimal(20) / 19) ** ceil_div(q, 4)) == 877
       and 92 * 877 - 3 == 80681)
report('printed value: (20/19)^220 = 79580.5...', str((Decimal(20) / 19) ** 220).startswith('79580.5'))
report('d = 4560: 20^368 > (419520*368 + 21) 19^368 and 20^367 < (419520*367 + 21) 19^367',
       92 * 4560 == 419520 and holds(368, 4560) and 20 ** 367 < (419520 * 367 + 21) * 19 ** 367)
report('d = 4560: threshold 8 * 367 * 4560 + 8 = 13388168', 8 * 367 * 4560 + 8 == 13388168)
d44 = 2 ** 44
report('d = 2^44: 20^814 > (92 * 2^44 * 814 + 21) 19^814, threshold 8(813 * 2^44 + 1) = %.4e' % (8 * (813 * d44 + 1)),
       holds(814, d44) and abs(8 * (813 * d44 + 1) / 1.14e17 - 1) < 0.005)
ln = lambda x: Decimal(x).ln()
v1, v2 = 221 * ln(Decimal(20) / 19), ln(81349)
report('printed values: 221 ln(20/19) = %s..., ln 81349 = %s...' % (str(v1)[:7], str(v2)[:7]),
       str(v1).startswith('11.3358') and str(v2).startswith('11.3065'))
f = lambda y, d: y * ln(Decimal(20) / 19) - ln(92 * d * y + 21)
report('Remark 7.2: f(368) > 0 > f(367) for f(y) = y ln(20/19) - ln(419520 y + 21)', f(368, 4560) > 0 > f(367, 4560))

# the remark after the proof of Theorem C: a/(1-a) + 2 with a = (19/20)^(1/d)
for d, expected in ((4, '79.48'), (4560, None)):
    a = (Decimal(19) / 20) ** (Decimal(1) / d)
    c = a / (1 - a) + 2
    if expected:
        report('constant a/(1-a) + 2 for a = (19/20)^(1/4): %s' % str(c)[:8], str(c).startswith(expected))
    else:
        report('constant a/(1-a) + 2 for a = (19/20)^(1/4560): %.1f (about 8.9e4)' % c, abs(c / Decimal(89000) - 1) < 0.01)
report('95 * 96 / 2 = 4560 (one- and two-element subsets of S_bot)', 95 * 96 // 2 == 4560 == 95 + 95 * 94 // 2)

print('ALL CHECKS PASSED' if ok_all else 'SOME CHECK FAILED')
sys.exit(0 if ok_all else 1)
