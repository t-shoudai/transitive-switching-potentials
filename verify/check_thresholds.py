"""Finite calculations in Sections 3 and 7, with no floating-point comparisons."""
from itertools import product
from graphs import balanced_words, piece

if not __debug__:
    raise RuntimeError("Enable Python assertions")

words = balanced_words(8)
assert len(words) == 20 and len(set().union(*(piece(w) for w in words))) == 44
print("|D_8| = 20, |U_8| = 44")
for q, r in product(range(1, 4), range(4)):
    cells = set()
    for factors in product(words, repeat=q):
        cells.update(piece("+-" * r + "".join(factors)))
    assert len(cells) == 44*q + 2*(q-1) + 4*r
    assert 2*len(cells)+1 == 92*q+8*r-3
print("Union and chain bound checked directly for q = 1,2,3 and all four r")
for q in range(1, 191):
    assert 20**q < (92*q-3)*19**q
assert 20**191 > (92*191+21)*19**191
assert 92*191+21 == 17593
assert 20*92-19*92 == 92 and 20*(92*19+21)-19*(92*20+21) == 21
assert 8*190+6 == 1526 and 8*191 == 1528
print("20^q < (92q-3)19^q for q = 1,...,190")
print("20^191 > 17593 * 19^191. Theorem A threshold 1528.")
