"""Definition 4.10. A subset of I is a mask of two bits in label order."""
from itertools import product
from monoid import BOT

EMPTY, BETA, ALPHA, FULL = 0, 1, 2, 3
CUTS = ({ALPHA}, {ALPHA, EMPTY}, {ALPHA, FULL}, {ALPHA, EMPTY, FULL})


def relation(s):
    if s == BOT:
        return frozenset()
    trees = [block for block, cycle in s if not cycle]
    result = set()
    for holes in product(*trees):
        # X lists empty left terminals (1,2). Y lists filled right terminals (4,3).
        x = int(1 in holes) + 2 * int(2 in holes)
        y = int(4 not in holes) + 2 * int(3 not in holes)
        result.add((x, y))
    return frozenset(result)


def preserves(transitions, cut):
    return all(y in cut for x, y in transitions if x in cut)


def in_H(s):
    return preserves(relation(s), CUTS[0])
