"""Independent SMT check of Proposition 6.1, using libz3.
No access to escape.cnf, its generator, the certificates or the research repository.
"""
import ctypes as ct
from ctypes.util import find_library
from itertools import product, combinations


def pieces():
    for middle in product((0, 1), repeat=6):
        if sum(middle) != 3:
            continue
        seq = (1,) + middle + (0,)
        left = [i for i, v in enumerate(seq, 1) if v]
        right = [i for i, v in enumerate(seq, 1) if not v]
        edges = set()
        for t in range(4):
            for p in left[t:t+2]:
                edges.add((p, right[t]))
                edges.add((right[t], p))
        yield edges


def problem(control=False):
    data = ["(set-logic QF_FD)", "(set-option :timeout 180000)"]

    def bit(name):
        data.append("(declare-const " + name + " Bool)")
        return name

    def test(vs, target):
        if not vs:
            return "true" if target == 0 else "false"
        return ("((_ pbeq " + str(target) + " " + " ".join(["1"]*len(vs))
                + ") " + " ".join(vs) + ")")

    def require(expr):
        data.append("(assert " + expr + ")")

    pieces8 = list(pieces())
    cells = {c: bit("e%d_%d" % c) for c in sorted(set.union(*pieces8))}
    assert len(pieces8) == 20 and len(cells) == 44
    for k, (A, B) in enumerate(combinations(pieces8, 2)):
        z = bit("z%d" % k)
        ends = {i: [] for i in range(1, 17)}
        for (i, j) in sorted(A | B):
            x = bit("x%d_%d_%d" % (k, i, j))
            if (i, j) in A and (i, j) in B:
                selected = "true"
            else:
                sign = "=" if (i, j) in A else "distinct"
                selected = "(%s %s %s)" % (sign, cells[i, j], z)
            ends[i].append("(and %s %s)" % (selected, x))
            ends[8+j].append("(and %s (not %s))" % (selected, x))
        # b_1 is 9. The possible root sets are {9}, {9,8} or {9,8,16}.
        for v in range(1, 17):
            if v not in (8, 16):
                require(test(ends[v], int(v != 9)))
        options = [(1, 1), (0, 1), (0, 0)]
        if control:
            # With the fourth option, the empty selector works for every pair.
            options.append((1, 0))
        require("(or " + " ".join("(and %s %s)" % (test(ends[8], a), test(ends[16], b))
                                 for a, b in options) + ")")
    return "\n".join(data + ["(check-sat)"])


def solve(problem):
    z = ct.CDLL(find_library("z3") or "libz3.so.4")
    ptr = ct.c_void_p
    z.Z3_mk_config.restype = ptr
    z.Z3_mk_context.restype = ptr
    z.Z3_mk_context.argtypes = [ptr]
    z.Z3_del_config.argtypes = [ptr]
    z.Z3_del_context.argtypes = [ptr]
    z.Z3_eval_smtlib2_string.argtypes = [ptr, ct.c_char_p]
    z.Z3_eval_smtlib2_string.restype = ct.c_char_p
    cfg = z.Z3_mk_config()
    ctx = z.Z3_mk_context(cfg)
    z.Z3_del_config(cfg)
    try:
        return z.Z3_eval_smtlib2_string(ctx, problem.encode()).decode().strip()
    finally:
        z.Z3_del_context(ctx)


if __name__ == "__main__":
    for control, want in ((True, "sat"), (False, "unsat")):
        result = solve(problem(control))
        print("Positive control" if control else "One-set counterexample", result, flush=True)
        if result != want:
            raise SystemExit(1)
