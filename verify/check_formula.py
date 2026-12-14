"""Verify Definition 6.2, the counts of Section 6 and the data table in Appendix B."""
from collections import Counter
from hashlib import sha256
from itertools import combinations

import escape
import graphs
from artifacts import ROOT, NAMES, load


def check():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    words = escape.words()
    assert words == graphs.balanced_words(8)
    assert all(escape.piece(w) == graphs.piece(w) for w in words)
    pieces = list(map(escape.piece, words))
    selector_count = len(set.union(*pieces))
    pairs = list(combinations(pieces, 2))
    assignments = sum(2 * sum(1 + int(j != 1) for i, j in A | B) for A, B in pairs)
    assert (selector_count, len(pairs), assignments) == (44, 190, 16798)
    n, clauses = escape.build()
    assert n == selector_count + len(pairs) + assignments == 17032
    assert len(clauses) == 54002
    guards = Counter(c[0] for c in clauses)
    assert len(guards) == 380 and all(-x in guards for x in guards)
    assert {abs(x) for c in clauses for x in c} == set(range(1, n + 1))
    print(f"{len(words)} words, {selector_count} selector bits, {len(pairs)} pairs, {assignments} assignment variables")
    print(f"Definition 6.2: {n} variables, {len(clauses)} clauses in {len(guards)} directions")
    tex = (ROOT / "paper/main.tex").read_text(encoding="utf-8")
    for name in NAMES:
        raw = load(name)
        digest = sha256(raw).hexdigest()
        size = f"{len(raw):,}".replace(",", "{,}")
        rows = [row for row in tex.splitlines() if row.startswith(r"\texttt{" + name + "}")]
        assert len(rows) == 1 and f"${size}$" in rows[0] and digest[:16] in rows[0]
        if name == "escape.cnf":
            assert escape.dimacs(n, clauses) == raw
            print("Regenerated CNF identical to stored CNF")
        print(name, len(raw), "bytes, SHA-256", digest)
    print("All three digests, lengths and Appendix B entries agree")


if __name__ == "__main__":
    check()
