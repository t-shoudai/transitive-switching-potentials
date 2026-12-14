"""Generate a fresh DRAT proof from the formula using python-sat."""
from pathlib import Path
from hashlib import sha256
from pysat.solvers import Solver
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "verify"))
from escape import build, dimacs

n, clauses = build()
data = dimacs(n, clauses)
print("variables", n, "clauses", len(clauses), "SHA-256", sha256(data).hexdigest(), flush=True)
Path("escape.cnf").write_bytes(data)
with Solver(name="cadical153", bootstrap_with=clauses, with_proof=True) as solver:
    if solver.solve():
        print("SAT", solver.get_model()[:44])
        raise SystemExit(1)
    proof = ("\n".join(solver.get_proof())+"\n").encode("ascii")
Path("escape.drat").write_bytes(proof)
print("UNSAT. DRAT bytes", len(proof), "SHA-256", sha256(proof).hexdigest(), flush=True)
