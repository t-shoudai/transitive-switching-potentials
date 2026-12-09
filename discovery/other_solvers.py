"""Solve the fourteen stored formulas with three further SAT solvers bundled with PySAT (Glucose 4, MiniSat 2.2 and
Lingeling).  This is a consistency check of the solver's answers, not part of the verification: the unsatisfiability
used in the paper is certified by the DRAT proofs (verify/check_proofs.sh).  Needs python-sat (PySAT).
Usage: python3 other_solvers.py
"""
import lzma, os, sys, time
from pysat.formula import CNF
from pysat.solvers import Solver

here = os.path.dirname(os.path.abspath(__file__))
names = ['Phi_eq_%d' % k for k in (0, 1, 2, 3)] + ['Phi_%d' % k for k in range(4, 10)] + \
        ['Phi_eq_%d' % k for k in (10, 11, 12, 13)]
ok_all = True
for name in names:
    with lzma.open(os.path.join(here, '..', 'data', 'formulas', name + '.cnf.xz'), 'rt') as fh:
        F = CNF(from_string=fh.read())
    res = []
    for solver in ('glucose4', 'minisat22', 'lingeling'):
        t0 = time.time()
        with Solver(name=solver, bootstrap_with=F.clauses) as sv:
            r = sv.solve()
        res.append('%s %s (%.0f s)' % (solver, 'UNSAT' if r is False else 'SAT', time.time() - t0))
        ok_all &= r is False
    print('%-9s %s' % (name, ', '.join(res)), flush=True)
print('ALL FOURTEEN UNSATISFIABLE FOR ALL THREE SOLVERS' if ok_all else 'SOME SOLVER DISAGREES')
sys.exit(0 if ok_all else 1)
