# transitive-switching-potentials

The LaTeX source, programs, certificates and expected outputs for the paper

> Takayoshi Shoudai, *Asymptotic Nonexistence of Transitive Switching Potentials: A Finite-Monoid Approach.*

Every computation the paper uses can be reproduced from this repository alone.
The repository holds the material for checking the paper and nothing else.
Numbers such as "Proposition 6.1" refer to the paper.
The version that corresponds to the first arXiv version of the paper is tagged `v1.0.0`.

## Layout

| folder | contents | used by the proofs? |
|---|---|---|
| `paper/` | The LaTeX source of the paper (`main.tex`; build with `pdflatex`). | |
| `verify/` | The verification. Written directly from the definitions of the paper. | yes: it checks every computer-assisted statement |
| `crosscheck/` | Second implementations, written from the text of the paper alone, without the programs of `verify/`. | no: they repeat the checks |
| `discovery/` | How the data were found: the greedy procedure for G<sub>3</sub>, G<sub>4</sub>, the SAT solver runs that produced the proofs, and other solvers. | no |
| `data/` | The four NIL sets as explicit lists, the fourteen formulas and DRAT proofs, and SHA-256 digests. Also the (S)-systems on D<sub>4</sub>, …, D<sub>10</sub> mentioned in the introduction. | yes, except `data/small_systems/`: these are the objects checked |
| `expected_output/` | The output of every program, as produced with the versions listed below. | |

The verification does not use any program of `discovery/`.
It checks only the properties of the data that the paper's proofs need.
These are:
- the closure properties and the covering property of the four NIL sets;
- that the formulas are those of Definition 6.4;
- that the DRAT proofs are valid.

How the data were found plays no role in the proofs.

## Requirements

The versions with which the expected outputs were produced (Linux x86_64):

- Python 3.13.18. The programs use only the standard library, except the formula programs.
- python-sat (PySAT) 1.9.dev26 (`pip install python-sat==1.9.dev26`). It is needed by:
  - `verify/formulas.py`
  - `verify/check_formulas.py`
  - `crosscheck/independent_encoding.py`
  - `discovery/other_solvers.py`
- xz (XZ Utils 5.4.5) and `sha256sum`.
- DRAT-trim, commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` of https://github.com/marijnheule/drat-trim, built with `gcc -O2 -o drat-trim drat-trim.c` (gcc 13.3).
- Only for `discovery/solve.sh`: CaDiCaL 1.5.3. Use tag `rel-1.5.3` (commit `84b44398e6346f387182a4ab0fe23ddffd7c8570`) of https://github.com/arminbiere/cadical, built with `./configure && make`.

## Running the checks

```sh
DRAT_TRIM=/path/to/drat-trim sh run_all.sh
```

This runs every program of `verify/` and `crosscheck/` and writes their outputs to `output/`.
The programs of `verify/` take about half a minute in total, and those of `crosscheck/` about six minutes.
Each program prints one line per check and exits with status 0 if and only if all its checks pass.
Compare the outputs with `expected_output/`; only the running times differ.
Each program can also be run on its own, from its folder:

```sh
cd verify
python3 check_monoid.py
python3 check_nil_sets.py
python3 check_thresholds.py
python3 check_random.py
python3 check_formulas.py
DRAT_TRIM=/path/to/drat-trim sh check_proofs.sh
python3 check_small_systems.py
```

The second implementations, from their folder:

```sh
cd crosscheck
python3 independent_monoid.py [PATH/TO/main.tex]
DRAT_TRIM=/path/to/drat-trim python3 independent_encoding.py
```

- `independent_monoid.py` repeats the computations on the monoid and the NIL sets, using only the standard library.
  - It reads the lists of states printed in the paper from its LaTeX source.
  - By default it looks for `paper/main.tex`.
- `independent_encoding.py` encodes Proposition 6.3 differently from Definition 6.4.
  - The cardinality constraints use a totalizer, and the basis gadget is a different one.
  - It solves the formulas with CaDiCaL through PySAT and checks the DRAT proofs with DRAT-trim.
  - It validates the encoding against direct basis tests.
  - For k = 4..9 it enumerates all column sets that violate condition (2).

The discovery programs (not part of the verification):

```sh
python3 discovery/greedy_nil_sets.py                    # reproduces G_3 and G_4
CADICAL=/path/to/cadical sh discovery/solve.sh          # reproduces the fourteen proofs byte for byte
python3 discovery/other_solvers.py                      # Glucose, MiniSat, Lingeling on the same formulas
```

## Which program checks which statement

| statement of the paper | checked by |
|---|---|
| Definitions 4.3, 4.4 (states, the product); Lemma 4.5 (gluing); Proposition 4.6 (monoid); Lemmas 4.7 (acceptance), 4.9 (excess) | `verify/check_monoid.py` exhaustively over the 95-element monoid, including a graph model for gluing and acceptance; `crosscheck/independent_monoid.py` |
| Proposition 6.1 (monoid lemma: every member of K is a NIL set), the counts 253, 303, 32, 586 and 370/115, Remark 6.2 | `verify/check_monoid.py`; `crosscheck/independent_monoid.py` |
| Proposition 6.3 (local forbidden pairs): the fourteen formulas are unsatisfiable | `verify/check_proofs.sh`: SHA-256 digests and DRAT-trim for the fourteen proofs in `data/proofs/` |
| Definition 6.4 and Lemma 6.5 (the formulas and the encoding); the remark after the proof of Proposition 6.3 | `verify/formulas.py` regenerates `data/formulas/` byte for byte; `verify/check_formulas.py` tests the cardinality clauses exhaustively, the formulas against direct basis tests, and the positive controls; `crosscheck/independent_encoding.py` |
| Proposition 6.9 (four NIL sets): (1) ideals and closure, (2) no accepted element, (3) covering of K, with the counts 311/184/78/13 | `verify/check_nil_sets.py`; `crosscheck/independent_monoid.py` |
| Remark 6.10 (1) and (3): G<sub>1</sub>, G<sub>2</sub> as the largest one-sided ideals without accepted elements; the four members of K no two of which lie in a common NIL set | `verify/check_nil_sets.py`; `crosscheck/independent_monoid.py` |
| Remark 6.10 (2): the greedy procedure | `discovery/greedy_nil_sets.py` (not part of the proof) |
| Appendix C (the lists of G<sub>3</sub> and G<sub>4</sub>) | `verify/check_nil_sets.py` (the lists, as printed in the paper, against `data/nil_sets.json`); `crosscheck/independent_monoid.py` (parses them from the LaTeX source) |
| Lemma 3.5 and Corollary 3.6; Corollary 6.11 (95·96/2 = 4560); the proof of Theorem A (threshold 7048) and Remark 7.2 (13,388,168 and 8(813·2<sup>44</sup>+1)); the constants after the proof of Theorem C | `verify/check_thresholds.py` (exact integer arithmetic) |
| Propositions 4.8 (product formula) and 5.4, Lemmas 5.2 (cubes) and 6.7 (local pairs of states) | `verify/check_random.py`: seeded random comparisons with direct basis tests (tests, not proofs) |
| the table of Appendix B | `verify/check_proofs.sh` (sizes, digests, DRAT-trim); `data/SHA256SUMS` |
| the introduction: (S)-systems on D<sub>n</sub> for n ≤ 10; Corollary 7.6: the example for n = 6 (not used in the proofs) | `verify/check_small_systems.py` (every pair of `data/small_systems/D<n>.json` has a valid direction, by Definition 2.5) |

## Data

- `data/nil_sets.json` lists G<sub>1</sub>, G<sub>2</sub>, G<sub>3</sub>, G<sub>4</sub> explicitly.
  - A state is written as its blocks separated by `|`, with the positions increasing within a block and the blocks ordered by their least position.
  - A trailing `*` marks a block of cycle rank 1; the paper writes an overline instead.
  - `BOT` is the absorbing element.
  - For example, `14|23` is the identity s<sub>0</sub>, and `1*|2|3|4*` is the accepted state written with overlines on 1 and 4 in the paper.
  - G<sub>1</sub> and G<sub>2</sub> are also given in the paper by rules, and `verify/check_nil_sets.py` compares the lists with the rules.
- `data/formulas/` holds Φ<sup>=</sup><sub>k</sub> (`Phi_eq_k.cnf.xz`, k = 0..3, 10..13) and Φ<sub>k</sub> (`Phi_k.cnf.xz`, k = 4..9) in DIMACS format.
  - The comment line states the variables l<sub>c</sub> and h<sub>u</sub>.
- `data/proofs/` holds the DRAT proofs of their unsatisfiability.
- `data/SHA256SUMS` holds the SHA-256 digests of the uncompressed files. To check them:

```bash
cd data
for f in formulas/*.xz proofs/*.xz; do printf '%s  %s\n' "$(xz -dc "$f" | sha256sum | cut -d' ' -f1)" "${f%.xz}"; done | sort -k2 | diff - <(sort -k2 SHA256SUMS)
```

`verify/check_proofs.sh` performs the same comparison.

- `data/small_systems/D<n>.json` (n = 4, 6, 8, 10) gives, for every word of D<sub>n</sub>, its potential p<sub>w</sub> by the cells where it is 1 (`plus`) and −1 (`minus`).
  - The words are written over `+` and `-`.
  - These systems are not used in the proofs of the paper.

## Licenses

| part | license |
|---|---|
| the programs (`verify/`, `crosscheck/`, `discovery/`, `run_all.sh`) | MIT License, see `LICENSE` |
| the data and expected outputs (`data/`, `expected_output/`) | CC BY 4.0, see `LICENSE-DATA` |
| the LaTeX source of the paper (`paper/`) | all rights reserved by the author; use for reading the paper and checking its results is permitted, see `LICENSE-PAPER` |

## Citation

Please cite the paper; see `CITATION.cff`.
