# Transitive switching potentials

**Takayoshi Shoudai, Fukuoka Institute of Technology**

This directory contains [the manuscript](paper/main.tex) of *Asymptotic Nonexistence of Transitive Switching Potentials: A Finite-Monoid Approach* and all data and programs needed to check the computations. The intended release of the verification material is **v1.2.1**. This number is independent of the manuscript version on arXiv.

## Results in this revision

- **Theorem A.** For every even $n\ge 1528$, $\mathcal D_n$ has no transitive (S)-system. The general existence problem remains open.
- **Theorem B.** With $q$ independently varying balanced factors in $\mathcal D_8$ and all other balanced factors fixed, an exchange family has at most $19^q$ words.
- **Theorem C.** Marking windows from both ends gives $\operatorname{EF}(n)=O(|\mathcal D_n|/n)=O(2^n/n^{3/2})$.

Proposition 6.1 uses a single rejecting submonoid $H$ for every selector. The two words witnessing the obstruction may depend on the selector. Appendix A proves that covering **every** member of the larger family $\mathcal K$ of state pairs requires four rejecting sets.

The computer-assisted step is the unsatisfiability of one formula, `escape.cnf`, with 17,032 variables and 54,002 clauses. Lemma 6.3 proves the equivalence of satisfiability and the existence of a counterexample to Proposition 6.1. The LRAT checker certifies unsatisfiability of this specific CNF. The reduction and the rest of the mathematical argument are proved in the manuscript. Z3 supplies a separate check of the local assertion.

## Running the checks

Run the following commands from this directory in a POSIX shell. Use absolute paths to the two executables, or put both on `PATH` and omit the two exports. The tested versions are listed below.

```sh
export DRAT_TRIM=/path/to/drat-trim
export CAKE_LPR=/path/to/cake_lpr
logs=$(mktemp -d)
sh run_all.sh --strict "$logs"
```

A complete run ends with `ALL CHECKS PASSED (11/11)` and exit status 0. The runner writes one text file per check. Compare them with the reference logs using `diff -ru expected_output "$logs"`. The summaries on the terminal include elapsed times. Details of the logs can vary with the executable names and software versions.

The syntax is `sh run_all.sh [--strict] [--] [OUTDIR]`. The default output directory is `output/` next to the script. Use a fresh directory for a submission run. A skipped check replaces any old log for that check with the reason for skipping it.

| Outcome | Normal mode | Strict mode |
| --- | ---: | ---: |
| All eleven checks passed | 0 | 0 |
| `cake_lpr` or the Z3 shared library unavailable, all other checks passed | 0 | 2 |
| Any check failed, invalid arguments or invalid explicit executable path | 1 | 1 |

Use **strict mode** to reproduce all computations. In normal mode a partial run reports `PARTIAL VERIFICATION` with counts. Failures take precedence over skips. Explicit values of `DRAT_TRIM` and `CAKE_LPR` must name executable files. DRAT-trim is required in both modes. Only failure to load the Z3 shared library permits skipping the Z3 check. An unexpected probe error, a timeout, an unknown result or an incorrect solver result fails the run.

The separate command `python3 tests/test_runner.py` tests the runner with stand-ins for the external programs, including all eight combinations of mode and optional dependencies. It runs in a temporary directory and is outside the eleven mathematical checks.

## Dependencies

The checks were run on Linux with the following tools.

| Tool | Tested version and use |
| --- | --- |
| Python | 3.12.14. Use Python 3.10 or later with `lzma` and `ctypes`. Keep assertions enabled for individual checks. |
| [PySAT](https://github.com/pysathq/pysat) | `python-sat==1.9.dev26`. Glucose4 runs the directional tests. CaDiCaL 1.5.3 is used only to generate a new DRAT proof. |
| [DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985) | Commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. Build in its source directory with `gcc -O2 -o drat-trim drat-trim.c`. |
| [cake_lpr](https://github.com/tanyongkiam/cake_lpr/tree/033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2) | Commit `033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2`. In its source directory run `sha256sum -c cake_lpr.sha256` and `make`. |
| [Z3](https://github.com/Z3Prover/z3) | Shared library 4.13.3 (Debian package `libz3-4`). The checker uses the C API via `ctypes`. No Python Z3 package is needed. |

One way to install the Python dependency is to use a virtual environment outside this directory.

```sh
python3 -m venv ../paper-a-venv
. ../paper-a-venv/bin/activate
python3 -m pip install 'python-sat==1.9.dev26'
```

## Guide to the eleven checks

To run any row individually, prefix the command in the first column with `python3`. Keep the environment variables above for the proof checks.

| Program and arguments | Scope |
| --- | --- |
| [verify/check_monoid.py](verify/check_monoid.py) | Section 4 and Appendix A. Constructs the 95 states, checks associativity on all 857,375 triples, tests graph realizations and computes the three families of pairs. |
| [verify/check_relations.py](verify/check_relations.py) | Lemma 4.11, Proposition 5.5 and Appendix A. Checks all 9,025 products and 53 distinct relations, the four invariant sets and the four witnesses for the lower bound. |
| [verify/check_thresholds.py](verify/check_thresholds.py) | Sections 3 and 7. Checks the 44 relevant cells and exact integer comparisons through $q=191$. |
| [verify/check_windows.py](verify/check_windows.py) | Sections 4, 5 and 7. Samples products, cubes, extension by a common factor and two-ended marking. Checks the binomial ratio for even lengths through 2,000. |
| [verify/check_formula.py](verify/check_formula.py) | Definition 6.2 and Appendix B. Regenerates the DIMACS file byte for byte, verifies all three SHA-256 digests and checks the sizes and digest prefixes printed in the manuscript. |
| [verify/check_proofs.py](verify/check_proofs.py) | Proposition 6.1. Checks the archived DRAT proof with DRAT-trim against the regenerated and matched CNF. |
| [verify/check_small_systems.py](verify/check_small_systems.py) | Introduction, Section 2 and Corollary 7.6. Checks systems for $n=4,6,8,10$ (including transitivity for $n=4,6,8$), the example for $n=4$, and all fifteen forward exchanges in the example for $n=6$. |
| [verify/check_proofs.py](verify/check_proofs.py) `--lrat` | Checks both the archived LRAT proof and a fresh conversion of the DRAT proof with `cake_lpr`. Tests rejection after truncation and after changing a clause reference. |
| [crosscheck/check_clauses.py](crosscheck/check_clauses.py) | Reconstructs all 54,002 clauses independently of the generator and compares signed literals and multiplicities. |
| [crosscheck/test_gadgets.py](crosscheck/test_gadgets.py) | Compares all 380 directions at 100 selectors with the graph component criterion, for 38,000 sample tests. |
| [crosscheck/other_model.py](crosscheck/other_model.py) | Encodes endpoint choices and the three allowed root sets directly in Z3. The relaxed control must be SAT and the counterexample formula must be UNSAT. |

In the relation logs, the boundary conditions are encoded by bit masks. The empty set has mask 0, $\beta=\{1\}$ has mask 1, $\alpha=\{2\}$ has mask 2 and the full set has mask 3. Thus `[2]` denotes the singleton used to define $H$. The four submonoids have 66, 45, 77 and 66 elements. The first contains 444 of the 586 members of $\mathcal K$.

## Certificates and independent regeneration

The three archives in [data/](data/) are compressed with xz. [data/SHA256SUMS](data/SHA256SUMS) lists hashes of the **uncompressed** files. Python extracts them into temporary storage for checking. The LRAT check requires both a zero exit status and the line `s VERIFIED UNSAT` from `cake_lpr`. Checking the converted proof against the same CNF also checks the result of the conversion.

For optional regeneration with CaDiCaL, run the following commands in the same shell as the exports above. The generator writes into the current directory, so the commands use a fresh directory. This step is separate from `run_all.sh`.

```sh
root=$PWD
fresh=$(mktemp -d)
(
  set -e
  cd "$fresh"
  python3 "$root/discovery/generate.py"
  "$DRAT_TRIM" escape.cnf escape.drat -L escape.lrat
  "$CAKE_LPR" escape.cnf escape.lrat
  sha256sum -c "$root/data/SHA256SUMS"
)
```

Look for `s VERIFIED` from DRAT-trim and `s VERIFIED UNSAT` from `cake_lpr`. The hash comparison tests byte identity with the archived run. Different solver or converter versions can produce different valid proof files.

## Building and citing the manuscript

The manuscript is a single LaTeX file. With TeX Live, the AMS classes and packages, `geometry`, `mathtools`, `needspace`, `hyperref` and `latexmk` installed, run

```sh
cd paper
latexmk -pdf -outdir=out -halt-on-error main.tex
```

The result is `paper/out/main.pdf`. See [CITATION.cff](CITATION.cff) for citation metadata. The files prepared for the arXiv submission are in [arxiv/](arxiv/).

The programs are distributed under the [MIT License](LICENSE). The contents of `data/` and `expected_output/` are distributed under [CC BY 4.0](LICENSE-DATA). The manuscript source is subject to [LICENSE-PAPER](LICENSE-PAPER). The author reserves all rights in the manuscript except for the permissions granted there.
