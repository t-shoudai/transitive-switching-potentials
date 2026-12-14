"""Verify escape.cnf with DRAT-trim, or verify both LRAT proofs with cake_lpr."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from artifacts import load
from escape import build, dimacs


def run(args, expected, negative=False):
    proc = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = proc.stdout.decode(errors="replace")
    results = [line.strip() for line in output.splitlines() if line.startswith("s ")]
    if negative:
        # cake_lpr may return zero on rejection. Require an explicit diagnostic.
        if proc.returncode < 0 or results or not any(
                msg in output for msg in ("empty clause not derived", "Checking failed")):
            raise RuntimeError("Unexpected negative control response: " + output[-500:])
        print(Path(args[-1]).name, "rejected as expected")
    else:
        if proc.returncode or results != [expected]:
            raise RuntimeError(f"{args[0]} exit {proc.returncode}: {output[-800:]}")
        print(Path(args[0]).name, Path(args[2]).name, expected, "(exit 0)")


def check(folder, lrat):
    cnf, drat = folder / "escape.cnf", folder / "escape.drat"
    cnf.write_bytes(load(cnf.name))
    drat.write_bytes(load(drat.name))
    if cnf.read_bytes() != dimacs(*build()):
        raise ValueError("Regeneration mismatch")
    cmd = [os.environ.get("DRAT_TRIM") or "drat-trim", cnf, drat]
    converted = folder / "converted.lrat"
    if lrat:
        cmd += ["-L", converted]
    run(cmd, "s VERIFIED")
    if not lrat:
        return

    stored = folder / "escape.lrat"
    stored.write_bytes(load(stored.name))
    cake = os.environ.get("CAKE_LPR") or "cake_lpr"
    for proof in (stored, converted):
        run([cake, cnf, proof], "s VERIFIED UNSAT")

    lines = stored.read_bytes().splitlines(keepends=True)
    truncated = folder / "truncated.lrat"
    truncated.write_bytes(b"".join(lines[:-1]))
    run([cake, cnf, truncated], "s VERIFIED UNSAT", negative=True)

    # Replace one positive hint by a non-existent clause identifier.
    for i in range(len(lines) // 2, len(lines)):
        fields = lines[i].split()
        if fields[1] == b"d":
            continue
        first = fields.index(b"0") + 1
        if int(fields[first]) > 0:
            fields[first] = b"999999"
            lines[i] = b" ".join(fields) + b"\n"
            break
    else:
        raise ValueError("No hint to modify")
    changed = folder / "changed-hint.lrat"
    changed.write_bytes(b"".join(lines))
    run([cake, cnf, changed], "s VERIFIED UNSAT", negative=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--lrat", action="store_true", help="also run cake_lpr and negative controls")
    with TemporaryDirectory() as tmp:
        check(Path(tmp), parser.parse_args().lrat)
