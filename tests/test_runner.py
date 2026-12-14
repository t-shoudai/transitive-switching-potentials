"""Test the shell runner with stand-ins. The mathematical checks run separately."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

if not __debug__:
    raise RuntimeError("Enable Python assertions")

ROOT = Path(__file__).resolve().parents[1]
FAKE_PYTHON = """#!/bin/sh
case "$1" in
  -c) exit "$PROBE" ;;
  check_proofs.py) if [ "$2" = --lrat ]; then exit "$LRAT"; fi ;;
esac
if [ "$1" = "$BAD" ]; then exit 66; fi
echo 'RUN'
"""


def test_runner():
    with TemporaryDirectory(prefix="paper a tests ") as directory:
        work = Path(directory)
        tools = work / "bin"
        tools.mkdir()
        for program in ("sh", "dirname", "mkdir", "date", "env"):
            (tools / program).symlink_to(shutil.which(program))
        for folder in ("verify", "crosscheck"):
            (work / folder).mkdir()
        shutil.copyfile(ROOT / "run_all.sh", work / "run_all.sh")
        python = tools / "python3"
        python.write_text(FAKE_PYTHON)
        python.chmod(0o755)
        cake = work / "cake checker"
        cake.write_text("#!/bin/sh\nexit 0\n")
        cake.chmod(0o755)

        def run(expected, *args, probe=0, bad="", lrat=0, **extra):
            env = dict(PATH=str(tools), PROBE=str(probe), BAD=bad, LRAT=str(lrat), **extra)
            result = subprocess.run(["sh", "run_all.sh", *args], cwd=work, env=env,
                                    text=True, capture_output=True)
            assert result.returncode == expected, (expected, result)
            return result.stdout

        for flags in ([], ["--strict"]):
            for installed in (True, False):
                for z3 in (True, False):
                    skipped = 2 - installed - z3
                    options = {"CAKE_LPR": cake.name} if installed else {}
                    out = run(2 if skipped and flags else 0, *flags, "my logs",
                              probe=0 if z3 else 77, **options)
                    if skipped:
                        assert "ALL CHECKS PASSED" not in out
                        assert f"PARTIAL VERIFICATION ({11-skipped}/11 passed, {skipped} skipped)" in out
                    else:
                        assert "ALL CHECKS PASSED (11/11)" in out
                    for label, ran in (("crosscheck_z3", z3), ("verify_check_proofs_cake_lpr", installed)):
                        log = (work / "my logs" / (label + ".txt")).read_text()
                        assert ("SKIPPED" in log) == (not ran)

        for options in (dict(probe=77, bad="check_formula.py"), dict(CAKE_LPR=cake.name, lrat=1),
                        dict(probe=1), dict(bad="other_model.py")):
            assert "SOME CHECK FAILED" in run(1, "--strict", **options)
        run(1, "--strictt")
        run(1, "--strict", "a", "b")
        run(1, "--strict", CAKE_LPR="missing")
        run(1, DRAT_TRIM="missing")
        run(1, "run_all.sh")
        (tools / "cake_lpr").symlink_to(cake)
        assert "ALL CHECKS PASSED (11/11)" in run(0, "--strict", "--", "-dir")
        (work / "verify").rmdir()
        run(1, "--strict")
        print("All eight mode and availability combinations passed, including log replacement.")
        print("Failure precedence, probe errors, arguments, paths and missing directories passed.")


if __name__ == "__main__":
    test_runner()
