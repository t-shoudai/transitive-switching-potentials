"""Read the archived byte streams. Digests refer to the uncompressed files."""
import lzma
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
NAMES = ("escape.cnf", "escape.drat", "escape.lrat")


def load(name):
    lines = (DATA / "SHA256SUMS").read_text(encoding="ascii").splitlines()
    hashes = {file: digest for digest, file in map(str.split, lines)}
    if len(lines) != len(NAMES) or set(hashes) != set(NAMES):
        raise ValueError("The SHA-256 manifest must list exactly the three certificate files")
    data = lzma.decompress((DATA / (name + ".xz")).read_bytes())
    if sha256(data).hexdigest() != hashes[name]:
        raise ValueError(f"Digest mismatch for {name}")
    return data
