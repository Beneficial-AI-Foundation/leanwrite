#!/usr/bin/env python3
"""Fresh kernel compilation and axiom audit of LeanWrite's universal proofs."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from datetime import datetime, timezone


ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = (ROOT / "lean-toolchain").read_text().strip()
TOOLCHAIN_DIR = Path(os.environ.get(
    "LEANWRITE_TOOLCHAIN",
    Path.home() / ".elan/toolchains" / TOOLCHAIN.replace("/", "--").replace(":", "---"),
))
LEAN = TOOLCHAIN_DIR / "bin/lean"
# Compile imports from source in dependency order; never use cached app oleans.
MODULES = [
    "LeanWrite/Document.lean", "LeanWrite/Rtf.lean", "LeanWrite/Structure.lean",
    "LeanWrite/Odt.lean", "LeanWrite/Merge.lean", "LeanWrite/Protocol.lean",
    "Main.lean", "LeanWrite/Proofs.lean",
]
INPUTS = MODULES + ["lean-toolchain", "scripts/check_proofs.py"]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def hashes():
    return {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in INPUTS}


def main():
    os.chdir(ROOT)
    evidence = ROOT / "verification.json"
    # A failed rerun must not leave a stale success record at the canonical path.
    evidence.unlink(missing_ok=True)
    before = hashes()
    proof_text = (ROOT / "LeanWrite/Proofs.lean").read_text()
    names = re.findall(r"^theorem\s+([A-Za-z_][A-Za-z_0-9]*)", proof_text, re.M)
    if not names or len(names) != len(set(names)):
        raise RuntimeError("Missing or duplicate public theorem names")
    names = ["LeanWrite.Proofs." + name for name in names]
    logs = ROOT / "tmp/proofs"
    logs.mkdir(parents=True, exist_ok=True)
    build = Path(tempfile.mkdtemp(prefix="fresh-", dir=logs))
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_SYSROOT=str(TOOLCHAIN_DIR))
    transcript = []

    def run(args):
        result = subprocess.run([str(LEAN), *args], cwd=ROOT, env=env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        transcript.append("$ lean " + " ".join(args) + "\n" + result.stdout)
        (logs / "audit.log").write_text("\n".join(transcript))
        if result.returncode:
            raise RuntimeError(result.stdout or f"Lean exited {result.returncode}")
        return result.stdout

    try:
        version = run(["--version"]).strip()
        for module in MODULES:
            output = build / Path(module).with_suffix(".olean")
            output.parent.mkdir(parents=True, exist_ok=True)
            print("Checking " + module, flush=True)
            run(["-DwarningAsError=true", "-R", str(ROOT), "-o", str(output), module])
        audit = build / "Audit.lean"
        audit.write_text("import LeanWrite.Proofs\n" +
                         "\n".join("#print axioms " + name for name in names) + "\n")
        result = run(["-DwarningAsError=true", str(audit)])
        found = {}
        pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        for match in re.finditer(pattern, result):
            name, axiom_text = match.groups()
            axioms = sorted(a.strip() for a in (axiom_text or "").split(",") if a.strip())
            if name in found or set(axioms) - ALLOWED_AXIOMS:
                raise RuntimeError(f"Duplicate theorem or unapproved axiom: {name}: {axioms}")
            found[name] = axioms
        if set(found) != set(names):
            raise RuntimeError("Axiom output does not match the public theorem inventory")
        if before != hashes():
            raise RuntimeError("Sources changed during verification; rerun the checker")
        record = {
            "status": "passed", "checked_at_utc": datetime.now(timezone.utc).isoformat(),
            "lean_version": version, "toolchain": TOOLCHAIN,
            "fresh_production_dependencies": True, "warnings_as_errors": True,
            "public_theorem_count": len(names), "allowed_axioms": sorted(ALLOWED_AXIOMS),
            "source_sha256": before, "theorems": found,
            "scope": "Lean source semantics; theorem hypotheses apply. No C, AppKit, OS, filesystem, or whole-app safety proof.",
        }
        evidence.write_text(json.dumps(record, indent=2) + "\n")
        print(f"PASS: {len(names)} public theorems; fresh dependencies; standard axioms only.")
        print("Evidence: verification.json; transcript: tmp/proofs/audit.log")
    finally:
        shutil.rmtree(build)


if __name__ == "__main__":
    main()
