"""Build the project and check the axiom report for each listed declaration."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
names = re.findall(r"^#print axioms (\S+)$", (ROOT / "Audit.lean").read_text(), re.M)
if not names or len(set(names)) != len(names):
    raise SystemExit("Empty or duplicate declarations in Audit.lean")

subprocess.run(["lake", "build"], cwd=ROOT, check=True)
report = subprocess.run(
    ["lake", "env", "lean", "Audit.lean"], cwd=ROOT, text=True,
    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
)
if report.returncode:
    raise SystemExit(report.stdout)
remaining = set(names)
for line in report.stdout.splitlines():
    match = re.fullmatch(
        r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",
        line,
    )
    if not match or match[1] not in remaining:
        raise SystemExit(f"Unexpected audit output: {line}")
    remaining.remove(match[1])
    extra = set(match[2].split(", ")) - ALLOWED if match[2] else set()
    if extra:
        raise SystemExit(f"Unexpected axioms for {match[1]}: {sorted(extra)}")
if remaining:
    raise SystemExit(f"Missing declarations: {sorted(remaining)}")
print(f"Checked {len(names)} declarations. No unexpected axioms.")
