"""Verify the standalone OD-02.16 package without relying on cached Lean modules."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from cross_check import compare

ROOT = Path(__file__).resolve().parent
OLD = []
NEW = ['Trace', 'Capacity', 'Search', 'Attribution', 'Limits', 'Scan', 'Boundary', 'Symbols', 'Visible', 'Ring', 'Examples']
ALL = OLD + NEW + ["Cross", "Audit"]
LIMIT = {"Classical.choice", "propext", "Quot.sound"}


def require(condition, msg):
    if not condition:
        raise RuntimeError(msg)


def run(args, cwd=ROOT, env=None):
    cmd = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True)
    require(cmd.returncode == 0, " ".join(args) + "\n" + cmd.stdout)
    return cmd.stdout


def check():
    if (ROOT / "SHA256SUMS").exists():
        for item in (ROOT / "SHA256SUMS").read_text().splitlines():
            sha, filename = item.split("  ", 1)
            require(hashlib.sha256((ROOT / filename).read_bytes()).hexdigest() == sha, filename)
    declarations = []
    for name in ALL:
        src = (ROOT / (name + ".lean")).read_text()
        require(not re.search(r"\b(sorry|axiom|admit|unsafe|native_decide|sorryAx|opaque)\b", src), name)
        if name in NEW:
            declarations.extend(re.findall(r"^theorem (\w+)", src, re.M))
    audit = re.findall(r"^#print axioms (\w+)$", (ROOT / "Audit.lean").read_text(), re.M)
    require(audit == declarations and len(set(audit)) == len(audit) == 74, "audit list mismatch")
    with tempfile.TemporaryDirectory(prefix="od16-") as work:
        w = Path(work)
        env = dict(os.environ, LEAN_PATH=str(w))
        for filename in ["lean-toolchain"] + [n + ".lean" for n in ALL]:
            shutil.copyfile(ROOT / filename, w / filename)
        version = run(["lean", "--version"], w, env).strip()
        require((w / "lean-toolchain").read_text().strip().split(":v")[-1] in version, version)
        print(version)
        for name in ALL:
            result = run(["lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"], w, env)
            require(not re.search("sorryAx|warning:|error:", result), result)
            print("Checked " + name)
            if name != "Audit":
                continue
            print(result, end="")
            entries = re.findall(r"^'OD\.Influence\.(\w+)' (.+)$", result, re.M)
            require([n for n, _ in entries] == declarations, "missing or unexpected audit records")
            for n, line in entries:
                if line == "does not depend on any axioms":
                    continue
                m = re.fullmatch(r"depends on axioms: \[(.*?)\]", line)
                require(m and set(m.group(1).split(", ")) <= LIMIT, n + " " + line)
        compare(w, env)
    print("Lean + audit PASS", len(declarations))
    for src, out in [("experiment.py", "census.json")]:
        result = run([sys.executable, "-B", src])
        require(result == (ROOT / out).read_text(), out + " differs")
        print(src, "+", out, "PASS")
    print(run(["node", "check-ui.js"]), end="")
    print("OD-02.16 PASS")


if __name__ == "__main__":
    check()

