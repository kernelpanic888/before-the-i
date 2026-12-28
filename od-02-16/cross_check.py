from collections import Counter
import subprocess
from experiment import test_cases, check


def compare(work, env):
    tests = list(test_cases())
    (work / "cases.txt").write_text("".join(case+"\n" for case,_ in tests))
    proc = subprocess.run(["lean","-DwarningAsError=true","--run","Cross.lean","cases.txt"],
                          cwd=work,env=env,capture_output=True,text=True)
    check(proc.returncode==0, proc.stderr, proc.stdout[:400])
    got = proc.stdout.splitlines()
    check(len(got)==len(tests), len(got), len(tests))
    counts = Counter()
    for (case, expected),actual in zip(tests,got):
        check(expected==actual, case, expected, actual)
        counts[case[0]] += 1
    print("Lean / Python PASS", len(got), "cases:", counts["A"], "+", counts["B"],
          "partial tables,", counts["C"], "cycles and deletions,",counts["D"],"controls")
