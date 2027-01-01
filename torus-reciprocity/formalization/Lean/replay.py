"""Compile the local files in dependency order under 'lake env python replay.py'."""
from pathlib import Path
import os, shutil, subprocess as sp, sys, re, tempfile
root = Path(__file__).resolve().parent
os.chdir(root)
modules = [
    "FiniteGroupTateCohomology/Norm",
    "FiniteGroupTateCohomology/Basic",
    "NormBridge",
    "Cycle",
    "LocalTransfer",
    "PrincipalUnits",
    "KernelBox",
    "RestrictedKernel",
    "TransferCompat",
    "WeilDescent",
    "NormTransfer",
    "FrozenPoints",
    "Uniformizer",
    "FrozenFrob",
    "ValueRange",
    "ValuedBox",
    "Adelic",
    "Assembly",
    "FrozenReduction",
    "Verify"
]
lean = shutil.which("lean")
if not lean or not os.environ.get("LEAN_PATH"):
    sys.exit("Please run lake env python replay.py in this directory.")
version = sp.check_output([lean, "--version"], text=True)
print(version, flush=True)
if "version 4.36.0" not in version:
    sys.exit("This package is pinned to Lean 4.36.0.")
with tempfile.TemporaryDirectory(prefix="torus-replay-") as output:
    env = dict(os.environ, LEAN_PATH=str(output)+os.pathsep+os.environ["LEAN_PATH"])
    for m in modules:
        target = Path(output)/(m+".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        cmd = [lean, "--trust=0", "-j2", "--tstack=131072", "-DrelaxedAutoImplicit=false",
               "-o", str(target), m+".lean"]
        print("Checking "+m, flush=True)
        r = sp.run(cmd, env=env, stdout=sp.PIPE, stderr=sp.STDOUT)
        data = r.stdout.decode("utf-8", errors="replace")
        if data:
            print(data, end="" if data.endswith("\n") else "\n", flush=True)
        if r.returncode or not target.exists() or re.search(r"sorryAx|uses .sorry.|native_decide|\badmit\b",data):
            sys.exit("Failed: "+m)
        if m=="Verify":
            queries = (root/"Verify.lean").read_text(encoding="utf-8").count("#print axioms ")
            lists = re.findall(r"depends on axioms: \[([^\]]*)\]", data)
            if len(lists)!=queries or any(set(v.split(", ")) - {"Quot.sound","Classical.choice","propext"} for v in lists):
                sys.exit("Check the axiom report manually.")
            print("OK", len(lists), "axiom checks")
