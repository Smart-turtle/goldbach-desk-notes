"""Rebuild an extracted transfer/reciprocity project under Lake's environment.

Use "lake exe cache get", then "lake env python replay.py". The optional
--source flag rebuilds the selected upstream Lean sources directly, with
versioned dependencies (such as mathlib) in the active Lake environment.
"""
from pathlib import Path
import argparse, os, sys, hashlib, shutil, subprocess, tempfile, re, json

here = Path(__file__).resolve().parent
conf = json.loads((here/"checks.json").read_bytes())
expected = {"propext", "Classical.choice", "Quot.sound"}
def axiom_rows(raw):
    rows = []
    for name, ls in re.findall(
        r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",raw):
        deps = set(re.split(r",\s*",ls.strip())) if ls.strip() else set()
        if not deps <= expected:
            raise ValueError(f"Unexpected axioms on {name}: {deps - expected}")
        rows.append((name,sorted(deps)))
    return rows

def verify(source, raw, report):
    names = re.findall(r"^#print axioms (\S+)",source.read_text(encoding="utf8"),re.M)
    rows = axiom_rows(raw)
    if not names or names != [n for n,_ in rows] or len(set(names)) != len(names):
        raise ValueError(f"Incomplete or duplicate axiom report: {source}")
    if report.is_file() and rows != axiom_rows(report.read_text(encoding="utf8")):
        raise ValueError(f"Report differs: {source}")
    print(f"OK {source.name} ({len(rows)} axiom checks)",flush=True)

def run_lean(exe, env, out, src, fn, options):
    target = out/Path(fn).with_suffix(".olean")
    target.parent.mkdir(parents=True,exist_ok=True)
    cmd = [exe,"--trust=0","-j2","--tstack=131072",*options,"-o",str(target),fn]
    print("Checking "+fn,flush=True)
    r = subprocess.run(cmd,cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    raw = r.stdout.decode("utf-8",errors="replace")
    if raw: print(raw.rstrip(),flush=True)
    if r.returncode or not target.is_file() or re.search(r"\bsorryAx\b|uses .sorry.|native_decide|\badmit\b",raw):
        raise RuntimeError("Lean check failed: "+fn)
    return raw

def main():
    os.chdir(here)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",action="store_true",help="Rebuild the pinned source subset")
    parser.add_argument("--ready",action="store_true",help="Required upstream modules already built")
    parser.add_argument("--audit",action="store_true",help="Check saved reports only, without running Lean")
    opts = parser.parse_args()
    if opts.audit:
        for fn,report in conf["reports"].items():
            if not (here/report).is_file():raise FileNotFoundError(report)
            verify(here/fn,(here/report).read_text(encoding="utf8"),here/report)
        return
    if not os.environ.get("LEAN_PATH") or not shutil.which("lean"):
        sys.exit("Run lake env python replay.py in the directory containing this file.")
    if opts.source and opts.ready: sys.exit("Choose at most one replay mode.")
    lean = shutil.which("lean")
    version = subprocess.check_output([lean,"--version"],text=True)
    if "version "+conf["version"]+"," not in version:
        sys.exit("Expected Lean "+conf["version"]+", got "+version.strip())
    print(version.strip(),flush=True)
    if not opts.ready:
        selected = json.loads((here/"source-list.json").read_bytes())
        for pkg,fn,digest in selected:
            file = here/".lake"/"packages"/pkg/fn
            b = file.read_bytes().replace(b"\r\n",b"\n")
            if hashlib.sha256(b).hexdigest()!=digest: raise ValueError("Source mismatch: "+str(file))
        print("Checked",len(selected),"upstream file hashes",flush=True)
        if not opts.source:
            subprocess.run(["lake","build",*["+"+m+":olean" for m in conf["upstream"]]],check=True)
        elif conf.get("prerequisites"):
            subprocess.run(["lake","build",*["+"+m+":olean" for m in conf["prerequisites"]]],check=True)
    with tempfile.TemporaryDirectory(prefix="torus-lean-") as tmp:
        out = Path(tmp)
        env = dict(os.environ,LEAN_PATH=str(out)+os.pathsep+os.environ["LEAN_PATH"])
        if opts.source:
            for pkg,fn,_ in selected:
                run_lean(lean,env,out,here/".lake"/"packages"/pkg,fn,conf["upstreamOptions"])
        for fn in conf["files"]:
            raw = run_lean(lean,env,out,here,fn,conf["options"])
            if fn in conf["reports"]:
                verify(here/fn,raw,here/conf["reports"][fn])

if __name__ == "__main__":
    main()
