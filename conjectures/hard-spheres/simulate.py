"""Reproduce the separate deterministic mechanics experiment."""
from pathlib import Path
from subprocess import run
import sys
ROOT = Path(__file__).resolve().parent
out = ROOT / "runs"
out.mkdir(exist_ok=True)
cases = [(256,1,300,9411,1.6), (1024,1,196,9412,1.6), (4096,1,110,9413,1.6),
         (256,16,110,9441,1.1), (1024,32,90,9442,1.1), (4096,64,50,9443,1.1)]
if __name__ == "__main__":
    run(["clang++","-std=c++17","-O3","-ffp-contract=off",str(ROOT/"spheres.cpp"),"-o",str(ROOT/"spheres")], check=True)
    for i,args in enumerate(cases):
        target=out/f"run{i}"
        print(args,flush=True)
        with target.with_suffix(".csv").open("w") as stdout, target.with_suffix(".log").open("w") as stderr:
            run([str(ROOT/"spheres"),*map(str,args)],stdout=stdout,stderr=stderr,check=True)
