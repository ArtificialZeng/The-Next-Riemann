"""Predeclared extension after viewing the first six groups. Uses new seeds."""
from simulate import ROOT, out
from subprocess import run
extra=[(16384,1,34,197906,1.65),(16384,128,24,197907,1.1)]
if __name__=='__main__':
    for i,args in enumerate(extra,start=6):
        print(args,flush=True)
        target=out/f"run{i}"
        with target.with_suffix(".csv").open("w") as stdout,target.with_suffix(".log").open("w") as stderr:
            run([str(ROOT/"spheres"),*map(str,args)],stdout=stdout,stderr=stderr,check=True)
