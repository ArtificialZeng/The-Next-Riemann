"""Round LVII: exact supporting checks, not a formal proof of asymptotics."""
import re,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
total=0
for name in ("vandermonde_verify.py","trace_verify.py","cross_verify.py","ray_verify.py","local_verify.py"):
    s=subprocess.check_output([sys.executable,str(here/name)],text=True)
    print(s,end="")
    total+=int(re.search(r": (\d+) exact supporting checks",s).group(1))
print(f"TOTAL: {total:,} exact supporting checks")
print("Analytic proofs and classical cited theorems are in manuscripts; no finite checks prove thin-prime asymptotics.")
