"""Round LVIII exact algebraic certificates, not formal verification of infinite proofs."""
import re,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
total=0
for name in ("tensor_verify.py","surface_verify.py","dodeca_verify.py","quaternion_axis_verify.py","holonomy_verify.py","spectral_verify.py"):
    s=subprocess.check_output([sys.executable,str(here/name)],text=True)
    print(s,end="")
    total+=int(re.search(r": (\d+) exact supporting checks",s).group(1))
print(f"TOTAL: {total:,} exact supporting checks")
print("All mathematical counts are finite algebraic certificates; the infinite statements follow from the manuscripts and explicitly credited classical results.")
# Editorial invariant: master table first in both languages and all 3 overviews,
# with identical ordered IDs. Do not freeze the number of future items.
root=here.parents[2]
files=[root/"README.md",here.parent/"README.md",here.parent/"README.zh.md"]
ids=[]
for f in files:
    s=f.read_text()
    archive=s.index("<details>")
    front=s[:archive]
    seq=re.findall(r"^\| ((?:M|S|R)\d+) \|",front,re.M)
    assert len(seq)==len(set(seq))
    assert seq[:11]==[f"M{i}" for i in range(1,12)]
    assert set(f"S{i}" for i in range(1,21))<=set(seq)
    assert set(f"R{i}" for i in range(1,18))<=set(seq)
    ids.append(seq)
assert ids[0]==ids[1]==ids[2]
print(f"Editorial register: {len(ids[0])} ordered rows, identical across all three first-position tables.")
