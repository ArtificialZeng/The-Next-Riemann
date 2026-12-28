#!/usr/bin/env python3
"""Round LVI exact supporting assertions, not a formal proof of general conjectures."""
from verify_chirality import run as chiral
from verify_magnetic import run as magnetic
from verify_orbital import run as orbital
from verify_higher_index import run as higher
from verify_warped import run as warped
if __name__=='__main__':
    total=0
    for name,run in [('chiral spectrum and products',chiral),('magnetic Clifford and Landau kernels',magnetic),('orbital cutoffs and secondary eta',orbital),('higher-index finite cochains',higher),('warped integrated gamma',warped)]:
        n=run()
        print(f'{name}: {n:,} exact supporting checks passed',flush=True)
        total+=n
    print(f'TOTAL: {total:,} exact supporting checks passed.',flush=True)
