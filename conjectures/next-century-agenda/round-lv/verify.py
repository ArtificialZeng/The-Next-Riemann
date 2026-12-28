#!/usr/bin/env python3
"""Exact finite supporting checks, not a formal proof of unrestricted conjectures."""
from verify_labels import run as labels
from verify_bottleneck import run as bottleneck
from verify_larson import run as larson
from verify_contingency import run as contingency
from verify_named import run as named
from verify_graph_spectrum import run as spectrum
from verify_density import run as density
if __name__ == "__main__":
    total=0
    for name,run in [("labeled quotient",labels),("exponential rate bottleneck",bottleneck),
                     ("Larson regrouping",larson),("contingency support",contingency),
                     ("named matroid fibers",named),("spectral kernels",spectrum),
                     ("partition density",density)]:
        n=run()
        print(f"{name}: {n:,} exact checks passed", flush=True)
        total+=n
    print(f"TOTAL: {total:,} exact checks passed.",flush=True)
