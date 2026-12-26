"""Exact finite supporting examples; no proof/counterexample of EFW or AEC general form."""
from itertools import product
from fractions import Fraction
from math import comb
from collections import Counter
import random

counts = Counter()
def check(name, assertion):
    assert assertion, name
    counts[name] += 1

def a(s, t, n):
    return (t**n + s**n - 1) // s**n

for s,t in product(range(1,25), repeat=2):
    for n in range(1,21):
        v = a(s,t,n)
        check("matrix_exact_ceiling", (v-1)*s**n < t**n <= v*s**n)
        check("matrix_factor_two", v <= 2*max(Fraction(1),Fraction(t**n,s**n)))
        check("matrix_lower", v >= max(Fraction(1),Fraction(t**n,s**n)))
        for m in (1,2,5,11):
            check("matrix_submultiplicative", a(s,t,n+m) <= v*a(s,t,m))

# The ordinary-gap counterexample, perturbation, and exact state count.
for n in range(1,9):
    energies=Counter(); perturbed=Counter()
    for f in product((0,1),repeat=n):
        for b in product((0,1),repeat=n):
            E=sum(f[i]!=f[i+1] for i in range(n-1))+f[0]+sum(int(fi==0 and bi==1) for fi,bi in zip(f,b))
            energies[E]+=1
            perturbed[n*E-sum(f)]+=1  # multiply shifted energy by N
            check("nonnegative_perturbed_energy", n*E-sum(f)>=0)
    check("unique_original_ground", energies[0]==1)
    check("unit_gap_exponential_states", energies[1]>=2**n)
    check("perturbation_degeneracy", perturbed[0]>=1+2**n)
    check("state_count", sum(energies.values())==4**n)

# Exact classical diagonal stability criterion and the extremal on-site witness.
# Random finite diagonal energies, not asserted to be local Hamiltonians.
rng=random.Random(20261226)
eps=Fraction(1,4); gap=Fraction(1,2)
for n in range(1,6):
    states=list(product((0,1),repeat=n)); x0=(0,)*n
    for _ in range(25):
        energy={x: Fraction(rng.randrange(1,40),4) for x in states}
        energy[x0]=Fraction(0)
        must_stable=all(energy[x]>=gap+2*eps*sum(x) for x in states if x!=x0)
        # Every extremal diagonal on-site perturb favors a mask of differing bits
        min_gap=min(energy[x]-2*eps*sum(x) for x in states if x!=x0)
        check("classical_exact_stability", must_stable==(min_gap>=gap))
        for x in states:
            if x==x0:continue
            # v_i(1)=-eps, v_i(0)=eps at sites x_i=1. Zero elsewhere.
            V=lambda y:sum(((-eps if yi else eps) if xi else 0) for xi,yi in zip(x,y))
            check("onsite_witness", energy[x]+V(x)-V(x0)==energy[x]-2*eps*sum(x))

for n in range(1,21):
    for q in range(2,6):
        check("commuting_defect_count", sum(comb(n,j)*(q-1)**j for j in range(n+1))==q**n)

for name,value in sorted(counts.items()):
    print(f"{name}: {value}")
print(f"TOTAL: {sum(counts.values())} exact checks passed.")
