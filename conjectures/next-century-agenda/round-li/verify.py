"""Exact support checks only; proofs and external classical inputs in manuscripts."""
from shape_verify import verify as shape
from cylinder_verify import verify as cylinders
from bridge_verify import verify as bridge
from obstruction_verify import verify as obstructions
def main():
    checks={
      'Clifford, principal mark Gram and simplex':shape(),
      'Cylindrical three-window and moments':cylinders(),
      'Gaussian moving center, cone and product-flow transport':bridge(),
      'Parabolic separation, translator, warped time and sheet blocks':obstructions(),
    }
    for key,n in checks.items(): print(f'{key}: {n:,} exact assertions')
    print(f'TOTAL: {sum(checks.values()):,} exact supporting checks passed.')
    print('Finite calculations verify identities; analytic proofs and classical theorem inputs are separate. No general Chern or MCF conjecture certified.')
if __name__=='__main__':main()
