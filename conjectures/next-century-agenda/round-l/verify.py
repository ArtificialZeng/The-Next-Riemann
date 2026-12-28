"""Exact finite certificates for Round L, not verification of open conjectures."""
from jasr_verify import verify as jasr
from cssc_verify import verify as cssc
from strategy_verify import verify as strategy
from quaternionic_heat_certificate import verify_quaternionic_heat, verify_cayley_heat

def main():
    results = {
        'BSP quaternionic m=3,4,5 and split rank-three packet': verify_quaternionic_heat(),
        'BSP exceptional Cayley plane': verify_cayley_heat(),
        'JASR critical pullback fibers and moments': jasr(),
        'CSSC dihedral determinants and sharp Jordan slice': cssc(),
        'Strategy exact lattice and warped slice identities': strategy(),
    }
    for name, n in results.items():
        print(f'{name}: {n:,} exact supporting checks pass')
    print(f'TOTAL: {sum(results.values()):,} exact supporting checks')
    print('These check finite rational/algebraic certificates; external classical theorems and infinite proofs appear in the manuscripts.')
if __name__=='__main__':
    main()
