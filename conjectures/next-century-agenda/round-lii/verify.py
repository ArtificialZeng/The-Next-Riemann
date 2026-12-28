"""Standard-library exact support only; manuscripts contain proofs."""
from commuting_verify import verify as commuting
from theta_verify import verify as theta
from gluing_verify import verify as gluing
from tradeoff_verify import verify as tradeoff
def main():
    checks={'Clifford/quaternion lifts, Hilbert symbols and complete rank-four enumeration':commuting(),
            'Theta-shell moments and exact pullback/ideal lattices':theta(),
            'Joint rational isotypic gluing and metric/genus calibration':gluing(),
            'Capacity, cyclotomic marked Gram and ancillary trace boundaries':tradeoff()}
    for k,n in checks.items(): print(f'{k}: {n:,} exact assertions passed')
    print(f'TOTAL: {sum(checks.values()):,} exact supporting checks passed.')
    print('No finite test certifies the unproved general JASR, Lehmer or packing conjectures.')
if __name__=='__main__':main()
