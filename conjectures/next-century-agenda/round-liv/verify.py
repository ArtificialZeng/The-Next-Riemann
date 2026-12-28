"""Round LIV exact supporting arithmetic and finite model checks; no PDE proof formalization."""
import verify_shear,verify_landau,verify_contact,verify_history,verify_plasma,verify_compatibility
def main():
    total=0
    for name,module in [
        ("Shear Fisher, angular ignition, hypocoercive coefficients",verify_shear),
        ("Landau tensors, Gaussian moments and grazing exponents",verify_landau),
        ("Contact-coating bounds and cyclic exclusion marks",verify_contact),
        ("Exact finite collision histories and correlation generators",verify_history),
        ("OU propagators, Hermite, echo and relativistic field jets",verify_plasma),
        ("Relativistic/classical collision energy compatibility",verify_compatibility),
    ]:
        n=module.run()
        print(f"{name}: {n:,}")
        total+=n
    print(f"TOTAL EXACT SUPPORTING CHECKS: {total:,}")
if __name__=='__main__':main()
