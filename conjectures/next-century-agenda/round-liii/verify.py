"""Round LIII: exact supporting arithmetic, not formal verification of Floer analysis."""
import verify_zero_visit, verify_radial, verify_split, verify_continuation, verify_local_response

def main():
    modules=(
        ("Zero-visit rank reconstruction and normalization",verify_zero_visit),
        ("Radial shell resonance, action gaps, exact rank counts",verify_radial),
        ("Split Floer tensor/Morse differential and threshold",verify_split),
        ("Coherent marked diagrams and monotone CW inclusions",verify_continuation),
        ("Actual finite-horizon local response arithmetic",verify_local_response),
    )
    total=0
    for name,mod in modules:
        n=mod.run()
        print(f"{name}: {n:,}")
        total+=n
    print(f"TOTAL EXACT SUPPORTING CHECKS: {total:,}")
if __name__=="__main__":
    main()
