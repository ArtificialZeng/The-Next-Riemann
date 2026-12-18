"""Run the research checks and compare stdout with the committed records."""
from pathlib import Path
import difflib
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIGHT = "conjectures/geometry-of-light"
PROJECTIONS = "conjectures/projections"
SECTIONS = "conjectures/hidden-sections"
SPHERES = "conjectures/hard-spheres"
DECOHERENCE = "conjectures/distance-and-decoherence"
LOCAL_LAW = "conjectures/local-square-root-law"
ARENA_DELIV = "conjectures/s-tier-arena/deliverables"
CASES = [
    ("10", LOCAL_LAW, "certify_06.py", "certify_06.txt"),
    ("10", LOCAL_LAW, "variance_05.py", "variance_05.txt"),
    ("10", LOCAL_LAW, "verify_07.py", "verify_07.txt"),
    ("10", LOCAL_LAW, "verify_08.py", "units_small_08.txt", "small"),
    ("10", LOCAL_LAW, "verify_09.py", "verify_09.txt"),
    ("10", LOCAL_LAW, "verify_10.py", "verify_10.txt"),
    ("10", LOCAL_LAW, "verify_11.py", "verify_11.txt"),
    ("10", ARENA_DELIV, "verify_12.py", "verify_12.txt"),
    ("10", LOCAL_LAW, "verify_13.py", "verify_13.txt"),
    ("10", LOCAL_LAW, "verify_patterns.py", "verify_patterns.txt"),
    ("09", DECOHERENCE, "verify_04.py", "replay_04.txt", "--replay"),
    ("09", DECOHERENCE, "check_obstruction.py", "check_obstruction.txt"),
    ("09", DECOHERENCE, "verify_local_entropy.py", "local_entropy.txt"),
    ("11", "conjectures/coset-counts", "verify_14.py", "verify_14.txt"),
    ("06/07", SECTIONS, "check.py", "checks.txt"),
    ("07", SECTIONS, "cube.py", "cube.txt"),
    ("08", SPHERES, "verify.py", "verify.txt"),
    ("08", SPHERES, "review-checks.py", "review-checks.txt"),
    ("01", "checks", "test.py", "results.txt", "small", "special", "extra"),
    ("03/04", LIGHT, "check.py", "checks.txt"),
    ("04", LIGHT, "stress_check.py", "stress_checks.txt"),
    ("04", LIGHT, "sharp_check.py", "sharp_checks.txt"),
    ("04", LIGHT, "coupled_check.py", "coupled_checks.txt"),
    ("04", LIGHT, "flux_check.py", "flux_checks.txt"),
    ("04", LIGHT, "propagation_check.py", "propagation_checks.txt"),
    ("05", PROJECTIONS, "verify.py", "checks.txt"),
    ("05/06", PROJECTIONS, "review.py", "review.txt"),
    ("03", "checks/gravity", "shells.py", "shells.txt"),
    ("02", "checks/light", "geometry.py", "geometry.txt"),
    ("02", "checks/light", "packet.py", "packet.txt"),
    ("arena", ARENA_DELIV, "phase_11.py", "phase_11.txt"),
    ("09/arena", ARENA_DELIV, "sidon_12.py", "sidon_12.txt"),
]


def main():
    selected = set(sys.argv[1:])
    if selected - {x for ids, *_ in CASES for x in ids.split("/")}:
        raise SystemExit("Usage: python checks/replay.py [01 ... 11 | arena]")
    failures = 0
    total = 0
    for ids, folder, script, log, *args in CASES:
        if selected and not selected.intersection(ids.split("/")):
            continue
        total += 1
        work = ROOT / folder
        result = subprocess.run(
            [sys.executable, "-P", "-B", script, *args],
            cwd=work, stdout=subprocess.PIPE
        )
        expected = (work / log).read_bytes()
        label = f"{ids} {folder}/{script}"
        if result.returncode:
            print(f"ERROR {label} (exit {result.returncode})", flush=True)
            failures += 1
        elif result.stdout != expected:
            print(f"DIFFERENCE {label}", flush=True)
            failures += 1
            delta = difflib.unified_diff(
                expected.decode().splitlines(), result.stdout.decode().splitlines(),
                fromfile=log, tofile="new output", lineterm=""
            )
            print("\n".join(delta), flush=True)
        else:
            print(f"MATCH {label}", flush=True)
    print(f"{total - failures}/{total} records reproduced byte for byte")
    return int(failures != 0)


if __name__ == "__main__":
    sys.exit(main())
