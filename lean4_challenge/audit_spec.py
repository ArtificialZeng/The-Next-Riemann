#!/usr/bin/env python3
"""Integrity and optional independent kernel-axiom audit of the specification."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent
CHALLENGE = ROOT / "NextRiemannChallenge/Challenge.lean"
SANITY = ROOT / "NextRiemannChallenge/SanityCheck.lean"
AUDIT = ROOT / "NextRiemannChallenge/Audit.lean"
QPCP = ROOT / "NextRiemannChallenge/QuantumPCP.lean"
QPCP_SANITY = ROOT / "NextRiemannChallenge/QuantumPCPSanity.lean"
POLY = ROOT / "NextRiemannChallenge/PolyUFZTFImplications.lean"
SCHINZEL = ROOT / "NextRiemannChallenge/PolyUFZTFToSchinzelH.lean"
QLPE = ROOT / "NextRiemannChallenge/QLPEImplications.lean"
EF = ROOT / "NextRiemannChallenge/ExtendedFregeCompleteness.lean"
PS = ROOT / "NextRiemannChallenge/ProofSystemFoundations.lean"
COMP = ROOT / "NextRiemannChallenge/NativeTM2Composition.lean"
PRIM = ROOT / "NextRiemannChallenge/NativeTM2Primitives.lean"
TREE = ROOT / "NextRiemannChallenge/TreeHilbertSemantics.lean"
INF = ROOT / "NextRiemannChallenge/NativeTM2Inference.lean"
LOOP = ROOT / "NextRiemannChallenge/NativeTM2BoundedLoop.lean"
PIPE = ROOT / "NextRiemannChallenge/NativeTM2TreePipeline.lean"
NEW_MODULES = (
    "NativeTM2Headers", "NativeTM2Packet", "NativeTM2Register", "NativeTM2StateParser",
    "NativeTM2MPBranch", "NativeTM2Dispatch", "OptimalProofSystem", "OptimalProofSystemSanity",
    "CampaignXIXPhaseOne",
    "CampaignXXPhaseOne",
    "CampaignXXIPhaseOne",
    "CampaignXXIIPhaseOne",
    "CampaignXXIIIPhaseOne",
    "CampaignXXIVPhaseOne",
    "CampaignXXVPhaseOne",
    "CampaignXXVIPhaseOne",
    "CampaignXXVIIPhaseOne",
    "CampaignXXVIIPhaseTwo",
    "CampaignXXVIIPhaseThree",
    "TwoDefectNormalForm", "TwoDefectNormalFormSanity",
    "CampaignXXVIIIPhaseOne", "CampaignXXVIIIPhaseTwo", "CampaignXXVIIIPhaseThree",
    "ThreeComplementCurrent", "ThreeComplementCurrentSanity", "ThreeComplementCurrentRefutation",
    "CampaignXXIXPhaseOne", "CampaignXXXPhaseOne", "CampaignXXXIPhaseOne", "CampaignXXXIPhaseTwo", "CampaignXXXIPhaseThree", "CutLocalizedFiveFlow", "CutLocalizedFiveFlowSanity",
    "CampaignXXXIIPhaseOne", "CampaignXXXIIPhaseTwo", "CampaignXXXIIPhaseThree", "AlternatingSeamCover", "AlternatingSeamCoverSanity", "CampaignXXXIIIPhaseOne", "CampaignXXXIVPhaseOne", "CampaignXXXIVPhaseTwo", "CampaignXXXIVPhaseThree",
)
NEW_FILES = {name: ROOT / f"NextRiemannChallenge/{name}.lean" for name in NEW_MODULES}
OPT = NEW_FILES["OptimalProofSystem"]
LICENSE = ROOT / "THIRD_PARTY_LICENSE_APACHE_2_0.txt"
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|sorryAx|native_decide|ofReduceBool|trustCompiler|unsafe|implemented_by|extern)\b")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "admissible_twin_primes", "not_admissible_consecutive", "admissible_landau",
    "schinzel_implies_twin_primes", "schinzel_implies_landau_n2_plus_1",
    "odd_zeta_indep_implies_zeta3_transcendental", "odd_zeta_indep_implies_zeta5_transcendental",
    "intSLP_repeated_squaring", "qlpe_implies_factorial_lower_bound", "efrege_sound",
    "goldbach_four", "goldbach_six", "goldbach_eight", "goldbach_ten",
    "liouville_multiplicativity", "liouville_small_values",
    "boolCircuit_two_clique", "boolCircuit_wire_reuse", "efrege_identity",
    "rota_one", "rota_two", "polyPartition_at_one", "efrege_not_bot",
    "qlpe_factorial_log_bound", "qlpe_factorial_superpolylog",
    "Formula.bounded_mono", "Formula.eval_congr", "Formula.bounded_equiv",
    "Formula.eval_equiv", "FregeRule.sound", "ExtendedFrege.bounds",
    "ExtendedFrege.model_extension", "rota_pair",
    "efrege_ex_falso", "efrege_dne", "efrege_uses_extend",
    "polyUFZTF_implies_simultaneous_prime_powers",
    "not_primePolynomialFamily_nonprimitive", "not_primePolynomialFamily_reducible",
    "boolCircuit_zero_clique", "boolCircuit_one_clique",
    "prime_powers_of_polyPartition_zero_ne",
    "integer_polynomial_eval_eventually_ge_two",
    "primePolynomialFamily_eval_eventually_ge_two",
    "primePolynomialFamily_twin",
    "twin_pairwise_nonassociate",
    "primePolynomialFamily_landau",
    "polyUFZTF_implies_twin_prime_powers",
    "polyUFZTF_implies_landau_prime_powers",
    "multiPointChowla_of_Icc",
    "Formula.exists_bounded",
    "cliqueLowerBound_nondegenerate",
}

QPCP_REQUIRED = {
    "rational_projectors_contractions", "projectors_common_kernel_zero",
    "projector_mean_energy_exact", "projector_ham_energy_exact",
    "projector_ham_arbitrarily_small", "projector_ham_no_normalized_zero",
    "hamEnergy_bounds", "complex_hamiltonian_contraction", "normSq_fibers",
    "encode_injective", "encode_length_le", "encode_length_ge_n",
    "encode_length_ge_terms", "lh_identity_polytime", "yes_no_disjoint",
    "zeroLH_valid", "zeroLH_yes", "identityLH_valid", "identityLH_no",
    "yes_iff_complex", "no_iff_complex", "bitUnframe_frame", "qubitWords_complete",
    "termEnergy_matrix", "extendedMatrix_symmetric",
}

POLY_REQUIRED = {
    "zero_free_disk_polynomial_ratio", "primeFactors_card_log_bound",
    "primeExponent_sublog", "primeExponent_zero_iff",
    "partitionPolynomial_eval_zero", "polyUFZTF_powerCount_lower",
    "properPowerCount_le", "square_add_one_ne_square",
    "square_add_one_bad_bound", "linear_bad_bound",
    "familyCount_transfer", "positive_associated_eq", "prime_family_dedup",
    "polyUFZTF_implies_dickson", "polyUFZTF_implies_twin_primes",
    "polyUFZTF_implies_landau_n2_plus_1",
    "affine_family_primeCount_toNat_lower", "polyUFZTF_landau_primeCount_lower",
    "external_landau_count_countermodel", "external_landau_count_exceeds_square_root",
}

SCHINZEL_REQUIRED = {
    "int_irreducible_rat_map", "rat_map_sub_pow_ne_zero", "rat_intersection_card_le",
    "nonmonic_cubic_irreducible", "nonmonic_cubic_family", "nonmonic_cubic_admissible",
    "nonmonic_cubic_ne_rational_power", "nonmonic_cubic_primeCount_lower",
    "rootDerivPoly_degree", "root_iteratedDeriv_eq", "root_derivative_inverse_bound",
    "root_taylor_absolute", "interpolate_lattice_exact", "short_interval_power_card_le",
    "polynomial_natAbs_eventually_injective", "high_exponent_proper_power_bound",
    "short_window_scale", "card_block_cover_le", "fixedExponentCount_from_local",
    "polynomial_fixed_power_saving", "polynomial_properPowerCount_saving",
    "polyUFZTF_schinzel_primeCount_lower", "polyUFZTF_implies_schinzelH",
    "degree_one_low_exponents_empty", "negative_small_value_example",
    "negative_small_value_deletion", "quadratic_landau_general_deletion",
}

QLPE_REQUIRED = {
    "dyadicPrimes_mem_iff", "dyadicPrimes_nonempty", "qlpe_half_nondivisors",
    "qlpe_inverse_threshold", "qlpe_factorial_inverse", "qlpe_primorial_inverse",
    "qlpe_lcm_inverse", "qlpe_factorial_primorial_lcm_lower", "qlpe_half_equality_witness",
    "intSLP_synthesize", "intSLP_synthesize_log_bound", "intSLP_register_magnitude",
    "intSLP_eval_magnitude", "intSLP_factorial_upper", "fermatProductSLP_factor",
    "fermat_four_prime_factors", "intPolySLP_degree", "intPolySLP_specialize_eval",
    "consecutive_linear_factors_dvd", "consecutive_roots_factorial_dvd_eval_int",
    "exists_nonzero_eval_above", "intPolySLP_factorial_multiple_witness",
    "qlpe_consecutive_root_polyslp_lower", "qlpe_consecutive_root_polyslp_superpolylog",
    "qlpe_ultimate_cover_superpolylog", "qlpe_small_prime_witness",
    "intSLP_modRegisters_eq", "intSLP_modEval_zero_iff_dvd", "qlpe_modular_zero_test",
    "specializationTrapSLP_nonzero_and_roots",
}

EF_REQUIRED = {
    "hilbert_deduction", "hilbert_deduction_iff", "hilbert_ex_falso", "hilbert_dne",
    "hilbert_to_plain_proof", "plainFrege_to_extended", "plainFrege_to_efProof",
    "hilbert_deduction_efProof", "hilbert_replay_context", "hilbert_deduction_replay_context",
    "hilbert_eval_signed", "hilbert_cases", "hilbert_literal_elimination",
    "hilbert_complete", "efrege_complete", "efrege_sound_and_complete",
    "extendedFregeLowerBound_iff_nonvacuous",
    "extendedFregeLowerBound_implies_plain", "extendedFregeLowerBound_implies_plain_nonvacuous",
    "hilbert_sound_and_complete_finite", "plainFrege_sound_and_complete",
    "boolGate_formula_eval", "tseitinGateBody_bounded", "tseitin_extendedFrege",
    "tseitin_length", "tseitin_total_size", "tseitin_wire_iff",
    "tseitin_model_exists", "tseitin_model_unique", "tseitinModel_satisfies",
    "tseitinModel_unique_normalized", "extendedFrege_outside_bound_not_unique",
    "boolCircuit_treeFormula_eval", "boolCircuit_treeFormula_bounded",
    "repeatedConjCircuit_tree_size_exact", "repeatedConjCircuit_tseitin_size_exact",
    "repeatedConjCircuit_tseitin_compression",
}

PS_REQUIRED = {
    'tm2_stepAux_length_bound',
    'tm2_exists_step_length_bound',
    'tm2_iterate_length_bound',
    'tm2_output_length_bound',
    'tm2_polytime_encoded_output_length_bound',
    'tm2_polytime_output_length_bound',
    'tm2_polytime_encoded_output_power_bound',
    'finite_reachable_symbols',
    'empty_encoding_accepts_every_function',
    'empty_bit_encoding_not_injective',
    'encodeFormula_injective',
    'encodeFormula_exact_length',
    'encodeFormula_length_bound',
    'encodeFormula_unbounded_variable_index',
    'encodeFormulaList_injective',
    'efrege_binary_record_bit_width_bound',
    'decodeFormula_iff',
    'checkFregeRule_iff',
    'checkPlainFrege_iff',
    'parsedProofOutput_sound',
    'parsedProofOutput_complete',
    'decodePlainCertificate_iff',
    'encodePlainCertificate_injective',
    'rawFregeCandidate_sound',
    'rawFregeCandidate_complete',
    'rawFregeCandidate_invalid_bottom',
    'rawFregeCandidate_valid_axiom',
    'polybounded_proofs_simulate_native',
    'native_translation_implies_length_simulation',
    'constWordOutputs_steps',
    'Pconst_sound',
    'Pconst_incomplete',
    'Pconst_native_time',
    'Pbad_unsound',
    'Pbad_native_time',
    'Pchain_native_time',
    'Pchain_sound',
    'Pchain_incomplete',
    'Pchain_replicate_injective',
    'Pchain_bit_distinct',
    'no_length_optimal_implies_no_polybounded',
    'no_length_optimal_implies_no_native_poptimal',
    'decodePlainCertificate_reject_trailing',
    'decodeNatBinaryPrefix_reject_noncanonical_zero',
    'decodeFormula_reject_unused_tag',
}

PRIM_REQUIRED = {
    'comp_empty_actual',
    'comp_heterogeneous_alphabet',
    'composition_clock_majorant',
    'reverse_shape_native',
    'reverse_twice_native',
    'prefixShapeOK_iff',
    'prefixShapeOK_native_clock',
    'framedDigitsOK_iff',
    'framedDigitsOK_native_time',
    'encodeRawPair_injective',
    'rawPairEqual_iff',
    'rawPairEqual_native_time',
    'duplicateWord_native_clock',
    'native_reverseMap_clock',
    'native_mapWord_clock',
    'formulaEncoding_native_recognizer',
    'rawFormulaOK_decode_iff',
    'rawFormulaOK_reject_trailing',
    'reverse_formula_native',
    'syntax_recognition_not_tautology_check',
    'rawFormulaOK_iff',
    'rawFormulaOK_native_time',
}

TREE_REQUIRED = {
    'treeHilbertCandidate_sound',
    'treeHilbertCandidate_complete',
    'treeHilbertSerializedCandidate_eq',
    'treeHilbertSerializedRun_all_workspace',
    'treeHilbertSerializedRun_iterate',
    'treeHilbertSerializedOrbit_polynomial',
    'treeHilbertSerializedCandidate_sound',
    'treeHilbertSerializedCandidate_complete',
}

INF_REQUIRED = {
    'rawFormulaSplit_iff',
    'rawFormulaSplit_decode',
    'splitRawPacket_native',
    'splitNativeRev_clock',
    'splitRawPacket_success_iff',
    'splitRawPacket_failure_iff',
    'splitRawPacket_preserves_suffix',
    'emitAx1_hilbert',
    'emitAx2_hilbert',
    'emitAx3_hilbert',
    'emitAx1_empty_invalid_witness',
    'rawMP_canonical_pair',
    'rawMP_mismatch',
    'mpPairFormula_sound',
    'encodeMPPair_injective',
    'rawMP_malformed_boundary',
    'rawFormulaGuard_exact',
    'rawFormulaGuard_valid',
    'finishPacket_hit',
    'finishPacket_bad_suffix',
    'finishPacket_native_time',
    'stripFinalHeader_native_time',
}

LOOP_REQUIRED = {
    'NativeLoop.boundedIterate_native',
    'NativeLoop.boundedIterate_native_clock',
    'NativeLoop.linear_workspace_native_clock',
    'NativeLoop.splitFuel_length',
    'NativeLoop.iterateRaw_encode',
    'bounded_reverse_native',
    'unary_duplicate_exponential',
    'unary_duplicate_not_native_polytime',
}

PIPE_REQUIRED = {
    'treeHilbertInitWord_explicit',
    'treeHilbertLoopInit_eq',
    'treeHilbert_pipeline_eq',
    'treeHilbertCandidate_native_of_pipeline',
    'treeHilbertLoop_native_clock_of_step',
    'treeHilbertInitialize_clock',
    'treeHilbertFinalState_split_iff',
    'treeHilbertFinishViaSplit_eq',
    'treeHilbertFinishWord_native',
    'treeHilbertCandidate_native_of_step',
}

TARGETS = {
    "SchinzelH", "PolyUFZTF", "StrongGoldbach", "MultiPointChowla",
    "OddZetaAlgebraicIndependence", "QLPE", "CliqueLowerBound",
    "ExtendedFregeLowerBound", "RotaBasisConjecture",
}

def require(condition, message):
    if not condition:
        raise SystemExit("FAIL: " + message)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--kernel", action="store_true",
                   help="Run the pinned Lean axiom audit after lake build.")
    args = p.parse_args()
    challenge = CHALLENGE.read_text()
    n = len(challenge.splitlines())
    require(n == 185 and n < 300, f"frozen Challenge.lean has {n} lines (expected 185)")
    require(hashlib.sha256(CHALLENGE.read_bytes()).hexdigest() ==
            "f1961be61706d6ff80a7631578ac3d7082f92abe2bc5d7f6b320c196701c4b78", "frozen Challenge.lean differs")
    require(hashlib.sha256(SANITY.read_bytes()).hexdigest() ==
            "502d34f2985a371d9cea1923022b74a17d0b562d2bc9b80176970b522317e3a6", "frozen SanityCheck.lean differs")
    require(hashlib.sha256(QPCP.read_bytes()).hexdigest() ==
            "955d073213df94d8910abf762368348b44a6a5ece42a213f3336ae704ffaf382", "frozen QuantumPCP.lean differs")
    require(hashlib.sha256(QPCP_SANITY.read_bytes()).hexdigest() ==
            "718c70de6ff4a9f28ed0d51395405bb51837638f013617d0ad3e66d79f687038", "frozen QuantumPCPSanity.lean differs")
    require(hashlib.sha256(POLY.read_bytes()).hexdigest() ==
            "309e1f6523aeb581d6d3e9ccbd97a6cddb23ad058c054186807f514dad800667", "frozen PolyUFZTFImplications.lean differs")
    require(hashlib.sha256(SCHINZEL.read_bytes()).hexdigest() ==
            "aafee1684ed56195e3cccddd0e3426beab8082eddcc683e262cec0fa658fd24a", "frozen PolyUFZTFToSchinzelH.lean differs")
    require(hashlib.sha256(QLPE.read_bytes()).hexdigest() ==
            "2a7e64afcc50fb9d332941cec5a870ffde7463b199437f41893bf62ac0d7cb70", "frozen QLPEImplications.lean differs")
    require(hashlib.sha256(EF.read_bytes()).hexdigest() ==
            "c15d01d37e16b68c0d58d1f2db60f74672949510625cb9c0f55c65e94f8fd0f0", "frozen ExtendedFregeCompleteness.lean differs")
    require(hashlib.sha256(PS.read_bytes()).hexdigest() ==
            "04ffb6afe13ec0dd49fc0a1f188dfa4348c69ff8d53b15421b98f6026e476da7", "frozen ProofSystemFoundations.lean differs")
    require(hashlib.sha256(COMP.read_bytes()).hexdigest() ==
            "38ea31f4290e349c7e4c73567b1bd31363134a3af1e1e6e7e363abd558ddc582", "frozen NativeTM2Composition.lean differs")
    require(hashlib.sha256(PRIM.read_bytes()).hexdigest() ==
            "3bf9e516d7c16a2eeaed559a0447090e1002075761dc99f7c64d42dde4218a43", "frozen NativeTM2Primitives.lean differs")
    for path, digest in (
        (TREE, "a24453963e92151c69fff8c16c10a72fb00fa072cf274969cdd3528cddfb4784"),
        (INF, "2cafe4fba69fe88127a9d80c8cb272638040d008e648858db4756339bc32ba52"),
        (LOOP, "c7732d41ebdc6a010bea3bf0f24b841b994d5a2c814d21825d862c548d954b67"),
        (PIPE, "8e9b9b58a7c7aab8bf99b9f9d0f26934fbe2b06cb2294e67065968c03c70ce14"),
    ):
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest,
                f"frozen {path.name} differs")
    for module, digest in (
        ("NativeTM2Headers", "60c275036c88d1ae25a9b083348c2cb492abe172223b46af556d401b13fab696"),
        ("NativeTM2Packet", "ea597ac082793a3f0dfd7c94932989c4740a92781a0b0fe463fcd2bb56899fbc"),
        ("NativeTM2Register", "93683cc30a61e18fcba0ee9f02c0b5393b3b8b61e66d84587a1ca611e089106a"),
        ("NativeTM2StateParser", "dae384551c6dc29d36af1a4566cdce6f56384ec9d794c1c9ea215f04e100a61c"),
        ("NativeTM2MPBranch", "003a1fd8d2014b80ee871d54264f7c69eb15ab3cb1017a19391ff7574835244d"),
        ("NativeTM2Dispatch", "3b407311aaca6fe02b075cca5ecd619c01823fc1f83092dd06d2167985860893"),
        ("OptimalProofSystem", "e38d3aa819f332ebcec9d2d10fb9cd3b3a8413e93db592d876b73c866d4c615c"),
        ("OptimalProofSystemSanity", "3b1029852888599c3e09f88b6e791ca5c06acb23ddcef268eb98252622531636"),
    ):
        require(hashlib.sha256(NEW_FILES[module].read_bytes()).hexdigest() == digest,
                f"frozen {module}.lean differs")
    require(hashlib.sha256(NEW_FILES["CampaignXIXPhaseOne"].read_bytes()).hexdigest() ==
            "c2c08aedce8c73ce8c9ea1b64b5e353c837b12a3c20dc30a21613765ce0a4c41", "frozen CampaignXIXPhaseOne.lean differs")
    require(hashlib.sha256(NEW_FILES["CampaignXXPhaseOne"].read_bytes()).hexdigest() ==
            "bc7e9afc5bc76635318d3be18a6a42ad5b20d4e36ff5792e4785946b56268d90", "frozen CampaignXXPhaseOne.lean differs")
    require(hashlib.sha256(NEW_FILES["CampaignXXIPhaseOne"].read_bytes()).hexdigest() ==
            "c65245c034e50f0b0c9eb02e7a7f6fb085d4e03cd389e41dbf43507a91f9edab", "frozen CampaignXXIPhaseOne.lean differs")
    require(hashlib.sha256(NEW_FILES["CampaignXXIIPhaseOne"].read_bytes()).hexdigest() ==
            "359f291b9227f4701afe5c08d8c905c397ea3ca1b9f2d19aa2b45e986692b7d8", "frozen CampaignXXIIPhaseOne.lean differs")
    require(hashlib.sha256(NEW_FILES["CampaignXXIIIPhaseOne"].read_bytes()).hexdigest() ==
            "0222be9f0395c231928c379c3e06228525c5046ac933b44c529dc044cc78e16f", "frozen CampaignXXIIIPhaseOne.lean differs")
    require(hashlib.sha256(NEW_FILES["CampaignXXIVPhaseOne"].read_bytes()).hexdigest() ==
            "efa4e1917272e79585f8f273bfdf8319b1400bf12b2d1a7fec65976d8cc1a91f", "frozen CampaignXXIVPhaseOne.lean differs")
    require(hashlib.sha256(NEW_FILES["CampaignXXVPhaseOne"].read_bytes()).hexdigest() ==
            "f9e2eaea992f9e1b57995858a9be813b59f03c85f4c8885f5767fab2e26dd035", "frozen CampaignXXVPhaseOne.lean differs")
    require(hashlib.sha256(NEW_FILES["CampaignXXVIPhaseOne"].read_bytes()).hexdigest() ==
            "5d968ae51e6db467a0a11d99a2bc573dc3898b1f9aaf73c6acd2c165f242ffbd", "frozen CampaignXXVIPhaseOne.lean differs")
    require(hashlib.sha256(NEW_FILES["CampaignXXVIIPhaseOne"].read_bytes()).hexdigest() ==
            "5d8beddf3084688f5091a6b64ff5fdbc13a091c4128e5aba1b2b448b41bf5a45", "frozen CampaignXXVIIPhaseOne.lean differs")
    require(hashlib.sha256(NEW_FILES["CampaignXXVIIPhaseTwo"].read_bytes()).hexdigest() ==
            "169967c94a91e584d7af95791fc9d0b4e119b087a77c04ae6895395b01b70e2d", "frozen CampaignXXVIIPhaseTwo.lean differs")
    require(hashlib.sha256(NEW_FILES["CampaignXXVIIPhaseThree"].read_bytes()).hexdigest() ==
            "6c7ec02ff3ae38a46db912ac9b6dca4164f1e079d5f05f34c5014144c17b9e34", "frozen CampaignXXVIIPhaseThree.lean differs")
    require(hashlib.sha256(NEW_FILES["TwoDefectNormalForm"].read_bytes()).hexdigest() ==
            "8adeab2133a6197c5b6278b08291836beaaf1dde5ad59da5637ad3829e3b7f8f", "frozen TwoDefectNormalForm.lean differs")
    require(hashlib.sha256(NEW_FILES["TwoDefectNormalFormSanity"].read_bytes()).hexdigest() ==
            "cd0941fc1aa64e51297c0dbe3aabd075e597bc0db2ea5474d882b4daf8eb58a7", "frozen TwoDefectNormalFormSanity.lean differs")
    require(hashlib.sha256(NEW_FILES["CampaignXXVIIIPhaseOne"].read_bytes()).hexdigest() ==
            "fd5209a72ffbdc79b5546090965fd8da9fb7f9698469512684a211bee66b59bf", "frozen CampaignXXVIIIPhaseOne.lean differs")
    require(hashlib.sha256(NEW_FILES["CampaignXXVIIIPhaseTwo"].read_bytes()).hexdigest() ==
            "b5adc8174b7d50040e6ea200a811b9a6e9b0c7910ffc6e243a449a3aa5188557", "frozen CampaignXXVIIIPhaseTwo.lean differs")
    require(hashlib.sha256(LICENSE.read_bytes()).hexdigest() ==
            "a35ef45b0cfb4ae5808bef8a3ee8e470fd1db762d866dca557251c91b03d8321", "third-party license differs")
    qpcp = QPCP.read_text()
    qn = len(qpcp.splitlines())
    require(qn == 116 and qn < 250, f"frozen QuantumPCP.lean has {qn} lines (expected 116)")
    require(re.search(r"^def HamiltonianQuantumPCP : Prop :=", qpcp, re.M),
            "missing companion proposition")
    require("Turing.TM2ComputableInPolyTime encode encode f" in qpcp,
            "missing native uniform polynomial-time reduction")
    definitions = set(re.findall(r"^def\s+(\w+)\s*:\s*Prop\s*:=", challenge, re.M))
    require(TARGETS == definitions, "target proposition register differs: " + str(TARGETS ^ definitions))
    require("-- [QUARANTINED CALIBRATION ONLY: Dec 11 external claim over Qbar]\n"
            "def OddZetaAlgebraicIndependence : Prop :=" in challenge,
            "missing inline odd-zeta quarantine label")
    require("-- [QUARANTINED CALIBRATION ONLY: Dec 14 external all-orders correlation claim]\n"
            "def MultiPointChowla : Prop :=" in challenge,
            "missing inline Chowla quarantine label")
    lean_files = sorted(f for f in ROOT.rglob("*.lean")
                        if not any(part.startswith(".") for part in f.relative_to(ROOT).parts))
    require(set(lean_files) == {ROOT / "NextRiemannChallenge.lean", CHALLENGE, SANITY, AUDIT, QPCP, QPCP_SANITY, POLY, SCHINZEL, QLPE, EF, PS, COMP, PRIM, TREE, INF, LOOP, PIPE, *NEW_FILES.values()},
            "unexpected Lean source module")
    for f in lean_files:
        require(not FORBIDDEN.search(f.read_text()), f"forbidden token in {f.name}")
        require(not re.search(r"^(?:public )?import Mathlib\s*$", f.read_text(), re.M),
                f"monolithic Mathlib import in {f.name}")
    require(hashlib.sha256(NEW_FILES["CampaignXXVIIIPhaseThree"].read_bytes()).hexdigest() ==
            "ff10958036111d9f362296c53963f23cc213cf90bf4cc08ca36150946f00d6f7",
            "frozen CampaignXXVIIIPhaseThree.lean differs")
    require(hashlib.sha256(NEW_FILES["ThreeComplementCurrent"].read_bytes()).hexdigest() ==
            "59a2d8faa813948e7575bf056bbeec831dcde8aa0cd945e328ef7eacc5fd04f1", "frozen #5 differs")
    require(hashlib.sha256(NEW_FILES["ThreeComplementCurrentSanity"].read_bytes()).hexdigest() ==
            "c3d0c30d10e83cf9b4c3f4f89b8b5d3a66741068fc2fe5a1a8720f2fbaf359d2", "frozen #5 sanity differs")
    current = NEW_FILES["ThreeComplementCurrent"].read_text()
    lines5 = len(current.splitlines())
    require(lines5 == 79, "Specification #5 must stay at 79 lines")
    imports5 = [line for line in current.splitlines() if re.search(r"\bimport\b", line)]
    require(imports5 == ["public import Mathlib." + x for x in
            ("Algebra.Field.ZMod", "Logic.Relation", "Algebra.BigOperators.Ring.Finset",
             "Data.Fintype.Pi")], "unexpected Specification #5 imports")
    require(not re.search(r"\b(theorem|lemma|example|instance|by|proof|opaque)\b", current),
            "Specification #5 must be proof-free")
    require(re.findall(r"^(?:structure|def|abbrev)\s+(\w+)", current, re.M) ==
            "CubicMultiGraph Incident IsPerfectMatching BFCover Bridgeless Flow NowhereZeroFlow ComplementSupported ActiveComplementWitness ClassOne TutteFiveFlow BergeFulkerson ComplementCurrentLaw ThreeComplementCurrentLaw".split(),
            "Specification #5 declaration list mismatch")
    require(all(x in current.splitlines() for x in ("set_option autoImplicit false",
            "set_option relaxedAutoImplicit false", "namespace NextRiemannChallenge.ThreeComplementCurrent",
            "def ThreeComplementCurrentLaw : Prop := ComplementCurrentLaw.{u,v} 3")),
            "Specification #5 namespace, options or budget changed")
    two_spec = NEW_FILES["TwoDefectNormalForm"].read_text()
    two_lines = len(two_spec.splitlines())
    require(two_lines <= 85, f"TwoDefectNormalForm.lean exceeds 85 physical lines: {two_lines}")
    imports = re.findall(r"^\s*(?:public\s+)?import\b[^\n]*", two_spec, re.M)
    require(bool(imports) and all(re.fullmatch(r"public import Mathlib(?:\.\w+)+", line.strip())
                                  for line in imports),
            "TwoDefectNormalForm.lean must have only targeted public Mathlib imports")
    require("NextRiemannChallenge." not in " ".join(imports), "standalone spec imports project module")
    require("set_option autoImplicit false" in two_spec and
            "set_option relaxedAutoImplicit false" in two_spec, "standalone implicit options differ")
    require("namespace NextRiemannChallenge.TwoDefectNormalForm" in two_spec,
            "standalone namespace differs")
    standalone_defs = set(re.findall(r"^\s*(?:def|abbrev)\s+(\w+)", two_spec, re.M))
    require({"PackState", "packValid", "twoBlockMove", "packStep", "packRainbow",
             "packColours", "packDefect", "defectStep", "InstanceNormalForm",
             "RainbowNormalForm", "TwoDefectNormalForm", "SquareQuadraticConnectivity"} <= standalone_defs,
            "missing required standalone definition")
    require(not re.search(r"^\s*(?:theorem|lemma|example|opaque|instance)\b", two_spec, re.M),
            "standalone specification must contain no proof declarations")
    require("def TwoDefectNormalForm : Prop := RainbowNormalForm.{u,v} (fun _ => 2)" in two_spec,
            "constant-two standalone target altered")
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    require(config["version"] == "2.0.0", "package version differs")
    require(config["leanOptions"]["autoImplicit"] is False, "autoImplicit is not false")
    require(config["leanOptions"]["relaxedAutoImplicit"] is False, "relaxedAutoImplicit is not false")
    require(any(d["name"] == "mathlib" and d["rev"] == "v4.37.1" for d in config["require"]),
            "Mathlib pin differs")
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1",
            "Lean toolchain differs")
    names = re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([\w.]+)", SANITY.read_text(), re.M)
    require(REQUIRED <= set(names), "missing required theorem name(s): " + str(REQUIRED - set(names)))
    require(len(names) == len(set(names)), "duplicate sanity declaration name")
    qnames = re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([\w.]+)", QPCP_SANITY.read_text(), re.M)
    require(QPCP_REQUIRED <= set(qnames), "missing companion sanity name(s): " + str(QPCP_REQUIRED - set(qnames)))
    require(len(qnames) == len(set(qnames)), "duplicate companion sanity declaration name")
    pnames = re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([\w.]+)", POLY.read_text(), re.M)
    require(POLY_REQUIRED <= set(pnames), "missing conditional implication name(s): " + str(POLY_REQUIRED - set(pnames)))
    require(len(pnames) == len(set(pnames)), "duplicate PolyUFZTF declaration name")
    snames = re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([\w.]+)", SCHINZEL.read_text(), re.M)
    require(SCHINZEL_REQUIRED <= set(snames), "missing all-degree theorem(s): " + str(SCHINZEL_REQUIRED - set(snames)))
    require(len(snames) == len(set(snames)), "duplicate Schinzel declaration name")
    lnames = re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([\w.]+)", QLPE.read_text(), re.M)
    require(QLPE_REQUIRED <= set(lnames), "missing QLPE theorem(s): " + str(QLPE_REQUIRED - set(lnames)))
    require(len(lnames) == len(set(lnames)), "duplicate QLPE declaration name")
    enames = re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([\w.]+)", EF.read_text(), re.M)
    require(EF_REQUIRED <= set(enames), "missing completeness theorem(s): " + str(EF_REQUIRED - set(enames)))
    require(len(enames) == len(set(enames)), "duplicate EF companion declaration name")
    psnames = re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([\w.]+)", PS.read_text(), re.M)
    require(PS_REQUIRED <= set(psnames), "missing proof-system foundation theorem(s): " + str(PS_REQUIRED - set(psnames)))
    require(len(psnames) == len(set(psnames)), "duplicate foundation declaration name")
    require(len(names) == 52 and len(qnames) == 89 and len(pnames) == 50 and len(snames) == 56 and len(lnames) == 72 and len(enames) == 67 and len(psnames) == 114, "frozen proof counts differ")
    require("theorem polyUFZTF_implies_schinzelH (h : PolyUFZTF) : SchinzelH" in SCHINZEL.read_text(),
            "literal headline signature missing")
    comp_raw = re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([\w.]+)", COMP.read_text(), re.M)
    compnames = ["Turing." + (t if t.startswith("TM2ComputableInPolyTime.") else "PolyTimeCompAux." + t) for t in comp_raw]
    primnames = re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([\w.]+)", PRIM.read_text(), re.M)
    require("Turing.TM2ComputableInPolyTime.comp" in compnames, "exact native composition theorem missing")
    require(len(compnames) == len(set(compnames)) and len(primnames) == len(set(primnames)), "duplicate native theorem names")
    require(PRIM_REQUIRED <= set(primnames), "missing native primitive theorem(s): " + str(PRIM_REQUIRED - set(primnames)))
    opt = OPT.read_text()
    opt_lines = len(opt.splitlines())
    require(opt_lines <= 180, f"OptimalProofSystem.lean exceeds 180 lines: {opt_lines}")
    for target in ("IsProofSystem", "Simulates", "PSimulates", "NoOptimalProofSystem",
                   "NoPOptimalProofSystem", "NoPolyBoundedProofSystem"):
        require(re.search(r"^def " + target + r"\b[^\n]*: Prop :=", opt, re.M),
                f"missing literal proof-system definition: {target}")
    require("Nonempty (TM2ComputableInPolyTime id id P)" in opt,
            "missing native raw-bit proof-system channel")
    require(len(compnames) == 20 and len(primnames) == 125, "frozen native theorem counts differ")
    pat = r"^\s*(?:private\s+)?(?:theorem|lemma)\s+([\w.]+)"
    treenames = re.findall(pat, TREE.read_text(), re.M)
    infnames = re.findall(pat, INF.read_text(), re.M)
    loopbody, rootbody = LOOP.read_text().split("end NativeLoop", 1)
    loopnames = ["NativeLoop." + t for t in re.findall(pat, loopbody, re.M)] + re.findall(pat, rootbody, re.M)
    pipenames = re.findall(pat, PIPE.read_text(), re.M)
    require(TREE_REQUIRED <= set(treenames), "missing Tree-Hilbert semantic proof")
    require(INF_REQUIRED <= set(infnames), "missing native inference proof")
    require(LOOP_REQUIRED <= set(loopnames), "missing native loop proof")
    require(PIPE_REQUIRED <= set(pipenames), "missing native pipeline proof")
    names = names + ["QuantumPCP." + t for t in qnames] + pnames + snames + lnames + enames + psnames + compnames + primnames + treenames + infnames + loopnames + pipenames
    require((len(treenames), len(infnames), len(loopnames), len(pipenames)) == (47, 131, 36, 20),
            "frozen LXVIII theorem counts differ")
    new_names = []
    counts = {}
    for mod, path in NEW_FILES.items():
        source = path.read_text()
        if mod == "NativeTM2Register":
            found = ["NativeRegister." + t for t in re.findall(pat, source, re.M)]
        elif mod == "NativeTM2Dispatch":
            body, top = source.split("end NativeDispatch", 1)
            found = ["NativeDispatch." + t for t in re.findall(pat, body, re.M)] + re.findall(pat, top, re.M)
        elif mod == "CampaignXIXPhaseOne":
            root_body, campaign_body = source.split("namespace CampaignXIX", 1)
            found = re.findall(pat, root_body, re.M) + [
                "CampaignXIX." + t for t in re.findall(pat, campaign_body, re.M)]
        elif mod == "CampaignXXPhaseOne":
            root_body, rest = source.split("namespace CampaignXIX", 1)
            degree_body, rest = rest.split("end CampaignXIX", 1)
            other_body, campaign_body = rest.split("namespace CampaignXX", 1)
            found = (re.findall(pat, root_body + other_body, re.M) +
                     ["CampaignXIX." + t for t in re.findall(pat, degree_body, re.M)] +
                     ["CampaignXX." + t for t in re.findall(pat, campaign_body, re.M)])
        elif mod == "CampaignXXIPhaseOne":
            found = ["CampaignXXI." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXIIPhaseOne":
            found = ["CampaignXXII." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXIIIPhaseOne":
            found = ["CampaignXXIII." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXIVPhaseOne":
            found = ["CampaignXXIV." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXVPhaseOne":
            found = ["CampaignXXV." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXVIPhaseOne":
            found = ["CampaignXXVI." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXVIIPhaseOne":
            found = ["CampaignXXVII." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXVIIPhaseTwo":
            found = ["CampaignXXVIIPhaseTwo." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXVIIPhaseThree":
            found = ["CampaignXXVIIPhaseThree." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXVIIIPhaseTwo":
            found = ["CampaignXXVIIIPhaseTwo." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXVIIIPhaseThree":
            found = ["CampaignXXVIIIPhaseThree." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXVIIIPhaseOne":
            found = ["CampaignXXVIII." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXXIVPhaseThree":
            require(not re.search(r"\b(?:unsafe|partial|extern|implemented_by|native_decide|ofReduceBool|trustCompiler|sorryAx|sorry|admit|axiom)\b", source), "forbidden token in Round C")
            found = ["CampaignXXXIV." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXXIVPhaseTwo":
            require(not re.search(r"\b(?:unsafe|partial|extern|implemented_by|native_decide|ofReduceBool|trustCompiler|sorryAx|sorry|admit|axiom)\b", source), "forbidden token in XCIX")
            found = ["CampaignXXXIV." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXXIVPhaseOne":
            require(not re.search(r"\b(?:unsafe|partial|extern|implemented_by|native_decide|ofReduceBool|trustCompiler|sorryAx|sorry|admit|axiom)\b", source), "forbidden token in XCVIII")
            found = ["CampaignXXXIV." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXXIIIPhaseOne":
            require(not re.search(r"\b(?:unsafe|partial|extern|implemented_by|native_decide|ofReduceBool|trustCompiler|sorryAx|sorry|admit|axiom)\b", source), "forbidden token in XCVII")
            found = ["CampaignXXXIII." + t for t in re.findall(pat, source, re.M)]
        elif mod == "AlternatingSeamCoverSanity":
            require(not re.search(r"\bpartial\b", source), "recursive escape in #7 sanity")
            found = ["AlternatingSeamCover." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXXIIPhaseThree":
            require(not re.search(r"\bpartial\b", source), "recursive escape in XCV")
            found = ["CampaignXXXIIPhaseThree." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXXIIPhaseTwo":
            require(not re.search(r"\bpartial\b", source), "recursive escape in XCIV")
            found = ["CampaignXXXIIPhaseTwo." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXXIIPhaseOne":
            require(not re.search(r"\bpartial\b", source), "recursive escape in XCIII")
            found = ["CampaignXXXII." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CutLocalizedFiveFlowSanity":
            require(not re.search(r"\bpartial\b", source), "recursive escape in #6 sanity")
            found = ["CutLocalizedFiveFlow." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXXIPhaseThree":
            require(not re.search(r"\bpartial\b", source), "recursive escape in Phase 3")
            found = ["CampaignXXXIPhaseThree." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXXIPhaseTwo":
            require(not re.search(r"\bpartial\b", source), "recursive escape in Phase 2")
            found = ["CampaignXXXIPhaseTwo." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXXIPhaseOne":
            require(not re.search(r"\bpartial\b", source), "recursive escape in Phase 1")
            found = ["CampaignXXXI." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXXPhaseOne":
            found = ["CampaignXXX." + t for t in re.findall(pat, source, re.M)]
        elif mod == "CampaignXXIXPhaseOne":
            found = ["CampaignXXIX." + t for t in re.findall(pat, source, re.M)]
        elif mod == "ThreeComplementCurrentRefutation":
            found = ["ThreeComplementCurrentRefutation." + t for t in re.findall(pat, source, re.M)]
        elif mod == "ThreeComplementCurrentSanity":
            found = ["ThreeComplementCurrent." + t for t in re.findall(pat, source, re.M)]
        elif mod == "TwoDefectNormalFormSanity":
            found = ["TwoDefectNormalForm." + t for t in re.findall(pat, source, re.M)]
        else:
            found = re.findall(pat, source, re.M)
        counts[mod] = len(found)
        new_names.extend(found)
    require({"treeHilbertSerializedStep_native", "treeHilbertCandidate_native",
             "treeHilbertNativeStep_eq", "treeHilbert_isProofSystem", "proofSystem_exists",
             "treeHilbertProofSystem_image", "simulates_refl", "simulates_trans",
             "pSimulates_refl", "pSimulates_trans", "pSimulates_implies_simulates",
             "pSimulates_output_power_bound", "PconstBits_not_proofSystem",
             "PbadBits_not_proofSystem", "PchainBits_not_proofSystem",
             "noOptimalProofSystem_implies_noPOptimalProofSystem",
             "noOptimalProofSystem_implies_noPolyBoundedProofSystem"} <= set(new_names),
            "missing unconditional proof-system closure or hierarchy theorem")
    require(sum(v for k, v in counts.items() if k not in {"CampaignXIXPhaseOne", "CampaignXXPhaseOne", "CampaignXXIPhaseOne", "CampaignXXIIPhaseOne", "CampaignXXIIIPhaseOne", "CampaignXXIVPhaseOne", "CampaignXXVPhaseOne", "CampaignXXVIPhaseOne", "CampaignXXVIIPhaseOne", "CampaignXXVIIPhaseTwo", "CampaignXXVIIPhaseThree", "TwoDefectNormalForm", "TwoDefectNormalFormSanity", "CampaignXXVIIIPhaseOne", "CampaignXXVIIIPhaseTwo", "CampaignXXVIIIPhaseThree", "ThreeComplementCurrent", "ThreeComplementCurrentSanity", "ThreeComplementCurrentRefutation", "CampaignXXIXPhaseOne", "CampaignXXXPhaseOne", "CampaignXXXIPhaseOne", "CampaignXXXIPhaseTwo", "CampaignXXXIPhaseThree", "CutLocalizedFiveFlow", "CutLocalizedFiveFlowSanity", "CampaignXXXIIPhaseOne", "CampaignXXXIIPhaseTwo", "CampaignXXXIIPhaseThree", "AlternatingSeamCover", "AlternatingSeamCoverSanity", "CampaignXXXIIIPhaseOne", "CampaignXXXIVPhaseOne", "CampaignXXXIVPhaseTwo", "CampaignXXXIVPhaseThree"}) == 245,
            "frozen LXIX proof count differs")
    require(counts["CampaignXIXPhaseOne"] == 60, "Round LXX proof count differs")
    require({"dyadicPrimeCard_log_bound", "exists_dyadic_prime_density_ratio",
             "CampaignXIX.affinePartition_disk_iff",
             "CampaignXIX.mixedTube_implies_polyUFZTF",
             "CampaignXIX.mixedTube_implies_QLPE",
             "CampaignXIX.mixedTube_implies_schinzelH",
             "CampaignXIX.QLPE_iff_singletonSlice",
             "CampaignXIX.singletonX_binaryMarker_no_uniform_disk",
             "CampaignXIX.mixedPrimeEscapeTube_refuted",
             "CampaignXIX.mixedMarks_sameMarginals_differentJoint",
             "CampaignXIX.mixedTube_mixed_slice"} <= set(new_names),
            "missing kernel-checked Campaign XIX crucible theorem")
    require(counts["CampaignXXPhaseOne"] == 86, "Round LXXI proof count differs")
    require({"fermatCapture_arbitrarily_large", "fermatCapture_not_uniform_all_escape",
             "captureLandauSLP_eval", "captureValueScaleHalf", "captureLandauOddPowerNotPrime",
             "CampaignXIX.capturedTuples_card_degree_primeFactors",
             "CampaignXIX.capturedTuples_card_slp_sharp",
             "CampaignXX.signed_capture_disk_root_iff",
             "CampaignXX.omegaCaptureSLP_finite_signed_zero",
             "CampaignXX.conditional_count_iff_primeSlice",
             "CampaignXX.conditionalEscape_implies_QLPE",
             "CampaignXX.conditionalEscape_implies_schinzelH",
             "CampaignXX.QLPE_iff_singleton_conditionalEscape",
             "CampaignXX.schinzelH_iff_fixedOutputEscape",
             "CampaignXX.conditionalEscape_modularWitness",
             "CampaignXX.conditionalEscape_shiftedPrimeRootWitness",
             "CampaignXX.polyUFZTF_elementary_mixed_escape",
             "CampaignXX.landau_conditional_count_finite_failure",
             "CampaignXX.landau_conditional_count_finite_positive",
             "CampaignXX.singleton_conditional_all_escape_refuted"} <= set(new_names),
            "missing Campaign XX crucible boundary or bridge theorem")
    require(counts["CampaignXXIPhaseOne"] == 115, "Round LXXII proof count differs")
    require({"CampaignXXI.hall_identity_matrix2", "CampaignXXI.hall_matrix3_nonzero",
             "CampaignXXI.inverseCommutator_scalar_undefined", "CampaignXXI.inverseCommutator_matrix2_defined",
             "CampaignXXI.invZeroDAG_vacuous_but_not_identity", "CampaignXXI.inverseProduct_not_same_partial_map",
             "CampaignXXI.repeatedSquareDAG_input_tree_size", "CampaignXXI.productReflexivityDAG_bad_idempotents",
             "CampaignXXI.centralBitCliqueLowerBound_iff", "CampaignXXI.intSLPEmbed_registers",
             "CampaignXXI.qlpe_intSLPEmbed_half_modular_nonzero",
             "CampaignXXI.independent_sidecar_optimality_collapse", "CampaignXXI.independent_sidecar_pOptimality_collapse",
             "CampaignXXI.doubleSquareDAG_tableau_length", "CampaignXXI.doubleSquareDAG_short_nonidentity",
             "CampaignXXI.no_native_exact_register_materializer", "CampaignXXI.polynomialExplicitTableau_refuted",
             "CampaignXXI.explicitRatTape_injective", "CampaignXXI.ncDAGCode_injective",
             "CampaignXXI.inverseDoubleSquareDAG_last_den", "CampaignXXI.inverseDoubleSquareDAG_final_entry_abs_le_one",
             "CampaignXXI.invertPrimeDAG_rational_defined", "CampaignXXI.invertPrimeDAG_mod_undefined"} <= set(new_names),
            "missing Campaign XXI semantic or certificate obstruction")
    require(counts["CampaignXXIIPhaseOne"] == 94, "Round LXXIII proof count differs")
    require({"CampaignXXII.GroupSLP.registers_hom", "CampaignXXII.GroupSLP.freeWord_specialize",
             "CampaignXXII.GroupSLP.presentedWord_specialize",
             "CampaignXXII.commutatorSLP_permutation_nontrivial", "CampaignXXII.commutatorSLP_presented_trivial",
             "CampaignXXII.secondDerivedSLP_metabelian", "CampaignXXII.secondDerivedSLP_nontrivial_S4",
             "CampaignXXII.intEmbed_registers", "CampaignXXII.intEmbed_reduce_prime",
             "CampaignXXII.groupSLP_scalarBank", "CampaignXXII.batch_scalarWitness",
             "CampaignXXII.twoThreeGroup_complementary", "CampaignXXII.designated_prime_defeated",
             "CampaignXXII.intEmbed_factorial_multiple_invisible", "CampaignXXII.intEmbed_nontrivial",
             "CampaignXXII.congruenceCertificateTape_injective", "CampaignXXII.congruenceCertificateTape_dyadic_bound",
             "CampaignXXII.actual_congruence_target_finite", "CampaignXXII.batch_prime_exists",
             "CampaignXXII.qlpe_implies_congruenceBatchEscape",
             "CampaignXXII.congruenceBatchEscape_implies_qlpe", "CampaignXXII.congruenceBatchEscape_iff_qlpe"} <= set(new_names),
            "missing Campaign XXII group separation or quantitative equivalence")
    require(counts["CampaignXXIIIPhaseOne"] == 87, "Round LXXIV proof count differs")
    require({"CampaignXXIII.local_pair_no_integral_unit", "CampaignXXIII.local_pair_every_modulus",
             "CampaignXXIII.local_block_SL_no_integral_conjugator",
             "CampaignXXIII.local_block_SL_all_reductions_conjugate", "CampaignXXIII.local_block_factored_quotient_blind",
             "CampaignXXIII.freeTuple_no_common", "CampaignXXIII.freeTuple_all_abelian_homs",
             "CampaignXXIII.permTupleQuotient_surjective", "CampaignXXIII.permutationCertificateTape_injective",
             "CampaignXXIII.kernelCert_cons_pivot", "CampaignXXIII.bank_kernelCert",
             "CampaignXXIII.kernelCert_image_mod", "CampaignXXIII.interRows_kernel_iff",
             "CampaignXXIII.kernelCert_nonconjugacy_transfer", "CampaignXXIII.orbit_scalar_certificate",
             "CampaignXXIII.orbitPairA_injective", "CampaignXXIII.orbitPairB_injective",
             "CampaignXXIII.orbitPair_componentwise_conj", "CampaignXXIII.orbitPair_conj_iff",
             "CampaignXXIII.qlpe_implies_rationalOrbitEscape",
             "CampaignXXIII.rationalOrbitEscape_implies_qlpe", "CampaignXXIII.rationalOrbitEscape_iff_qlpe",
             "CampaignXXIII.rational_orbit_some_prime", "CampaignXXIII.qlpe_rational_orbit_common_prime"} <= set(new_names),
            "missing Campaign XXIII local-global or quantified equivalence theorem")
    require(counts["CampaignXXIVPhaseOne"] == 122, "Round LXXV proof count differs")
    require({"CampaignXXIV.psd_exists_gramDensity", "CampaignXXIV.partialTrace_realDensity",
             "CampaignXXIV.partialTrace_extendedMatrix_trace", "CampaignXXIV.densityHamEnergy_psd_lower",
             "CampaignXXIV.complexRealDensity_expectation", "CampaignXXIV.densitySet_compact",
             "CampaignXXIV.densitySet_convex", "CampaignXXIV.triOverlapObstruction",
             "CampaignXXIV.triGlobalDensityBound", "CampaignXXIV.triangle_frozen_operators_noncommuting",
             "CampaignXXIV.triMinimizer_energy", "CampaignXXIV.bell_entangled_zero",
             "CampaignXXIV.bell_real_product_gap", "CampaignXXIV.bell_complex_product_gap",
             "CampaignXXIV.bell_product_gap_sharp", "CampaignXXIV.compatibleLevel_nonempty",
             "CampaignXXIV.marginal_fullLevel_extension", "CampaignXXIV.coordinate_simultaneous_rounding_iff",
             "CampaignXXIV.coordinateFunctional_norm", "CampaignXXIV.functional_simultaneous_rounding_iff",
             "CampaignXXIV.hamiltonianWeights_pure", "CampaignXXIV.hamiltonian_energy_lower_iff_mixed",
             "CampaignXXIV.frozen_hamiltonian_ground_minimum_attained",
             "CampaignXXIV.observableIndependentRounding_iff", "CampaignXXIV.pureObjectiveWiseRounding_iff",
             "CampaignXXIV.uniform_level_rounding_iff", "CampaignXXIV.exact_marginal_energy_characterization"} <= set(new_names),
            "missing Campaign XXIV physical density calibration or precise equivalence")
    require(counts["CampaignXXVPhaseOne"] == 231, "Round LXXVI proof count differs")
    require({"CampaignXXV.localGateMatrix_orthogonal",
             "CampaignXXV.localGateApply_norm",
             "CampaignXXV.localGateDensity_valid",
             "CampaignXXV.circuit_norm",
             "CampaignXXV.circuit_density_valid",
             "CampaignXXV.bell_depth_one",
             "CampaignXXV.bell_not_depth_zero",
             "CampaignXXV.twoQubitProductDensity_not_convex",
             "CampaignXXV.lcCausalCone_circuit",
             "CampaignXXV.lcCircuitCone_card",
             "CampaignXXV.partialTrace_nested",
             "CampaignXXV.embedCircuit_tensor",
             "CampaignXXV.parallelCombine_apply",
             "CampaignXXV.parallelCombine_length",
             "CampaignXXV.catParityTerms_commute",
             "CampaignXXV.catSampler_expectation",
             "CampaignXXV.cat_no_common_pauli_assignment",
             "CampaignXXV.signedOrbit_exact_group_sampler",
             "CampaignXXV.shallow_objectives_bounded_ensemble",
             "CampaignXXV.selectorPhysicalCircuit_depth",
             "CampaignXXV.selectorPhysicalCircuit_basis",
             "CampaignXXV.binary_selector_prepared",
             "CampaignXXV.selectorTree_of_ensemble",
             "CampaignXXV.selectorTree_native",
             "CampaignXXV.ensemble_native_selector",
             "CampaignXXV.coherent_shallow_rounding_bound",
             "CampaignXXV.coherent_shallow_rounding_channel",
             "CampaignXXV.coherent_shallow_rounding_energy",
             "CampaignXXV.correlated_midpoint_channel_depth_three"} <= set(new_names),
            "missing Campaign XXV native circuit, sampling, or coherent compiler theorem")
    require(counts["CampaignXXVIPhaseOne"] == 187, "Round LXXVII proof count differs")
    require({"CampaignXXVI.uniFullLowerBound_exact",
             "CampaignXXVI.uniFullLowerBound_atMost",
             "CampaignXXVI.uniFullLowerBound_bits",
             "CampaignXXVI.uniFullRows_bijective",
             "CampaignXXVI.gapTape_injective",
             "CampaignXXVI.gapTape_size_bounds",
             "CampaignXXVI.gapClaim_bits",
             "CampaignXXVI.gapClaim_exact",
             "CampaignXXVI.andGap_exact_minimum",
             "CampaignXXVI.andGap_EF_nonvacuous",
             "CampaignXXVI.andGap_native_nonvacuous",
             "CampaignXXVI.half_tables_factor_two_gap",
             "CampaignXXVI.joinProofMap_isProofSystem",
             "CampaignXXVI.joinProofMap_psimulates_left",
             "CampaignXXVI.joinProofMap_psimulates_right",
             "CampaignXXVI.finite_gap_claims_short",
             "CampaignXXVI.no_pointwise_shortest_proof_system",
             "CampaignXXVI.claimCheck_native",
             "CampaignXXVI.claimCheck_sound",
             "CampaignXXVI.claimRelay_native",
             "CampaignXXVI.claimRelay_sound",
             "CampaignXXVI.sliceCoverage_exists_iff_verifier",
             "CampaignXXVI.sliceOptimal_factorization",
             "CampaignXXVI.slicePOptimal_factorization",
             "CampaignXXVI.circuitGapProofBarrier_iff_no_native_certificate",
             "CampaignXXVI.circuitGapProofBarrier_implies_cookReckhow",
             "CampaignXXVI.circuitGapProofBarrier_iff_cookReckhow_of_reflecting_map",
             "CampaignXXVI.gapOptimal_factorization",
             "CampaignXXVI.gapPOptimal_factorization",
             "CampaignXXVI.constant_gap_claim_not_reflecting",
             "CampaignXXVI.cliqueLowerBound_gap_claims",
             "CampaignXXVI.native_gap_check_calibration",
             "CampaignXXVI.hard_certificate_mass_exact"} <= set(new_names),
            "missing Campaign XXVI native circuit/proof certificate or exact obstruction theorem")
    require(counts["CampaignXXVIIPhaseOne"] == 143, "Round LXXVIII proof count differs")
    require({"CampaignXXVII.rotaBasis_iff_rainbowPacking",
             "CampaignXXVII.packBlock_card",
             "CampaignXXVII.packBlock_move_union",
             "CampaignXXVII.packBlock_equal_defect_path",
             "CampaignXXVII.packDefect_ne_one",
             "CampaignXXVII.twoDefect_implies_rota",
             "CampaignXXVII.twoDefect_implies_squareQuadratic",
             "CampaignXXVII.normalForm_unrestricted_iff",
             "CampaignXXVII.normalForm_pair_path",
             "CampaignXXVII.normalForm_rainbow_connected",
             "CampaignXXVII.rank_padding_connectivity",
             "CampaignXXVII.paddedOriginalSlot_card",
             "CampaignXXVII.paddedProject_valid",
             "CampaignXXVII.paddedProject_path",
             "CampaignXXVII.squareQuadratic_implies_rectangular",
             "CampaignXXVII.occurrence_matching",
             "CampaignXXVII.squareQuadratic_implies_label_multiset",
             "CampaignXXVII.twoDefect_implies_label_multiset",
             "CampaignXXVII.greedy_first_independent",
             "CampaignXXVII.greedy_first_deadEnd",
             "CampaignXXVII.greedy_success_independent",
             "CampaignXXVII.greedy_ZMod2_calibration",
             "CampaignXXVII.greedy_rat_calibration",
             "CampaignXXVII.fanoRepresentation_iff",
             "CampaignXXVII.nonFano_explicit_profile",
             "CampaignXXVII.latin_no_zero_defect_path",
             "CampaignXXVII.latin_no_one_defect_path",
             "CampaignXXVII.latin_two_defect_path",
             "CampaignXXVII.oneDefectNormalForm_refuted",
             "CampaignXXVII.latinCode_certificate",
             "CampaignXXVII.latin_rankThree_normalForm",
             "CampaignXXVII.rankTwo_normalForm"} <= set(new_names),
            "missing Campaign XXVII basis, characteristic, quadratic padding, or defect certificate theorem")
    require(counts["CampaignXXVIIPhaseTwo"] == 132, "Round LXXIX proof count differs")
    require({"CampaignXXVIIPhaseTwo.instance_normalForm_iff_descent_levelTwo",
             "CampaignXXVIIPhaseTwo.normalForm_failure_dichotomy",
             "CampaignXXVIIPhaseTwo.no_strict_three_step_trap",
             "CampaignXXVIIPhaseTwo.plateau_no_strict_decrease",
             "CampaignXXVIIPhaseTwo.plateau_repair_at_own_defect",
             "CampaignXXVIIPhaseTwo.latin_allRank_monotone_descent",
             "CampaignXXVIIPhaseTwo.latin_common_root_max_from_rainbows",
             "CampaignXXVIIPhaseTwo.latinRepairProfile_cube_open",
             "CampaignXXVIIPhaseTwo.latinRepairProfile_cube_relocate",
             "CampaignXXVIIPhaseTwo.latinRepairProfile_cube_finish",
             "CampaignXXVIIPhaseTwo.latin_rankFour_zeroExcessNormalForm",
             "CampaignXXVIIPhaseTwo.barrierExactSaddle",
             "CampaignXXVIIPhaseTwo.barrierNonMatroid",
             "CampaignXXVIIPhaseTwo.bufferProjection_boundary34"} <= set(new_names),
            "missing Phase 2 basin, actual Latin, restricted barrier, or buffer theorem")
    require(counts["CampaignXXVIIPhaseThree"] == 90, "Round LXXX proof count differs")
    require({"CampaignXXVIIPhaseThree.latin_path_subset_marked_prefix",
             "CampaignXXVIIPhaseThree.latinPair_replace_counted",
             "CampaignXXVIIPhaseThree.latinPair_replace_protected",
             "CampaignXXVIIPhaseThree.latinPairTransport_proved",
             "CampaignXXVIIPhaseThree.latin_allRank_twoDefectNormalForm",
             "CampaignXXVIIPhaseThree.latin_allRank_common_root_max",
             "CampaignXXVIIPhaseThree.latinNormalized_rainbows_counted",
             "CampaignXXVIIPhaseThree.latin_rainbows_counted",
             "CampaignXXVIIPhaseThree.latin_allRank_pair_path_counted",
             "CampaignXXVIIPhaseThree.flagAligned_valid_iff",
             "CampaignXXVIIPhaseThree.flagAligned_twoDefectNormalForm",
             "CampaignXXVIIPhaseThree.flagWitness_not_identical",
             "CampaignXXVIIPhaseThree.peakRankFive_shortest_vs_bounded",
             "CampaignXXVIIPhaseThree.rainbow_twoStep_zero_compress"} <= set(new_names),
            "missing Phase 3 direct Latin closure, counted path, common flag, or compression obstruction")
    require("instanceNormalForm (latinBases K n)" in NEW_FILES["CampaignXXVIIPhaseThree"].read_text(),
            "missing literal unconditional all-rank Latin normal form")
    require(counts["TwoDefectNormalForm"] == 0, "proof declarations in standalone spec")
    require(counts["TwoDefectNormalFormSanity"] == 106, "Round LXXXI proof count differs")
    require({"TwoDefectNormalForm.standalone_instance_iff_frozen",
             "TwoDefectNormalForm.standalone_rainbowNormalForm_iff_frozen",
             "TwoDefectNormalForm.standalone_twoDefectNormalForm_iff_frozen",
             "TwoDefectNormalForm.standalone_squareQuadratic_iff_frozen",
             "TwoDefectNormalForm.twoDefectNormalForm_implies_rota",
             "TwoDefectNormalForm.twoDefectNormalForm_implies_white_multiset_ge",
             "TwoDefectNormalForm.oneDefectNormalForm_refuted",
             "TwoDefectNormalForm.unrestrictedNormalForm_iff",
             "TwoDefectNormalForm.latin_allRank_twoDefectNormalForm",
             "TwoDefectNormalForm.latin_allRank_pair_path_counted",
             "TwoDefectNormalForm.instanceNormalForm_failure_dichotomy",
             "TwoDefectNormalForm.peakRankFive_shortest_vs_bounded",
             "TwoDefectNormalForm.rainbow_twoStep_zero_compress",
             "TwoDefectNormalForm.nonMatroid_saddle_three_barrier",
             "TwoDefectNormalForm.instanceNormalForm_mapLinearEquiv",
             "TwoDefectNormalForm.instanceNormalForm_unitsSMul",
             "TwoDefectNormalForm.instanceNormalForm_reindexColors",
             "TwoDefectNormalForm.instanceNormalForm_reindexSlots",
             "TwoDefectNormalForm.packDefect_reindexColors",
             "TwoDefectNormalForm.packRainbow_reindexColors",
             "TwoDefectNormalForm.defectStep_reindexColors",
             "TwoDefectNormalForm.defectPath_reindexColors",
             "TwoDefectNormalForm.packDefect_reindexSlots",
             "TwoDefectNormalForm.packRainbow_reindexSlots",
             "TwoDefectNormalForm.defectStep_reindexSlots",
             "TwoDefectNormalForm.defectPath_reindexSlots",
             "TwoDefectNormalForm.mapBasisFamily_defectStep",
             "TwoDefectNormalForm.mapBasisFamily_defectPath",
             "TwoDefectNormalForm.unitScaleBasisFamily_defectStep",
             "TwoDefectNormalForm.unitScaleBasisFamily_defectPath",
             "TwoDefectNormalForm.instanceNormalForm_labelIndependence",
             "TwoDefectNormalForm.commonFlagAligned_implies_intrinsic",
             "TwoDefectNormalForm.intrinsicAligned_coordinates",
             "TwoDefectNormalForm.intrinsicCompleteFlag_common_root_max",
             "TwoDefectNormalForm.intrinsicCompleteFlag_twoDefectNormalForm",
             "TwoDefectNormalForm.intrinsicFlag_witness_not_commonFlagAligned"} <= set(new_names),
            "missing standalone equivalence, flagship bridge, invariance or intrinsic flag theorem")
    two_sanity = NEW_FILES["TwoDefectNormalFormSanity"].read_text()
    require("def HasCommonCompleteFlag" in two_sanity and
            "public import NextRiemannChallenge.TwoDefectNormalForm" in two_sanity and
            "public import NextRiemannChallenge.CampaignXXVIIPhaseThree" in two_sanity,
            "missing intrinsic flag definition or exact sanity imports")
    require(counts["CampaignXXVIIIPhaseOne"] == 69, "Round LXXXII proof count differs")
    require({"CampaignXXVIII.threeComplementCurrentLaw_implies_tutteFiveFlow",
             "CampaignXXVIII.threeComplementCurrentLaw_implies_bergeFulkerson",
             "CampaignXXVIII.twoRegular_signed_flow",
             "CampaignXXVIII.perfectMatching_complement_signedFlow",
             "CampaignXXVIII.activeComplementWitness_two_iff_classOne",
             "CampaignXXVIII.classOne_activeThree",
             "CampaignXXVIII.tripleParallel_activeTwo",
             "CampaignXXVIII.tripleParallel_bridgeless",
             "CampaignXXVIII.petersenMatchingExhaustive",
             "CampaignXXVIII.petersenThreeSharp",
             "CampaignXXVIII.twoComplementCurrentLaw_refuted",
             "CampaignXXVIII.fixedCover_not_arbitrary_pair",
             "CampaignXXVIII.flowerJ5_fixedTripleObstruction",
             "CampaignXXVIII.flowerJ5ActiveThree",
             "CampaignXXVIII.reorient_active_iff",
             "CampaignXXVIII.activeComplementWitness_iff_nonvanishing",
             "CampaignXXVIII.flow_zero_of_bridge",
             "CampaignXXVIII.nowhereZeroFlow_bridgeless",
             "CampaignXXVIII.bfCover_bridgeless",
             "CampaignXXVIII.g52aBF",
             "CampaignXXVIII.g52aActiveThree",
             "CampaignXXVIII.g52aBridgeless"} <= set(new_names),
            "missing native coupled-current calibration, obstruction or projection")
    require("def ThreeComplementCurrentLaw : Prop := ComplementCurrentLaw.{u,v} 3" in
            NEW_FILES["CampaignXXVIIIPhaseOne"].read_text(), "three-current candidate changed")
    require(counts["CampaignXXVIIIPhaseTwo"] == 172, "Round LXXXIII proof count differs")
    require({"CampaignXXVIIIPhaseTwo.cut_signed_balance",
             "CampaignXXVIIIPhaseTwo.twoCut_signed_opposite",
             "CampaignXXVIIIPhaseTwo.matching_twoCut_both_or_neither",
             "CampaignXXVIIIPhaseTwo.bfCover_threeCut_one_port",
             "CampaignXXVIIIPhaseTwo.compatible_cut_gluing",
             "CampaignXXVIIIPhaseTwo.compatible_signed_cut_gluing",
             "CampaignXXVIIIPhaseTwo.activeComplementWitness_restrict",
             "CampaignXXVIIIPhaseTwo.threeCutCap_bridgeless",
             "CampaignXXVIIIPhaseTwo.threeCutCaps_glue",
             "CampaignXXVIIIPhaseTwo.threeCutCaps_matching_align",
             "CampaignXXVIIIPhaseTwo.witness_index_permutation",
             "CampaignXXVIIIPhaseTwo.witness_common_scale",
             "CampaignXXVIIIPhaseTwo.orientedIso_witness_iff",
             "CampaignXXVIIIPhaseTwo.boundaryRow_complete",
             "CampaignXXVIIIPhaseTwo.aggregate_cut_data_insufficient",
             "CampaignXXVIIIPhaseTwo.petersen_multicut_marginals_not_joint",
             "CampaignXXVIIIPhaseTwo.flowerEdge_simple",
             "CampaignXXVIIIPhaseTwo.flowerConnected",
             "CampaignXXVIIIPhaseTwo.flowerOrderSize",
             "CampaignXXVIIIPhaseTwo.flowerBridgeless",
             "CampaignXXVIIIPhaseTwo.flower_nonClassOne",
             "CampaignXXVIIIPhaseTwo.flowerOddBF",
             "CampaignXXVIIIPhaseTwo.flowerOddActiveThree",
             "CampaignXXVIIIPhaseTwo.flowerFamilyExactlyThree",
             "CampaignXXVIIIPhaseTwo.active_iff_hyperplanes",
             "CampaignXXVIIIPhaseTwo.edgeEvaluation_nonzero_iff",
             "CampaignXXVIIIPhaseTwo.three_edgeHyperplane_proper",
             "CampaignXXVIIIPhaseTwo.flower_proper_hyperplanes_cover",
             "CampaignXXVIIIPhaseTwo.five_hyperplanes_do_not_cover",
             "CampaignXXVIIIPhaseTwo.pencil_covers",
             "CampaignXXVIIIPhaseTwo.pencil_each_proper",
             "CampaignXXVIIIPhaseTwo.badFlower_fixedCover_noThree",
             "CampaignXXVIIIPhaseTwo.badFlowerFour_exact",
             "CampaignXXVIIIPhaseTwo.badFlowerFixedCover_exactSeparation"} <= set(new_names),
            "missing Phase Two cut, infinite family, hyperplane or fixed-cover theorem")
    require(counts["CampaignXXVIIIPhaseThree"] == 170, "Round LXXXIV proof count differs")
    require({"CampaignXXVIIIPhaseThree.single_current_unmatched_port_impossible",
             "CampaignXXVIIIPhaseThree.normalizedPortCodes_complete",
             "CampaignXXVIIIPhaseThree.portTemplate_valid",
             "CampaignXXVIIIPhaseThree.bipartite_port_profile_realizable",
             "CampaignXXVIIIPhaseThree.bipartite_replicate_actual_star",
             "CampaignXXVIIIPhaseThree.threeCutCap_restrict_witness",
             "CampaignXXVIIIPhaseThree.threeCut_bipartiteTaitCap_iff",
             "CampaignXXVIIIPhaseThree.twoCutCapOfBridge_bridgeless",
             "CampaignXXVIIIPhaseThree.twoCutPorts_matching_align",
             "CampaignXXVIIIPhaseThree.twoCutCaps_glue",
             "CampaignXXVIIIPhaseThree.activeComplementWitness_twoCap_restrict",
             "CampaignXXVIIIPhaseThree.twoCut_bipartiteTaitCap_iff",
             "CampaignXXVIIIPhaseThree.badFlower_o6_not_activeThree",
             "CampaignXXVIIIPhaseThree.o6Distinct_activeThree_exact",
             "CampaignXXVIIIPhaseThree.o6c4c_edge_two_each",
             "CampaignXXVIIIPhaseThree.wChainBalance_inner",
             "CampaignXXVIIIPhaseThree.wChainBF",
             "CampaignXXVIIIPhaseThree.wChainCrossActiveThree",
             "CampaignXXVIIIPhaseThree.wChainCrossBridgeless",
             "CampaignXXVIIIPhaseThree.wChainZeroSourceIso",
             "CampaignXXVIIIPhaseThree.wChainOneSourceIso",
             "CampaignXXVIIIPhaseThree.wChainCross_links",
             "CampaignXXVIIIPhaseThree.classOne_petersenColorable",
             "CampaignXXVIIIPhaseThree.wPStar_portRelation",
             "CampaignXXVIIIPhaseThree.pWRel_trans",
             "CampaignXXVIIIPhaseThree.pFTable_eq",
             "CampaignXXVIIIPhaseThree.pF_no3",
             "CampaignXXVIIIPhaseThree.pChainW_all",
             "CampaignXXVIIIPhaseThree.wChain_not_petersenColorable",
             "CampaignXXVIIIPhaseThree.g52Chain_notPetersenColorable",
             "CampaignXXVIIIPhaseThree.g52Chain_native_full",
             "CampaignXXVIIIPhaseThree.pW_table_size",
             "CampaignXXVIIIPhaseThree.pF_distinct_arc_count"} <= set(new_names),
            "missing final two-cut, source-W-chain, or two-sided orientation separation theorem")
    require(counts["ThreeComplementCurrent"] == 0, "Specification #5 contains proofs")
    require(counts["ThreeComplementCurrentSanity"] == 109, "Round LXXXV proof count differs")
    required5 = """standalone_bridgeless_iff_frozen standalone_bfCover_iff_frozen
        standalone_activeComplementWitness_iff_frozen standalone_complementCurrentLaw_iff_frozen
        standalone_threeComplementCurrentLaw_iff_frozen standalone_tutteFiveFlow_iff_frozen
        standalone_bergeFulkerson_iff_frozen threeComplementCurrentLaw_implies_tutteFiveFlow
        threeComplementCurrentLaw_implies_bergeFulkerson twoComplementCurrentLaw_refuted
        activeComplementWitness_two_iff_classOne petersen_exact_threshold_three
        flowerFamily_standalone_exactThree g52Chain_standalone_native_full
        badFlower_o6_not_activeThree o6Distinct_activeThree_exact
        badFlowerFixedCover_exactSeparation normalizedPortCodes_ten_summary normalizedPortCodes_distinct
        twoCut_standalone_bipartiteTaitCap_iff threeCut_standalone_bipartiteTaitCap_iff
        iso_isPerfectMatching_iff iso_flow_iff iso_nowhereZeroFlow_iff iso_complementSupported_iff
        active_zero_iff_empty ofFrozen_toFrozen toFrozen_ofFrozen
        iso_bridgeless_iff iso_bfCover_iff iso_activeComplementWitness_iff iso_classOne_iff
        slots_count slots_supported_iff slots_bfCover_iff slots_nowhereZero_iff
        scale_rows_count scale_total_iff scale_rows_iff
        disjointUnion_bridgeless_iff disjointUnion_activeComplementWitness_iff
        connected_reduction_complementCurrentLaw""".split()
    require({"ThreeComplementCurrent." + t for t in required5} <= set(new_names),
            "missing Specification #5 sanity results")
    require(counts["ThreeComplementCurrentRefutation"] == 76, "Round LXXXVI proof count differs")
    required86 = """g22_unique tP10_unique g22_simple g22_connected g22_bridgeless
        tP10_simple tP10_connected tP10_bridgeless g22_activeFour g22_not_activeThree
        threeComplementCurrentLaw_refuted campaign_three_refuted antipodal_triangle
        tP10_no_activeComplementWitness allBudget_complementCurrentLaw_refuted
        tP10_has_bfCover_and_nz5Flow tP10_mod7_activeThree sparse_sieve truncation_sieve""".split()
    require({"ThreeComplementCurrentRefutation." + t for t in required86} <= set(new_names),
            "missing graph-wide refutation results")
    require(hashlib.sha256(NEW_FILES["ThreeComplementCurrentRefutation"].read_bytes()).hexdigest() ==
            "663580508be1e711619ce45c6c54a79a3e62b07b24923d43d84160ef0553eab6", "frozen refutation differs")
    require(counts["CampaignXXIXPhaseOne"] == 94, "Round LXXXVII proof count differs")
    required87 = """walsh_inversion walsh_parseval influence_flip_identity frameCost_small_support
        routing_exists routing_kraft routing_implies_FEI routing_implies_xorLogRank
        majority_flat majority_flat_sharp majority_influence_le majority_linear_price_impossible
        majority_conical_lower conical_price_obstruction spectralFlatRouting_refuted""".split()
    require({"CampaignXXIX." + t for t in required87} <= set(new_names), "missing Phase 1 proof")
    require(hashlib.sha256(NEW_FILES["CampaignXXIXPhaseOne"].read_bytes()).hexdigest() ==
            "e9e0ee39b01fe45b5441488d8e92d3edd3946639d5ab97478bf4edb753612f0b", "frozen majority barrier differs")
    require(counts["CampaignXXXPhaseOne"] == 104, "Round LXXXVIII proof count differs")
    required88 = """linExt_nonempty chain_cpc catalogue_count_eq sharp21_best sharpAnti5_strict_CPC
        transport_implies_balance transport_implies_cpc exposed_blocks hinge_exposure
        hinge_no_fair_endpoint hinge_separates fairGapTransport_refuted pad_failure88
        small_segment_iff sharp21_segment sharp21_requires_two hinge_all_sizes
        bonus_fair hinge_bonus_stable luke_separation""".split()
    require({"CampaignXXX." + t for t in required88} <= set(new_names), "missing Phase 1 proof")
    require(hashlib.sha256(NEW_FILES["CampaignXXXPhaseOne"].read_bytes()).hexdigest() ==
            "88442b263de4263b8a60860e030ce444a0212bc8511c47a0bc97001a6ea14f32", "frozen poset barrier differs")
    require(counts["CampaignXXXIPhaseOne"] == 100, "Round LXXXIX proof count differs")
    required89 = """reduceNZ localized_implies_tutteFiveFlow localized_implies_tutteThreeFlow
        localized_implies_zmodFive localized_implies_zmodThree integral_box_criterion
        localized_orientation_cut_iff modular_lift tutte_iff_modular localized_fixed_residue_iff
        dipole_modular_obstruction g12_not_Z3_connected g12_fourEdgeConnected hardPort_congestion_one
        hub_lift_gap mixed_non_decomposable mixed_lift_iff_n_le_four mono_triangle_impossible
        dual_height_localized""".split()
    require({"CampaignXXXI." + t for t in required89} <= set(new_names), "missing Phase 1 flow proof")
    require(hashlib.sha256(NEW_FILES["CampaignXXXIPhaseOne"].read_bytes()).hexdigest() ==
            "a416004615194dca9c2378f65fe75cccf59f9bb1208651da1e90e9cdf4a4ae84", "frozen mixed-cap law differs")
    require(counts["CampaignXXXIPhaseTwo"] == 137, "Round XC proof count differs")
    required90 = """threshold_342_iff threshold_242_refuted threshold_332_refuted threshold_341_refuted
        threshold_strict_lower_refuted sharpK4_no_nz3 sharpP10_no_nz4 sharpDipole_no_nz2
        eulerian_localized two_odd_localized signed_interface_iff mod_three_interface star90_no_lift
        two_cut_exact two_cut_reduction two_cut_bridgeless_iff mate_flip_obstruction
        reduction_to_three_cuts strip_span strip_attained strip_unpinned
        block_disjoint_exists_localized_iff block_wedge_exists_localized_iff block_bad_strict_piece
        subdivide_exists_localized_iff_of_small addLoop_exists_localized_iff""".split()
    require({"CampaignXXXIPhaseTwo." + t for t in required90} <= set(new_names), "missing Phase 2 flow proof")
    require(hashlib.sha256(NEW_FILES["CampaignXXXIPhaseTwo"].read_bytes()).hexdigest() ==
            "e716967a8d9490928fc46a925e3c9917cb0d898d54e1051e3c869e5b587b3cda", "frozen flow reductions differ")
    require(counts["CampaignXXXIPhaseThree"] == 138, "Round XCI proof count differs")
    required91 = """iso_cutBound_iff iso_inSmallCut_iff iso_nzFlow_iff iso_localized_iff
        flipEdges_cutEdges_eq flipEdges_exists_localized_iff cap_small_iff cap_join
        three_cut_shore_iff three_cuts_uncrossed alphabet91_size three_port_balance
        triangleChoices_card triangle_universal bundle_ge_four_protected bundle_two_small_iff
        bundle_three_small_iff bundle_local_caps_interval bundle_localized_reallocation
        fam_mixed_family fam_boost_localized_iff fam_no_nonempty_four_subgraph
        petals_no_four petals_many_odd petals_separation""".split()
    require({"CampaignXXXIPhaseThree." + t for t in required91} <= set(new_names), "missing Phase 3 flow proof")
    require(hashlib.sha256(NEW_FILES["CampaignXXXIPhaseThree"].read_bytes()).hexdigest() ==
            "208ecceeae7af241f86b2cf774a415a3585f032cb1b464d703662fc54e411472", "frozen Phase 3 differs")
    spec6 = NEW_FILES["CutLocalizedFiveFlow"].read_text()
    lines6 = len(spec6.splitlines())
    require(lines6 <= 75, "Specification #6 exceeds the 75-line cap")
    require([line for line in spec6.splitlines() if re.search(r"\bimport\b", line)] ==
            ["public import Mathlib." + name for name in (
                "Algebra.Field.ZMod", "Algebra.BigOperators.Ring.Finset", "Data.Fintype.Basic",
                "Algebra.Order.Ring.Int", "Algebra.Order.Group.Abs", "Data.Finset.Card")],
            "Specification #6 must import only the six targeted Mathlib modules")
    require(not re.search(r"\b(theorem|lemma|example|instance|by|proof|opaque|partial|private|abbrev)\b|#",
                          spec6) and counts["CutLocalizedFiveFlow"] == 0,
            "Specification #6 must be proof-free")
    require(re.findall(r"^(?:structure|def)\s+(\w+)", spec6, re.M) ==
            "MultiGraph cutEdges CutBound Bridgeless FourEdgeConnected InSmallCut divAt IsKirchhoffFlow IsNZFlow Localized CutLocalizedFiveFlow ModularNZ TutteFlow TutteFiveFlow TutteThreeFlow ModularTutteFlow".split(),
            "unexpected #6 declaration list")
    require(all(x in spec6.splitlines() for x in ("set_option autoImplicit false",
            "set_option relaxedAutoImplicit false", "namespace NextRiemannChallenge.CutLocalizedFiveFlow",
            "universe u v", "def CutLocalizedFiveFlow : Prop :=")), "unexpected #6 options or namespace")
    require(hashlib.sha256(spec6.encode()).hexdigest() ==
            "78e7c2b513aef292b180463de7b0a475a5ced7d0ad1f79b70b98a469b19159cc", "#6 text differs")
    require(counts["CutLocalizedFiveFlowSanity"] == 144, "Round XCII proof count differs")
    required92 = """spec_to_of spec_of_to standalone_cutLocalizedFiveFlow_iff_frozen
        standalone_tutteFiveFlow_iff_frozen standalone_tutteThreeFlow_iff_frozen
        standalone_modularTutteFlow_iff_frozen spec_implies_tutteFiveFlow spec_implies_tutteThreeFlow
        spec_implies_zmodFive spec_implies_zmodThree spec_tutte_iff_modular spec_iso_localized_iff
        spec_flipEdges_localized_iff spec_disjointUnion_exists_localized_iff
        spec_component_factorization spec_drop_loops piece_connected piece_cutBound piece_small_iff
        spec_few_odd spec_connected_reduction spec_minimal_counterexample_iff
        spec_reduced_mixed_witness threshold_strict_lower_refuted triangle_universal hub_lift_gap
        mixed_lift_iff_n_le_four petals_separation""".split()
    require({"CutLocalizedFiveFlow." + t for t in required92} <= set(new_names), "missing #6 sanity proof")
    require(counts["CampaignXXXIIPhaseOne"] == 107, "Round XCIII proof count differs")
    required93 = """loopless_of_cubic_cuts asc_fan asc_berge asc_five seam_profile seam_alternates
        seam_cdc edge_completion residual_four_flow alternating_seam_iso alternating_seam_disjoint
        classOne_empty_tail petersen_two_rows_refuted93 petersen_single_hits_refuted93
        petersenAlternatingSeam g52AlternatingSeam_nonPetersen avoid_iff_petersen avoidance_strict
        cdc_unpairable93 bad93_residual_bridgeless automatic_four_flow extension_iff_parity_fill alternating_seam_iff_parity residual_insufficient93 extension_iff_flow_and_fill bad93_no_parity_fill copies93_noExtend copies93_hasASC""".split()
    require({"CampaignXXXII." + t for t in required93} <= set(new_names), "missing ASC theorem")
    require(counts["CampaignXXXIIPhaseTwo"] == 130, "Round XCIV proof count differs")
    required94 = """parity_fill_iff_closed_shore parity_fill_iff_component94 parity_fill_complement_iff
        marked_cut_zero_two_parity94 marked_cut_seam_vertices94 closed_shore_even_card94
        even_closed_shores_not_sufficient94 cel94_connected cel94_hasASC cel94_noParityFill cel94_noExtend
        seamLaw_connected_iff reduce_two_cut94 seamLaw_reduced_iff94 seam_threeCut_iff
        seam_triangle_expansion_iff94 seamK4FixedPortNoAlignment94 four_external_extends94
        four_cover_not_appendable94 flowerFiveTriple_noBF94 eight_completion_boundary94""".split()
    require({"CampaignXXXIIPhaseTwo." + t for t in required94} <= set(new_names), "missing phase two result")
    require(counts["CampaignXXXIIPhaseThree"] == 166, "Round XCV proof count differs")
    required95 = """asc_iff_words95 starAt95_orbit_iff glueWords95_orbit fusion_sound95
        rich_sum95 treelike_asc95 treelike_reduced95 treelike_comb_order95
        fiveCDC_implies_general95 seam_implies_general95 g95Family""".split()
    require({"CampaignXXXIIPhaseThree." + t for t in required95} <= set(new_names), "missing phase three result")
    asc = NEW_FILES["AlternatingSeamCover"]
    spec7 = asc.read_text()
    lines7 = len(spec7.splitlines())
    require(lines7 <= 85, "Specification #7 exceeds the 85-line cap")
    require([line for line in spec7.splitlines() if re.search(r"\bimport\b", line)] ==
            ["public import Mathlib.Data.Fintype.Basic", "public import Mathlib.Data.Finset.Card"],
            "Specification #7 accepts only the two targeted Mathlib imports")
    require(not re.search(r"\b(theorem|lemma|example|instance|by|proof|opaque|partial|private)\b|#",
                          spec7) and counts["AlternatingSeamCover"] == 0, "#7 must be proof-free")
    header7 = """module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/"""
    for module in ("AlternatingSeamCover", "AlternatingSeamCoverSanity"):
        require(NEW_FILES[module].read_text().startswith(header7 + "\n"), "#7 author header differs")
    require(re.findall(r"^(?:structure|def|abbrev)\s+(\w+)", spec7, re.M) ==
            "MultiGraph incEdges degree Cubic cutEdges Bridgeless row hits IsPerfectMatching IsEvenSubgraph IsBFCover IsFiveCDC firstThree seamRule IsAlternatingSeamCover AlternatingSeamCover BergeFulkerson FanRaspaud CubicFiveCDC GeneralBridgelessFiveCDC".split(),
            "#7 declaration list differs")
    require("  (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ (b = 1 ∨ b = 2))" in spec7.splitlines(),
            "#7 seam rule differs")
    require(hashlib.sha256(asc.read_bytes()).hexdigest() ==
            "0db9583d77bdc22f62af97ecac31536628eef95e24c6fadab2360a8fd6abbf1a", "#7 specification text differs")
    require(counts["AlternatingSeamCoverSanity"] == 52, "Round XCVI proof count differs")
    required96 = """standalone_alternatingSeamCover_iff_frozen standalone_bergeFulkerson_iff_frozen
        standalone_fanRaspaud_iff_frozen standalone_cubicFiveCDC_iff_frozen
        standalone_generalBridgelessFiveCDC_iff_frozen spec_alternatingSeamCover_implies_bergeFulkerson
        spec_alternatingSeamCover_implies_fanRaspaud spec_alternatingSeamCover_implies_cubicFiveCDC
        spec_alternatingSeamCover_implies_generalFiveCDC spec_reduced_iff spec_minimal_counterexample_iff
        spec_parity_fill_iff_component spec_avoid_iff_petersen spec_infinite_post_petersen_separation
        spec_treelike_reduced_witness spec_petersen_sharp spec_triangle_expansion_iff
        spec_celmins_swart_obstruction spec_cdc_nonextendable""".split()
    require({"AlternatingSeamCover." + t for t in required96} <= set(new_names), "missing #7 result")
    require(counts["CampaignXXXIIIPhaseOne"] == 28, "XCVII proof count differs")
    required97 = """step_partition_eq_t missing_invariant forced_tail balanced_cost trap_missing
        balance_excludes_total trap_no_order prefixTriBalancedCSS_refuted exact_diagnosis
        trap_chc trap_css prefixTriBalancedCSS_implies_chc3 prefixTriBalancedCSS_implies_css""".split()
    require({"CampaignXXXIII." + t for t in required97} <= set(new_names), "missing XCVII result")
    require(counts["CampaignXXXIVPhaseOne"] == 71, "XCVIII proof count differs")
    required98 = """prefixCHCCSS_implies_css prefixCHCCSS_implies_chc3 prefixCHCCSS_hereditary_prefix
        topological_cut prefixCHCCSS_iff_stronglyConnected acyclic_order homogeneous_substitution
        tower_prefix tower_order tower_optimal tower_terminal square_strict_step_impossible
        square_stronger_budget_impossible strict_separation css_optimal_bad_last greedy_bad_budget
        intermediate_failure fixed_order_asymmetry least_block_rotation universal_terminal_iff best_prefix_budget""".split()
    require({"CampaignXXXIV." + t for t in required98} <= set(new_names), "missing XCVIII result")
    require(counts["CampaignXXXIVPhaseTwo"] == 37, "XCIX proof count differs")
    required99 = """minimal_counterexample_obstruction min_counterexample_degree_bound
        min_counterexample_reduced_iff density_of_filter degree_inference_fails
        unequal_four_block_closure step_gap_witness gap_lower sink_orders sink_gap""".split()
    require({"CampaignXXXIV." + t for t in required99} <= set(new_names), "missing XCIX result")
    require(counts["CampaignXXXIVPhaseThree"] == 42, "Round C proof count differs")
    required100 = """arc_deletion_preserves_valid saturated_extension_exists saturated_missing_two_paths
        prefixCHCCSS_iff_saturated_reduced unequal_cycle_closure_ge5 power_degrees power_counts
        power_prime circulant_certificate gap_valid trace_order peel_bound quadratic_gap_family""".split()
    require({"CampaignXXXIV." + t for t in required100} <= set(new_names), "missing Round C result")
    names += new_names
    require(len(names) == len(set(names)), "duplicate fully qualified proof names")
    expected = re.findall(r"^#print axioms\s+(\S+)", AUDIT.read_text(), re.M)
    require(len(expected) == len(set(expected)), "duplicate axiom checks")
    require(set(names) == {s.removeprefix("NextRiemannChallenge.") for s in expected},
            "Audit does not cover every named sanity lemma")
    manifest = ROOT / "SHA256SUMS"
    entries = {}
    for line in manifest.read_text().splitlines():
        sha, rel = line.split("  ", 1)
        require(rel not in entries and not Path(rel).is_absolute() and ".." not in Path(rel).parts,
                "invalid manifest entry")
        entries[rel] = sha
        require(hashlib.sha256((ROOT / rel).read_bytes()).hexdigest() == sha, f"hash mismatch: {rel}")
    actual = {str(f.relative_to(ROOT)) for f in list(ROOT.glob("*.lean")) +
              list(CHALLENGE.parent.glob("*.lean")) +
              [ROOT / "README.md", ROOT / "lean-toolchain", ROOT / "lakefile.toml",
               ROOT / "audit_spec.py", ROOT / "lake-manifest.json", LICENSE] if f.is_file()}
    require(len(entries) == 66 and actual == set(entries), "manifest coverage differs from package files")
    # Reconstruct the exact old manifest, retaining even the three superseded digests.
    previous = dict(entries)
    del previous["NextRiemannChallenge/CampaignXXXIVPhaseThree.lean"]
    previous.update({
        "NextRiemannChallenge/Audit.lean": "525d6052b5413b364a26ce12d2b54cd79880a2dad9fb016f54e457a40100d37f",
        "README.md": "080cd48a01b65bee637ffc43f758a6cf56af9d907199f9a194e28b611a7be189",
        "audit_spec.py": "54d114698615caecf58c149bf3cb31d1ef544ab95b80c94df086099bf9036214",
    })
    baseline99 = "".join(f"{previous[path]}  {path}\n" for path in sorted(previous))
    require(len(previous) == 65 and hashlib.sha256(baseline99.encode()).hexdigest() ==
            "333c463cf14a2ae8880b09474dfa8e20ed80c69ffe9d5a29e1e9c29fbef0f00b", "XCIX baseline differs")
    del previous["NextRiemannChallenge/CampaignXXXIVPhaseTwo.lean"]
    previous.update({
        "NextRiemannChallenge/Audit.lean": "db7e234d20209a693aaa1ed57fef9c8eb0447aa4a5c13108c48e2a2e940aa19e",
        "README.md": "99e6804e799b1d6f8c8e6368ea4602ed0d460fd7061b8f5de673a709edda01ae",
        "audit_spec.py": "9fb8b7c778bbd91003252151ccd90d4991144d6a0ab49935bd6d7a9d5a35cab5",
    })
    baseline98 = "".join(f"{previous[path]}  {path}\n" for path in sorted(previous))
    require(len(previous) == 64 and hashlib.sha256(baseline98.encode()).hexdigest() ==
            "fc2a5e8f04c5c21ac5acc95401f839dc3091604ffb5d8757f7523a464a957d1b", "XCVIII baseline differs")
    del previous["NextRiemannChallenge/CampaignXXXIVPhaseOne.lean"]
    previous.update({
        "NextRiemannChallenge/Audit.lean": "65cd95f6a8bf62d5458bc857e1375b743217597f20ce3f5e40b6d7e4775301ad",
        "README.md": "2384d85fb569d2fcdad86357b9643edc80c2be0403d9d53da380887bf09343fb",
        "audit_spec.py": "e87482b0f70ca1b01ad9f5583576836c64d93beb42f1064a858ad582dbe404e0",
    })
    baseline97 = "".join(f"{previous[path]}  {path}\n" for path in sorted(previous))
    require(len(previous) == 63 and hashlib.sha256(baseline97.encode()).hexdigest() ==
            "3bea27fbf56493d5509b83c93ac84460f53f9da2ec251a214b67cde66a48a750", "XCVII baseline differs")
    del previous["NextRiemannChallenge/CampaignXXXIIIPhaseOne.lean"]
    previous.update({
        "NextRiemannChallenge/Audit.lean": "8c2b0d98bd6823706431d27c1609b28c01e488e1ff164c0f56edd297556f2aad",
        "README.md": "1e70394dcb8ff243e60b8d0626d3a82d34a8c34aa1d7d5d4845d397df7c667c6",
        "audit_spec.py": "123f2615f9e45730f396eb76f77b751e7db7aa9e16c494c2ea59c85645bf74ab",
    })
    baseline96 = "".join(f"{previous[path]}  {path}\n" for path in sorted(previous))
    require(len(previous) == 62 and hashlib.sha256(baseline96.encode()).hexdigest() ==
            "58478666285ea997215b878605861fa2ac0651b4486ef0d99d44bbc431899a8e", "XCVI baseline differs")
    for module in ("AlternatingSeamCover", "AlternatingSeamCoverSanity"):
        del previous[f"NextRiemannChallenge/{module}.lean"]
    previous.update({
        "NextRiemannChallenge/Audit.lean": "82dc4907087730b94b34563b841100dc202efe35c33f7371e31ae415184fc7ee",
        "README.md": "aac95c7828ecafd635cc7a302a2fe562f616d05b0fdeb17e1248e9f493d6426e",
        "audit_spec.py": "ee4f21f62b2f7315998e76154f1395f3a6eb3a015b6b636a34fc7cd4b7ce7016",
    })
    baseline95 = "".join(f"{previous[path]}  {path}\n" for path in sorted(previous))
    require(len(previous) == 60 and hashlib.sha256(baseline95.encode()).hexdigest() ==
            "ca9309db653222a61c71472bb34b73ab4aa69782739ad5c0f699dec463140d66", "XCV baseline differs")
    del previous["NextRiemannChallenge/CampaignXXXIIPhaseThree.lean"]
    previous.update({
        "NextRiemannChallenge/Audit.lean": "87dfc581a8b9432bc28ccb2cefdbe37366498bf9568fa96a8b44f82c76597a35",
        "README.md": "585d500924a73c6575db2edb35fb439c6c6958afb692034e103c01a0acb7ff7c",
        "audit_spec.py": "2a15621bd112128ac602b79f7b159ad22fe74ffedb09d6fa2b06a1ee08d122fc",
    })
    baseline94 = "".join(f"{previous[path]}  {path}\n" for path in sorted(previous))
    require(len(previous) == 59 and hashlib.sha256(baseline94.encode()).hexdigest() ==
            "7b4dca4be38273c8aec969136de79e545181798b5b87ce64b47efe711879cbe3", "XCIV baseline differs")
    del previous["NextRiemannChallenge/CampaignXXXIIPhaseTwo.lean"]
    previous.update({
        "NextRiemannChallenge/Audit.lean": "fb45ad80307b9e814836602fda67e9b5b0d4c96cc0b5f045df5969218ecd8ba8",
        "README.md": "6ea6bd83f4922be4d33f56c419f76471d86b601b221a14eeab875f5a08777787",
        "audit_spec.py": "076a4c0f5d9e9b050c69625956eede26151a5fd32c967b9713adeeb840a01924",
    })
    baseline93 = "".join(f"{previous[path]}  {path}\n" for path in sorted(previous))
    require(len(previous) == 58 and hashlib.sha256(baseline93.encode()).hexdigest() ==
            "b83ba7743b6e2f801d3346c021ad358fad77f8ab558389383c4ba1e82b70710d", "XCIII baseline differs")
    del previous["NextRiemannChallenge/CampaignXXXIIPhaseOne.lean"]
    previous.update({
        "NextRiemannChallenge/Audit.lean": "739d35ef2067dab30a4f350d97e289e7fe4711b3a311064ea2b11f5d2f37395e",
        "README.md": "4917986eaaac82923aa4f2de2cb54e3d0f6ac67843f436670bb7938c5fc680b1",
        "audit_spec.py": "d54f5c5ed2c40f0c793392cbb3d497cb200d8774257827f6b4e54602a55e0e31",
    })
    baseline92 = "".join(f"{previous[path]}  {path}\n" for path in sorted(previous))
    require(len(previous) == 57 and hashlib.sha256(baseline92.encode()).hexdigest() ==
            "864767f819aed64b6c443ee8e1c85fc7d38d05bbfb296c4d4f2faf0abad5aae1", "XCII baseline differs")
    for module in ("CutLocalizedFiveFlow", "CutLocalizedFiveFlowSanity"):
        del previous[f"NextRiemannChallenge/{module}.lean"]
    previous.update({
        "NextRiemannChallenge/Audit.lean": "19360ec51013ade5c00618c05b0ee276c2eff14d33e1c45b309a40cdc71e2cdf",
        "README.md": "84da9ae9b03426dd2f51f313ed6d37c2b043d00a5cdbb84af60f873eb89f2048",
        "audit_spec.py": "a575f261ee3bbef72c9ecc4aadacc36a4ac5fc0b779b6d0c9ad5ea52c8ce2ed2",
    })
    old_text = "".join(f"{previous[path]}  {path}\n" for path in sorted(previous))
    require(hashlib.sha256(old_text.encode()).hexdigest() ==
            "6d7f0bc89b809dd98ba14db24bb18c0d53c6e623aedaf53bfdfad3d029976f7b", "XCI baseline differs")
    print(f"PASS: AlternatingSeamCover.lean = {lines7} lines; two targeted imports; no proofs; XCV baseline verified")
    print(f"PASS: CutLocalizedFiveFlow.lean = {lines6} lines; targeted Mathlib only; 16 declarations; no proofs")
    print(f"PASS: ThreeComplementCurrent.lean = {lines5} physical lines; targeted Mathlib only; 14 declarations; no proofs")
    print(f"PASS: Challenge.lean = {n} total lines; forbidden tokens = 0")
    print(f"PASS: QuantumPCP.lean = {qn} total lines; all fifty-two frozen module hashes match")
    print(f"PASS: TwoDefectNormalForm.lean = {two_lines} physical lines; pure targeted Mathlib imports; all twelve required definitions; no proofs")
    print(f"PASS: OptimalProofSystem.lean = {opt_lines} total lines; all six required definitions and native inhabitant audit present")
    print(f"PASS: {len(names)} sanity declarations (52 core + {len(qnames)} QuantumPCP + {len(pnames)} PolyUFZTF + {len(snames)} Schinzel + {len(lnames)} QLPE + {len(enames)} EF + {len(psnames)} proof-system foundations + {len(compnames)} native composition + {len(primnames)} native primitives + {len(treenames)} Tree-Hilbert semantics + {len(infnames)} native inference + {len(loopnames)} native loops + {len(pipenames)} native pipeline + 245 LXIX + {counts['CampaignXIXPhaseOne']} LXX + {counts['CampaignXXPhaseOne']} LXXI + {counts['CampaignXXIPhaseOne']} LXXII + {counts['CampaignXXIIPhaseOne']} LXXIII + {counts['CampaignXXIIIPhaseOne']} LXXIV + {counts['CampaignXXIVPhaseOne']} LXXV + {counts['CampaignXXVPhaseOne']} LXXVI + {counts['CampaignXXVIPhaseOne']} LXXVII + {counts['CampaignXXVIIPhaseOne']} LXXVIII + {counts['CampaignXXVIIPhaseTwo']} LXXIX + {counts['CampaignXXVIIPhaseThree']} LXXX + {counts['TwoDefectNormalFormSanity']} LXXXI + {counts['CampaignXXVIIIPhaseOne']} LXXXII + {counts['CampaignXXVIIIPhaseTwo']} LXXXIII + {counts['CampaignXXVIIIPhaseThree']} LXXXIV + {counts['ThreeComplementCurrentSanity']} LXXXV + {counts['ThreeComplementCurrentRefutation']} LXXXVI + {counts['CampaignXXIXPhaseOne']} LXXXVII + {counts['CampaignXXXPhaseOne']} LXXXVIII + {counts['CampaignXXXIPhaseOne']} LXXXIX + {counts['CampaignXXXIPhaseTwo']} XC + {counts['CampaignXXXIPhaseThree']} XCI + {counts['CutLocalizedFiveFlowSanity']} XCII + {counts['CampaignXXXIIPhaseOne']} XCIII + {counts['CampaignXXXIIPhaseTwo']} XCIV + {counts['CampaignXXXIIPhaseThree']} XCV + {counts['AlternatingSeamCoverSanity']} XCVI + {counts['CampaignXXXIIIPhaseOne']} XCVII + {counts['CampaignXXXIVPhaseOne']} XCVIII + {counts['CampaignXXXIVPhaseTwo']} XCIX + {counts['CampaignXXXIVPhaseThree']} C); {len(expected)} axiom audit commands")
    print(f"PASS: {len(entries)} SHA256 entries; Lean and Mathlib v4.37.1 pinned")
    if args.kernel:
        result = subprocess.run(["lake", "env", "lean", str(AUDIT.relative_to(ROOT))],
                                cwd=ROOT, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, check=False)
        print(result.stdout, end="")
        require(result.returncode == 0, "kernel audit exited nonzero")
        seen = set()
        for match in re.finditer(
            r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
            result.stdout,
        ):
            name, ax = match.groups()
            short = name.removeprefix("NextRiemannChallenge.")
            require(short not in seen, f"duplicate axiom output for {name}")
            seen.add(short)
            actual_axioms = set() if ax is None or not ax.strip() else {x.strip() for x in ax.split(",")}
            require(actual_axioms <= ALLOWED, f"unexpected axioms for {name}: {actual_axioms - ALLOWED}")
        require(set(names) == seen, "kernel output coverage mismatch: " + str(set(names) ^ seen))
        print(f"PASS: kernel axiom whitelist for all {len(names)} named sanity lemmas")
    else:
        print("NOTE: static compliance only; use --kernel after lake build for actual proof checks.")

if __name__ == "__main__":
    main()
