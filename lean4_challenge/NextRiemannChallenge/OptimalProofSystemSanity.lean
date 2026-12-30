module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.OptimalProofSystem
public import NextRiemannChallenge.TreeHilbertSemantics
public import NextRiemannChallenge.NativeTM2Dispatch

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge

open Turing

theorem proofMap_image_iff (P : ProofMap) :
    ProofMapSound P ∧ ProofMapComplete P ↔
    Set.range P = {u | ∃ p : Formula, p.Tautology ∧ u = encodeFormula p} := by
  constructor
  · rintro ⟨hs,hc⟩
    ext u
    constructor
    · rintro ⟨w,rfl⟩
      exact hs w
    · rintro ⟨p,hp,rfl⟩
      exact hc p hp
  · intro h
    constructor
    · intro w
      have hw : P w ∈ Set.range P := ⟨w,rfl⟩
      rw [h] at hw
      exact hw
    · intro p hp
      have hs : encodeFormula p ∈ {u | ∃ p : Formula, p.Tautology ∧ u = encodeFormula p} :=
        ⟨p,hp,rfl⟩
      rw [← h] at hs
      exact hs

theorem simulates_refl (P : ProofMap) : Simulates P P := by
  refine ⟨Polynomial.X, fun w => ⟨w,rfl,?_⟩⟩
  simp

theorem simulates_trans {P Q R : ProofMap}
    (hpq : Simulates Q P) (hqr : Simulates R Q) : Simulates R P := by
  obtain ⟨A,hA⟩ := hpq
  obtain ⟨B,hB⟩ := hqr
  refine ⟨A.comp B,fun w => ?_⟩
  obtain ⟨v,hv,hvl⟩ := hB w
  obtain ⟨u,hu,hul⟩ := hA v
  refine ⟨u,hu.trans hv,?_⟩
  rw [Polynomial.eval_comp]
  exact hul.trans (natPolynomial_eval_monotone A hvl)

theorem pSimulates_refl (P : ProofMap) : PSimulates P P := by
  exact ⟨id,⟨Turing.idComputableInPolyTime id⟩,fun _ => rfl⟩

theorem pSimulates_trans {P Q R : ProofMap}
    (hpq : PSimulates Q P) (hqr : PSimulates R Q) : PSimulates R P := by
  obtain ⟨f,⟨hf⟩,hfg⟩ := hpq
  obtain ⟨g,⟨hg⟩,hgr⟩ := hqr
  exact ⟨f ∘ g,hg.comp hf,fun w => (hfg (g w)).trans (hgr w)⟩

theorem pSimulates_implies_simulates {P Q : ProofMap}
    (h : PSimulates Q P) : Simulates Q P := by
  obtain ⟨f,⟨hf⟩,he⟩ := h
  obtain ⟨B,hB⟩ := tm2_polytime_output_length_bound hf
  exact ⟨B,fun w => ⟨f w,he w,hB w⟩⟩

theorem polyBounded_simulates {P Q : ProofMap}
    (hP : PolyBounded P) (hQ : IsProofSystem Q) : Simulates Q P := by
  obtain ⟨B,hB⟩ := hP
  obtain ⟨⟨hQt⟩,hQs,_⟩ := hQ
  obtain ⟨C,hC⟩ := tm2_polytime_output_length_bound hQt
  refine ⟨B.comp C,fun w => ?_⟩
  obtain ⟨p,hp,he⟩ := hQs w
  obtain ⟨v,hv,hl⟩ := hB p hp
  refine ⟨v,hv.trans he.symm,?_⟩
  rw [Polynomial.eval_comp]
  rw [← he] at hl
  exact hl.trans (natPolynomial_eval_monotone B (hC w))

theorem noOptimal_implies_noPOptimal :
    NoOptimalProofSystem → NoPOptimalProofSystem := by
  rintro h ⟨P,hP,hPopt⟩
  exact h ⟨P,hP,fun Q hQ => pSimulates_implies_simulates (hPopt Q hQ)⟩

theorem noOptimal_implies_cookReckhow :
    NoOptimalProofSystem → NoPolyBoundedProofSystem := by
  rintro h ⟨P,hP,hPb⟩
  exact h ⟨P,hP,fun Q hQ => polyBounded_simulates hPb hQ⟩

theorem treeHilbertCandidate_isProofSystem
    (h : TM2ComputableInPolyTime id id treeHilbertCandidate) :
    IsProofSystem treeHilbertCandidate :=
  ⟨⟨h⟩,treeHilbertCandidate_sound,treeHilbertCandidate_complete⟩

theorem proofSystem_exists_of_treeHilbertCandidate
    (h : TM2ComputableInPolyTime id id treeHilbertCandidate) :
    ∃ P, IsProofSystem P :=
  ⟨treeHilbertCandidate,treeHilbertCandidate_isProofSystem h⟩

def PconstBits : ProofMap := encodeFormula ∘ Pconst
def PbadBits : ProofMap := encodeFormula ∘ Pbad
def PchainBits : ProofMap := encodeFormula ∘ Pchain

theorem PconstBits_native : Nonempty (TM2ComputableInPolyTime id id PconstBits) :=
  ⟨{ toTM2ComputableAux := Pconst_native.toTM2ComputableAux
     time := Pconst_native.time
     outputsFun := Pconst_native.outputsFun }⟩

theorem PbadBits_native : Nonempty (TM2ComputableInPolyTime id id PbadBits) :=
  ⟨{ toTM2ComputableAux := Pbad_native.toTM2ComputableAux
     time := Pbad_native.time
     outputsFun := Pbad_native.outputsFun }⟩

theorem PchainBits_native : Nonempty (TM2ComputableInPolyTime id id PchainBits) :=
  ⟨{ toTM2ComputableAux := Pchain_native.toTM2ComputableAux
     time := Pchain_native.time
     outputsFun := Pchain_native.outputsFun }⟩

theorem PconstBits_sound : ProofMapSound PconstBits :=
  fun w => ⟨Pconst w,Pconst_sound w,rfl⟩

theorem PconstBits_incomplete : ¬ ProofMapComplete PconstBits := by
  intro h
  apply Pconst_incomplete
  intro p hp
  obtain ⟨w,hw⟩ := h p hp
  exact ⟨w,encodeFormula_injective hw⟩

theorem PconstBits_not_proofSystem : ¬ IsProofSystem PconstBits :=
  fun h => PconstBits_incomplete h.2.2

theorem PbadBits_unsound : ¬ ProofMapSound PbadBits := by
  intro h
  apply Pbad_unsound
  intro w
  obtain ⟨p,hp,he⟩ := h w
  have hEq : Pbad w = p := encodeFormula_injective he
  rw [hEq]
  exact hp

theorem PbadBits_not_proofSystem : ¬ IsProofSystem PbadBits :=
  fun h => PbadBits_unsound h.2.1

theorem PchainBits_sound : ProofMapSound PchainBits :=
  fun w => ⟨Pchain w,Pchain_sound w,rfl⟩

theorem PchainBits_incomplete : ¬ ProofMapComplete PchainBits := by
  intro h
  apply Pchain_incomplete
  intro p hp
  obtain ⟨w,hw⟩ := h p hp
  exact ⟨w,encodeFormula_injective hw⟩

theorem PchainBits_infinite_image : (Set.range PchainBits).Infinite := by
  have hi : Function.Injective (fun n : ℕ => PchainBits (List.replicate n true)) :=
    encodeFormula_injective.comp Pchain_replicate_injective
  exact (Set.infinite_range_of_injective hi).mono (by
    rintro _ ⟨n,rfl⟩
    exact ⟨List.replicate n true,rfl⟩)

theorem PchainBits_not_proofSystem : ¬ IsProofSystem PchainBits :=
  fun h => PchainBits_incomplete h.2.2

end NextRiemannChallenge

namespace NextRiemannChallenge

theorem treeHilbertCandidate_ax1_bot :
    treeHilbertCandidate [false,false,false,false,false,false] =
      encodeFormula (Formula.bot.imp (Formula.bot.imp Formula.bot)) := by
  exact treeHilbertCandidate_of_trace [.ax1 .bot .bot] _ rfl

theorem treeHilbertCandidate_ax1_bot_nonfallback :
    treeHilbertCandidate [false,false,false,false,false,false] ≠
      encodeFormula (Formula.bot.imp Formula.bot) := by
  rw [treeHilbertCandidate_ax1_bot]
  intro he
  have h := (Formula.imp.inj (encodeFormula_injective he)).2
  cases h

theorem treeHilbertCandidate_reject_trailing_bit :
    treeHilbertCandidate [false,false,false,false,false,false,true] =
      encodeFormula (Formula.bot.imp Formula.bot) :=
  treeHilbertCandidate_trailing_junk [.ax1 .bot .bot] true

theorem treeHilbertCandidate_reject_truncated_formula :
    treeHilbertCandidate [false,false,false,false,false] =
      encodeFormula (Formula.bot.imp Formula.bot) := by decide

theorem treeHilbertCandidate_reject_two_conclusions :
    treeHilbertCandidate [false,false,false,false,false,false,
      false,false,false,false,false,false] =
      encodeFormula (Formula.bot.imp Formula.bot) := by decide

theorem treeHilbertCandidate_reject_invalid_mp :
    treeHilbertCandidate [false,false,false,false,false,false,
      false,false,false,false,false,false,true,true] =
      encodeFormula (Formula.bot.imp Formula.bot) := by decide

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- A real three-instruction certificate whose last opcode is MP, not only
an encoding of a single Hilbert schema. -/
theorem treeHilbertCandidate_valid_mp :
    let p := Formula.bot.imp (Formula.bot.imp Formula.bot)
    treeHilbertCandidate (treeHilbertEncode [.ax1 p .bot,.ax1 .bot .bot,.mp]) =
      encodeFormula (Formula.bot.imp p) := by
  dsimp
  exact treeHilbertCandidate_of_trace _ _ rfl

theorem treeHilbertCandidate_reject_trailing_mp :
    let p := Formula.bot.imp (Formula.bot.imp Formula.bot)
    treeHilbertCandidate (treeHilbertEncode [.ax1 p .bot,.ax1 .bot .bot,.mp,.mp]) =
      encodeFormula (Formula.bot.imp Formula.bot) := by decide

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing

/-- The native dispatcher and verified pipeline supply an actual inhabitant. -/
theorem treeHilbert_isProofSystem : IsProofSystem treeHilbertCandidate := by
  obtain ⟨h⟩ := treeHilbertCandidate_native
  exact treeHilbertCandidate_isProofSystem h

theorem proofSystem_exists : ∃ P, IsProofSystem P :=
  ⟨treeHilbertCandidate,treeHilbert_isProofSystem⟩

theorem treeHilbertProofSystem_image :
    Set.range treeHilbertCandidate =
      {u | ∃ p : Formula, p.Tautology ∧ u = encodeFormula p} :=
  (proofMap_image_iff _).mp treeHilbert_isProofSystem.2

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing

theorem pSimulates_output_power_bound {Q P : ProofMap} (h : PSimulates Q P) :
    ∃ C d : ℕ, 0 < C ∧ ∀ w, ∃ v, P v = Q w ∧ v.length ≤ C*(w.length+1)^d := by
  obtain ⟨f,⟨hf⟩,he⟩ := h
  obtain ⟨C,d,hC,hB⟩ := tm2_polytime_output_power_bound hf
  exact ⟨C,d,hC,fun w => ⟨f w,he w,hB w⟩⟩

theorem noOptimalProofSystem_implies_noPOptimalProofSystem :
    NoOptimalProofSystem → NoPOptimalProofSystem := noOptimal_implies_noPOptimal

theorem noOptimalProofSystem_implies_noPolyBoundedProofSystem :
    NoOptimalProofSystem → NoPolyBoundedProofSystem := noOptimal_implies_cookReckhow

theorem treeHilbertProofSystem_empty :
    treeHilbertCandidate [] = encodeFormula (Formula.bot.imp Formula.bot) :=
  treeHilbertCandidate_empty

theorem treeHilbertProofSystem_underflow :
    treeHilbertCandidate [true,true] = encodeFormula (Formula.bot.imp Formula.bot) :=
  treeHilbertCandidate_underflow

theorem nativeStep_malformed_stack :
    treeHilbertNativeStep [true,true,true,true,false] = [false] := by
  rw [treeHilbertNativeStep_eq]
  decide

theorem nativeStep_idle :
    treeHilbertNativeStep (treeHilbertStateEncode (some ([Formula.bot],[]))) =
      treeHilbertStateEncode (some ([Formula.bot],[])) := by
  rw [treeHilbertNativeStep_eq,treeHilbertSerializedStep,treeHilbertState_roundtrip]
  rfl

theorem nativeStep_truncated_opcode :
    treeHilbertNativeStep (treeHilbertStateEncode (some ([],[false]))) = [false] := by
  rw [treeHilbertNativeStep_eq,treeHilbertSerializedStep,treeHilbertState_roundtrip]
  rfl

theorem nativeStep_mp_underflow :
    treeHilbertNativeStep (treeHilbertStateEncode (some ([Formula.bot],[true,true]))) = [false] := by
  rw [treeHilbertNativeStep_eq,treeHilbertSerializedStep,treeHilbertState_roundtrip]
  rfl

end NextRiemannChallenge
