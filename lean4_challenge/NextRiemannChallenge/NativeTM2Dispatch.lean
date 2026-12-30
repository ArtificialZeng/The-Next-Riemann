module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.NativeTM2Packet
public import NextRiemannChallenge.NativeTM2Headers
public import NextRiemannChallenge.NativeTM2Register
public import NextRiemannChallenge.NativeTM2MPBranch
public import NextRiemannChallenge.NativeTM2StateParser
public import NextRiemannChallenge.NativeTM2TreePipeline

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge
namespace NativeDispatch
open Turing NativeRegister

abbrev Word := List Bool
abbrev RawNative (f : Word → Word) := Nonempty (TM2ComputableInPolyTime (fun w : Word => w) id f)

theorem nativeComp {f g : Word → Word} (hf : RawNative f) (hg : RawNative g) :
    RawNative (g ∘ f) := by
  obtain ⟨a⟩ := hf
  obtain ⟨b⟩ := hg
  exact TM2ComputableInPolyTime.comp a b

theorem nativeConst (w : Word) : RawNative (fun _ => w) := ⟨constWordComputable w⟩

theorem nativeMap {f : Word → Word} (h : RawNative f) : RawNative (mapHead f) := by
  obtain ⟨a⟩ := h
  exact mapHead_native a

theorem nativeKeep {f : Word → Word} (h : RawNative f) : RawNative (keepHead f) := by
  obtain ⟨a⟩ := h
  exact keepHead_native a

theorem nativeNth {f : Word → Word} (h : RawNative f) (n : Nat) : RawNative (mapNth f n) := by
  obtain ⟨a⟩ := h
  exact mapNth_native a n

theorem nativeTagged {f g : Word → Word} (hf : RawNative f) (hg : RawNative g) :
    RawNative (taggedIf f g) := by
  obtain ⟨a⟩ := hf
  obtain ⟨b⟩ := hg
  exact taggedIf_native a b

/-- Consume a branch tag, preserving the exact selected machine result. -/
def choose (f g : Word → Word) := dropOne ∘ taggedIf f g

theorem choose_native {f g : Word → Word} (hf : RawNative f) (hg : RawNative g) :
    RawNative (choose f g) := nativeComp (nativeTagged hf hg) ⟨dropOne_native⟩

@[simp]
theorem choose_true (f g : Word → Word) (w : Word) :
    choose f g (true::w) = f w := rfl
@[simp]
theorem choose_false (f g : Word → Word) (w : Word) :
    choose f g (false::w) = g w := rfl

abbrev F := encodeBitDigits

def reject : Word → Word := fun _ => [false]
theorem reject_native : RawNative reject := nativeConst [false]

/-- Two empty dummy fields allow the existing three-field transducer to
consume exactly one framed field and leave the arbitrary suffix untouched. -/
def unframeOne : Word → Word := rawTemplateWord (![emitC] : Fin 1 → EmitAtom) ∘ prependBits [false,false]

theorem unframeOne_native : RawNative unframeOne :=
  nativeComp ⟨prependBits_native [false,false]⟩ ⟨rawTemplate_native _⟩

theorem unframeOne_exact (a s : Word) : unframeOne (F a ++ s) = a ++ s := by
  change rawTemplateWord (![emitC] : Fin 1 → EmitAtom) (false::false::(F a++s)) = _
  simp [rawTemplateWord,rawTemplateFields,rawTemplateTail,emitTemplateWord,emitLoaded,emitStackPrefix,
    emitStackAtom,lenientFrame,lenientFrame_exact]

def swapRaw : Word → Word :=
  rawTemplateWord (![emitC,emitB] : Fin 2 → EmitAtom) ∘ prependBits [false]

theorem swapRaw_native : RawNative swapRaw :=
  nativeComp ⟨prependBits_native [false]⟩ ⟨rawTemplate_native _⟩

theorem swapRaw_exact (a b s : Word) : swapRaw (F a ++ F b ++ s) = b++a++s := by
  change rawTemplateWord (![emitC,emitB] : Fin 2 → EmitAtom) (false::(F a++F b++s)) = _
  simp [rawTemplateWord,rawTemplateFields,rawTemplateTail,emitTemplateWord,emitLoaded,emitStackPrefix,
    emitStackAtom,lenientFrame,List.append_assoc,lenientFrame_exact]

def swapFrames : Word → Word :=
  swapRaw ∘ mapNth F 1 ∘ mapHead F

theorem swapFrames_native : RawNative swapFrames :=
  nativeComp (nativeComp (nativeMap frameWord_native) (nativeNth frameWord_native 1)) swapRaw_native

theorem swapFrames_exact (a b s : Word) :
    swapFrames (F a ++ F b ++ s) = F b ++ F a ++ s := by
  simp only [swapFrames,Function.comp_apply,List.append_assoc,mapHead_encode,mapNth,keepHead_encode]
  rw [← List.append_assoc (F (F a)), swapRaw_exact]
  simp [List.append_assoc]

/-- Decode a single formula from the first framed field. The unread residual
becomes the first field again, followed by the extracted formula and the
untouched suffix. Error is unambiguously the single false bit. -/
def parseOneCore : Word → Word :=
  choose (prependBits [true] ∘ swapFrames) reject ∘ unframeOne ∘ mapHead splitRawPacket

theorem parseOneCore_native : RawNative parseOneCore :=
  nativeComp (nativeComp (nativeMap splitRawPacket_native) unframeOne_native)
    (choose_native (nativeComp swapFrames_native ⟨prependBits_native [true]⟩) reject_native)

theorem parseOneCore_hit (p : Formula) (t s : Word) :
    parseOneCore (F (encodeFormula p++t) ++ s) =
      true :: (F t ++ F (encodeFormula p) ++ s) := by
  simp only [parseOneCore,Function.comp_apply,mapHead_encode,unframeOne_exact,splitRawPacket_encode]
  rw [List.cons_append, choose_true]
  simp only [Function.comp_apply]
  rw [swapFrames_exact]
  rfl

theorem parseOneCore_miss (w s : Word) (h : rawFormulaSplit w = none) :
    parseOneCore (F w ++ s) = [false] := by
  simp only [parseOneCore,Function.comp_apply,mapHead_encode,unframeOne_exact,
    (splitRawPacket_failure_iff w).mpr h,List.singleton_append,choose_false,reject]

def parseOne : Word → Word := choose parseOneCore reject
theorem parseOne_native : RawNative parseOne := choose_native parseOneCore_native reject_native

def parseTwice : Word → Word := parseOne ∘ parseOne
def parseThrice : Word → Word := parseOne ∘ parseTwice
theorem parseTwice_native : RawNative parseTwice := nativeComp parseOne_native parseOne_native
theorem parseThrice_native : RawNative parseThrice := nativeComp parseTwice_native parseOne_native

@[simp]
theorem parseOne_error : parseOne [false] = [false] := rfl
theorem parseOne_hit (p : Formula) (t s : Word) :
    parseOne (true::(F (encodeFormula p++t) ++ s)) =
      true :: (F t ++ F (encodeFormula p) ++ s) := parseOneCore_hit p t s
theorem parseOne_miss (w s : Word) (h : rawFormulaSplit w = none) :
    parseOne (true::(F w ++ s)) = [false] := parseOneCore_miss w s h

/-- Operand reversal is only a renaming of the fixed three physical field
indices. The template consumes exactly the parsed operands. -/
def revField : Option Bool → Option Bool
  | none => some true
  | some false => some false
  | some true => none

def revAtom : EmitAtom → EmitAtom
  | .inl b => .inl b
  | .inr r => .inr (revField r)

def revTemplate {m : Nat} (t : Fin m → EmitAtom) : Fin m → EmitAtom := revAtom ∘ t

theorem revTemplate_prefix {m : Nat} (t : Fin m → EmitAtom) (v : Option Bool → Word)
    (k : Nat) (hk : k ≤ m) :
    emitStackPrefix (revTemplate t) (emitLoaded (revTemplate t) v) k hk =
      emitStackPrefix t (emitLoaded t (v ∘ revField)) k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [emitStackPrefix]
    rw [ih (by omega)]
    cases h : t ⟨k,by omega⟩ <;> simp [emitStackAtom,emitLoaded,revTemplate,revAtom,h]

theorem revTemplate_word {m : Nat} (t : Fin m → EmitAtom) (v : Option Bool → Word) :
    emitTemplateWord (revTemplate t) v = emitTemplateWord t (v ∘ revField) :=
  revTemplate_prefix t v m (by omega)

def emitRev {m : Nat} (t : Fin m → EmitAtom) (two : Bool) : Word → Word :=
  rawTemplateWord (revTemplate t) ∘ prependBits (if two then [false] else [])

theorem emitRev_native {m : Nat} (t : Fin m → EmitAtom) (two : Bool) : RawNative (emitRev t two) :=
  nativeComp ⟨prependBits_native _⟩ ⟨rawTemplate_native _⟩

/-- Emission leaves the stack frame untouched. Re-frame only the newly
emitted formula, not the remaining state. -/
def repacketFormula : Word → Word :=
  keepHead unframeOne ∘ dropOne ∘ splitRawPacket

theorem repacketFormula_native : RawNative repacketFormula :=
  nativeComp (nativeComp splitRawPacket_native ⟨dropOne_native⟩) (nativeKeep unframeOne_native)

theorem repacketFormula_exact (p : Formula) (s : Word) :
    repacketFormula (encodeFormula p++s) = F (encodeFormula p) ++ s := by
  simp only [repacketFormula,Function.comp_apply,splitRawPacket_encode,dropOne, List.tail_cons,
    keepHead_encode]
  have h := unframeOne_exact s []
  simpa using congrArg (fun t => F (encodeFormula p) ++ t) (by simpa using h : unframeOne (F s) = s)

def finishAxiom {m : Nat} (t : Fin m → EmitAtom) (two : Bool) : Word → Word :=
  rawTemplateWord (![emitT,emitT,emitB,emitC,emitA] : Fin 5 → EmitAtom) ∘
    keepHead (repacketFormula ∘ emitRev t two)

theorem finishAxiom_native {m : Nat} (t : Fin m → EmitAtom) (two : Bool) :
    RawNative (finishAxiom t two) :=
  nativeComp (nativeKeep (nativeComp (emitRev_native t two) repacketFormula_native))
    ⟨rawTemplate_native _⟩

theorem finishAxiom_reassemble (u a s : Word) :
    rawTemplateWord (![emitT,emitT,emitB,emitC,emitA] : Fin 5 → EmitAtom) (F u++F a++F s) =
      true::true::(a++s++u) := by
  simp [rawTemplateWord,rawTemplateFields,rawTemplateTail,emitTemplateWord,emitLoaded,emitStackPrefix,
    emitStackAtom,List.append_assoc,lenientFrame_exact]
  have h := lenientFrame_exact s []
  simp [show lenientFrame (F s) = (s,[]) by simpa using h]

def axBranch {m : Nat} (t : Fin m → EmitAtom) (two : Bool) : Word → Word :=
  choose (finishAxiom t two) reject ∘ (if two then parseTwice else parseThrice) ∘ prependBits [true]

theorem axBranch_native {m : Nat} (t : Fin m → EmitAtom) (two : Bool) :
    RawNative (axBranch t two) := by
  have hp : RawNative (if two then parseTwice else parseThrice) := by
    cases two <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      first | exact parseTwice_native | exact parseThrice_native
  exact nativeComp (nativeComp ⟨prependBits_native [true]⟩ hp) (choose_native (finishAxiom_native t two) reject_native)

/-- Frozen parser fuel is chosen from the complete unread word, so decoding
a later operand with that same fuel is identical to the unbounded scanner. -/
theorem parseOne_decode (fuel : Nat) (w s : Word) (h : w.length ≤ fuel) :
    parseOne (true::(F w++s)) =
      match decodeFormulaPrefix fuel w with
      | none => [false]
      | some (p,t) => true::(F t++F (encodeFormula p)++s) := by
  cases hd : decodeFormulaPrefix fuel w with
  | none =>
    have H : rawFormulaSplit w = none := by
      cases he : rawFormulaSplit w with
      | none => rfl
      | some z =>
        obtain ⟨a,t⟩ := z
        obtain ⟨hw,p,rfl⟩ := (rawFormulaSplit_iff w a t).mp he
        have hp : p.size ≤ fuel := by
          rw [hw,List.length_append,encodeFormula_exact_length] at h
          omega
        rw [hw,decodeFormulaPrefix_roundtrip p fuel t hp] at hd
        contradiction
    exact parseOne_miss w s H
  | some pair =>
    obtain ⟨p,t⟩ := pair
    rw [decodeFormulaPrefix_sound fuel w t p hd]
    exact parseOne_hit p t s

theorem decode_tail_le (fuel : Nat) (w : Word) (p : Formula) (t : Word)
    (h : decodeFormulaPrefix fuel w = some (p,t)) : t.length ≤ w.length := by
  rw [decodeFormulaPrefix_sound fuel w t p h,List.length_append]
  omega

theorem emitRev_ax1 (p q : Formula) (s : Word) :
    emitRev emitAx1Template true (F (encodeFormula q)++F (encodeFormula p)++s) =
      encodeFormula (p.imp (q.imp p)) ++ s := by
  simp [emitRev,Function.comp_apply,prependBits,rawTemplateWord,rawTemplateFields,rawTemplateTail,
    lenientFrame,lenientFrame_exact,List.append_assoc,revTemplate,revAtom,emitTemplateWord,emitLoaded,
    emitStackPrefix,emitStackAtom,emitAx1Template,revField,encodeFormula]

theorem emitRev_ax3 (p q : Formula) (s : Word) :
    emitRev emitAx3Template true (F (encodeFormula q)++F (encodeFormula p)++s) =
      encodeFormula ((p.neg.imp q.neg).imp (q.imp p)) ++ s := by
  simp [emitRev,Function.comp_apply,prependBits,rawTemplateWord,rawTemplateFields,rawTemplateTail,
    lenientFrame,lenientFrame_exact,List.append_assoc,revTemplate,revAtom,emitTemplateWord,emitLoaded,
    emitStackPrefix,emitStackAtom,emitAx3Template,revField,encodeFormula,Formula.neg]

theorem emitRev_ax2 (p q r : Formula) (s : Word) :
    emitRev emitAx2Template false (F (encodeFormula r)++F (encodeFormula q)++F (encodeFormula p)++s) =
      encodeFormula ((p.imp (q.imp r)).imp ((p.imp q).imp (p.imp r))) ++ s := by
  simp [emitRev,Function.comp_apply,prependBits,rawTemplateWord,rawTemplateFields,rawTemplateTail,
    lenientFrame_exact,List.append_assoc,revTemplate,revAtom,emitTemplateWord,emitLoaded,
    emitStackPrefix,emitStackAtom,emitAx2Template,revField,encodeFormula]

theorem finishAxiom_ax1 (p q : Formula) (s u : Word) :
    finishAxiom emitAx1Template true (F u++F (encodeFormula q)++F (encodeFormula p)++F s) =
      true::true::(encodeFormula (p.imp (q.imp p))++s++u) := by
  simp only [finishAxiom,Function.comp_apply,List.append_assoc,keepHead_encode]
  rw [← List.append_assoc (F (encodeFormula q)), emitRev_ax1, repacketFormula_exact]
  simpa [List.append_assoc] using finishAxiom_reassemble u (encodeFormula (p.imp (q.imp p))) s

theorem finishAxiom_ax3 (p q : Formula) (s u : Word) :
    finishAxiom emitAx3Template true (F u++F (encodeFormula q)++F (encodeFormula p)++F s) =
      true::true::(encodeFormula ((p.neg.imp q.neg).imp (q.imp p))++s++u) := by
  simp only [finishAxiom,Function.comp_apply,List.append_assoc,keepHead_encode]
  rw [← List.append_assoc (F (encodeFormula q)), emitRev_ax3, repacketFormula_exact]
  simpa [List.append_assoc] using finishAxiom_reassemble u (encodeFormula ((p.neg.imp q.neg).imp (q.imp p))) s

theorem finishAxiom_ax2 (p q r : Formula) (s u : Word) :
    finishAxiom emitAx2Template false
      (F u++F (encodeFormula r)++F (encodeFormula q)++F (encodeFormula p)++F s) =
      true::true::(encodeFormula ((p.imp (q.imp r)).imp ((p.imp q).imp (p.imp r)))++s++u) := by
  simp only [finishAxiom,Function.comp_apply,List.append_assoc,keepHead_encode]
  have h := emitRev_ax2 p q r (F s)
  simp only [List.append_assoc] at h
  rw [h,repacketFormula_exact]
  simpa [List.append_assoc] using
    finishAxiom_reassemble u (encodeFormula ((p.imp (q.imp r)).imp ((p.imp q).imp (p.imp r)))) s

theorem axBranch_ax1 (s : List Formula) (w : Word) (fuel : Nat) (h : w.length ≤ fuel) :
    axBranch emitAx1Template true (F w++F (encodeFormulaList s)) =
      treeHilbertStateEncode (do
        let (p,t) ← decodeFormulaPrefix fuel w
        let (q,u) ← decodeFormulaPrefix fuel t
        pure ((p.imp (q.imp p))::s,u)) := by
  simp only [axBranch,Function.comp_apply,prependBits, List.singleton_append, ite_true, parseTwice]
  rw [parseOne_decode fuel w _ h]
  cases hp : decodeFormulaPrefix fuel w with
  | none => simp [parseOne_error,choose,taggedIf,reject,dropOne,treeHilbertStateEncode]
  | some z =>
    obtain ⟨p,t⟩ := z
    have ht := (decode_tail_le _ _ _ _ hp).trans h
    simp only [List.append_assoc]
    rw [parseOne_decode fuel t _ ht]
    cases hq : decodeFormulaPrefix fuel t with
    | none => simp [choose,taggedIf,reject,dropOne,treeHilbertStateEncode,hq]
    | some z =>
      obtain ⟨q,u⟩ := z
      simp only [choose_true]
      have hh := finishAxiom_ax1 p q (encodeFormulaList s) u
      simp only [List.append_assoc] at hh ⊢
      rw [hh]
      simp [treeHilbertStateEncode,encodeFormulaList,List.append_assoc,hq]

theorem axBranch_ax3 (s : List Formula) (w : Word) (fuel : Nat) (h : w.length ≤ fuel) :
    axBranch emitAx3Template true (F w++F (encodeFormulaList s)) =
      treeHilbertStateEncode (do
        let (p,t) ← decodeFormulaPrefix fuel w
        let (q,u) ← decodeFormulaPrefix fuel t
        pure (((p.neg.imp q.neg).imp (q.imp p))::s,u)) := by
  simp only [axBranch,Function.comp_apply,prependBits,List.singleton_append,ite_true,parseTwice]
  rw [parseOne_decode fuel w _ h]
  cases hp : decodeFormulaPrefix fuel w with
  | none => simp [parseOne_error,choose,taggedIf,reject,dropOne,treeHilbertStateEncode]
  | some z =>
    obtain ⟨p,t⟩ := z
    have ht := (decode_tail_le _ _ _ _ hp).trans h
    simp only [List.append_assoc]
    rw [parseOne_decode fuel t _ ht]
    cases hq : decodeFormulaPrefix fuel t with
    | none => simp [choose,taggedIf,reject,dropOne,treeHilbertStateEncode,hq]
    | some z =>
      obtain ⟨q,u⟩ := z
      simp only [choose_true]
      have hh := finishAxiom_ax3 p q (encodeFormulaList s) u
      simp only [List.append_assoc] at hh ⊢
      rw [hh]
      simp [treeHilbertStateEncode,encodeFormulaList,List.append_assoc,hq]

theorem axBranch_ax2 (s : List Formula) (w : Word) (fuel : Nat) (h : w.length ≤ fuel) :
    axBranch emitAx2Template false (F w++F (encodeFormulaList s)) =
      treeHilbertStateEncode (do
        let (p,t) ← decodeFormulaPrefix fuel w
        let (q,u) ← decodeFormulaPrefix fuel t
        let (r,v) ← decodeFormulaPrefix fuel u
        pure (((p.imp (q.imp r)).imp ((p.imp q).imp (p.imp r)))::s,v)) := by
  simp only [axBranch,Function.comp_apply,prependBits,List.singleton_append,Bool.false_eq_true,
    ite_false,parseThrice,parseTwice]
  rw [parseOne_decode fuel w _ h]
  cases hp : decodeFormulaPrefix fuel w with
  | none => simp [parseOne_error,choose,taggedIf,reject,dropOne,treeHilbertStateEncode]
  | some z =>
    obtain ⟨p,t⟩ := z
    have ht := (decode_tail_le _ _ _ _ hp).trans h
    simp only [List.append_assoc]
    rw [parseOne_decode fuel t _ ht]
    cases hq : decodeFormulaPrefix fuel t with
    | none => simp [parseOne_error,choose,taggedIf,reject,dropOne,treeHilbertStateEncode,hq]
    | some z =>
      obtain ⟨q,u⟩ := z
      have hu := (decode_tail_le _ _ _ _ hq).trans ht
      simp only [List.append_assoc]
      rw [parseOne_decode fuel u _ hu]
      cases hr : decodeFormulaPrefix fuel u with
      | none => simp [choose,taggedIf,reject,dropOne,treeHilbertStateEncode,hq,hr]
      | some z =>
        obtain ⟨r,v⟩ := z
        simp only [choose_true]
        have hh := finishAxiom_ax2 p q r (encodeFormulaList s) v
        simp only [List.append_assoc] at hh ⊢
        rw [hh]
        simp [treeHilbertStateEncode,encodeFormulaList,List.append_assoc,hq,hr]

/-- Classify an opcode, preserving both bits and putting the remaining raw
instruction bytes in a single frame. Idle and truncated states are distinct. -/
def packOpcode : Word → Word :=
  taggedApply true (taggedIf (taggedIf F F) (taggedIf F F)) ∘ opcodeClass

theorem packOpcode_native : RawNative packOpcode := by
  have h := nativeTagged frameWord_native frameWord_native
  obtain ⟨w⟩ := nativeTagged h h
  exact nativeComp ⟨opcodeClass_native⟩ (taggedApply_native w true)

theorem packOpcode_empty : packOpcode [] = [false,false] := rfl
theorem packOpcode_truncated (b : Bool) : packOpcode [b] = [false,true] := rfl
theorem packOpcode_valid (a b : Bool) (w : Word) :
    packOpcode (a::b::w) = true::a::b::F w := by
  cases a <;> cases b <;> rfl

/-- The MP input is a canonical raw state, with the consumed opcode removed. -/
def mpBranch : Word → Word := mpBranchState ∘ prependBits [true] ∘ swapRaw
theorem mpBranch_native : RawNative mpBranch :=
  nativeComp (nativeComp swapRaw_native ⟨prependBits_native [true]⟩) mpBranchState_native

theorem mpBranch_canonical (s : List Formula) (u : Word) :
    mpBranch (F u++F (encodeFormulaList s)) =
      treeHilbertStateEncode ((treeHilbertStep .mp s).map fun t => (t,u)) := by
  have h := swapRaw_exact u (encodeFormulaList s) []
  simp only [List.append_nil] at h
  simp only [mpBranch,Function.comp_apply,h,prependBits,List.singleton_append]
  exact mpBranchState_canonical s u

def idleBranch : Word → Word := prependBits [true] ∘ unframeOne
theorem idleBranch_native : RawNative idleBranch := nativeComp unframeOne_native ⟨prependBits_native [true]⟩

def branchOpcodes : Word → Word :=
  choose (choose mpBranch (axBranch emitAx3Template true))
    (choose (axBranch emitAx2Template false) (axBranch emitAx1Template true))

theorem branchOpcodes_native : RawNative branchOpcodes :=
  choose_native (choose_native mpBranch_native (axBranch_native _ _))
    (choose_native (axBranch_native _ _) (axBranch_native _ _))

def routePacket : Word → Word := choose branchOpcodes (choose reject idleBranch)

theorem routePacket_native : RawNative routePacket :=
  choose_native branchOpcodes_native (choose_native reject_native idleBranch_native)

/-- Dispatch through opcode packet and preserve the framed stack. -/
def prepDispatch : Word → Word := swapRaw ∘ mapNth packOpcode 1 ∘ mapHead F

theorem prepDispatch_native : RawNative prepDispatch :=
  nativeComp (nativeComp (nativeMap frameWord_native) (nativeNth packOpcode_native 1)) swapRaw_native

theorem prepDispatch_exact (s u : Word) :
    prepDispatch (F s ++ F u) = packOpcode u ++ F s := by
  simp only [prepDispatch,Function.comp_apply,mapHead_encode,mapNth,keepHead_encode]
  have h := mapHead_encode packOpcode u []
  simp only [List.append_nil] at h
  rw [h]
  have h' := swapRaw_exact (F s) (packOpcode u) []
  simpa using h'

def activeDispatch : Word → Word := routePacket ∘ prepDispatch

theorem activeDispatch_native : RawNative activeDispatch :=
  nativeComp prepDispatch_native routePacket_native

theorem activeDispatch_canonical (s : List Formula) (u : Word) :
    activeDispatch (F (encodeFormulaList s) ++ F u) =
      treeHilbertStateEncode (treeHilbertStreamStep (some (s,u))) := by
  simp only [activeDispatch,Function.comp_apply,prepDispatch_exact]
  cases u with
  | nil =>
    simp only [packOpcode_empty,List.cons_append,List.nil_append,routePacket,choose_false,idleBranch,Function.comp_apply]
    have h := unframeOne_exact (encodeFormulaList s) []
    simpa [prependBits,treeHilbertStreamStep,treeHilbertStateEncode] using congrArg (List.cons true) (by simpa using h : unframeOne (F (encodeFormulaList s)) = encodeFormulaList s)
  | cons a u =>
    cases u with
    | nil => simp [packOpcode_truncated,routePacket,reject,treeHilbertStateEncode,treeHilbertStreamStep,treeHilbertDecodeOp]
    | cons b w =>
      simp only [packOpcode_valid,List.cons_append,routePacket,choose_true,branchOpcodes]
      have h : w.length ≤ (a::b::w).length := by simp; omega
      cases a <;> cases b
      · simp only [choose_false]
        rw [axBranch_ax1 s w (false::false::w).length h]
        simp [treeHilbertStreamStep,treeHilbertDecodeOp,treeHilbertStep,Option.bind_assoc]
      · simp only [choose_false,choose_true]
        rw [axBranch_ax2 s w (false::true::w).length h]
        simp [treeHilbertStreamStep,treeHilbertDecodeOp,treeHilbertStep,Option.bind_assoc]
      · simp only [choose_true,choose_false]
        rw [axBranch_ax3 s w (true::false::w).length h]
        simp [treeHilbertStreamStep,treeHilbertDecodeOp,treeHilbertStep,Option.bind_assoc]
      · simp only [choose_true]
        rw [mpBranch_canonical]
        simp [treeHilbertStreamStep,treeHilbertDecodeOp,Option.map_eq_bind]

end NativeDispatch
end NextRiemannChallenge

namespace NextRiemannChallenge
open NativeDispatch

/-- The serialized dispatcher first validates the entire state, then routes
a single opcode. All branches have actual native machines and the parser
status has no ambiguity with an empty formula stack. -/
def treeHilbertNativeStep : List Bool → List Bool :=
  choose activeDispatch reject ∘ stateSplitWord

theorem treeHilbertNativeStep_eq (w : List Bool) :
    treeHilbertNativeStep w = treeHilbertSerializedStep w := by
  cases h : treeHilbertStateDecode w with
  | none =>
    simp [treeHilbertNativeStep,stateSplitWord,h,treeHilbertSerializedStep,
      treeHilbertStreamStep,treeHilbertStateEncode,reject]
  | some z =>
    obtain ⟨s,u⟩ := z
    simp [treeHilbertNativeStep,stateSplitWord,h,treeHilbertSerializedStep,
      activeDispatch_canonical]

theorem treeHilbertSerializedStep_native :
    Nonempty (Turing.TM2ComputableInPolyTime (fun w : List Bool => w) id treeHilbertSerializedStep) := by
  have h : RawNative treeHilbertNativeStep :=
    nativeComp ⟨stateSplitWord_native⟩ (choose_native activeDispatch_native reject_native)
  have he : treeHilbertNativeStep = treeHilbertSerializedStep := funext treeHilbertNativeStep_eq
  rw [he] at h
  exact h

theorem treeHilbertCandidate_native :
    Nonempty (Turing.TM2ComputableInPolyTime (fun w : List Bool => w) id treeHilbertCandidate) := by
  obtain ⟨h⟩ := treeHilbertSerializedStep_native
  exact treeHilbertCandidate_native_of_step h

end NextRiemannChallenge
