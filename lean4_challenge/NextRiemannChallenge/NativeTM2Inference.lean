module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.NativeTM2Primitives
public import NextRiemannChallenge.ExtendedFregeCompleteness
public import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge
open Turing StateTransition

/-- Prefix scanner: stop at the first completed forest, retaining its suffix. -/
def splitRawFrom : Option Bool → ℕ → List Bool → Option (List Bool × List Bool)
  | none,0,xs => some ([],xs)
  | none,n+1,false::false::xs => (splitRawFrom none n xs).map (fun z => (false::false::z.1,z.2))
  | none,n+1,false::true::xs => (splitRawFrom (some true) n xs).map (fun z => (false::true::z.1,z.2))
  | none,n+1,true::false::xs => (splitRawFrom none (n+2) xs).map (fun z => (true::false::z.1,z.2))
  | none,_+1,_ => none
  | some true,n,false::xs => (splitRawFrom none n xs).map (fun z => (false::z.1,z.2))
  | some _,n,true::b::xs => (splitRawFrom (some b) n xs).map (fun z => (true::b::z.1,z.2))
  | some _,_,_ => none
termination_by _ _ xs => xs.length

/-- Every successful split consumes exactly a prefix accepted by the frozen grammar. -/
theorem splitRawFrom_sound (mode : Option Bool) (n : ℕ) (xs p t : List Bool)
    (h : splitRawFrom mode n xs = some (p,t)) : xs = p++t ∧ rawFormulaFrom mode n p = true := by
  cases mode with
  | none =>
    cases n with
    | zero =>
      simp [splitRawFrom] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [rawFormulaFrom]
    | succ n =>
      cases xs with
      | nil => simp [splitRawFrom] at h
      | cons a xs =>
        cases xs with
        | nil => cases a <;> simp [splitRawFrom] at h
        | cons b xs =>
          cases a <;> cases b
          · cases he : splitRawFrom none n xs with
            | none => simp [splitRawFrom,he] at h
            | some z =>
              obtain ⟨q,r⟩ := z
              simp [splitRawFrom,he] at h
              obtain ⟨rfl,rfl⟩ := h
              obtain ⟨ha,hb⟩ := splitRawFrom_sound none n xs q r he
              simp [ha,rawFormulaFrom,hb]
          · cases he : splitRawFrom (some true) n xs with
            | none => simp [splitRawFrom,he] at h
            | some z =>
              obtain ⟨q,r⟩ := z
              simp [splitRawFrom,he] at h
              obtain ⟨rfl,rfl⟩ := h
              obtain ⟨ha,hb⟩ := splitRawFrom_sound (some true) n xs q r he
              simp [ha,rawFormulaFrom,hb]
          · cases he : splitRawFrom none (n+2) xs with
            | none => simp [splitRawFrom,he] at h
            | some z =>
              obtain ⟨q,r⟩ := z
              simp [splitRawFrom,he] at h
              obtain ⟨rfl,rfl⟩ := h
              obtain ⟨ha,hb⟩ := splitRawFrom_sound none (n+2) xs q r he
              simp [ha,rawFormulaFrom,hb]
          · simp [splitRawFrom] at h
  | some g =>
    cases xs with
    | nil => simp [splitRawFrom] at h
    | cons a xs =>
      cases a with
      | false =>
        cases g with
        | false => simp [splitRawFrom] at h
        | true =>
          cases he : splitRawFrom none n xs with
          | none => simp [splitRawFrom,he] at h
          | some z =>
            obtain ⟨q,r⟩ := z
            simp [splitRawFrom,he] at h
            obtain ⟨rfl,rfl⟩ := h
            obtain ⟨ha,hb⟩ := splitRawFrom_sound none n xs q r he
            simp [ha,rawFormulaFrom,hb]
      | true =>
        cases xs with
        | nil => simp [splitRawFrom] at h
        | cons b xs =>
          cases he : splitRawFrom (some b) n xs with
          | none => simp [splitRawFrom,he] at h
          | some z =>
            obtain ⟨q,r⟩ := z
            simp [splitRawFrom,he] at h
            obtain ⟨rfl,rfl⟩ := h
            obtain ⟨ha,hb⟩ := splitRawFrom_sound (some b) n xs q r he
            simp [ha,rawFormulaFrom,hb]
termination_by xs.length

/-- A grammar-accepted prefix is consumed exactly, even with arbitrary trailing data. -/
theorem splitRawFrom_append (mode : Option Bool) (n : ℕ) (p t : List Bool)
    (h : rawFormulaFrom mode n p = true) : splitRawFrom mode n (p++t) = some (p,t) := by
  cases mode with
  | none =>
    cases n with
    | zero =>
      cases p with
      | nil => simp [splitRawFrom]
      | cons a p => simp [rawFormulaFrom] at h
    | succ n =>
      cases p with
      | nil => simp [rawFormulaFrom] at h
      | cons a p =>
        cases p with
        | nil => cases a <;> simp [rawFormulaFrom] at h
        | cons b p =>
          cases a <;> cases b
          · have H := splitRawFrom_append none n p t (by simpa [rawFormulaFrom] using h)
            simp [splitRawFrom,H]
          · have H := splitRawFrom_append (some true) n p t (by simpa [rawFormulaFrom] using h)
            simp [splitRawFrom,H]
          · have H := splitRawFrom_append none (n+2) p t (by simpa [rawFormulaFrom] using h)
            simp [splitRawFrom,H]
          · simp [rawFormulaFrom] at h
  | some g =>
    cases p with
    | nil => simp [rawFormulaFrom] at h
    | cons a p =>
      cases a with
      | false =>
        cases g with
        | false => simp [rawFormulaFrom] at h
        | true =>
          have H := splitRawFrom_append none n p t (by simpa [rawFormulaFrom] using h)
          simp [splitRawFrom,H]
      | true =>
        cases p with
        | nil => simp [rawFormulaFrom] at h
        | cons b p =>
          have H := splitRawFrom_append (some b) n p t (by simpa [rawFormulaFrom] using h)
          simp [splitRawFrom,H]
termination_by p.length

def rawFormulaSplit (w : List Bool) := splitRawFrom none 1 w

theorem rawFormulaSplit_iff (w q t : List Bool) :
    rawFormulaSplit w = some (q,t) ↔ w=q++t ∧ ∃ p : Formula, q=encodeFormula p := by
  constructor
  · intro h
    obtain ⟨hw,hq⟩ := splitRawFrom_sound none 1 w q t h
    exact ⟨hw,(rawFormulaOK_iff q).mp hq⟩
  · rintro ⟨rfl,p,rfl⟩
    exact splitRawFrom_append none 1 (encodeFormula p) t ((rawFormulaOK_iff _).mpr ⟨p,rfl⟩)

theorem rawFormulaSplit_encode (p : Formula) (tail : List Bool) :
    rawFormulaSplit (encodeFormula p ++ tail) = some (encodeFormula p,tail) :=
  (rawFormulaSplit_iff _ _ _).mpr ⟨rfl,p,rfl⟩

/-- The genuine frozen prefix parser returns the very same prefix and suffix. -/
theorem rawFormulaSplit_decode (w : List Bool) (p : Formula) (tail : List Bool) :
    rawFormulaSplit w = some (encodeFormula p,tail) ↔
      decodeFormulaPrefix w.length w = some (p,tail) := by
  constructor
  · intro h
    have hw := (rawFormulaSplit_iff _ _ _).mp h |>.1
    have hs : p.size ≤ w.length := by rw [hw,List.length_append,encodeFormula_exact_length]; omega
    rw [hw] at hs ⊢
    exact decodeFormulaPrefix_roundtrip p _ tail hs
  · intro h
    exact (rawFormulaSplit_iff _ _ _).mpr ⟨decodeFormulaPrefix_sound w.length w tail p h,p,rfl⟩

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing StateTransition

/-- Push the framed representation of a word into a reversed accumulator,
not including its terminal delimiter. -/
def splitFrameAcc : List Bool → List Bool → List Bool
  | [],acc => acc
  | b::xs,acc => splitFrameAcc xs (b::true::acc)

theorem splitFrameAcc_append (a b acc : List Bool) :
    splitFrameAcc (a++b) acc = splitFrameAcc b (splitFrameAcc a acc) := by
  induction a generalizing acc with
  | nil => rfl
  | cons a as ih => simp [splitFrameAcc,ih]

theorem splitFrameAcc_rev (w acc : List Bool) :
    false :: splitFrameAcc w acc = (encodeBitDigits w).reverse ++ acc := by
  induction w generalizing acc with
  | nil => rfl
  | cons b w ih =>
    rw [splitFrameAcc, ih]
    simp [encodeBitDigits,List.reverse_cons,List.append_assoc]

def splitPacketRev (p t acc : List Bool) : List Bool :=
  false :: splitFrameAcc t (false :: splitFrameAcc p acc)

def splitResultFrom (mode : Option Bool) (n : ℕ) (w acc : List Bool) : List Bool :=
  match splitRawFrom mode n w with
  | none => [false]
  | some (p,t) => splitPacketRev p t acc

def splitRawPacket (w : List Bool) : List Bool :=
  (splitResultFrom none 1 w [true]).reverse

theorem splitRawPacket_spec (w : List Bool) : splitRawPacket w =
    match rawFormulaSplit w with
    | none => [false]
    | some (p,t) => true :: (encodeBitDigits p ++ encodeBitDigits t) := by
  unfold splitRawPacket splitResultFrom rawFormulaSplit
  split
  · rfl
  · simp [splitPacketRev,splitFrameAcc_rev,List.reverse_append]

abbrev SplitStmt := TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 7) RawState

def splitGoto (l : Fin 7) : SplitStmt := .load (fun _ => (none,none)) (.goto fun _ => l)
def splitAnswer (b : Bool) : SplitStmt := .push 2 (fun _ => b) (.load (fun _ => (none,none)) .halt)
def splitPushBit (b : RawState → Bool) (s : SplitStmt) : SplitStmt := .push 2 (fun _ => true) (.push 2 b s)

def splitRead (s : SplitStmt) : SplitStmt :=
  .pop 0 (fun v x => (x,v.2))
    (.branch (fun v => v.1.isSome) (splitPushBit (fun v => v.1.getD false) s) s)
def splitReadSecond (s : SplitStmt) : SplitStmt :=
  .pop 0 (fun v y => (v.1,y))
    (.branch (fun v => v.2.isSome) (splitPushBit (fun v => v.2.getD false) s) s)
def splitPending (s : SplitStmt) : SplitStmt := .pop 1 (fun v y => (v.1,y)) s

def splitTagPair : SplitStmt :=
  .branch (fun v => v.2.isNone) (splitGoto 4)
    (.branch (fun v => v.1 = some false)
      (.branch (fun v => v.2 = some false) (splitGoto 1) (splitGoto 2))
      (.branch (fun v => v.2 = some false)
        (.push 1 (fun _ => true) (.push 1 (fun _ => true) (splitGoto 1)))
        (splitGoto 4)))

def splitNodeCode : SplitStmt :=
  splitPending (.branch (fun v => v.2.isNone)
    (.push 2 (fun _ => false) (splitGoto 5))
    (splitRead (.branch (fun v => v.1.isNone) (splitGoto 4) (splitReadSecond splitTagPair))))

def splitDigitCode (good : Bool) : SplitStmt :=
  splitRead (.branch (fun v => v.1.isNone) (splitGoto 4)
    (.branch (fun v => v.1 = some false) (if good then splitGoto 1 else splitGoto 4)
      (splitReadSecond (.branch (fun v => v.2.isNone) (splitGoto 4)
        (.branch (fun v => v.2 = some true) (splitGoto 2) (splitGoto 3))))))

def splitRejectCode : SplitStmt :=
  .pop 0 (fun v x => (x,v.2)) (.pop 1 (fun v y => (v.1,y))
    (.branch (fun v => v.1.isNone && v.2.isNone) (splitGoto 6) (splitGoto 4)))
def splitSuffixCode : SplitStmt :=
  splitRead (.branch (fun v => v.1.isNone) (splitAnswer false) (splitGoto 5))
def splitClearCode : SplitStmt :=
  .pop 2 (fun v x => (x,v.2)) (.branch (fun v => v.1.isNone) (splitAnswer false) (splitGoto 6))

def splitCode (l : Fin 7) : SplitStmt :=
  if l=0 then .push 1 (fun _ => true) (.push 2 (fun _ => true) (splitGoto 1))
  else if l=1 then splitNodeCode
  else if l=2 then splitDigitCode true
  else if l=3 then splitDigitCode false
  else if l=4 then splitRejectCode
  else if l=5 then splitSuffixCode
  else splitClearCode

/-- Native prefix extraction, including the unread suffix and clean rejection. -/
abbrev splitTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Fin 7
  main := 0
  σ := RawState
  initialState := (none,none)
  m := splitCode

def splitCfg (l : Fin 7) (xs ps out : List Bool) : splitTM.Cfg :=
  ⟨some l,(none,none),rawStacks xs ps out⟩

def splitMode (m : Option Bool) : Fin 7 :=
  match m with | none => 1 | some true => 2 | some false => 3

theorem split_initList (xs : List Bool) : initList splitTM xs = splitCfg 0 xs [] [] := by
  unfold initList splitCfg; congr 1
  funext k; fin_cases k <;> rfl

theorem split_haltList (ys : List Bool) : haltList splitTM ys =
    (⟨none,(none,none),rawStacks [] [] ys⟩ : splitTM.Cfg) := by
  unfold haltList; congr 1
  funext k; fin_cases k <;> rfl

theorem split_init_step (xs : List Bool) : splitTM.step (splitCfg 0 xs [] []) =
    some (splitCfg 1 xs [true] [true]) := by
  simp [splitTM,FinTM2.step,splitCfg,splitCode,splitGoto,TM2.step,TM2.stepAux]; rfl

theorem split_node_done (xs acc : List Bool) : splitTM.step (splitCfg 1 xs [] acc) =
    some (splitCfg 5 xs [] (false::acc)) := by
  simp [splitTM,FinTM2.step,splitCfg,splitCode,splitNodeCode,splitPending,splitGoto,TM2.step,TM2.stepAux]; rfl

theorem split_node_empty (ps acc : List Bool) : splitTM.step (splitCfg 1 [] (true::ps) acc) =
    some (splitCfg 4 [] ps acc) := by
  simp [splitTM,FinTM2.step,splitCfg,splitCode,splitNodeCode,splitPending,splitRead,splitGoto,TM2.step,TM2.stepAux]; rfl

theorem split_node_single (a : Bool) (ps acc : List Bool) :
    splitTM.step (splitCfg 1 [a] (true::ps) acc) = some (splitCfg 4 [] ps (a::true::acc)) := by
  simp [splitTM,FinTM2.step,splitCfg,splitCode,splitNodeCode,splitPending,splitRead,splitReadSecond,
    splitPushBit,splitTagPair,splitGoto,TM2.step,TM2.stepAux]; rfl

theorem split_node_pair (a b : Bool) (xs ps acc : List Bool) :
    splitTM.step (splitCfg 1 (a::b::xs) (true::ps) acc) =
    some (if a then if b then splitCfg 4 xs ps (b::true::a::true::acc)
      else splitCfg 1 xs (true::true::ps) (b::true::a::true::acc)
      else if b then splitCfg 2 xs ps (b::true::a::true::acc)
      else splitCfg 1 xs ps (b::true::a::true::acc)) := by
  cases a <;> cases b <;>
    simp [splitTM,FinTM2.step,splitCfg,splitCode,splitNodeCode,splitPending,splitRead,splitReadSecond,
      splitPushBit,splitTagPair,splitGoto,TM2.step,TM2.stepAux] <;> rfl

theorem split_digit_empty (g : Bool) (ps acc : List Bool) :
    splitTM.step (splitCfg (splitMode (some g)) [] ps acc) = some (splitCfg 4 [] ps acc) := by
  cases g <;> simp [splitTM,FinTM2.step,splitCfg,splitCode,splitMode,splitDigitCode,splitRead,
    splitGoto,TM2.step,TM2.stepAux] <;> rfl

theorem split_digit_end (g : Bool) (xs ps acc : List Bool) :
    splitTM.step (splitCfg (splitMode (some g)) (false::xs) ps acc) =
    some (splitCfg (if g then 1 else 4) xs ps (false::true::acc)) := by
  cases g <;> simp [splitTM,FinTM2.step,splitCfg,splitCode,splitMode,splitDigitCode,splitRead,
    splitPushBit,splitGoto,TM2.step,TM2.stepAux] <;> rfl

theorem split_digit_single (g : Bool) (ps acc : List Bool) :
    splitTM.step (splitCfg (splitMode (some g)) [true] ps acc) =
    some (splitCfg 4 [] ps (true::true::acc)) := by
  cases g <;> simp [splitTM,FinTM2.step,splitCfg,splitCode,splitMode,splitDigitCode,splitRead,
    splitPushBit,splitReadSecond,splitGoto,TM2.step,TM2.stepAux] <;> rfl

theorem split_digit_pair (g b : Bool) (xs ps acc : List Bool) :
    splitTM.step (splitCfg (splitMode (some g)) (true::b::xs) ps acc) =
    some (splitCfg (splitMode (some b)) xs ps (b::true::true::true::acc)) := by
  cases g <;> cases b <;> simp [splitTM,FinTM2.step,splitCfg,splitCode,splitMode,splitDigitCode,
    splitRead,splitPushBit,splitReadSecond,splitGoto,TM2.step,TM2.stepAux] <;> rfl

theorem split_suffix_cons (b : Bool) (xs acc : List Bool) :
    splitTM.step (splitCfg 5 (b::xs) [] acc) = some (splitCfg 5 xs [] (b::true::acc)) := by
  simp [splitTM,FinTM2.step,splitCfg,splitCode,splitSuffixCode,splitRead,splitPushBit,splitGoto,TM2.step,TM2.stepAux]; rfl

theorem split_suffix_nil (acc : List Bool) : splitTM.step (splitCfg 5 [] [] acc) =
    some (haltList splitTM (false::acc)) := by
  rw [split_haltList]
  simp [splitTM,FinTM2.step,splitCfg,splitCode,splitSuffixCode,splitRead,splitAnswer,TM2.step,TM2.stepAux]; rfl

theorem split_reject_empty (acc : List Bool) : splitTM.step (splitCfg 4 [] [] acc) =
    some (splitCfg 6 [] [] acc) := by
  simp [splitTM,FinTM2.step,splitCfg,splitCode,splitRejectCode,splitGoto,TM2.step,TM2.stepAux]; rfl

theorem split_reject_nonempty (xs ps acc : List Bool) (h : xs≠[] ∨ ps≠[]) :
    splitTM.step (splitCfg 4 xs ps acc) = some (splitCfg 4 xs.tail ps.tail acc) := by
  cases xs <;> cases ps <;>
    simp_all [splitTM,FinTM2.step,splitCfg,splitCode,splitRejectCode,splitGoto,TM2.step,TM2.stepAux] <;> rfl

theorem split_clear_cons (b : Bool) (acc : List Bool) :
    splitTM.step (splitCfg 6 [] [] (b::acc)) = some (splitCfg 6 [] [] acc) := by
  simp [splitTM,FinTM2.step,splitCfg,splitCode,splitClearCode,splitGoto,TM2.step,TM2.stepAux]; rfl

theorem split_clear_nil : splitTM.step (splitCfg 6 [] [] []) = some (haltList splitTM [false]) := by
  rw [split_haltList]
  simp [splitTM,FinTM2.step,splitCfg,splitCode,splitClearCode,splitAnswer,TM2.step,TM2.stepAux]; rfl

def splitOne {a b : splitTM.Cfg} (h : splitTM.step a = some b) : EvalsToInTime splitTM.step a (some b) 1 :=
  ⟨⟨1,by rw [Function.iterate_one]; exact h⟩,le_rfl⟩
def splitWeaken {a : splitTM.Cfg} {b : Option splitTM.Cfg} {n m : ℕ}
    (h : EvalsToInTime splitTM.step a b n) (hm : n ≤ m) : EvalsToInTime splitTM.step a b m :=
  ⟨h.toEvalsTo,h.steps_le_m.trans hm⟩

noncomputable def splitClearOutputs (acc : List Bool) :
    EvalsToInTime splitTM.step (splitCfg 6 [] [] acc) (some (haltList splitTM [false])) (acc.length+1) := by
  induction acc with
  | nil => exact splitOne split_clear_nil
  | cons b acc ih =>
    exact EvalsToInTime.trans _ _ _ _ _ _ (splitOne (split_clear_cons b acc)) ih

noncomputable def splitRejectOutputs (xs ps acc : List Bool) :
    EvalsToInTime splitTM.step (splitCfg 4 xs ps acc) (some (haltList splitTM [false]))
    (xs.length+ps.length+acc.length+2) := by
  by_cases h : xs=[] ∧ ps=[]
  · obtain ⟨rfl,rfl⟩ := h
    have ht := EvalsToInTime.trans _ _ _ _ _ _ (splitOne (split_reject_empty acc)) (splitClearOutputs acc)
    simpa [Nat.add_assoc] using ht
  · have hne : xs≠[] ∨ ps≠[] := by tauto
    have hstep := splitOne (split_reject_nonempty xs ps acc hne)
    have ht := splitRejectOutputs xs.tail ps.tail acc
    apply splitWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
    cases xs <;> cases ps <;> simp_all
    omega
termination_by xs.length+ps.length
decreasing_by
  cases xs <;> cases ps <;> simp_all
  omega

noncomputable def splitSuffixOutputs (xs acc : List Bool) :
    EvalsToInTime splitTM.step (splitCfg 5 xs [] acc)
      (some (haltList splitTM (false::splitFrameAcc xs acc))) (xs.length+1) := by
  induction xs generalizing acc with
  | nil => exact splitOne (split_suffix_nil acc)
  | cons b xs ih =>
    exact EvalsToInTime.trans _ _ _ _ _ _ (splitOne (split_suffix_cons b xs acc)) (ih (b::true::acc))

/-- Reversed packet execution with a clock that includes the accumulated
output, so malformed certificates cannot leave uncharged work. -/
theorem splitLoop_nonempty (xs : List Bool) (mode : Option Bool) (n : ℕ) (acc : List Bool) :
    Nonempty (EvalsToInTime splitTM.step (splitCfg (splitMode mode) xs (List.replicate n true) acc)
      (some (haltList splitTM (splitResultFrom mode n xs acc))) (6*xs.length+n+acc.length+6)) := by
  refine ⟨?_⟩
  cases mode with
  | none =>
    cases n with
    | zero =>
      simp only [splitMode,List.replicate_zero,splitResultFrom,splitRawFrom,splitPacketRev,splitFrameAcc]
      apply splitWeaken (EvalsToInTime.trans _ _ _ _ _ _ (splitOne (split_node_done xs acc))
        (splitSuffixOutputs xs (false::acc)))
      simp; omega
    | succ n =>
      cases xs with
      | nil =>
        simp only [splitMode,List.replicate_succ,splitResultFrom,splitRawFrom]
        apply splitWeaken (EvalsToInTime.trans _ _ _ _ _ _ (splitOne (split_node_empty (List.replicate n true) acc))
          (splitRejectOutputs [] (List.replicate n true) acc))
        simp [List.length_replicate]; omega
      | cons a xs =>
        cases xs with
        | nil =>
          cases a <;> simp only [splitMode,List.replicate_succ,splitResultFrom,splitRawFrom] <;>
            apply splitWeaken (EvalsToInTime.trans _ _ _ _ _ _ (splitOne (split_node_single _ (List.replicate n true) acc))
              (splitRejectOutputs [] (List.replicate n true) (_::true::acc))) <;>
            simp [List.length_replicate] <;> omega
        | cons b xs =>
          cases a with
          | false =>
            cases b with
            | false =>
              have hs := splitOne (split_node_pair false false xs (List.replicate n true) acc)
              have ht := Classical.choice (splitLoop_nonempty xs none n (false::true::false::true::acc))
              have hx : splitResultFrom none (n+1) (false::false::xs) acc =
                  splitResultFrom none n xs (false::true::false::true::acc) := by
                cases h : splitRawFrom none n xs <;> simp [splitResultFrom,splitRawFrom,h,splitPacketRev,splitFrameAcc]
              rw [hx]
              apply splitWeaken (EvalsToInTime.trans _ _ _ _ _ _ hs ht)
              simp; omega
            | true =>
              have hs := splitOne (split_node_pair false true xs (List.replicate n true) acc)
              have ht := Classical.choice (splitLoop_nonempty xs (some true) n (true::true::false::true::acc))
              have hx : splitResultFrom none (n+1) (false::true::xs) acc =
                  splitResultFrom (some true) n xs (true::true::false::true::acc) := by
                cases h : splitRawFrom (some true) n xs <;> simp [splitResultFrom,splitRawFrom,h,splitPacketRev,splitFrameAcc]
              rw [hx]
              apply splitWeaken (EvalsToInTime.trans _ _ _ _ _ _ hs ht)
              simp; omega
          | true =>
            cases b with
            | false =>
              have hs := splitOne (split_node_pair true false xs (List.replicate n true) acc)
              have ht := Classical.choice (splitLoop_nonempty xs none (n+2) (false::true::true::true::acc))
              have hx : splitResultFrom none (n+1) (true::false::xs) acc =
                  splitResultFrom none (n+2) xs (false::true::true::true::acc) := by
                cases h : splitRawFrom none (n+2) xs <;> simp [splitResultFrom,splitRawFrom,h,splitPacketRev,splitFrameAcc]
              rw [hx]
              apply splitWeaken (EvalsToInTime.trans _ _ _ _ _ _ hs ht)
              simp; omega
            | true =>
              simp only [splitMode,List.replicate_succ,splitResultFrom,splitRawFrom]
              apply splitWeaken (EvalsToInTime.trans _ _ _ _ _ _ (splitOne (split_node_pair true true xs (List.replicate n true) acc))
                (splitRejectOutputs xs (List.replicate n true) (true::true::true::true::acc)))
              simp [List.length_replicate]; omega
  | some g =>
    cases xs with
    | nil =>
      simp only [splitResultFrom,splitRawFrom]
      apply splitWeaken (EvalsToInTime.trans _ _ _ _ _ _ (splitOne (split_digit_empty g (List.replicate n true) acc))
        (splitRejectOutputs [] (List.replicate n true) acc))
      simp [List.length_replicate]
    | cons a xs =>
      cases a with
      | false =>
        cases g with
        | false =>
          simp only [splitResultFrom,splitRawFrom]
          apply splitWeaken (EvalsToInTime.trans _ _ _ _ _ _ (splitOne (split_digit_end false xs (List.replicate n true) acc))
            (splitRejectOutputs xs (List.replicate n true) (false::true::acc)))
          simp [List.length_replicate]; omega
        | true =>
          have hs := splitOne (split_digit_end true xs (List.replicate n true) acc)
          have ht := Classical.choice (splitLoop_nonempty xs none n (false::true::acc))
          have hx : splitResultFrom (some true) n (false::xs) acc =
              splitResultFrom none n xs (false::true::acc) := by
            cases h : splitRawFrom none n xs <;> simp [splitResultFrom,splitRawFrom,h,splitPacketRev,splitFrameAcc]
          rw [hx]
          apply splitWeaken (EvalsToInTime.trans _ _ _ _ _ _ hs ht)
          simp; omega
      | true =>
        cases xs with
        | nil =>
          simp only [splitResultFrom,splitRawFrom]
          apply splitWeaken (EvalsToInTime.trans _ _ _ _ _ _ (splitOne (split_digit_single g (List.replicate n true) acc))
            (splitRejectOutputs [] (List.replicate n true) (true::true::acc)))
          simp [List.length_replicate]; omega
        | cons b xs =>
          have hs := splitOne (split_digit_pair g b xs (List.replicate n true) acc)
          have ht := Classical.choice (splitLoop_nonempty xs (some b) n (b::true::true::true::acc))
          have hx : splitResultFrom (some g) n (true::b::xs) acc =
              splitResultFrom (some b) n xs (b::true::true::true::acc) := by
            cases h : splitRawFrom (some b) n xs <;> simp [splitResultFrom,splitRawFrom,h,splitPacketRev,splitFrameAcc]
          rw [hx]
          apply splitWeaken (EvalsToInTime.trans _ _ _ _ _ _ hs ht)
          simp; omega
termination_by xs.length

noncomputable def splitNativeRev :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w)
      (fun w => splitResultFrom none 1 w [true]) where
  tm := splitTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 6*Polynomial.X+9
  outputsFun xs := by
    have hs := splitOne (split_init_step xs)
    have ht := Classical.choice (splitLoop_nonempty xs none 1 [true])
    have h := EvalsToInTime.trans _ _ _ _ _ _ hs ht
    change EvalsToInTime splitTM.step (initList splitTM (xs.map id))
      (some (haltList splitTM ((splitResultFrom none 1 xs [true]).map id))) _
    rw [List.map_id,List.map_id,split_initList]
    simpa [Nat.add_assoc] using h

theorem splitRawPacket_native : Nonempty (TM2ComputableInPolyTime
    (fun w : List Bool => w) (fun w : List Bool => w) splitRawPacket) :=
  by
    unfold splitRawPacket
    simpa [Function.comp_def] using TM2ComputableInPolyTime.comp splitNativeRev reverseWord_native

theorem splitNativeRev_clock : splitNativeRev.time = 6*Polynomial.X+9 := rfl

end NextRiemannChallenge

namespace NextRiemannChallenge

theorem splitRawPacket_encode (p : Formula) (t : List Bool) :
    splitRawPacket (encodeFormula p++t) = true :: (encodeBitDigits (encodeFormula p) ++ encodeBitDigits t) := by
  rw [splitRawPacket_spec,rawFormulaSplit_encode]

theorem splitRawPacket_success_iff (w q t : List Bool) :
    splitRawPacket w = true :: (encodeBitDigits q++encodeBitDigits t) ↔
      w=q++t ∧ ∃ p : Formula, q=encodeFormula p := by
  rw [splitRawPacket_spec]
  cases he : rawFormulaSplit w with
  | none =>
    constructor
    · simp
    · intro h
      rw [(rawFormulaSplit_iff _ _ _).mpr h] at he
      cases he
  | some pair =>
    obtain ⟨u,v⟩ := pair
    constructor
    · intro h
      obtain ⟨hu,hv⟩ := encodeBitDigits_prefix u q (encodeBitDigits v) (encodeBitDigits t) (List.cons.inj h).2
      obtain ⟨hv',_⟩ := encodeBitDigits_prefix v t [] [] (by simpa using hv)
      subst q; subst t
      exact (rawFormulaSplit_iff _ _ _).mp he
    · intro h
      have hh := (rawFormulaSplit_iff _ _ _).mpr h
      rw [he] at hh
      simp only [Option.some.injEq,Prod.mk.injEq] at hh
      rcases hh with ⟨rfl,rfl⟩
      rfl

theorem splitRawPacket_failure_iff (w : List Bool) : splitRawPacket w=[false] ↔ rawFormulaSplit w=none := by
  rw [splitRawPacket_spec]
  cases rawFormulaSplit w <;> simp

theorem splitRawPacket_reject_empty : splitRawPacket [] = [false] := by
  rw [splitRawPacket_spec]; simp [rawFormulaSplit,splitRawFrom]

theorem splitRawPacket_reject_truncated_imp : splitRawPacket [true,false,false,false] = [false] := by
  rw [splitRawPacket_spec]; simp [rawFormulaSplit,splitRawFrom]

theorem splitRawPacket_reject_noncanonical_var : splitRawPacket [false,true,true,false,false] = [false] := by
  rw [splitRawPacket_spec]; simp [rawFormulaSplit,splitRawFrom]

/-- Trailing data is returned, not silently dropped or accepted as part of a formula. -/
theorem splitRawPacket_preserves_suffix : splitRawPacket (encodeFormula Formula.bot ++ [true,true]) =
    true :: (encodeBitDigits (encodeFormula Formula.bot) ++ encodeBitDigits [true,true]) :=
  splitRawPacket_encode Formula.bot [true,true]

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing Turing.TM2 StateTransition

/-! Fixed finite templates: a literal bit or one of three operand words. The
machine reads each operand only once, copying it to the corresponding fixed
occurrence stacks, then drains those stacks in reverse template order. -/
abbrev EmitAtom := Sum Bool (Option Bool)
abbrev EmitLabel (m : ℕ) := Sum (Option Bool) (Fin (m+1))
abbrev EmitStmt (m : ℕ) := TM2.Stmt (fun _ : Option (Fin m) => Bool) (EmitLabel m) (Option Bool)
abbrev EmitCfg (m : ℕ) := TM2.Cfg (fun _ : Option (Fin m) => Bool) (EmitLabel m) (Option Bool)

def emitStacks {m : ℕ} (inp : List Bool) (S : Fin m → List Bool) : Option (Fin m) → List Bool
  | none => inp
  | some j => S j

@[simp]
theorem emitStacks_none {m : ℕ} (inp : List Bool) (S : Fin m → List Bool) : emitStacks inp S none = inp := rfl
@[simp]
theorem emitStacks_some {m : ℕ} (inp : List Bool) (S : Fin m → List Bool) (j : Fin m) : emitStacks inp S (some j) = S j := rfl

theorem emit_update_none {m : ℕ} (inp inp' : List Bool) (S : Fin m → List Bool) :
    Function.update (emitStacks inp S) none inp' = emitStacks inp' S := by
  funext k; cases k <;> simp [Function.update]

theorem emit_update_some {m : ℕ} (inp : List Bool) (S : Fin m → List Bool) (j : Fin m) (w : List Bool) :
    Function.update (emitStacks inp S) (some j) w = emitStacks inp (Function.update S j w) := by
  funext k; cases k <;> simp [Function.update]

def emitRun {m : ℕ} (l : EmitLabel m) (inp : List Bool) (S : Fin m → List Bool) (v : Option Bool) : EmitCfg m := ⟨some l,v,emitStacks inp S⟩

def emitCopies {m : ℕ} (t : Fin m → EmitAtom) (r : Option Bool) : List (Fin m) :=
  (List.ofFn (fun j : Fin m => j)).filter (fun j => t j == Sum.inr r)

theorem emitCopies_mem {m : ℕ} (t : Fin m → EmitAtom) (r : Option Bool) (j : Fin m) :
    j ∈ emitCopies t r ↔ t j = Sum.inr r := by
  simp [emitCopies, List.mem_ofFn]

theorem emitCopies_nodup {m : ℕ} (t : Fin m → EmitAtom) (r : Option Bool) : (emitCopies t r).Nodup := by
  apply List.Nodup.filter
  exact List.nodup_ofFn.mpr Function.injective_id

def emitPushMany {m : ℕ} : List (Fin m) → EmitStmt m → EmitStmt m
  | [], q => q
  | j::js, q => .push (some j) (fun v => v.getD false) (emitPushMany js q)

theorem emit_stepAux_pushMany {m : ℕ} (js : List (Fin m)) (hjs : js.Nodup)
    (q : EmitStmt m) (b : Bool) (inp : List Bool) (S : Fin m → List Bool) :
    stepAux (emitPushMany js q) (some b) (emitStacks inp S) =
    stepAux q (some b) (emitStacks inp (fun j => if j ∈ js then b::S j else S j)) := by
  induction js generalizing S with
  | nil => simp [emitPushMany]
  | cons j js ih =>
    simp only [emitPushMany, stepAux, Option.getD_some, emitStacks_some, emit_update_some]
    rw [ih hjs.of_cons]
    congr 2
    funext k
    by_cases hk : k=j
    · subst k
      have hnot : j ∉ js := (List.nodup_cons.mp hjs).1
      simp [hnot]
    · simp [hk]

def emitNext {m : ℕ} : Option Bool → EmitLabel m
  | none => .inl (some false)
  | some false => .inl (some true)
  | some true => .inr ⟨m,by omega⟩

def emitGoto {m : ℕ} (l : EmitLabel m) : EmitStmt m := .goto (fun _ => l)

def emitRead {m : ℕ} (t : Fin m → EmitAtom) (r : Option Bool) : EmitStmt m :=
  .pop none (fun _ o => o) (.branch (fun v => v == some true)
    (.pop none (fun _ o => o) (emitPushMany (emitCopies t r) (emitGoto (.inl r))))
    (emitGoto (emitNext r)))

def emitOut {m : ℕ} (t : Fin m → EmitAtom) (k : Fin (m+1)) : EmitStmt m :=
  if h : 0 < k.val then
    let j : Fin m := ⟨k.val-1,by omega⟩
    let prev : EmitLabel m := .inr ⟨k.val-1,by omega⟩
    match t j with
    | .inl b => .push none (fun _ => b) (emitGoto prev)
    | .inr _ => .pop (some j) (fun _ o => o) (.branch Option.isSome
        (.push none (fun v => v.getD false) (emitGoto (.inr k))) (emitGoto prev))
  else .load (fun _ => none) .halt

abbrev emitTM {m : ℕ} (t : Fin m → EmitAtom) : FinTM2 where
  K := Option (Fin m)
  k₀ := none
  k₁ := none
  Γ _ := Bool
  Λ := EmitLabel m
  main := .inl none
  σ := Option Bool
  initialState := none
  m
    | .inl r => emitRead t r
    | .inr k => emitOut t k

theorem emit_read_cons {m : ℕ} (t : Fin m → EmitAtom) (r : Option Bool)
    (b : Bool) (inp : List Bool) (S : Fin m → List Bool) (v : Option Bool) :
    (emitTM t).step (emitRun (.inl r) (true::b::inp) S v) =
      some (emitRun (.inl r) inp (fun j => if t j = Sum.inr r then b::S j else S j) (some b)) := by
  change some (stepAux (emitRead t r) v (emitStacks (true::b::inp) S)) = _
  simp [emitRead, stepAux, emit_update_none]
  rw [emit_stepAux_pushMany _ (emitCopies_nodup t r)]
  simp [emitCopies_mem, emitGoto, stepAux, emitRun]

theorem emit_read_delim {m : ℕ} (t : Fin m → EmitAtom) (r : Option Bool)
    (inp : List Bool) (S : Fin m → List Bool) (v : Option Bool) :
    (emitTM t).step (emitRun (.inl r) (false::inp) S v) =
      some (emitRun (emitNext r) inp S (some false)) := by
  change some (stepAux (emitRead t r) v (emitStacks (false::inp) S)) = _
  simp [emitRead, stepAux, emit_update_none, emitGoto, emitRun]

noncomputable def emitReadLoop {m : ℕ} (t : Fin m → EmitAtom) (r : Option Bool)
    (w tail : List Bool) (S : Fin m → List Bool) (v : Option Bool) :
    EvalsToInTime (emitTM t).step (emitRun (.inl r) (encodeBitDigits w ++ tail) S v)
      (some (emitRun (emitNext r) tail (fun j => if t j = Sum.inr r then w.reverse ++ S j else S j) (some false)))
      (w.length+1) := by
  induction w generalizing S v with
  | nil =>
    have h : (fun j => if t j = Sum.inr r then ([] : List Bool).reverse ++ S j else S j) = S := by funext j; split <;> rfl
    simp only [h, List.length_nil, Nat.zero_add]
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    rw [Function.iterate_one]
    exact emit_read_delim t r tail S v
  | cons b w ih =>
    let S' : Fin m → List Bool := fun j => if t j = Sum.inr r then b::S j else S j
    have h1 : EvalsToInTime (emitTM t).step (emitRun (.inl r) (encodeBitDigits (b::w) ++ tail) S v)
        (some (emitRun (.inl r) (encodeBitDigits w ++ tail) S' (some b))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact emit_read_cons t r b (encodeBitDigits w ++ tail) S v
    have h : (fun j => if t j = Sum.inr r then w.reverse ++ S' j else S' j) =
        (fun j => if t j = Sum.inr r then (b::w).reverse ++ S j else S j) := by
      funext j; by_cases hj : t j = Sum.inr r <;> simp [S',hj,List.reverse_cons,List.append_assoc]
    have h2 := ih S' (some b)
    rw [h] at h2
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 h2

theorem emit_out_literal {m : ℕ} (t : Fin m → EmitAtom) (k : ℕ) (hk : k < m)
    (b : Bool) (ht : t ⟨k,hk⟩ = .inl b) (inp : List Bool) (S : Fin m→List Bool) (v : Option Bool) :
    (emitTM t).step (emitRun (.inr ⟨k+1,by omega⟩) inp S v) =
      some (emitRun (.inr ⟨k,by omega⟩) (b::inp) S v) := by
  change some (stepAux (emitOut t ⟨k+1,by omega⟩) v (emitStacks inp S)) = _
  simp [emitOut, ht, stepAux, emit_update_none, emitGoto, emitRun]

theorem emit_out_cons {m : ℕ} (t : Fin m → EmitAtom) (k : ℕ) (hk : k < m)
    (r : Option Bool) (ht : t ⟨k,hk⟩ = .inr r) (b : Bool) (w inp : List Bool)
    (S : Fin m→List Bool) (v : Option Bool) :
    (emitTM t).step (emitRun (.inr ⟨k+1,by omega⟩) inp (Function.update S ⟨k,hk⟩ (b::w)) v) =
      some (emitRun (.inr ⟨k+1,by omega⟩) (b::inp) (Function.update S ⟨k,hk⟩ w) (some b)) := by
  change some (stepAux (emitOut t ⟨k+1,by omega⟩) v (emitStacks inp (Function.update S ⟨k,hk⟩ (b::w)))) = _
  simp [emitOut,ht,stepAux,emit_update_none,emit_update_some,emitGoto,emitRun,Function.update_idem]

theorem emit_out_nil {m : ℕ} (t : Fin m → EmitAtom) (k : ℕ) (hk : k < m)
    (r : Option Bool) (ht : t ⟨k,hk⟩ = .inr r) (inp : List Bool)
    (S : Fin m→List Bool) (v : Option Bool) :
    (emitTM t).step (emitRun (.inr ⟨k+1,by omega⟩) inp (Function.update S ⟨k,hk⟩ []) v) =
      some (emitRun (.inr ⟨k,by omega⟩) inp (Function.update S ⟨k,hk⟩ []) none) := by
  change some (stepAux (emitOut t ⟨k+1,by omega⟩) v (emitStacks inp (Function.update S ⟨k,hk⟩ []))) = _
  simp [emitOut,ht,stepAux,emit_update_some,emitGoto,emitRun,Function.update_idem]

noncomputable def emitDrainLoop {m : ℕ} (t : Fin m → EmitAtom) (k : ℕ) (hk : k < m)
    (r : Option Bool) (ht : t ⟨k,hk⟩ = .inr r) (w inp : List Bool)
    (S : Fin m→List Bool) (v : Option Bool) :
    EvalsToInTime (emitTM t).step
      (emitRun (.inr ⟨k+1,by omega⟩) inp (Function.update S ⟨k,hk⟩ w) v)
      (some (emitRun (.inr ⟨k,by omega⟩) (w.reverse++inp) (Function.update S ⟨k,hk⟩ []) none))
      (w.length+1) := by
  induction w generalizing inp v with
  | nil =>
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    rw [Function.iterate_one]
    exact emit_out_nil t k hk r ht inp S v
  | cons b w ih =>
    have h1 : EvalsToInTime (emitTM t).step
        (emitRun (.inr ⟨k+1,by omega⟩) inp (Function.update S ⟨k,hk⟩ (b::w)) v)
        (some (emitRun (.inr ⟨k+1,by omega⟩) (b::inp) (Function.update S ⟨k,hk⟩ w) (some b))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact emit_out_cons t k hk r ht b w inp S v
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (ih (b::inp) (some b))

def emitStackAtom {m : ℕ} (t : Fin m → EmitAtom) (S : Fin m→List Bool) (j : Fin m) : List Bool :=
  match t j with
  | .inl b => [b]
  | .inr _ => (S j).reverse

def emitStackPrefix {m : ℕ} (t : Fin m → EmitAtom) (S : Fin m→List Bool) : (k : ℕ) → k ≤ m → List Bool
  | 0, _ => []
  | k+1, h => emitStackPrefix t S k (by omega) ++ emitStackAtom t S ⟨k,by omega⟩

theorem emitStackPrefix_congr {m : ℕ} (t : Fin m→EmitAtom) (S T : Fin m→List Bool)
    (k : ℕ) (hk : k≤m) (h : ∀ j : Fin m, j.val < k → S j = T j) :
    emitStackPrefix t S k hk = emitStackPrefix t T k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [emitStackPrefix]
    rw [ih (by omega) (fun j hj => h j (by omega))]
    simp [emitStackAtom, h ⟨k,by omega⟩ (by simp)]

def emitTimeWeaken {m : ℕ} {t : Fin m→EmitAtom} {a : EmitCfg m} {b : Option (EmitCfg m)} {n n' : ℕ}
    (H : EvalsToInTime (emitTM t).step a b n) (h : n≤n') : EvalsToInTime (emitTM t).step a b n' :=
  ⟨H.toEvalsTo,H.steps_le_m.trans h⟩

theorem emit_halt_step {m : ℕ} (t : Fin m→EmitAtom) (inp : List Bool) (v : Option Bool) :
    (emitTM t).step (emitRun (.inr ⟨0,by omega⟩) inp (fun _ => []) v) =
      some (haltList (emitTM t) inp) := by
  change some (stepAux (emitOut t ⟨0,by omega⟩) v (emitStacks inp (fun _ => []))) = _
  simp [emitOut,stepAux]
  congr 2
  funext j; cases j <;> rfl

noncomputable def emitOutputLoop {m : ℕ} (t : Fin m→EmitAtom) (k : ℕ) (hk : k≤m)
    (S : Fin m→List Bool) (inp : List Bool) (v : Option Bool)
    (hclear : ∀ j : Fin m, k≤j.val → S j = []) (hlit : ∀ j : Fin m, ∀ b : Bool, t j = .inl b → S j = []) :
    EvalsToInTime (emitTM t).step (emitRun (.inr ⟨k,by omega⟩) inp S v)
      (some (haltList (emitTM t) (emitStackPrefix t S k hk ++ inp)))
      ((emitStackPrefix t S k hk).length+k+1) := by
  induction k generalizing S inp v with
  | zero =>
    have hS : S = fun _ => [] := by funext j; exact hclear j (Nat.zero_le _)
    subst S
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    rw [Function.iterate_one]
    exact emit_halt_step t inp v
  | succ k ih =>
    let j : Fin m := ⟨k,by omega⟩
    cases ht : t j with
    | inl b =>
      have h1 : EvalsToInTime (emitTM t).step (emitRun (.inr ⟨k+1,by omega⟩) inp S v)
          (some (emitRun (.inr ⟨k,by omega⟩) (b::inp) S v)) 1 := by
        refine ⟨⟨1, ?_⟩, le_rfl⟩; rw [Function.iterate_one]
        exact emit_out_literal t k (by omega) b ht inp S v
      have hclear' : ∀ j' : Fin m, k ≤ j'.val → S j' = [] := by
        intro j' hj'
        by_cases he : j' = j
        · subst j'; exact hlit j b ht
        · apply hclear j'
          have : j'.val ≠ k := by intro h; apply he; exact Fin.ext h
          omega
      have h2 := ih (by omega) S (b::inp) v hclear' hlit
      have H := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
      have hp : emitStackPrefix t S (k+1) hk = emitStackPrefix t S k (by omega) ++ [b] := by
        simp [emitStackPrefix,emitStackAtom,ht,j]
      refine emitTimeWeaken (n := (emitStackPrefix t S k (by omega)).length+k+1+1) ?_ ?_
      · simpa only [hp,List.append_assoc,List.singleton_append] using H
      ·
        rw [hp,List.length_append]; simp; omega
    | inr r =>
      let S' : Fin m→List Bool := Function.update S j []
      have h1 := emitDrainLoop t k (by omega) r ht (S j) inp S v
      have hS : Function.update S j (S j) = S := Function.update_eq_self _ _
      rw [hS] at h1
      have hclear' : ∀ j' : Fin m, k ≤ j'.val → S' j' = [] := by
        intro j' hj'
        by_cases he : j' = j
        · subst j'; simp [S']
        · change Function.update S j [] j' = []
          rw [Function.update_of_ne he]
          apply hclear j'
          have : j'.val ≠ k := by intro h; apply he; exact Fin.ext h
          omega
      have hlit' : ∀ j' : Fin m, ∀ b : Bool, t j' = .inl b → S' j' = [] := by
        intro j' b hj'
        by_cases he : j' = j
        · subst j'; simp [S']
        · change Function.update S j [] j' = []
          rw [Function.update_of_ne he]; exact hlit _ _ hj'
      have h2 := ih (by omega) S' ((S j).reverse++inp) none hclear' hlit'
      have hprefix : emitStackPrefix t S' k (by omega) = emitStackPrefix t S k (by omega) := by
        apply emitStackPrefix_congr
        intro j' hj'
        change Function.update S j [] j' = S j'
        rw [Function.update_of_ne]
        intro he; subst j'; exact (Nat.lt_irrefl k hj')
      rw [hprefix] at h2
      have H := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
      have hp : emitStackPrefix t S (k+1) hk = emitStackPrefix t S k (by omega) ++ (S j).reverse := by
        simp [emitStackPrefix,emitStackAtom,ht,j]
      refine emitTimeWeaken (n := (emitStackPrefix t S k (by omega)).length+k+1+((S j).length+1)) ?_ ?_
      · simpa only [hp,List.append_assoc] using H
      ·
        rw [hp,List.length_append,List.length_reverse]; omega

def emitOperandFrame (w : Option Bool → List Bool) : List Bool :=
  encodeBitDigits (w none) ++ encodeBitDigits (w (some false)) ++ encodeBitDigits (w (some true))

theorem emitOperandFrame_injective : Function.Injective emitOperandFrame := by
  intro w z h
  obtain ⟨ha,hrest⟩ := encodeBitDigits_prefix _ _ _ _ (by simpa [emitOperandFrame,List.append_assoc] using h)
  obtain ⟨hb,hrest⟩ := encodeBitDigits_prefix _ _ _ _ hrest
  obtain ⟨hc,_⟩ := encodeBitDigits_prefix _ _ [] [] (by simpa using hrest)
  funext r; cases r with
  | none => exact ha
  | some b => cases b <;> assumption

def emitLoaded {m : ℕ} (t : Fin m → EmitAtom) (w : Option Bool → List Bool) : Fin m → List Bool :=
  fun j => match t j with | .inl _ => [] | .inr r => (w r).reverse

def emitTemplateWord {m : ℕ} (t : Fin m → EmitAtom) (w : Option Bool → List Bool) : List Bool :=
  emitStackPrefix t (emitLoaded t w) m (by omega)

theorem emitStackPrefix_lengthBound {m : ℕ} (t : Fin m→EmitAtom) (S : Fin m→List Bool)
    (k : ℕ) (hk : k≤m) (L : ℕ) (H : ∀ j, (S j).length ≤ L) :
    (emitStackPrefix t S k hk).length ≤ k*(L+1) := by
  induction k with
  | zero => simp [emitStackPrefix]
  | succ k ih =>
    simp only [emitStackPrefix,List.length_append]
    have ht : (emitStackAtom t S ⟨k,by omega⟩).length ≤ L+1 := by
      unfold emitStackAtom; split <;> simp
      exact (H _).trans (by omega)
    calc
      _ ≤ k*(L+1) + (L+1) := Nat.add_le_add (ih (by omega)) ht
      _ = _ := by ring

noncomputable def emitTemplateOutputs {m : ℕ} (t : Fin m→EmitAtom) (w : Option Bool→List Bool) :
    TM2OutputsInTime (emitTM t) (emitOperandFrame w) (some (emitTemplateWord t w))
      ((m+1)*(emitOperandFrame w).length+2*m+4) := by
  change EvalsToInTime (emitTM t).step (initList (emitTM t) (emitOperandFrame w))
    (some (haltList (emitTM t) (emitTemplateWord t w))) _
  let a := w none
  let b := w (some false)
  let c := w (some true)
  let SA : Fin m→List Bool := fun j => if t j=Sum.inr none then a.reverse else []
  let SAB : Fin m→List Bool := fun j => if t j=Sum.inr (some false) then b.reverse else SA j
  have hinit : initList (emitTM t) (emitOperandFrame w) =
      emitRun (.inl none) (encodeBitDigits a ++ (encodeBitDigits b ++ encodeBitDigits c)) (fun _=>[]) none := by
    unfold emitOperandFrame
    rw [List.append_assoc]
    unfold initList emitRun
    congr 1
    funext k; cases k <;> rfl
  rw [hinit]
  have h1 := emitReadLoop t none a (encodeBitDigits b ++ encodeBitDigits c) (fun _=>[]) none
  simp only [List.append_nil,emitNext] at h1
  have h2 := emitReadLoop t (some false) b (encodeBitDigits c) SA (some false)
  simp only [emitNext] at h2
  have hB : (fun j => if t j = Sum.inr (some false) then b.reverse ++ SA j else SA j) = SAB := by
    funext j; by_cases hj : t j = Sum.inr (some false) <;> simp [hj,SA,SAB]
  rw [hB] at h2
  have h3 := emitReadLoop t (some true) c [] SAB (some false)
  simp only [List.append_nil,emitNext] at h3
  have hC : (fun j => if t j=Sum.inr (some true) then c.reverse++SAB j else SAB j) = emitLoaded t w := by
    funext j; cases ht : t j with
    | inl d => simp [emitLoaded,ht,SAB,SA]
    | inr r => cases r with
      | none => simp [emitLoaded,ht,SAB,SA,a]
      | some d => cases d <;> simp [emitLoaded,ht,SAB,SA,b,c]
  rw [hC] at h3
  have h4 := emitOutputLoop t m (by omega) (emitLoaded t w) [] (some false)
    (fun j hj => False.elim ((Nat.not_lt_of_ge hj) j.isLt)) (by intro j d hj; simp [emitLoaded,hj])
  simp only [List.append_nil] at h4
  have H := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4
  refine ⟨H.toEvalsTo,H.steps_le_m.trans ?_⟩
  have hlen : (emitStackPrefix t (emitLoaded t w) m (by omega)).length ≤ m * ((emitOperandFrame w).length+1) := by
    apply emitStackPrefix_lengthBound
    intro j
    unfold emitLoaded
    cases ht : t j with
    | inl d => simp
    | inr r => cases r with
      | none => simp [emitOperandFrame,encodeBitDigits_length]; omega
      | some d => cases d <;> simp [emitOperandFrame,encodeBitDigits_length] <;> omega
  have hi : a.length+b.length+c.length ≤ (emitOperandFrame w).length := by
    simp [emitOperandFrame,encodeBitDigits_length,a,b,c]; omega
  rw [Nat.add_mul,Nat.mul_add] at *
  omega

noncomputable def emitTemplate_native {m : ℕ} (t : Fin m→EmitAtom) :
    TM2ComputableInPolyTime emitOperandFrame (fun w : List Bool => w) (emitTemplateWord t) where
  tm := emitTM t
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C (m+1)*Polynomial.X + Polynomial.C (2*m+4)
  outputsFun w := by
    change TM2OutputsInTime (emitTM t) ((emitOperandFrame w).map id)
      (some ((emitTemplateWord t w).map id)) _
    rw [List.map_id,List.map_id]
    simpa [Nat.add_assoc] using emitTemplateOutputs t w

-- Single-parse operand frame for formula instances. The output is assembled by
-- actual occurrence-stack copies, not computed as part of the input encoding.
def emitFormulaFrame (w : Option Bool → Formula) : List Bool := emitOperandFrame (encodeFormula ∘ w)
def emitFTemplate {m : ℕ} (t : Fin m→EmitAtom) (w : Option Bool→Formula) : List Bool := emitTemplateWord t (encodeFormula ∘ w)

noncomputable def emitFormulaTemplate_native {m : ℕ} (t : Fin m→EmitAtom) :
    TM2ComputableInPolyTime emitFormulaFrame (fun w : List Bool => w) (emitFTemplate t) where
  tm := (emitTemplate_native t).tm
  inputAlphabet := (emitTemplate_native t).inputAlphabet
  outputAlphabet := (emitTemplate_native t).outputAlphabet
  time := (emitTemplate_native t).time
  outputsFun w := (emitTemplate_native t).outputsFun (encodeFormula ∘ w)

theorem emitFormulaFrame_injective : Function.Injective emitFormulaFrame := by
  intro w z h
  have he : encodeFormula ∘ w = encodeFormula ∘ z := emitOperandFrame_injective h
  funext r; exact encodeFormula_injective (congrFun he r)

abbrev emitA : EmitAtom := .inr none
abbrev emitB : EmitAtom := .inr (some false)
abbrev emitC : EmitAtom := .inr (some true)
abbrev emitT : EmitAtom := .inl true
abbrev emitF : EmitAtom := .inl false

def emitAx1Template : Fin 7 → EmitAtom := ![emitT,emitF,emitA,emitT,emitF,emitB,emitA]
def emitAx2Template : Fin 19 → EmitAtom :=
  ![emitT,emitF,emitT,emitF,emitA,emitT,emitF,emitB,emitC,emitT,emitF,emitT,emitF,emitA,emitB,emitT,emitF,emitA,emitC]
def emitAx3Template : Fin 18 → EmitAtom :=
  ![emitT,emitF,emitT,emitF,emitT,emitF,emitA,emitF,emitF,emitT,emitF,emitB,emitF,emitF,emitT,emitF,emitB,emitA]

def emitAx1Formula (w : Option Bool→Formula) : Formula := (w none).imp ((w (some false)).imp (w none))
def emitAx2Formula (w : Option Bool→Formula) : Formula :=
  ((w none).imp ((w (some false)).imp (w (some true)))).imp
    (((w none).imp (w (some false))).imp ((w none).imp (w (some true))))
def emitAx3Formula (w : Option Bool→Formula) : Formula :=
  ((w none).neg.imp (w (some false)).neg).imp ((w (some false)).imp (w none))

theorem emitAx1_formula (w : Option Bool→Formula) :
    emitFTemplate emitAx1Template w = encodeFormula (emitAx1Formula w) := by
  simp [emitFTemplate,emitTemplateWord,emitStackPrefix,emitStackAtom,emitLoaded,emitAx1Template,emitAx1Formula,
    encodeFormula,List.append_assoc]

theorem emitAx2_formula (w : Option Bool→Formula) :
    emitFTemplate emitAx2Template w = encodeFormula (emitAx2Formula w) := by
  simp [emitFTemplate,emitTemplateWord,emitStackPrefix,emitStackAtom,emitLoaded,emitAx2Template,emitAx2Formula,
    encodeFormula,List.append_assoc]

theorem emitAx3_formula (w : Option Bool→Formula) :
    emitFTemplate emitAx3Template w = encodeFormula (emitAx3Formula w) := by
  simp [emitFTemplate,emitTemplateWord,emitStackPrefix,emitStackAtom,emitLoaded,emitAx3Template,emitAx3Formula,
    Formula.neg,encodeFormula,List.append_assoc]

theorem emitAx1_hilbert (w : Option Bool→Formula) : Hilbert [] (emitAx1Formula w) :=
  .ax1 _ _
theorem emitAx2_hilbert (w : Option Bool→Formula) : Hilbert [] (emitAx2Formula w) :=
  .ax2 _ _ _
theorem emitAx3_hilbert (w : Option Bool→Formula) : Hilbert [] (emitAx3Formula w) :=
  .ax3 _ _

def emitRetarget {f g : (Option Bool→Formula) → List Bool}
    (M : TM2ComputableInPolyTime emitFormulaFrame (fun w : List Bool => w) f) (h : f = g) :
    TM2ComputableInPolyTime emitFormulaFrame (fun w : List Bool => w) g := h ▸ M

theorem emitRetarget_time {f g : (Option Bool→Formula) → List Bool}
    (M : TM2ComputableInPolyTime emitFormulaFrame (fun w : List Bool => w) f) (h : f = g) :
    (emitRetarget M h).time = M.time := by subst g; rfl

noncomputable def emitAx1_native :
    TM2ComputableInPolyTime emitFormulaFrame (fun w : List Bool => w) (encodeFormula ∘ emitAx1Formula) :=
  emitRetarget (emitFormulaTemplate_native emitAx1Template) (funext emitAx1_formula)

theorem emitAx1_native_clock : emitAx1_native.time = Polynomial.C 8*Polynomial.X+Polynomial.C 18 := by
  rw [emitAx1_native,emitRetarget_time]
  rfl

noncomputable def emitAx2_native :
    TM2ComputableInPolyTime emitFormulaFrame (fun w : List Bool => w) (encodeFormula ∘ emitAx2Formula) :=
  emitRetarget (emitFormulaTemplate_native emitAx2Template) (funext emitAx2_formula)

theorem emitAx2_native_clock : emitAx2_native.time = Polynomial.C 20*Polynomial.X+Polynomial.C 42 := by
  rw [emitAx2_native,emitRetarget_time]
  rfl

noncomputable def emitAx3_native :
    TM2ComputableInPolyTime emitFormulaFrame (fun w : List Bool => w) (encodeFormula ∘ emitAx3Formula) :=
  emitRetarget (emitFormulaTemplate_native emitAx3Template) (funext emitAx3_formula)

theorem emitAx3_native_clock : emitAx3_native.time = Polynomial.C 19*Polynomial.X+Polynomial.C 40 := by
  rw [emitAx3_native,emitRetarget_time]
  rfl

end NextRiemannChallenge
namespace NextRiemannChallenge
open Turing Turing.TM2 StateTransition

theorem emitAx1_tautology (w : Option Bool→Formula) : (emitAx1Formula w).Tautology := by
  intro v; exact hilbert_sound (emitAx1_hilbert w) v (by simp)
theorem emitAx2_tautology (w : Option Bool→Formula) : (emitAx2Formula w).Tautology := by
  intro v; exact hilbert_sound (emitAx2_hilbert w) v (by simp)
theorem emitAx3_tautology (w : Option Bool→Formula) : (emitAx3Formula w).Tautology := by
  intro v; exact hilbert_sound (emitAx3_hilbert w) v (by simp)

/-- The typed emitter is intentionally not the raw proof checker: an absent
operand delimiter is not validated by the low-level emission routine. -/
theorem emit_read_empty {m : ℕ} (t : Fin m → EmitAtom) (r : Option Bool)
    (S : Fin m→List Bool) (v : Option Bool) :
    (emitTM t).step (emitRun (.inl r) [] S v) =
      some (emitRun (emitNext r) [] S none) := by
  change some (stepAux (emitRead t r) v (emitStacks [] S)) = _
  simp [emitRead,stepAux,emit_update_none,emitGoto,emitRun]

noncomputable def emitEmptyOutputs {m : ℕ} (t : Fin m→EmitAtom) :
    TM2OutputsInTime (emitTM t) [] (some (emitTemplateWord t (fun _ => [])))
      ((emitTemplateWord t (fun _ => [])).length+m+4) := by
  change EvalsToInTime (emitTM t).step (initList (emitTM t) [])
    (some (haltList (emitTM t) (emitTemplateWord t (fun _ => [])))) _
  have hinit : initList (emitTM t) [] = emitRun (.inl none) [] (fun _ => []) none := by
    unfold initList emitRun
    congr 1
    funext k; cases k <;> rfl
  rw [hinit]
  have h1 : EvalsToInTime (emitTM t).step (emitRun (.inl none) [] (fun _ => []) none)
      (some (emitRun (.inl (some false)) [] (fun _ => []) none)) 1 := by
    refine ⟨⟨1, ?_⟩, le_rfl⟩; rw [Function.iterate_one]; exact emit_read_empty t none _ _
  have h2 : EvalsToInTime (emitTM t).step (emitRun (.inl (some false)) [] (fun _ => []) none)
      (some (emitRun (.inl (some true)) [] (fun _ => []) none)) 1 := by
    refine ⟨⟨1, ?_⟩, le_rfl⟩; rw [Function.iterate_one]; exact emit_read_empty t (some false) _ _
  have h3 : EvalsToInTime (emitTM t).step (emitRun (.inl (some true)) [] (fun _ => []) none)
      (some (emitRun (.inr ⟨m,by omega⟩) [] (fun _ => []) none)) 1 := by
    refine ⟨⟨1, ?_⟩, le_rfl⟩; rw [Function.iterate_one]; exact emit_read_empty t (some true) _ _
  have hl : emitLoaded t (fun _ => []) = fun _ => [] := by
    funext j; unfold emitLoaded; cases t j <;> rfl
  have h4 := emitOutputLoop t m (by omega) (fun _ => []) [] none (by simp) (by simp)
  simp only [List.append_nil] at h4
  have H := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4
  unfold emitTemplateWord; rw [hl]
  exact ⟨H.toEvalsTo,H.steps_le_m.trans (by omega)⟩

theorem emitAx1_empty_word : emitTemplateWord emitAx1Template (fun _ => []) = [true,false,true,false] := by
  simp [emitTemplateWord,emitStackPrefix,emitStackAtom,emitLoaded,emitAx1Template]

noncomputable def emitAx1_empty_native : TM2OutputsInTime (emitTM emitAx1Template) []
    (some [true,false,true,false]) 15 := by
  have h := emitEmptyOutputs emitAx1Template
  rw [emitAx1_empty_word] at h
  exact h

theorem emitAx1_empty_not_formula : rawFormulaOK [true,false,true,false] = false := by
  simp [rawFormulaOK,rawFormulaFrom]

theorem emitAx1_empty_invalid_witness :
    Nonempty (TM2OutputsInTime (emitTM emitAx1Template) [] (some [true,false,true,false]) 15) ∧
      ¬ ∃ p : Formula, [true,false,true,false] = encodeFormula p := by
  constructor
  · exact ⟨emitAx1_empty_native⟩
  · intro h
    have he := (rawFormulaOK_iff [true,false,true,false]).mpr h
    rw [emitAx1_empty_not_formula] at he
    cases he

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing Turing.TM2 StateTransition

/-- Fixed tautological fallback. The matcher is a word transducer; validity of its
two canonically encoded formula operands is a separate interface condition. -/
def mpFallback : List Bool := [true,false,false,false,false,false]

theorem mpFallback_encoding : mpFallback = encodeFormula (Formula.bot.imp Formula.bot) := rfl

/-- Consume an equal prefix, preserving the exact remaining suffix. -/
def mpStrip : List Bool → List Bool → List Bool
  | [], inp => inp
  | a::s, b::inp => if a == b then mpStrip s inp else mpFallback
  | _::_, [] => mpFallback

def mpTag : List Bool → List Bool → List Bool
  | true::false::inp, s => mpStrip s inp
  | _, _ => mpFallback

/-- First field is a terminated bit frame in reverse direction, followed by
a candidate implication word in its original order. All raw words halt. -/
def mpLoad : List Bool → List Bool → List Bool
  | false::rest, s => mpTag rest s
  | true::b::rest, s => mpLoad rest (b::s)
  | _,_ => mpFallback

def rawMP (w : List Bool) : List Bool := mpLoad w []

abbrev MPLabel := Option (Option Bool)
abbrev MPState := Option Bool × Option Bool
abbrev MPStmt := TM2.Stmt (fun _ : Bool => Bool) MPLabel MPState

def mpFail : MPStmt := .goto fun _ => some (some true)

def mpEmitFallback : MPStmt :=
  .push false (fun _ => false)
    (.push false (fun _ => false)
      (.push false (fun _ => false)
        (.push false (fun _ => false)
          (.push false (fun _ => false)
            (.push false (fun _ => true) (.load (fun _ => (none,none)) .halt))))))

/-- Native prefix matcher with load, implication-tag, comparison and
failure-cleanup labels. Output is the input stack's unconsumed tail. -/
abbrev mpTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ _ := Bool
  Λ := MPLabel
  main := none
  σ := MPState
  initialState := (none,none)
  m
    | none => .pop false (fun v o => (o,v.2))
        (.branch (fun v => v.1 == some true)
          (.pop false (fun v o => (o,v.2))
            (.branch (fun v => v.1.isSome)
              (.push true (fun v => v.1.getD false) (.goto fun _ => none)) mpFail))
          (.branch (fun v => v.1 == some false) (.goto fun _ => some none) mpFail))
    | some none => .pop false (fun v o => (o,v.2))
        (.pop false (fun v o => (v.1,o))
          (.branch (fun v => (v.1 == some true) && (v.2 == some false))
            (.goto fun _ => some (some false)) mpFail))
    | some (some false) => .pop true (fun v o => (o,v.2))
        (.branch (fun v => v.1.isSome)
          (.pop false (fun v o => (v.1,o))
            (.branch (fun v => v.1 == v.2)
              (.goto fun _ => some (some false)) mpFail))
          (.load (fun _ => (none,none)) .halt))
    | some (some true) => .pop false (fun v o => (o,v.2))
        (.pop true (fun v o => (v.1,o))
          (.branch (fun v => v.1.isSome || v.2.isSome)
            (.goto fun _ => some (some true)) mpEmitFallback))

def mpRun (l : MPLabel) (inp s : List Bool) (v : MPState) : mpTM.Cfg :=
  ⟨some l,v,fun k => if k then s else inp⟩

theorem mp_load_cons (b : Bool) (inp s : List Bool) (v : MPState) :
    mpTM.step (mpRun none (true::b::inp) s v) =
      some (mpRun none inp (b::s) (some b,v.2)) := by
  change some (stepAux (mpTM.m none) v (fun k => if k then s else true::b::inp)) = _
  simp [mpTM,stepAux,rawUpdateFalse,rawUpdateTrue]
  rfl

theorem mp_load_delim (inp s : List Bool) (v : MPState) :
    mpTM.step (mpRun none (false::inp) s v) =
      some (mpRun (some none) inp s (some false,v.2)) := by
  change some (stepAux (mpTM.m none) v (fun k => if k then s else false::inp)) = _
  simp [mpTM,stepAux,rawUpdateFalse]
  rfl

theorem mp_load_bad (inp s : List Bool) (v : MPState) (h : inp=[] ∨ inp=[true]) :
    mpTM.step (mpRun none inp s v) =
      some (mpRun (some (some true)) [] s (none,v.2)) := by
  rcases h with rfl|rfl <;>
    change some (stepAux (mpTM.m none) v (fun k => if k then s else _)) = _ <;>
    simp [mpTM,stepAux,mpFail,rawUpdateFalse] <;> rfl

theorem mp_tag_step (inp s : List Bool) (v : MPState) :
    mpTM.step (mpRun (some none) inp s v) =
      some (mpRun (if inp.head? == some true && inp.tail.head? == some false
                   then some (some false) else some (some true))
        inp.tail.tail s (inp.head?,inp.tail.head?)) := by
  change some (stepAux (mpTM.m (some none)) v (fun k => if k then s else inp)) = _
  simp [mpTM,stepAux,mpFail,rawUpdateFalse,mpRun]
  cases inp with
  | nil => rfl
  | cons b r =>
    cases r with
    | nil => cases b <;> rfl
    | cons c t => cases b <;> cases c <;> rfl

theorem mp_compare_nil (inp : List Bool) (v : MPState) :
    mpTM.step (mpRun (some (some false)) inp [] v) = some (haltList mpTM inp) := by
  change some (stepAux (mpTM.m (some (some false))) v (fun k : Bool => if k then [] else inp)) = _
  simp [mpTM,stepAux,rawUpdateTrue]
  congr 2
  funext k
  cases k <;> rfl

theorem mp_compare_cons (a : Bool) (s inp : List Bool) (v : MPState) :
    mpTM.step (mpRun (some (some false)) inp (a::s) v) =
      some (mpRun (if some a == inp.head? then some (some false) else some (some true))
        inp.tail s (some a,inp.head?)) := by
  change some (stepAux (mpTM.m (some (some false))) v (fun k => if k then a::s else inp)) = _
  simp [mpTM,stepAux,mpFail,rawUpdateTrue,rawUpdateFalse,mpRun]
  cases inp with
  | nil => rfl
  | cons b bs => cases a <;> cases b <;> rfl

theorem mp_fail_nil (v : MPState) :
    mpTM.step (mpRun (some (some true)) [] [] v) = some (haltList mpTM mpFallback) := by
  change some (stepAux (mpTM.m (some (some true))) v (fun k : Bool => if k then [] else [])) = _
  simp [mpTM,stepAux,mpEmitFallback]
  congr 2
  funext k
  cases k <;> rfl

theorem mp_fail_step (inp s : List Bool) (v : MPState) (h : inp ≠ [] ∨ s ≠ []) :
    mpTM.step (mpRun (some (some true)) inp s v) =
      some (mpRun (some (some true)) inp.tail s.tail (inp.head?,s.head?)) := by
  change some (stepAux (mpTM.m (some (some true))) v (fun k => if k then s else inp)) = _
  cases inp <;> cases s <;>
    simp_all [mpTM,stepAux,mpEmitFallback,rawUpdateTrue,rawUpdateFalse,mpRun] <;> rfl

def mpOneStep {a b : mpTM.Cfg} (h : mpTM.step a = some b) :
    EvalsToInTime mpTM.step a (some b) 1 :=
  ⟨⟨1, by rw [Function.iterate_one]; exact h⟩,Nat.le_refl 1⟩

def mpTimeWeaken {a : mpTM.Cfg} {b : Option mpTM.Cfg} {n m : ℕ}
    (h : EvalsToInTime mpTM.step a b n) (hm : n ≤ m) : EvalsToInTime mpTM.step a b m :=
  ⟨h.toEvalsTo,h.steps_le_m.trans hm⟩

noncomputable def mpFailRun (inp s : List Bool) (v : MPState) :
    EvalsToInTime mpTM.step (mpRun (some (some true)) inp s v)
      (some (haltList mpTM mpFallback)) (inp.length+s.length+1) := by
  by_cases h : inp=[] ∧ s=[]
  · obtain ⟨rfl,rfl⟩ := h
    exact mpOneStep (mp_fail_nil v)
  · have hne : inp ≠ [] ∨ s ≠ [] := by tauto
    have hs := mpOneStep (mp_fail_step inp s v hne)
    have ht := mpFailRun inp.tail s.tail (inp.head?,s.head?)
    exact mpTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hs ht) (by
      cases inp <;> cases s <;> simp_all
      omega)
termination_by inp.length+s.length
decreasing_by
  cases inp <;> cases s <;> simp_all
  omega

noncomputable def mpCompareRun (inp s : List Bool) (v : MPState) :
    EvalsToInTime mpTM.step (mpRun (some (some false)) inp s v)
      (some (haltList mpTM (mpStrip s inp))) (inp.length+s.length+2) := by
  induction s generalizing inp v with
  | nil =>
    exact mpTimeWeaken (mpOneStep (mp_compare_nil inp v)) (by simp)
  | cons a s ih =>
    cases inp with
    | nil =>
      have hs : mpTM.step (mpRun (some (some false)) [] (a::s) v) =
          some (mpRun (some (some true)) [] s (some a,none)) := by
        simpa using mp_compare_cons a s [] v
      exact mpTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ (mpOneStep hs)
        (mpFailRun [] s (some a,none))) (by simp)
    | cons b inp =>
      by_cases h : a=b
      · subst b
        have hs : mpTM.step (mpRun (some (some false)) (a::inp) (a::s) v) =
            some (mpRun (some (some false)) inp s (some a,some a)) := by
          simpa using mp_compare_cons a s (a::inp) v
        simpa [mpStrip] using mpTimeWeaken
          (EvalsToInTime.trans _ _ _ _ _ _ (mpOneStep hs) (ih inp (some a,some a)))
          (show _ ≤ (a::inp).length+(a::s).length+2 by simp; omega)
      · have hs : mpTM.step (mpRun (some (some false)) (b::inp) (a::s) v) =
            some (mpRun (some (some true)) inp s (some a,some b)) := by
          simpa [h] using mp_compare_cons a s (b::inp) v
        simpa [mpStrip,h] using mpTimeWeaken
          (EvalsToInTime.trans _ _ _ _ _ _ (mpOneStep hs) (mpFailRun inp s (some a,some b)))
          (show _ ≤ (b::inp).length+(a::s).length+2 by simp; omega)

noncomputable def mpTagRun (inp s : List Bool) (v : MPState) :
    EvalsToInTime mpTM.step (mpRun (some none) inp s v)
      (some (haltList mpTM (mpTag inp s))) (inp.length+s.length+3) := by
  match inp with
  | true::false::rest =>
    have hs : mpTM.step (mpRun (some none) (true::false::rest) s v) =
        some (mpRun (some (some false)) rest s (some true,some false)) := by
      simpa using mp_tag_step (true::false::rest) s v
    exact mpTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ (mpOneStep hs)
      (mpCompareRun rest s (some true,some false))) (by simp; omega)
  | [] =>
    have hs : mpTM.step (mpRun (some none) [] s v) =
        some (mpRun (some (some true)) [] s (none,none)) := by
      simpa using mp_tag_step [] s v
    exact mpTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ (mpOneStep hs)
      (mpFailRun [] s (none,none))) (by simp)
  | [b] =>
    have hs : mpTM.step (mpRun (some none) [b] s v) =
        some (mpRun (some (some true)) [] s (some b,none)) := by
      simpa using mp_tag_step [b] s v
    simpa [mpTag] using mpTimeWeaken
      (EvalsToInTime.trans _ _ _ _ _ _ (mpOneStep hs) (mpFailRun [] s (some b,none)))
      (show _ ≤ [b].length+s.length+3 by simp; omega)
  | true::true::rest =>
    have hs : mpTM.step (mpRun (some none) (true::true::rest) s v) =
        some (mpRun (some (some true)) rest s (some true,some true)) := by
      simpa using mp_tag_step (true::true::rest) s v
    exact mpTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ (mpOneStep hs)
      (mpFailRun rest s (some true,some true))) (by simp; omega)
  | false::b::rest =>
    have hs : mpTM.step (mpRun (some none) (false::b::rest) s v) =
        some (mpRun (some (some true)) rest s (some false,some b)) := by
      simpa using mp_tag_step (false::b::rest) s v
    exact mpTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ (mpOneStep hs)
      (mpFailRun rest s (some false,some b))) (by simp; omega)

noncomputable def mpLoadRun (inp s : List Bool) (v : MPState) :
    EvalsToInTime mpTM.step (mpRun none inp s v)
      (some (haltList mpTM (mpLoad inp s))) (inp.length+s.length+4) := by
  match inp with
  | [] =>
    exact mpTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _
      (mpOneStep (mp_load_bad [] s v (Or.inl rfl))) (mpFailRun [] s (none,v.2))) (by simp)
  | [true] =>
    exact mpTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _
      (mpOneStep (mp_load_bad [true] s v (Or.inr rfl))) (mpFailRun [] s (none,v.2))) (by simp; omega)
  | false::rest =>
    exact mpTimeWeaken
      (EvalsToInTime.trans _ _ _ _ _ _ (mpOneStep (mp_load_delim rest s v))
        (mpTagRun rest s (some false,v.2))) (by simp)
  | true::b::rest =>
    simpa only [mpLoad,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ (mpOneStep (mp_load_cons b rest s v))
        (mpLoadRun rest (b::s) (some b,v.2))
termination_by inp.length

noncomputable def rawMP_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w) rawMP where
  tm := mpTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X+4
  outputsFun w := by
    change TM2OutputsInTime mpTM (List.map id w) (some (List.map id (rawMP w)))
      ((Polynomial.X+4 : Polynomial ℕ).eval w.length)
    rw [List.map_id,List.map_id]
    have hinit : initList mpTM w = mpRun none w [] (none,none) := by
      change (⟨some none,(none,none),_⟩ : mpTM.Cfg) = _
      congr 2
      funext k
      cases k <;> rfl
    change EvalsToInTime mpTM.step (initList mpTM w)
      (some (haltList mpTM (rawMP w))) _
    rw [hinit]
    simpa [rawMP] using mpLoadRun w [] (none,none)

theorem rawMP_native_time : rawMP_native.time = Polynomial.X+4 := rfl

theorem mpStrip_append (x y : List Bool) :
    mpStrip x (x++y) = y := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [mpStrip] using ih

theorem mpLoad_frame (x y s : List Bool) :
    mpLoad (encodeBitDigits x++y) s = mpTag y (x.reverse++s) := by
  induction x generalizing s with
  | nil => rfl
  | cons b x ih =>
    simp only [encodeBitDigits,List.cons_append,mpLoad,List.reverse_cons,List.append_assoc]
    exact ih (b::s)

def encodeMPPair (p : Formula × Formula) : List Bool :=
  encodeBitDigits (encodeFormula p.1).reverse ++ encodeFormula p.2

theorem rawMP_hit (a b : Formula) : rawMP (encodeMPPair (a,a.imp b)) = encodeFormula b := by
  simp only [rawMP,encodeMPPair,mpLoad_frame,List.reverse_reverse,List.append_nil,encodeFormula,mpTag]
  exact mpStrip_append _ _

theorem mpStrip_no_prefix (x inp : List Bool) (h : ∀ y, inp ≠ x++y) :
    mpStrip x inp = mpFallback := by
  induction x generalizing inp with
  | nil => exact (h inp rfl).elim
  | cons a x ih =>
    cases inp with
    | nil => rfl
    | cons b inp =>
      by_cases hab : a=b
      · subst b
        simp only [mpStrip,beq_self_eq_true,ite_true]
        exact ih inp (fun y hy => h y (by simp [hy]))
      · simp [mpStrip,hab]

theorem rawMP_mismatch (a b c : Formula) (h : a ≠ b) :
    rawMP (encodeMPPair (a,b.imp c)) = mpFallback := by
  simp only [rawMP,encodeMPPair,mpLoad_frame,List.reverse_reverse,List.append_nil,encodeFormula,mpTag]
  apply mpStrip_no_prefix
  intro y hy
  exact h ((encodeFormula_prefix a b y (encodeFormula c) hy.symm).1)

theorem rawMP_nonimp_bot (a : Formula) :
    rawMP (encodeMPPair (a,Formula.bot)) = mpFallback := by
  simp [rawMP,encodeMPPair,mpLoad_frame,encodeFormula,mpTag]

theorem rawMP_nonimp_var (a : Formula) (i : ℕ) :
    rawMP (encodeMPPair (a,Formula.var i)) = mpFallback := by
  simp [rawMP,encodeMPPair,mpLoad_frame,encodeFormula,mpTag]

/-- The exact semantic scope: two canonical formula operands. Any failure
returns a fixed identity tautology. On arbitrary malformed raw inputs this
prefix transducer need not return valid formula words. -/
def mpPairFormula (p : Formula × Formula) : Formula :=
  match p.2 with
  | .imp a b => if p.1 = a then b else Formula.bot.imp Formula.bot
  | _ => Formula.bot.imp Formula.bot

theorem rawMP_canonical_pair (p : Formula × Formula) :
    rawMP (encodeMPPair p) = encodeFormula (mpPairFormula p) := by
  rcases p with ⟨a,b⟩
  cases b with
  | bot => exact (rawMP_nonimp_bot a).trans mpFallback_encoding
  | var i => exact (rawMP_nonimp_var a i).trans mpFallback_encoding
  | imp b c =>
    by_cases h : a=b
    · subst b; simpa [mpPairFormula] using rawMP_hit a c
    · simpa [mpPairFormula,h,mpFallback_encoding] using rawMP_mismatch a b c h

theorem mpPairFormula_sound (p : Formula × Formula)
    (ha : p.1.Tautology) (hb : p.2.Tautology) : (mpPairFormula p).Tautology := by
  rcases p with ⟨a,b⟩
  cases b with
  | bot => intro v hv; exact hv
  | var i => intro v hv; exact hv
  | imp b c =>
    by_cases h : a=b
    · subst b
      simp only [mpPairFormula,ite_true]
      intro v
      exact hb v (ha v)
    · simp only [mpPairFormula,h,ite_false]
      intro v hv
      exact hv

noncomputable def mpPair_native :
    TM2ComputableInPolyTime encodeMPPair encodeFormula mpPairFormula where
  tm := rawMP_native.tm
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := rawMP_native.time
  outputsFun p := by
    have H := rawMP_native.outputsFun (encodeMPPair p)
    rw [rawMP_canonical_pair] at H
    exact H

theorem mpPair_native_time : mpPair_native.time = Polynomial.X+4 := rfl

theorem encodeMPPair_injective : Function.Injective encodeMPPair := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  obtain ⟨ha,hb⟩ := encodeBitDigits_prefix (encodeFormula a).reverse
    (encodeFormula c).reverse (encodeFormula b) (encodeFormula d) h
  have hac : a=c := encodeFormula_injective (by simpa using congrArg List.reverse ha)
  have hbd : b=d := encodeFormula_injective hb
  subst c; subst d; rfl

theorem rawMP_truncated_frame : rawMP [true] = mpFallback := rfl

/-- Counterexample recording the raw matcher boundary: an empty first field
followed by just an implication tag leaves the empty suffix. This is NOT a
malformed-input-safe proof system; the canonical pair wrapper is essential. -/
theorem rawMP_malformed_boundary : rawMP [false,true,false] = [] ∧
    ¬ ∃ p : Formula, [] = encodeFormula p := by
  constructor
  · rfl
  · rintro ⟨p,h⟩
    cases p <;> simp [encodeFormula] at h

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing Turing.TM2 StateTransition

/-- A syntax guard: valid raw formula words are preserved exactly; malformed
words are replaced by the frozen identity tautology. Syntax is not truth. -/
def formulaGuardFallback : List Bool := [true,false,false,false,false,false]

def rawFormulaGuard (w : List Bool) : List Bool :=
  if rawFormulaOK w then w else formulaGuardFallback

abbrev GuardK := Option (Fin 3)
abbrev GuardLabel := Sum (Fin 5) (Fin 4)
abbrev GuardStmt := TM2.Stmt (fun _ : GuardK => Bool) GuardLabel RawState
abbrev GuardCfg := TM2.Cfg (fun _ : GuardK => Bool) GuardLabel RawState

/-- Lift every actual frozen recognizer statement to the corresponding stack
in a larger machine; redirect its halt to the flag-reading output phase. -/
def guardLift : RawStmt → GuardStmt
  | .push k f q => .push (some k) f (guardLift q)
  | .peek k f q => .peek (some k) f (guardLift q)
  | .pop k f q => .pop (some k) f (guardLift q)
  | .load f q => .load f (guardLift q)
  | .branch f q r => .branch f (guardLift q) (guardLift r)
  | .goto f => .goto fun v => .inl (f v)
  | .halt => .goto fun _ => .inr 2

def guardLiftStacks (S : Fin 3 → List Bool) (keep : List Bool) : GuardK → List Bool
  | some k => S k
  | none => keep

def guardLiftCfg (c : rawFormulaTM.Cfg) (keep : List Bool) : GuardCfg :=
  ⟨some (match c.l with | some l => .inl l | none => .inr 2),
    c.var,guardLiftStacks c.stk keep⟩

theorem guardLiftStacks_update (S : Fin 3 → List Bool) (keep : List Bool)
    (k : Fin 3) (xs : List Bool) :
    Function.update (guardLiftStacks S keep) (some k) xs =
      guardLiftStacks (Function.update S k xs) keep := by
  funext i
  cases i with
  | none => simp [guardLiftStacks,Function.update]
  | some i => by_cases h : i=k <;> simp [guardLiftStacks,Function.update,h]

theorem guardLiftStacks_update_keep (S : Fin 3 → List Bool) (keep xs : List Bool) :
    Function.update (guardLiftStacks S keep) none xs = guardLiftStacks S xs := by
  funext i
  cases i <;> simp [guardLiftStacks,Function.update]

theorem guardLift_stepAux (q : RawStmt) (v : RawState) (S : Fin 3 → List Bool)
    (keep : List Bool) :
    TM2.stepAux (guardLift q) v (guardLiftStacks S keep) =
      guardLiftCfg (TM2.stepAux q v S) keep := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [guardLift,TM2.stepAux]
    rw [guardLiftStacks_update]
    exact ih _ _
  | pop k f q ih =>
    simp only [guardLift,TM2.stepAux,guardLiftStacks]
    rw [guardLiftStacks_update]
    exact ih _ _
  | peek k f q ih => simp only [guardLift,TM2.stepAux,guardLiftStacks]; exact ih _ _
  | load f q ih => simp only [guardLift,TM2.stepAux]; exact ih _ _
  | branch f q r ihq ihr =>
    simp only [guardLift,TM2.stepAux]
    cases f v <;> simp [ihq,ihr]
  | goto f => rfl
  | halt => rfl

def guardFinish : GuardStmt :=
  .push (some 0) (fun _ => false)
    (.push (some 0) (fun _ => false)
      (.push (some 0) (fun _ => false)
        (.push (some 0) (fun _ => false)
          (.push (some 0) (fun _ => false)
            (.push (some 0) (fun _ => true) (.load (fun _ => (none,none)) .halt))))))

/-- Two real copying passes then the unchanged lifted recognizer and a
restore-or-discard pass. All four stacks are explicitly cleaned before halt. -/
def guardCode : GuardLabel → GuardStmt
  | .inl l => guardLift (rawCode l)
  | .inr 0 => .pop (some 0) (fun v o => (o,v.2))
      (.branch (fun v => v.1.isSome)
        (.push (some 2) (fun v => v.1.getD false)
          (.push none (fun v => v.1.getD false) (.goto fun _ => .inr 0)))
        (.goto fun _ => .inr 1))
  | .inr 1 => .pop (some 2) (fun v o => (o,v.2))
      (.branch (fun v => v.1.isSome)
        (.push (some 0) (fun v => v.1.getD false) (.goto fun _ => .inr 1))
        (.load (fun _ => (none,none)) (.goto fun _ => .inl 0)))
  | .inr 2 => .pop (some 2) (fun v o => (v.1,o)) (.goto fun _ => .inr 3)
  | .inr 3 => .pop none (fun v o => (o,v.2))
      (.branch (fun v => v.1.isSome)
        (.branch (fun v => v.2 == some true)
          (.push (some 0) (fun v => v.1.getD false) (.goto fun _ => .inr 3))
          (.goto fun _ => .inr 3))
        (.branch (fun v => v.2 == some true)
          (.load (fun _ => (none,none)) .halt) guardFinish))

abbrev formulaGuardTM : FinTM2 where
  K := GuardK
  k₀ := some 0
  k₁ := some 0
  Γ _ := Bool
  Λ := GuardLabel
  main := .inr 0
  σ := RawState
  initialState := (none,none)
  m := guardCode

theorem guardLift_iter (keep : List Bool) (n : ℕ) (c d : rawFormulaTM.Cfg)
    (h : (flip bind rawFormulaTM.step)^[n] (some c) = some d) :
    (flip bind formulaGuardTM.step)^[n] (some (guardLiftCfg c keep)) =
      some (guardLiftCfg d keep) := by
  induction n generalizing c with
  | zero =>
    simp only [Function.iterate_zero,id_eq,Option.some.injEq] at h ⊢
    exact congrArg (fun c => some (guardLiftCfg c keep)) h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    obtain ⟨l,v,S⟩ := c
    cases l with
    | none =>
      have hn : (flip bind rawFormulaTM.step) (some ⟨none,v,S⟩)=none := rfl
      rw [hn,Turing.PolyTimeCompAux.iter_none] at h
      cases h
    | some l =>
      change (flip bind rawFormulaTM.step)^[n]
        (some (TM2.stepAux (rawCode l) v S)) = some d at h
      have hs : (flip bind formulaGuardTM.step) (some (guardLiftCfg ⟨some l,v,S⟩ keep)) =
          some (guardLiftCfg (TM2.stepAux (rawCode l) v S) keep) := by
        change some (TM2.stepAux (guardLift (rawCode l)) v (guardLiftStacks S keep)) = _
        rw [guardLift_stepAux]
      rw [hs]
      exact ih _ h

def guardRun (l : GuardLabel) (xs ps ys keep : List Bool) (v : RawState) : GuardCfg :=
  ⟨some l,v,guardLiftStacks (rawStacks xs ps ys) keep⟩

theorem guard_copy_cons (b : Bool) (xs ys keep : List Bool) (v : RawState) :
    formulaGuardTM.step (guardRun (.inr 0) (b::xs) [] ys keep v) =
      some (guardRun (.inr 0) xs [] (b::ys) (b::keep) (some b,v.2)) := by
  change some (stepAux (guardCode (.inr 0)) v
    (guardLiftStacks (rawStacks (b::xs) [] ys) keep)) = _
  simp [guardCode,stepAux,guardLiftStacks_update,guardLiftStacks_update_keep,
    guardLiftStacks,guardRun]

theorem guard_copy_nil (ys keep : List Bool) (v : RawState) :
    formulaGuardTM.step (guardRun (.inr 0) [] [] ys keep v) =
      some (guardRun (.inr 1) [] [] ys keep (none,v.2)) := by
  change some (stepAux (guardCode (.inr 0)) v
    (guardLiftStacks (rawStacks [] [] ys) keep)) = _
  simp [guardCode,stepAux,guardLiftStacks_update,guardLiftStacks,guardRun]

theorem guard_restore_cons (b : Bool) (xs ys keep : List Bool) (v : RawState) :
    formulaGuardTM.step (guardRun (.inr 1) xs [] (b::ys) keep v) =
      some (guardRun (.inr 1) (b::xs) [] ys keep (some b,v.2)) := by
  change some (stepAux (guardCode (.inr 1)) v
    (guardLiftStacks (rawStacks xs [] (b::ys)) keep)) = _
  simp [guardCode,stepAux,guardLiftStacks_update,guardLiftStacks,guardRun]

theorem guard_restore_nil (xs keep : List Bool) (v : RawState) :
    formulaGuardTM.step (guardRun (.inr 1) xs [] [] keep v) =
      some (guardLiftCfg (initList rawFormulaTM xs) keep) := by
  change some (stepAux (guardCode (.inr 1)) v
    (guardLiftStacks (rawStacks xs [] []) keep)) = _
  simp [guardCode,stepAux,guardLiftStacks_update,guardLiftStacks,guardLiftCfg,raw_initList,rawCfg]

theorem guard_flag (b : Bool) (keep : List Bool) :
    formulaGuardTM.step (guardLiftCfg (haltList rawFormulaTM [b]) keep) =
      some (guardRun (.inr 3) [] [] [] keep (none,some b)) := by
  rw [raw_haltList]
  change some (stepAux (guardCode (.inr 2)) (none,none)
    (guardLiftStacks (rawStacks [] [] [b]) keep)) = _
  simp [guardCode,stepAux,guardLiftStacks_update,guardLiftStacks,guardRun]

theorem guard_output_cons (b a : Bool) (xs keep : List Bool) (v : Option Bool) :
    formulaGuardTM.step (guardRun (.inr 3) xs [] [] (a::keep) (v,some b)) =
      some (guardRun (.inr 3) (if b then a::xs else xs) [] [] keep (some a,some b)) := by
  change some (stepAux (guardCode (.inr 3)) (v,some b)
    (guardLiftStacks (rawStacks xs [] []) (a::keep))) = _
  cases b <;> simp [guardCode,stepAux,guardLiftStacks_update,
    guardLiftStacks_update_keep,guardLiftStacks,guardRun]

theorem guard_output_nil_true (xs : List Bool) (v : Option Bool) :
    formulaGuardTM.step (guardRun (.inr 3) xs [] [] [] (v,some true)) =
      some (haltList formulaGuardTM xs) := by
  change some (stepAux (guardCode (.inr 3)) (v,some true)
    (guardLiftStacks (rawStacks xs [] []) [])) = _
  simp [guardCode,stepAux,guardLiftStacks_update_keep,guardLiftStacks]
  congr 2
  funext k
  cases k with
  | none => rfl
  | some k => fin_cases k <;> rfl

theorem guard_output_nil_false (v : Option Bool) :
    formulaGuardTM.step (guardRun (.inr 3) [] [] [] [] (v,some false)) =
      some (haltList formulaGuardTM formulaGuardFallback) := by
  change some (stepAux (guardCode (.inr 3)) (v,some false)
    (guardLiftStacks (rawStacks [] [] []) [])) = _
  simp [guardCode,stepAux,guardFinish,guardLiftStacks_update_keep,guardLiftStacks]
  congr 2
  funext k
  cases k with
  | none => rfl
  | some k => fin_cases k <;> rfl

def guardOneStep {a b : GuardCfg} (h : formulaGuardTM.step a = some b) :
    EvalsToInTime formulaGuardTM.step a (some b) 1 :=
  ⟨⟨1,by rw [Function.iterate_one]; exact h⟩,Nat.le_refl 1⟩

def guardTimeWeaken {a : GuardCfg} {b : Option GuardCfg} {n m : ℕ}
    (h : EvalsToInTime formulaGuardTM.step a b n) (hm : n≤m) :
    EvalsToInTime formulaGuardTM.step a b m :=
  ⟨h.toEvalsTo,h.steps_le_m.trans hm⟩

noncomputable def guardCopyRun (xs ys keep : List Bool) (v : RawState) :
    EvalsToInTime formulaGuardTM.step (guardRun (.inr 0) xs [] ys keep v)
      (some (guardRun (.inr 1) [] [] (xs.reverse++ys) (xs.reverse++keep) (none,v.2)))
      (xs.length+1) := by
  induction xs generalizing ys keep v with
  | nil => exact guardOneStep (guard_copy_nil ys keep v)
  | cons b xs ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ (guardOneStep (guard_copy_cons b xs ys keep v))
        (ih (b::ys) (b::keep) (some b,v.2))

noncomputable def guardRestoreRun (xs ys keep : List Bool) (v : RawState) :
    EvalsToInTime formulaGuardTM.step (guardRun (.inr 1) xs [] ys keep v)
      (some (guardLiftCfg (initList rawFormulaTM (ys.reverse++xs)) keep)) (ys.length+1) := by
  induction ys generalizing xs v with
  | nil => exact guardOneStep (guard_restore_nil xs keep v)
  | cons b ys ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ (guardOneStep (guard_restore_cons b xs ys keep v))
        (ih (b::xs) (some b,v.2))

noncomputable def guardOutputTrueRun (xs keep : List Bool) (v : Option Bool) :
    EvalsToInTime formulaGuardTM.step (guardRun (.inr 3) xs [] [] keep (v,some true))
      (some (haltList formulaGuardTM (keep.reverse++xs))) (keep.length+1) := by
  induction keep generalizing xs v with
  | nil => exact guardOneStep (guard_output_nil_true xs v)
  | cons b keep ih =>
    have hs := guardOneStep (guard_output_cons true b xs keep v)
    simpa only [ite_true,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ hs (ih (b::xs) (some b))

noncomputable def guardOutputFalseRun (keep : List Bool) (v : Option Bool) :
    EvalsToInTime formulaGuardTM.step (guardRun (.inr 3) [] [] [] keep (v,some false))
      (some (haltList formulaGuardTM formulaGuardFallback)) (keep.length+1) := by
  induction keep generalizing v with
  | nil => exact guardOneStep (guard_output_nil_false v)
  | cons b keep ih =>
    have hs := guardOneStep (guard_output_cons false b [] keep v)
    simpa only [Bool.false_eq_true,ite_false,List.length_cons,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ hs (ih (some b))

theorem guard_init (xs : List Bool) :
    initList formulaGuardTM xs = guardRun (.inr 0) xs [] [] [] (none,none) := by
  unfold initList guardRun
  congr 2
  funext k
  cases k with
  | none => rfl
  | some k => fin_cases k <;> rfl

noncomputable def rawFormulaGuardOutputs (w : List Bool) :
    TM2OutputsInTime formulaGuardTM w (some (rawFormulaGuard w)) (7*w.length+10) := by
  change EvalsToInTime formulaGuardTM.step (initList formulaGuardTM w)
    (some (haltList formulaGuardTM (rawFormulaGuard w))) _
  rw [guard_init]
  have h1 := guardCopyRun w [] [] (none,none)
  simp only [List.append_nil] at h1
  have h2 := guardRestoreRun [] w.reverse w.reverse (none,none)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h2
  have h3src' : EvalsToInTime rawFormulaTM.step (initList rawFormulaTM w)
      (some (haltList rawFormulaTM [rawFormulaOK w])) (4*w.length+6) := by
    have hs := rawOneStep (raw_init_step w)
    have ht := Classical.choice (rawLoopOutputs_nonempty w none 1)
    have H := EvalsToInTime.trans _ _ _ _ _ _ hs ht
    rw [raw_initList]
    simpa [rawFormulaOK,Nat.add_assoc] using H
  have h3 : EvalsToInTime formulaGuardTM.step (guardLiftCfg (initList rawFormulaTM w) w.reverse)
      (some (guardLiftCfg (haltList rawFormulaTM [rawFormulaOK w]) w.reverse)) (4*w.length+6) :=
    ⟨⟨h3src'.steps,guardLift_iter _ _ _ _ h3src'.evals_in_steps⟩,h3src'.steps_le_m⟩
  have h4 := guardOneStep (guard_flag (rawFormulaOK w) w.reverse)
  have h5 : EvalsToInTime formulaGuardTM.step
      (guardRun (.inr 3) [] [] [] w.reverse (none,some (rawFormulaOK w)))
      (some (haltList formulaGuardTM (rawFormulaGuard w))) (w.length+1) := by
    cases h : rawFormulaOK w with
    | true => simpa [rawFormulaGuard,h] using guardOutputTrueRun [] w.reverse none
    | false => simpa [rawFormulaGuard,h] using guardOutputFalseRun w.reverse none
  have H := EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _
      (EvalsToInTime.trans _ _ _ _ _ _
        (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3) h4) h5
  exact guardTimeWeaken H (by omega)

noncomputable def rawFormulaGuard_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w) rawFormulaGuard where
  tm := formulaGuardTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 7 * Polynomial.X + 10
  outputsFun w := by
    change TM2OutputsInTime formulaGuardTM (List.map id w)
      (some (List.map id (rawFormulaGuard w))) ((7*Polynomial.X+10 : Polynomial ℕ).eval w.length)
    rw [List.map_id,List.map_id]
    simpa using rawFormulaGuardOutputs w

theorem rawFormulaGuard_native_time : rawFormulaGuard_native.time = 7*Polynomial.X+10 := rfl

theorem rawFormulaGuard_exact (p : Formula) :
    rawFormulaGuard (encodeFormula p) = encodeFormula p := by
  simp [rawFormulaGuard,(rawFormulaOK_iff _).mpr ⟨p,rfl⟩]

theorem rawFormulaGuard_valid (w : List Bool) :
    ∃ p : Formula, rawFormulaGuard w = encodeFormula p := by
  cases h : rawFormulaOK w with
  | true => obtain ⟨p,hp⟩ := (rawFormulaOK_iff w).mp h; exact ⟨p,by rw [rawFormulaGuard,h]; exact hp⟩
  | false => exact ⟨Formula.bot.imp Formula.bot,rfl.trans (by simp [rawFormulaGuard,h,formulaGuardFallback,encodeFormula])⟩

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing StateTransition

/-- Peel exactly the two status/list tags required by a final singleton state. -/
def stripFinalHeader : List Bool → List Bool
  | true::true::w => w
  | _ => []

abbrev StripStmt := TM2.Stmt (fun _ : Unit => Bool) Bool (Option Bool)
def stripCode (l : Bool) : StripStmt :=
  if l then .pop () (fun _ x => x)
    (.branch Option.isSome (.goto fun _ => true) .halt)
  else .pop () (fun _ x => x)
    (.branch (fun x => x == some true) (.pop () (fun _ x => x)
      (.branch (fun x => x == some true) (.load (fun _ => none) .halt) (.goto fun _ => true)))
      (.goto fun _ => true))

abbrev stripHeaderTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m := stripCode

def stripCfg (l : Bool) (v : Option Bool) (w : List Bool) : stripHeaderTM.Cfg :=
  ⟨some l,v,fun _ => w⟩

theorem strip_init (w : List Bool) : initList stripHeaderTM w = stripCfg false none w := rfl

theorem strip_halt (w : List Bool) : haltList stripHeaderTM w =
    (⟨none,none,fun _ => w⟩ : stripHeaderTM.Cfg) := rfl

theorem strip_good (w : List Bool) : stripHeaderTM.step (stripCfg false none (true::true::w)) =
    some (haltList stripHeaderTM w) := by
  simp [stripHeaderTM,FinTM2.step,stripCfg,stripCode,TM2.step,TM2.stepAux,strip_halt]
  congr 2

theorem strip_bad_empty : stripHeaderTM.step (stripCfg false none []) = some (stripCfg true none []) := by
  simp [stripHeaderTM,FinTM2.step,stripCfg,stripCode,TM2.step,TM2.stepAux]
  congr 2

theorem strip_bad_false (w : List Bool) : stripHeaderTM.step (stripCfg false none (false::w)) =
    some (stripCfg true (some false) w) := by
  simp [stripHeaderTM,FinTM2.step,stripCfg,stripCode,TM2.step,TM2.stepAux]
  congr 2

theorem strip_bad_single : stripHeaderTM.step (stripCfg false none [true]) = some (stripCfg true none []) := by
  simp [stripHeaderTM,FinTM2.step,stripCfg,stripCode,TM2.step,TM2.stepAux]
  congr 2

theorem strip_bad_second (w : List Bool) : stripHeaderTM.step (stripCfg false none (true::false::w)) =
    some (stripCfg true (some false) w) := by
  simp [stripHeaderTM,FinTM2.step,stripCfg,stripCode,TM2.step,TM2.stepAux]
  congr 2

theorem strip_drain_cons (v : Option Bool) (b : Bool) (w : List Bool) :
    stripHeaderTM.step (stripCfg true v (b::w)) = some (stripCfg true (some b) w) := by
  simp [stripHeaderTM,FinTM2.step,stripCfg,stripCode,TM2.step,TM2.stepAux]
  congr 2

theorem strip_drain_nil (v : Option Bool) : stripHeaderTM.step (stripCfg true v []) =
    some (haltList stripHeaderTM []) := by
  simp [stripHeaderTM,FinTM2.step,stripCfg,stripCode,TM2.step,TM2.stepAux,strip_halt]
  congr 2

def stripOne {a b : stripHeaderTM.Cfg} (h : stripHeaderTM.step a = some b) :
    EvalsToInTime stripHeaderTM.step a (some b) 1 :=
  ⟨⟨1,by rw [Function.iterate_one]; exact h⟩,le_rfl⟩

def stripWeaken {a : stripHeaderTM.Cfg} {b : Option stripHeaderTM.Cfg} {n m : ℕ}
    (h : EvalsToInTime stripHeaderTM.step a b n) (hm : n≤m) :
    EvalsToInTime stripHeaderTM.step a b m := ⟨h.toEvalsTo,h.steps_le_m.trans hm⟩

noncomputable def stripDrain (w : List Bool) (v : Option Bool) :
    EvalsToInTime stripHeaderTM.step (stripCfg true v w) (some (haltList stripHeaderTM [])) (w.length+1) := by
  induction w generalizing v with
  | nil => exact stripOne (strip_drain_nil v)
  | cons b w ih => exact EvalsToInTime.trans _ _ _ _ _ _ (stripOne (strip_drain_cons v b w)) (ih (some b))

noncomputable def stripOutputs (w : List Bool) : EvalsToInTime stripHeaderTM.step
    (stripCfg false none w) (some (haltList stripHeaderTM (stripFinalHeader w))) (w.length+2) := by
  cases w with
  | nil =>
    have h := EvalsToInTime.trans _ _ _ _ _ _ (stripOne strip_bad_empty) (stripDrain [] none)
    exact h
  | cons b w =>
    cases b with
    | false =>
      apply stripWeaken (EvalsToInTime.trans _ _ _ _ _ _ (stripOne (strip_bad_false w)) (stripDrain w (some false)))
      simp
    | true =>
      cases w with
      | nil =>
        apply stripWeaken (EvalsToInTime.trans _ _ _ _ _ _ (stripOne strip_bad_single) (stripDrain [] none))
        decide
      | cons b w =>
        cases b with
        | false =>
          apply stripWeaken (EvalsToInTime.trans _ _ _ _ _ _ (stripOne (strip_bad_second w)) (stripDrain w (some false)))
          simp
        | true =>
          apply stripWeaken (stripOne (strip_good w))
          simp

noncomputable def stripFinalHeader_native : TM2ComputableInPolyTime (fun w : List Bool => w) id stripFinalHeader where
  tm := stripHeaderTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X+2
  outputsFun w := by
    change EvalsToInTime stripHeaderTM.step (initList stripHeaderTM (w.map id))
      (some (haltList stripHeaderTM ((stripFinalHeader w).map id))) _
    rw [List.map_id,List.map_id,strip_init]
    simpa using stripOutputs w

theorem stripFinalHeader_native_time : stripFinalHeader_native.time = Polynomial.X+2 := rfl

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing Turing.TM2 StateTransition

def finishFallback : List Bool := [true,false,false,false,false,false]

def finishLoad : List Bool → List Bool → List Bool
  | false::rest,s => if rest = [true,false,false] then s.reverse else finishFallback
  | true::b::rest,s => finishLoad rest (b::s)
  | _,_ => finishFallback

def finishPacket : List Bool → List Bool
  | true::rest => finishLoad rest []
  | _ => finishFallback

abbrev FinishState := Option Bool × Option Bool × Option Bool × Option Bool
abbrev FinishStmt := TM2.Stmt (fun _ : Bool => Bool) (Fin 5) FinishState
abbrev FinishCfg := TM2.Cfg (fun _ : Bool => Bool) (Fin 5) FinishState

def finishEmit : FinishStmt :=
  .push false (fun _ => false)
    (.push false (fun _ => false)
      (.push false (fun _ => false)
        (.push false (fun _ => false)
          (.push false (fun _ => false)
            (.push false (fun _ => true) (.load (fun _ => (none,none,none,none)) .halt))))))

def finishFail : FinishStmt := .goto fun _ => 4

def finishRead0 (q : FinishStmt) : FinishStmt :=
  .pop false (fun v o => (o,v.2)) q

def finishRead1 (q : FinishStmt) : FinishStmt :=
  .pop false (fun v o => (v.1,o,v.2.2)) q

def finishRead2 (q : FinishStmt) : FinishStmt :=
  .pop false (fun v o => (v.1,v.2.1,o,v.2.2.2)) q

def finishRead3 (q : FinishStmt) : FinishStmt :=
  .pop false (fun v o => (v.1,v.2.1,v.2.2.1,o)) q

def finishCode (l : Fin 5) : FinishStmt :=
  if l=0 then finishRead0
    (.branch (fun v => v.1 == some true) (.goto fun _ => 1) finishFail)
  else if l=1 then finishRead0
    (.branch (fun v => v.1 == some true)
      (finishRead0 (.branch (fun v => v.1.isSome)
        (.push true (fun v => v.1.getD false) (.goto fun _ => 1)) finishFail))
      (.branch (fun v => v.1 == some false) (.goto fun _ => 2) finishFail))
  else if l=2 then finishRead0 (finishRead1 (finishRead2 (finishRead3
    (.branch (fun v => v == (some true,some false,some false,none))
      (.goto fun _ => 3) finishFail))))
  else if l=3 then .pop true (fun v o => (o,v.2))
    (.branch (fun v => v.1.isSome)
      (.push false (fun v => v.1.getD false) (.goto fun _ => 3))
      (.load (fun _ => (none,none,none,none)) .halt))
  else finishRead0 (.pop true (fun v o => (v.1,o,v.2.2))
    (.branch (fun v => v.1.isSome || v.2.1.isSome)
      (.goto fun _ => 4) finishEmit))

abbrev finishTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := FinishState
  initialState := (none,none,none,none)
  m := finishCode

def finishRun (l : Fin 5) (inp s : List Bool) (v : FinishState) : FinishCfg :=
  ⟨some l,v,fun k => if k then s else inp⟩

theorem finish_header_step (inp s : List Bool) (v : FinishState) :
    finishTM.step (finishRun 0 inp s v) =
      some (finishRun (if inp.head? == some true then 1 else 4) inp.tail s (inp.head?,v.2)) := by
  change some (stepAux (finishCode 0) v (fun k => if k then s else inp)) = _
  cases inp with
  | nil => simp [finishCode,finishRead0,finishFail,stepAux,rawUpdateFalse,finishRun]
  | cons b inp => cases b <;> simp [finishCode,finishRead0,finishFail,stepAux,rawUpdateFalse,finishRun]

theorem finish_load_cons (b : Bool) (inp s : List Bool) (v : FinishState) :
    finishTM.step (finishRun 1 (true::b::inp) s v) =
      some (finishRun 1 inp (b::s) (some b,v.2)) := by
  change some (stepAux (finishCode 1) v (fun k => if k then s else true::b::inp)) = _
  simp [finishCode,finishRead0,stepAux,rawUpdateFalse,rawUpdateTrue,finishRun]

theorem finish_load_delim (inp s : List Bool) (v : FinishState) :
    finishTM.step (finishRun 1 (false::inp) s v) =
      some (finishRun 2 inp s (some false,v.2)) := by
  change some (stepAux (finishCode 1) v (fun k => if k then s else false::inp)) = _
  simp [finishCode,finishRead0,stepAux,rawUpdateFalse,finishRun]

theorem finish_load_bad (inp s : List Bool) (v : FinishState) (h : inp=[] ∨ inp=[true]) :
    finishTM.step (finishRun 1 inp s v) =
      some (finishRun 4 [] s (none,v.2)) := by
  rcases h with rfl|rfl <;>
    change some (stepAux (finishCode 1) v (fun k => if k then s else _)) = _ <;>
    simp [finishCode,finishRead0,finishFail,stepAux,rawUpdateFalse,finishRun]

theorem finish_suffix_step (inp s : List Bool) (v : FinishState) :
    finishTM.step (finishRun 2 inp s v) =
      some (finishRun (if inp = [true,false,false] then 3 else 4)
        inp.tail.tail.tail.tail s (inp.head?,inp.tail.head?,inp.tail.tail.head?,inp.tail.tail.tail.head?)) := by
  change some (stepAux (finishCode 2) v (fun k => if k then s else inp)) = _
  simp [finishCode,finishRead0,finishRead1,finishRead2,finishRead3,finishFail,stepAux,rawUpdateFalse,finishRun]
  cases inp with
  | nil => rfl
  | cons b t =>
    cases t with
    | nil => cases b <;> rfl
    | cons c t =>
      cases t with
      | nil => cases b <;> cases c <;> rfl
      | cons d t =>
        cases t with
        | nil => cases b <;> cases c <;> cases d <;> rfl
        | cons e t => cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem finish_restore_cons (b : Bool) (inp s : List Bool) (v : FinishState) :
    finishTM.step (finishRun 3 inp (b::s) v) =
      some (finishRun 3 (b::inp) s (some b,v.2)) := by
  change some (stepAux (finishCode 3) v (fun k => if k then b::s else inp)) = _
  simp [finishCode,stepAux,rawUpdateFalse,rawUpdateTrue,finishRun]

theorem finish_restore_nil (inp : List Bool) (v : FinishState) :
    finishTM.step (finishRun 3 inp [] v) = some (haltList finishTM inp) := by
  change some (stepAux (finishCode 3) v (fun k : Bool => if k then [] else inp)) = _
  simp [finishCode,stepAux,rawUpdateTrue]
  congr 2
  funext k
  cases k <;> rfl

theorem finish_fail_nil (v : FinishState) :
    finishTM.step (finishRun 4 [] [] v) = some (haltList finishTM finishFallback) := by
  change some (stepAux (finishCode 4) v (fun k : Bool => if k then [] else [])) = _
  simp [finishCode,finishRead0,stepAux,finishEmit]
  congr 2
  funext k
  cases k <;> rfl

theorem finish_fail_step (inp s : List Bool) (v : FinishState) (h : inp ≠ [] ∨ s ≠ []) :
    finishTM.step (finishRun 4 inp s v) =
      some (finishRun 4 inp.tail s.tail (inp.head?,s.head?,v.2.2)) := by
  change some (stepAux (finishCode 4) v (fun k => if k then s else inp)) = _
  cases inp <;> cases s <;>
    simp_all [finishCode,finishRead0,stepAux,finishEmit,rawUpdateFalse,rawUpdateTrue,finishRun]

def finishOne {a b : FinishCfg} (h : finishTM.step a = some b) :
    EvalsToInTime finishTM.step a (some b) 1 :=
  ⟨⟨1,by rw [Function.iterate_one]; exact h⟩,Nat.le_refl 1⟩

def finishWeaken {a : FinishCfg} {b : Option FinishCfg} {n m : ℕ}
    (h : EvalsToInTime finishTM.step a b n) (hm : n≤m) : EvalsToInTime finishTM.step a b m :=
  ⟨h.toEvalsTo,h.steps_le_m.trans hm⟩

noncomputable def finishFailRun (inp s : List Bool) (v : FinishState) :
    EvalsToInTime finishTM.step (finishRun 4 inp s v)
      (some (haltList finishTM finishFallback)) (inp.length+s.length+1) := by
  by_cases h : inp=[] ∧ s=[]
  · obtain ⟨rfl,rfl⟩ := h
    exact finishOne (finish_fail_nil v)
  · have hne : inp ≠ [] ∨ s ≠ [] := by tauto
    have hs := finishOne (finish_fail_step inp s v hne)
    have ht := finishFailRun inp.tail s.tail (inp.head?,s.head?,v.2.2)
    exact finishWeaken (EvalsToInTime.trans _ _ _ _ _ _ hs ht) (by
      cases inp <;> cases s <;> simp_all
      omega)
termination_by inp.length+s.length
decreasing_by
  cases inp <;> cases s <;> simp_all
  omega

noncomputable def finishRestoreRun (inp s : List Bool) (v : FinishState) :
    EvalsToInTime finishTM.step (finishRun 3 inp s v)
      (some (haltList finishTM (s.reverse++inp))) (s.length+1) := by
  induction s generalizing inp v with
  | nil => exact finishOne (finish_restore_nil inp v)
  | cons b s ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ (finishOne (finish_restore_cons b inp s v))
        (ih (b::inp) (some b,v.2))

noncomputable def finishSuffixRun (inp s : List Bool) (v : FinishState) :
    EvalsToInTime finishTM.step (finishRun 2 inp s v)
      (some (haltList finishTM (if inp=[true,false,false] then s.reverse else finishFallback)))
      (inp.length+s.length+2) := by
  by_cases h : inp=[true,false,false]
  · subst inp
    have hs := finishOne (finish_suffix_step [true,false,false] s v)
    simp at hs
    have ht := finishRestoreRun [] s (some true,some false,some false,none)
    simp only [List.append_nil] at ht
    exact finishWeaken (EvalsToInTime.trans _ _ _ _ _ _ hs ht) (by simp)
  · have hs := finishOne (finish_suffix_step inp s v)
    simp only [h,ite_false] at hs ⊢
    have ht := finishFailRun inp.tail.tail.tail.tail s
      (inp.head?,inp.tail.head?,inp.tail.tail.head?,inp.tail.tail.tail.head?)
    have H := EvalsToInTime.trans _ _ _ _ _ _ hs ht
    have hl : inp.tail.tail.tail.tail.length ≤ inp.length := by
      simp only [List.length_tail]
      omega
    exact finishWeaken H (by omega)

noncomputable def finishLoadRun (inp s : List Bool) (v : FinishState) :
    EvalsToInTime finishTM.step (finishRun 1 inp s v)
      (some (haltList finishTM (finishLoad inp s))) (inp.length+s.length+2) := by
  match inp with
  | [] =>
    exact finishWeaken (EvalsToInTime.trans _ _ _ _ _ _
      (finishOne (finish_load_bad [] s v (Or.inl rfl))) (finishFailRun [] s (none,v.2)))
      (by simp)
  | [true] =>
    exact finishWeaken (EvalsToInTime.trans _ _ _ _ _ _
      (finishOne (finish_load_bad [true] s v (Or.inr rfl))) (finishFailRun [] s (none,v.2)))
      (by simp)
  | false::rest =>
    simpa only [finishLoad,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ (finishOne (finish_load_delim rest s v))
        (finishSuffixRun rest s (some false,v.2))
  | true::b::rest =>
    simpa only [finishLoad,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ (finishOne (finish_load_cons b rest s v))
        (finishLoadRun rest (b::s) (some b,v.2))

noncomputable def finishPacketOutputs (w : List Bool) :
    TM2OutputsInTime finishTM w (some (finishPacket w)) (w.length+3) := by
  change EvalsToInTime finishTM.step (initList finishTM w)
    (some (haltList finishTM (finishPacket w))) _
  have hinit : initList finishTM w = finishRun 0 w [] (none,none,none,none) := by
    change (⟨some 0,(none,none,none,none),_⟩ : FinishCfg) = _
    congr 2
    funext k
    cases k <;> rfl
  rw [hinit]
  match w with
  | [] =>
    have hs := finishOne (finish_header_step [] [] (none,none,none,none))
    simp at hs
    exact finishWeaken (EvalsToInTime.trans _ _ _ _ _ _ hs
      (finishFailRun [] [] (none,none,none,none))) (by decide)
  | false::rest =>
    have hs := finishOne (finish_header_step (false::rest) [] (none,none,none,none))
    simp at hs
    exact finishWeaken (EvalsToInTime.trans _ _ _ _ _ _ hs
      (finishFailRun rest [] (some false,none,none,none))) (by simp)
  | true::rest =>
    have hs := finishOne (finish_header_step (true::rest) [] (none,none,none,none))
    simp at hs
    exact finishWeaken (EvalsToInTime.trans _ _ _ _ _ _ hs
      (finishLoadRun rest [] (some true,none,none,none))) (by simp)

noncomputable def finishPacket_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w) finishPacket where
  tm := finishTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X+3
  outputsFun w := by
    change TM2OutputsInTime finishTM (List.map id w) (some (List.map id (finishPacket w)))
      ((Polynomial.X+3 : Polynomial ℕ).eval w.length)
    rw [List.map_id,List.map_id]
    simpa using finishPacketOutputs w

theorem finishPacket_native_time : finishPacket_native.time = Polynomial.X+3 := rfl

theorem finishLoad_frame (q tail s : List Bool) :
    finishLoad (encodeBitDigits q++tail) s =
      (if tail=[true,false,false] then s.reverse++q else finishFallback) := by
  induction q generalizing s with
  | nil => simp [encodeBitDigits,finishLoad]
  | cons b q ih =>
    simp only [encodeBitDigits,List.cons_append,finishLoad]
    rw [ih (b::s)]
    simp [List.reverse_cons,List.append_assoc]

theorem finishPacket_hit (q : List Bool) :
    finishPacket (true::(encodeBitDigits q++encodeBitDigits [false])) = q := by
  simp [finishPacket,finishLoad_frame,encodeBitDigits]

theorem finishPacket_bad_suffix (q t : List Bool) (h : t ≠ [false]) :
    finishPacket (true::(encodeBitDigits q++encodeBitDigits t)) = finishFallback := by
  simp only [finishPacket,finishLoad_frame,List.reverse_nil]
  have hn : encodeBitDigits t ≠ [true,false,false] := by
    intro he
    apply h
    exact encodeBitDigits_prefix t [false] [] [] (by simpa [encodeBitDigits] using he) |>.1
  simp [hn]

end NextRiemannChallenge
