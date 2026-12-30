module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.NativeTM2TreePipeline

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge
open Turing StateTransition

/-- Prefix scanner with a unary number of still open formula slots.
The result is the precise unread remainder, not an acceptance bit. -/
def stateForestRest : Option Bool → ℕ → List Bool → Option (List Bool)
  | none,0,w => some w
  | none,n+1,false::false::rest => stateForestRest none n rest
  | none,n+1,false::true::rest => stateForestRest (some true) n rest
  | none,n+1,true::false::rest => stateForestRest none (n+2) rest
  | none,_+1,_ => none
  | some g,n,false::rest => if g then stateForestRest none n rest else none
  | some _,n,true::b::rest => stateForestRest (some b) n rest
  | some _,_,_ => none
termination_by _ _ w => w.length

theorem stateForestRest_digits (ds : List Bool) (g : Bool) (n : ℕ) (xs : List Bool) :
    stateForestRest (some g) n (encodeBitDigits ds ++ xs) =
      (if digitsEndOK g ds then stateForestRest none n xs else none) := by
  induction ds generalizing g with
  | nil => cases g <;> simp [encodeBitDigits,digitsEndOK,stateForestRest]
  | cons b ds ih =>
    simp only [encodeBitDigits,List.cons_append,stateForestRest,digitsEndOK]
    exact ih b

theorem stateForestRest_formula (p : Formula) (n : ℕ) (xs : List Bool) :
    stateForestRest none (n+1) (encodeFormula p ++ xs) = stateForestRest none n xs := by
  induction p generalizing n xs with
  | bot => simp [encodeFormula,stateForestRest]
  | var i =>
    simp only [encodeFormula,List.cons_append,stateForestRest,encodeNatBinary]
    rw [stateForestRest_digits, bits_are_canonical i]
    simp
  | imp p q hp hq =>
    simp only [encodeFormula,List.cons_append,stateForestRest,List.append_assoc]
    rw [hp (n+1),hq]

theorem stateForestRest_digit_sound (w tail : List Bool) (g : Bool) (n : ℕ)
    (h : stateForestRest (some g) n w = some tail) :
    ∃ ds xs : List Bool, w = encodeBitDigits ds ++ xs ∧
      digitsEndOK g ds = true ∧ stateForestRest none n xs = some tail := by
  cases w with
  | nil => simp [stateForestRest] at h
  | cons a rest =>
    cases a with
    | false =>
      cases g with
      | false => simp [stateForestRest] at h
      | true => exact ⟨[],rest,rfl,rfl,by simpa [stateForestRest] using h⟩
    | true =>
      cases rest with
      | nil => simp [stateForestRest] at h
      | cons b rest =>
        obtain ⟨ds,xs,he,hd,ht⟩ := stateForestRest_digit_sound rest tail b n
          (by simpa [stateForestRest] using h)
        exact ⟨b::ds,xs,by simp [encodeBitDigits,he],hd,ht⟩
termination_by w.length

theorem stateForestRest_sound (w tail : List Bool) (n : ℕ)
    (h : stateForestRest none n w = some tail) :
    ∃ ps : List Formula, ps.length=n ∧ w=(ps.map encodeFormula).flatten ++ tail := by
  cases n with
  | zero =>
    have he : w=tail := by simpa [stateForestRest] using h
    exact ⟨[],rfl,by simpa using he⟩
  | succ n =>
    cases w with
    | nil => simp [stateForestRest] at h
    | cons a rest =>
      cases rest with
      | nil => cases a <;> simp [stateForestRest] at h
      | cons b rest =>
        cases a with
        | false =>
          cases b with
          | false =>
            obtain ⟨ps,hlen,he⟩ := stateForestRest_sound rest tail n
              (by simpa [stateForestRest] using h)
            exact ⟨Formula.bot::ps,by simp [hlen],by simp [encodeFormula,he]⟩
          | true =>
            have hd : stateForestRest (some true) n rest = some tail := by simpa [stateForestRest] using h
            obtain ⟨ds,xs,he,hd,ht⟩ := stateForestRest_digit_sound rest tail true n hd
            have hl := congrArg List.length he
            simp only [List.length_append] at hl
            obtain ⟨ps,hlen,hflat⟩ := stateForestRest_sound xs tail n ht
            refine ⟨Formula.var (decodeNatDigits ds)::ps,by simp [hlen],?_⟩
            simp [encodeFormula,encodeNatBinary,canonical_digits_decode ds hd,hflat,he,List.append_assoc]
        | true =>
          cases b with
          | false =>
            obtain ⟨ps,hlen,he⟩ := stateForestRest_sound rest tail (n+2)
              (by simpa [stateForestRest] using h)
            cases ps with
            | nil => simp at hlen
            | cons p ps =>
              cases ps with
              | nil => simp at hlen
              | cons q qs =>
                refine ⟨p.imp q::qs,?_ ,?_⟩
                · simp only [List.length_cons] at hlen ⊢; omega
                · simp only [List.map_cons,List.flatten_cons,encodeFormula,List.cons_append,
                    List.append_assoc] at he ⊢
                  rw [he]
          | true => simp [stateForestRest] at h
termination_by w.length
decreasing_by
  all_goals simp_all
  omega

theorem stateForestRest_one (w tail : List Bool) :
    stateForestRest none 1 w = some tail ↔ ∃ p : Formula, w=encodeFormula p ++ tail := by
  constructor
  · intro h
    obtain ⟨ps,hlen,he⟩ := stateForestRest_sound w tail 1 h
    cases ps with
    | nil => simp at hlen
    | cons p ps =>
      have hnil : ps=[] := by simpa using hlen
      subst ps
      exact ⟨p,by simpa using he⟩
  · rintro ⟨p,rfl⟩
    simpa [stateForestRest] using stateForestRest_formula p 0 tail

/-- The scanning controller: no mode is the list boundary, some none is a
formula node, and some (some g) is a binary digit frame. -/
def stateScan : Option (Option Bool) → ℕ → List Bool → Option (List Bool)
  | none,_,[] => none
  | none,_,false::w => some w
  | none,_,true::w => stateScan (some none) 1 w
  | some none,0,w => stateScan none 0 w
  | some none,n+1,false::false::w => stateScan (some none) n w
  | some none,n+1,false::true::w => stateScan (some (some true)) n w
  | some none,n+1,true::false::w => stateScan (some none) (n+2) w
  | some none,_+1,_ => none
  | some (some g),n,false::w => if g then stateScan (some none) n w else none
  | some (some _),n,true::b::w => stateScan (some (some b)) n w
  | some (some _),_,_ => none
termination_by mode _ w => 2*w.length + (if mode = some none then 1 else 0)
decreasing_by
  all_goals simp
  all_goals omega

theorem stateScan_suffix (mode : Option (Option Bool)) (n : ℕ) (w tail : List Bool)
    (h : stateScan mode n w = some tail) : tail.length ≤ w.length := by
  fun_induction stateScan mode n w <;> simp_all <;> omega

theorem stateScan_forest (mode : Option Bool) (n : ℕ) (w : List Bool) :
    stateScan (some mode) n w = (stateForestRest mode n w).bind (stateScan none 0) := by
  fun_induction stateForestRest mode n w <;> simp_all [stateScan]

theorem stateScan_list_word (s : List Formula) (tail : List Bool) :
    stateScan none 0 (encodeFormulaList s ++ tail) = some tail := by
  induction s with
  | nil => simp [encodeFormulaList,stateScan]
  | cons p ps ih =>
    simp only [encodeFormulaList,List.cons_append,stateScan]
    rw [stateScan_forest,List.append_assoc,stateForestRest_formula]
    simpa [stateForestRest] using ih

theorem stateScan_list_sound (w tail : List Bool) (h : stateScan none 0 w = some tail) :
    ∃ s : List Formula, w = encodeFormulaList s ++ tail := by
  cases w with
  | nil => simp [stateScan] at h
  | cons b w =>
    cases b with
    | false => exact ⟨[],by simpa [stateScan,encodeFormulaList] using h⟩
    | true =>
      rw [stateScan,stateScan_forest] at h
      cases hs : stateForestRest none 1 w with
      | none => simp [hs] at h
      | some rest =>
        have hh : stateScan none 0 rest = some tail := by simpa [hs] using h
        obtain ⟨p,he⟩ := (stateForestRest_one w rest).mp hs
        have hl : rest.length ≤ w.length := by
          rw [he,List.length_append]; omega
        obtain ⟨s,hf⟩ := stateScan_list_sound rest tail hh
        exact ⟨p::s,by simp [encodeFormulaList,he,hf,List.append_assoc]⟩
termination_by w.length
decreasing_by simp_all

/-- Output a canonical two-frame packet, or one false bit. -/
def stateSplitWord (w : List Bool) : List Bool :=
  match treeHilbertStateDecode w with
  | none => [false]
  | some (s,tail) => true :: (encodeBitDigits (encodeFormulaList s) ++ encodeBitDigits tail)

def stateChunk : List Bool → List Bool
  | [] => []
  | b::w => true::b::stateChunk w

theorem stateChunk_append (a b : List Bool) :
    stateChunk (a++b) = stateChunk a ++ stateChunk b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [stateChunk,ih]

theorem stateChunk_frame (w : List Bool) : encodeBitDigits w = stateChunk w ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [stateChunk,encodeBitDigits,ih]

def stateScanOutput (mode : Option (Option Bool)) (n : ℕ) (w acc : List Bool) : List Bool :=
  match stateScan mode n w with
  | none => [false]
  | some tail => true :: (acc.reverse ++ encodeBitDigits (w.take (w.length-tail.length)) ++ encodeBitDigits tail)

theorem stateScanOutput_equiv (w : List Bool) :
    stateScanOutput none 0 w [] = stateSplitWord (true::w) := by
  cases h : stateScan none 0 w with
  | none =>
    cases hd : treeHilbertStateDecode (true::w) with
    | none => simp [stateScanOutput,h,stateSplitWord,hd]
    | some pair =>
      obtain ⟨s,tail⟩ := pair
      have he := treeHilbertState_decode_sound _ _ _ hd
      simp [treeHilbertStateEncode] at he
      have hs := stateScan_list_word s tail
      rw [←he,h] at hs
      contradiction
  | some tail =>
    obtain ⟨s,he⟩ := stateScan_list_sound w tail h
    have hd : treeHilbertStateDecode (true::w) = some (s,tail) := by
      rw [he]
      exact treeHilbertState_roundtrip (some (s,tail))
    rw [stateScanOutput,h,stateSplitWord,hd,he]
    simp

theorem stateScanOutput_advance (oldMode newMode : Option (Option Bool)) (n n' : ℕ)
    (p xs acc : List Bool)
    (h : stateScan oldMode n (p++xs) = stateScan newMode n' xs) :
    stateScanOutput oldMode n (p++xs) acc =
      stateScanOutput newMode n' xs ((stateChunk p).reverse ++ acc) := by
  simp only [stateScanOutput,h]
  cases hh : stateScan newMode n' xs with
  | none => rfl
  | some tail =>
    have hl := stateScan_suffix newMode n' xs tail hh
    have he : (p++xs).length-tail.length = p.length+(xs.length-tail.length) := by
      simp; omega
    have htake : (p++xs).take (p.length+(xs.length-tail.length)) =
        p++xs.take (xs.length-tail.length) := List.take_length_add_append _
    simp only []
    change (true :: (acc.reverse ++ encodeBitDigits ((p++xs).take ((p++xs).length-tail.length)) ++ encodeBitDigits tail)) = _
    rw [he,htake]
    simp [stateChunk_frame,stateChunk_append,List.append_assoc]

theorem stateScanOutput_done (xs acc : List Bool) :
    stateScanOutput none 0 (false::xs) acc =
      true :: (acc.reverse ++ [true,false,false] ++ encodeBitDigits xs) := by
  simp [stateScanOutput,stateScan,encodeBitDigits]

abbrev SPStmt := TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 8) RawState

def spGoto (l : Fin 8) : SPStmt :=
  .load (fun _ => (none,none)) (.goto fun _ => l)
def spInput (s : SPStmt) : SPStmt := .pop 0 (fun v x => (x,v.2)) s
def spSecond (s : SPStmt) : SPStmt := .pop 0 (fun v x => (v.1,x)) s
def spPending (s : SPStmt) : SPStmt := .pop 1 (fun v x => (v.1,x)) s
def spAccPop (s : SPStmt) : SPStmt := .pop 2 (fun v x => (v.1,x)) s
def spAccBit (b : RawState → Bool) (s : SPStmt) : SPStmt :=
  .push 2 (fun _ => true) (.push 2 b s)
def spAccFirst (s : SPStmt) : SPStmt := spAccBit (fun v => v.1.getD false) s
def spAccPair (s : SPStmt) : SPStmt :=
  spAccFirst (spAccBit (fun v => v.2.getD false) s)
def spHeaderCode : SPStmt :=
  spInput (.branch (fun v => v.1=some true) (spGoto 1) (spGoto 7))
def spListCode : SPStmt :=
  spInput (.branch (fun v => v.1.isNone) (spGoto 7)
    (spAccFirst (.branch (fun v => v.1=some true)
      (.push 1 (fun _ => true) (spGoto 2)) (.push 2 (fun _ => false) (spGoto 5)))))
def spTagPair : SPStmt :=
  .branch (fun v => v.2.isNone) (spGoto 7)
    (.branch (fun v => v.1=some false)
      (spAccPair (.branch (fun v => v.2=some false) (spGoto 2) (spGoto 3)))
      (.branch (fun v => v.2=some false)
        (spAccPair (.push 1 (fun _ => true) (.push 1 (fun _ => true) (spGoto 2))))
        (spGoto 7)))
def spNodeCode : SPStmt :=
  spPending (.branch (fun v => v.2.isNone) (spGoto 1)
    (spInput (.branch (fun v => v.1.isNone) (spGoto 7) (spSecond spTagPair))))
def spDigitCode (good : Bool) : SPStmt :=
  spInput (.branch (fun v => v.1.isNone) (spGoto 7)
    (.branch (fun v => v.1=some false)
      (if good then spAccFirst (spGoto 2) else spGoto 7)
      (spSecond (.branch (fun v => v.2.isNone) (spGoto 7)
        (spAccPair (.branch (fun v => v.2=some true) (spGoto 3) (spGoto 4)))))))
def spSuffixCode : SPStmt :=
  spInput (.branch (fun v => v.1.isNone)
    (.push 2 (fun _ => false) (spGoto 6)) (spAccFirst (spGoto 5)))
def spRestoreCode : SPStmt :=
  spAccPop (.branch (fun v => v.2.isNone)
    (.push 0 (fun _ => true) (.load (fun _ => (none,none)) .halt))
    (.push 0 (fun v => v.2.getD false) (spGoto 6)))
def spRejectCode : SPStmt :=
  spInput (spPending (.branch (fun v => v.1.isNone && v.2.isNone)
    (spAccPop (.branch (fun v => v.2.isNone)
      (.push 0 (fun _ => false) (.load (fun _ => (none,none)) .halt)) (spGoto 7)))
    (spAccPop (spGoto 7))))
def spCode (l : Fin 8) : SPStmt :=
  if l=0 then spHeaderCode else if l=1 then spListCode else if l=2 then spNodeCode
  else if l=3 then spDigitCode true else if l=4 then spDigitCode false else if l=5 then spSuffixCode
  else if l=6 then spRestoreCode else spRejectCode

abbrev stateParserTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 8
  main := 0
  σ := RawState
  initialState := (none,none)
  m := spCode

def spCfg (l : Fin 8) (xs ps acc : List Bool) : stateParserTM.Cfg :=
  ⟨some l,(none,none),rawStacks xs ps acc⟩
def spModeLabel (mode : Option (Option Bool)) : Fin 8 :=
  match mode with
  | none => 1
  | some none => 2
  | some (some true) => 3
  | some (some false) => 4

theorem sp_init (xs : List Bool) : initList stateParserTM xs = spCfg 0 xs [] [] := by
  unfold initList spCfg; congr 1; funext k; fin_cases k <;> rfl

theorem sp_halt (xs : List Bool) : haltList stateParserTM xs =
    (⟨none,(none,none),rawStacks xs [] []⟩ : stateParserTM.Cfg) := by
  unfold haltList; congr 1; funext k; fin_cases k <;> rfl

theorem sp_header_step (xs : List Bool) :
    stateParserTM.step (spCfg 0 xs [] []) =
      some (if xs.head? = some true then spCfg 1 xs.tail [] [] else spCfg 7 xs.tail [] []) := by
  cases xs with
  | nil => simp [stateParserTM,FinTM2.step,spCfg,spCode,spHeaderCode,spInput,spGoto,TM2.step,TM2.stepAux]; rfl
  | cons x xs => cases x <;> simp [stateParserTM,FinTM2.step,spCfg,spCode,spHeaderCode,spInput,spGoto,TM2.step,TM2.stepAux] <;> rfl

theorem sp_list_empty (acc : List Bool) :
    stateParserTM.step (spCfg 1 [] [] acc) = some (spCfg 7 [] [] acc) := by
  simp [stateParserTM,FinTM2.step,spCfg,spCode,spListCode,spInput,spGoto,TM2.step,TM2.stepAux]; rfl

theorem sp_list_cons (b : Bool) (xs acc : List Bool) :
    stateParserTM.step (spCfg 1 (b::xs) [] acc) =
      some (if b then spCfg 2 xs [true] (true::true::acc)
        else spCfg 5 xs [] (false::false::true::acc)) := by
  cases b <;> simp [stateParserTM,FinTM2.step,spCfg,spCode,spListCode,spInput,
    spAccFirst,spAccBit,spGoto,TM2.step,TM2.stepAux] <;> rfl

theorem sp_node_zero (xs acc : List Bool) :
    stateParserTM.step (spCfg 2 xs [] acc) = some (spCfg 1 xs [] acc) := by
  simp [stateParserTM,FinTM2.step,spCfg,spCode,spNodeCode,spPending,spGoto,TM2.step,TM2.stepAux]; rfl

theorem sp_node_empty (ps acc : List Bool) :
    stateParserTM.step (spCfg 2 [] (true::ps) acc) = some (spCfg 7 [] ps acc) := by
  simp [stateParserTM,FinTM2.step,spCfg,spCode,spNodeCode,spPending,spInput,spGoto,TM2.step,TM2.stepAux]; rfl

theorem sp_node_single (a : Bool) (ps acc : List Bool) :
    stateParserTM.step (spCfg 2 [a] (true::ps) acc) = some (spCfg 7 [] ps acc) := by
  simp [stateParserTM,FinTM2.step,spCfg,spCode,spNodeCode,spPending,spInput,spSecond,
    spTagPair,spGoto,TM2.step,TM2.stepAux]; rfl

theorem sp_node_pair (a b : Bool) (xs ps acc : List Bool) :
    stateParserTM.step (spCfg 2 (a::b::xs) (true::ps) acc) =
      some (if a then if b then spCfg 7 xs ps acc else spCfg 2 xs (true::true::ps) (false::true::true::true::acc)
        else if b then spCfg 3 xs ps (true::true::false::true::acc) else spCfg 2 xs ps (false::true::false::true::acc)) := by
  cases a <;> cases b <;>
    simp [stateParserTM,FinTM2.step,spCfg,spCode,spNodeCode,spPending,spInput,spSecond,
      spTagPair,spAccPair,spAccFirst,spAccBit,spGoto,TM2.step,TM2.stepAux] <;> rfl

theorem sp_digit_empty (g : Bool) (ps acc : List Bool) :
    stateParserTM.step (spCfg (spModeLabel (some (some g))) [] ps acc) = some (spCfg 7 [] ps acc) := by
  cases g <;> simp [stateParserTM,FinTM2.step,spCfg,spCode,spModeLabel,spDigitCode,spInput,spGoto,
    TM2.step,TM2.stepAux] <;> rfl

theorem sp_digit_end (g : Bool) (xs ps acc : List Bool) :
    stateParserTM.step (spCfg (spModeLabel (some (some g))) (false::xs) ps acc) =
      some (if g then spCfg 2 xs ps (false::true::acc) else spCfg 7 xs ps acc) := by
  cases g <;> simp [stateParserTM,FinTM2.step,spCfg,spCode,spModeLabel,spDigitCode,spInput,
    spAccFirst,spAccBit,spGoto,TM2.step,TM2.stepAux] <;> rfl

theorem sp_digit_single (g : Bool) (ps acc : List Bool) :
    stateParserTM.step (spCfg (spModeLabel (some (some g))) [true] ps acc) =
      some (spCfg 7 [] ps acc) := by
  cases g <;> simp [stateParserTM,FinTM2.step,spCfg,spCode,spModeLabel,spDigitCode,spInput,
    spSecond,spGoto,TM2.step,TM2.stepAux] <;> rfl

theorem sp_digit_pair (g b : Bool) (xs ps acc : List Bool) :
    stateParserTM.step (spCfg (spModeLabel (some (some g))) (true::b::xs) ps acc) =
      some (spCfg (spModeLabel (some (some b))) xs ps (b::true::true::true::acc)) := by
  cases g <;> cases b <;> simp [stateParserTM,FinTM2.step,spCfg,spCode,spModeLabel,spDigitCode,
    spInput,spSecond,spAccPair,spAccFirst,spAccBit,spGoto,TM2.step,TM2.stepAux] <;> rfl

theorem sp_suffix_cons (b : Bool) (xs acc : List Bool) :
    stateParserTM.step (spCfg 5 (b::xs) [] acc) = some (spCfg 5 xs [] (b::true::acc)) := by
  simp [stateParserTM,FinTM2.step,spCfg,spCode,spSuffixCode,spInput,spAccFirst,spAccBit,spGoto,
    TM2.step,TM2.stepAux]; rfl

theorem sp_suffix_nil (acc : List Bool) :
    stateParserTM.step (spCfg 5 [] [] acc) = some (spCfg 6 [] [] (false::acc)) := by
  simp [stateParserTM,FinTM2.step,spCfg,spCode,spSuffixCode,spInput,spGoto,TM2.step,TM2.stepAux]; rfl

theorem sp_restore_cons (b : Bool) (xs acc : List Bool) :
    stateParserTM.step (spCfg 6 xs [] (b::acc)) = some (spCfg 6 (b::xs) [] acc) := by
  simp [stateParserTM,FinTM2.step,spCfg,spCode,spRestoreCode,spAccPop,spGoto,TM2.step,TM2.stepAux]; rfl

theorem sp_restore_nil (xs : List Bool) :
    stateParserTM.step (spCfg 6 xs [] []) = some (haltList stateParserTM (true::xs)) := by
  rw [sp_halt]
  simp [stateParserTM,FinTM2.step,spCfg,spCode,spRestoreCode,spAccPop,spGoto,TM2.step,TM2.stepAux]; rfl

theorem sp_reject_nil :
    stateParserTM.step (spCfg 7 [] [] []) = some (haltList stateParserTM [false]) := by
  rw [sp_halt]
  simp [stateParserTM,FinTM2.step,spCfg,spCode,spRejectCode,spInput,spPending,spAccPop,spGoto,TM2.step,TM2.stepAux]; rfl

theorem sp_reject_cons (xs ps acc : List Bool) (h : xs≠[] ∨ ps≠[] ∨ acc≠[]) :
    stateParserTM.step (spCfg 7 xs ps acc) = some (spCfg 7 xs.tail ps.tail acc.tail) := by
  cases xs <;> cases ps <;> cases acc <;> simp_all [stateParserTM,FinTM2.step,spCfg,spCode,
    spRejectCode,spInput,spPending,spAccPop,spGoto,TM2.step,TM2.stepAux] <;> rfl

def spOne {a b : stateParserTM.Cfg} (h : stateParserTM.step a = some b) :
    EvalsToInTime stateParserTM.step a (some b) 1 :=
  ⟨⟨1,by rw [Function.iterate_one]; exact h⟩,le_rfl⟩

def spWeaken {a : stateParserTM.Cfg} {b : Option stateParserTM.Cfg} {n m : ℕ}
    (h : EvalsToInTime stateParserTM.step a b n) (hm : n≤m) :
    EvalsToInTime stateParserTM.step a b m :=
  ⟨h.toEvalsTo,h.steps_le_m.trans hm⟩

noncomputable def spRejectRun (xs ps acc : List Bool) :
    EvalsToInTime stateParserTM.step (spCfg 7 xs ps acc) (some (haltList stateParserTM [false]))
      (xs.length+ps.length+acc.length+1) := by
  by_cases h : xs=[] ∧ ps=[] ∧ acc=[]
  · obtain ⟨rfl,rfl,rfl⟩ := h; exact spOne sp_reject_nil
  · have hne : xs≠[] ∨ ps≠[] ∨ acc≠[] := by tauto
    have hstep := spOne (sp_reject_cons xs ps acc hne)
    have ht := spRejectRun xs.tail ps.tail acc.tail
    apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
    cases xs <;> cases ps <;> cases acc <;> simp_all <;> omega
termination_by xs.length+ps.length+acc.length
decreasing_by cases xs <;> cases ps <;> cases acc <;> simp_all <;> omega

noncomputable def spRestoreRun (xs acc : List Bool) :
    EvalsToInTime stateParserTM.step (spCfg 6 xs [] acc)
      (some (haltList stateParserTM (true::(acc.reverse++xs)))) (acc.length+1) := by
  induction acc generalizing xs with
  | nil => simpa using spOne (sp_restore_nil xs)
  | cons b acc ih =>
    have hstep := spOne (sp_restore_cons b xs acc)
    have ht := ih (b::xs)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ hstep ht

noncomputable def spSuffixRun (xs acc : List Bool) :
    EvalsToInTime stateParserTM.step (spCfg 5 xs [] acc)
      (some (haltList stateParserTM (true::(acc.reverse++encodeBitDigits xs))))
        (3*xs.length+acc.length+3) := by
  induction xs generalizing acc with
  | nil =>
    have hstep := spOne (sp_suffix_nil acc)
    have ht : EvalsToInTime stateParserTM.step (spCfg 6 [] [] (false::acc))
        (some (haltList stateParserTM (true::(acc.reverse++encodeBitDigits [])))) ((false::acc).length+1) := by
      simpa [List.reverse_cons,encodeBitDigits] using spRestoreRun [] (false::acc)
    apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
    simp
  | cons b xs ih =>
    have hstep := spOne (sp_suffix_cons b xs acc)
    have ht := ih (b::true::acc)
    convert EvalsToInTime.trans _ _ _ _ _ _ hstep ht using 1 <;>
      simp [List.reverse_cons,List.append_assoc,encodeBitDigits,Nat.mul_add]; omega

theorem spScanRun_nonempty (xs acc : List Bool) (mode : Option (Option Bool)) (n : ℕ)
    (hn : mode = none → n=0) :
    Nonempty (EvalsToInTime stateParserTM.step
      (spCfg (spModeLabel mode) xs (List.replicate n true) acc)
      (some (haltList stateParserTM (stateScanOutput mode n xs acc)))
      (8*xs.length+n+acc.length+10+(if mode=some none then 1 else 0))) := by
  refine ⟨?_⟩
  cases mode with
  | none =>
    have hn' := hn rfl
    subst n
    cases xs with
    | nil =>
      simp only [stateScanOutput,stateScan]
      apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ (spOne (sp_list_empty acc))
        (spRejectRun [] [] acc))
      simp
    | cons b xs =>
      cases b with
      | false =>
        rw [stateScanOutput_done]
        have hstep := spOne (sp_list_cons false xs acc)
        simp at hstep
        have ht := spSuffixRun xs (false::false::true::acc)
        apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep
          (by simpa [List.reverse_cons,List.append_assoc] using ht))
        simp; omega
      | true =>
        have he := stateScanOutput_advance none (some none) 0 1 [true] xs acc (by simp [stateScan])
        simp only [stateChunk,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append] at he
        rw [he]
        have hstep := spOne (sp_list_cons true xs acc)
        simp at hstep
        have ht := Classical.choice (spScanRun_nonempty xs (true::true::acc) (some none) 1 (by simp))
        apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
        simp; omega
  | some inner =>
    cases inner with
    | none =>
      cases n with
      | zero =>
        have he := stateScanOutput_advance (some none) none 0 0 [] xs acc (by simp [stateScan])
        simp [stateChunk] at he
        rw [he]
        have hstep := spOne (sp_node_zero xs acc)
        have ht := Classical.choice (spScanRun_nonempty xs acc none 0 (by simp))
        apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
        simp
      | succ n =>
        cases xs with
        | nil =>
          simp only [stateScanOutput,stateScan]
          have hstep := spOne (sp_node_empty (List.replicate n true) acc)
          apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep
            (spRejectRun [] (List.replicate n true) acc))
          simp; omega
        | cons a rest =>
          cases rest with
          | nil =>
            cases a <;> simp only [stateScanOutput,stateScan] <;>
              apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _
                (spOne (sp_node_single _ (List.replicate n true) acc))
                (spRejectRun [] (List.replicate n true) acc)) <;>
              simp <;> omega
          | cons b xs =>
            cases a <;> cases b
            · have he := stateScanOutput_advance (some none) (some none) (n+1) n [false,false] xs acc (by simp [stateScan])
              simp [stateChunk] at he
              rw [he]
              have hstep := spOne (sp_node_pair false false xs (List.replicate n true) acc)
              simp at hstep
              have ht := Classical.choice (spScanRun_nonempty xs (false::true::false::true::acc) (some none) n (by simp))
              apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
              simp; omega
            · have he := stateScanOutput_advance (some none) (some (some true)) (n+1) n [false,true] xs acc (by simp [stateScan])
              simp [stateChunk] at he
              rw [he]
              have hstep := spOne (sp_node_pair false true xs (List.replicate n true) acc)
              simp at hstep
              have ht := Classical.choice (spScanRun_nonempty xs (true::true::false::true::acc) (some (some true)) n (by simp))
              apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
              simp; omega
            · have he := stateScanOutput_advance (some none) (some none) (n+1) (n+2) [true,false] xs acc (by simp [stateScan])
              simp [stateChunk] at he
              rw [he]
              have hstep := spOne (sp_node_pair true false xs (List.replicate n true) acc)
              simp at hstep
              have ht := Classical.choice (spScanRun_nonempty xs (false::true::true::true::acc) (some none) (n+2) (by simp))
              apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
              simp; omega
            · simp only [stateScanOutput,stateScan]
              have hstep := spOne (sp_node_pair true true xs (List.replicate n true) acc)
              simp at hstep
              apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep
                (spRejectRun xs (List.replicate n true) acc))
              simp; omega
    | some g =>
      cases xs with
      | nil =>
        simp only [stateScanOutput,stateScan]
        apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _
          (spOne (sp_digit_empty g (List.replicate n true) acc))
          (spRejectRun [] (List.replicate n true) acc))
        simp
      | cons a rest =>
        cases a with
        | false =>
          cases g with
          | false =>
            simp [stateScanOutput,stateScan]
            have hstep := spOne (sp_digit_end false rest (List.replicate n true) acc)
            simp at hstep
            apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep
              (spRejectRun rest (List.replicate n true) acc))
            simp; omega
          | true =>
            have he := stateScanOutput_advance (some (some true)) (some none) n n [false] rest acc (by simp [stateScan])
            simp [stateChunk] at he
            rw [he]
            have hstep := spOne (sp_digit_end true rest (List.replicate n true) acc)
            simp at hstep
            have ht := Classical.choice (spScanRun_nonempty rest (false::true::acc) (some none) n (by simp))
            apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
            simp; omega
        | true =>
          cases rest with
          | nil =>
            simp only [stateScanOutput,stateScan]
            apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _
              (spOne (sp_digit_single g (List.replicate n true) acc))
              (spRejectRun [] (List.replicate n true) acc))
            simp; omega
          | cons b xs =>
            have he := stateScanOutput_advance (some (some g)) (some (some b)) n n [true,b] xs acc (by simp [stateScan])
            simp [stateChunk] at he
            rw [he]
            have hstep := spOne (sp_digit_pair g b xs (List.replicate n true) acc)
            have ht := Classical.choice (spScanRun_nonempty xs (b::true::true::true::acc) (some (some b)) n (by simp))
            apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
            simp; omega
termination_by 2*xs.length + (if mode=some none then 1 else 0)
decreasing_by
  all_goals simp_all
  all_goals omega

/-- Native total all-raw state splitting. Each parser phase consumes input,
or returns from a completed formula, and error cleanup is linear. -/
noncomputable def stateSplitWord_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w) stateSplitWord where
  tm := stateParserTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 8 * Polynomial.X + Polynomial.C 11
  outputsFun w := by
    change EvalsToInTime stateParserTM.step (initList stateParserTM (w.map id))
      (some (haltList stateParserTM ((stateSplitWord w).map id))) _
    rw [List.map_id,List.map_id,sp_init]
    cases w with
    | nil =>
      simp only [stateSplitWord,treeHilbertStateDecode]
      have hstep := spOne (sp_header_step [])
      simp at hstep
      apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep (spRejectRun [] [] []))
      simp
    | cons b w =>
      cases b with
      | false =>
        simp only [stateSplitWord,treeHilbertStateDecode]
        have hstep := spOne (sp_header_step (false::w))
        simp at hstep
        apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep (spRejectRun w [] []))
        simp; omega
      | true =>
        rw [←stateScanOutput_equiv]
        have hstep := spOne (sp_header_step (true::w))
        simp at hstep
        have ht := Classical.choice (spScanRun_nonempty w [] none 0 (by simp))
        apply spWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
        simp; omega

theorem stateSplitWord_native_time :
    stateSplitWord_native.time = Polynomial.C 8 * Polynomial.X + Polynomial.C 11 := rfl

theorem stateSplitWord_valid (s : List Formula) (w : List Bool) :
    stateSplitWord (true::(encodeFormulaList s++w)) =
      true::(encodeBitDigits (encodeFormulaList s)++encodeBitDigits w) := by
  have h := treeHilbertState_roundtrip (some (s,w))
  simpa [treeHilbertStateEncode,stateSplitWord,h] using congrArg
    (fun x => match x with | none => [false] | some (s,t) => true::(encodeBitDigits (encodeFormulaList s)++encodeBitDigits t)) h

end NextRiemannChallenge
