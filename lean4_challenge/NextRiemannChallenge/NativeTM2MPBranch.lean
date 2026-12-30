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
open Turing Turing.TM2 StateTransition

def mpBranchUnframe (w acc : List Bool) : List Bool :=
  match w with
  | [false] => true::true::acc.reverse
  | true::b::tail => mpBranchUnframe tail (b::acc)
  | _ => [false]

def mpBranchCompare (a w : List Bool) : List Bool :=
  match a,w with
  | [],w => mpBranchUnframe w []
  | a::as,true::b::w => if a=b then mpBranchCompare as w else [false]
  | _,_ => [false]

def mpBranchCheckTag (a w : List Bool) : List Bool :=
  match w with
  | true::true::true::true::true::false::w => mpBranchCompare a w
  | _ => [false]

def mpBranchLoad (w acc : List Bool) : List Bool :=
  match w with
  | false::w => mpBranchCheckTag acc.reverse w
  | true::b::w => mpBranchLoad w (b::acc)
  | _ => [false]

/-- Only the first two canonical stack formulas are inspected. The untouched
remaining stack and unread stream are unframed verbatim. Rejecting returns
a distinguished status word rather than a tautological formula. -/
def mpBranchPacket : List Bool → List Bool
  | true::w => mpBranchLoad w []
  | _ => [false]

abbrev MPBState := Option Bool × Option Bool
abbrev MPBStmt := TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 9) MPBState

def mpbGoto (n : Fin 9) : MPBStmt := .goto fun _ => n
def mpbRead (i : Fin 3) (q : MPBStmt) : MPBStmt := .pop i (fun v o => (o,v.2)) q
def mpbRead2 (i : Fin 3) (q : MPBStmt) : MPBStmt := .pop i (fun v o => (v.1,o)) q
def mpbRequire (b : Bool) (q : MPBStmt) : MPBStmt :=
  mpbRead 0 (.branch (fun v => v.1 == some b) q (mpbGoto 8))
def mpbHalt : MPBStmt := .load (fun _ => (none,none)) .halt

def mpbCode (l : Fin 9) : MPBStmt :=
  if l=0 then mpbRequire true (mpbGoto 1)
  else if l=1 then mpbRead 0 (.branch (fun v => v.1 == some true)
    (mpbRead 0 (.branch (fun v => v.1.isSome)
      (.push 1 (fun v => v.1.getD false) (mpbGoto 1)) (mpbGoto 8)))
    (.branch (fun v => v.1 == some false) (mpbGoto 2) (mpbGoto 8)))
  else if l=2 then mpbRead 1 (.branch (fun v => v.1.isSome)
    (.push 2 (fun v => v.1.getD false) (mpbGoto 2)) (mpbGoto 3))
  else if l=3 then mpbRequire true (mpbRequire true (mpbRequire true
    (mpbRequire true (mpbRequire true (mpbRequire false (mpbGoto 4))))))
  else if l=4 then mpbRead 2 (.branch (fun v => v.1.isNone) (mpbGoto 5)
    (mpbRead2 0 (.branch (fun v => v.2 == some true)
      (mpbRead2 0 (.branch (fun v => v.1 == v.2) (mpbGoto 4) (mpbGoto 8))) (mpbGoto 8))))
  else if l=5 then mpbRead 0 (.branch (fun v => v.1 == some true)
    (mpbRead 0 (.branch (fun v => v.1.isSome)
      (.push 1 (fun v => v.1.getD false) (mpbGoto 5)) (mpbGoto 8)))
    (.branch (fun v => v.1 == some false) (mpbGoto 6) (mpbGoto 8)))
  else if l=6 then mpbRead 0 (.branch (fun v => v.1.isNone) (mpbGoto 7) (mpbGoto 8))
  else if l=7 then mpbRead 1 (.branch (fun v => v.1.isSome)
    (.push 0 (fun v => v.1.getD false) (mpbGoto 7))
    (.push 0 (fun _ => true) (.push 0 (fun _ => true) mpbHalt)))
  else mpbRead 0 (mpbRead2 1 (.branch (fun v => v.1.isSome || v.2.isSome)
    (mpbRead 2 (mpbGoto 8))
    (mpbRead 2 (.branch (fun v => v.1.isSome) (mpbGoto 8) (.push 0 (fun _ => false) mpbHalt)))))

abbrev mpBranchTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 9
  main := 0
  σ := MPBState
  initialState := (none,none)
  m := mpbCode

def mpbRun (l : Fin 9) (w s a : List Bool) (v : MPBState) : mpBranchTM.Cfg :=
  ⟨some l,v,rawStacks w s a⟩

def mpbOne {x y : mpBranchTM.Cfg} (h : mpBranchTM.step x = some y) :
    EvalsToInTime mpBranchTM.step x (some y) 1 :=
  ⟨⟨1,by rw [Function.iterate_one]; exact h⟩,le_rfl⟩

def mpbWeaken {x : mpBranchTM.Cfg} {y : Option mpBranchTM.Cfg} {n m : ℕ}
    (h : EvalsToInTime mpBranchTM.step x y n) (hm : n≤m) :
    EvalsToInTime mpBranchTM.step x y m := ⟨h.toEvalsTo,h.steps_le_m.trans hm⟩

theorem mpb_halt (w : List Bool) : haltList mpBranchTM w = ⟨none,(none,none),rawStacks w [] []⟩ := by
  change (⟨none,(none,none),_⟩ : mpBranchTM.Cfg) = _
  congr 2
  funext k
  fin_cases k <;> rfl

theorem mpb_header_true (w : List Bool) :
    mpBranchTM.step (mpbRun 0 (true::w) [] [] (none,none)) =
      some (mpbRun 1 w [] [] (some true,none)) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRequire,mpbRead,mpbGoto,step,stepAux]; rfl

theorem mpb_header_bad (w : List Bool) (h : w=[] ∨ w.head?=some false) :
    mpBranchTM.step (mpbRun 0 w [] [] (none,none)) =
      some (mpbRun 8 w.tail [] [] (w.head?,none)) := by
  cases w with
  | nil => simp [mpbRun,mpBranchTM,mpbCode,mpbRequire,mpbRead,mpbGoto,step,stepAux]; rfl
  | cons b w => cases b <;> simp_all [mpbRun,mpBranchTM,mpbCode,mpbRequire,mpbRead,mpbGoto,step,stepAux]; rfl

theorem mpb_load_cons (b : Bool) (w s : List Bool) (v : MPBState) :
    mpBranchTM.step (mpbRun 1 (true::b::w) s [] v) =
      some (mpbRun 1 w (b::s) [] (some b,v.2)) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbGoto,step,stepAux]; rfl

theorem mpb_load_delim (w s : List Bool) (v : MPBState) :
    mpBranchTM.step (mpbRun 1 (false::w) s [] v) =
      some (mpbRun 2 w s [] (some false,v.2)) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbGoto,step,stepAux]; rfl

theorem mpb_load_bad (w s : List Bool) (v : MPBState) (h : w=[] ∨ w=[true]) :
    mpBranchTM.step (mpbRun 1 w s [] v) =
      some (mpbRun 8 [] s [] (none,v.2)) := by
  rcases h with rfl|rfl <;> simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbGoto,step,stepAux] <;> rfl

theorem mpb_reverse_cons (b : Bool) (w s a : List Bool) (v : MPBState) :
    mpBranchTM.step (mpbRun 2 w (b::s) a v) =
      some (mpbRun 2 w s (b::a) (some b,v.2)) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbGoto,step,stepAux]; rfl

theorem mpb_reverse_nil (w a : List Bool) (v : MPBState) :
    mpBranchTM.step (mpbRun 2 w [] a v) =
      some (mpbRun 3 w [] a (none,v.2)) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbGoto,step,stepAux]; rfl

theorem mpb_tag_good (a w : List Bool) (v : MPBState) :
    mpBranchTM.step (mpbRun 3 (true::true::true::true::true::false::w) [] a v) =
      some (mpbRun 4 w [] a (some false,v.2)) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRequire,mpbRead,mpbGoto,step,stepAux]; rfl

-- Use a finite scan specification for the bounded prefix check.
def mpbTagScan (v : Option Bool) : List Bool → List Bool → (Fin 9 × List Bool × Option Bool)
  | [],w => (4,w,v)
  | b::bs,w => if w.head?=some b then mpbTagScan (some b) bs w.tail else (8,w.tail,w.head?)

theorem mpb_require_aux (bs w s a : List Bool) (v : MPBState) :
    stepAux (bs.foldr mpbRequire (mpbGoto 4)) v (rawStacks w s a) =
      (let r := mpbTagScan v.1 bs w
       mpbRun r.1 r.2.1 s a (r.2.2,v.2)) := by
  induction bs generalizing w v with
  | nil => rfl
  | cons b bs ih =>
    cases w with
    | nil => cases b <;> simp [mpbRequire,mpbRead,mpbGoto,mpbTagScan,mpbRun,stepAux]
    | cons c w =>
      cases b <;> cases c <;> simp [mpbRequire,mpbRead,mpbGoto,mpbTagScan,mpbRun,stepAux]
      · simpa [mpbGoto,mpbRun] using ih w (some false,v.2)
      · simpa [mpbGoto,mpbRun] using ih w (some true,v.2)

theorem mpb_tag_scan (a w : List Bool) (v : MPBState) :
    mpBranchTM.step (mpbRun 3 w [] a v) =
      some (let r := mpbTagScan v.1 [true,true,true,true,true,false] w
       mpbRun r.1 r.2.1 [] a (r.2.2,v.2)) := by
  exact congrArg some (mpb_require_aux [true,true,true,true,true,false] w [] a v)

theorem mpb_tag_scan_bad_general (bs w : List Bool) (v : Option Bool)
    (h : ∀ t, w ≠ bs++t) : (mpbTagScan v bs w).1=8 := by
  induction bs generalizing v w with
  | nil => exact (h w rfl).elim
  | cons b bs ih =>
    cases w with
    | nil => simp [mpbTagScan]
    | cons c w =>
      by_cases he : c=b
      · subst c
        simpa [mpbTagScan] using ih w (some b) (fun t ht => h t (by simp [ht]))
      · simp [mpbTagScan,he]

theorem mpb_tag_scan_length (v : Option Bool) (bs w : List Bool) :
    (mpbTagScan v bs w).2.1.length ≤ w.length := by
  induction bs generalizing v w with
  | nil => simp [mpbTagScan]
  | cons b bs ih =>
    by_cases h : w.head?=some b
    · simpa [mpbTagScan,h] using (ih (some b) w.tail).trans (by simp)
    · simp [mpbTagScan,h]

theorem mpb_compare_nil (w : List Bool) (v : MPBState) :
    mpBranchTM.step (mpbRun 4 w [] [] v) =
      some (mpbRun 5 w [] [] (none,v.2)) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbGoto,step,stepAux]; rfl

theorem mpb_compare_good (b : Bool) (w a : List Bool) (v : MPBState) :
    mpBranchTM.step (mpbRun 4 (true::b::w) [] (b::a) v) =
      some (mpbRun 4 w [] a (some b,some b)) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbRead2,mpbGoto,step,stepAux]; rfl

theorem mpb_compare_bad (b : Bool) (w a : List Bool) (v : MPBState)
    (h : ∀ t, w ≠ true::b::t) :
    ∃ (w' : List Bool) (v' : MPBState), w'.length≤w.length ∧
      mpBranchTM.step (mpbRun 4 w [] (b::a) v) = some (mpbRun 8 w' [] a v') := by
  cases w with
  | nil => exact ⟨[],(some b,none),le_rfl,by simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbRead2,mpbGoto,step,stepAux]; rfl⟩
  | cons c w =>
    cases c with
    | false => exact ⟨w,(some b,some false),by simp,by simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbRead2,mpbGoto,step,stepAux]; rfl⟩
    | true =>
      cases w with
      | nil => exact ⟨[],(some b,none),by simp,by simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbRead2,mpbGoto,step,stepAux]; rfl⟩
      | cons c w =>
        have hn : b≠c := by intro he; subst c; exact h w rfl
        exact ⟨w,(some b,some c),by simp; omega,by simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbRead2,mpbGoto,step,stepAux,hn]; rfl⟩

theorem mpb_unframe_cons (b : Bool) (w s : List Bool) (v : MPBState) :
    mpBranchTM.step (mpbRun 5 (true::b::w) s [] v) =
      some (mpbRun 5 w (b::s) [] (some b,v.2)) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbGoto,step,stepAux]; rfl

theorem mpb_unframe_delim (w s : List Bool) (v : MPBState) :
    mpBranchTM.step (mpbRun 5 (false::w) s [] v) =
      some (mpbRun 6 w s [] (some false,v.2)) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbGoto,step,stepAux]; rfl

theorem mpb_unframe_bad (w s : List Bool) (v : MPBState) (h : w=[] ∨ w=[true]) :
    mpBranchTM.step (mpbRun 5 w s [] v) =
      some (mpbRun 8 [] s [] (none,v.2)) := by
  rcases h with rfl|rfl <;> simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbGoto,step,stepAux] <;> rfl

theorem mpb_end_good (s : List Bool) (v : MPBState) :
    mpBranchTM.step (mpbRun 6 [] s [] v) =
      some (mpbRun 7 [] s [] (none,v.2)) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbGoto,step,stepAux]; rfl

theorem mpb_end_bad (b : Bool) (w s : List Bool) (v : MPBState) :
    mpBranchTM.step (mpbRun 6 (b::w) s [] v) =
      some (mpbRun 8 w s [] (some b,v.2)) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbGoto,step,stepAux]; rfl

theorem mpb_restore_cons (b : Bool) (w s : List Bool) (v : MPBState) :
    mpBranchTM.step (mpbRun 7 w (b::s) [] v) =
      some (mpbRun 7 (b::w) s [] (some b,v.2)) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbGoto,step,stepAux]; rfl

theorem mpb_restore_nil (w : List Bool) (v : MPBState) :
    mpBranchTM.step (mpbRun 7 w [] [] v) =
      some (haltList mpBranchTM (true::true::w)) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbGoto,mpbHalt,step,stepAux,mpb_halt]; rfl

theorem mpb_fail_nil (v : MPBState) :
    mpBranchTM.step (mpbRun 8 [] [] [] v) = some (haltList mpBranchTM [false]) := by
  simp [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbRead2,mpbGoto,mpbHalt,step,stepAux,mpb_halt]; rfl

theorem mpb_fail_step (w s a : List Bool) (v : MPBState)
    (h : w≠[] ∨ s≠[] ∨ a≠[]) :
    mpBranchTM.step (mpbRun 8 w s a v) =
      some (mpbRun 8 w.tail s.tail a.tail (a.head?,s.head?)) := by
  cases w <;> cases s <;> cases a <;> simp_all [mpbRun,mpBranchTM,mpbCode,mpbRead,mpbRead2,mpbGoto,step,stepAux] <;> rfl

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing Turing.TM2 StateTransition

noncomputable def mpbFailRun (w s a : List Bool) (v : MPBState) :
    EvalsToInTime mpBranchTM.step (mpbRun 8 w s a v)
      (some (haltList mpBranchTM [false])) (w.length+s.length+a.length+1) := by
  by_cases h : w=[] ∧ s=[] ∧ a=[]
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact mpbOne (mpb_fail_nil v)
  · have hn : w≠[] ∨ s≠[] ∨ a≠[] := by tauto
    have hs := mpbOne (mpb_fail_step w s a v hn)
    have ht := mpbFailRun w.tail s.tail a.tail (a.head?,s.head?)
    exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _ hs ht) (by
      cases w <;> cases s <;> cases a <;> simp_all <;> omega)
termination_by w.length+s.length+a.length
decreasing_by
  cases w <;> cases s <;> cases a <;> simp_all <;> omega

noncomputable def mpbRestoreRun (w s : List Bool) (v : MPBState) :
    EvalsToInTime mpBranchTM.step (mpbRun 7 w s [] v)
      (some (haltList mpBranchTM (true::true::(s.reverse++w)))) (s.length+1) := by
  induction s generalizing w v with
  | nil => exact mpbOne (mpb_restore_nil w v)
  | cons b s ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ (mpbOne (mpb_restore_cons b w s v))
        (ih (b::w) (some b,v.2))

noncomputable def mpbUnframeRun (w s : List Bool) (v : MPBState) :
    EvalsToInTime mpBranchTM.step (mpbRun 5 w s [] v)
      (some (haltList mpBranchTM (mpBranchUnframe w s))) (w.length+s.length+3) := by
  match w with
  | [] => exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _
      (mpbOne (mpb_unframe_bad [] s v (Or.inl rfl)))
      (mpbFailRun [] s [] (none,v.2))) (by simp)
  | [true] => exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _
      (mpbOne (mpb_unframe_bad [true] s v (Or.inr rfl)))
      (mpbFailRun [] s [] (none,v.2))) (by simp; omega)
  | false::[] =>
    have h := EvalsToInTime.trans _ _ _ _ _ _ (mpbOne (mpb_unframe_delim [] s v))
      (EvalsToInTime.trans _ _ _ _ _ _ (mpbOne (mpb_end_good s (some false,v.2)))
        (mpbRestoreRun [] s (none,v.2)))
    simpa [mpBranchUnframe] using mpbWeaken h (show _ ≤ [false].length+s.length+3 by simp)
  | false::b::w =>
    have h := EvalsToInTime.trans _ _ _ _ _ _ (mpbOne (mpb_unframe_delim (b::w) s v))
      (EvalsToInTime.trans _ _ _ _ _ _ (mpbOne (mpb_end_bad b w s (some false,v.2)))
        (mpbFailRun w s [] (some b,v.2)))
    simpa [mpBranchUnframe] using mpbWeaken h (show _ ≤ (false::b::w).length+s.length+3 by simp; omega)
  | true::b::w => exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _
      (mpbOne (mpb_unframe_cons b w s v))
      (mpbUnframeRun w (b::s) (some b,v.2))) (by simp; omega)

noncomputable def mpbCompareRun (w a : List Bool) (v : MPBState) :
    EvalsToInTime mpBranchTM.step (mpbRun 4 w [] a v)
      (some (haltList mpBranchTM (mpBranchCompare a w))) (w.length+a.length+4) := by
  induction a generalizing w v with
  | nil =>
    exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _ (mpbOne (mpb_compare_nil w v))
      (mpbUnframeRun w [] (none,v.2))) (by simp)
  | cons b a ih =>
    by_cases h : ∃ t, w=true::b::t
    · let t := Classical.choose h
      have hw : w=true::b::t := Classical.choose_spec h
      rw [hw]
      have ht := EvalsToInTime.trans _ _ _ _ _ _ (mpbOne (mpb_compare_good b t a v))
        (ih t (some b,some b))
      simpa [mpBranchCompare] using mpbWeaken ht
        (show _ ≤ (true::b::t).length+(b::a).length+4 by simp; omega)
    · have hn : ∀ t, w≠true::b::t := fun t ht => h ⟨t,ht⟩
      have hval : mpBranchCompare (b::a) w=[false] := by
        cases w with
        | nil => rfl
        | cons c w =>
          cases c with
          | false => rfl
          | true =>
            cases w with
            | nil => rfl
            | cons c w =>
              have he : b≠c := by intro he; subst c; exact hn w rfl
              simp [mpBranchCompare,he]
      let w' := Classical.choose (mpb_compare_bad b w a v hn)
      let v' := Classical.choose (Classical.choose_spec (mpb_compare_bad b w a v hn))
      have hh := Classical.choose_spec (Classical.choose_spec (mpb_compare_bad b w a v hn))
      have hle : w'.length ≤ w.length := hh.1
      have hs : mpBranchTM.step (mpbRun 4 w [] (b::a) v)=some (mpbRun 8 w' [] a v') := hh.2
      rw [hval]
      exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _ (mpbOne hs)
        (mpbFailRun w' [] a v')) (by simp; omega)

noncomputable def mpbTagRun (w a : List Bool) (v : MPBState) :
    EvalsToInTime mpBranchTM.step (mpbRun 3 w [] a v)
      (some (haltList mpBranchTM (mpBranchCheckTag a w))) (w.length+a.length+5) := by
  by_cases h : ∃ t, w=[true,true,true,true,true,false]++t
  · let t := Classical.choose h
    have hw : w=[true,true,true,true,true,false]++t := Classical.choose_spec h
    rw [hw]
    exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _ (mpbOne (mpb_tag_good a t v))
      (mpbCompareRun t a (some false,v.2))) (by simp; omega)
  · let r := mpbTagScan v.1 [true,true,true,true,true,false] w
    have hn : ∀ t, w≠[true,true,true,true,true,false]++t := fun t ht => h ⟨t,ht⟩
    have hr : r.1=8 := mpb_tag_scan_bad_general _ _ _ hn
    have hs := mpb_tag_scan a w v
    change _ = some (mpbRun r.1 r.2.1 [] a (r.2.2,v.2)) at hs
    rw [hr] at hs
    have hval : mpBranchCheckTag a w=[false] := by
      unfold mpBranchCheckTag
      split
      · exact (hn _ rfl).elim
      · rfl
    rw [hval]
    have hl := mpb_tag_scan_length v.1 [true,true,true,true,true,false] w
    change r.2.1.length ≤ w.length at hl
    exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _ (mpbOne hs)
      (mpbFailRun r.2.1 [] a (r.2.2,v.2))) (by simp; omega)

noncomputable def mpbReverseRun (w s a : List Bool) (v : MPBState) :
    EvalsToInTime mpBranchTM.step (mpbRun 2 w s a v)
      (some (mpbRun 3 w [] (s.reverse++a) (none,v.2))) (s.length+1) := by
  induction s generalizing a v with
  | nil => exact mpbOne (mpb_reverse_nil w a v)
  | cons b s ih =>
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ (mpbOne (mpb_reverse_cons b w s a v))
        (ih (b::a) (some b,v.2))

noncomputable def mpbLoadRun (w s : List Bool) (v : MPBState) :
    EvalsToInTime mpBranchTM.step (mpbRun 1 w s [] v)
      (some (haltList mpBranchTM (mpBranchLoad w s))) (2*w.length+2*s.length+7) := by
  match w with
  | [] => exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _
      (mpbOne (mpb_load_bad [] s v (Or.inl rfl)))
      (mpbFailRun [] s [] (none,v.2))) (by simp; omega)
  | [true] => exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _
      (mpbOne (mpb_load_bad [true] s v (Or.inr rfl)))
      (mpbFailRun [] s [] (none,v.2))) (by simp; omega)
  | false::w =>
    have h1 := mpbReverseRun w s [] (some false,v.2)
    simp only [List.append_nil] at h1
    exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _ (mpbOne (mpb_load_delim w s v))
      (EvalsToInTime.trans _ _ _ _ _ _ h1 (mpbTagRun w s.reverse (none,v.2)))) (by simp; omega)
  | true::b::w => exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _
      (mpbOne (mpb_load_cons b w s v))
      (mpbLoadRun w (b::s) (some b,v.2))) (by simp; omega)

noncomputable def mpBranchPacketOutputs (w : List Bool) :
    TM2OutputsInTime mpBranchTM w (some (mpBranchPacket w)) (2*w.length+8) := by
  change EvalsToInTime mpBranchTM.step (initList mpBranchTM w)
    (some (haltList mpBranchTM (mpBranchPacket w))) _
  have hinit : initList mpBranchTM w = mpbRun 0 w [] [] (none,none) := by
    change (⟨some 0,(none,none),_⟩ : mpBranchTM.Cfg) = _
    congr 2
    funext k
    fin_cases k <;> rfl
  rw [hinit]
  cases w with
  | nil => exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _
      (mpbOne (mpb_header_bad [] (Or.inl rfl))) (mpbFailRun [] [] [] (none,none))) (by decide)
  | cons b w =>
    cases b with
    | false => exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _
        (mpbOne (mpb_header_bad (false::w) (Or.inr rfl)))
        (mpbFailRun w [] [] (some false,none))) (by simp; omega)
    | true => exact mpbWeaken (EvalsToInTime.trans _ _ _ _ _ _
        (mpbOne (mpb_header_true w)) (mpbLoadRun w [] (some true,none))) (by simp)

noncomputable def mpBranchPacket_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w) mpBranchPacket where
  tm := mpBranchTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2*Polynomial.X+8
  outputsFun w := by
    change TM2OutputsInTime mpBranchTM (List.map id w) (some (List.map id (mpBranchPacket w)))
      ((2*Polynomial.X+8 : Polynomial ℕ).eval w.length)
    rw [List.map_id,List.map_id]
    simpa using mpBranchPacketOutputs w

theorem mpBranchPacket_clock : mpBranchPacket_native.time=2*Polynomial.X+8 := rfl

theorem mpBranchUnframe_frame (x s : List Bool) :
    mpBranchUnframe (encodeBitDigits x) s = true::true::(s.reverse++x) := by
  induction x generalizing s with
  | nil => simp [encodeBitDigits,mpBranchUnframe]
  | cons b x ih => simp [encodeBitDigits,mpBranchUnframe,ih,List.reverse_cons,List.append_assoc]

theorem mpBranchCompare_frame (x y : List Bool) :
    mpBranchCompare x (encodeBitDigits (x++y)) = true::true::y := by
  induction x with
  | nil => simpa [mpBranchCompare] using mpBranchUnframe_frame y []
  | cons b x ih => simpa [encodeBitDigits,mpBranchCompare] using ih

theorem mpBranchCompare_fail (x y : List Bool) (h : ∀ t, y ≠ x++t) :
    mpBranchCompare x (encodeBitDigits y) = [false] := by
  induction x generalizing y with
  | nil => exact (h y rfl).elim
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      by_cases he : a=b
      · subst b
        simp [encodeBitDigits,mpBranchCompare,ih y (fun t ht => h t (by simp [ht]))]
      · simp [encodeBitDigits,mpBranchCompare,he]

theorem mpBranchLoad_frame (x w s : List Bool) :
    mpBranchLoad (encodeBitDigits x++w) s = mpBranchCheckTag (s.reverse++x) w := by
  induction x generalizing s with
  | nil => simp [encodeBitDigits,mpBranchLoad]
  | cons b x ih =>
    simp only [encodeBitDigits,List.cons_append,mpBranchLoad,ih,List.reverse_cons,List.append_assoc,List.nil_append]

theorem mpBranchPacket_match (a b : Formula) (tail : List Bool) :
    mpBranchPacket (true::(encodeBitDigits (encodeFormula a)++
      encodeBitDigits (true::(encodeFormula (a.imp b)++tail)))) =
      true::true::(encodeFormula b++tail) := by
  rw [mpBranchPacket,mpBranchLoad_frame]
  change mpBranchCompare (encodeFormula a) (encodeBitDigits ((encodeFormula a++encodeFormula b)++tail)) = _
  simpa [List.append_assoc] using mpBranchCompare_frame (encodeFormula a) (encodeFormula b++tail)

theorem mpBranchPacket_mismatch (a a' b : Formula) (tail : List Bool) (h : a≠a') :
    mpBranchPacket (true::(encodeBitDigits (encodeFormula a)++
      encodeBitDigits (true::(encodeFormula (a'.imp b)++tail)))) = [false] := by
  rw [mpBranchPacket,mpBranchLoad_frame]
  change mpBranchCompare (encodeFormula a) (encodeBitDigits ((encodeFormula a'++encodeFormula b)++tail)) = _
  rw [List.append_assoc]
  apply mpBranchCompare_fail
  intro t ht
  exact h (encodeFormula_prefix a a' t (encodeFormula b++tail) ht.symm).1

theorem mpBranchPacket_underflow (a : Formula) (tail : List Bool) :
    mpBranchPacket (true::(encodeBitDigits (encodeFormula a)++encodeBitDigits (false::tail))) = [false] := by
  simp [mpBranchPacket,mpBranchLoad_frame,encodeBitDigits,mpBranchCheckTag]

theorem mpBranchPacket_nonimp_bot (a : Formula) (tail : List Bool) :
    mpBranchPacket (true::(encodeBitDigits (encodeFormula a)++
      encodeBitDigits (true::(encodeFormula Formula.bot++tail)))) = [false] := by
  simp [mpBranchPacket,mpBranchLoad_frame,encodeBitDigits,encodeFormula,mpBranchCheckTag]

theorem mpBranchPacket_nonimp_var (a : Formula) (i : ℕ) (tail : List Bool) :
    mpBranchPacket (true::(encodeBitDigits (encodeFormula a)++
      encodeBitDigits (true::(encodeFormula (Formula.var i)++tail)))) = [false] := by
  simp [mpBranchPacket,mpBranchLoad_frame,encodeBitDigits,encodeFormula,mpBranchCheckTag]

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing

/-- A complete MP branch on a canonical serialized state (with the opcode
already removed). It composes the frozen header and prefix readers with
the native packet matcher. On malformed states this is a literal
transducer, not a certificate verifier. -/
def mpBranchState (w : List Bool) : List Bool :=
  mpBranchPacket (splitRawPacket (stripFinalHeader w))

theorem mpBranchState_native : Nonempty (TM2ComputableInPolyTime
    (fun w : List Bool => w) (fun w : List Bool => w) mpBranchState) := by
  obtain ⟨h⟩ := splitRawPacket_native
  obtain ⟨h'⟩ := TM2ComputableInPolyTime.comp stripFinalHeader_native h
  exact TM2ComputableInPolyTime.comp h' mpBranchPacket_native

theorem mpBranchState_canonical (s : List Formula) (unread : List Bool) :
    mpBranchState (treeHilbertStateEncode (some (s,unread))) =
      treeHilbertStateEncode ((treeHilbertStep .mp s).map fun t => (t,unread)) := by
  cases s with
  | nil =>
    simp [treeHilbertStateEncode,mpBranchState,stripFinalHeader,encodeFormulaList,
      splitRawPacket_reject_empty,mpBranchPacket,treeHilbertStep]
  | cons a s =>
    cases s with
    | nil =>
      simp only [treeHilbertStateEncode,encodeFormulaList,List.cons_append,mpBranchState,
        stripFinalHeader,List.append_assoc]
      rw [splitRawPacket_encode]
      simpa [treeHilbertStep,treeHilbertStateEncode] using mpBranchPacket_underflow a unread
    | cons p rest =>
      have hs : stripFinalHeader (treeHilbertStateEncode (some (a::p::rest,unread))) =
        encodeFormula a ++ (true::(encodeFormula p ++ (encodeFormulaList rest++unread))) := by
        simp [treeHilbertStateEncode,encodeFormulaList,stripFinalHeader,List.append_assoc]
      rw [mpBranchState,hs,splitRawPacket_encode]
      cases p with
      | bot =>
        simpa [treeHilbertStep,treeHilbertStateEncode] using mpBranchPacket_nonimp_bot a
          (encodeFormulaList rest++unread)
      | var i =>
        simpa [treeHilbertStep,treeHilbertStateEncode] using mpBranchPacket_nonimp_var a i
          (encodeFormulaList rest++unread)
      | imp a' b =>
        by_cases h : a=a'
        · subst a'
          simpa [treeHilbertStep,treeHilbertStateEncode,encodeFormulaList,List.append_assoc] using
            mpBranchPacket_match a b (encodeFormulaList rest++unread)
        · simpa [treeHilbertStep,treeHilbertStateEncode,h] using
            mpBranchPacket_mismatch a a' b (encodeFormulaList rest++unread) h

theorem mpBranchState_error : mpBranchState [false]=[false] := by
  simp [mpBranchState,stripFinalHeader,splitRawPacket_reject_empty,mpBranchPacket]

end NextRiemannChallenge
