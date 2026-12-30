module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.NativeTM2Composition
public import NextRiemannChallenge.ProofSystemFoundations
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge

open Turing Turing.TM2 StateTransition

abbrev WordStmt := TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)
abbrev WordCfg := TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool)

/-- A native reverse-and-map transducer with source at stack false and output true. -/
abbrev reverseMapTM (f : Bool → Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m _ := .pop false (fun _ o => o)
    (.branch Option.isSome
      (.push true (fun v => f (v.getD false)) (.goto fun _ => false))
      .halt)

def reverseMapRunning (inp out : List Bool) (v : Option Bool) : WordCfg :=
  ⟨some false, v, fun k => if k then out else inp⟩

theorem reverseMap_cons_step (f : Bool → Bool) (b : Bool)
    (inp out : List Bool) (v : Option Bool) :
    (reverseMapTM f).step (reverseMapRunning (b::inp) out v) =
      some (reverseMapRunning inp (f b :: out) (some b)) := by
  change some (TM2.stepAux ((reverseMapTM f).m false) v
    (fun k => if k then out else b::inp)) = _
  have hs : Function.update (fun k : Bool => if k then out else b::inp)
      false inp = fun k => if k then out else inp := by
    funext k
    cases k <;> simp [Function.update]
  simp only [reverseMapTM, Bool.false_eq_true, ite_false, TM2.stepAux, List.head?_cons, List.tail_cons,
    Option.isSome_some, Bool.cond_true, Option.getD_some, hs]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem reverseMap_nil_step (f : Bool → Bool) (out : List Bool) (v : Option Bool) :
    (reverseMapTM f).step (reverseMapRunning [] out v) =
      some (haltList (reverseMapTM f) out) := by
  have hs : Function.update (fun k : Bool => if k then out else ([] : List Bool))
      false [] = fun k => if k then out else [] := by
    funext k
    cases k <;> simp [Function.update]
  change some (TM2.stepAux ((reverseMapTM f).m false) v
    (fun k => if k then out else [])) = _
  simp only [reverseMapTM, Bool.false_eq_true, ite_false, TM2.stepAux, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, hs]
  congr 2

noncomputable def reverseMapLoop (f : Bool → Bool) (inp out : List Bool)
    (v : Option Bool) :
    EvalsToInTime (reverseMapTM f).step (reverseMapRunning inp out v)
      (some (haltList (reverseMapTM f) ((inp.map f).reverse ++ out))) (inp.length+1) := by
  induction inp generalizing out v with
  | nil =>
    refine ⟨⟨1, ?_⟩, Nat.le_refl 1⟩
    rw [Function.iterate_one]
    exact reverseMap_nil_step f out v
  | cons b inp ih =>
    have h1 : EvalsToInTime (reverseMapTM f).step (reverseMapRunning (b::inp) out v)
        (some (reverseMapRunning inp (f b :: out) (some b))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact reverseMap_cons_step f b inp out v
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (ih (f b :: out) (some b))

noncomputable def reverseMapOutputs (f : Bool → Bool) (inp : List Bool) :
    TM2OutputsInTime (reverseMapTM f) inp (some ((inp.map f).reverse)) (inp.length+1) := by
  change EvalsToInTime (reverseMapTM f).step (initList (reverseMapTM f) inp)
    (some (haltList (reverseMapTM f) (inp.map f).reverse)) (inp.length+1)
  have h : initList (reverseMapTM f) inp = reverseMapRunning inp [] none := by
    change (⟨some false, none, _⟩ : WordCfg) = _
    congr 1
    funext k
    cases k <;> rfl
  rw [h]
  simpa using reverseMapLoop f inp [] none

noncomputable def reverseMap_native (f : Bool → Bool) :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w)
      (fun w => (w.map f).reverse) where
  tm := reverseMapTM f
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun w := by
    change TM2OutputsInTime (reverseMapTM f) (List.map id w)
      (some (List.map id (w.map f).reverse)) ((Polynomial.X+1 : Polynomial ℕ).eval w.length)
    rw [List.map_id,List.map_id]
    simpa using reverseMapOutputs f w

noncomputable def reverseWord_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w) List.reverse := by
  simpa using reverseMap_native id

/-- Two-pass native map: first move input into scratch, then restore its order. -/
abbrev mapWordTM (f : Bool → Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m l := if l then
    .pop true (fun _ o => o)
      (.branch Option.isSome
        (.push false (fun v => v.getD false) (.goto fun _ => true)) .halt)
    else
      .pop false (fun _ o => o)
        (.branch Option.isSome
          (.push true (fun v => f (v.getD false)) (.goto fun _ => false))
          (.goto fun _ => true))

def mapWordRunning (l : Bool) (inp scratch : List Bool) (v : Option Bool) : WordCfg :=
  ⟨some l, v, fun k => if k then scratch else inp⟩

theorem mapWord_first_cons (f : Bool → Bool) (b : Bool)
    (inp scratch : List Bool) (v : Option Bool) :
    (mapWordTM f).step (mapWordRunning false (b::inp) scratch v) =
      some (mapWordRunning false inp (f b :: scratch) (some b)) := by
  change some (TM2.stepAux ((mapWordTM f).m false) v
    (fun k => if k then scratch else b::inp)) = _
  have hs : Function.update (fun k : Bool => if k then scratch else b::inp)
      false inp = fun k => if k then scratch else inp := by
    funext k
    cases k <;> simp [Function.update]
  simp only [mapWordTM, Bool.false_eq_true, ite_false, TM2.stepAux, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, hs]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem mapWord_first_nil (f : Bool → Bool) (scratch : List Bool) (v : Option Bool) :
    (mapWordTM f).step (mapWordRunning false [] scratch v) =
      some (mapWordRunning true [] scratch none) := by
  have hs : Function.update (fun k : Bool => if k then scratch else ([] : List Bool))
      false [] = fun k => if k then scratch else [] := by
    funext k
    cases k <;> simp [Function.update]
  change some (TM2.stepAux ((mapWordTM f).m false) v
    (fun k => if k then scratch else [])) = _
  simp only [mapWordTM, Bool.false_eq_true, ite_false, TM2.stepAux,
    List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, hs]
  rfl

theorem mapWord_second_cons (f : Bool → Bool) (b : Bool)
    (inp scratch : List Bool) (v : Option Bool) :
    (mapWordTM f).step (mapWordRunning true inp (b::scratch) v) =
      some (mapWordRunning true (b::inp) scratch (some b)) := by
  change some (TM2.stepAux ((mapWordTM f).m true) v
    (fun k => if k then b::scratch else inp)) = _
  have hs : Function.update (fun k : Bool => if k then b::scratch else inp)
      true scratch = fun k => if k then scratch else inp := by
    funext k
    cases k <;> simp [Function.update]
  simp only [mapWordTM, ite_true, TM2.stepAux, List.head?_cons,
    List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some, hs]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem mapWord_second_nil (f : Bool → Bool) (inp : List Bool) (v : Option Bool) :
    (mapWordTM f).step (mapWordRunning true inp [] v) =
      some (haltList (mapWordTM f) inp) := by
  have hs : Function.update (fun k : Bool => if k then ([] : List Bool) else inp)
      true [] = fun k => if k then [] else inp := by
    funext k
    cases k <;> simp [Function.update]
  change some (TM2.stepAux ((mapWordTM f).m true) v
    (fun k => if k then [] else inp)) = _
  simp only [mapWordTM, ite_true, TM2.stepAux, List.head?_nil, List.tail_nil,
    Option.isSome_none, Bool.cond_false, hs]
  congr 2
  funext k
  cases k <;> rfl

noncomputable def mapWordFirstLoop (f : Bool → Bool) (inp scratch : List Bool)
    (v : Option Bool) :
    EvalsToInTime (mapWordTM f).step (mapWordRunning false inp scratch v)
      (some (mapWordRunning true [] ((inp.map f).reverse ++ scratch) none)) (inp.length+1) := by
  induction inp generalizing scratch v with
  | nil =>
    refine ⟨⟨1, ?_⟩, Nat.le_refl 1⟩
    rw [Function.iterate_one]
    exact mapWord_first_nil f scratch v
  | cons b inp ih =>
    have h1 : EvalsToInTime (mapWordTM f).step (mapWordRunning false (b::inp) scratch v)
        (some (mapWordRunning false inp (f b :: scratch) (some b))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact mapWord_first_cons f b inp scratch v
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (ih (f b :: scratch) (some b))

noncomputable def mapWordSecondLoop (f : Bool → Bool) (inp scratch : List Bool)
    (v : Option Bool) :
    EvalsToInTime (mapWordTM f).step (mapWordRunning true inp scratch v)
      (some (haltList (mapWordTM f) (scratch.reverse ++ inp))) (scratch.length+1) := by
  induction scratch generalizing inp v with
  | nil =>
    refine ⟨⟨1, ?_⟩, Nat.le_refl 1⟩
    rw [Function.iterate_one]
    exact mapWord_second_nil f inp v
  | cons b scratch ih =>
    have h1 : EvalsToInTime (mapWordTM f).step (mapWordRunning true inp (b::scratch) v)
        (some (mapWordRunning true (b::inp) scratch (some b))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact mapWord_second_cons f b inp scratch v
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (ih (b::inp) (some b))

noncomputable def mapWordOutputs (f : Bool → Bool) (inp : List Bool) :
    TM2OutputsInTime (mapWordTM f) inp (some (inp.map f)) (2*inp.length+2) := by
  change EvalsToInTime (mapWordTM f).step (initList (mapWordTM f) inp)
    (some (haltList (mapWordTM f) (inp.map f))) (2*inp.length+2)
  have h : initList (mapWordTM f) inp = mapWordRunning false inp [] none := by
    change (⟨some false, none, _⟩ : WordCfg) = _
    congr 1
    funext k
    cases k <;> rfl
  rw [h]
  have h1 := mapWordFirstLoop f inp [] none
  simp only [List.append_nil] at h1
  have h2 := mapWordSecondLoop f [] ((inp.map f).reverse) none
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_map] at h2
  have ht := EvalsToInTime.trans _ _ _ _ _ _ h1 h2
  convert ht using 1
  omega

noncomputable def mapWord_native (f : Bool → Bool) :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w)
      (List.map f) where
  tm := mapWordTM f
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2 * Polynomial.X + 2
  outputsFun w := by
    change TM2OutputsInTime (mapWordTM f) (List.map id w)
      (some (List.map id (w.map f))) ((2 * Polynomial.X+2 : Polynomial ℕ).eval w.length)
    rw [List.map_id,List.map_id]
    simpa using mapWordOutputs f w

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing Turing.TM2 StateTransition

abbrev DupCfg := TM2.Cfg (fun _ : Option Bool => Bool) (Option Bool) (Option Bool)

/-- Three native stacks: none=input/output, some false and some true=scratch copies. -/
abbrev duplicateWordTM : FinTM2 where
  K := Option Bool
  k₀ := none
  k₁ := none
  Γ _ := Bool
  Λ := Option Bool
  main := none
  σ := Option Bool
  initialState := none
  m
    | none => .pop none (fun _ o => o)
        (.branch Option.isSome
          (.push (some false) (fun v => v.getD false)
            (.push (some true) (fun v => v.getD false) (.goto fun _ => none)))
          (.goto fun _ => some false))
    | some false => .pop (some false) (fun _ o => o)
        (.branch Option.isSome
          (.push none (fun v => v.getD false) (.goto fun _ => some false))
          (.goto fun _ => some true))
    | some true => .pop (some true) (fun _ o => o)
        (.branch Option.isSome
          (.push none (fun v => v.getD false) (.goto fun _ => some true))
          .halt)

def dupStacks (inp left right : List Bool) : Option Bool → List Bool
  | none => inp
  | some false => left
  | some true => right

@[simp] theorem dupStacks_none (inp l r : List Bool) : dupStacks inp l r none = inp := rfl
@[simp] theorem dupStacks_left (inp l r : List Bool) : dupStacks inp l r (some false) = l := rfl
@[simp] theorem dupStacks_right (inp l r : List Bool) : dupStacks inp l r (some true) = r := rfl

def dupRunning (l : Option Bool) (inp left right : List Bool) (v : Option Bool) :
    DupCfg := ⟨some l, v, dupStacks inp left right⟩

theorem dup_update_input (inp left right inp' : List Bool) :
    Function.update (dupStacks inp left right) none inp' = dupStacks inp' left right := by
  funext k
  cases k with
  | none => simp [Function.update]
  | some b => cases b <;> simp [Function.update]

theorem dup_update_left (inp left right left' : List Bool) :
    Function.update (dupStacks inp left right) (some false) left' = dupStacks inp left' right := by
  funext k
  cases k with
  | none => simp [Function.update]
  | some b => cases b <;> simp [Function.update]

theorem dup_update_right (inp left right right' : List Bool) :
    Function.update (dupStacks inp left right) (some true) right' = dupStacks inp left right' := by
  funext k
  cases k with
  | none => simp [Function.update]
  | some b => cases b <;> simp [Function.update]

theorem dup_first_cons (b : Bool) (inp left right : List Bool) (v : Option Bool) :
    duplicateWordTM.step (dupRunning none (b::inp) left right v) =
      some (dupRunning none inp (b::left) (b::right) (some b)) := by
  change some (stepAux (duplicateWordTM.m none) v (dupStacks (b::inp) left right)) = _
  simp [duplicateWordTM, stepAux, dup_update_input, dup_update_left, dup_update_right]
  rfl

theorem dup_first_nil (left right : List Bool) (v : Option Bool) :
    duplicateWordTM.step (dupRunning none [] left right v) =
      some (dupRunning (some false) [] left right none) := by
  change some (stepAux (duplicateWordTM.m none) v (dupStacks [] left right)) = _
  simp [duplicateWordTM, stepAux, dup_update_input]
  rfl

theorem dup_second_cons (b : Bool) (inp left right : List Bool) (v : Option Bool) :
    duplicateWordTM.step (dupRunning (some false) inp (b::left) right v) =
      some (dupRunning (some false) (b::inp) left right (some b)) := by
  change some (stepAux (duplicateWordTM.m (some false)) v (dupStacks inp (b::left) right)) = _
  simp [duplicateWordTM, stepAux, dup_update_input, dup_update_left]
  rfl

theorem dup_second_nil (inp right : List Bool) (v : Option Bool) :
    duplicateWordTM.step (dupRunning (some false) inp [] right v) =
      some (dupRunning (some true) inp [] right none) := by
  change some (stepAux (duplicateWordTM.m (some false)) v (dupStacks inp [] right)) = _
  simp [duplicateWordTM, stepAux, dup_update_left]
  rfl

theorem dup_third_cons (b : Bool) (inp right : List Bool) (v : Option Bool) :
    duplicateWordTM.step (dupRunning (some true) inp [] (b::right) v) =
      some (dupRunning (some true) (b::inp) [] right (some b)) := by
  change some (stepAux (duplicateWordTM.m (some true)) v (dupStacks inp [] (b::right))) = _
  simp [duplicateWordTM, stepAux, dup_update_input, dup_update_right]
  rfl

theorem dup_third_nil (inp : List Bool) (v : Option Bool) :
    duplicateWordTM.step (dupRunning (some true) inp [] [] v) =
      some (haltList duplicateWordTM inp) := by
  change some (stepAux (duplicateWordTM.m (some true)) v (dupStacks inp [] [])) = _
  simp [duplicateWordTM, stepAux, dup_update_right]
  congr 2
  funext k
  cases k with
  | none => rfl
  | some b => cases b <;> rfl

noncomputable def dupFirstLoop (inp left right : List Bool) (v : Option Bool) :
    EvalsToInTime duplicateWordTM.step (dupRunning none inp left right v)
      (some (dupRunning (some false) [] (inp.reverse ++ left) (inp.reverse ++ right) none))
      (inp.length+1) := by
  induction inp generalizing left right v with
  | nil =>
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    rw [Function.iterate_one]
    exact dup_first_nil left right v
  | cons b inp ih =>
    have h1 : EvalsToInTime duplicateWordTM.step (dupRunning none (b::inp) left right v)
        (some (dupRunning none inp (b::left) (b::right) (some b))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact dup_first_cons b inp left right v
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (ih (b::left) (b::right) (some b))

noncomputable def dupSecondLoop (inp left right : List Bool) (v : Option Bool) :
    EvalsToInTime duplicateWordTM.step (dupRunning (some false) inp left right v)
      (some (dupRunning (some true) (left.reverse ++ inp) [] right none))
      (left.length+1) := by
  induction left generalizing inp v with
  | nil =>
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    rw [Function.iterate_one]
    exact dup_second_nil inp right v
  | cons b left ih =>
    have h1 : EvalsToInTime duplicateWordTM.step (dupRunning (some false) inp (b::left) right v)
        (some (dupRunning (some false) (b::inp) left right (some b))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact dup_second_cons b inp left right v
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (ih (b::inp) (some b))

noncomputable def dupThirdLoop (inp right : List Bool) (v : Option Bool) :
    EvalsToInTime duplicateWordTM.step (dupRunning (some true) inp [] right v)
      (some (haltList duplicateWordTM (right.reverse ++ inp))) (right.length+1) := by
  induction right generalizing inp v with
  | nil =>
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    rw [Function.iterate_one]
    exact dup_third_nil inp v
  | cons b right ih =>
    have h1 : EvalsToInTime duplicateWordTM.step (dupRunning (some true) inp [] (b::right) v)
        (some (dupRunning (some true) (b::inp) [] right (some b))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact dup_third_cons b inp right v
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (ih (b::inp) (some b))

noncomputable def duplicateWordOutputs (inp : List Bool) :
    TM2OutputsInTime duplicateWordTM inp (some (inp ++ inp)) (3*inp.length+3) := by
  change EvalsToInTime duplicateWordTM.step (initList duplicateWordTM inp)
    (some (haltList duplicateWordTM (inp++inp))) (3*inp.length+3)
  have heq : initList duplicateWordTM inp = dupRunning none inp [] [] none := by
    change (⟨some none, none, _⟩ : DupCfg) = _
    congr 2
    funext k
    cases k with
    | none => rfl
    | some b => cases b <;> rfl
  rw [heq]
  have h1 := dupFirstLoop inp [] [] none
  simp only [List.append_nil] at h1
  have h2 := dupSecondLoop [] inp.reverse inp.reverse none
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h2
  have h3 := dupThirdLoop inp inp.reverse none
  simp only [List.reverse_reverse, List.length_reverse] at h3
  have ht := EvalsToInTime.trans _ _ _ _ _ _ (EvalsToInTime.trans _ _ _ _ _ _ h1 h2) h3
  convert ht using 1
  omega

noncomputable def duplicateWord_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w)
      (fun w => w ++ w) where
  tm := duplicateWordTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 3 * Polynomial.X + 3
  outputsFun w := by
    change TM2OutputsInTime duplicateWordTM (List.map id w)
      (some (List.map id (w++w))) ((3 * Polynomial.X+3 : Polynomial ℕ).eval w.length)
    rw [List.map_id,List.map_id]
    simpa using duplicateWordOutputs w

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing StateTransition

/-- Five states: marker following a canonical last digit (0), marker after
a zero last digit (1), digit (2), terminator read (3), irrecoverable error (4). -/
def frameDigitStep (s : Fin 5) (b : Bool) : Fin 5 :=
  if s = 0 then if b then 2 else 3
  else if s = 1 then if b then 2 else 4
  else if s = 2 then if b then 0 else 1
  else 4

def framedDigitsOK (w : List Bool) : Bool :=
  decide (w.foldl frameDigitStep 0 = 3)

/-- Native finite-control TM2 recognizer. Every nonterminal round consumes one
input bit, and a final empty pop outputs the Boolean acceptance flag. -/
abbrev framedDigitsTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  m s := .pop false (fun _ o => o)
    (.branch Option.isSome
      (.goto fun v => frameDigitStep s (v.getD false))
      (.push true (fun _ => decide (s = 3)) .halt))

def framedDigitsRunning (s : Fin 5) (inp : List Bool) (v : Option Bool) :
    framedDigitsTM.Cfg :=
  ⟨some s, v, fun k => if k then [] else inp⟩

theorem framedDigits_init (inp : List Bool) :
    initList framedDigitsTM inp = framedDigitsRunning 0 inp none := by
  unfold initList framedDigitsRunning
  congr 1
  funext k
  cases k <;> rfl

theorem framedDigits_cons_step (s : Fin 5) (b : Bool) (inp : List Bool) (v : Option Bool) :
    framedDigitsTM.step (framedDigitsRunning s (b::inp) v) =
      some (framedDigitsRunning (frameDigitStep s b) inp (some b)) := by
  have hs : Function.update (fun k : Bool => if k then [] else b::inp)
      false inp = fun k => if k then [] else inp := by
    funext k
    cases k <;> simp [Function.update]
  simp only [framedDigitsRunning,framedDigitsTM,FinTM2.step,Turing.TM2.step,
    Turing.TM2.stepAux,Bool.false_eq_true,ite_false,List.head?_cons,List.tail_cons,
    Option.isSome_some,Bool.cond_true,Option.getD_some,hs]
  rfl

theorem framedDigits_nil_step (s : Fin 5) (v : Option Bool) :
    framedDigitsTM.step (framedDigitsRunning s [] v) =
      some (haltList framedDigitsTM [decide (s=3)]) := by
  have hs : Function.update (fun k : Bool => if k then [] else ([] : List Bool))
      false [] = fun k => if k then [] else [] := by
    funext k
    cases k <;> simp [Function.update]
  simp only [framedDigitsRunning,framedDigitsTM,FinTM2.step,Turing.TM2.step,
    Turing.TM2.stepAux,Bool.false_eq_true,ite_false,List.head?_nil,List.tail_nil,
    Option.isSome_none,Bool.cond_false,hs]
  congr 2
  funext k
  cases k <;> simp [Function.update]

noncomputable def framedDigitsLoop (s : Fin 5) (inp : List Bool) (v : Option Bool) :
    EvalsToInTime framedDigitsTM.step (framedDigitsRunning s inp v)
      (some (haltList framedDigitsTM [decide (inp.foldl frameDigitStep s = 3)]))
      (inp.length+1) := by
  induction inp generalizing s v with
  | nil =>
    refine ⟨⟨1,?_⟩,le_rfl⟩
    rw [Function.iterate_one]
    exact framedDigits_nil_step s v
  | cons b inp ih =>
    have h1 : EvalsToInTime framedDigitsTM.step (framedDigitsRunning s (b::inp) v)
        (some (framedDigitsRunning (frameDigitStep s b) inp (some b))) 1 := by
      refine ⟨⟨1,?_⟩,le_rfl⟩
      rw [Function.iterate_one]
      exact framedDigits_cons_step s b inp v
    exact EvalsToInTime.trans _ _ _ _ _ _ h1 (ih (frameDigitStep s b) (some b))

noncomputable def framedDigitsOK_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun b : Bool => [b]) framedDigitsOK where
  tm := framedDigitsTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun w := by
    change TM2OutputsInTime framedDigitsTM (List.map id w)
      (some (List.map id [framedDigitsOK w])) ((Polynomial.X+1 : Polynomial ℕ).eval w.length)
    rw [List.map_id,List.map_id]
    simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,TM2OutputsInTime,framedDigitsOK,framedDigits_init]
    exact framedDigitsLoop 0 w none

theorem framedDigitsOK_native_time : framedDigitsOK_native.time = Polynomial.X+1 := rfl

/-- Exact recursive language checked by the finite state machine. The good
flag records whether the most significant digit encountered so far was 1
(or the empty digit list). -/
def scanFramedDigits (good : Bool) : List Bool → Bool
  | [false] => good
  | true::b::rest => scanFramedDigits b rest
  | _ => false

def frameMarker (good : Bool) : Fin 5 := if good then 0 else 1

theorem frameDigitStep_bad (b : Bool) : frameDigitStep 4 b = 4 := by cases b <;> decide

theorem frameDigitFold_bad (w : List Bool) : w.foldl frameDigitStep 4 = 4 := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa only [List.foldl_cons,frameDigitStep_bad] using ih

theorem frameDigitStep_done (b : Bool) : frameDigitStep 3 b = 4 := by cases b <;> decide

theorem frameDigitFold_done_nonempty (b : Bool) (w : List Bool) :
    (b::w).foldl frameDigitStep 3 = 4 := by
  simp only [List.foldl_cons,frameDigitStep_done,frameDigitFold_bad]

theorem frameDigitStep_pair (good b : Bool) :
    frameDigitStep (frameDigitStep (frameMarker good) true) b = frameMarker b := by
  cases good <;> cases b <;> decide

theorem frameDigitStep_terminator (good : Bool) :
    frameDigitStep (frameMarker good) false = if good then 3 else 4 := by
  cases good <;> decide

theorem frameDigitStep_open (good : Bool) : frameDigitStep (frameMarker good) true = 2 := by
  cases good <;> decide

theorem framedDigits_fold_scan (w : List Bool) (good : Bool) :
    decide (w.foldl frameDigitStep (frameMarker good) = 3) = scanFramedDigits good w := by
  cases w with
  | nil => cases good <;> decide
  | cons a rest =>
    cases a with
    | false =>
      cases rest with
      | nil => cases good <;> decide
      | cons b bs =>
        cases good <;>
          simp [scanFramedDigits,List.foldl_cons,frameDigitStep_terminator,
            frameDigitStep_done,frameDigitStep_bad,frameDigitFold_bad]
    | true =>
      cases rest with
      | nil => cases good <;> decide
      | cons b bs =>
        simp only [List.foldl_cons,frameDigitStep_pair,scanFramedDigits]
        exact framedDigits_fold_scan bs b
termination_by w.length

def digitsEndOK (good : Bool) : List Bool → Bool
  | [] => good
  | b::bs => digitsEndOK b bs

theorem scanFramedDigits_encoding (bs : List Bool) (good : Bool) :
    scanFramedDigits good (encodeBitDigits bs) = digitsEndOK good bs := by
  induction bs generalizing good with
  | nil => rfl
  | cons b bs ih => exact ih b

theorem scanFramedDigits_sound (w : List Bool) (good : Bool)
    (h : scanFramedDigits good w = true) :
    ∃ ds : List Bool, w = encodeBitDigits ds ∧ digitsEndOK good ds = true := by
  cases w with
  | nil => simp [scanFramedDigits] at h
  | cons a rest =>
    cases a with
    | false =>
      cases rest with
      | nil => exact ⟨[],rfl,h⟩
      | cons b bs => simp [scanFramedDigits] at h
    | true =>
      cases rest with
      | nil => simp [scanFramedDigits] at h
      | cons b bs =>
        obtain ⟨ds,he,hd⟩ := scanFramedDigits_sound bs b (by simpa [scanFramedDigits] using h)
        exact ⟨b::ds,by simp [encodeBitDigits,he],hd⟩
termination_by w.length

theorem canonical_digits_decode (bs : List Bool) (h : digitsEndOK true bs = true) :
    (decodeNatDigits bs).bits = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil =>
      have hb : b = true := h
      subst b
      rfl
    | cons c cs =>
      have hc : digitsEndOK true (c::cs) = true := h
      have he := ih hc
      have hn : decodeNatDigits (c::cs) ≠ 0 := by
        intro hz
        rw [hz] at he
        simp at he
      rw [decodeNatDigits, Nat.bits_append_bit _ _ (fun hz => (hn hz).elim),he]

theorem bits_are_canonical (n : ℕ) : digitsEndOK true n.bits = true := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    change digitsEndOK b n.bits = true
    by_cases hn : n=0
    · subst n
      have hb := h rfl
      subst b
      rfl
    · cases he : n.bits with
      | nil =>
        have hz := natBits_injective (show n.bits = (0:ℕ).bits from he)
        exact (hn hz).elim
      | cons c cs =>
        rw [he] at ih
        exact ih

/-- Full raw-word correctness, including canonicality and exclusion of every
trailing bit. This is a recognizer for the actual frozen natural-number code. -/
theorem framedDigitsOK_iff (w : List Bool) :
    framedDigitsOK w = true ↔ ∃ n : ℕ, w = encodeNatBinary n := by
  have H := framedDigits_fold_scan w true
  change framedDigitsOK w = scanFramedDigits true w at H
  rw [H]
  constructor
  · intro h
    obtain ⟨ds,he,hd⟩ := scanFramedDigits_sound w true h
    refine ⟨decodeNatDigits ds,?_⟩
    simpa [encodeNatBinary,canonical_digits_decode ds hd] using he
  · rintro ⟨n,rfl⟩
    rw [encodeNatBinary,scanFramedDigits_encoding]
    exact bits_are_canonical n

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing Turing.TM2 StateTransition

def rawPairCompare : List Bool → List Bool → Bool → Bool
  | false::rest, s, a => a && rest.isEmpty && s.isEmpty
  | true::b::rest, c::s, a => rawPairCompare rest s (a && (b==c))
  | true::_::rest, [], _ => rawPairCompare rest [] false
  | _, _, _ => false

def rawPairLoad : List Bool → List Bool → Bool
  | false::rest, s => rawPairCompare rest s true
  | true::b::rest, s => rawPairLoad rest (b::s)
  | _, _ => false

def rawPairEqual (w : List Bool) : Bool := rawPairLoad w []

theorem rawPairCompare_spec (w s : List Bool) (a : Bool) :
    rawPairCompare w s a =
      match decodeBitDigits w with
      | some (v,[]) => a && (v==s)
      | _ => false := by
  match w with
  | [] => rfl
  | false::rest =>
    cases rest <;> cases s <;> cases a <;> rfl
  | [true] => rfl
  | true::b::rest =>
    have ih := rawPairCompare_spec rest
    cases s with
    | nil =>
      rw [rawPairCompare, ih [] false]
      cases hr : decodeBitDigits rest with
      | none => simp [decodeBitDigits,hr]
      | some p =>
        rcases p with ⟨v, tail⟩
        cases tail <;> simp [decodeBitDigits,hr]
    | cons c s =>
      rw [rawPairCompare, ih s (a && (b==c))]
      cases hr : decodeBitDigits rest with
      | none => simp [decodeBitDigits,hr]
      | some p =>
        rcases p with ⟨v, tail⟩
        cases tail with
        | nil =>
          simp only [decodeBitDigits,hr, pure, Pure.pure]
          change ((a && (b==c)) && (v==s)) = (a && ((b==c) && (v==s)))
          rw [Bool.and_assoc]
        | cons t ts => simp [decodeBitDigits,hr]
termination_by w.length

theorem rawPairLoad_spec (w s : List Bool) :
    rawPairLoad w s =
      match decodeBitDigits w with
      | some (v,tail) => rawPairCompare tail (v.reverse ++ s) true
      | _ => false := by
  match w with
  | [] => rfl
  | false::rest => rfl
  | [true] => rfl
  | true::b::rest =>
    rw [rawPairLoad, rawPairLoad_spec rest (b::s)]
    cases hr : decodeBitDigits rest with
    | none => simp [decodeBitDigits,hr]
    | some p =>
      rcases p with ⟨v,tail⟩
      simp [decodeBitDigits,hr,List.reverse_cons,List.append_assoc]
termination_by w.length

theorem rawPairEqual_spec (w : List Bool) :
    rawPairEqual w =
      match decodeBitDigits w with
      | some (v,tail) =>
        match decodeBitDigits tail with
        | some (u,[]) => (u==v.reverse)
        | _ => false
      | _ => false := by
  unfold rawPairEqual
  rw [rawPairLoad_spec]
  cases h : decodeBitDigits w
  · rfl
  · rename_i p
    rcases p with ⟨v,tail⟩
    simp only [List.append_nil,rawPairCompare_spec,Bool.true_and]

theorem rawPairEqual_iff (w : List Bool) :
    rawPairEqual w = true ↔ ∃ x, w = encodeBitDigits x ++ encodeBitDigits x.reverse := by
  rw [rawPairEqual_spec]
  constructor
  · intro h
    cases h1 : decodeBitDigits w with
    | none => simp [h1] at h
    | some a =>
      rcases a with ⟨x,tail⟩
      cases h2 : decodeBitDigits tail with
      | none => simp [h1,h2] at h
      | some a =>
        rcases a with ⟨y,rest⟩
        cases rest with
        | cons b bs => simp [h1,h2] at h
        | nil =>
          have he : y = x.reverse := by simpa [h1,h2] using h
          refine ⟨x,?_⟩
          rw [decodeBitDigits_sound w x tail h1, decodeBitDigits_sound tail y [] h2, he,
            List.append_nil]
  · rintro ⟨x,rfl⟩
    rw [decodeBitDigits_roundtrip]
    change (match decodeBitDigits (encodeBitDigits x.reverse) with | some (u,[]) => u==x.reverse | _ => false) = true
    rw [←List.append_nil (encodeBitDigits x.reverse), decodeBitDigits_roundtrip]
    simp

abbrev RawPairLabel := Option (Option Bool)
abbrev RawPairCfg := TM2.Cfg (fun _ : Bool => Bool) RawPairLabel (Bool × Option Bool)
abbrev RawPairStmt := TM2.Stmt (fun _ : Bool => Bool) RawPairLabel (Bool × Option Bool)

def rawFail : RawPairStmt := .load (fun _ => (false,none)) (.goto fun _ => some (some false))

/-- Total raw-byte validator. Labels load/compare/purge/clear; malformed
frames reject, and all input and scratch residue is erased before halt. -/
abbrev rawPairTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := false
  Γ _ := Bool
  Λ := RawPairLabel
  main := none
  σ := Bool × Option Bool
  initialState := (true,none)
  m
    | none => .pop false (fun v o => (v.1,o))
        (.branch (fun v => v.2 == some true)
          (.pop false (fun v o => (v.1,o))
            (.branch (fun v => v.2.isSome)
              (.push true (fun v => v.2.getD false) (.goto fun _ => none)) rawFail))
          (.branch (fun v => v.2 == some false) (.goto fun _ => some none) rawFail))
    | some none => .pop false (fun v o => (v.1,o))
        (.branch (fun v => v.2 == some true)
          (.pop false (fun v o => (v.1,o))
            (.branch (fun v => v.2.isSome)
              (.pop true (fun v o => (v.1 && (v.2 == o),o)) (.goto fun _ => some none))
              rawFail))
          (.branch (fun v => v.2 == some false)
            (.peek false (fun v o => (v.1 && o.isNone,o)) (.goto fun _ => some (some false)))
            rawFail))
    | some (some false) => .pop false (fun v o => (v.1,o))
        (.branch (fun v => v.2.isSome) (.goto fun _ => some (some false)) (.goto fun _ => some (some true)))
    | some (some true) => .pop true (fun v o => (v.1,o))
        (.branch (fun v => v.2.isSome)
          (.load (fun _ => (false,none)) (.goto fun _ => some (some true)))
          (.push false Prod.fst (.load (fun _ => (true,none)) .halt)))

def rawRun (l : RawPairLabel) (inp scratch : List Bool) (a : Bool) (v : Option Bool) :
    RawPairCfg := ⟨some l,(a,v),fun k => if k then scratch else inp⟩

theorem rawUpdateFalse (inp scratch inp' : List Bool) :
    Function.update (fun k : Bool => if k then scratch else inp) false inp' =
      (fun k : Bool => if k then scratch else inp') := by
  funext k
  cases k <;> simp [Function.update]

theorem rawUpdateTrue (inp scratch scratch' : List Bool) :
    Function.update (fun k : Bool => if k then scratch else inp) true scratch' =
      (fun k : Bool => if k then scratch' else inp) := by
  funext k
  cases k <;> simp [Function.update]

theorem rawPair_purge_cons (b : Bool) (inp scratch : List Bool) (a : Bool) (v : Option Bool) :
    rawPairTM.step (rawRun (some (some false)) (b::inp) scratch a v) =
      some (rawRun (some (some false)) inp scratch a (some b)) := by
  change some (stepAux (rawPairTM.m (some (some false))) (a,v)
    (fun k => if k then scratch else b::inp)) = _
  simp [rawPairTM,stepAux,rawUpdateFalse]
  rfl

theorem rawPair_purge_nil (scratch : List Bool) (a : Bool) (v : Option Bool) :
    rawPairTM.step (rawRun (some (some false)) [] scratch a v) =
      some (rawRun (some (some true)) [] scratch a none) := by
  change some (stepAux (rawPairTM.m (some (some false))) (a,v)
    (fun k => if k then scratch else [])) = _
  simp [rawPairTM,stepAux,rawUpdateFalse]
  rfl

theorem rawPair_clear_cons (b : Bool) (scratch : List Bool) (a : Bool) (v : Option Bool) :
    rawPairTM.step (rawRun (some (some true)) [] (b::scratch) a v) =
      some (rawRun (some (some true)) [] scratch false none) := by
  change some (stepAux (rawPairTM.m (some (some true))) (a,v)
    (fun k => if k then b::scratch else [])) = _
  simp [rawPairTM,stepAux,rawUpdateTrue]
  rfl

theorem rawPair_clear_nil (a : Bool) (v : Option Bool) :
    rawPairTM.step (rawRun (some (some true)) [] [] a v) = some (haltList rawPairTM [a]) := by
  change some (stepAux (rawPairTM.m (some (some true))) (a,v)
    (fun k : Bool => if k then [] else [])) = _
  simp [rawPairTM,stepAux]
  congr 2
  funext k
  cases k <;> rfl

theorem rawPair_load_cons (b : Bool) (inp s : List Bool) (v : Option Bool) :
    rawPairTM.step (rawRun none (true::b::inp) s true v) =
      some (rawRun none inp (b::s) true (some b)) := by
  change some (stepAux (rawPairTM.m none) (true,v)
    (fun k => if k then s else true::b::inp)) = _
  simp [rawPairTM,stepAux,rawUpdateTrue,rawUpdateFalse]
  rfl

theorem rawPair_load_delim (inp s : List Bool) (v : Option Bool) :
    rawPairTM.step (rawRun none (false::inp) s true v) =
      some (rawRun (some none) inp s true (some false)) := by
  change some (stepAux (rawPairTM.m none) (true,v)
    (fun k => if k then s else false::inp)) = _
  simp [rawPairTM,stepAux,rawUpdateFalse]
  rfl

theorem rawPair_load_bad (inp s : List Bool) (v : Option Bool)
    (h : inp=[] ∨ inp=[true]) :
    rawPairTM.step (rawRun none inp s true v) =
      some (rawRun (some (some false)) [] s false none) := by
  rcases h with rfl|rfl <;>
    change some (stepAux (rawPairTM.m none) (true,v)
      (fun k => if k then s else _)) = _ <;>
    simp [rawPairTM,stepAux,rawFail,rawUpdateFalse] <;> rfl

theorem rawPair_compare_cons (b c : Bool) (inp s : List Bool) (a : Bool) (v : Option Bool) :
    rawPairTM.step (rawRun (some none) (true::b::inp) (c::s) a v) =
      some (rawRun (some none) inp s (a && (b==c)) (some c)) := by
  change some (stepAux (rawPairTM.m (some none)) (a,v)
    (fun k => if k then c::s else true::b::inp)) = _
  simp [rawPairTM,stepAux,rawUpdateTrue,rawUpdateFalse]
  rfl

theorem rawPair_compare_empty (b : Bool) (inp : List Bool) (a : Bool) (v : Option Bool) :
    rawPairTM.step (rawRun (some none) (true::b::inp) [] a v) =
      some (rawRun (some none) inp [] false none) := by
  change some (stepAux (rawPairTM.m (some none)) (a,v)
    (fun k => if k then [] else true::b::inp)) = _
  simp [rawPairTM,stepAux,rawUpdateTrue,rawUpdateFalse]
  rfl

theorem rawPair_compare_delim (inp s : List Bool) (a : Bool) (v : Option Bool) :
    rawPairTM.step (rawRun (some none) (false::inp) s a v) =
      some (rawRun (some (some false)) inp s (a && inp.isEmpty) inp.head?) := by
  change some (stepAux (rawPairTM.m (some none)) (a,v)
    (fun k => if k then s else false::inp)) = _
  cases inp <;> simp [rawPairTM,stepAux,rawUpdateFalse] <;> rfl

theorem rawPair_compare_bad (inp s : List Bool) (a : Bool) (v : Option Bool)
    (h : inp=[] ∨ inp=[true]) :
    rawPairTM.step (rawRun (some none) inp s a v) =
      some (rawRun (some (some false)) [] s false none) := by
  rcases h with rfl|rfl <;>
    change some (stepAux (rawPairTM.m (some none)) (a,v)
      (fun k => if k then s else _)) = _ <;>
    simp [rawPairTM,stepAux,rawFail,rawUpdateFalse] <;> rfl

noncomputable def rawClearLoop (s : List Bool) (a : Bool) (v : Option Bool) :
    EvalsToInTime rawPairTM.step (rawRun (some (some true)) [] s a v)
      (some (haltList rawPairTM [a && s.isEmpty])) (s.length+1) := by
  induction s generalizing a v with
  | nil =>
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    rw [Function.iterate_one, List.isEmpty_nil, Bool.and_true]
    exact rawPair_clear_nil a v
  | cons b s ih =>
    have h1 : EvalsToInTime rawPairTM.step (rawRun (some (some true)) [] (b::s) a v)
        (some (rawRun (some (some true)) [] s false none)) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact rawPair_clear_cons b s a v
    simpa only [Bool.false_and, List.isEmpty_cons, Bool.and_false, List.length_cons,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (ih false none)

noncomputable def rawPurgeLoop (inp s : List Bool) (a : Bool) (v : Option Bool) :
    EvalsToInTime rawPairTM.step (rawRun (some (some false)) inp s a v)
      (some (haltList rawPairTM [a && s.isEmpty])) (inp.length+s.length+2) := by
  induction inp generalizing v with
  | nil =>
    have h1 : EvalsToInTime rawPairTM.step (rawRun (some (some false)) [] s a v)
        (some (rawRun (some (some true)) [] s a none)) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact rawPair_purge_nil s a v
    simpa only [List.length_nil, Nat.zero_add, Nat.add_assoc] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (rawClearLoop s a none)
  | cons b inp ih =>
    have h1 : EvalsToInTime rawPairTM.step (rawRun (some (some false)) (b::inp) s a v)
        (some (rawRun (some (some false)) inp s a (some b))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact rawPair_purge_cons b inp s a v
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (ih (some b))

/-- Runtime for one compare phase: each pair consumes two input symbols,
and eventually a purge/clear pass consumes all unmatched symbols. -/
noncomputable def rawCompareLoop (inp s : List Bool) (a : Bool) (v : Option Bool) :
    EvalsToInTime rawPairTM.step (rawRun (some none) inp s a v)
      (some (haltList rawPairTM [rawPairCompare inp s a])) (inp.length+s.length+3) := by
  match inp with
  | [] =>
    have h1 : EvalsToInTime rawPairTM.step (rawRun (some none) [] s a v)
        (some (rawRun (some (some false)) [] s false none)) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact rawPair_compare_bad [] s a v (Or.inl rfl)
    simpa only [rawPairCompare, Bool.false_and, Nat.add_assoc] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (rawPurgeLoop [] s false none)
  | [true] =>
    have h1 : EvalsToInTime rawPairTM.step (rawRun (some none) [true] s a v)
        (some (rawRun (some (some false)) [] s false none)) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact rawPair_compare_bad [true] s a v (Or.inr rfl)
    have h := EvalsToInTime.trans _ _ _ _ _ _ h1 (rawPurgeLoop [] s false none)
    refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
    simp
  | false::rest =>
    have h1 : EvalsToInTime rawPairTM.step (rawRun (some none) (false::rest) s a v)
        (some (rawRun (some (some false)) rest s (a && rest.isEmpty) rest.head?)) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact rawPair_compare_delim rest s a v
    have h := EvalsToInTime.trans _ _ _ _ _ _ h1 (rawPurgeLoop rest s (a && rest.isEmpty) rest.head?)
    refine ⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩
    simp only [List.length_cons]
    omega
  | true::b::rest =>
    cases s with
    | nil =>
      have h1 : EvalsToInTime rawPairTM.step (rawRun (some none) (true::b::rest) [] a v)
          (some (rawRun (some none) rest [] false none)) 1 := by
        refine ⟨⟨1, ?_⟩, le_rfl⟩
        rw [Function.iterate_one]
        exact rawPair_compare_empty b rest a v
      have h := EvalsToInTime.trans _ _ _ _ _ _ h1 (rawCompareLoop rest [] false none)
      refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
      simp only [List.length_cons,List.length_nil]
      omega
    | cons c s =>
      have h1 : EvalsToInTime rawPairTM.step (rawRun (some none) (true::b::rest) (c::s) a v)
          (some (rawRun (some none) rest s (a && (b==c)) (some c))) 1 := by
        refine ⟨⟨1, ?_⟩, le_rfl⟩
        rw [Function.iterate_one]
        exact rawPair_compare_cons b c rest s a v
      have h := EvalsToInTime.trans _ _ _ _ _ _ h1 (rawCompareLoop rest s (a && (b==c)) (some c))
      refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
      simp only [List.length_cons]
      omega
termination_by inp.length

noncomputable def rawLoadLoop (inp s : List Bool) (v : Option Bool) :
    EvalsToInTime rawPairTM.step (rawRun none inp s true v)
      (some (haltList rawPairTM [rawPairLoad inp s])) (inp.length+s.length+3) := by
  match inp with
  | [] =>
    have h1 : EvalsToInTime rawPairTM.step (rawRun none [] s true v)
        (some (rawRun (some (some false)) [] s false none)) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact rawPair_load_bad [] s v (Or.inl rfl)
    simpa only [rawPairLoad,Bool.false_and,Nat.add_assoc] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (rawPurgeLoop [] s false none)
  | [true] =>
    have h1 : EvalsToInTime rawPairTM.step (rawRun none [true] s true v)
        (some (rawRun (some (some false)) [] s false none)) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact rawPair_load_bad [true] s v (Or.inr rfl)
    have h := EvalsToInTime.trans _ _ _ _ _ _ h1 (rawPurgeLoop [] s false none)
    refine ⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩
    simp
  | false::rest =>
    have h1 : EvalsToInTime rawPairTM.step (rawRun none (false::rest) s true v)
        (some (rawRun (some none) rest s true (some false))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact rawPair_load_delim rest s v
    simpa only [rawPairLoad,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (rawCompareLoop rest s true (some false))
  | true::b::rest =>
    have h1 : EvalsToInTime rawPairTM.step (rawRun none (true::b::rest) s true v)
        (some (rawRun none rest (b::s) true (some b))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact rawPair_load_cons b rest s v
    simpa only [rawPairLoad,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      EvalsToInTime.trans _ _ _ _ _ _ h1 (rawLoadLoop rest (b::s) (some b))
termination_by inp.length

noncomputable def rawPairOutputs (w : List Bool) :
    TM2OutputsInTime rawPairTM w (some [rawPairEqual w]) (w.length+3) := by
  change EvalsToInTime rawPairTM.step (initList rawPairTM w)
    (some (haltList rawPairTM [rawPairEqual w])) _
  have hinit : initList rawPairTM w = rawRun none w [] true none := by
    change (⟨some none,(true,none),_⟩ : RawPairCfg) = _
    congr 2
    funext k
    cases k <;> rfl
  rw [hinit]
  simpa only [rawPairEqual,List.length_nil,Nat.add_zero] using rawLoadLoop w [] none

noncomputable def rawPairEqual_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun b : Bool => [b]) rawPairEqual where
  tm := rawPairTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 3
  outputsFun w := by
    change TM2OutputsInTime rawPairTM (List.map id w)
      (some (List.map id [rawPairEqual w])) ((Polynomial.X+3 : Polynomial ℕ).eval w.length)
    rw [List.map_id,List.map_id]
    simpa using rawPairOutputs w

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing StateTransition

/-- False is a leaf; true is a binary node. The pending-slot count starts at one. -/
def prefixShapeFrom (n : ℕ) : List Bool → Bool
  | [] => n == 0
  | b :: xs => match n with
    | 0 => false
    | k+1 => prefixShapeFrom (if b then k+2 else k) xs

def prefixShapeOK (xs : List Bool) : Bool := prefixShapeFrom 1 xs

def formulaShape : Formula → List Bool
  | .bot | .var _ => [false]
  | .imp p q => true :: (formulaShape p ++ formulaShape q)

/-- Consuming a formula shape fills one pending slot while leaving later slots intact. -/
theorem prefixShapeFrom_formula_append (p : Formula) (n : ℕ) (xs : List Bool) :
    prefixShapeFrom (n+1) (formulaShape p ++ xs) = prefixShapeFrom n xs := by
  induction p generalizing n xs with
  | bot => rfl
  | var i => rfl
  | imp p q hp hq =>
    simp only [formulaShape, List.cons_append, prefixShapeFrom, ite_true]
    rw [List.append_assoc, hp (n+1), hq n]

theorem prefixShapeOK_formula (p : Formula) : prefixShapeOK (formulaShape p) = true := by
  have h := prefixShapeFrom_formula_append p 0 []
  simpa [prefixShapeOK, prefixShapeFrom] using h

/-- Every accepted token list is a forest of exactly the pending number of formulas.
Bottom is enough as a leaf because the token grammar forgets variable identifiers. -/
theorem prefixShapeFrom_complete (n : ℕ) (xs : List Bool)
    (h : prefixShapeFrom n xs = true) :
    ∃ ps : List Formula, ps.length = n ∧ (ps.map formulaShape).flatten = xs := by
  induction xs generalizing n with
  | nil =>
    have hn : n = 0 := by simpa [prefixShapeFrom] using h
    exact ⟨[], by simp [hn], rfl⟩
  | cons b xs ih =>
    cases n with
    | zero => simp [prefixShapeFrom] at h
    | succ k =>
      cases b with
      | false =>
        have h' : prefixShapeFrom k xs = true := h
        obtain ⟨ps, hlen, hflat⟩ := ih k h'
        exact ⟨Formula.bot :: ps, by simp [hlen], by simp [formulaShape,hflat]⟩
      | true =>
        have h' : prefixShapeFrom (k+2) xs = true := h
        obtain ⟨ps, hlen, hflat⟩ := ih (k+2) h'
        cases ps with
        | nil => simp at hlen
        | cons p ps =>
          cases ps with
          | nil => simp at hlen
          | cons q qs =>
            refine ⟨p.imp q :: qs, ?_, ?_⟩
            · simp only [List.length_cons] at hlen ⊢; omega
            · simp only [List.map_cons, List.flatten_cons, formulaShape, List.cons_append,
                List.append_assoc] at hflat ⊢
              rw [hflat]

theorem prefixShapeOK_iff (xs : List Bool) : prefixShapeOK xs = true ↔
    ∃ p : Formula, formulaShape p = xs := by
  constructor
  · intro h
    obtain ⟨ps,hlen,hflat⟩ := prefixShapeFrom_complete 1 xs h
    cases ps with
    | nil => simp at hlen
    | cons p ps =>
      have hnil : ps=[] := by simpa using hlen
      subst ps
      exact ⟨p, by simpa using hflat⟩
  · rintro ⟨p,rfl⟩; exact prefixShapeOK_formula p

abbrev ShapeState := Option Bool × Option Bool
abbrev ShapeStmt := TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 3) ShapeState

def shapeAccept : ShapeStmt := .push 2 (fun _ => true) (.load (fun _ => (none,none)) .halt)
def shapeReject : ShapeStmt := .push 2 (fun _ => false) (.load (fun _ => (none,none)) .halt)
def shapeGoto (l : Fin 3) : ShapeStmt := .goto (fun _ => l)
def shapeRead (s : ShapeStmt) : ShapeStmt :=
  .pop 0 (fun v x => (x,v.2)) (.pop 1 (fun v y => (v.1,y)) s)

def shapeCode (l : Fin 3) : ShapeStmt :=
  if l=0 then .push 1 (fun _ => true) (shapeGoto 1)
  else if l=1 then shapeRead
    (.branch (fun v => v.2.isNone)
      (.branch (fun v => v.1.isNone) shapeAccept (shapeGoto 2))
      (.branch (fun v => v.1.isNone) (shapeGoto 2)
        (.branch (fun v => v.1 == some true)
          (.push 1 (fun _ => true) (.push 1 (fun _ => true) (shapeGoto 1)))
          (shapeGoto 1))))
  else shapeRead (.branch (fun v => v.1.isNone && v.2.isNone) shapeReject (shapeGoto 2))

abbrev shapeTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ := fun _ => Bool
  Λ := Fin 3
  main := 0
  σ := ShapeState
  initialState := (none,none)
  m := shapeCode

def shapeStacks (xs ps ys : List Bool) (k : Fin 3) : List Bool :=
  if k=0 then xs else if k=1 then ps else ys

def shapeCfg (l : Fin 3) (v : ShapeState) (xs ps : List Bool) : shapeTM.Cfg :=
  ⟨some l,v,shapeStacks xs ps []⟩

theorem shapeStacks_zero (xs ps ys : List Bool) : shapeStacks xs ps ys 0 = xs := by simp [shapeStacks]
theorem shapeStacks_one (xs ps ys : List Bool) : shapeStacks xs ps ys 1 = ps := by simp [shapeStacks]
theorem shapeStacks_two (xs ps ys : List Bool) : shapeStacks xs ps ys 2 = ys := by simp [shapeStacks]

theorem shapeStacks_update_zero (xs ps ys a : List Bool) :
    Function.update (shapeStacks xs ps ys) 0 a = shapeStacks a ps ys := by
  funext k; fin_cases k <;> simp [Function.update, shapeStacks]
theorem shapeStacks_update_one (xs ps ys a : List Bool) :
    Function.update (shapeStacks xs ps ys) 1 a = shapeStacks xs a ys := by
  funext k; fin_cases k <;> simp [Function.update, shapeStacks]
theorem shapeStacks_update_two (xs ps ys a : List Bool) :
    Function.update (shapeStacks xs ps ys) 2 a = shapeStacks xs ps a := by
  funext k; fin_cases k <;> simp [Function.update, shapeStacks]

theorem shape_initList (xs : List Bool) : initList shapeTM xs = shapeCfg 0 (none,none) xs [] := by
  unfold initList shapeCfg
  congr 1
  funext k; fin_cases k <;> rfl

theorem shape_haltList (b : Bool) : haltList shapeTM [b] =
    (⟨none,(none,none),shapeStacks [] [] [b]⟩ : shapeTM.Cfg) := by
  unfold haltList
  congr 1
  funext k; fin_cases k <;> rfl

theorem shape_init_step (xs : List Bool) : shapeTM.step (shapeCfg 0 (none,none) xs []) =
    some (shapeCfg 1 (none,none) xs [true]) := by
  change TM2.step shapeCode _ = _
  simp [shapeCfg, shapeCode, shapeGoto, TM2.step, TM2.stepAux, shapeStacks_one,shapeStacks_update_one]; rfl

theorem shape_loop_cons (b : Bool) (xs ps : List Bool) (v : ShapeState) :
    shapeTM.step (shapeCfg 1 v (b::xs) (true::ps)) =
      some (shapeCfg 1 (some b,some true) xs (if b then true::true::ps else ps)) := by
  cases b <;>
    simp [shapeTM,FinTM2.step,shapeCfg,shapeCode,shapeRead,shapeGoto,TM2.step,TM2.stepAux,
      shapeStacks_zero,shapeStacks_one,shapeStacks_update_zero,shapeStacks_update_one] <;> rfl

theorem shape_loop_empty (v : ShapeState) : shapeTM.step (shapeCfg 1 v [] []) =
    some (haltList shapeTM [true]) := by
  rw [shape_haltList]
  simp [shapeTM,FinTM2.step,shapeCfg,shapeCode,shapeRead,shapeAccept,TM2.step,TM2.stepAux,
    shapeStacks_zero,shapeStacks_one,shapeStacks_two,shapeStacks_update_zero,shapeStacks_update_one,
    shapeStacks_update_two]; rfl

theorem shape_loop_no_pending (b : Bool) (xs : List Bool) (v : ShapeState) :
    shapeTM.step (shapeCfg 1 v (b::xs) []) = some (shapeCfg 2 (some b,none) xs []) := by
  simp [shapeTM,FinTM2.step,shapeCfg,shapeCode,shapeRead,shapeGoto,TM2.step,TM2.stepAux,
    shapeStacks_zero,shapeStacks_one,shapeStacks_update_zero,shapeStacks_update_one]; rfl

theorem shape_loop_no_input (ps : List Bool) (v : ShapeState) :
    shapeTM.step (shapeCfg 1 v [] (true::ps)) = some (shapeCfg 2 (none,some true) [] ps) := by
  simp [shapeTM,FinTM2.step,shapeCfg,shapeCode,shapeRead,shapeGoto,TM2.step,TM2.stepAux,
    shapeStacks_zero,shapeStacks_one,shapeStacks_update_zero,shapeStacks_update_one]; rfl

theorem shape_reject_empty (v : ShapeState) : shapeTM.step (shapeCfg 2 v [] []) =
    some (haltList shapeTM [false]) := by
  rw [shape_haltList]
  simp [shapeTM,FinTM2.step,shapeCfg,shapeCode,shapeRead,shapeReject,TM2.step,TM2.stepAux,
    shapeStacks_zero,shapeStacks_one,shapeStacks_two,shapeStacks_update_zero,shapeStacks_update_one,
    shapeStacks_update_two]; rfl

theorem shape_reject_nonempty (xs ps : List Bool) (v : ShapeState)
    (h : xs ≠ [] ∨ ps ≠ []) : shapeTM.step (shapeCfg 2 v xs ps) =
    some (shapeCfg 2 (xs.head?,ps.head?) xs.tail ps.tail) := by
  cases xs <;> cases ps <;>
    simp_all [shapeTM,FinTM2.step,shapeCfg,shapeCode,shapeRead,shapeGoto,TM2.step,TM2.stepAux,
      shapeStacks_zero,shapeStacks_one,shapeStacks_update_zero,shapeStacks_update_one] <;> rfl

/-- A reusable one-step native time witness. -/
def shapeOneStep {a b : shapeTM.Cfg} (h : shapeTM.step a = some b) :
    EvalsToInTime shapeTM.step a (some b) 1 :=
  ⟨⟨1, by rw [Function.iterate_one]; exact h⟩,Nat.le_refl 1⟩

def shapeTimeWeaken {a : shapeTM.Cfg} {b : Option shapeTM.Cfg} {n m : ℕ}
    (h : EvalsToInTime shapeTM.step a b n) (hm : n ≤ m) :
    EvalsToInTime shapeTM.step a b m := ⟨h.toEvalsTo,h.steps_le_m.trans hm⟩

/-- Rejection clears both private stacks, including malformed inputs. -/
noncomputable def shapeRejectOutputs (xs ps : List Bool) (v : ShapeState) :
    EvalsToInTime shapeTM.step (shapeCfg 2 v xs ps) (some (haltList shapeTM [false]))
      (xs.length+ps.length+1) := by
  by_cases h : xs=[] ∧ ps=[]
  · obtain ⟨rfl,rfl⟩ := h
    exact shapeOneStep (shape_reject_empty v)
  · have hne : xs ≠ [] ∨ ps ≠ [] := by tauto
    have hstep := shapeOneStep (shape_reject_nonempty xs ps v hne)
    have ht := shapeRejectOutputs xs.tail ps.tail (xs.head?,ps.head?)
    exact shapeTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht) (by
      cases xs <;> cases ps <;> simp_all
      omega)
termination_by xs.length+ps.length
decreasing_by
  cases xs <;> cases ps <;> simp_all
  omega

/-- All-input native loop correctness, with a linear clock including cleanup.
The pending stack is exactly n copies of true. -/
noncomputable def shapeLoopOutputs (xs : List Bool) (n : ℕ) (v : ShapeState) :
    EvalsToInTime shapeTM.step (shapeCfg 1 v xs (List.replicate n true))
      (some (haltList shapeTM [prefixShapeFrom n xs])) (3*xs.length+n+3) := by
  cases xs with
  | nil =>
    cases n with
    | zero =>
      exact shapeTimeWeaken (shapeOneStep (shape_loop_empty v)) (by decide)
    | succ n =>
      have hstep := shapeOneStep (shape_loop_no_input (List.replicate n true) v)
      have ht := shapeRejectOutputs [] (List.replicate n true) (none,some true)
      apply shapeTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
      simp [List.length_replicate]
  | cons b xs =>
    cases n with
    | zero =>
      have hstep := shapeOneStep (shape_loop_no_pending b xs v)
      have ht := shapeRejectOutputs xs [] (some b,none)
      apply shapeTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
      simp; omega
    | succ n =>
      cases b with
      | false =>
        have hstep := shapeOneStep (shape_loop_cons false xs (List.replicate n true) v)
        have ht := shapeLoopOutputs xs n (some false,some true)
        apply shapeTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
        simp; omega
      | true =>
        have hstep := shapeOneStep (shape_loop_cons true xs (List.replicate n true) v)
        have ht := shapeLoopOutputs xs (n+2) (some true,some true)
        apply shapeTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
        simp; omega

noncomputable def prefixShapeOK_native :
    TM2ComputableInPolyTime (fun xs : List Bool => xs) (fun b : Bool => [b]) prefixShapeOK where
  tm := shapeTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 3 * Polynomial.X + 5
  outputsFun xs := by
    have hstep := shapeOneStep (shape_init_step xs)
    have ht := shapeLoopOutputs xs 1 (none,none)
    have h := EvalsToInTime.trans _ _ _ _ _ _ hstep ht
    change EvalsToInTime shapeTM.step (initList shapeTM (xs.map id))
      (some (haltList shapeTM ([prefixShapeOK xs].map id))) _
    rw [List.map_id,List.map_id,shape_initList]
    apply shapeTimeWeaken h
    simp; omega

theorem prefixShapeOK_native_clock : prefixShapeOK_native.time = Polynomial.C 3 * Polynomial.X + 5 := rfl

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- Raw prefix grammar checker. None is a node boundary, some g is a framed
binary-digit marker whose current canonical-end flag is g. The natural
number counts unfinished tree slots; the native machine stores it unary. -/
def rawFormulaFrom : Option Bool → ℕ → List Bool → Bool
  | none,n,[] => n == 0
  | none,0,_::_ => false
  | none,n+1,false::false::rest => rawFormulaFrom none n rest
  | none,n+1,false::true::rest => rawFormulaFrom (some true) n rest
  | none,n+1,true::false::rest => rawFormulaFrom none (n+2) rest
  | none,_+1,_ => false
  | some g,n,false::rest => if g then rawFormulaFrom none n rest else false
  | some _,n,true::b::rest => rawFormulaFrom (some b) n rest
  | some _,_,_ => false
termination_by _ _ w => w.length

def rawFormulaOK (w : List Bool) : Bool := rawFormulaFrom none 1 w

theorem rawFormulaFrom_digits_append (ds : List Bool) (g : Bool) (n : ℕ) (xs : List Bool) :
    rawFormulaFrom (some g) n (encodeBitDigits ds ++ xs) =
      (digitsEndOK g ds && rawFormulaFrom none n xs) := by
  induction ds generalizing g with
  | nil => simp [encodeBitDigits,digitsEndOK,rawFormulaFrom]
  | cons b ds ih =>
    simpa [encodeBitDigits,digitsEndOK,rawFormulaFrom] using ih b

theorem rawFormulaFrom_digits_sound (w : List Bool) (g : Bool) (n : ℕ)
    (h : rawFormulaFrom (some g) n w = true) :
    ∃ ds xs : List Bool, w = encodeBitDigits ds ++ xs ∧
      digitsEndOK g ds = true ∧ rawFormulaFrom none n xs = true := by
  cases w with
  | nil => simp [rawFormulaFrom] at h
  | cons a rest =>
    cases a with
    | false =>
      cases g with
      | false => simp [rawFormulaFrom] at h
      | true => exact ⟨[],rest,rfl,rfl,by simpa [rawFormulaFrom] using h⟩
    | true =>
      cases rest with
      | nil => simp [rawFormulaFrom] at h
      | cons b rest =>
        obtain ⟨ds,xs,he,hd,ht⟩ := rawFormulaFrom_digits_sound rest b n
          (by simpa [rawFormulaFrom] using h)
        exact ⟨b::ds,xs,by simp [encodeBitDigits,he],hd,ht⟩
termination_by w.length

/-- A complete formula consumes exactly one pending slot, even with trailing input. -/
theorem rawFormulaFrom_formula_append (p : Formula) (n : ℕ) (xs : List Bool) :
    rawFormulaFrom none (n+1) (encodeFormula p ++ xs) = rawFormulaFrom none n xs := by
  induction p generalizing n xs with
  | bot => simp [encodeFormula,rawFormulaFrom]
  | var i =>
    simp only [encodeFormula,List.cons_append,rawFormulaFrom,encodeNatBinary]
    rw [rawFormulaFrom_digits_append, bits_are_canonical i]
    simp
  | imp p q hp hq =>
    simp only [encodeFormula,List.cons_append,rawFormulaFrom,List.append_assoc]
    rw [hp (n+1),hq]

/-- Every accepted raw word is the exact concatenation of the required number
of canonically encoded formulas. No extra, incomplete or malformed bits survive. -/
theorem rawFormulaFrom_forest_sound (w : List Bool) (n : ℕ)
    (h : rawFormulaFrom none n w = true) :
    ∃ ps : List Formula, ps.length=n ∧ (ps.map encodeFormula).flatten=w := by
  cases w with
  | nil =>
    have hn : n=0 := by simpa [rawFormulaFrom] using h
    exact ⟨[],by simp [hn],rfl⟩
  | cons a rest =>
    cases n with
    | zero => simp [rawFormulaFrom] at h
    | succ n =>
      cases rest with
      | nil => cases a <;> simp [rawFormulaFrom] at h
      | cons b rest =>
        cases a with
        | false =>
          cases b with
          | false =>
            obtain ⟨ps,hlen,he⟩ := rawFormulaFrom_forest_sound rest n
              (by simpa [rawFormulaFrom] using h)
            exact ⟨Formula.bot::ps,by simp [hlen],by simp [encodeFormula,he]⟩
          | true =>
            have hd : rawFormulaFrom (some true) n rest = true := by simpa [rawFormulaFrom] using h
            obtain ⟨ds,xs,he,hd,ht⟩ := rawFormulaFrom_digits_sound rest true n hd
            have hl := congrArg List.length he
            simp only [List.length_append] at hl
            obtain ⟨ps,hlen,hflat⟩ := rawFormulaFrom_forest_sound xs n ht
            refine ⟨Formula.var (decodeNatDigits ds)::ps,by simp [hlen],?_⟩
            simp [encodeFormula,encodeNatBinary,canonical_digits_decode ds hd,hflat,he]
        | true =>
          cases b with
          | false =>
            obtain ⟨ps,hlen,he⟩ := rawFormulaFrom_forest_sound rest (n+2)
              (by simpa [rawFormulaFrom] using h)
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
          | true => simp [rawFormulaFrom] at h
termination_by w.length
decreasing_by
  all_goals simp_all
  omega

theorem rawFormulaOK_iff (w : List Bool) :
    rawFormulaOK w = true ↔ ∃ p : Formula, w=encodeFormula p := by
  constructor
  · intro h
    obtain ⟨ps,hlen,hflat⟩ := rawFormulaFrom_forest_sound w 1 h
    cases ps with
    | nil => simp at hlen
    | cons p ps =>
      have hnil : ps=[] := by simpa using hlen
      subst ps
      exact ⟨p,by simpa using hflat.symm⟩
  · rintro ⟨p,rfl⟩
    have h := rawFormulaFrom_formula_append p 0 []
    simpa [rawFormulaOK,rawFormulaFrom] using h

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing StateTransition

abbrev RawState := Option Bool × Option Bool
abbrev RawStmt := TM2.Stmt (fun _ : Fin 3 => Bool) (Fin 5) RawState

def rawGoto (l : Fin 5) : RawStmt :=
  .load (fun _ => (none,none)) (.goto fun _ => l)

def rawAnswer (b : Bool) : RawStmt :=
  .push 2 (fun _ => b) (.load (fun _ => (none,none)) .halt)

def rawInput (s : RawStmt) : RawStmt := .pop 0 (fun v x => (x,v.2)) s
def rawSecond (s : RawStmt) : RawStmt := .pop 0 (fun v y => (v.1,y)) s
def rawPending (s : RawStmt) : RawStmt := .pop 1 (fun v y => (v.1,y)) s

def rawTagPair : RawStmt :=
  .branch (fun v => v.2.isNone) (rawGoto 4)
    (.branch (fun v => v.1 = some false)
      (.branch (fun v => v.2 = some false) (rawGoto 1) (rawGoto 2))
      (.branch (fun v => v.2 = some false)
        (.push 1 (fun _ => true) (.push 1 (fun _ => true) (rawGoto 1)))
        (rawGoto 4)))

def rawNodeCode : RawStmt :=
  rawPending (rawInput
    (.branch (fun v => v.2.isNone)
      (.branch (fun v => v.1.isNone) (rawAnswer true) (rawGoto 4))
      (.branch (fun v => v.1.isNone) (rawGoto 4) (rawSecond rawTagPair))))

def rawDigitCode (good : Bool) : RawStmt :=
  rawInput
    (.branch (fun v => v.1.isNone) (rawGoto 4)
      (.branch (fun v => v.1 = some false) (if good then rawGoto 1 else rawGoto 4)
        (rawSecond
          (.branch (fun v => v.2.isNone) (rawGoto 4)
            (.branch (fun v => v.2 = some true) (rawGoto 2) (rawGoto 3))))))

def rawRejectCode : RawStmt :=
  rawPending (rawInput
    (.branch (fun v => v.1.isNone && v.2.isNone) (rawAnswer false) (rawGoto 4)))

def rawCode (l : Fin 5) : RawStmt :=
  if l=0 then .push 1 (fun _ => true) (rawGoto 1)
  else if l=1 then rawNodeCode
  else if l=2 then rawDigitCode true
  else if l=3 then rawDigitCode false
  else rawRejectCode

/-- Genuine raw formula recognizer: one common binary input stack, one unary
pending-slot work stack, one binary result stack, five finite labels. -/
abbrev rawFormulaTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 2
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := RawState
  initialState := (none,none)
  m := rawCode

def rawStacks (xs ps ys : List Bool) (k : Fin 3) : List Bool :=
  if k=0 then xs else if k=1 then ps else ys

def rawCfg (l : Fin 5) (xs ps : List Bool) : rawFormulaTM.Cfg :=
  ⟨some l,(none,none),rawStacks xs ps []⟩

def rawModeLabel (mode : Option Bool) : Fin 5 :=
  match mode with
  | none => 1
  | some true => 2
  | some false => 3

@[simp] theorem rawStacks_zero (xs ps ys : List Bool) : rawStacks xs ps ys 0 = xs := by simp [rawStacks]
@[simp] theorem rawStacks_one (xs ps ys : List Bool) : rawStacks xs ps ys 1 = ps := by simp [rawStacks]
@[simp] theorem rawStacks_two (xs ps ys : List Bool) : rawStacks xs ps ys 2 = ys := by simp [rawStacks]

@[simp] theorem rawStacks_update_zero (xs ps ys a : List Bool) :
    Function.update (rawStacks xs ps ys) 0 a = rawStacks a ps ys := by
  funext k; fin_cases k <;> simp [Function.update,rawStacks]
@[simp] theorem rawStacks_update_one (xs ps ys a : List Bool) :
    Function.update (rawStacks xs ps ys) 1 a = rawStacks xs a ys := by
  funext k; fin_cases k <;> simp [Function.update,rawStacks]
@[simp] theorem rawStacks_update_two (xs ps ys a : List Bool) :
    Function.update (rawStacks xs ps ys) 2 a = rawStacks xs ps a := by
  funext k; fin_cases k <;> simp [Function.update,rawStacks]

theorem raw_initList (xs : List Bool) : initList rawFormulaTM xs = rawCfg 0 xs [] := by
  unfold initList rawCfg
  congr 1
  funext k; fin_cases k <;> rfl

theorem raw_haltList (b : Bool) : haltList rawFormulaTM [b] =
    (⟨none,(none,none),rawStacks [] [] [b]⟩ : rawFormulaTM.Cfg) := by
  unfold haltList
  congr 1
  funext k; fin_cases k <;> rfl

/-- All finite local transition certificates use the native step function. -/
theorem raw_init_step (xs : List Bool) :
    rawFormulaTM.step (rawCfg 0 xs []) = some (rawCfg 1 xs [true]) := by
  simp [rawFormulaTM,FinTM2.step,rawCfg,rawCode,rawGoto,TM2.step,TM2.stepAux]; rfl

theorem raw_node_empty : rawFormulaTM.step (rawCfg 1 [] []) =
    some (haltList rawFormulaTM [true]) := by
  rw [raw_haltList]
  simp [rawFormulaTM,FinTM2.step,rawCfg,rawCode,rawNodeCode,rawInput,rawPending,
    rawAnswer,TM2.step,TM2.stepAux]; rfl

theorem raw_node_no_pending (b : Bool) (xs : List Bool) :
    rawFormulaTM.step (rawCfg 1 (b::xs) []) = some (rawCfg 4 xs []) := by
  simp [rawFormulaTM,FinTM2.step,rawCfg,rawCode,rawNodeCode,rawInput,rawPending,
    rawGoto,TM2.step,TM2.stepAux]; rfl

theorem raw_node_no_input (ps : List Bool) :
    rawFormulaTM.step (rawCfg 1 [] (true::ps)) = some (rawCfg 4 [] ps) := by
  simp [rawFormulaTM,FinTM2.step,rawCfg,rawCode,rawNodeCode,rawInput,rawPending,
    rawGoto,TM2.step,TM2.stepAux]; rfl

theorem raw_node_single (a : Bool) (ps : List Bool) :
    rawFormulaTM.step (rawCfg 1 [a] (true::ps)) = some (rawCfg 4 [] ps) := by
  simp [rawFormulaTM,FinTM2.step,rawCfg,rawCode,rawNodeCode,rawInput,rawPending,
    rawSecond,rawTagPair,rawGoto,TM2.step,TM2.stepAux]; rfl

theorem raw_node_pair (a b : Bool) (xs ps : List Bool) :
    rawFormulaTM.step (rawCfg 1 (a::b::xs) (true::ps)) =
      some (if a then if b then rawCfg 4 xs ps else rawCfg 1 xs (true::true::ps)
        else if b then rawCfg 2 xs ps else rawCfg 1 xs ps) := by
  cases a <;> cases b <;>
    simp [rawFormulaTM,FinTM2.step,rawCfg,rawCode,rawNodeCode,rawInput,rawPending,
      rawSecond,rawTagPair,rawGoto,TM2.step,TM2.stepAux] <;> rfl

theorem raw_digit_empty (g : Bool) (ps : List Bool) :
    rawFormulaTM.step (rawCfg (rawModeLabel (some g)) [] ps) = some (rawCfg 4 [] ps) := by
  cases g <;>
    simp [rawFormulaTM,FinTM2.step,rawModeLabel,rawCfg,rawCode,rawDigitCode,rawInput,
      rawGoto,TM2.step,TM2.stepAux] <;> rfl

theorem raw_digit_terminator (g : Bool) (xs ps : List Bool) :
    rawFormulaTM.step (rawCfg (rawModeLabel (some g)) (false::xs) ps) =
      some (rawCfg (if g then 1 else 4) xs ps) := by
  cases g <;>
    simp [rawFormulaTM,FinTM2.step,rawModeLabel,rawCfg,rawCode,rawDigitCode,rawInput,
      rawGoto,TM2.step,TM2.stepAux] <;> rfl

theorem raw_digit_single (g : Bool) (ps : List Bool) :
    rawFormulaTM.step (rawCfg (rawModeLabel (some g)) [true] ps) = some (rawCfg 4 [] ps) := by
  cases g <;>
    simp [rawFormulaTM,FinTM2.step,rawModeLabel,rawCfg,rawCode,rawDigitCode,rawInput,
      rawSecond,rawGoto,TM2.step,TM2.stepAux] <;> rfl

theorem raw_digit_pair (g b : Bool) (xs ps : List Bool) :
    rawFormulaTM.step (rawCfg (rawModeLabel (some g)) (true::b::xs) ps) =
      some (rawCfg (rawModeLabel (some b)) xs ps) := by
  cases g <;> cases b <;>
    simp [rawFormulaTM,FinTM2.step,rawModeLabel,rawCfg,rawCode,rawDigitCode,rawInput,
      rawSecond,rawGoto,TM2.step,TM2.stepAux] <;> rfl

theorem raw_reject_empty : rawFormulaTM.step (rawCfg 4 [] []) =
    some (haltList rawFormulaTM [false]) := by
  rw [raw_haltList]
  simp [rawFormulaTM,FinTM2.step,rawCfg,rawCode,rawRejectCode,rawInput,rawPending,rawAnswer,
    TM2.step,TM2.stepAux]; rfl

theorem raw_reject_nonempty (xs ps : List Bool) (h : xs ≠ [] ∨ ps ≠ []) :
    rawFormulaTM.step (rawCfg 4 xs ps) = some (rawCfg 4 xs.tail ps.tail) := by
  cases xs <;> cases ps <;>
    simp_all [rawFormulaTM,FinTM2.step,rawCfg,rawCode,rawRejectCode,rawInput,rawPending,rawGoto,
      TM2.step,TM2.stepAux] <;> rfl

def rawOneStep {a b : rawFormulaTM.Cfg} (h : rawFormulaTM.step a = some b) :
    EvalsToInTime rawFormulaTM.step a (some b) 1 :=
  ⟨⟨1,by rw [Function.iterate_one]; exact h⟩,le_rfl⟩

def rawTimeWeaken {a : rawFormulaTM.Cfg} {b : Option rawFormulaTM.Cfg} {n m : ℕ}
    (h : EvalsToInTime rawFormulaTM.step a b n) (hm : n≤m) :
    EvalsToInTime rawFormulaTM.step a b m :=
  ⟨h.toEvalsTo,h.steps_le_m.trans hm⟩

/-- Cleanup is explicit: rejected words leave no residual input or pending stack. -/
noncomputable def rawRejectOutputs (xs ps : List Bool) :
    EvalsToInTime rawFormulaTM.step (rawCfg 4 xs ps) (some (haltList rawFormulaTM [false]))
      (xs.length+ps.length+1) := by
  by_cases h : xs=[] ∧ ps=[]
  · obtain ⟨rfl,rfl⟩ := h
    exact rawOneStep raw_reject_empty
  · have hne : xs≠[] ∨ ps≠[] := by tauto
    have hstep := rawOneStep (raw_reject_nonempty xs ps hne)
    have ht := rawRejectOutputs xs.tail ps.tail
    apply rawTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
    cases xs <;> cases ps <;> simp_all; omega
termination_by xs.length+ps.length
decreasing_by cases xs <;> cases ps <;> simp_all; omega

/-- Total native evaluation, including all rejection paths. Every parsing step
consumes a bit (usually two), so the linear budget covers even cleanup. -/
theorem rawLoopOutputs_nonempty (xs : List Bool) (mode : Option Bool) (n : ℕ) :
    Nonempty (EvalsToInTime rawFormulaTM.step (rawCfg (rawModeLabel mode) xs (List.replicate n true))
      (some (haltList rawFormulaTM [rawFormulaFrom mode n xs]))
      (4*xs.length+n+4)) := by
  refine ⟨?_⟩
  cases mode with
  | none =>
    cases xs with
    | nil =>
      cases n with
      | zero =>
        simp only [rawFormulaFrom]
        exact rawTimeWeaken (rawOneStep raw_node_empty) (by decide)
      | succ n =>
        simp only [rawFormulaFrom]
        have hstep := rawOneStep (raw_node_no_input (List.replicate n true))
        have ht := rawRejectOutputs [] (List.replicate n true)
        apply rawTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
        simp [List.length_replicate]
    | cons a rest =>
      cases n with
      | zero =>
        simp only [rawFormulaFrom]
        have hstep := rawOneStep (raw_node_no_pending a rest)
        have ht := rawRejectOutputs rest []
        apply rawTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
        simp; omega
      | succ n =>
        cases rest with
        | nil =>
          cases a <;> simp only [rawFormulaFrom] <;>
            apply rawTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _
              (rawOneStep (raw_node_single _ (List.replicate n true)))
              (rawRejectOutputs [] (List.replicate n true))) <;>
            simp [List.length_replicate] <;> omega
        | cons b rest =>
          cases a with
          | false =>
            cases b with
            | false =>
              simp only [rawFormulaFrom]
              have hstep := rawOneStep (raw_node_pair false false rest (List.replicate n true))
              have ht := Classical.choice (rawLoopOutputs_nonempty rest none n)
              apply rawTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
              simp; omega
            | true =>
              simp only [rawFormulaFrom]
              have hstep := rawOneStep (raw_node_pair false true rest (List.replicate n true))
              have ht := Classical.choice (rawLoopOutputs_nonempty rest (some true) n)
              apply rawTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
              simp; omega
          | true =>
            cases b with
            | false =>
              simp only [rawFormulaFrom]
              have hstep := rawOneStep (raw_node_pair true false rest (List.replicate n true))
              have ht := Classical.choice (rawLoopOutputs_nonempty rest none (n+2))
              apply rawTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
              simp; omega
            | true =>
              simp only [rawFormulaFrom]
              have hstep := rawOneStep (raw_node_pair true true rest (List.replicate n true))
              have ht := rawRejectOutputs rest (List.replicate n true)
              apply rawTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
              simp [List.length_replicate]; omega
  | some g =>
    cases xs with
    | nil =>
      simp only [rawFormulaFrom]
      have hstep := rawOneStep (raw_digit_empty g (List.replicate n true))
      have ht := rawRejectOutputs [] (List.replicate n true)
      apply rawTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
      simp [List.length_replicate]
    | cons a rest =>
      cases a with
      | false =>
        cases g with
        | false =>
          simp only [rawFormulaFrom]
          have hstep := rawOneStep (raw_digit_terminator false rest (List.replicate n true))
          have ht := rawRejectOutputs rest (List.replicate n true)
          apply rawTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
          simp [List.length_replicate]; omega
        | true =>
          simp only [rawFormulaFrom]
          have hstep := rawOneStep (raw_digit_terminator true rest (List.replicate n true))
          have ht := Classical.choice (rawLoopOutputs_nonempty rest none n)
          apply rawTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
          simp
      | true =>
        cases rest with
        | nil =>
          simp only [rawFormulaFrom]
          have hstep := rawOneStep (raw_digit_single g (List.replicate n true))
          have ht := rawRejectOutputs [] (List.replicate n true)
          apply rawTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
          simp [List.length_replicate]; omega
        | cons b rest =>
          simp only [rawFormulaFrom]
          have hstep := rawOneStep (raw_digit_pair g b rest (List.replicate n true))
          have ht := Classical.choice (rawLoopOutputs_nonempty rest (some b) n)
          apply rawTimeWeaken (EvalsToInTime.trans _ _ _ _ _ _ hstep ht)
          simp
termination_by xs.length

/-- Native polytime recognition of the exact frozen raw formula code. -/
noncomputable def rawFormulaOK_native :
    TM2ComputableInPolyTime (fun xs : List Bool => xs) (fun b : Bool => [b]) rawFormulaOK where
  tm := rawFormulaTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 4 * Polynomial.X + 6
  outputsFun xs := by
    have hstep := rawOneStep (raw_init_step xs)
    have ht := Classical.choice (rawLoopOutputs_nonempty xs none 1)
    have H := EvalsToInTime.trans _ _ _ _ _ _ hstep ht
    change EvalsToInTime rawFormulaTM.step (initList rawFormulaTM (xs.map id))
      (some (haltList rawFormulaTM ([rawFormulaOK xs].map id))) _
    rw [List.map_id,List.map_id,raw_initList]
    simpa [rawFormulaOK,Nat.add_assoc] using H

theorem rawFormulaOK_native_time : rawFormulaOK_native.time = Polynomial.C 4 * Polynomial.X + 6 := rfl

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- Exact agreement with the frozen raw parser, not merely the abstract grammar. -/
theorem rawFormulaOK_decode_iff (w : List Bool) :
    rawFormulaOK w = true ↔ ∃ p : Formula, decodeFormula w = some p := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (rawFormulaOK_iff w).mp h
    exact ⟨p,(decodeFormula_iff w p).mpr hp⟩
  · rintro ⟨p,hp⟩
    exact (rawFormulaOK_iff w).mpr ⟨p,(decodeFormula_iff w p).mp hp⟩

/-- Every nonempty trailing suffix after an actual formula causes rejection. -/
theorem rawFormulaOK_reject_trailing (p : Formula) (tail : List Bool) (h : tail≠[]) :
    rawFormulaOK (encodeFormula p++tail) = false := by
  cases he : rawFormulaOK (encodeFormula p++tail) with
  | false => rfl
  | true =>
    obtain ⟨q,hq⟩ := (rawFormulaOK_iff _).mp he
    have hc := (encodeFormula_prefix p q tail [] (by simpa using hq)).2
    exact (h hc).elim

theorem rawFormulaOK_var_zero : rawFormulaOK [false,true,false] = true := by simp [rawFormulaOK,rawFormulaFrom]
theorem rawFormulaOK_reject_noncanonical_zero : rawFormulaOK [false,true,true,false,false] = false := by simp [rawFormulaOK,rawFormulaFrom]
theorem rawFormulaOK_reject_missing_child : rawFormulaOK [true,false,false,false] = false := by simp [rawFormulaOK,rawFormulaFrom]
theorem rawFormulaOK_reject_illegal_tag : rawFormulaOK [true,true] = false := by simp [rawFormulaOK,rawFormulaFrom]

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing StateTransition

/-- Distinct input/output alphabets: the output alphabet is genuinely empty. -/
abbrev EraseEmptyGamma : Bool → Type
  | false => Bool
  | true => Empty

abbrev eraseEmptyTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := EraseEmptyGamma
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := .pop false (fun _ x => x.isSome)
    (.branch id (.load (fun _ => false) (.goto fun _ => ())) .halt)

def eraseEmptyRunning (w : List Bool) : eraseEmptyTM.Cfg :=
  ⟨some (), false, fun k => match k with | false => w | true => []⟩

theorem eraseEmpty_init (w : List Bool) :
    initList eraseEmptyTM w = eraseEmptyRunning w := by
  unfold initList eraseEmptyRunning
  congr 2
  funext k
  cases k <;> simp

theorem eraseEmpty_cons (x : Bool) (xs : List Bool) :
    eraseEmptyTM.step (eraseEmptyRunning (x::xs)) =
      some (eraseEmptyRunning xs) := by
  change some (TM2.stepAux (eraseEmptyTM.m ()) false
    (eraseEmptyRunning (x::xs)).stk) = _
  simp [TM2.stepAux, eraseEmptyTM, eraseEmptyRunning]
  congr 2
  funext k
  cases k <;> simp [Function.update]

theorem eraseEmpty_nil :
    eraseEmptyTM.step (eraseEmptyRunning []) =
      some (haltList eraseEmptyTM []) := by
  change some (TM2.stepAux (eraseEmptyTM.m ()) false
    (eraseEmptyRunning []).stk) = _
  simp [TM2.stepAux, eraseEmptyTM, eraseEmptyRunning]
  congr 2
  funext k
  cases k <;> simp

noncomputable def eraseEmpty_outputs (w : List Bool) :
    EvalsToInTime eraseEmptyTM.step (eraseEmptyRunning w)
      (some (haltList eraseEmptyTM [])) (w.length+1) := by
  induction w with
  | nil =>
    exact ⟨⟨1, by rw [Function.iterate_one]; exact eraseEmpty_nil⟩, le_rfl⟩
  | cons x xs ih =>
    have h : EvalsToInTime eraseEmptyTM.step (eraseEmptyRunning (x::xs))
        (some (eraseEmptyRunning xs)) 1 :=
      ⟨⟨1, by rw [Function.iterate_one]; exact eraseEmpty_cons x xs⟩, le_rfl⟩
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      EvalsToInTime.trans _ 1 (xs.length+1) _ _ _ h ih

noncomputable def eraseEmpty_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Empty => w)
      (fun _ => []) where
  tm := eraseEmptyTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Empty
  time := Polynomial.X + 1
  outputsFun w := by
    change TM2OutputsInTime eraseEmptyTM (List.map id w) (some [])
      ((Polynomial.X + 1 : Polynomial ℕ).eval w.length)
    rw [List.map_id]
    unfold TM2OutputsInTime
    rw [eraseEmpty_init]
    simpa using eraseEmpty_outputs w

/-- Empty input stack and a separate Bool output stack. -/
abbrev EmitEmptyGamma : Bool → Type
  | false => Empty
  | true => Bool

abbrev emitEmptyTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := EmitEmptyGamma
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  m _ := .push true (fun _ => false) (.push true (fun _ => true) .halt)

theorem empty_word_nil (w : List Empty) : w = [] := by
  cases w with
  | nil => rfl
  | cons x _ => exact x.elim

theorem emitEmpty_step :
    emitEmptyTM.step (initList emitEmptyTM []) =
      some (haltList emitEmptyTM [true,false]) := by
  change some (TM2.stepAux (emitEmptyTM.m ()) () (initList emitEmptyTM []).stk) = _
  simp [TM2.stepAux, emitEmptyTM, initList, haltList]
  congr 2
  funext k
  cases k <;> simp [Function.update]

noncomputable def emitEmpty_native :
    TM2ComputableInPolyTime (fun w : List Empty => w) (fun w : List Bool => w)
      (fun _ => [true,false]) where
  tm := emitEmptyTM
  inputAlphabet := Equiv.refl Empty
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun w := by
    rw [empty_word_nil w]
    refine ⟨⟨1, ?_⟩, ?_⟩
    · rw [Function.iterate_one]
      exact emitEmpty_step
    · simp only [Polynomial.eval_one, le_refl]

/-- Real composition through an actually empty intermediate alphabet: every
Bool word is erased, then the second machine emits a fixed two-bit word.
This tests the absence of a default intermediate symbol, not a vacuous
empty input domain. -/
theorem comp_empty_actual :
    Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w)
      (fun _ => [true,false])) := by
  simpa [Function.comp_def] using TM2ComputableInPolyTime.comp eraseEmpty_native emitEmpty_native

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing StateTransition

/-- Native identity repeated through an empty intermediate alphabet. No default
symbol exists, and the general composition theorem may not require one. -/
theorem comp_empty_alphabet :
    Nonempty (TM2ComputableInPolyTime
      (fun w : List Empty => w) (fun w : List Empty => w) id) := by
  let h := idComputableInPolyTime (fun w : List Empty => w)
  simpa [Function.comp_def] using TM2ComputableInPolyTime.comp h h

/-- Real alphabet change. The finite machine's input/output stack alphabet is
Fin 2, externally the input symbols are Bool. One halt step suffices because
the external conversion is precisely its declared alphabet equivalence. -/
noncomputable def comp_boolToFinNative :
    TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List (Fin 2) => w)
      (List.map finTwoEquiv.symm) where
  tm := idComputer (Fin 2)
  inputAlphabet := finTwoEquiv
  outputAlphabet := Equiv.refl _
  time := 1
  outputsFun w := by
    refine ⟨⟨1, ?_⟩, ?_⟩
    · change _ = some (haltList (idComputer (Fin 2)) (List.map id (List.map finTwoEquiv.symm w)))
      rw [List.map_id]
      rfl
    · simp only [Polynomial.eval_one, le_refl]

/-- The first machine internally uses Bool symbols, the second Fin 2. This
instantiates the heterogeneous composition theorem on nonempty words without
assuming the actual stack alphabets are definitionally identical. -/
theorem comp_heterogeneous_alphabet :
    Nonempty (TM2ComputableInPolyTime
      (fun w : List Bool => w) (fun w : List (Fin 2) => w)
      (List.map finTwoEquiv.symm)) := by
  let h := idComputableInPolyTime (fun w : List Bool => w)
  simpa [Function.comp_def] using TM2ComputableInPolyTime.comp h comp_boolToFinNative

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing

/-- An actual two-machine composition: reverse the given word and run the
native stack-based structural recognizer on the result. -/
theorem reverse_shape_native :
    Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) (fun b : Bool => [b])
      (fun w : List Bool => prefixShapeOK w.reverse)) := by
  simpa [Function.comp_def] using
    TM2ComputableInPolyTime.comp reverseWord_native prefixShapeOK_native

theorem reverse_shape_semantics (w : List Bool) :
    prefixShapeOK w.reverse = true ↔ ∃ p : Formula, formulaShape p = w.reverse :=
  prefixShapeOK_iff w.reverse

/-- Two native reversal machines compose to identity with their actual stack
transfer routine, rather than a code-level simplification of the machines. -/
theorem reverse_twice_native :
    Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w) id) := by
  simpa [Function.comp_def] using
    TM2ComputableInPolyTime.comp reverseWord_native reverseWord_native

/-- Check the compositional clock formula from the frozen bit-length law with
arbitrary encodings, using the same two-pass transfer cost as the actual compiler. -/
theorem composition_clock_majorant {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime ea eb f) (h2 : TM2ComputableInPolyTime eb ec g) :
    ∃ C : ℕ, ∀ a : α,
      h1.time.eval (ea a).length + 2 * ((eb (f a)).length + 1) +
        h2.time.eval (eb (f a)).length ≤
      (h1.time + 2 * (Polynomial.X + Polynomial.C C * h1.time + 1) +
        h2.time.comp (Polynomial.X + Polynomial.C C * h1.time)).eval (ea a).length := by
  obtain ⟨C,hC⟩ := tm2_output_length_bound h1.tm
  refine ⟨C,?_⟩
  intro a
  have hb := hC _ _ _ (h1.outputsFun a)
  have hmid : (eb (f a)).length ≤ (ea a).length + C*h1.time.eval (ea a).length := by
    simpa using hb
  have hm : h2.time.eval (eb (f a)).length ≤
      h2.time.eval ((ea a).length + C*h1.time.eval (ea a).length) :=
    natPolynomial_eval_monotone h2.time hmid
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_one,Polynomial.eval_comp,Polynomial.eval_ofNat]
  omega

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing

/-- Both fields are independently terminated. The second word is reversed to
match the actual stack comparison, not silently truncated or padded. -/
def encodeRawPair (xy : List Bool × List Bool) : List Bool :=
  encodeBitDigits xy.1 ++ encodeBitDigits xy.2.reverse

theorem encodeRawPair_injective : Function.Injective encodeRawPair := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  obtain ⟨hx,hs⟩ := encodeBitDigits_prefix x u (encodeBitDigits y.reverse) (encodeBitDigits v.reverse) h
  obtain ⟨hy,_⟩ := encodeBitDigits_prefix y.reverse v.reverse [] [] (by simpa using hs)
  have hv : y = v := by simpa using congrArg List.reverse hy
  subst u; subst v; rfl

theorem encodeRawPair_length (xy : List Bool × List Bool) :
    (encodeRawPair xy).length = 2*(xy.1.length + xy.2.length)+2 := by
  simp [encodeRawPair,encodeBitDigits_length]
  omega

theorem rawPairEqual_encoding (x y : List Bool) : rawPairEqual (encodeRawPair (x,y)) = true ↔ x = y := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (rawPairEqual_iff (encodeRawPair (x,y))).mp h
    have hm : encodeRawPair (x,y) = encodeRawPair (z,z) := hz
    have he := encodeRawPair_injective hm
    exact (congrArg Prod.fst he).trans (congrArg Prod.snd he).symm
  · rintro rfl
    exact (rawPairEqual_iff (encodeRawPair (x,x))).mpr ⟨x,rfl⟩

theorem rawPairEqual_native_time : rawPairEqual_native.time = Polynomial.X+3 := rfl

theorem native_reverseMap_clock (f : Bool → Bool) : (reverseMap_native f).time = Polynomial.X+1 := rfl

theorem native_mapWord_clock (f : Bool → Bool) : (mapWord_native f).time = 2*Polynomial.X+2 := rfl

/-- Explicit malformed and valid raw words, independently of the universal grammar proof. -/
theorem raw_formula_reject_bad_tag : rawFormulaOK [true,true] = false := by simp [rawFormulaOK, rawFormulaFrom]

theorem raw_formula_reject_trailing : rawFormulaOK (encodeFormula Formula.bot ++ [false]) = false := by simp [rawFormulaOK, rawFormulaFrom, encodeFormula]

theorem raw_formula_reject_noncanonical_var : rawFormulaOK [false,true,true,false,false] = false := by simp [rawFormulaOK, rawFormulaFrom]

theorem raw_formula_accept_identity : rawFormulaOK (encodeFormula ((Formula.var 0).imp (Formula.var 0))) = true := by simp [rawFormulaOK, rawFormulaFrom, encodeFormula, encodeNatBinary, encodeBitDigits]

theorem raw_pair_reject_truncated : rawPairEqual [true] = false := by decide

theorem raw_pair_reject_trailing : rawPairEqual (encodeRawPair ([true],[true]) ++ [false]) = false := by decide

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing

theorem duplicateWord_native_clock : duplicateWord_native.time = 3*Polynomial.X+3 := rfl

/-- A genuine native recognizer exists for the frozen canonical formula words.
This is syntax validation, not tautology decision or proof verification. -/
theorem formulaEncoding_native_recognizer :
    ∃ f : List Bool → Bool,
      Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) (fun b : Bool => [b]) f) ∧
      ∀ w, f w = true ↔ ∃ p : Formula, w = encodeFormula p :=
  ⟨rawFormulaOK, ⟨rawFormulaOK_native⟩, rawFormulaOK_iff⟩

theorem reverse_formula_native :
    Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) (fun b : Bool => [b])
      (fun w : List Bool => rawFormulaOK w.reverse)) := by
  simpa [Function.comp_def] using
    TM2ComputableInPolyTime.comp reverseWord_native rawFormulaOK_native

theorem reverse_formula_semantics (w : List Bool) :
    rawFormulaOK w.reverse = true ↔ ∃ p : Formula, w.reverse = encodeFormula p :=
  rawFormulaOK_iff w.reverse

/-- Reject the tempting but false identification of valid syntax with truth. -/
theorem syntax_recognition_not_tautology_check :
    rawFormulaOK (encodeFormula Formula.bot) = true ∧ ¬ Formula.bot.Tautology := by
  constructor
  · exact (rawFormulaOK_iff (encodeFormula Formula.bot)).mpr ⟨Formula.bot,rfl⟩
  · intro h; exact h (fun _ => False)

end NextRiemannChallenge
