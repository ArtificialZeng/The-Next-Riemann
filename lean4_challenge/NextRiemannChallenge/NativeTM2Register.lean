module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.NativeTM2BoundedLoop

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Computability Turing
namespace NextRiemannChallenge
namespace NativeRegister
open NativeLoop

/-- The scan consumes the first frozen digit frame, retaining its residual suffix.
For malformed frames, the result records the complete digits seen and an empty suffix. -/
def scanFrame : List Bool → List Bool × List Bool × Bool
  | [] => ([],[],false)
  | false::w => ([],w,true)
  | [true] => ([],[],false)
  | true::b::w => let (a,s,ok) := scanFrame w; (b::a,s,ok)

theorem scanFrame_encode (a s : List Bool) :
    scanFrame (encodeBitDigits a ++ s) = (a,s,true) := by
  induction a with
  | nil => rfl
  | cons b a ih => simp [encodeBitDigits, scanFrame, ih]

theorem scanFrame_length (w : List Bool) :
    (scanFrame w).1.length + (scanFrame w).2.1.length ≤ w.length := by
  induction w using scanFrame.induct with
  | case1 => decide
  | case2 w => simp [scanFrame]
  | case3 => decide
  | case4 b w ih =>
    change (scanFrame w).1.length + 1 + (scanFrame w).2.1.length ≤ w.length + 2
    omega

theorem scanFrame_invalid_suffix :
    ∀ (w : List Bool), (scanFrame w).2.2 = false → (scanFrame w).2.1 = []
  | [],_ => rfl
  | false::w,h => by simp [scanFrame] at h
  | [true],_ => rfl
  | true::b::w,h => scanFrame_invalid_suffix w h

/-- This operation is total, including malformed first frames. The suffix, if the
frame is well-formed, is never inspected or copied into the called machine. -/
def mapHead (f : List Bool → List Bool) (w : List Bool) : List Bool :=
  let (a,s,ok) := scanFrame w
  if ok then encodeBitDigits (f a) ++ s else []

theorem mapHead_encode (f : List Bool → List Bool) (a s : List Bool) :
    mapHead f (encodeBitDigits a ++ s) = encodeBitDigits (f a) ++ s := by
  simp [mapHead, scanFrame_encode]

theorem mapHead_invalid (f : List Bool → List Bool) (w : List Bool)
    (h : (scanFrame w).2.2 = false) : mapHead f w = [] := by
  simp [mapHead,h]

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin
variable (M : FinTM2)
variable (ie : M.Γ M.k₀ ≃ Bool) (oe : M.Γ M.k₁ ≃ Bool)

/-- Native field-map program. The word stack keeps the suffix untouched while the
callee is live. The temp stack is used for input reversal, then output reframing. -/
def regProg : LΛ M → LStmt M
  | .inl l => liftStatement M (M.m l)
  | .inr .prefix =>
    .pop (.inr .word) (fun v o => (v.1,o))
      (.branch (fun v => v.2.isSome)
        (.branch (fun v => v.2.getD false)
          (.pop (.inr .word) (fun v o => (v.1,o))
            (.branch (fun v => v.2.isSome)
              (.push (.inr .temp) (fun v => v.2.getD false) (.goto fun _ => .inr .prefix))
              (.goto fun _ => .inr .check)))
          (.goto fun _ => .inr .intoMachine))
        (.goto fun _ => .inr .check))
  | .inr .check => .pop (.inr .temp) (fun v o => (v.1,o))
      (.branch (fun v => v.2.isSome) (.goto fun _ => .inr .check) .halt)
  | .inr .intoMachine =>
      transferStmt (.inr .temp) (.inl M.k₀) (.inr .intoMachine) (.inl M.main) id ie.symm
  | .inr .outTmp =>
      transferStmt (.inl M.k₁) (.inr .temp) (.inr .outTmp) (.inr .intoTmp) oe id
  | .inr .intoTmp => .push (.inr .word) (fun _ => false) (.goto fun _ => .inr .outWord)
  | .inr .outWord => .pop (.inr .temp) (fun v o => (v.1,o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .word) (fun v => v.2.getD false)
          (.push (.inr .word) (fun _ => true) (.goto fun _ => .inr .outWord)))
        .halt)

abbrev regTM : FinTM2 where
  K := LK M
  k₀ := .inr .word
  k₁ := .inr .word
  Γ := LΓ M
  Λ := LΛ M
  main := .inr .prefix
  σ := Lσ M
  initialState := (M.initialState,none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := regProg M ie oe

theorem initList_reg (w : List Bool) :
    initList (regTM M ie oe) w = cleanCfg M (some (.inr .prefix)) none w [] [] := by
  simp only [initList, regTM, cleanCfg]
  congr 1
  funext k
  rcases k with k | q
  · simp [liftStacks]
  · cases q <;> simp [liftStacks]

theorem haltList_reg (w : List Bool) :
    haltList (regTM M ie oe) w = cleanCfg M none none w [] [] := by
  simp only [haltList, regTM, cleanCfg]
  congr 1
  funext k
  rcases k with k | q
  · simp [liftStacks]
  · cases q <;> simp [liftStacks]

/-- Each scanned digit is one finite-control step. The terminating step is the
same on malformed and valid inputs. -/
theorem reg_scan : ∀ (w tmp : List Bool) (o : Option Bool),
    (flip bind (TM2.step (regProg M ie oe)))^[(scanFrame w).1.length+1]
      (some (cleanCfg M (some (.inr .prefix)) o w [] tmp)) =
      some (cleanCfg M (some (.inr (if (scanFrame w).2.2 then .intoMachine else .check)))
        (if (scanFrame w).2.2 then some false else none)
        (scanFrame w).2.1 [] ((scanFrame w).1.reverse ++ tmp))
  | [],tmp,o => by
    change some (TM2.stepAux (regProg M ie oe (.inr .prefix)) (M.initialState,o)
      (liftStacks M (fun _ => []) [] [] tmp)) = _
    simp [regProg, TM2.stepAux, cleanCfg, scanFrame]
  | false::w,tmp,o => by
    change some (TM2.stepAux (regProg M ie oe (.inr .prefix)) (M.initialState,o)
      (liftStacks M (fun _ => []) (false::w) [] tmp)) = _
    simp [regProg, TM2.stepAux, cleanCfg, scanFrame, liftStacks_word]
  | [true],tmp,o => by
    change some (TM2.stepAux (regProg M ie oe (.inr .prefix)) (M.initialState,o)
      (liftStacks M (fun _ => []) [true] [] tmp)) = _
    simp [regProg, TM2.stepAux, cleanCfg, scanFrame, liftStacks_word]
  | true::b::w,tmp,o => by
    have hs : (flip bind (TM2.step (regProg M ie oe)))
      (some (cleanCfg M (some (.inr .prefix)) o (true::b::w) [] tmp)) =
      some (cleanCfg M (some (.inr .prefix)) (some b) w [] (b::tmp)) := by
      change some (TM2.stepAux (regProg M ie oe (.inr .prefix)) (M.initialState,o)
        (liftStacks M (fun _ => []) (true::b::w) [] tmp)) = _
      simp [regProg, TM2.stepAux, cleanCfg, liftStacks_word,liftStacks_temp]
    rw [show (scanFrame (true::b::w)).1.length+1 = ((scanFrame w).1.length+1)+1 by
      simp [scanFrame], Function.iterate_succ_apply,hs,reg_scan w (b::tmp) (some b)]
    simp [scanFrame,List.reverse_cons,List.append_assoc]

theorem reg_fail (tmp : List Bool) (o : Option Bool) :
    (flip bind (TM2.step (regProg M ie oe)))^[tmp.length+1]
      (some (cleanCfg M (some (.inr .check)) o [] [] tmp)) =
      some (haltList (regTM M ie oe) []) := by
  induction tmp generalizing o with
  | nil =>
    rw [haltList_reg]
    change some (TM2.stepAux (regProg M ie oe (.inr .check)) (M.initialState,o)
      (liftStacks M (fun _ => []) [] [] [])) = _
    simp [regProg,TM2.stepAux,cleanCfg]; rfl
  | cons b tmp ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hs : (flip bind (TM2.step (regProg M ie oe)))
      (some (cleanCfg M (some (.inr .check)) o [] [] (b::tmp))) =
      some (cleanCfg M (some (.inr .check)) (some b) [] [] tmp) := by
      change some (TM2.stepAux (regProg M ie oe (.inr .check)) (M.initialState,o)
        (liftStacks M (fun _ => []) [] [] (b::tmp))) = _
      simp [regProg,TM2.stepAux,cleanCfg,liftStacks_temp]
    rw [hs,ih]

theorem reg_intoMachine (a s : List Bool) :
    (flip bind (TM2.step (regProg M ie oe)))^[a.length+1]
      (some (cleanCfg M (some (.inr .intoMachine)) (some false) s [] a.reverse)) =
        some (liftCfg M (initList M (a.map ie.symm)) none s [] []) := by
  have h := transfer_run (regProg M ie oe) (.inr .temp) (.inl M.k₀)
    (.inr .intoMachine) (.inl M.main) id ie.symm (by simp) rfl M.initialState
    a.reverse (liftStacks M (fun _ => []) s [] a.reverse) (some false) rfl
  rw [List.length_reverse] at h
  simp only [liftStacks_temp, liftStacks_update, Function.comp_def, id_eq,
    ← List.map_reverse, List.reverse_reverse, List.append_nil, liftStacks] at h
  rw [Turing.PolyTimeCompAux.initList_stk_eq] at h
  exact h

theorem native_iter_lift (prog : LΛ M → LStmt M)
    (hprog : ∀ l : M.Λ, prog (.inl l) = liftStatement M (M.m l)) (o : Option Bool) (w fuel temp : List Bool) :
    ∀ (n : Nat) (c c' : M.Cfg),
      (flip bind (TM2.step M.m))^[n] (some c) = some c' →
      (flip bind (TM2.step prog))^[n] (some (liftCfg M c o w fuel temp)) =
        some (liftCfg M c' o w fuel temp)
  | 0, c, c', h => by simp only [Function.iterate_zero, id] at h ⊢; rw [Option.some.inj h]
  | n+1, c, c', h => by
    rw [Function.iterate_succ_apply] at h ⊢
    obtain ⟨l,v,S⟩ := c
    cases l with
    | none =>
      have h' : (flip bind (TM2.step M.m)) (some ⟨none,v,S⟩) = none := rfl
      rw [h', Turing.PolyTimeCompAux.iter_none] at h; cases h
    | some l =>
      have hs : (flip bind (TM2.step M.m)) (some ⟨some l,v,S⟩) =
        some (TM2.stepAux (M.m l) v S) := rfl
      rw [hs] at h
      have hc : (flip bind (TM2.step prog))
        (some (liftCfg M ⟨some l,v,S⟩ o w fuel temp)) =
        some (liftCfg M (TM2.stepAux (M.m l) v S) o w fuel temp) := by
        change some (TM2.stepAux (prog (.inl l)) (v,o) (liftStacks M S w fuel temp)) = _
        rw [hprog,stepAux_liftStatement]
      rw [hc]
      exact native_iter_lift prog hprog o w fuel temp n _ _ h

theorem reg_iter_lift (o : Option Bool) (w fuel temp : List Bool)
    (n : Nat) (c c' : M.Cfg)
    (h : (flip bind (TM2.step M.m))^[n] (some c) = some c') :
    (flip bind (TM2.step (regProg M ie oe)))^[n] (some (liftCfg M c o w fuel temp)) =
      some (liftCfg M c' o w fuel temp) :=
  native_iter_lift M (regProg M ie oe) (fun _ => rfl) o w fuel temp n c c' h

theorem reg_outTmp (out : List (M.Γ M.k₁)) (s : List Bool) :
    (flip bind (TM2.step (regProg M ie oe)))^[out.length+1]
      (some (liftCfg M (haltList M out) none s [] [])) =
      some (cleanCfg M (some (.inr .intoTmp)) none s [] (out.map oe).reverse) := by
  have h := transfer_run (regProg M ie oe) (.inl M.k₁) (.inr .temp)
    (.inr .outTmp) (.inr .intoTmp) oe id (by simp) rfl M.initialState
    out (liftStacks M (haltList M out).stk s [] []) none
      (Turing.PolyTimeCompAux.haltList_stk_k₁ M out)
  simp only [liftStacks_update, liftStacks_temp, Turing.PolyTimeCompAux.haltList_upd_empty,
    List.append_nil, Function.comp_def, id_eq] at h
  exact h

theorem reg_frameInit (s tmp : List Bool) :
    (flip bind (TM2.step (regProg M ie oe)))
      (some (cleanCfg M (some (.inr .intoTmp)) none s [] tmp)) =
      some (cleanCfg M (some (.inr .outWord)) none (false::s) [] tmp) := by
  change some (TM2.stepAux (regProg M ie oe (.inr .intoTmp)) (M.initialState,none)
    (liftStacks M (fun _ => []) s [] tmp)) = _
  simp [regProg,TM2.stepAux,cleanCfg,liftStacks_word]

/-- Reframing pops reversed output bits, prepending a two-bit digit on each step. -/
def framePrefix (a : List Bool) : List Bool := a.flatMap (fun b => [true,b])

theorem framePrefix_encode (a : List Bool) : framePrefix a ++ [false] = encodeBitDigits a := by
  induction a with
  | nil => rfl
  | cons b a ih => simp [framePrefix,encodeBitDigits] at ih ⊢; exact ih

theorem framePrefix_append (a b : List Bool) :
    framePrefix (a++b) = framePrefix a ++ framePrefix b := by
  simp [framePrefix]

theorem reg_frameRun (tmp s : List Bool) (o : Option Bool) :
    (flip bind (TM2.step (regProg M ie oe)))^[tmp.length+1]
      (some (cleanCfg M (some (.inr .outWord)) o s [] tmp)) =
      some (haltList (regTM M ie oe) (framePrefix tmp.reverse ++ s)) := by
  induction tmp generalizing s o with
  | nil =>
    rw [haltList_reg]
    change some (TM2.stepAux (regProg M ie oe (.inr .outWord)) (M.initialState,o)
      (liftStacks M (fun _ => []) s [] [])) = _
    simp [framePrefix,regProg,TM2.stepAux,cleanCfg]; rfl
  | cons b tmp ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hs : (flip bind (TM2.step (regProg M ie oe)))
      (some (cleanCfg M (some (.inr .outWord)) o s [] (b::tmp))) =
      some (cleanCfg M (some (.inr .outWord)) (some b) (true::b::s) [] tmp) := by
      change some (TM2.stepAux (regProg M ie oe (.inr .outWord)) (M.initialState,o)
        (liftStacks M (fun _ => []) s [] (b::tmp))) = _
      simp [regProg,TM2.stepAux,cleanCfg,liftStacks_temp,liftStacks_word]
    rw [hs,ih]
    simp [List.reverse_cons,List.append_assoc,framePrefix]; rfl

section Calls
variable {f : List Bool → List Bool}
variable (H : TM2ComputableInPolyTime (fun w : List Bool => w) id f)

theorem reg_call (a s : List Bool) :
    ∃ t : Nat, t ≤ H.time.eval a.length + a.length+2*(f a).length+4 ∧
      (flip bind (TM2.step (regProg H.tm H.inputAlphabet H.outputAlphabet)))^[t]
        (some (cleanCfg H.tm (some (.inr .intoMachine)) (some false) s [] a.reverse)) =
      some (haltList (regTM H.tm H.inputAlphabet H.outputAlphabet) (encodeBitDigits (f a) ++ s)) := by
  let hr := H.outputsFun a
  let out := (f a).map H.outputAlphabet.symm
  have hr' : (flip bind (TM2.step H.tm.m))^[hr.steps]
      (some (initList H.tm (a.map H.inputAlphabet.symm))) = some (haltList H.tm out) :=
    hr.evals_in_steps
  have hmap : out.map H.outputAlphabet = f a := by simp [out,List.map_map,Function.comp_def]
  have hlen : out.length = (f a).length := by simp [out]
  have h1 := reg_intoMachine H.tm H.inputAlphabet H.outputAlphabet a s
  have h2 := reg_iter_lift H.tm H.inputAlphabet H.outputAlphabet none s [] [] hr.steps _ _ hr'
  have h3 := reg_outTmp H.tm H.inputAlphabet H.outputAlphabet out s
  rw [hlen,hmap] at h3
  have h4 := reg_frameInit H.tm H.inputAlphabet H.outputAlphabet s (f a).reverse
  have h5 := reg_frameRun H.tm H.inputAlphabet H.outputAlphabet (f a).reverse (false::s) none
  rw [List.length_reverse,List.reverse_reverse] at h5
  have he : framePrefix (f a) ++ false::s = encodeBitDigits (f a) ++ s := by
    rw [← framePrefix_encode]; simp [List.append_assoc]
  rw [he] at h5
  refine ⟨((f a).length+1)+(1+((f a).length+1+(hr.steps+(a.length+1)))), ?_, ?_⟩
  · have hb := hr.steps_le_m
    change hr.steps ≤ H.time.eval a.length at hb
    omega
  · have h12 := (Function.iterate_add_apply _ hr.steps (a.length+1) _).trans
      ((congrArg _ h1).trans h2)
    have h123 := (Function.iterate_add_apply _ ((f a).length+1) (hr.steps+(a.length+1)) _).trans
      ((congrArg _ h12).trans h3)
    have h1234 := (Function.iterate_add_apply _ 1 ((f a).length+1+(hr.steps+(a.length+1))) _).trans
      ((congrArg _ h123).trans h4)
    exact (Function.iterate_add_apply _ _ _ _).trans ((congrArg _ h1234).trans h5)

noncomputable def regClock (P Q : Polynomial Nat) : Polynomial Nat := P+2*Polynomial.X+2*Q+5

/-- A genuine native machine applying an arbitrary certified raw-word machine to
one leading digit-framed register. A polynomial output envelope gives its explicit clock. -/
theorem mapHead_native_clock (Q : Polynomial Nat)
    (hQ : ∀ w, (f w).length ≤ Q.eval w.length) :
    ∃ h : TM2ComputableInPolyTime (fun w : List Bool => w) id (mapHead f),
      h.time = regClock H.time Q := by
  classical
  refine ⟨{tm := regTM H.tm H.inputAlphabet H.outputAlphabet
           inputAlphabet := Equiv.refl Bool
           outputAlphabet := Equiv.refl Bool
           time := regClock H.time Q
           outputsFun := fun w => ?_},rfl⟩
  let a := (scanFrame w).1
  let s := (scanFrame w).2.1
  let good := (scanFrame w).2.2
  have ha : a.length ≤ w.length := by
    change (scanFrame w).1.length ≤ w.length
    have := scanFrame_length w
    omega
  have hscan := reg_scan H.tm H.inputAlphabet H.outputAlphabet w [] none
  simp only [List.append_nil] at hscan
  have hscan' : (flip bind (TM2.step (regProg H.tm H.inputAlphabet H.outputAlphabet)))^[a.length+1]
      (some (initList (regTM H.tm H.inputAlphabet H.outputAlphabet) w)) =
      some (cleanCfg H.tm (some (.inr (if good then .intoMachine else .check)))
        (if good then some false else none) s [] a.reverse) := by
    rw [initList_reg]; exact hscan
  cases hg : good with
  | false =>
    have hs : s = [] := scanFrame_invalid_suffix w hg
    have hmap := mapHead_invalid f w hg
    rw [hg,hs] at hscan'
    simp only [Bool.false_eq_true, ↓reduceIte] at hscan'
    have hf := reg_fail H.tm H.inputAlphabet H.outputAlphabet a.reverse none
    rw [List.length_reverse] at hf
    refine ⟨⟨(a.length+1)+(a.length+1),?_⟩,?_⟩
    · change (flip bind (TM2.step (regProg H.tm H.inputAlphabet H.outputAlphabet)))^[(a.length+1)+(a.length+1)]
        (some (initList (regTM H.tm H.inputAlphabet H.outputAlphabet) (w.map id))) =
        some (haltList (regTM H.tm H.inputAlphabet H.outputAlphabet) ((mapHead f w).map id))
      rw [List.map_id,List.map_id,hmap,Function.iterate_add_apply,hscan',hf]
    · change (a.length+1)+(a.length+1) ≤ (regClock H.time Q).eval w.length
      simp [regClock]; omega
  | true =>
    rw [hg] at hscan'
    simp only [↓reduceIte] at hscan'
    let run := reg_call H a s
    let t := Classical.choose run
    have ht := (Classical.choose_spec run).1
    have hr := (Classical.choose_spec run).2
    have hmap : mapHead f w = encodeBitDigits (f a) ++ s := by
      change (if good then _ else _) = _
      simp [hg]
      rfl
    refine ⟨⟨t+(a.length+1),?_⟩,?_⟩
    · change (flip bind (TM2.step (regProg H.tm H.inputAlphabet H.outputAlphabet)))^[t+(a.length+1)]
        (some (initList (regTM H.tm H.inputAlphabet H.outputAlphabet) (w.map id))) =
          some (haltList (regTM H.tm H.inputAlphabet H.outputAlphabet) ((mapHead f w).map id))
      rw [List.map_id,List.map_id,hmap,Function.iterate_add_apply,hscan',hr]
    · change t+(a.length+1) ≤ (regClock H.time Q).eval w.length
      have hP := natPolynomial_eval_monotone H.time ha
      have hQ' := (hQ a).trans (natPolynomial_eval_monotone Q ha)
      change H.time.eval a.length ≤ H.time.eval w.length at hP
      change (f a).length ≤ Q.eval w.length at hQ'
      change t ≤ H.time.eval a.length + a.length+2*(f a).length+4 at ht
      simp [regClock]
      omega

include H in
theorem mapHead_native :
    Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) id (mapHead f)) := by
  obtain ⟨Q,hQ⟩ := tm2_polytime_output_length_bound H
  obtain ⟨h,_⟩ := mapHead_native_clock H Q hQ
  exact ⟨h⟩

end Calls


/-- Apply a machine only when the leading branch bit equals the chosen tag.
The bit is preserved for composition with a second guarded operation. -/
def taggedApply (b : Bool) (f : List Bool → List Bool) : List Bool → List Bool
  | [] => []
  | q::w => q::(if q=b then f w else w)

def guardProg (b : Bool) : LΛ M → LStmt M
  | .inr .prefix => .pop (.inr .word) (fun v o => (v.1,o))
      (.branch (fun v => v.2.isSome)
        (.branch (fun v => v.2.getD false == b)
          (.goto fun _ => .inr .intoTmp)
          (.push (.inr .word) (fun v => v.2.getD false)
            (.load (fun v => (v.1,none)) .halt)))
        .halt)
  | .inr .check => .push (.inr .word) (fun _ => b) .halt
  | .inr .outWord => transferStmt (.inr .temp) (.inr .word)
      (.inr .outWord) (.inr .check) id id
  | l => loopProg M ie oe l

abbrev guardTM (b : Bool) : FinTM2 where
  K := LK M
  k₀ := .inr .word
  k₁ := .inr .word
  Γ := LΓ M
  Λ := LΛ M
  main := .inr .prefix
  σ := Lσ M
  initialState := (M.initialState,none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := guardProg M ie oe b

theorem initList_guard (b : Bool) (w : List Bool) :
    initList (guardTM M ie oe b) w = cleanCfg M (some (.inr .prefix)) none w [] [] :=
  initList_loop M ie oe w

theorem haltList_guard (b : Bool) (w : List Bool) :
    haltList (guardTM M ie oe b) w = cleanCfg M none none w [] [] :=
  haltList_loop M ie oe w

theorem guard_empty (b : Bool) :
    (flip bind (TM2.step (guardProg M ie oe b)))
      (some (initList (guardTM M ie oe b) [])) =
      some (haltList (guardTM M ie oe b) []) := by
  rw [initList_guard,haltList_guard]
  change some (TM2.stepAux (guardProg M ie oe b (.inr .prefix)) (M.initialState,none)
    (liftStacks M (fun _ => []) [] [] [])) = _
  simp [guardProg,TM2.stepAux,cleanCfg,liftStacks_word]; rfl

theorem guard_unselected (b q : Bool) (w : List Bool) (h : q ≠ b) :
    (flip bind (TM2.step (guardProg M ie oe b)))
      (some (initList (guardTM M ie oe b) (q::w))) =
      some (haltList (guardTM M ie oe b) (q::w)) := by
  rw [initList_guard,haltList_guard]
  change some (TM2.stepAux (guardProg M ie oe b (.inr .prefix)) (M.initialState,none)
    (liftStacks M (fun _ => []) (q::w) [] [])) = _
  cases b <;> cases q <;> simp_all [guardProg,TM2.stepAux,cleanCfg,liftStacks_word] <;> rfl

theorem guard_selected (b : Bool) (w : List Bool) :
    (flip bind (TM2.step (guardProg M ie oe b)))
      (some (initList (guardTM M ie oe b) (b::w))) =
      some (cleanCfg M (some (.inr .intoTmp)) (some b) w [] []) := by
  rw [initList_guard]
  change some (TM2.stepAux (guardProg M ie oe b (.inr .prefix)) (M.initialState,none)
    (liftStacks M (fun _ => []) (b::w) [] [])) = _
  simp [guardProg,TM2.stepAux,cleanCfg,liftStacks_word]

theorem guard_intoTmp (b : Bool) (w : List Bool) :
    (flip bind (TM2.step (guardProg M ie oe b)))^[w.length+1]
      (some (cleanCfg M (some (.inr .intoTmp)) (some b) w [] [])) =
      some (cleanCfg M (some (.inr .intoMachine)) none [] [] w.reverse) := by
  have h := transfer_run (guardProg M ie oe b) (.inr .word) (.inr .temp)
    (.inr .intoTmp) (.inr .intoMachine) id id (by intro h; cases h) rfl M.initialState
    w (liftStacks M (fun _ => []) w [] []) (some b) rfl
  simpa [cleanCfg,liftStacks_word,liftStacks_temp] using h

theorem guard_intoMachine (b : Bool) (w : List Bool) :
    (flip bind (TM2.step (guardProg M ie oe b)))^[w.length+1]
      (some (cleanCfg M (some (.inr .intoMachine)) none [] [] w.reverse)) =
      some (liftCfg M (initList M (w.map ie.symm)) none [] [] []) := by
  have h := transfer_run (guardProg M ie oe b) (.inr .temp) (.inl M.k₀)
    (.inr .intoMachine) (.inl M.main) id ie.symm (by simp) rfl M.initialState
    w.reverse (liftStacks M (fun _ => []) [] [] w.reverse) none rfl
  rw [List.length_reverse] at h
  simp only [liftStacks_temp, liftStacks_update, Function.comp_def, id_eq,
    ← List.map_reverse, List.reverse_reverse, List.append_nil, liftStacks] at h
  rw [Turing.PolyTimeCompAux.initList_stk_eq] at h
  exact h

theorem guard_outTmp (b : Bool) (out : List (M.Γ M.k₁)) :
    (flip bind (TM2.step (guardProg M ie oe b)))^[out.length+1]
      (some (liftCfg M (haltList M out) none [] [] [])) =
      some (cleanCfg M (some (.inr .outWord)) none [] [] (out.map oe).reverse) := by
  have h := transfer_run (guardProg M ie oe b) (.inl M.k₁) (.inr .temp)
    (.inr .outTmp) (.inr .outWord) oe id (by simp) rfl M.initialState
    out (liftStacks M (haltList M out).stk [] [] []) none
      (Turing.PolyTimeCompAux.haltList_stk_k₁ M out)
  simp only [liftStacks_update, liftStacks_temp, Turing.PolyTimeCompAux.haltList_upd_empty,
    List.append_nil, Function.comp_def, id_eq] at h
  exact h

theorem guard_outWord (b : Bool) (w : List Bool) :
    (flip bind (TM2.step (guardProg M ie oe b)))^[w.length+1]
      (some (cleanCfg M (some (.inr .outWord)) none [] [] w.reverse)) =
      some (cleanCfg M (some (.inr .check)) none w [] []) := by
  have h := transfer_run (guardProg M ie oe b) (.inr .temp) (.inr .word)
    (.inr .outWord) (.inr .check) id id (by intro h; cases h) rfl M.initialState
    w.reverse (liftStacks M (fun _ => []) [] [] w.reverse) none rfl
  simpa [cleanCfg,liftStacks_temp,liftStacks_word] using h

theorem guard_return (b : Bool) (w : List Bool) :
    (flip bind (TM2.step (guardProg M ie oe b)))
      (some (cleanCfg M (some (.inr .check)) none w [] [])) =
      some (haltList (guardTM M ie oe b) (b::w)) := by
  rw [haltList_guard]
  change some (TM2.stepAux (guardProg M ie oe b (.inr .check)) (M.initialState,none)
    (liftStacks M (fun _ => []) w [] [])) = _
  simp [guardProg,TM2.stepAux,cleanCfg,liftStacks_word,liftStacks]; rfl

section GuardCall
variable {f : List Bool → List Bool}
variable (H : TM2ComputableInPolyTime (fun w : List Bool => w) id f)

theorem guard_run (b : Bool) (w : List Bool) :
    ∃ t : Nat, t ≤ H.time.eval w.length + 2*w.length+2*(f w).length+6 ∧
      (flip bind (TM2.step (guardProg H.tm H.inputAlphabet H.outputAlphabet b)))^[t]
        (some (initList (guardTM H.tm H.inputAlphabet H.outputAlphabet b) (b::w))) =
      some (haltList (guardTM H.tm H.inputAlphabet H.outputAlphabet b) (b::f w)) := by
  let hr := H.outputsFun w
  let out := (f w).map H.outputAlphabet.symm
  have hr' : (flip bind (TM2.step H.tm.m))^[hr.steps]
      (some (initList H.tm (w.map H.inputAlphabet.symm))) = some (haltList H.tm out) :=
    hr.evals_in_steps
  have hmap : out.map H.outputAlphabet = f w := by simp [out,List.map_map,Function.comp_def]
  have hlen : out.length = (f w).length := by simp [out]
  have h0 := guard_selected H.tm H.inputAlphabet H.outputAlphabet b w
  have h1 := guard_intoTmp H.tm H.inputAlphabet H.outputAlphabet b w
  have h2 := guard_intoMachine H.tm H.inputAlphabet H.outputAlphabet b w
  have h3 := native_iter_lift H.tm (guardProg H.tm H.inputAlphabet H.outputAlphabet b)
    (fun _ => rfl) none [] [] [] hr.steps _ _ hr'
  have h4 := guard_outTmp H.tm H.inputAlphabet H.outputAlphabet b out
  rw [hlen,hmap] at h4
  have h5 := guard_outWord H.tm H.inputAlphabet H.outputAlphabet b (f w)
  have h6 := guard_return H.tm H.inputAlphabet H.outputAlphabet b (f w)
  refine ⟨1+((f w).length+1+((f w).length+1+(hr.steps+(w.length+1+(w.length+1+1))))),?_,?_⟩
  · have hb := hr.steps_le_m
    change hr.steps ≤ H.time.eval w.length at hb
    omega
  · have h01 := (Function.iterate_add_apply _ (w.length+1) 1 _).trans
      ((congrArg _ h0).trans h1)
    have h012 := (Function.iterate_add_apply _ (w.length+1) (w.length+1+1) _).trans
      ((congrArg _ h01).trans h2)
    have h0123 := (Function.iterate_add_apply _ hr.steps (w.length+1+(w.length+1+1)) _).trans
      ((congrArg _ h012).trans h3)
    have h01234 := (Function.iterate_add_apply _ ((f w).length+1) (hr.steps+(w.length+1+(w.length+1+1))) _).trans
      ((congrArg _ h0123).trans h4)
    have h012345 := (Function.iterate_add_apply _ _ _ _).trans ((congrArg _ h01234).trans h5)
    exact (Function.iterate_add_apply _ _ _ _).trans ((congrArg _ h012345).trans h6)

noncomputable def guardClock (P Q : Polynomial Nat) : Polynomial Nat := P+2*Polynomial.X+2*Q+6

theorem taggedApply_native_clock (b : Bool) (Q : Polynomial Nat)
    (hQ : ∀ w, (f w).length ≤ Q.eval w.length) :
    ∃ h : TM2ComputableInPolyTime (fun w : List Bool => w) id (taggedApply b f),
      h.time = guardClock H.time Q := by
  classical
  refine ⟨{ tm := guardTM H.tm H.inputAlphabet H.outputAlphabet b
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := guardClock H.time Q
            outputsFun := fun w => ?_ },rfl⟩
  cases w with
  | nil =>
    refine ⟨⟨1, ?_⟩, ?_⟩
    · exact guard_empty H.tm H.inputAlphabet H.outputAlphabet b
    · simp [guardClock]
  | cons q w =>
    by_cases h : q=b
    · subst q
      let run := guard_run H b w
      let t := Classical.choose run
      have ht := (Classical.choose_spec run).1
      have hr := (Classical.choose_spec run).2
      refine ⟨⟨t, ?_⟩, ?_⟩
      · change (flip bind (TM2.step (guardProg H.tm H.inputAlphabet H.outputAlphabet b)))^[t]
          (some (initList (guardTM H.tm H.inputAlphabet H.outputAlphabet b) ((b::w).map id))) =
          some (haltList (guardTM H.tm H.inputAlphabet H.outputAlphabet b)
            ((taggedApply b f (b::w)).map id))
        simpa [taggedApply] using hr
      · change t ≤ (guardClock H.time Q).eval (b::w).length
        have hp := natPolynomial_eval_monotone H.time (Nat.le_succ w.length)
        have hq := (hQ w).trans (natPolynomial_eval_monotone Q (Nat.le_succ w.length))
        change H.time.eval w.length ≤ H.time.eval (w.length+1) at hp
        change (f w).length ≤ Q.eval (w.length+1) at hq
        change t ≤ H.time.eval w.length + 2*w.length+2*(f w).length+6 at ht
        simp [guardClock,List.length_cons]
        omega
    · refine ⟨⟨1, ?_⟩, ?_⟩
      · change (flip bind (TM2.step (guardProg H.tm H.inputAlphabet H.outputAlphabet b)))
          (some (initList (guardTM H.tm H.inputAlphabet H.outputAlphabet b) ((q::w).map id))) =
          some (haltList (guardTM H.tm H.inputAlphabet H.outputAlphabet b)
            ((taggedApply b f (q::w)).map id))
        simpa [taggedApply,h] using guard_unselected H.tm H.inputAlphabet H.outputAlphabet b q w h
      · simp [guardClock]

include H in
theorem taggedApply_native (b : Bool) :
    Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) id (taggedApply b f)) := by
  obtain ⟨Q,hQ⟩ := tm2_polytime_output_length_bound H
  obtain ⟨h,_⟩ := taggedApply_native_clock H b Q hQ
  exact ⟨h⟩
end GuardCall

/-- Full binary branch, preserving the selected prefix bit and defining the empty
input result explicitly. Each native subroutine is called only on its selected branch. -/
def taggedIf (f g : List Bool → List Bool) : List Bool → List Bool
  | [] => []
  | true::w => true::f w
  | false::w => false::g w

theorem taggedIf_comp (f g : List Bool → List Bool) :
    taggedIf f g = taggedApply false g ∘ taggedApply true f := by
  funext w
  cases w with
  | nil => rfl
  | cons b w => cases b <;> simp [taggedIf,taggedApply]

theorem taggedIf_native {f g : List Bool → List Bool}
    (H : TM2ComputableInPolyTime (fun w : List Bool => w) id f)
    (G : TM2ComputableInPolyTime (fun w : List Bool => w) id g) :
    Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) id (taggedIf f g)) := by
  rw [taggedIf_comp]
  obtain ⟨h⟩ := taggedApply_native H true
  obtain ⟨g⟩ := taggedApply_native G false
  exact TM2ComputableInPolyTime.comp h g


/-- Preserve the first frozen digit frame while applying a native raw machine to
the complete suffix. A malformed first frame returns the empty raw word. -/
def keepHead (f : List Bool → List Bool) (w : List Bool) : List Bool :=
  let (a,s,ok) := scanFrame w
  if ok then encodeBitDigits a ++ f s else []

theorem keepHead_encode (f : List Bool → List Bool) (a s : List Bool) :
    keepHead f (encodeBitDigits a ++ s) = encodeBitDigits a ++ f s := by
  simp [keepHead,scanFrame_encode]

def keepProg : LΛ M → LStmt M
  | .inr .prefix =>
    .pop (.inr .word) (fun v o => (v.1,o))
      (.branch (fun v => v.2.isSome)
        (.branch (fun v => v.2.getD false)
          (.pop (.inr .word) (fun v o => (v.1,o))
            (.branch (fun v => v.2.isSome)
              (.push (.inr .fuel) (fun v => v.2.getD false) (.goto fun _ => .inr .prefix))
              (.goto fun _ => .inr .check)))
          (.goto fun _ => .inr .intoTmp))
        (.goto fun _ => .inr .check))
  | .inr .check =>
    .peek (.inr .word) (fun v o => (v.1,o))
      (.branch (fun v => v.2.isSome)
        (.pop (.inr .fuel) (fun v o => (v.1,o))
          (.branch (fun v => v.2.isSome)
            (.push (.inr .word) (fun v => v.2.getD false)
              (.push (.inr .word) (fun _ => true) (.goto fun _ => .inr .check)))
            .halt))
        (.pop (.inr .fuel) (fun v o => (v.1,o))
          (.branch (fun v => v.2.isSome) (.goto fun _ => .inr .check) .halt)))
  | .inr .outWord =>
    .pop (.inr .temp) (fun v o => (v.1,o))
      (.branch (fun v => v.2.isSome)
        (.push (.inr .word) (fun v => v.2.getD false) (.goto fun _ => .inr .outWord))
        (.push (.inr .word) (fun _ => false) (.goto fun _ => .inr .check)))
  | l => loopProg M ie oe l

abbrev keepTM : FinTM2 where
  K := LK M
  k₀ := .inr .word
  k₁ := .inr .word
  Γ := LΓ M
  Λ := LΛ M
  main := .inr .prefix
  σ := Lσ M
  initialState := (M.initialState,none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := keepProg M ie oe

theorem initList_keep (w : List Bool) :
    initList (keepTM M ie oe) w = cleanCfg M (some (.inr .prefix)) none w [] [] :=
  initList_loop M ie oe w

theorem haltList_keep (w : List Bool) :
    haltList (keepTM M ie oe) w = cleanCfg M none none w [] [] :=
  haltList_loop M ie oe w

theorem keep_scan : ∀ (w fuel : List Bool) (o : Option Bool),
    (flip bind (TM2.step (keepProg M ie oe)))^[(scanFrame w).1.length+1]
      (some (cleanCfg M (some (.inr .prefix)) o w fuel [])) =
      some (cleanCfg M (some (.inr (if (scanFrame w).2.2 then .intoTmp else .check)))
        (if (scanFrame w).2.2 then some false else none)
        (scanFrame w).2.1 ((scanFrame w).1.reverse ++ fuel) [])
  | [],fuel,o => by
    change some (TM2.stepAux (keepProg M ie oe (.inr .prefix)) (M.initialState,o)
      (liftStacks M (fun _ => []) [] fuel [])) = _
    simp [keepProg, TM2.stepAux, cleanCfg, scanFrame]
  | false::w,fuel,o => by
    change some (TM2.stepAux (keepProg M ie oe (.inr .prefix)) (M.initialState,o)
      (liftStacks M (fun _ => []) (false::w) fuel [])) = _
    simp [keepProg, TM2.stepAux, cleanCfg, scanFrame, liftStacks_word]
  | [true],fuel,o => by
    change some (TM2.stepAux (keepProg M ie oe (.inr .prefix)) (M.initialState,o)
      (liftStacks M (fun _ => []) [true] fuel [])) = _
    simp [keepProg, TM2.stepAux, cleanCfg, scanFrame, liftStacks_word]
  | true::b::w,fuel,o => by
    have hs : (flip bind (TM2.step (keepProg M ie oe)))
      (some (cleanCfg M (some (.inr .prefix)) o (true::b::w) fuel [])) =
      some (cleanCfg M (some (.inr .prefix)) (some b) w (b::fuel) []) := by
      change some (TM2.stepAux (keepProg M ie oe (.inr .prefix)) (M.initialState,o)
        (liftStacks M (fun _ => []) (true::b::w) fuel [])) = _
      simp [keepProg, TM2.stepAux, cleanCfg, liftStacks_word,liftStacks_fuel]
    rw [show (scanFrame (true::b::w)).1.length+1 = ((scanFrame w).1.length+1)+1 by
      simp [scanFrame], Function.iterate_succ_apply,hs,keep_scan w (b::fuel) (some b)]
    simp [scanFrame,List.reverse_cons,List.append_assoc]

theorem keep_fail (fuel : List Bool) (o : Option Bool) :
    (flip bind (TM2.step (keepProg M ie oe)))^[fuel.length+1]
      (some (cleanCfg M (some (.inr .check)) o [] fuel [])) =
      some (haltList (keepTM M ie oe) []) := by
  induction fuel generalizing o with
  | nil =>
    rw [haltList_keep]
    change some (TM2.stepAux (keepProg M ie oe (.inr .check)) (M.initialState,o)
      (liftStacks M (fun _ => []) [] [] [])) = _
    simp [keepProg,TM2.stepAux,cleanCfg]; rfl
  | cons b fuel ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hs : (flip bind (TM2.step (keepProg M ie oe)))
      (some (cleanCfg M (some (.inr .check)) o [] (b::fuel) [])) =
      some (cleanCfg M (some (.inr .check)) (some b) [] fuel []) := by
      change some (TM2.stepAux (keepProg M ie oe (.inr .check)) (M.initialState,o)
        (liftStacks M (fun _ => []) [] (b::fuel) [])) = _
      simp [keepProg,TM2.stepAux,cleanCfg,liftStacks_fuel]
    rw [hs,ih]

theorem keep_intoTmp (w fuel : List Bool) (o : Option Bool) :
    (flip bind (TM2.step (keepProg M ie oe)))^[w.length+1]
      (some (cleanCfg M (some (.inr .intoTmp)) o w fuel [])) =
      some (cleanCfg M (some (.inr .intoMachine)) none [] fuel w.reverse) := by
  have h := transfer_run (keepProg M ie oe) (.inr .word) (.inr .temp)
    (.inr .intoTmp) (.inr .intoMachine) id id (by intro h; cases h) rfl M.initialState
    w (liftStacks M (fun _ => []) w fuel []) o rfl
  simpa [cleanCfg,liftStacks_word,liftStacks_temp] using h

theorem keep_intoMachine (w fuel : List Bool) :
    (flip bind (TM2.step (keepProg M ie oe)))^[w.length+1]
      (some (cleanCfg M (some (.inr .intoMachine)) none [] fuel w.reverse)) =
      some (liftCfg M (initList M (w.map ie.symm)) none [] fuel []) := by
  have h := transfer_run (keepProg M ie oe) (.inr .temp) (.inl M.k₀)
    (.inr .intoMachine) (.inl M.main) id ie.symm (by simp) rfl M.initialState
    w.reverse (liftStacks M (fun _ => []) [] fuel w.reverse) none rfl
  rw [List.length_reverse] at h
  simp only [liftStacks_temp, liftStacks_update, Function.comp_def, id_eq,
    ← List.map_reverse, List.reverse_reverse, List.append_nil, liftStacks] at h
  rw [Turing.PolyTimeCompAux.initList_stk_eq] at h
  exact h

theorem keep_outTmp (out : List (M.Γ M.k₁)) (fuel : List Bool) :
    (flip bind (TM2.step (keepProg M ie oe)))^[out.length+1]
      (some (liftCfg M (haltList M out) none [] fuel [])) =
      some (cleanCfg M (some (.inr .outWord)) none [] fuel (out.map oe).reverse) := by
  have h := transfer_run (keepProg M ie oe) (.inl M.k₁) (.inr .temp)
    (.inr .outTmp) (.inr .outWord) oe id (by simp) rfl M.initialState
    out (liftStacks M (haltList M out).stk [] fuel []) none
      (Turing.PolyTimeCompAux.haltList_stk_k₁ M out)
  simp only [liftStacks_update, liftStacks_temp, Turing.PolyTimeCompAux.haltList_upd_empty,
    List.append_nil, Function.comp_def, id_eq] at h
  exact h

theorem keep_outWord (tmp w fuel : List Bool) (o : Option Bool) :
    (flip bind (TM2.step (keepProg M ie oe)))^[tmp.length+1]
      (some (cleanCfg M (some (.inr .outWord)) o w fuel tmp)) =
      some (cleanCfg M (some (.inr .check)) none (false::(tmp.reverse++w)) fuel []) := by
  induction tmp generalizing w o with
  | nil =>
    change some (TM2.stepAux (keepProg M ie oe (.inr .outWord)) (M.initialState,o)
      (liftStacks M (fun _ => []) w fuel [])) = _
    simp [keepProg,TM2.stepAux,cleanCfg,liftStacks_word]
  | cons b tmp ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hs : (flip bind (TM2.step (keepProg M ie oe)))
      (some (cleanCfg M (some (.inr .outWord)) o w fuel (b::tmp))) =
      some (cleanCfg M (some (.inr .outWord)) (some b) (b::w) fuel tmp) := by
      change some (TM2.stepAux (keepProg M ie oe (.inr .outWord)) (M.initialState,o)
        (liftStacks M (fun _ => []) w fuel (b::tmp))) = _
      simp [keepProg,TM2.stepAux,cleanCfg,liftStacks_temp,liftStacks_word]
    rw [hs,ih]
    simp [List.reverse_cons,List.append_assoc]

theorem keep_reframe (fuel : List Bool) (b : Bool) (s : List Bool) (o : Option Bool) :
    (flip bind (TM2.step (keepProg M ie oe)))^[fuel.length+1]
      (some (cleanCfg M (some (.inr .check)) o (b::s) fuel [])) =
      some (haltList (keepTM M ie oe) (framePrefix fuel.reverse ++ b::s)) := by
  induction fuel generalizing b s o with
  | nil =>
    rw [haltList_keep]
    change some (TM2.stepAux (keepProg M ie oe (.inr .check)) (M.initialState,o)
      (liftStacks M (fun _ => []) (b::s) [] [])) = _
    simp [framePrefix,keepProg,TM2.stepAux,cleanCfg]; rfl
  | cons x fuel ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hs : (flip bind (TM2.step (keepProg M ie oe)))
      (some (cleanCfg M (some (.inr .check)) o (b::s) (x::fuel) [])) =
      some (cleanCfg M (some (.inr .check)) (some x) (true::x::b::s) fuel []) := by
      change some (TM2.stepAux (keepProg M ie oe (.inr .check)) (M.initialState,o)
        (liftStacks M (fun _ => []) (b::s) (x::fuel) [])) = _
      simp [keepProg,TM2.stepAux,cleanCfg,liftStacks_fuel,liftStacks_word]
    rw [hs,ih]
    simp [List.reverse_cons,List.append_assoc,framePrefix]; rfl

section KeepCall
variable {f : List Bool → List Bool}
variable (H : TM2ComputableInPolyTime (fun w : List Bool => w) id f)

theorem keep_call (a s : List Bool) (o : Option Bool) :
    ∃ t : Nat, t ≤ H.time.eval s.length + a.length+2*s.length+2*(f s).length+5 ∧
      (flip bind (TM2.step (keepProg H.tm H.inputAlphabet H.outputAlphabet)))^[t]
        (some (cleanCfg H.tm (some (.inr .intoTmp)) o s a.reverse [])) =
      some (haltList (keepTM H.tm H.inputAlphabet H.outputAlphabet) (encodeBitDigits a ++ f s)) := by
  let hr := H.outputsFun s
  let out := (f s).map H.outputAlphabet.symm
  have hr' : (flip bind (TM2.step H.tm.m))^[hr.steps]
      (some (initList H.tm (s.map H.inputAlphabet.symm))) = some (haltList H.tm out) :=
    hr.evals_in_steps
  have hmap : out.map H.outputAlphabet = f s := by simp [out,List.map_map,Function.comp_def]
  have hlen : out.length = (f s).length := by simp [out]
  have h1 := keep_intoTmp H.tm H.inputAlphabet H.outputAlphabet s a.reverse o
  have h2 := keep_intoMachine H.tm H.inputAlphabet H.outputAlphabet s a.reverse
  have h3 := native_iter_lift H.tm (keepProg H.tm H.inputAlphabet H.outputAlphabet)
    (fun _ => rfl) none [] a.reverse [] hr.steps _ _ hr'
  have h4 := keep_outTmp H.tm H.inputAlphabet H.outputAlphabet out a.reverse
  rw [hlen,hmap] at h4
  have h5 := keep_outWord H.tm H.inputAlphabet H.outputAlphabet (f s).reverse [] a.reverse none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h5
  have h6 := keep_reframe H.tm H.inputAlphabet H.outputAlphabet a.reverse false (f s) none
  simp only [List.length_reverse,List.reverse_reverse] at h6
  have he : framePrefix a ++ false::f s = encodeBitDigits a ++ f s := by
    rw [← framePrefix_encode]; simp [List.append_assoc]
  rw [he] at h6
  refine ⟨(a.length+1)+((f s).length+1+((f s).length+1+(hr.steps+(s.length+1+(s.length+1))))),?_,?_⟩
  · have hb := hr.steps_le_m
    change hr.steps ≤ H.time.eval s.length at hb
    omega
  · have h12 := (Function.iterate_add_apply _ (s.length+1) (s.length+1) _).trans
      ((congrArg _ h1).trans h2)
    have h123 := (Function.iterate_add_apply _ hr.steps (s.length+1+(s.length+1)) _).trans
      ((congrArg _ h12).trans h3)
    have h1234 := (Function.iterate_add_apply _ ((f s).length+1) (hr.steps+(s.length+1+(s.length+1))) _).trans
      ((congrArg _ h123).trans h4)
    have h12345 := (Function.iterate_add_apply _ _ _ _).trans ((congrArg _ h1234).trans h5)
    exact (Function.iterate_add_apply _ _ _ _).trans ((congrArg _ h12345).trans h6)

noncomputable def keepClock (P Q : Polynomial Nat) : Polynomial Nat := P+2*Polynomial.X+2*Q+6

theorem keepHead_native_clock (Q : Polynomial Nat)
    (hQ : ∀ w, (f w).length ≤ Q.eval w.length) :
    ∃ h : TM2ComputableInPolyTime (fun w : List Bool => w) id (keepHead f),
      h.time = keepClock H.time Q := by
  classical
  refine ⟨{tm := keepTM H.tm H.inputAlphabet H.outputAlphabet
           inputAlphabet := Equiv.refl Bool
           outputAlphabet := Equiv.refl Bool
           time := keepClock H.time Q
           outputsFun := fun w => ?_},rfl⟩
  let a := (scanFrame w).1
  let s := (scanFrame w).2.1
  let good := (scanFrame w).2.2
  have hal : a.length+s.length ≤ w.length := scanFrame_length w
  have hslen : s.length ≤ w.length := by omega
  have hscan := keep_scan H.tm H.inputAlphabet H.outputAlphabet w [] none
  simp only [List.append_nil] at hscan
  have hscan' : (flip bind (TM2.step (keepProg H.tm H.inputAlphabet H.outputAlphabet)))^[a.length+1]
      (some (initList (keepTM H.tm H.inputAlphabet H.outputAlphabet) w)) =
      some (cleanCfg H.tm (some (.inr (if good then .intoTmp else .check)))
        (if good then some false else none) s a.reverse []) := by
    rw [initList_keep]; exact hscan
  cases hg : good with
  | false =>
    have hs : s = [] := scanFrame_invalid_suffix w hg
    have hmap : keepHead f w = [] := by
      change (if good then _ else _) = _
      simp [hg]
    rw [hg,hs] at hscan'
    simp only [Bool.false_eq_true, ↓reduceIte] at hscan'
    have hf := keep_fail H.tm H.inputAlphabet H.outputAlphabet a.reverse none
    rw [List.length_reverse] at hf
    refine ⟨⟨(a.length+1)+(a.length+1),?_⟩,?_⟩
    · change (flip bind (TM2.step (keepProg H.tm H.inputAlphabet H.outputAlphabet)))^[(a.length+1)+(a.length+1)]
        (some (initList (keepTM H.tm H.inputAlphabet H.outputAlphabet) (w.map id))) =
        some (haltList (keepTM H.tm H.inputAlphabet H.outputAlphabet) ((keepHead f w).map id))
      rw [List.map_id,List.map_id,hmap,Function.iterate_add_apply,hscan',hf]
    · change (a.length+1)+(a.length+1) ≤ (keepClock H.time Q).eval w.length
      simp [keepClock]; omega
  | true =>
    rw [hg] at hscan'
    simp only [↓reduceIte] at hscan'
    let run := keep_call H a s (some false)
    let t := Classical.choose run
    have ht := (Classical.choose_spec run).1
    have hr := (Classical.choose_spec run).2
    have hmap : keepHead f w = encodeBitDigits a ++ f s := by
      change (if good then _ else _) = _
      simp [hg]
      rfl
    refine ⟨⟨t+(a.length+1),?_⟩,?_⟩
    · change (flip bind (TM2.step (keepProg H.tm H.inputAlphabet H.outputAlphabet)))^[t+(a.length+1)]
        (some (initList (keepTM H.tm H.inputAlphabet H.outputAlphabet) (w.map id))) =
          some (haltList (keepTM H.tm H.inputAlphabet H.outputAlphabet) ((keepHead f w).map id))
      rw [List.map_id,List.map_id,hmap,Function.iterate_add_apply,hscan',hr]
    · change t+(a.length+1) ≤ (keepClock H.time Q).eval w.length
      have hP := natPolynomial_eval_monotone H.time hslen
      have hQ' := (hQ s).trans (natPolynomial_eval_monotone Q hslen)
      change H.time.eval s.length ≤ H.time.eval w.length at hP
      change (f s).length ≤ Q.eval w.length at hQ'
      change t ≤ H.time.eval s.length + a.length+2*s.length+2*(f s).length+5 at ht
      simp [keepClock]
      omega

include H in
theorem keepHead_native :
    Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) id (keepHead f)) := by
  obtain ⟨Q,hQ⟩ := tm2_polytime_output_length_bound H
  obtain ⟨h,_⟩ := keepHead_native_clock H Q hQ
  exact ⟨h⟩

end KeepCall

/-- The fixed-index register combinator is built by preserving one frame per
recursive layer. On malformed fields it returns the already validated prefix;
it never silently modifies a valid preceding field. -/
def mapNth (f : List Bool → List Bool) : Nat → List Bool → List Bool
  | 0 => mapHead f
  | n+1 => keepHead (mapNth f n)

theorem mapNth_native {f : List Bool → List Bool}
    (H : TM2ComputableInPolyTime (fun w : List Bool => w) id f) (n : Nat) :
    Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) id (mapNth f n)) := by
  induction n with
  | zero => exact mapHead_native H
  | succ n ih =>
    obtain ⟨h⟩ := ih
    exact keepHead_native h

theorem mapNth_encode (f : List Bool → List Bool) (pre : List (List Bool)) (a s : List Bool) :
    mapNth f pre.length (pre.flatMap encodeBitDigits ++ encodeBitDigits a ++ s) =
      pre.flatMap encodeBitDigits ++ encodeBitDigits (f a) ++ s := by
  induction pre with
  | nil => simp [mapNth,mapHead_encode]
  | cons b pre ih =>
    simp only [List.length_cons,mapNth,List.flatMap_cons,List.append_assoc]
    rw [keepHead_encode, ← List.append_assoc (pre.flatMap encodeBitDigits), ih]
    simp [List.append_assoc]

end NativeRegister
end NextRiemannChallenge
