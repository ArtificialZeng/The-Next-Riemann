module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.NativeTM2Primitives
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Computability Turing
namespace NextRiemannChallenge
namespace NativeLoop

/-- A transfer instruction consumes one source symbol and prepends its translated value
on a different stack. The finite control keeps only one symbol in flight. -/
def transferStmt {K Λ σ : Type} {Γ : K → Type}
    (src dst : K) (l next : Λ) (srcTo : Γ src → Bool) (dstOf : Bool → Γ dst) :
    TM2.Stmt Γ Λ (σ × Option Bool) :=
  .pop src (fun v o => (v.1, o.map srcTo))
    (.branch (fun v => v.2.isSome)
      (.push dst (fun v => dstOf (v.2.getD false)) (.goto fun _ => l))
      (.goto fun _ => next))

/-- Exact native transfer. The extra step is the terminating empty pop. -/
theorem transfer_run {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (prog : Λ → TM2.Stmt Γ Λ (σ × Option Bool))
    (src dst : K) (l next : Λ) (srcTo : Γ src → Bool) (dstOf : Bool → Γ dst)
    (hne : src ≠ dst) (hprog : prog l = transferStmt src dst l next srcTo dstOf)
    (v : σ) : ∀ (xs : List (Γ src)) (S : ∀ k, List (Γ k)) (o : Option Bool),
      S src = xs →
      (flip bind (TM2.step prog))^[xs.length+1]
        (some (⟨some l, (v,o), S⟩ : TM2.Cfg Γ Λ (σ × Option Bool))) =
      some ⟨some next, (v,none), Function.update (Function.update S src []) dst
        ((xs.map (dstOf ∘ srcTo)).reverse ++ S dst)⟩
  | [], S, o, h => by
    change some (TM2.stepAux (prog l) (v,o) S) = _
    rw [hprog]
    simp only [transferStmt, TM2.stepAux, h, List.head?_nil, Option.map_none,
      List.tail_nil, Option.isSome_none, Bool.cond_false, List.map_nil,
      List.reverse_nil, List.nil_append]
    have he : Function.update (Function.update S src []) dst (S dst) = Function.update S src [] := by
      have hd : (Function.update S src []) dst = S dst := by
        exact Function.update_of_ne (Ne.symm hne) _ _
      rw [← hd, Function.update_eq_self]
    rw [he]
  | x::xs, S, o, h => by
    rw [List.length_cons, Function.iterate_succ_apply]
    have hs : (flip bind (TM2.step prog))
        (some (⟨some l, (v,o), S⟩ : TM2.Cfg Γ Λ (σ × Option Bool))) =
        some ⟨some l, (v,some (srcTo x)), Function.update (Function.update S src xs) dst
          (dstOf (srcTo x) :: S dst)⟩ := by
      change some (TM2.stepAux (prog l) (v,o) S) = _
      rw [hprog]
      simp only [transferStmt, TM2.stepAux, h, List.head?_cons, Option.map_some,
        List.tail_cons, Option.isSome_some, Bool.cond_true, Option.getD_some]
      simp [Function.update_of_ne (Ne.symm hne)]
    rw [hs, transfer_run prog src dst l next srcTo dstOf hne hprog v xs _ _ (by
      simp [Function.update_of_ne hne])]
    congr 2
    funext k
    by_cases h₁ : k = src
    · subst k
      simp [Function.update_of_ne hne]
    · by_cases h₂ : k = dst
      · subst k
        simp [List.reverse_cons, List.map_cons, List.append_assoc]
      · simp [Function.update_of_ne h₁, Function.update_of_ne h₂]

inductive ExtraStack
  | word | fuel | temp
  deriving DecidableEq, Fintype
inductive ExtraLabel
  | prefix | check | intoTmp | intoMachine | outTmp | outWord
  deriving DecidableEq, Fintype

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin
variable (M : FinTM2)
abbrev LK := M.K ⊕ ExtraStack
abbrev LΓ : LK M → Type
  | .inl k => M.Γ k
  | .inr _ => Bool
abbrev LΛ := M.Λ ⊕ ExtraLabel
abbrev Lσ := M.σ × Option Bool
abbrev LCfg := TM2.Cfg (LΓ M) (LΛ M) (Lσ M)
abbrev LStmt := TM2.Stmt (LΓ M) (LΛ M) (Lσ M)

abbrev liftStacks (S : ∀ k, List (M.Γ k)) (w fuel temp : List Bool) :
    ∀ k : LK M, List (LΓ M k)
  | .inl k => S k
  | .inr .word => w
  | .inr .fuel => fuel
  | .inr .temp => temp
abbrev liftCfg (c : M.Cfg) (o : Option Bool) (w fuel temp : List Bool) : LCfg M :=
  ⟨some (match c.l with | some l => .inl l | none => .inr .outTmp), (c.var,o),
    liftStacks M c.stk w fuel temp⟩

def liftStatement : TM2.Stmt M.Γ M.Λ M.σ → LStmt M
  | .push k f q => .push (.inl k) (fun v => f v.1) (liftStatement q)
  | .peek k f q => .peek (.inl k) (fun v o => (f v.1 o,v.2)) (liftStatement q)
  | .pop k f q => .pop (.inl k) (fun v o => (f v.1 o,v.2)) (liftStatement q)
  | .load a q => .load (fun v => (a v.1,v.2)) (liftStatement q)
  | .branch f q₁ q₂ => .branch (fun v => f v.1) (liftStatement q₁) (liftStatement q₂)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => .goto fun _ => .inr .outTmp

theorem liftStacks_update (S : ∀ k, List (M.Γ k)) (w fuel temp : List Bool)
    (k : M.K) (x : List (M.Γ k)) :
    Function.update (liftStacks M S w fuel temp) (.inl k) x =
      liftStacks M (Function.update S k x) w fuel temp := by
  funext k'
  rcases k' with k' | q
  · by_cases h : k'=k
    · subst k'; simp [liftStacks]
    · rw [Function.update_of_ne (by simpa using h)]
      simp [liftStacks, Function.update_of_ne h]
  · rw [Function.update_of_ne (by simp)]; cases q <;> rfl

theorem liftStacks_word (S : ∀ k, List (M.Γ k)) (w fuel temp x : List Bool) :
    Function.update (liftStacks M S w fuel temp) (.inr .word) x =
      liftStacks M S x fuel temp := by
  funext k
  rcases k with k | q
  · rw [Function.update_of_ne (by simp)]
  · cases q <;> simp [liftStacks, Function.update]

theorem liftStacks_fuel (S : ∀ k, List (M.Γ k)) (w fuel temp x : List Bool) :
    Function.update (liftStacks M S w fuel temp) (.inr .fuel) x =
      liftStacks M S w x temp := by
  funext k
  rcases k with k | q
  · rw [Function.update_of_ne (by simp)]
  · cases q <;> simp [liftStacks, Function.update]

theorem liftStacks_temp (S : ∀ k, List (M.Γ k)) (w fuel temp x : List Bool) :
    Function.update (liftStacks M S w fuel temp) (.inr .temp) x =
      liftStacks M S w fuel x := by
  funext k
  rcases k with k | q
  · rw [Function.update_of_ne (by simp)]
  · cases q <;> simp [liftStacks, Function.update]

theorem stepAux_liftStatement (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (o : Option Bool)
    (S : ∀ k, List (M.Γ k)) (w fuel temp : List Bool) :
    TM2.stepAux (liftStatement M q) (v,o) (liftStacks M S w fuel temp) =
      liftCfg M (TM2.stepAux q v S) o w fuel temp := by
  induction q generalizing v S with
  | push k f q ih => simp only [liftStatement, TM2.stepAux]; rw [← ih]; congr 1; exact liftStacks_update ..
  | peek k f q ih => simp only [liftStatement, TM2.stepAux]; exact ih ..
  | pop k f q ih => simp only [liftStatement, TM2.stepAux]; rw [← ih]; congr 1; exact liftStacks_update ..
  | load a q ih => simp only [liftStatement, TM2.stepAux]; exact ih ..
  | branch f q₁ q₂ ih₁ ih₂ => simp only [liftStatement, TM2.stepAux]; cases f v <;> simp [ih₁, ih₂]
  | goto f => rfl
  | halt => rfl

/-- All remaining program phases transfer the word or consume a single unary fuel marker. -/
def loopProg (ie : M.Γ M.k₀ ≃ Bool) (oe : M.Γ M.k₁ ≃ Bool) : LΛ M → LStmt M
  | .inl l => liftStatement M (M.m l)
  | .inr .prefix => .pop (.inr .word) (fun v o => (v.1,o))
      (.branch (fun v => v.2.getD false)
        (.push (.inr .fuel) (fun _ => true) (.goto fun _ => .inr .prefix))
        (.goto fun _ => .inr .check))
  | .inr .check => .pop (.inr .fuel) (fun v o => (v.1,o))
      (.branch (fun v => v.2.isSome)
        (.goto fun _ => .inr .intoTmp)
        (.halt))
  | .inr .intoTmp => transferStmt (.inr .word) (.inr .temp) (.inr .intoTmp) (.inr .intoMachine) id id
  | .inr .intoMachine => transferStmt (.inr .temp) (.inl M.k₀) (.inr .intoMachine) (.inl M.main) id ie.symm
  | .inr .outTmp => transferStmt (.inl M.k₁) (.inr .temp) (.inr .outTmp) (.inr .outWord) oe id
  | .inr .outWord => transferStmt (.inr .temp) (.inr .word) (.inr .outWord) (.inr .check) id id

abbrev loopTM (ie : M.Γ M.k₀ ≃ Bool) (oe : M.Γ M.k₁ ≃ Bool) : FinTM2 where
  K := LK M
  k₀ := .inr .word
  k₁ := .inr .word
  Γ := LΓ M
  Λ := LΛ M
  main := .inr .prefix
  σ := Lσ M
  initialState := (M.initialState,none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := loopProg M ie oe

variable (ie : M.Γ M.k₀ ≃ Bool) (oe : M.Γ M.k₁ ≃ Bool)

theorem iter_lift (o : Option Bool) (w fuel temp : List Bool) :
    ∀ (n : Nat) (c c' : M.Cfg),
      (flip bind (TM2.step M.m))^[n] (some c) = some c' →
      (flip bind (TM2.step (loopProg M ie oe)))^[n] (some (liftCfg M c o w fuel temp)) =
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
      have hc : (flip bind (TM2.step (loopProg M ie oe)))
        (some (liftCfg M ⟨some l,v,S⟩ o w fuel temp)) =
        some (liftCfg M (TM2.stepAux (M.m l) v S) o w fuel temp) := by
        change some (TM2.stepAux (liftStatement M (M.m l)) (v,o) (liftStacks M S w fuel temp)) = _
        rw [stepAux_liftStatement]
      rw [hc]
      exact iter_lift o w fuel temp n _ _ h


/-- Loop configurations outside the called subroutine. All its internal stacks are empty. -/
def cleanCfg (l : Option (LΛ M)) (o : Option Bool) (w fuel temp : List Bool) : LCfg M :=
  ⟨l,(M.initialState,o),liftStacks M (fun _ => []) w fuel temp⟩

/-- Unary fuel parser: the first zero terminates the unary prefix; absent terminator means
an empty working word. No raw input is excluded. -/
def splitFuel : List Bool → Nat × List Bool
  | [] => (0,[])
  | false::w => (0,w)
  | true::w => let (n,x) := splitFuel w; (n+1,x)

theorem splitFuel_length (w : List Bool) : (splitFuel w).1 + (splitFuel w).2.length ≤ w.length := by
  induction w with
  | nil => simp [splitFuel]
  | cons b w ih =>
    cases b
    · simp [splitFuel]
    · simp only [splitFuel, List.length_cons]
      omega

theorem splitFuel_encode (n : Nat) (w : List Bool) :
    splitFuel (List.replicate n true ++ false :: w) = (n,w) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, splitFuel, ih]

/-- Initial prefix scan puts one true on a separate fuel stack per leading true bit. -/
theorem prefix_run : ∀ (w fuel : List Bool) (o : Option Bool),
    (flip bind (TM2.step (loopProg M ie oe)))^[(splitFuel w).1+1]
      (some (cleanCfg M (some (.inr .prefix)) o w fuel [])) =
      some (cleanCfg M (some (.inr .check))
        (if (splitFuel w).1 = w.length then none else some false)
        (splitFuel w).2 (List.replicate (splitFuel w).1 true ++ fuel) [])
  | [], fuel,o => by
    change some (TM2.stepAux (loopProg M ie oe (.inr .prefix)) (M.initialState,o)
      (liftStacks M (fun _ => []) [] fuel [])) = _
    simp [loopProg, TM2.stepAux, cleanCfg, splitFuel]
  | false::w,fuel,o => by
    change some (TM2.stepAux (loopProg M ie oe (.inr .prefix)) (M.initialState,o)
      (liftStacks M (fun _ => []) (false::w) fuel [])) = _
    simp [loopProg, TM2.stepAux, cleanCfg, splitFuel, liftStacks_word]
  | true::w,fuel,o => by
    have hs : (flip bind (TM2.step (loopProg M ie oe)))
      (some (cleanCfg M (some (.inr .prefix)) o (true::w) fuel [])) =
        some (cleanCfg M (some (.inr .prefix)) (some true) w (true::fuel) []) := by
      change some (TM2.stepAux (loopProg M ie oe (.inr .prefix)) (M.initialState,o)
        (liftStacks M (fun _ => []) (true::w) fuel [])) = _
      simp [loopProg, TM2.stepAux, cleanCfg, liftStacks_word, liftStacks_fuel]
    have hr := prefix_run w (true::fuel) (some true)
    simp only [splitFuel, List.length_cons]
    rw [Function.iterate_succ_apply, hs, hr]
    simp only [Nat.add_right_cancel_iff, List.replicate_succ]
    congr 2
    have he : List.replicate ((splitFuel w).1+1) true = List.replicate (splitFuel w).1 true ++ [true] := List.replicate_succ'
    rw [List.replicate_succ] at he
    calc
      _ = (List.replicate (splitFuel w).1 true ++ [true]) ++ fuel := by simp [List.append_assoc]
      _ = _ := by rw [← he]

theorem initList_loop (w : List Bool) :
    initList (loopTM M ie oe) w = cleanCfg M (some (.inr .prefix)) none w [] [] := by
  simp only [initList, loopTM, cleanCfg]
  congr 1
  funext k
  rcases k with k | q
  · simp [liftStacks]
  · cases q <;> simp [liftStacks]

theorem haltList_loop (w : List Bool) :
    haltList (loopTM M ie oe) w = cleanCfg M none none w [] [] := by
  simp only [haltList, loopTM, cleanCfg]
  congr 1
  funext k
  rcases k with k | q
  · simp [liftStacks]
  · cases q <;> simp [liftStacks]

theorem check_done (w : List Bool) (o : Option Bool) :
    (flip bind (TM2.step (loopProg M ie oe)))
      (some (cleanCfg M (some (.inr .check)) o w [] [])) =
      some (haltList (loopTM M ie oe) w) := by
  rw [haltList_loop M ie oe]
  change some (TM2.stepAux (loopProg M ie oe (.inr .check)) (M.initialState,o)
    (liftStacks M (fun _ => []) w [] [])) = _
  simp [loopProg, TM2.stepAux, cleanCfg]
  rfl

theorem check_more (w fuel : List Bool) (o : Option Bool) :
    (flip bind (TM2.step (loopProg M ie oe)))
      (some (cleanCfg M (some (.inr .check)) o w (true::fuel) [])) =
      some (cleanCfg M (some (.inr .intoTmp)) (some true) w fuel []) := by
  change some (TM2.stepAux (loopProg M ie oe (.inr .check)) (M.initialState,o)
    (liftStacks M (fun _ => []) w (true::fuel) [])) = _
  simp [loopProg, TM2.stepAux, cleanCfg, liftStacks_fuel]

theorem intoTmp_run (w fuel : List Bool) :
    (flip bind (TM2.step (loopProg M ie oe)))^[w.length+1]
      (some (cleanCfg M (some (.inr .intoTmp)) (some true) w fuel [])) =
      some (cleanCfg M (some (.inr .intoMachine)) none [] fuel w.reverse) := by
  have h := transfer_run (loopProg M ie oe) (.inr .word) (.inr .temp)
    (.inr .intoTmp) (.inr .intoMachine) id id (by intro h; cases h) rfl M.initialState
    w (liftStacks M (fun _ => []) w fuel []) (some true) rfl
  simpa [cleanCfg, liftStacks_word, liftStacks_temp] using h

theorem intoMachine_run (w fuel : List Bool) :
    (flip bind (TM2.step (loopProg M ie oe)))^[w.length+1]
      (some (cleanCfg M (some (.inr .intoMachine)) none [] fuel w.reverse)) =
      some (liftCfg M (initList M (w.map ie.symm)) none [] fuel []) := by
  have h := transfer_run (loopProg M ie oe) (.inr .temp) (.inl M.k₀)
    (.inr .intoMachine) (.inl M.main) id ie.symm (by simp) rfl M.initialState
    w.reverse (liftStacks M (fun _ => []) [] fuel w.reverse) none rfl
  rw [List.length_reverse] at h
  simp only [liftStacks_temp, liftStacks_update, Function.comp_def, id_eq,
    ← List.map_reverse, List.reverse_reverse, List.append_nil, liftStacks] at h
  rw [Turing.PolyTimeCompAux.initList_stk_eq] at h
  exact h

theorem outTmp_run (out : List (M.Γ M.k₁)) (fuel : List Bool) :
    (flip bind (TM2.step (loopProg M ie oe)))^[out.length+1]
      (some (liftCfg M (haltList M out) none [] fuel [])) =
      some (cleanCfg M (some (.inr .outWord)) none [] fuel (out.map oe).reverse) := by
  have h := transfer_run (loopProg M ie oe) (.inl M.k₁) (.inr .temp)
    (.inr .outTmp) (.inr .outWord) oe id (by simp) rfl M.initialState
    out (liftStacks M (haltList M out).stk [] fuel []) none
      (Turing.PolyTimeCompAux.haltList_stk_k₁ M out)
  simp only [liftStacks_update, liftStacks_temp, Turing.PolyTimeCompAux.haltList_upd_empty,
    List.append_nil, Function.comp_def, id_eq] at h
  exact h

theorem outWord_run (w fuel : List Bool) :
    (flip bind (TM2.step (loopProg M ie oe)))^[w.length+1]
      (some (cleanCfg M (some (.inr .outWord)) none [] fuel w.reverse)) =
      some (cleanCfg M (some (.inr .check)) none w fuel []) := by
  have h := transfer_run (loopProg M ie oe) (.inr .temp) (.inr .word)
    (.inr .outWord) (.inr .check) id id (by intro h; cases h) rfl M.initialState
    w.reverse (liftStacks M (fun _ => []) [] fuel w.reverse) none rfl
  simpa [cleanCfg, liftStacks_temp, liftStacks_word] using h


section Calls
variable {f : List Bool → List Bool}
variable (H : TM2ComputableInPolyTime (fun w : List Bool => w) id f)

/-- The actual native call, including both roundtrip transfers, clears the called machine.
The returned time includes the one fuel pop and four empty-pop transfer terminators. -/
theorem one_call (w fuel : List Bool) (o : Option Bool) :
    ∃ t : Nat, t ≤ H.time.eval w.length + 2*w.length + 2*(f w).length + 5 ∧
      (flip bind (TM2.step (loopProg H.tm H.inputAlphabet H.outputAlphabet)))^[t]
        (some (cleanCfg H.tm (some (.inr .check)) o w (true :: fuel) [])) =
      some (cleanCfg H.tm (some (.inr .check)) none (f w) fuel []) := by
  let hr := H.outputsFun w
  let out := (f w).map H.outputAlphabet.symm
  have hr' : (flip bind (TM2.step H.tm.m))^[hr.steps]
      (some (initList H.tm (w.map H.inputAlphabet.symm))) = some (haltList H.tm out) :=
    hr.evals_in_steps
  have ht := iter_lift H.tm H.inputAlphabet H.outputAlphabet none [] fuel [] hr.steps _ _ hr'
  have hmap : out.map H.outputAlphabet = f w := by simp [out, List.map_map, Function.comp_def]
  have hlen : out.length = (f w).length := by simp [out]
  refine ⟨(f w).length+1 + ((f w).length+1 + (hr.steps + (w.length+1+(w.length+1+1)))), ?_, ?_⟩
  · have hb := hr.steps_le_m
    change hr.steps ≤ H.time.eval w.length at hb
    omega
  · have h1 := check_more H.tm H.inputAlphabet H.outputAlphabet w fuel o
    have h2 := intoTmp_run H.tm H.inputAlphabet H.outputAlphabet w fuel
    have h3 := intoMachine_run H.tm H.inputAlphabet H.outputAlphabet w fuel
    have h4 := ht
    have h5 := outTmp_run H.tm H.inputAlphabet H.outputAlphabet out fuel
    rw [hlen, hmap] at h5
    have h6 := outWord_run H.tm H.inputAlphabet H.outputAlphabet (f w) fuel
    have h12 := (Function.iterate_add_apply _ (w.length+1) 1 _).trans
      ((congrArg _ h1).trans h2)
    have h123 := (Function.iterate_add_apply _ (w.length+1) (w.length+1+1) _).trans
      ((congrArg _ h12).trans h3)
    have h1234 := (Function.iterate_add_apply _ hr.steps (w.length+1+(w.length+1+1)) _).trans
      ((congrArg _ h123).trans h4)
    have h12345 := (Function.iterate_add_apply _ ((f w).length+1) (hr.steps+(w.length+1+(w.length+1+1))) _).trans
      ((congrArg _ h1234).trans h5)
    exact (Function.iterate_add_apply _ _ _ _).trans ((congrArg _ h12345).trans h6)

/-- Native bounded repetition of the same compiled subroutine. The supplied bound b covers
all intermediate word lengths, not merely the final output. -/
theorem calls_run (b : Nat) : ∀ (n : Nat) (w : List Bool) (o : Option Bool),
    (∀ k ≤ n, (f^[k] w).length ≤ b) →
    ∃ t : Nat, t ≤ n*(H.time.eval b + 4*b + 5)+1 ∧
      (flip bind (TM2.step (loopProg H.tm H.inputAlphabet H.outputAlphabet)))^[t]
        (some (cleanCfg H.tm (some (.inr .check)) o w (List.replicate n true) [])) =
      some (haltList (loopTM H.tm H.inputAlphabet H.outputAlphabet) (f^[n] w))
  | 0,w,o,_ => by
    refine ⟨1, by simp, ?_⟩
    exact check_done H.tm H.inputAlphabet H.outputAlphabet w o
  | n+1,w,o,hb => by
    have hw : w.length ≤ b := hb 0 (Nat.zero_le _)
    have hf : (f w).length ≤ b := hb 1 (by omega)
    have htail : ∀ k ≤ n, (f^[k] (f w)).length ≤ b := by
      intro k hk
      rw [← Function.iterate_succ_apply]
      exact hb (k+1) (by omega)
    obtain ⟨s,hs,hr⟩ := one_call H w (List.replicate n true) o
    obtain ⟨t,ht,hr'⟩ := calls_run b n (f w) none htail
    refine ⟨t+s, ?_, ?_⟩
    · have hp := Turing.PolyTimeCompAux.eval_mono_nat H.time hw
      rw [Nat.succ_mul]
      omega
    · rw [Function.iterate_add_apply, List.replicate_succ, hr, hr', Function.iterate_succ_apply]

end Calls

/-- Total raw-word interpretation of the unary-fuel loop. -/
def iterateRaw (f : List Bool → List Bool) (w : List Bool) : List Bool :=
  f^[(splitFuel w).1] (splitFuel w).2

noncomputable def loopClock (P Q : Polynomial Nat) : Polynomial Nat :=
  Polynomial.X*(P.comp Q + 4*Q + 5) + Polynomial.X + 2

/-- Generic native closure under unary-bounded iteration with a polynomial workspace envelope.
The same finite machine handles every raw word; all scratch stacks are empty on halt. -/
theorem boundedIterate_native_clock {f : List Bool → List Bool}
    (H : TM2ComputableInPolyTime (fun w : List Bool => w) id f) (Q : Polynomial Nat)
    (hQ : ∀ (n : Nat) (w : List Bool) (k : Nat), k ≤ n →
      (f^[k] w).length ≤ Q.eval (n+w.length)) :
    ∃ h : TM2ComputableInPolyTime (fun w : List Bool => w) id (iterateRaw f),
      h.time = loopClock H.time Q := by
  classical
  let M := H.tm
  let ie := H.inputAlphabet
  let oe := H.outputAlphabet
  refine ⟨{ tm := loopTM M ie oe
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := loopClock H.time Q
            outputsFun := fun w => ?_ }, rfl⟩
  let n := (splitFuel w).1
  let x := (splitFuel w).2
  let b := Q.eval w.length
  have hlen : n+x.length ≤ w.length := splitFuel_length w
  have hb : ∀ k ≤ n, (f^[k] x).length ≤ b := fun k hk =>
    (hQ n x k hk).trans (natPolynomial_eval_monotone Q hlen)
  have p1 := prefix_run M ie oe w [] none
  simp only [List.append_nil] at p1
  let run := calls_run H b n x (if n=w.length then none else some false) hb
  let t := Classical.choose run
  have ht : t ≤ n * (H.time.eval b+4*b+5)+1 := (Classical.choose_spec run).1
  have p2 := (Classical.choose_spec run).2
  refine ⟨⟨t+(n+1), ?_⟩, ?_⟩
  · change (flip bind (TM2.step (loopProg M ie oe)))^[t+(n+1)]
      (some (initList (loopTM M ie oe) (w.map id))) =
        some (haltList (loopTM M ie oe) ((iterateRaw f w).map id))
    rw [List.map_id, List.map_id, initList_loop, Function.iterate_add_apply]
    rw [p1]
    exact p2
  · change t+(n+1) ≤ (loopClock H.time Q).eval w.length
    have hn : n ≤ w.length := by omega
    have hm := Nat.mul_le_mul_right (H.time.eval b + 4*b+5) hn
    simp [loopClock, Polynomial.eval_comp]
    change t+(n+1) ≤ w.length * (H.time.eval b + 4*b + 5) + w.length + 2
    omega


theorem boundedIterate_native {f : List Bool → List Bool}
    (H : TM2ComputableInPolyTime (fun w : List Bool => w) id f) (Q : Polynomial Nat)
    (hQ : ∀ (n : Nat) (w : List Bool) (k : Nat), k ≤ n →
      (f^[k] w).length ≤ Q.eval (n+w.length)) :
    Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) id (iterateRaw f)) := by
  obtain ⟨h,_⟩ := boundedIterate_native_clock H Q hQ
  exact ⟨h⟩

/-- A constant additive growth bound implies a linear polynomial orbit envelope. -/
theorem growth_iterate {f : List Bool → List Bool} (G : Nat)
    (hg : ∀ w, (f w).length ≤ w.length+G) (k : Nat) (w : List Bool) :
    (f^[k] w).length ≤ w.length+G*k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h := ih (f w)
    have hh := hg w
    rw [Nat.mul_succ]
    omega

theorem linear_workspace_native_clock {f : List Bool → List Bool}
    (H : TM2ComputableInPolyTime (fun w : List Bool => w) id f) (G : Nat)
    (hg : ∀ w, (f w).length ≤ w.length+G) :
    ∃ h : TM2ComputableInPolyTime (fun w : List Bool => w) id (iterateRaw f),
      h.time = loopClock H.time (Polynomial.C (G+1) * Polynomial.X) := by
  apply boundedIterate_native_clock H (Polynomial.C (G+1)*Polynomial.X)
  intro n w k hk
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have h := growth_iterate G hg k w
  refine h.trans ?_
  have hmul := Nat.mul_le_mul_left G hk
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  omega

theorem splitFuel_no_terminator (n : Nat) : splitFuel (List.replicate n true) = (n,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, splitFuel, ih]

theorem iterateRaw_encode (f : List Bool → List Bool) (n : Nat) (w : List Bool) :
    iterateRaw f (List.replicate n true ++ false::w) = f^[n] w := by
  simp [iterateRaw, splitFuel_encode]

theorem iterateRaw_no_terminator (f : List Bool → List Bool) (n : Nat) :
    iterateRaw f (List.replicate n true) = f^[n] [] := by
  simp [iterateRaw, splitFuel_no_terminator]

theorem iterateRaw_empty (f : List Bool → List Bool) : iterateRaw f [] = [] := rfl

end NativeLoop
end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing

/-- The generic compiler is instantiated on a physical reversal routine. -/
theorem iterate_reverse_length (n : ℕ) (w : List Bool) :
    ((List.reverse : List Bool → List Bool)^[n] w).length = w.length := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; simp [ih]

theorem bounded_reverse_native : Nonempty (TM2ComputableInPolyTime
    (fun w : List Bool => w) (fun w : List Bool => w)
    (NativeLoop.iterateRaw List.reverse)) := by
  apply NativeLoop.boundedIterate_native reverseWord_native Polynomial.X
  intro n w k hk
  rw [iterate_reverse_length,Polynomial.eval_X]
  omega

theorem bounded_reverse_one (w : List Bool) : NativeLoop.iterateRaw List.reverse (true::false::w) = w.reverse := by
  simp [NativeLoop.iterateRaw,NativeLoop.splitFuel]

theorem bounded_reverse_two (w : List Bool) : NativeLoop.iterateRaw List.reverse (true::true::false::w) = w := by
  simp [NativeLoop.iterateRaw,NativeLoop.splitFuel,Function.iterate_succ_apply']

theorem bounded_reverse_missing_delimiter (n : ℕ) :
    NativeLoop.iterateRaw List.reverse (List.replicate n true) = [] := by
  have hs : NativeLoop.splitFuel (List.replicate n true) = (n,[]) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,NativeLoop.splitFuel,ih]
  unfold NativeLoop.iterateRaw
  rw [hs]
  have h := iterate_reverse_length n ([] : List Bool)
  simpa using h

/-- Iterating a native linear-time duplication routine creates an exponentially
long word. A polynomial orbit bound is therefore an essential premise. -/
theorem iterate_duplicate_length (n : ℕ) (w : List Bool) :
    (((fun u : List Bool => u++u)^[n]) w).length = 2^n*w.length := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [List.length_append,ih,pow_succ]
    ring

theorem unary_duplicate_exponential (n : ℕ) :
    (NativeLoop.iterateRaw (fun w : List Bool => w++w) (List.replicate n true ++ [false,false])).length = 2^n := by
  unfold NativeLoop.iterateRaw
  have h := NativeLoop.splitFuel_encode n [false]
  change NativeLoop.splitFuel (List.replicate n true ++ [false,false]) = (n,[false]) at h
  rw [h,iterate_duplicate_length]
  simp

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing Filter
open scoped Topology

/-- Native output length forbids unrestricted unary repetition of duplication. -/
theorem unary_duplicate_not_native_polytime : ¬ Nonempty (TM2ComputableInPolyTime
    (fun w : List Bool => w) (fun w : List Bool => w) (NativeLoop.iterateRaw (fun w => w++w))) := by
  rintro ⟨h⟩
  obtain ⟨C,d,hC,hp⟩ := tm2_polytime_output_power_bound h
  have hb (n : ℕ) : 2^n ≤ C*(n+3)^d := by
    have hh := hp (List.replicate n true ++ [false,false])
    rw [unary_duplicate_exponential] at hh
    simpa [List.length_replicate,Nat.add_assoc] using hh
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt d (r := 2) (by norm_num)
  have hlim' : Tendsto (fun n : ℕ => ((C : ℝ)*2^d)*((n:ℝ)^d/2^n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (C : ℝ)*2^d)).mul hlim
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hlim'.eventually_lt_const (show (0:ℝ)<1 by norm_num))
  let n := max B 3
  have hn : 3 ≤ n := le_max_right _ _
  have ht : 2^n ≤ C*2^d*n^d := by
    calc
      2^n ≤ C*(n+3)^d := hb n
      _ ≤ C*(2*n)^d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
      _ = C*2^d*n^d := by rw [mul_pow]; ring
  have hr : (2:ℝ)^n ≤ (C:ℝ)*2^d*(n:ℝ)^d := by exact_mod_cast ht
  have hlt := hB n (le_max_left _ _)
  have hpos : 0 < (2:ℝ)^n := by positivity
  have hge : (1:ℝ) ≤ ((C:ℝ)*2^d)*((n:ℝ)^d/2^n) := by
    rw [← mul_div_assoc,le_div_iff₀ hpos,one_mul]
    exact hr
  exact (not_lt_of_ge hge) hlt

end NextRiemannChallenge
