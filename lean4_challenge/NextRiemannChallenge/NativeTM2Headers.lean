module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.ProofSystemFoundations

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge

open Turing Turing.TM2 StateTransition

def dropOne (w : List Bool) : List Bool := w.tail
def prependBits (p w : List Bool) : List Bool := p ++ w

def opcodeClass : List Bool → List Bool
  | [] => [false,false]
  | [_] => [false,true]
  | a::b::rest => true::a::b::rest

/-- Fixed prefix: a finite sequence of pushes, leaving all input bits intact. -/
abbrev prependBitsTM (p : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := emitWord p .halt

theorem prependBits_step (p w : List Bool) :
    (prependBitsTM p).step (initList (prependBitsTM p) w) =
      some (haltList (prependBitsTM p) (prependBits p w)) := by
  change some (stepAux (emitWord p .halt) false (fun _ : Unit => w)) = _
  rw [emitWord_stepAux]
  rfl

noncomputable def prependBits_native (p : List Bool) :
    TM2ComputableInPolyTime (fun w : List Bool => w) id (prependBits p) where
  tm := prependBitsTM p
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun w := by
    change TM2OutputsInTime (prependBitsTM p) (w.map id)
      (some ((prependBits p w).map id)) ((1 : Polynomial ℕ).eval w.length)
    rw [List.map_id,List.map_id,Polynomial.eval_one]
    refine ⟨⟨1,?_⟩,le_rfl⟩
    rw [Function.iterate_one]
    exact prependBits_step p w

theorem prependBits_native_clock (p : List Bool) :
    (prependBits_native p).time = 1 := rfl

/-- One pop is safe on empty input as well. No hidden scratch remains. -/
abbrev dropOneTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := .pop () (fun _ _ => false) .halt

theorem dropOne_step (w : List Bool) :
    dropOneTM.step (initList dropOneTM w) = some (haltList dropOneTM (dropOne w)) := by
  cases w <;> rfl

noncomputable def dropOne_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) id dropOne where
  tm := dropOneTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun w := by
    change TM2OutputsInTime dropOneTM (w.map id) (some ((dropOne w).map id))
      ((1 : Polynomial ℕ).eval w.length)
    rw [List.map_id,List.map_id,Polynomial.eval_one]
    refine ⟨⟨1,?_⟩,le_rfl⟩
    rw [Function.iterate_one]
    exact dropOne_step w

theorem dropOne_native_clock : dropOne_native.time = 1 := rfl

abbrev OpcodeState := Option Bool × Option Bool

/-- Both opcode bits fit in one finite register. Successful input is restored
verbatim and marked true; empty and truncated input have separate two-bit tags. -/
abbrev opcodeClassTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := OpcodeState
  initialState := (none,none)
  m _ := .pop () (fun _ a => (a,none))
    (.branch (fun x => x.1.isSome)
      (.pop () (fun x b => (x.1,b))
        (.branch (fun x => x.2.isSome)
          (.push () (fun x => x.2.getD false)
            (.push () (fun x => x.1.getD false)
              (.push () (fun _ => true) (.load (fun _ => (none,none)) .halt))))
          (.push () (fun _ => true)
            (.push () (fun _ => false) (.load (fun _ => (none,none)) .halt)))))
      (.push () (fun _ => false)
        (.push () (fun _ => false) (.load (fun _ => (none,none)) .halt))))

theorem opcodeClass_step (w : List Bool) :
    opcodeClassTM.step (initList opcodeClassTM w) =
      some (haltList opcodeClassTM (opcodeClass w)) := by
  cases w with
  | nil => rfl
  | cons a w =>
    cases w with
    | nil => rfl
    | cons b w => rfl

noncomputable def opcodeClass_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) id opcodeClass where
  tm := opcodeClassTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun w := by
    change TM2OutputsInTime opcodeClassTM (w.map id) (some ((opcodeClass w).map id))
      ((1 : Polynomial ℕ).eval w.length)
    rw [List.map_id,List.map_id,Polynomial.eval_one]
    refine ⟨⟨1,?_⟩,le_rfl⟩
    rw [Function.iterate_one]
    exact opcodeClass_step w

theorem opcodeClass_native_clock : opcodeClass_native.time = 1 := rfl

theorem opcodeClass_empty : opcodeClass [] = [false,false] := rfl
theorem opcodeClass_truncated (b : Bool) : opcodeClass [b] = [false,true] := rfl
theorem opcodeClass_valid (a b : Bool) (w : List Bool) :
    opcodeClass (a::b::w) = true::a::b::w := rfl

end NextRiemannChallenge
