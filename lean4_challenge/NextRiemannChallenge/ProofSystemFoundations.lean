module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.ExtendedFregeCompleteness
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge

open Turing Turing.TM2

/-- Count the largest possible number of pushes during one compound statement. -/
def tm2PushCost {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Stmt Γ Λ σ → ℕ
  | .push _ _ q => tm2PushCost q + 1
  | .peek _ _ q => tm2PushCost q
  | .pop _ _ q => tm2PushCost q
  | .load _ q => tm2PushCost q
  | .branch _ q₁ q₂ => max (tm2PushCost q₁) (tm2PushCost q₂)
  | .goto _ => 0
  | .halt => 0

/-- A single compound statement increases each stack length by at most its push cost. -/
theorem tm2_stepAux_length_bound {K : Type} [DecidableEq K]
    {Γ : K → Type} {Λ σ : Type} (q : Stmt Γ Λ σ)
    (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((stepAux q v S).stk k).length ≤ (S k).length + tm2PushCost q := by
  induction q generalizing v S with
  | push j f q ih =>
    simp only [stepAux, tm2PushCost]
    apply le_trans (ih v _)
    by_cases h : k = j
    · subst k
      simp
      omega
    · simp [Function.update_of_ne h]
  | peek j f q ih =>
    simpa only [stepAux, tm2PushCost] using ih (f v (S j).head?) S
  | pop j f q ih =>
    simp only [stepAux, tm2PushCost]
    apply le_trans (ih (f v (S j).head?) _)
    by_cases h : k = j
    · subst k
      simp only [Function.update_self, List.length_tail]
      omega
    · simp [Function.update_of_ne h]
  | load f q ih =>
    simpa only [stepAux, tm2PushCost] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [stepAux, tm2PushCost]
    cases f v
    · simp only [Bool.cond_false]
      exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · simp only [Bool.cond_true]
      exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto f => simp [stepAux, tm2PushCost]
  | halt => simp [stepAux, tm2PushCost]

/-- All finite program labels have one machine-dependent uniform push bound. -/
theorem tm2_exists_step_length_bound (tm : FinTM2) :
    ∃ C : ℕ, ∀ a b : tm.Cfg, tm.step a = some b →
      ∀ k : tm.K, (b.stk k).length ≤ (a.stk k).length + C := by
  classical
  let _ : Fintype tm.Λ := tm.ΛFin
  let C := Finset.univ.sup (fun l : tm.Λ => tm2PushCost (tm.m l))
  refine ⟨C,?_⟩
  intro a b hab k
  rcases a with ⟨l,v,S⟩
  cases l with
  | none => simp [FinTM2.step, step] at hab
  | some l =>
    simp only [FinTM2.step, step] at hab
    have heq := Option.some.inj hab
    subst b
    exact (tm2_stepAux_length_bound (tm.m l) v S k).trans
      (Nat.add_le_add_left (Finset.le_sup (s:=Finset.univ)
        (f:=fun l : tm.Λ => tm2PushCost (tm.m l)) (Finset.mem_univ l)) _)

/-- Iteration of a partial transition cannot return to a configuration once it is none;
each successful round contributes at most C to the stack length. -/
theorem tm2_iterate_length_bound (tm : FinTM2) (C : ℕ)
    (hC : ∀ a b : tm.Cfg, tm.step a = some b →
      ∀ k : tm.K, (b.stk k).length ≤ (a.stk k).length+C)
    (n : ℕ) (a b : tm.Cfg)
    (h : ((fun o : Option tm.Cfg => o.bind tm.step)^[n]) (some a) = some b)
    (k : tm.K) : (b.stk k).length ≤ (a.stk k).length+C*n := by
  induction n generalizing b with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst b
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    change (((fun o : Option tm.Cfg => o.bind tm.step)^[n]) (some a)).bind tm.step = some b at h
    cases hp : ((fun o : Option tm.Cfg => o.bind tm.step)^[n]) (some a) with
    | none => rw [hp] at h; contradiction
    | some c =>
      have hs : tm.step c = some b := by rw [hp] at h; exact h
      calc
        _ ≤ (c.stk k).length + C := hC c b hs k
        _ ≤ ((a.stk k).length + C*n) + C := Nat.add_le_add_right (ih c hp) C
        _ = _ := by rw [Nat.mul_succ, Nat.add_assoc]

theorem tm2_init_length_bound (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm l).stk k).length ≤ l.length := by
  by_cases h : k = tm.k₀
  · subst k
    simp [Turing.initList]
  · simp [Turing.initList, h]

theorem tm2_halt_length (tm : FinTM2) (l' : List (tm.Γ tm.k₁)) :
    ((Turing.haltList tm l').stk tm.k₁).length = l'.length := by
  simp [Turing.haltList]

/-- Native TM2OutputsInTime entails an output length affine in input length
and the announced time budget. No bound on statement size is assumed. -/
theorem tm2_output_length_bound (tm : FinTM2) :
    ∃ C : ℕ, ∀ (l : List (tm.Γ tm.k₀)) (l' : List (tm.Γ tm.k₁)) (m : ℕ),
      TM2OutputsInTime tm l (some l') m → l'.length ≤ l.length+C*m := by
  obtain ⟨C,hC⟩ := tm2_exists_step_length_bound tm
  refine ⟨C,?_⟩
  intro l l' m h
  have hs : ((fun o : Option tm.Cfg => o.bind tm.step)^[h.steps]) (some (Turing.initList tm l)) =
      some (Turing.haltList tm l') := h.evals_in_steps
  have hb := tm2_iterate_length_bound tm C hC h.steps _ _ hs tm.k₁
  rw [tm2_halt_length] at hb
  exact hb.trans (Nat.add_le_add (tm2_init_length_bound tm l tm.k₁)
    (Nat.mul_le_mul_left C h.steps_le_m))

/-- Exact polynomial majorant for output encodings of native Mathlib polytime machines. -/
theorem tm2_polytime_encoded_output_length_bound
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : TM2ComputableInPolyTime ea eb f) :
    ∃ Q : Polynomial ℕ, ∀ x : α, (eb (f x)).length ≤ Q.eval (ea x).length := by
  obtain ⟨C,hC⟩ := tm2_output_length_bound h.tm
  refine ⟨Polynomial.X + Polynomial.C C * h.time,?_⟩
  intro x
  have hb := hC _ _ _ (h.outputsFun x)
  simpa using hb

/-- In particular for raw Boolean words, the length of the output is polynomially bounded. -/
theorem tm2_polytime_output_length_bound {f : List Bool → List Bool}
    (h : TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f) :
    ∃ Q : Polynomial ℕ, ∀ x, (f x).length ≤ Q.eval x.length :=
  tm2_polytime_encoded_output_length_bound (ea:=fun x : List Bool => x)
    (eb:=fun x : List Bool => x) (f:=f) h

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- Explicit power majorization for any native nonnegative-coefficient polynomial. -/
theorem polynomial_nat_eval_power_bound (P : Polynomial ℕ) (n : ℕ) :
    P.eval n ≤ P.eval 1 * (n+1)^P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (Nat.le_succ n) i).trans
      (Nat.pow_le_pow_right (by omega : 0 < n+1) hi'))

/-- In raw Boolean word length, polytime output size is bounded by one fixed power. -/
theorem tm2_polytime_output_power_bound {f : List Bool → List Bool}
    (h : Turing.TM2ComputableInPolyTime
      (fun x : List Bool => x) (fun x : List Bool => x) f) :
    ∃ C d : ℕ, 0 < C ∧ ∀ x, (f x).length ≤ C*(x.length+1)^d := by
  obtain ⟨P,hP⟩ := tm2_polytime_output_length_bound h
  refine ⟨P.eval 1+1,P.natDegree,by omega,?_⟩
  intro x
  exact (hP x).trans ((polynomial_nat_eval_power_bound P x.length).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _)))

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- The same fixed-power bound holds for arbitrary input and output encodings. -/
theorem tm2_polytime_encoded_output_power_bound
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : Turing.TM2ComputableInPolyTime ea eb f) :
    ∃ C d : ℕ, 0 < C ∧ ∀ x, (eb (f x)).length ≤ C*((ea x).length+1)^d := by
  obtain ⟨P,hP⟩ := tm2_polytime_encoded_output_length_bound (ea:=ea) (eb:=eb) (f:=f) h
  refine ⟨P.eval 1+1,P.natDegree,by omega,?_⟩
  intro x
  exact (hP x).trans ((polynomial_nat_eval_power_bound P (ea x).length).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _)))

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing

section

variable {K : Type} {Γ : K → Type} {Λ σ : Type} [Fintype σ] [DecidableEq (Sigma Γ)]

/-- Finite syntactic catalogue of the symbols a statement can push, evaluated
on all (finitely many) internal states. Its carrier is the genuine dependent alphabet. -/
noncomputable def stmtAlphabet : TM2.Stmt Γ Λ σ → Finset (Sigma Γ)
  | .push k f q => (Finset.univ.image fun v => Sigma.mk k (f v)) ∪ stmtAlphabet q
  | .peek _ _ q => stmtAlphabet q
  | .pop _ _ q => stmtAlphabet q
  | .load _ q => stmtAlphabet q
  | .branch _ q₁ q₂ => stmtAlphabet q₁ ∪ stmtAlphabet q₂
  | .goto _ => ∅
  | .halt => ∅

/-- Every stored symbol lies in the indicated finite dependent alphabet. -/
def StacksIn (A : Finset (Sigma Γ)) (S : ∀ k, List (Γ k)) : Prop :=
  ∀ k (x : Γ k), x ∈ S k → Sigma.mk k x ∈ A

/-- A statement cannot create a symbol beyond its push catalogue or the old stacks. -/
theorem stepAux_stacksIn [DecidableEq K] (A : Finset (Sigma Γ))
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (hq : stmtAlphabet q ⊆ A) (hS : StacksIn A S) :
    StacksIn A (TM2.stepAux q v S).stk := by
  classical
  induction q generalizing v S with
  | push k f q ih =>
    rw [TM2.stepAux]
    apply ih
    · exact Finset.subset_union_right.trans hq
    · intro j x hx
      by_cases hj : j = k
      · subst j
        rw [Function.update_self] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · apply hq
          simp [stmtAlphabet]
        · exact hS _ _ hx
      · exact hS _ _ (by simpa [Function.update_of_ne hj] using hx)
  | peek k f q ih =>
    rw [TM2.stepAux]
    exact ih _ _ hq hS
  | pop k f q ih =>
    rw [TM2.stepAux]
    apply ih _ _ hq
    intro j x hx
    by_cases hj : j = k
    · subst j
      rw [Function.update_self] at hx
      exact hS _ _ (List.mem_of_mem_tail hx)
    · exact hS _ _ (by simpa [Function.update_of_ne hj] using hx)
  | load f q ih =>
    rw [TM2.stepAux]
    exact ih _ _ hq hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    rw [TM2.stepAux]
    cases f v with
    | false => exact ih₂ _ _ (Finset.subset_union_right.trans hq) hS
    | true => exact ih₁ _ _ (Finset.subset_union_left.trans hq) hS
  | goto f => exact hS
  | halt => exact hS

end

noncomputable section

local instance (tm : FinTM2) : DecidableEq (Sigma tm.Γ) := Classical.decEq _
local instance (tm : FinTM2) : Fintype tm.σ := tm.σFin
local instance (tm : FinTM2) : Fintype tm.Λ := tm.ΛFin
local instance (tm : FinTM2) : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin

/-- One finite alphabet suffices for all input lists and all execution paths,
even when other stack symbol types in the bundled machine are infinite. -/
noncomputable def machineAlphabet (tm : FinTM2) : Finset (Sigma tm.Γ) := by
  classical
  exact (Finset.univ.image fun x : tm.Γ tm.k₀ => Sigma.mk tm.k₀ x) ∪
    (Finset.univ.biUnion fun l : tm.Λ => stmtAlphabet (tm.m l))

theorem initList_stacksIn (tm : FinTM2) (input : List (tm.Γ tm.k₀)) :
    StacksIn (machineAlphabet tm) (initList tm input).stk := by
  classical
  intro k x hx
  by_cases hk : k = tm.k₀
  · subst k
    simp [machineAlphabet]
  · simp [initList, hk] at hx

theorem machine_step_stacksIn (tm : FinTM2) {c c' : tm.Cfg}
    (hc : StacksIn (machineAlphabet tm) c.stk) (hstep : c' ∈ tm.step c) :
    StacksIn (machineAlphabet tm) c'.stk := by
  classical
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => exact False.elim (Option.not_mem_none _ hstep)
  | some l =>
    have hEq : c' = TM2.stepAux (tm.m l) v S := (Option.mem_some_iff.mp hstep).symm
    subst c'
    apply stepAux_stacksIn _ _ _ _ _ hc
    intro a ha
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, ha⟩

/-- The no-infinite-symbol-oracle invariant for the actual bundled TM2. -/
theorem machine_reaches_stacksIn (tm : FinTM2) (input : List (tm.Γ tm.k₀))
    (c : tm.Cfg) (h : TM2.Reaches tm.m (initList tm input) c) :
    StacksIn (machineAlphabet tm) c.stk := by
  induction h with
  | refl => exact initList_stacksIn tm input
  | tail _ hstep ih => exact machine_step_stacksIn tm ih hstep

/-- A machine-dependent finite set contains every stack symbol appearing in
every execution on every input, independent of input length. -/
theorem finite_reachable_symbols (tm : FinTM2) :
    ∃ A : Finset (Sigma tm.Γ), ∀ (input : List (tm.Γ tm.k₀)) (c : tm.Cfg),
      TM2.Reaches tm.m (initList tm input) c →
        ∀ k (x : tm.Γ k), x ∈ c.stk k → Sigma.mk k x ∈ A :=
  ⟨machineAlphabet tm, fun input c h => machine_reaches_stacksIn tm input c h⟩

end

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- Decode the actual least-significant-bit-first Mathlib representation. -/
def decodeNatDigits : List Bool → ℕ
  | [] => 0
  | b::bs => Nat.bit b (decodeNatDigits bs)

theorem decodeNatDigits_bits (n : ℕ) : decodeNatDigits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [decodeNatDigits]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h]; simp [decodeNatDigits,ih]

theorem natBits_injective : Function.Injective Nat.bits := by
  intro a b h
  have he := congrArg decodeNatDigits h
  simpa only [decodeNatDigits_bits] using he

/-- Each digit is preceded by true; a lone false terminates the digits.
This adds one framing bit per *binary* digit, never per numeric value. -/
def encodeBitDigits : List Bool → List Bool
  | [] => [false]
  | b::bs => true :: b :: encodeBitDigits bs

theorem encodeBitDigits_length (bs : List Bool) :
    (encodeBitDigits bs).length = 2*bs.length+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [encodeBitDigits,ih]; omega

theorem encodeBitDigits_prefix (a b xs ys : List Bool)
    (h : encodeBitDigits a ++ xs = encodeBitDigits b ++ ys) :
    a=b ∧ xs=ys := by
  induction a generalizing b xs ys with
  | nil =>
    cases b with
    | nil =>
      change false::xs = false::ys at h
      exact ⟨rfl,(List.cons.inj h).2⟩
    | cons b bs => simp [encodeBitDigits] at h
  | cons a as ih =>
    cases b with
    | nil => simp [encodeBitDigits] at h
    | cons b bs =>
      change true::a::(encodeBitDigits as++xs) = true::b::(encodeBitDigits bs++ys) at h
      have h₂ := List.cons.inj (List.cons.inj h).2
      obtain ⟨hab,hxy⟩ := ih bs xs ys h₂.2
      exact ⟨by rw [h₂.1,hab],hxy⟩

def encodeNatBinary (n : ℕ) : List Bool := encodeBitDigits n.bits

theorem encodeNatBinary_length (n : ℕ) :
    (encodeNatBinary n).length = 2*n.size+1 := by
  rw [encodeNatBinary,encodeBitDigits_length,Nat.size_eq_bits_len]

theorem encodeNatBinary_prefix (a b : ℕ) (xs ys : List Bool)
    (h : encodeNatBinary a++xs = encodeNatBinary b++ys) : a=b ∧ xs=ys := by
  obtain ⟨hb,ht⟩ := encodeBitDigits_prefix a.bits b.bits xs ys h
  exact ⟨natBits_injective hb,ht⟩

/-- Canonical self-delimiting binary prefix code for the frozen Formula.
00 is bottom, 01 is a variable followed by framed binary digits, and
10 is implication followed by two recursively framed formulas. -/
def encodeFormula : Formula → List Bool
  | .bot => [false,false]
  | .var i => false :: true :: encodeNatBinary i
  | .imp p q => true :: false :: (encodeFormula p ++ encodeFormula q)

/-- Strong prefix cancellation; in particular, no valid codeword is a strict
prefix of another. This checks the boundaries needed for proof-list encoding. -/
theorem encodeFormula_prefix (p q : Formula) (xs ys : List Bool)
    (h : encodeFormula p ++ xs = encodeFormula q ++ ys) :
    p=q ∧ xs=ys := by
  induction p generalizing q xs ys with
  | bot =>
    cases q with
    | bot => exact ⟨rfl,by simpa [encodeFormula] using h⟩
    | var i => simp [encodeFormula] at h
    | imp a b => simp [encodeFormula] at h
  | var i =>
    cases q with
    | bot => simp [encodeFormula] at h
    | var j =>
      have he : encodeNatBinary i++xs = encodeNatBinary j++ys := by
        simpa [encodeFormula] using h
      obtain ⟨hi,ht⟩ := encodeNatBinary_prefix i j xs ys he
      exact ⟨congrArg Formula.var hi,ht⟩
    | imp a b => simp [encodeFormula] at h
  | imp a b iha ihb =>
    cases q with
    | bot => simp [encodeFormula] at h
    | var i => simp [encodeFormula] at h
    | imp c d =>
      have he : encodeFormula a ++ (encodeFormula b++xs) =
          encodeFormula c ++ (encodeFormula d++ys) := by
        simpa [encodeFormula,List.append_assoc] using h
      obtain ⟨ha,ht⟩ := iha c _ _ he
      obtain ⟨hb,hxy⟩ := ihb d xs ys ht
      exact ⟨by rw [ha,hb],hxy⟩

theorem encodeFormula_injective : Function.Injective encodeFormula := by
  intro p q h
  exact (encodeFormula_prefix p q [] [] (by simpa using h)).1

/-- The exact binary index surcharge over twice the frozen formula node count. -/
def formulaIndexBits : Formula → ℕ
  | .bot => 0
  | .var i => 2*i.size+1
  | .imp p q => formulaIndexBits p+formulaIndexBits q

theorem encodeFormula_exact_length (p : Formula) :
    (encodeFormula p).length = 2*p.size+formulaIndexBits p := by
  induction p with
  | bot => rfl
  | var i => simp [encodeFormula,Formula.size,formulaIndexBits,encodeNatBinary_length]; omega
  | imp a b ia ib =>
    simp [encodeFormula,Formula.size,formulaIndexBits,ia,ib]
    omega

theorem formulaIndexBits_bound (n : ℕ) (p : Formula) (h : p.Bounded n) :
    formulaIndexBits p ≤ p.size*(2*n.size+1) := by
  induction p with
  | bot => simp [formulaIndexBits,Formula.size]
  | var i =>
    have hi : i<n := h
    have hsize := Nat.size_le_size hi.le
    simp only [formulaIndexBits,Formula.size,one_mul]
    omega
  | imp a b ia ib =>
    change a.Bounded n ∧ b.Bounded n at h
    calc
      formulaIndexBits (.imp a b) ≤ a.size*(2*n.size+1)+b.size*(2*n.size+1) :=
        Nat.add_le_add (ia h.1) (ib h.2)
      _ = (a.size+b.size)*(2*n.size+1) := (Nat.add_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by simp [Formula.size])

theorem encodeFormula_length_bound (n : ℕ) (p : Formula) (h : p.Bounded n) :
    (encodeFormula p).length ≤ p.size*(2*n.size+3) := by
  rw [encodeFormula_exact_length]
  calc
    _ ≤ 2*p.size + p.size*(2*n.size+1) := Nat.add_le_add_left (formulaIndexBits_bound n p h) _
    _ = _ := by ring

theorem nat_size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem encodeFormula_length_normalized (n : ℕ) (p : Formula)
    (h : p.Bounded n) (hn : n≤p.size) :
    (encodeFormula p).length ≤ 2*p.size^2+3*p.size := by
  have hbits := (nat_size_le_self n).trans hn
  calc
    _ ≤ p.size*(2*n.size+3) := encodeFormula_length_bound n p h
    _ ≤ p.size*(2*p.size+3) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- Raw node size alone cannot control binary bit length: large variable labels
are allowed in the frozen syntax, so normalization is a genuine prerequisite. -/
theorem encodeFormula_unbounded_variable_index (B : ℕ) :
    ∃ i : ℕ, (Formula.var i).size=1 ∧ B < (encodeFormula (.var i)).length := by
  refine ⟨2^B,rfl,?_⟩
  rw [encodeFormula_exact_length]
  simp only [Formula.size,formulaIndexBits,Nat.size_pow]
  omega

/-- Self-delimiting binary proof-list code, directly encoding the given list
without changing the frozen EF proof system or its inference rules. -/
def encodeFormulaList : List Formula → List Bool
  | [] => [false]
  | p::ps => true :: (encodeFormula p ++ encodeFormulaList ps)

theorem encodeFormulaList_prefix (a b : List Formula) (xs ys : List Bool)
    (h : encodeFormulaList a++xs = encodeFormulaList b++ys) :
    a=b ∧ xs=ys := by
  induction a generalizing b xs ys with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,by simpa [encodeFormulaList] using h⟩
    | cons p ps => simp [encodeFormulaList] at h
  | cons p ps ih =>
    cases b with
    | nil => simp [encodeFormulaList] at h
    | cons q qs =>
      have he : encodeFormula p++(encodeFormulaList ps++xs) =
          encodeFormula q++(encodeFormulaList qs++ys) := by
        simpa [encodeFormulaList,List.append_assoc] using h
      obtain ⟨hp,ht⟩ := encodeFormula_prefix p q _ _ he
      obtain ⟨hps,hxy⟩ := ih qs xs ys ht
      exact ⟨by rw [hp,hps],hxy⟩

theorem encodeFormulaList_injective : Function.Injective encodeFormulaList := by
  intro a b h
  exact (encodeFormulaList_prefix a b [] [] (by simpa using h)).1

theorem encodeFormulaList_exact_length (ps : List Formula) :
    (encodeFormulaList ps).length = 1+ps.length+(ps.map fun p => (encodeFormula p).length).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp [encodeFormulaList,ih]
    omega

theorem encodeFormulaList_length_bound (n : ℕ) (ps : List Formula)
    (h : ∀ p∈ps, p.Bounded n) :
    (encodeFormulaList ps).length ≤ 1+ps.length+(ps.map Formula.size).sum*(2*n.size+3) := by
  have hb : (ps.map fun p => (encodeFormula p).length).sum ≤
      (ps.map Formula.size).sum*(2*n.size+3) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hp := encodeFormula_length_bound n p (h p (by simp))
      have ht := ih (fun p hp => h p (by simp [hp]))
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add hp ht
  rw [encodeFormulaList_exact_length]
  exact Nat.add_le_add_left hb _

theorem efrege_binary_proof_length {n k : ℕ} {ps : List Formula}
    (h : ExtendedFrege n k ps) :
    (encodeFormulaList ps).length ≤ 1+ps.length+(ps.map Formula.size).sum*(2*k.size+3) :=
  encodeFormulaList_length_bound k ps h.bounds.2

/-- Optional proof certificate metadata: both EF bounds are encoded in binary. -/
def encodeEFRecord (n k : ℕ) (ps : List Formula) : List Bool :=
  encodeNatBinary n ++ encodeNatBinary k ++ encodeFormulaList ps

theorem encodeEFRecord_injective (n k n' k' : ℕ) (ps qs : List Formula)
    (h : encodeEFRecord n k ps = encodeEFRecord n' k' qs) :
    n=n' ∧ k=k' ∧ ps=qs := by
  have h₁ : encodeNatBinary n ++ (encodeNatBinary k++encodeFormulaList ps) =
      encodeNatBinary n' ++ (encodeNatBinary k'++encodeFormulaList qs) := by
    simpa [encodeEFRecord,List.append_assoc] using h
  obtain ⟨hn,ht⟩ := encodeNatBinary_prefix n n' _ _ h₁
  obtain ⟨hk,hp⟩ := encodeNatBinary_prefix k k' _ _ ht
  exact ⟨hn,hk,encodeFormulaList_injective hp⟩

theorem encodeEFRecord_exact_length (n k : ℕ) (ps : List Formula) :
    (encodeEFRecord n k ps).length =
      2*n.size+1 + (2*k.size+1) + (encodeFormulaList ps).length := by
  simp [encodeEFRecord,encodeNatBinary_length,Nat.add_assoc]

theorem efrege_binary_record_length {n k : ℕ} {ps : List Formula}
    (h : ExtendedFrege n k ps) :
    (encodeEFRecord n k ps).length ≤
      2*n.size+1+(2*k.size+1)+(1+ps.length+(ps.map Formula.size).sum*(2*k.size+3)) := by
  rw [encodeEFRecord_exact_length]
  exact Nat.add_le_add_left (efrege_binary_proof_length h) _

theorem efrege_context_index_le_length {n k : ℕ} {ps : List Formula}
    (h : ExtendedFrege n k ps) : k≤n+ps.length := by
  induction h with
  | nil => simp
  | frege _ _ _ ih => simp only [List.length_cons]; omega
  | extend _ _ ih => simp only [List.length_cons]; omega

theorem formula_size_at_least_one (p : Formula) : 1≤p.size := by
  cases p with
  | var _ => simp [Formula.size]
  | bot => simp [Formula.size]
  | imp p q => simp only [Formula.size]; omega

theorem formula_list_length_le_symbols (ps : List Formula) :
    ps.length ≤ (ps.map Formula.size).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      have hp := formula_size_at_least_one p
      omega

theorem efrege_binary_record_polynomial_bound {n k : ℕ} {ps : List Formula}
    (h : ExtendedFrege n k ps) :
    let S := (ps.map Formula.size).sum
    (encodeEFRecord n k ps).length ≤ 2*S*(n+S)+4*n+6*S+3 := by
  dsimp only
  let S := (ps.map Formula.size).sum
  have hn := nat_size_le_self n
  have hl : ps.length≤S := formula_list_length_le_symbols ps
  have hk : k.size≤n+S :=
    (nat_size_le_self k).trans (le_trans (efrege_context_index_le_length h)
      (Nat.add_le_add_left hl n))
  calc
    _ ≤ 2*n.size+1+(2*k.size+1)+(1+ps.length+S*(2*k.size+3)) :=
      efrege_binary_record_length h
    _ ≤ 2*n+1+(2*(n+S)+1)+(1+S+S*(2*(n+S)+3)) := by gcongr
    _ = _ := by ring

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- Read framed binary digits, stopping at the first framing terminator. -/
def decodeBitDigits : List Bool → Option (List Bool × List Bool)
  | false::rest => some ([],rest)
  | true::b::rest => do
      let (bs,tail) ← decodeBitDigits rest
      pure (b::bs,tail)
  | _ => none

theorem decodeBitDigits_roundtrip (bs tail : List Bool) :
    decodeBitDigits (encodeBitDigits bs++tail) = some (bs,tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [encodeBitDigits,decodeBitDigits,ih]

theorem decodeBitDigits_sound (input bs tail : List Bool)
    (h : decodeBitDigits input = some (bs,tail)) :
    input=encodeBitDigits bs++tail := by
  cases input with
  | nil => simp [decodeBitDigits] at h
  | cons a rest =>
    cases a with
    | false =>
      simp [decodeBitDigits] at h
      obtain ⟨h₁,h₂⟩ := h
      subst bs
      subst tail
      rfl
    | true =>
      cases rest with
      | nil => simp [decodeBitDigits] at h
      | cons b rest =>
        cases he : decodeBitDigits rest with
        | none => simp [decodeBitDigits,he] at h
        | some pair =>
          obtain ⟨ds,r⟩ := pair
          simp [decodeBitDigits,he] at h
          obtain ⟨h₁,h₂⟩ := h
          subst bs
          subst tail
          have hr := decodeBitDigits_sound rest ds r he
          simp [encodeBitDigits,hr]
termination_by input.length

def decodeNatBinaryPrefix (input : List Bool) : Option (ℕ × List Bool) := do
  let (bs,tail) ← decodeBitDigits input
  let n := decodeNatDigits bs
  if n.bits=bs then pure (n,tail) else none

theorem decodeNatBinaryPrefix_roundtrip (n : ℕ) (tail : List Bool) :
    decodeNatBinaryPrefix (encodeNatBinary n++tail) = some (n,tail) := by
  simp [decodeNatBinaryPrefix,encodeNatBinary,decodeBitDigits_roundtrip,decodeNatDigits_bits]

/-- Noncanonical leading zero representations are rejected by the equality
check against actual Nat.bits, so successful parsing implies the exact code. -/
theorem decodeNatBinaryPrefix_sound (input tail : List Bool) (n : ℕ)
    (h : decodeNatBinaryPrefix input = some (n,tail)) :
    input=encodeNatBinary n++tail := by
  cases he : decodeBitDigits input with
  | none => simp [decodeNatBinaryPrefix,he] at h
  | some pair =>
    obtain ⟨bs,r⟩ := pair
    by_cases hb : (decodeNatDigits bs).bits=bs
    · simp [decodeNatBinaryPrefix,he,hb] at h
      obtain ⟨hn,ht⟩ := h
      subst n
      subst tail
      simpa [encodeNatBinary,hb] using decodeBitDigits_sound input bs r he
    · simp [decodeNatBinaryPrefix,he,hb] at h

/-- A total, fuel-bounded prefix parser for the exact frozen binary grammar. -/
def decodeFormulaPrefix : ℕ → List Bool → Option (Formula × List Bool)
  | 0,_ => none
  | _+1,false::false::tail => some (.bot,tail)
  | _+1,false::true::rest => do
      let (n,tail) ← decodeNatBinaryPrefix rest
      pure (.var n,tail)
  | fuel+1,true::false::rest => do
      let (p,rest') ← decodeFormulaPrefix fuel rest
      let (q,tail) ← decodeFormulaPrefix fuel rest'
      pure (.imp p q,tail)
  | _+1,_ => none

theorem decodeFormulaPrefix_roundtrip (p : Formula) (fuel : ℕ) (tail : List Bool)
    (hf : p.size ≤ fuel) :
    decodeFormulaPrefix fuel (encodeFormula p++tail) = some (p,tail) := by
  induction p generalizing fuel tail with
  | bot =>
    cases fuel with
    | zero => simp [Formula.size] at hf
    | succ fuel => rfl
  | var i =>
    cases fuel with
    | zero => simp [Formula.size] at hf
    | succ fuel => simp [decodeFormulaPrefix,encodeFormula,decodeNatBinaryPrefix_roundtrip]
  | imp p q ihp ihq =>
    cases fuel with
    | zero => simp [Formula.size] at hf
    | succ fuel =>
      simp only [Formula.size] at hf
      have hp : p.size ≤ fuel := by omega
      have hq : q.size ≤ fuel := by omega
      simp [decodeFormulaPrefix,encodeFormula,List.append_assoc,
        ihp fuel (encodeFormula q++tail) hp,ihq fuel tail hq]

theorem decodeFormulaPrefix_sound (fuel : ℕ) (input tail : List Bool) (p : Formula)
    (h : decodeFormulaPrefix fuel input = some (p,tail)) :
    input=encodeFormula p++tail := by
  induction fuel generalizing input p tail with
  | zero => simp [decodeFormulaPrefix] at h
  | succ fuel ih =>
    cases input with
    | nil => simp [decodeFormulaPrefix] at h
    | cons a rest =>
      cases rest with
      | nil => cases a <;> simp [decodeFormulaPrefix] at h
      | cons b rest =>
        cases a with
        | false =>
          cases b with
          | false =>
            simp [decodeFormulaPrefix] at h
            obtain ⟨hp,ht⟩ := h
            subst p
            subst tail
            rfl
          | true =>
            cases he : decodeNatBinaryPrefix rest with
            | none => simp [decodeFormulaPrefix,he] at h
            | some pair =>
              obtain ⟨n,r⟩ := pair
              simp [decodeFormulaPrefix,he] at h
              obtain ⟨hp,ht⟩ := h
              subst p
              subst tail
              simp [encodeFormula,decodeNatBinaryPrefix_sound rest r n he]
        | true =>
          cases b with
          | true => simp [decodeFormulaPrefix] at h
          | false =>
            cases he : decodeFormulaPrefix fuel rest with
            | none => simp [decodeFormulaPrefix,he] at h
            | some pair =>
              obtain ⟨p₁,r₁⟩ := pair
              cases he₂ : decodeFormulaPrefix fuel r₁ with
              | none => simp [decodeFormulaPrefix,he,he₂] at h
              | some pair₂ =>
                obtain ⟨p₂,r₂⟩ := pair₂
                simp [decodeFormulaPrefix,he,he₂] at h
                obtain ⟨hp,ht⟩ := h
                subst p
                subst tail
                rw [ih rest r₁ p₁ he, ih r₁ r₂ p₂ he₂]
                simp [encodeFormula,List.append_assoc]

/-- No external fuel choice is necessary: the encoded bit length dominates
formula node size. The exact decoder rejects all trailing bits. -/
def decodeFormula (input : List Bool) : Option Formula :=
  match decodeFormulaPrefix input.length input with
  | some (p,[]) => some p
  | _ => none

theorem decodeFormula_roundtrip (p : Formula) :
    decodeFormula (encodeFormula p) = some p := by
  have hs : p.size ≤ (encodeFormula p).length := by
    rw [encodeFormula_exact_length]
    omega
  have h := decodeFormulaPrefix_roundtrip p (encodeFormula p).length [] hs
  simp only [List.append_nil] at h
  simp [decodeFormula,h]

theorem decodeFormula_sound (input : List Bool) (p : Formula)
    (h : decodeFormula input = some p) : input=encodeFormula p := by
  cases he : decodeFormulaPrefix input.length input with
  | none => simp [decodeFormula,he] at h
  | some pair =>
    obtain ⟨q,r⟩ := pair
    cases r with
    | cons b rs => simp [decodeFormula,he] at h
    | nil =>
      simp [decodeFormula,he] at h
      subst p
      have hs := decodeFormulaPrefix_sound input.length input [] q he
      simpa using hs

theorem decodeFormula_iff (input : List Bool) (p : Formula) :
    decodeFormula input = some p ↔ input=encodeFormula p :=
  ⟨decodeFormula_sound input p,fun h => h.symm ▸ decodeFormula_roundtrip p⟩

end NextRiemannChallenge

namespace NextRiemannChallenge

theorem nat_size_add_max_bound (a b : ℕ) :
    (a+b).size ≤ max a.size b.size+1 := by
  apply Nat.size_le.mpr
  have ha : a < 2^(max a.size b.size) :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2^(max a.size b.size) :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [pow_succ]
  omega

theorem efrege_context_bit_width_bound {n k : ℕ} {ps : List Formula}
    (h : ExtendedFrege n k ps) :
    k.size≤n.size+(ps.map Formula.size).sum+1 := by
  let S := (ps.map Formula.size).sum
  have hk : k≤n+S :=
    (efrege_context_index_le_length h).trans
      (Nat.add_le_add_left (formula_list_length_le_symbols ps) n)
  calc
    _ ≤ (n+S).size := Nat.size_le_size hk
    _ ≤ max n.size S.size+1 := nat_size_add_max_bound n S
    _ ≤ _ := by
      have hs := nat_size_le_self S
      omega

/-- The entire certificate record has polynomial bit length in the symbol sum
and the actual binary width of the initial context bound, not its numeric value. -/
theorem efrege_binary_record_bit_width_bound {n k : ℕ} {ps : List Formula}
    (h : ExtendedFrege n k ps) :
    let S := (ps.map Formula.size).sum
    (encodeEFRecord n k ps).length ≤ 2*S*(n.size+S)+4*n.size+8*S+5 := by
  dsimp only
  let S := (ps.map Formula.size).sum
  have hl : ps.length≤S := formula_list_length_le_symbols ps
  have hk : k.size≤n.size+S+1 := efrege_context_bit_width_bound h
  calc
    _ ≤ 2*n.size+1+(2*k.size+1)+(1+ps.length+S*(2*k.size+3)) :=
      efrege_binary_record_length h
    _ ≤ 2*n.size+1+(2*(n.size+S+1)+1)+(1+S+S*(2*(n.size+S+1)+3)) := by gcongr
    _ = _ := by ring

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- The native interface accepts arbitrary encoders; an empty encoding conveys no information.
This machine is genuine but deliberately not a valid complexity measure for these domains. -/
noncomputable def emptyEncodingMachine {α β : Type} (f : α → β) :
    Turing.TM2ComputableInPolyTime (fun _ : α => ([] : List Bool))
      (fun _ : β => ([] : List Bool)) f where
  tm := Turing.idComputer Bool
  inputAlphabet := Equiv.cast rfl
  outputAlphabet := Equiv.cast rfl
  time := 1
  outputsFun _ :=
    { steps := 1
      evals_in_steps := rfl
      steps_le_m := by simp }

theorem empty_encoding_accepts_every_function {α β : Type} (f : α → β) :
    Nonempty (Turing.TM2ComputableInPolyTime (fun _ : α => ([] : List Bool))
      (fun _ : β => ([] : List Bool)) f) := ⟨emptyEncodingMachine f⟩

theorem empty_bit_encoding_not_injective :
    ¬ Function.Injective (fun _ : List Bool => ([] : List Bool)) := by
  intro h
  have he : ([] : List Bool) = [true] := h rfl
  cases he

end NextRiemannChallenge

namespace NextRiemannChallenge

deriving instance DecidableEq for Formula

/-- Structural, executable recognition of the three frozen Hilbert schemas. -/
def checkAx1 : Formula → Bool
  | .imp p (.imp _ r) => decide (p = r)
  | _ => false

def checkAx2 : Formula → Bool
  | .imp (.imp p (.imp q r)) (.imp (.imp p' q') (.imp p'' r')) =>
      decide (p = p' ∧ p = p'' ∧ q = q' ∧ r = r')
  | _ => false

def checkAx3 : Formula → Bool
  | .imp (.imp (.imp p .bot) (.imp q .bot)) (.imp q' p') =>
      decide (p = p' ∧ q = q')
  | _ => false

theorem checkAx1_iff (f : Formula) : checkAx1 f = true ↔
    ∃ p q : Formula, f = p.imp (q.imp p) := by
  cases f with
  | bot => simp [checkAx1]
  | var i => simp [checkAx1]
  | imp p t =>
    cases t <;> simp [checkAx1, Formula.imp.injEq, and_comm, eq_comm]

theorem checkAx2_iff (f : Formula) : checkAx2 f = true ↔
    ∃ p q r : Formula, f = (p.imp (q.imp r)).imp ((p.imp q).imp (p.imp r)) := by
  constructor
  · intro h
    unfold checkAx2 at h
    split at h
    next p q r p' q' p'' r' =>
      simp only [decide_eq_true_eq] at h
      obtain ⟨h₁,h₂,h₃,h₄⟩ := h
      subst p'; subst p''; subst q'; subst r'
      exact ⟨p,q,r,rfl⟩
    next => simp at h
  · rintro ⟨p,q,r,rfl⟩
    simp [checkAx2]

theorem checkAx3_iff (f : Formula) : checkAx3 f = true ↔
    ∃ p q : Formula, f = (p.neg.imp q.neg).imp (q.imp p) := by
  constructor
  · intro h
    unfold checkAx3 at h
    split at h
    next p q q' p' =>
      simp only [decide_eq_true_eq] at h
      obtain ⟨h₁,h₂⟩ := h
      subst p'; subst q'
      exact ⟨p,q,rfl⟩
    next => simp at h
  · rintro ⟨p,q,rfl⟩
    simp [checkAx3, Formula.neg]

/-- MP recognition only uses earlier lines (the frozen list is newest first). -/
def checkMP (Γ : List Formula) (p : Formula) : Bool :=
  Γ.any (fun q => decide (q.imp p ∈ Γ))

theorem checkMP_iff (Γ : List Formula) (p : Formula) : checkMP Γ p = true ↔
    ∃ q ∈ Γ, q.imp p ∈ Γ := by
  simp [checkMP, List.any_eq_true]

def checkFregeRule (Γ : List Formula) (p : Formula) : Bool :=
  checkAx1 p || checkAx2 p || checkAx3 p || checkMP Γ p

theorem checkFregeRule_iff (Γ : List Formula) (p : Formula) :
    checkFregeRule Γ p = true ↔ FregeRule Γ p := by
  simp only [checkFregeRule, Bool.or_eq_true, checkAx1_iff, checkAx2_iff,
    checkAx3_iff, checkMP_iff]
  constructor
  · rintro (((⟨a,b,rfl⟩ | ⟨a,b,c,rfl⟩) | ⟨a,b,rfl⟩) | ⟨q,hq,hqp⟩)
    · exact .ax1 a b
    · exact .ax2 a b c
    · exact .ax3 a b
    · exact .mp hq hqp
  · intro h
    cases h with
    | ax1 a b => exact Or.inl (Or.inl (Or.inl ⟨a,b,rfl⟩))
    | ax2 a b c => exact Or.inl (Or.inl (Or.inr ⟨a,b,c,rfl⟩))
    | ax3 a b => exact Or.inl (Or.inr ⟨a,b,rfl⟩)
    | @mp a b ha hab => exact Or.inr ⟨a,ha,hab⟩

def checkPlainFrege : List Formula → Bool
  | [] => true
  | p :: Γ => checkPlainFrege Γ && checkFregeRule Γ p

theorem checkPlainFrege_iff (Γ : List Formula) :
    checkPlainFrege Γ = true ↔ PlainFrege Γ := by
  induction Γ with
  | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | cons p Γ ih =>
    simp only [checkPlainFrege, Bool.and_eq_true, ih, checkFregeRule_iff]
    exact ⟨fun h => .frege h.1 h.2, fun h => by cases h with | frege h₁ h₂ => exact ⟨h₁,h₂⟩⟩

/-- A total executable semantic proof output on *parsed* candidates.
Its native bit-machine implementation and time theorem are separate obligations. -/
def parsedProofOutput (p : Formula) (Γ : List Formula) : Formula :=
  if checkPlainFrege Γ && decide (p ∈ Γ) then p else Formula.bot.imp Formula.bot

theorem parsedProofOutput_sound (p : Formula) (Γ : List Formula) :
    (parsedProofOutput p Γ).Tautology := by
  unfold parsedProofOutput
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq, checkPlainFrege_iff] at h
    exact efrege_sound (plainFrege_to_efProof h.1 h.2)
  · intro v h; exact h

theorem parsedProofOutput_complete (p : Formula) (h : p.Tautology) :
    ∃ Γ : List Formula, parsedProofOutput p Γ = p := by
  obtain ⟨Γ, hΓ, hp⟩ := plainFrege_complete p h
  exact ⟨Γ, by simp [parsedProofOutput, (checkPlainFrege_iff Γ).2 hΓ, hp]⟩

theorem checkPlainFrege_reject_bottom : checkPlainFrege [.bot] = false := by decide

theorem checkPlainFrege_accept_axiom :
    checkPlainFrege [Formula.bot.imp ((Formula.var 0).imp Formula.bot)] = true := by decide

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- Formula-list parser with separate line and formula recursion budgets. -/
def decodeFormulaListPrefix (formulaFuel : ℕ) : ℕ → List Bool → Option (List Formula × List Bool)
  | 0, _ => none
  | _+1, false::rest => some ([],rest)
  | fuel+1, true::rest => do
      let (p, more) ← decodeFormulaPrefix formulaFuel rest
      let (ps, tail) ← decodeFormulaListPrefix formulaFuel fuel more
      pure (p::ps,tail)
  | _+1, [] => none

theorem decodeFormulaListPrefix_roundtrip (ps : List Formula) (formulaFuel lineFuel : ℕ)
    (tail : List Bool) (hf : ∀ p ∈ ps, p.size ≤ formulaFuel) (hl : ps.length < lineFuel) :
    decodeFormulaListPrefix formulaFuel lineFuel (encodeFormulaList ps ++ tail) = some (ps,tail) := by
  induction ps generalizing lineFuel tail with
  | nil =>
    cases lineFuel with
    | zero => simp at hl
    | succ k => rfl
  | cons p ps ih =>
    cases lineFuel with
    | zero => simp at hl
    | succ k =>
      have hp := hf p (by simp)
      have hps : ∀ q ∈ ps, q.size ≤ formulaFuel := fun q hq => hf q (by simp [hq])
      have hk : ps.length < k := by simpa using hl
      simp [decodeFormulaListPrefix, encodeFormulaList, List.append_assoc,
        decodeFormulaPrefix_roundtrip p formulaFuel (encodeFormulaList ps ++ tail) hp,
        ih k tail hps hk]

theorem decodeFormulaListPrefix_sound (formulaFuel lineFuel : ℕ) (input tail : List Bool)
    (ps : List Formula) (h : decodeFormulaListPrefix formulaFuel lineFuel input = some (ps,tail)) :
    input = encodeFormulaList ps ++ tail := by
  induction lineFuel generalizing input tail ps with
  | zero => simp [decodeFormulaListPrefix] at h
  | succ k ih =>
    cases input with
    | nil => simp [decodeFormulaListPrefix] at h
    | cons b rest =>
      cases b with
      | false =>
        simp [decodeFormulaListPrefix] at h
        obtain ⟨hps,ht⟩ := h
        subst ps; subst tail; rfl
      | true =>
        cases hf : decodeFormulaPrefix formulaFuel rest with
        | none => simp [decodeFormulaListPrefix,hf] at h
        | some pair =>
          obtain ⟨p,more⟩ := pair
          cases hl : decodeFormulaListPrefix formulaFuel k more with
          | none => simp [decodeFormulaListPrefix,hf,hl] at h
          | some pair =>
            obtain ⟨qs,r⟩ := pair
            simp [decodeFormulaListPrefix,hf,hl] at h
            obtain ⟨hps,ht⟩ := h
            subst ps; subst tail
            rw [decodeFormulaPrefix_sound formulaFuel rest more p hf, ih more r qs hl]
            simp [encodeFormulaList,List.append_assoc]

def encodePlainCertificate (p : Formula) (Γ : List Formula) : List Bool :=
  encodeFormula p ++ encodeFormulaList Γ

theorem encodePlainCertificate_injective {p q : Formula} {Γ Δ : List Formula}
    (h : encodePlainCertificate p Γ = encodePlainCertificate q Δ) : p=q ∧ Γ=Δ := by
  obtain ⟨hp,hΓ⟩ := encodeFormula_prefix p q (encodeFormulaList Γ) (encodeFormulaList Δ) h
  exact ⟨hp,encodeFormulaList_injective hΓ⟩

theorem formula_mem_list_size_le_encoding (Γ : List Formula) (q : Formula) (h : q ∈ Γ) :
    q.size ≤ (encodeFormulaList Γ).length := by
  induction Γ with
  | nil => simp at h
  | cons p Γ ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [encodeFormulaList, encodeFormula_exact_length]
      omega
    · have ht := ih h
      simp [encodeFormulaList]
      omega

/-- Total raw-bit parser of the explicit conclusion and the backwards Frege trace.
Every malformed input, including trailing data, returns none. -/
def decodePlainCertificate (w : List Bool) : Option (Formula × List Formula) := do
  let (p,tail) ← decodeFormulaPrefix w.length w
  let (Γ,rest) ← decodeFormulaListPrefix w.length w.length tail
  if rest.isEmpty then pure (p,Γ) else none

theorem decodePlainCertificate_roundtrip (p : Formula) (Γ : List Formula) :
    decodePlainCertificate (encodePlainCertificate p Γ) = some (p,Γ) := by
  let w := encodePlainCertificate p Γ
  have hp : p.size ≤ w.length := by
    simp [w,encodePlainCertificate,encodeFormula_exact_length]
    omega
  have hΓ : ∀ q ∈ Γ, q.size ≤ w.length := by
    intro q hq
    have h := formula_mem_list_size_le_encoding Γ q hq
    simp [w,encodePlainCertificate]
    omega
  have hlen : Γ.length < w.length := by
    simp [w,encodePlainCertificate,encodeFormulaList_exact_length]
    omega
  have h := decodeFormulaPrefix_roundtrip p w.length (encodeFormulaList Γ) hp
  change decodeFormulaPrefix w.length w = some (p,encodeFormulaList Γ) at h
  have hh := decodeFormulaListPrefix_roundtrip Γ w.length w.length [] hΓ hlen
  simp only [List.append_nil] at hh
  change decodePlainCertificate w = some (p,Γ)
  simp [decodePlainCertificate,h,hh]

theorem decodePlainCertificate_sound (w : List Bool) (p : Formula) (Γ : List Formula)
    (h : decodePlainCertificate w = some (p,Γ)) : w = encodePlainCertificate p Γ := by
  cases h₁ : decodeFormulaPrefix w.length w with
  | none => simp [decodePlainCertificate,h₁] at h
  | some pair =>
    obtain ⟨q,tail⟩ := pair
    cases h₂ : decodeFormulaListPrefix w.length w.length tail with
    | none => simp [decodePlainCertificate,h₁,h₂] at h
    | some pair =>
      obtain ⟨Δ,rest⟩ := pair
      cases rest with
      | cons b bs => simp [decodePlainCertificate,h₁,h₂] at h
      | nil =>
        simp [decodePlainCertificate,h₁,h₂] at h
        obtain ⟨hp,hΓ⟩ := h
        subst p; subst Γ
        rw [decodeFormulaPrefix_sound w.length w tail q h₁,
          decodeFormulaListPrefix_sound w.length w.length tail [] Δ h₂]
        simp [encodePlainCertificate]

theorem decodePlainCertificate_iff (w : List Bool) (p : Formula) (Γ : List Formula) :
    decodePlainCertificate w = some (p,Γ) ↔ w = encodePlainCertificate p Γ :=
  ⟨decodePlainCertificate_sound w p Γ, fun h => h.symm ▸ decodePlainCertificate_roundtrip p Γ⟩

/-- Executable, total candidate function on every raw bit word.
No uniform native TM2 runtime is claimed by this definition. -/
def rawFregeCandidate (w : List Bool) : Formula :=
  match decodePlainCertificate w with
  | none => Formula.bot.imp Formula.bot
  | some (p,Γ) => parsedProofOutput p Γ

theorem rawFregeCandidate_sound (w : List Bool) : (rawFregeCandidate w).Tautology := by
  unfold rawFregeCandidate
  split
  · intro v h; exact h
  · exact parsedProofOutput_sound _ _

theorem rawFregeCandidate_complete (p : Formula) (h : p.Tautology) :
    ∃ w : List Bool, rawFregeCandidate w = p := by
  obtain ⟨Γ,hΓ⟩ := parsedProofOutput_complete p h
  exact ⟨encodePlainCertificate p Γ, by simp [rawFregeCandidate,decodePlainCertificate_roundtrip,hΓ]⟩

theorem rawFregeCandidate_empty : rawFregeCandidate [] = Formula.bot.imp Formula.bot := by decide

theorem rawFregeCandidate_invalid_bottom :
    rawFregeCandidate (encodePlainCertificate Formula.bot [Formula.bot]) = Formula.bot.imp Formula.bot := by
  simp [rawFregeCandidate,decodePlainCertificate_roundtrip,parsedProofOutput,checkPlainFrege_reject_bottom]

theorem rawFregeCandidate_valid_axiom :
    rawFregeCandidate (encodePlainCertificate (Formula.bot.imp ((Formula.var 0).imp Formula.bot))
      [Formula.bot.imp ((Formula.var 0).imp Formula.bot)]) = Formula.bot.imp ((Formula.var 0).imp Formula.bot) := by
  simp [rawFregeCandidate,decodePlainCertificate_roundtrip,parsedProofOutput,checkPlainFrege_accept_axiom]

end NextRiemannChallenge

namespace NextRiemannChallenge

theorem decodeFormula_reject_unused_tag : decodeFormula [true,true] = none := by decide

theorem decodeNatBinaryPrefix_reject_noncanonical_zero :
    decodeNatBinaryPrefix [true,false,false] = none := by decide

theorem decodePlainCertificate_reject_trailing :
    decodePlainCertificate (encodePlainCertificate Formula.bot [] ++ [true]) = none := by decide

end NextRiemannChallenge

namespace NextRiemannChallenge

open Turing

/-- Polynomials with natural coefficients are monotone on natural inputs. -/
theorem natPolynomial_eval_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b hab
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp hab) (hq hab)
  | monomial d c =>
    intro a b hab
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab d)

/-- Any polynomial bound on proof lengths by encoded conclusion length yields
polynomial length simulation of a sound native polynomial-time competitor.
This is a conditional transfer, not the assertion that such a system exists. -/
theorem polybounded_proofs_simulate_native
    (encode : Formula → List Bool) (P Q : List Bool → Formula)
    (hP : ∃ B : Polynomial ℕ, ∀ p : Formula, p.Tautology →
      ∃ w : List Bool, P w = p ∧ w.length ≤ B.eval (encode p).length)
    (hQ : ∀ w : List Bool, (Q w).Tautology)
    (hQt : TM2ComputableInPolyTime (fun w : List Bool => w) encode Q) :
    ∃ B : Polynomial ℕ, ∀ w : List Bool,
      ∃ v : List Bool, P v = Q w ∧ v.length ≤ B.eval w.length := by
  obtain ⟨B, hB⟩ := hP
  obtain ⟨L, hL⟩ := tm2_polytime_encoded_output_length_bound hQt
  refine ⟨B.comp L, fun w => ?_⟩
  obtain ⟨v, hv, hlen⟩ := hB (Q w) (hQ w)
  exact ⟨v, hv, by rw [Polynomial.eval_comp]; exact hlen.trans (natPolynomial_eval_monotone B (hL w))⟩

/-- A native polynomial-time proof translation in particular gives polynomial
length simulation, including malformed input words. -/
theorem native_translation_implies_length_simulation
    (P Q : List Bool → Formula) (f : List Bool → List Bool)
    (hf : ∀ w : List Bool, P (f w) = Q w)
    (ht : TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w) f) :
    ∃ B : Polynomial ℕ, ∀ w : List Bool,
      ∃ v : List Bool, P v = Q w ∧ v.length ≤ B.eval w.length := by
  obtain ⟨B, hB⟩ := tm2_polytime_output_length_bound ht
  exact ⟨B, fun w => ⟨f w, hf w, hB w⟩⟩

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing

/-- Conditional hierarchy at the level of a class of candidate functions.
No existence of a member of that class is asserted by this result. -/
theorem no_length_optimal_implies_no_polybounded
    (encode : Formula → List Bool) (S : (List Bool → Formula) → Prop)
    (hS : ∀ Q, S Q → (∀ w, (Q w).Tautology) ∧
      Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) encode Q))
    (hNo : ¬ ∃ P, S P ∧ ∀ Q, S Q → ∃ B : Polynomial ℕ, ∀ w : List Bool,
      ∃ v : List Bool, P v = Q w ∧ v.length ≤ B.eval w.length) :
    ¬ ∃ P, S P ∧ ∃ B : Polynomial ℕ, ∀ p : Formula, p.Tautology →
      ∃ w : List Bool, P w = p ∧ w.length ≤ B.eval (encode p).length := by
  rintro ⟨P,hP,hbound⟩
  apply hNo
  refine ⟨P,hP,?_⟩
  intro Q hQ
  obtain ⟨hs,⟨ht⟩⟩ := hS Q hQ
  exact polybounded_proofs_simulate_native encode P Q hbound hs ht

/-- Native polynomial translation implies length simulation, and hence
lack of a length-optimal member rules out a native p-optimal member. -/
theorem no_length_optimal_implies_no_native_poptimal
    (S : (List Bool → Formula) → Prop)
    (hNo : ¬ ∃ P, S P ∧ ∀ Q, S Q → ∃ B : Polynomial ℕ, ∀ w : List Bool,
      ∃ v : List Bool, P v = Q w ∧ v.length ≤ B.eval w.length) :
    ¬ ∃ P, S P ∧ ∀ Q, S Q → ∃ f : List Bool → List Bool,
      Nonempty (TM2ComputableInPolyTime (fun w : List Bool => w) (fun w : List Bool => w) f) ∧
      ∀ w : List Bool, P (f w) = Q w := by
  rintro ⟨P,hP,hsim⟩
  apply hNo
  refine ⟨P,hP,?_⟩
  intro Q hQ
  obtain ⟨f,⟨ht⟩,hf⟩ := hsim Q hQ
  exact native_translation_implies_length_simulation P Q f hf ht

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing StateTransition
open Turing.TM2

abbrev ConstWordStmt := Turing.TM2.Stmt (fun _ : Unit => Bool) Unit Bool
abbrev ConstWordCfg := Turing.TM2.Cfg (fun _ : Unit => Bool) Unit Bool

/-- Construct a finite push sequence in reverse execution order, ending in q. -/
def emitWord (w : List Bool) (q : ConstWordStmt) : ConstWordStmt :=
  w.foldl (fun r b => .push () (fun _ => b) r) q

theorem emitWord_stepAux (w : List Bool) (q : ConstWordStmt) (v : Bool)
    (s : Unit → List Bool) :
    Turing.TM2.stepAux (emitWord w q) v s =
      Turing.TM2.stepAux q v (fun _ => w ++ s ()) := by
  induction w generalizing q s with
  | nil =>
    have hs : (fun _ : Unit => ([] : List Bool) ++ s ()) = s := by
      funext k; cases k; rfl
    simp only [emitWord, List.foldl_nil, hs]
  | cons b bs ih =>
    simp only [emitWord, List.foldl_cons]
    change Turing.TM2.stepAux (emitWord bs (.push () (fun _ => b) q)) v s = _
    rw [ih]
    simp only [Turing.TM2.stepAux]
    congr 1

/-- A real native finite TM2: erase every input bit, then emit a fixed word. -/
abbrev constWordTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := .pop () (fun _ o => o.isSome)
      (.branch id (.goto fun _ => ()) (emitWord w .halt))

def constWordRunning (w l : List Bool) (v : Bool) : (constWordTM w).Cfg :=
  ⟨some (), v, fun _ => l⟩

theorem constWord_step_cons (w : List Bool) (b : Bool) (l : List Bool) (v : Bool) :
    (constWordTM w).step (constWordRunning w (b :: l) v) =
      some (constWordRunning w l true) := by
  change some (Turing.TM2.stepAux
    (.pop () (fun _ o => o.isSome) (.branch id (.goto fun _ => ()) (emitWord w .halt)))
    v (fun _ => b :: l)) = _
  simp only [Turing.TM2.stepAux, List.head?_cons, Option.isSome_some, List.tail_cons,
    id_eq, Bool.cond_true, constWordRunning]
  congr 2

theorem constWord_step_nil (w : List Bool) (v : Bool) :
    (constWordTM w).step (constWordRunning w [] v) =
      some (haltList (constWordTM w) w) := by
  change some (Turing.TM2.stepAux
    (.pop () (fun _ o => o.isSome) (.branch id (.goto fun _ => ()) (emitWord w .halt)))
    v (fun _ => [])) = _
  simp only [Turing.TM2.stepAux, List.head?_nil, Option.isSome_none, List.tail_nil,
    id_eq, Bool.cond_false, emitWord_stepAux, List.append_nil, Function.update_self]
  congr 2

/-- Exactly the length of the input plus one native TM2 steps. -/
noncomputable def constWordOutputs (w l : List Bool) (v : Bool) :
    EvalsToInTime (constWordTM w).step (constWordRunning w l v)
      (some (haltList (constWordTM w) w)) (l.length+1) := by
  induction l generalizing v with
  | nil =>
    refine ⟨⟨1, ?_⟩, Nat.le_refl 1⟩
    rw [Function.iterate_one]
    exact constWord_step_nil w v
  | cons b l ih =>
    have h1 : EvalsToInTime (constWordTM w).step (constWordRunning w (b::l) v)
        (some (constWordRunning w l true)) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact constWord_step_cons w b l v
    exact EvalsToInTime.trans _ _ _ _ _ _ h1 (ih true)

theorem constWordOutputs_steps (w l : List Bool) (v : Bool) :
    (constWordOutputs w l v).steps = l.length+1 := by
  induction l generalizing v with
  | nil => rfl
  | cons b l ih =>
    change (constWordOutputs w l true).steps + 1 = _
    rw [ih]
    rfl

/-- A genuine native polytime realization of the total constant-word function
on all binary inputs, using identity encoding on both input and output. -/
noncomputable def constWordComputable (w : List Bool) :
    TM2ComputableInPolyTime (α := List Bool) (β := List Bool)
      (αΓ := Bool) (βΓ := Bool) id id (fun _ => w) where
  tm := constWordTM w
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun l := by
    have hinit : initList (constWordTM w) l = constWordRunning w l false := by
      congr 1
    change TM2OutputsInTime (constWordTM w) (List.map id l)
      (some (List.map id w)) ((Polynomial.X + 1 : Polynomial ℕ).eval l.length)
    rw [List.map_id, List.map_id, TM2OutputsInTime, hinit]
    simpa using constWordOutputs w l false

/-- The same word-generating machine realizes a constant object under a
specified output encoding, without changing the domain or the actual bits. -/
noncomputable def constObjectComputable {β : Type} (encode : β → List Bool) (v : β) :
    TM2ComputableInPolyTime (α := List Bool) (fun w : List Bool => w) encode (fun _ => v) :=
  let M := constWordComputable (encode v)
  { toTM2ComputableAux := M.toTM2ComputableAux
    time := M.time
    outputsFun := M.outputsFun }

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing

/-- Sound but intentionally incomplete sanity proof system. It is not a
Cook–Reckhow proof system because it proves just one tautology. -/
def Pconst (_ : List Bool) : Formula := .imp .bot .bot

theorem Pconst_sound (w : List Bool) : (Pconst w).Tautology := by
  intro v
  exact id

theorem Pconst_incomplete :
    ¬ ∀ p : Formula, p.Tautology → ∃ w : List Bool, Pconst w = p := by
  intro h
  let p := (Formula.var 0).imp (.var 0)
  have hp : p.Tautology := by intro v; exact id
  obtain ⟨w, hw⟩ := h p hp
  have he : Formula.bot = Formula.var 0 := (Formula.imp.inj hw).1
  cases he

/-- Actual native Pconst, with binary identity input and the canonical formula
encoding (not a constant/empty encoding loophole). -/
noncomputable def Pconst_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) encodeFormula Pconst :=
  constObjectComputable encodeFormula (.imp .bot .bot)

theorem Pconst_native_time : Pconst_native.time = Polynomial.X + 1 := rfl

theorem Pconst_encoded_output (w : List Bool) :
    encodeFormula (Pconst w) = [true,false,false,false,false,false] := rfl

/-- A deliberately unsound total constant-output function. Native polynomial
time alone cannot establish soundness. -/
def Pbad (_ : List Bool) : Formula := .bot

theorem Pbad_unsound : ¬ ∀ w : List Bool, (Pbad w).Tautology := by
  intro h
  exact h [] (fun _ => False)

noncomputable def Pbad_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) encodeFormula Pbad :=
  constObjectComputable encodeFormula .bot

theorem Pbad_native_time : Pbad_native.time = Polynomial.X + 1 := rfl

theorem Pbad_encoded_output (w : List Bool) :
    encodeFormula (Pbad w) = [false,false] := rfl

end NextRiemannChallenge

namespace NextRiemannChallenge
open Turing StateTransition

/-- Two different antecedents, chosen from every input bit. -/
def chainFormulaStep (p : Formula) (b : Bool) : Formula :=
  .imp (if b then .bot else .var 0) p

def Pchain (w : List Bool) : Formula :=
  w.foldl chainFormulaStep (.imp .bot .bot)

theorem chainFormulaStep_sound (p : Formula) (b : Bool) (hp : p.Tautology) :
    (chainFormulaStep p b).Tautology := by
  intro v _
  exact hp v

theorem chainFormulaFold_sound (w : List Bool) (p : Formula) (hp : p.Tautology) :
    (w.foldl chainFormulaStep p).Tautology := by
  induction w generalizing p with
  | nil => exact hp
  | cons b bs ih => exact ih _ (chainFormulaStep_sound p b hp)

theorem Pchain_sound (w : List Bool) : (Pchain w).Tautology :=
  chainFormulaFold_sound w _ (fun _ => id)

theorem chainFormulaStep_size (p : Formula) (b : Bool) :
    (chainFormulaStep p b).size = p.size + 2 := by
  cases b <;> simp [chainFormulaStep, Formula.size, Nat.add_comm]

theorem chainFormulaFold_size (w : List Bool) (p : Formula) :
    (w.foldl chainFormulaStep p).size = p.size + 2*w.length := by
  induction w generalizing p with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, ih, chainFormulaStep_size, List.length_cons]
    omega

theorem Pchain_size (w : List Bool) : (Pchain w).size = 3 + 2*w.length :=
  chainFormulaFold_size w _

theorem Pchain_distinct_of_length_ne (x y : List Bool) (h : x.length ≠ y.length) :
    Pchain x ≠ Pchain y := by
  intro he
  have hs := congrArg Formula.size he
  rw [Pchain_size, Pchain_size] at hs
  exact h (by omega)

theorem Pchain_replicate_injective :
    Function.Injective (fun n : ℕ => Pchain (List.replicate n true)) := by
  intro i j h
  by_contra hij
  exact (Pchain_distinct_of_length_ne _ _ (by simpa using hij)) h

theorem Pchain_bit_distinct : Pchain [true] ≠ Pchain [false] := by
  intro h
  have he : Formula.bot = Formula.var 0 := (Formula.imp.inj h).1
  cases he

theorem Pchain_incomplete :
    ¬ ∀ p : Formula, p.Tautology → ∃ w : List Bool, Pchain w = p := by
  intro h
  let p := (Formula.var 0).imp (.var 0)
  obtain ⟨w, hw⟩ := h p (fun _ => id)
  have hs := congrArg Formula.size hw
  rw [Pchain_size] at hs
  change 3+2*w.length = 3 at hs
  have hz : w.length = 0 := by omega
  have hw0 : w = [] := List.length_eq_zero_iff.mp hz
  subst w
  have he : Formula.bot = Formula.var 0 := (Formula.imp.inj hw).1
  cases he

def chainPrefix (b : Bool) : List Bool :=
  if b then [true,false,false,false] else [true,false,false,true,false]

theorem chainPrefix_encoding (p : Formula) (b : Bool) :
    encodeFormula (chainFormulaStep p b) = chainPrefix b ++ encodeFormula p := by
  cases b <;> rfl

def chainWordStep (w : List Bool) (b : Bool) : List Bool := chainPrefix b ++ w

theorem chainFormulaFold_encoding (w : List Bool) (p : Formula) :
    encodeFormula (w.foldl chainFormulaStep p) =
      w.foldl chainWordStep (encodeFormula p) := by
  induction w generalizing p with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons, ih, chainPrefix_encoding, chainWordStep]

abbrev ChainStmt := Turing.TM2.Stmt (fun _ : Bool => Bool) Bool (Option Bool)
abbrev ChainCfg := Turing.TM2.Cfg (fun _ : Bool => Bool) Bool (Option Bool)

/-- False is the input stack; true is the output stack. -/
def emitChain (w : List Bool) (q : ChainStmt) : ChainStmt :=
  w.foldl (fun r b => .push true (fun _ => b) r) q

theorem emitChain_stepAux (w : List Bool) (q : ChainStmt) (v : Option Bool)
    (inp out : List Bool) :
    Turing.TM2.stepAux (emitChain w q) v (fun k => if k then out else inp) =
      Turing.TM2.stepAux q v (fun k => if k then w ++ out else inp) := by
  induction w generalizing q inp out with
  | nil => simp [emitChain]
  | cons b bs ih =>
    change Turing.TM2.stepAux (emitChain bs (.push true (fun _ => b) q)) v
      (fun k => if k then out else inp) = _
    rw [ih]
    simp only [Turing.TM2.stepAux]
    congr 1
    funext k
    cases k <;> simp [Function.update]

/-- Real finite TM2 transducer, one initialization step followed by one
step per input bit, then one halt step. -/
abbrev chainTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Option Bool
  initialState := none
  m l := if l then
    .pop false (fun _ o => o)
      (.branch Option.isSome
        (.branch (fun v => v.getD false)
          (emitChain (chainPrefix true) (.goto fun _ => true))
          (emitChain (chainPrefix false) (.goto fun _ => true)))
        .halt)
    else
      emitChain [true,false,false,false,false,false] (.goto fun _ => true)

def chainRunning (inp out : List Bool) (v : Option Bool) : chainTM.Cfg :=
  ⟨some true, v, fun k => if k then out else inp⟩

theorem chainTM_init_step (l : List Bool) :
    chainTM.step (initList chainTM l) =
      some (chainRunning l [true,false,false,false,false,false] none) := by
  have hs : (initList chainTM l).stk = fun k => if k then [] else l := by
    funext k
    cases k <;> simp [initList]
  change some (Turing.TM2.stepAux (chainTM.m false) none (initList chainTM l).stk) = _
  rw [hs]
  simp only [chainTM, Bool.false_eq_true, ite_false, emitChain_stepAux,
    Turing.TM2.stepAux, List.append_nil, chainRunning]
  rfl

theorem chainTM_cons_step (b : Bool) (inp out : List Bool) (v : Option Bool) :
    chainTM.step (chainRunning (b::inp) out v) =
      some (chainRunning inp (chainWordStep out b) (some b)) := by
  change some (Turing.TM2.stepAux (chainTM.m true) v
    (fun k => if k then out else b::inp)) = _
  have hs : Function.update (fun k : Bool => if k then out else b::inp)
      false inp = fun k => if k then out else inp := by
    funext k
    cases k <;> simp [Function.update]
  cases b <;>
    simp only [chainTM, ite_true, Turing.TM2.stepAux, Bool.false_eq_true, ite_false,
      List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true, Bool.cond_false,
      Option.getD_some, hs, emitChain_stepAux, chainRunning, chainWordStep] <;> rfl

theorem chainTM_nil_step (out : List Bool) (v : Option Bool) :
    chainTM.step (chainRunning [] out v) = some (haltList chainTM out) := by
  have hs : Function.update (fun k : Bool => if k then out else ([] : List Bool))
      false [] = fun k => if k then out else [] := by
    funext k
    cases k <;> simp [Function.update]
  change some (Turing.TM2.stepAux (chainTM.m true) v
    (fun k => if k then out else [])) = _
  simp only [chainTM, ite_true, Turing.TM2.stepAux, Bool.false_eq_true, ite_false,
    List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false, hs]
  congr 2

noncomputable def chainLoopOutputs (inp out : List Bool) (v : Option Bool) :
    EvalsToInTime chainTM.step (chainRunning inp out v)
      (some (haltList chainTM (inp.foldl chainWordStep out))) (inp.length+1) := by
  induction inp generalizing out v with
  | nil =>
    refine ⟨⟨1, ?_⟩, Nat.le_refl 1⟩
    rw [Function.iterate_one]
    exact chainTM_nil_step out v
  | cons b inp ih =>
    have h1 : EvalsToInTime chainTM.step (chainRunning (b::inp) out v)
      (some (chainRunning inp (chainWordStep out b) (some b))) 1 := by
      refine ⟨⟨1, ?_⟩, le_rfl⟩
      rw [Function.iterate_one]
      exact chainTM_cons_step b inp out v
    exact EvalsToInTime.trans _ _ _ _ _ _ h1 (ih (chainWordStep out b) (some b))

noncomputable def chainOutputs (w : List Bool) :
    TM2OutputsInTime chainTM w (some (encodeFormula (Pchain w))) (w.length+2) := by
  have h1 : EvalsToInTime chainTM.step (initList chainTM w)
      (some (chainRunning w [true,false,false,false,false,false] none)) 1 := by
    refine ⟨⟨1, ?_⟩, le_rfl⟩
    rw [Function.iterate_one]
    exact chainTM_init_step w
  have h2 := chainLoopOutputs w [true,false,false,false,false,false] none
  have henc : encodeFormula (Pchain w) =
      w.foldl chainWordStep [true,false,false,false,false,false] :=
    chainFormulaFold_encoding w (.imp .bot .bot)
  rw [henc]
  exact EvalsToInTime.trans chainTM.step 1 (w.length+1) _ _ _ h1 h2

noncomputable def Pchain_native :
    TM2ComputableInPolyTime (fun w : List Bool => w) encodeFormula Pchain where
  tm := chainTM
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 2
  outputsFun w := by
    change TM2OutputsInTime chainTM (List.map id w)
      (some (List.map id (encodeFormula (Pchain w)))) ((Polynomial.X+2 : Polynomial ℕ).eval w.length)
    rw [List.map_id,List.map_id]
    simpa using chainOutputs w

end NextRiemannChallenge

namespace NextRiemannChallenge

theorem Pchain_native_time : Pchain_native.time = Polynomial.X + 2 := rfl

end NextRiemannChallenge
