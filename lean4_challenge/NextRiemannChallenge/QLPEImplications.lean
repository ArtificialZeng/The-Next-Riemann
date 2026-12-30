module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import NextRiemannChallenge.Challenge
public import NextRiemannChallenge.SanityCheck

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial Finset Filter
open scoped BigOperators Topology

namespace NextRiemannChallenge

theorem intSLP_register_zero {s : ℕ} (c : IntSLP s) : c.registers 0 = 1 := by
  induction c with
  | one => rfl
  | add c i j ih =>
    simp only [IntSLP.registers, Fin.snoc_apply_zero, ih]
  | sub c i j ih =>
    simp only [IntSLP.registers, Fin.snoc_apply_zero, ih]
  | mul c i j ih =>
    simp only [IntSLP.registers, Fin.snoc_apply_zero, ih]

def binarySLPZero : Sigma IntSLP := ⟨1, .sub .one 0 0⟩

/-- Each binary digit doubles the current output and optionally adds the initial 1. -/
def binarySLPStep (b : Bool) (p : Sigma IntSLP) : Sigma IntSLP :=
  let s := p.1
  let c := p.2
  let d : IntSLP (s+1) := .add c (Fin.last s) (Fin.last s)
  if b then ⟨s+2, .add d (Fin.last (s+1)) 0⟩ else ⟨s+1, d⟩

def binarySLP (bs : List Bool) : Sigma IntSLP := bs.foldr binarySLPStep binarySLPZero

theorem binarySLP_step_eval (b : Bool) (p : Sigma IntSLP) :
    (binarySLPStep b p).2.eval = 2*p.2.eval + (if b then 1 else 0) := by
  rcases p with ⟨s, c⟩
  cases b <;> simp [binarySLPStep, IntSLP.eval, IntSLP.registers,
    intSLP_register_zero] <;> ring

theorem binarySLP_step_size (b : Bool) (p : Sigma IntSLP) :
    (binarySLPStep b p).1 ≤ p.1 + 2 := by
  rcases p with ⟨s,c⟩
  cases b <;> simp [binarySLPStep]

theorem binarySLP_eval (bs : List Bool) :
    (binarySLP bs).2.eval = ((bs.foldr Nat.bit 0 : ℕ) : ℤ) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (binarySLPStep b (binarySLP bs)).2.eval = _
    rw [binarySLP_step_eval, ih, List.foldr_cons, Nat.bit_val]
    cases b <;> push_cast <;> simp

theorem binarySLP_size (bs : List Bool) :
    (binarySLP bs).1 ≤ 2*bs.length+1 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hh := binarySLP_step_size b (binarySLP bs)
    change (binarySLPStep b (binarySLP bs)).1 ≤ _
    simp only [List.length_cons]
    omega

theorem intSLP_natBits_decode (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih => simp [Nat.bits_append_bit _ _ h, ih]

/-- Constant-free natural synthesis from a single initial register 1. -/
theorem intSLP_synthesize_nat (n : ℕ) :
    ∃ s : ℕ, ∃ c : IntSLP s, c.eval = (n : ℤ) ∧ s ≤ 2*n.size+1 := by
  refine ⟨(binarySLP n.bits).1, (binarySLP n.bits).2, ?_, ?_⟩
  · rw [binarySLP_eval, intSLP_natBits_decode]
  · simpa only [Nat.size_eq_bits_len] using binarySLP_size n.bits

/-- Append two gates: an explicit zero, then zero minus the previous output. -/
def negateSLP {s : ℕ} (c : IntSLP s) : IntSLP (s+2) :=
  .sub (.sub c 0 0) (Fin.last (s+1)) (Fin.last s).castSucc

theorem negateSLP_eval {s : ℕ} (c : IntSLP s) : (negateSLP c).eval = -c.eval := by
  simp [negateSLP, IntSLP.eval, IntSLP.registers, Fin.snoc_castSucc, Fin.snoc_last]

theorem intSLP_synthesize (z : ℤ) :
    ∃ s : ℕ, ∃ c : IntSLP s, c.eval = z ∧ s ≤ 2*z.natAbs.size+3 := by
  by_cases h : 0 ≤ z
  · obtain ⟨s,c,hc,hs⟩ := intSLP_synthesize_nat z.natAbs
    exact ⟨s,c,hc.trans (Int.natAbs_of_nonneg h), by omega⟩
  · obtain ⟨s,c,hc,hs⟩ := intSLP_synthesize_nat z.natAbs
    refine ⟨s+2,negateSLP c,?_,by omega⟩
    rw [negateSLP_eval, hc]
    have h' : z ≤ 0 := by omega
    exact (Int.eq_neg_natAbs_of_nonpos h').symm

theorem nat_size_le_add_two (t s : ℕ) (h : t ≤ 2^(s+1)) :
    t.size ≤ s+2 := by
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt h
  exact Nat.pow_lt_pow_right (by decide) (by omega)

def slpGrowth (s : ℕ) : ℕ := 2^(2^s)

theorem slpGrowth_ge_two (s : ℕ) : 2 ≤ slpGrowth s := by
  change 2^1 ≤ 2^(2^s)
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_pos (by decide))

theorem slpGrowth_succ (s : ℕ) : slpGrowth (s+1) = slpGrowth s * slpGrowth s := by
  unfold slpGrowth
  rw [Nat.pow_succ 2 s, Nat.pow_mul, Nat.pow_two]

theorem slpGrowth_mono_succ (s : ℕ) : slpGrowth s ≤ slpGrowth (s+1) := by
  rw [slpGrowth_succ]
  simpa using Nat.mul_le_mul_left (slpGrowth s) (show 1 ≤ slpGrowth s by
    exact (by decide : 1 ≤ 2).trans (slpGrowth_ge_two s))

theorem slpGrowth_double_le_succ (s : ℕ) : slpGrowth s + slpGrowth s ≤ slpGrowth (s+1) := by
  rw [slpGrowth_succ, ← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (slpGrowth_ge_two s)

theorem intSLP_register_magnitude_growth {s : ℕ} (c : IntSLP s) :
    ∀ i : Fin (s+1), (c.registers i).natAbs ≤ slpGrowth s := by
  induction c with
  | one => intro i; change 1 ≤ slpGrowth 0; decide
  | @add s c i j ih =>
    intro k
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · simp only [IntSLP.registers, Fin.snoc_last]
      exact (Int.natAbs_add_le _ _).trans
        ((Nat.add_le_add (ih i) (ih j)).trans (slpGrowth_double_le_succ s))
    · simp only [IntSLP.registers, Fin.snoc_castSucc]
      exact (ih k').trans (slpGrowth_mono_succ s)
  | @sub s c i j ih =>
    intro k
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · simp only [IntSLP.registers, Fin.snoc_last]
      exact (Int.natAbs_sub_le _ _).trans
        ((Nat.add_le_add (ih i) (ih j)).trans (slpGrowth_double_le_succ s))
    · simp only [IntSLP.registers, Fin.snoc_castSucc]
      exact (ih k').trans (slpGrowth_mono_succ s)
  | @mul s c i j ih =>
    intro k
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · simp only [IntSLP.registers, Fin.snoc_last, Int.natAbs_mul, slpGrowth_succ]
      exact Nat.mul_le_mul (ih i) (ih j)
    · simp only [IntSLP.registers, Fin.snoc_castSucc]
      exact (ih k').trans (slpGrowth_mono_succ s)

theorem intSLP_register_magnitude {s : ℕ} (c : IntSLP s) (i : Fin (s+1)) :
    (c.registers i).natAbs ≤ 2^(2^s) :=
  intSLP_register_magnitude_growth c i

theorem intSLP_eval_magnitude {s : ℕ} (c : IntSLP s) :
    c.eval.natAbs ≤ 2^(2^s) :=
  intSLP_register_magnitude c (Fin.last s)

theorem intSLP_eval_add {s : ℕ} (c : IntSLP s) (i j : Fin (s+1)) :
    (IntSLP.add c i j).eval = c.registers i + c.registers j := by
  simp [IntSLP.eval, IntSLP.registers]

theorem intSLP_eval_mul {s : ℕ} (c : IntSLP s) (i j : Fin (s+1)) :
    (IntSLP.mul c i j).eval = c.registers i * c.registers j := by
  simp [IntSLP.eval, IntSLP.registers]

theorem intSLP_add_old_register {s : ℕ} (c : IntSLP s) (i j k : Fin (s+1)) :
    (IntSLP.add c i j).registers k.castSucc = c.registers k := by
  simp [IntSLP.registers]

theorem intSLP_mul_old_register {s : ℕ} (c : IntSLP s) (i j k : Fin (s+1)) :
    (IntSLP.mul c i j).registers k.castSucc = c.registers k := by
  simp [IntSLP.registers]

/-- The counter is initially register 0=1; thereafter it is the penultimate register. -/
def factorialCounter (n : ℕ) : Fin (2*n+1) := ⟨2*n-1, by omega⟩

/-- Computes (n+1)! with 2n gates: increment the saved counter, multiply previous factorial. -/
def factorialSLPTrace : (n : ℕ) → IntSLP (2*n)
  | 0 => .one
  | n+1 =>
    .mul (.add (factorialSLPTrace n) (factorialCounter n) 0)
      (Fin.last (2*n)).castSucc (Fin.last (2*n+1))

theorem factorialSLPTrace_counter (n : ℕ) :
    (factorialSLPTrace n).registers (factorialCounter n) = ((n+1 : ℕ) : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi : factorialCounter (n+1) = (Fin.last (2*n+1)).castSucc := by
      apply Fin.ext
      simp [factorialCounter]
      omega
    rw [factorialSLPTrace, hi, intSLP_mul_old_register]
    change (IntSLP.add (factorialSLPTrace n) (factorialCounter n) 0).eval = _
    rw [intSLP_eval_add, ih, intSLP_register_zero]
    push_cast; ring

theorem factorialSLPTrace_eval (n : ℕ) :
    (factorialSLPTrace n).eval = ((n+1).factorial : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factorialSLPTrace, intSLP_eval_mul, intSLP_add_old_register]
    change (factorialSLPTrace n).eval *
      (IntSLP.add (factorialSLPTrace n) (factorialCounter n) 0).eval = _
    rw [ih, intSLP_eval_add, factorialSLPTrace_counter, intSLP_register_zero,
      Nat.factorial_succ (n+1)]
    push_cast; ring

theorem intSLP_factorial_upper (n : ℕ) :
    ∃ s : ℕ, ∃ c : IntSLP s, c.eval = (n.factorial : ℤ) ∧ s ≤ 2*n := by
  cases n with
  | zero => exact ⟨0,.one,rfl,by decide⟩
  | succ n =>
    exact ⟨2*n,factorialSLPTrace n,factorialSLPTrace_eval n,by omega⟩

end NextRiemannChallenge

namespace NextRiemannChallenge
open Polynomial

/-- A constant-free univariate arithmetic DAG. Registers 0 and 1 hold 1 and X;
    each gate appends one output and may reuse any earlier register. The index
    counts arithmetic gates, not formula symbols or the two input registers. -/
inductive IntPolySLP : ℕ → Type where
  | init : IntPolySLP 0
  | add {s : ℕ} : IntPolySLP s → Fin (s+2) → Fin (s+2) → IntPolySLP (s+1)
  | sub {s : ℕ} : IntPolySLP s → Fin (s+2) → Fin (s+2) → IntPolySLP (s+1)
  | mul {s : ℕ} : IntPolySLP s → Fin (s+2) → Fin (s+2) → IntPolySLP (s+1)

noncomputable def IntPolySLP.registers : {s : ℕ} → IntPolySLP s → Fin (s+2) → Polynomial ℤ
  | _, .init => ![1, X]
  | _, .add c i j => Fin.snoc c.registers (c.registers i + c.registers j)
  | _, .sub c i j => Fin.snoc c.registers (c.registers i - c.registers j)
  | _, .mul c i j => Fin.snoc c.registers (c.registers i * c.registers j)

noncomputable def IntPolySLP.eval {s : ℕ} (c : IntPolySLP s) : Polynomial ℤ :=
  c.registers (Fin.last (s+1))

theorem intPolySLP_register_degree {s : ℕ} (c : IntPolySLP s) (i : Fin (s+2)) :
    (c.registers i).natDegree ≤ 2^s := by
  induction c with
  | init => fin_cases i <;> simp [IntPolySLP.registers]
  | @add s c a b ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [IntPolySLP.registers, Fin.snoc_last]
      calc
        _ ≤ max (c.registers a).natDegree (c.registers b).natDegree :=
          natDegree_add_le _ _
        _ ≤ 2^s := max_le (ih a) (ih b)
        _ ≤ 2^(s+1) := Nat.pow_le_pow_right (by decide) (by omega)
    · simp only [IntPolySLP.registers, Fin.snoc_castSucc]
      exact (ih j).trans (Nat.pow_le_pow_right (by decide) (by omega))
  | @sub s c a b ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [IntPolySLP.registers, Fin.snoc_last]
      calc
        _ ≤ max (c.registers a).natDegree (c.registers b).natDegree :=
          natDegree_sub_le _ _
        _ ≤ 2^s := max_le (ih a) (ih b)
        _ ≤ 2^(s+1) := Nat.pow_le_pow_right (by decide) (by omega)
    · simp only [IntPolySLP.registers, Fin.snoc_castSucc]
      exact (ih j).trans (Nat.pow_le_pow_right (by decide) (by omega))
  | @mul s c a b ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [IntPolySLP.registers, Fin.snoc_last]
      calc
        _ ≤ (c.registers a).natDegree+(c.registers b).natDegree := natDegree_mul_le
        _ ≤ 2^s+2^s := Nat.add_le_add (ih a) (ih b)
        _ = 2^(s+1) := by rw [pow_succ]; omega
    · simp only [IntPolySLP.registers, Fin.snoc_castSucc]
      exact (ih j).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem intPolySLP_degree {s : ℕ} (c : IntPolySLP s) : c.eval.natDegree ≤ 2^s :=
  intPolySLP_register_degree c _

/-- In the specialized DAG, wire 0 remains 1, wire 1 refers to the last seed
    register (the input t), and wire i≥2 is the (i−1)-st appended result. -/
def specializeIndex (k s : ℕ) (i : Fin (s+2)) : Fin (k+s+1) :=
  ⟨if i.val = 0 then 0 else k+i.val-1, by split <;> omega⟩

theorem specializeIndex_castSucc (k s : ℕ) (i : Fin (s+2)) :
    specializeIndex k (s+1) i.castSucc = (specializeIndex k s i).castSucc := by
  apply Fin.ext
  rfl

theorem specializeIndex_last (k s : ℕ) :
    specializeIndex k s (Fin.last (s+1)) = Fin.last (k+s) := by
  apply Fin.ext
  simp [specializeIndex]

/-- Actual specialization, preserving all arithmetic gates and the DAG's reuse.
    The only extra arithmetic gates are those already in the seed circuit. -/
def IntPolySLP.specialize {k : ℕ} (seed : IntSLP k) :
    {s : ℕ} → IntPolySLP s → IntSLP (k+s)
  | _, .init => seed
  | s+1, .add c i j => .add (specialize seed c) (specializeIndex k s i) (specializeIndex k s j)
  | s+1, .sub c i j => .sub (specialize seed c) (specializeIndex k s i) (specializeIndex k s j)
  | s+1, .mul c i j => .mul (specialize seed c) (specializeIndex k s i) (specializeIndex k s j)

theorem intPolySLP_specialize_registers {k s : ℕ} (seed : IntSLP k) (c : IntPolySLP s)
    (hseed : seed.registers 0 = 1) (i : Fin (s+2)) :
    (IntPolySLP.specialize seed c).registers (specializeIndex k s i) =
      (c.registers i).eval seed.eval := by
  induction c with
  | init =>
    fin_cases i
    · change (IntPolySLP.specialize seed .init).registers (specializeIndex k 0 (0:Fin 2)) =
        ((IntPolySLP.init).registers 0).eval seed.eval
      have he : specializeIndex k 0 (0:Fin 2) = 0 := by apply Fin.ext; simp [specializeIndex]
      rw [he]
      simpa [IntPolySLP.specialize, IntPolySLP.registers] using hseed
    · change (IntPolySLP.specialize seed .init).registers (specializeIndex k 0 (1:Fin 2)) =
        ((IntPolySLP.init).registers 1).eval seed.eval
      have he : specializeIndex k 0 (1:Fin 2) = Fin.last k := specializeIndex_last k 0
      rw [he]
      simp [IntPolySLP.specialize, IntPolySLP.registers, IntSLP.eval]
  | @add s c a b ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [specializeIndex_last]
      simp only [IntPolySLP.specialize, IntSLP.registers, IntPolySLP.registers,
        Fin.snoc_last, Polynomial.eval_add]
      rw [ih a, ih b]
      exact Fin.snoc_last _ _
    · rw [specializeIndex_castSucc]
      simp only [IntPolySLP.specialize, IntSLP.registers, IntPolySLP.registers, Fin.snoc_castSucc]
      exact ih j
  | @sub s c a b ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [specializeIndex_last]
      simp only [IntPolySLP.specialize, IntSLP.registers, IntPolySLP.registers,
        Fin.snoc_last, Polynomial.eval_sub]
      rw [ih a, ih b]
      exact Fin.snoc_last _ _
    · rw [specializeIndex_castSucc]
      simp only [IntPolySLP.specialize, IntSLP.registers, IntPolySLP.registers, Fin.snoc_castSucc]
      exact ih j
  | @mul s c a b ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [specializeIndex_last]
      simp only [IntPolySLP.specialize, IntSLP.registers, IntPolySLP.registers,
        Fin.snoc_last, Polynomial.eval_mul]
      rw [ih a, ih b]
      exact Fin.snoc_last _ _
    · rw [specializeIndex_castSucc]
      simp only [IntPolySLP.specialize, IntSLP.registers, IntPolySLP.registers, Fin.snoc_castSucc]
      exact ih j

theorem intPolySLP_specialize_eval {k s : ℕ} (seed : IntSLP k) (c : IntPolySLP s)
    (hseed : seed.registers 0 = 1) :
    (IntPolySLP.specialize seed c).eval = c.eval.eval seed.eval := by
  have h := intPolySLP_specialize_registers seed c hseed (Fin.last (s+1))
  rw [specializeIndex_last] at h
  exact h

/-- Repeated squaring saturates the degree bound with one reused wire per gate. -/
def intPolySLP_square : (s : ℕ) → IntPolySLP s
  | 0 => .init
  | s+1 => .mul (intPolySLP_square s) (Fin.last (s+1)) (Fin.last (s+1))

theorem intPolySLP_square_eval (s : ℕ) :
    (intPolySLP_square s).eval = (X : Polynomial ℤ) ^ (2^s) := by
  induction s with
  | zero => simp [intPolySLP_square, IntPolySLP.eval, IntPolySLP.registers]
  | succ s ih =>
    simp only [intPolySLP_square, IntPolySLP.eval, IntPolySLP.registers, Fin.snoc_last]
    change ((intPolySLP_square s).eval * (intPolySLP_square s).eval) = _
    rw [ih, ← pow_add, pow_succ]
    congr 1
    omega

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- A finite set of distinct integer roots of a nonzero polynomial is bounded by its degree. -/
theorem int_root_set_card_le (P : Polynomial ℤ) (hP : P ≠ 0) (S : Finset ℕ)
    (hS : ∀ i ∈ S, P.eval (i : ℤ) = 0) : S.card ≤ P.natDegree := by
  classical
  let U := S.map ⟨fun i : ℕ => (i : ℤ), Nat.cast_injective⟩
  have hU : U.val ⊆ P.roots := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (show x ∈ U from hx)
    exact (Polynomial.mem_roots hP).mpr (hS i hi)
  simpa [U] using Polynomial.card_le_degree_of_subset_roots hU

theorem consecutive_roots_degree_ge (P : Polynomial ℤ) (n : ℕ) (hP : P ≠ 0)
    (hroots : ∀ i : ℕ, 1 ≤ i → i ≤ n → P.eval (i : ℤ) = 0) :
    n ≤ P.natDegree := by
  classical
  apply le_trans (b := (Finset.Icc 1 n).card)
  · rw [Nat.card_Icc]
    omega
  · exact int_root_set_card_le P hP _ fun i hi =>
      hroots i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2

/-- The degree bound locates a nonzero positive integer evaluation past the prescribed roots. -/
theorem exists_nonzero_eval_above (P : Polynomial ℤ) (n : ℕ) (hP : P ≠ 0) :
    ∃ t : ℕ, n < t ∧ t ≤ n + P.natDegree + 1 ∧ P.eval (t : ℤ) ≠ 0 := by
  classical
  by_contra h
  have hz : ∀ i ∈ Finset.Icc (n+1) (n+P.natDegree+1), P.eval (i : ℤ) = 0 := by
    intro i hi
    by_contra hne
    exact h ⟨i, by have := (Finset.mem_Icc.mp hi).1; omega, (Finset.mem_Icc.mp hi).2, hne⟩
  have hcard := int_root_set_card_le P hP _ hz
  rw [Nat.card_Icc] at hcard
  omega

/-- Over the integer polynomial ring, each consecutive root supplies a monic linear factor. -/
theorem consecutive_linear_factors_dvd (P : Polynomial ℤ) (n : ℕ)
    (hroots : ∀ i : ℕ, 1 ≤ i → i ≤ n → P.eval (i : ℤ) = 0) :
    (∏ i ∈ Finset.range n, (X - C ((i+1 : ℕ) : ℤ))) ∣ P := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (hroots (n+1) (by omega) (by omega))
    have hr : ∀ i : ℕ, 1 ≤ i → i ≤ n → Q.eval (i : ℤ) = 0 := by
      intro i hi hin
      have H := hroots i hi (by omega)
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at H
      exact (mul_eq_zero.mp H).resolve_left (by omega)
    obtain ⟨R, hR⟩ := ih Q hr
    refine ⟨R, ?_⟩
    rw [hQ,hR,Finset.prod_range_succ]
    ac_rfl

theorem consecutive_roots_factorial_dvd_eval_int (P : Polynomial ℤ) (n : ℕ) (t : ℤ)
    (hroots : ∀ i : ℕ, 1 ≤ i → i ≤ n → P.eval (i : ℤ) = 0)
    : (n.factorial : ℤ) ∣ P.eval t := by
  obtain ⟨Q, hQ⟩ := consecutive_linear_factors_dvd P n hroots
  rw [hQ, Polynomial.eval_mul]
  apply dvd_mul_of_dvd_left
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  rw [← Finset.prod_range_reflect (fun i : ℕ => t - ((i+1 : ℕ) : ℤ)) n]
  have hprod : (∏ i ∈ Finset.range n, (t - ((n - 1 - i + 1 : ℕ) : ℤ))) =
      ∏ i ∈ Finset.range n, (t - (n : ℤ) + (i : ℤ)) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    omega
  rw [hprod]
  exact Nat.factorial_coe_dvd_prod n (t - (n : ℤ))

theorem consecutive_roots_factorial_dvd_eval (P : Polynomial ℤ) (n t : ℕ)
    (hroots : ∀ i : ℕ, 1 ≤ i → i ≤ n → P.eval (i : ℤ) = 0)
    : (n.factorial : ℤ) ∣ P.eval (t : ℤ) :=
  consecutive_roots_factorial_dvd_eval_int P n t hroots

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- The frozen finite window enumerates precisely the primes in the closed real interval. -/
theorem dyadicPrimes_mem_iff (X : ℝ) (hX : 0 ≤ X) (p : ℕ) :
    p ∈ dyadicPrimes X ↔ p.Prime ∧ X ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*X := by
  simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  rw [Nat.le_floor_iff (by positivity : 0 ≤ 2*X)]
  tauto

/-- Bertrand supplies a prime even for nonintegral windows: start at floor X. -/
theorem dyadicPrimes_nonempty (X : ℝ) (hX : 2 ≤ X) :
    (dyadicPrimes X).Nonempty := by
  let n := Nat.floor X
  have hn : 2 ≤ n := by
    dsimp [n]
    exact (Nat.le_floor_iff (by linarith : 0 ≤ X)).mpr (by exact hX)
  obtain ⟨p,hp,hlt,hle⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p,(dyadicPrimes_mem_iff X (by linarith) p).mpr ⟨hp,?_,?_⟩⟩
  · have h := Nat.lt_floor_add_one X
    have hnp : n+1 ≤ p := hlt
    exact h.le.trans (by exact_mod_cast hnp)
  · have hnf : (n:ℝ) ≤ X := Nat.floor_le (by linarith)
    have hpp : (p:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hle
    linarith

/-- Frozen QLPE is equivalent on each announced window to at least half
nondivisors, and Bertrand makes the prime witness nonvacuous. -/
theorem qlpe_half_nondivisors (h : QLPE) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (c : IntSLP s), c.eval ≠ 0 →
      ∀ X : ℝ, 2 ≤ X →
      Real.exp (C * (Real.log (s+2)) ^ (2+ε)) ≤ X →
      (dyadicPrimes X).card ≤ 2*((dyadicPrimes X).filter
        fun (p:ℕ) => ¬ (p:ℤ) ∣ c.eval).card ∧
      ∃ p ∈ dyadicPrimes X, ¬ (p:ℤ) ∣ c.eval := by
  obtain ⟨C,hC,hqlpe⟩ := h ε hε
  refine ⟨C,hC,?_⟩
  intro s c hc X hX hT
  have hd := hqlpe s c hc X hX hT
  have hsum := Finset.card_filter_add_card_filter_not
    (s := dyadicPrimes X) (p := fun (p:ℕ) => (p:ℤ) ∣ c.eval)
  have hpos : 0 < (dyadicPrimes X).card :=
    Finset.card_pos.mpr (dyadicPrimes_nonempty X hX)
  refine ⟨by omega,?_⟩
  have hn : 0 < ((dyadicPrimes X).filter fun (p:ℕ) => ¬ (p:ℤ) ∣ c.eval).card := by omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hn
  exact ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩

/-- Exact analytic inversion of the QLPE threshold, not merely its order. -/
theorem qlpe_threshold_inverse (ε C X y : ℝ) (hε : 0 < ε) (hC : 0 < C)
    (hX : 2 ≤ X) (hy : 2 ≤ y)
    (hT : X < Real.exp (C * (Real.log y) ^ (2 + ε))) :
    Real.exp ((Real.log X / C) ^ (1 / (2+ε))) < y := by
  have hxpos : 0 < X := by linarith
  have hypos : 0 < y := by linarith
  have hlogx : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hr : 0 < 2+ε := by linarith
  have ht := Real.log_lt_log hxpos hT
  rw [Real.log_exp] at ht
  have hdiv : Real.log X / C < Real.log y ^ (2+ε) :=
    (div_lt_iff₀ hC).mpr (by simpa [mul_comm] using ht)
  have hpow := Real.rpow_lt_rpow (div_nonneg hlogx hC.le) hdiv
    (show 0 < 1/(2+ε) by positivity)
  rw [← Real.rpow_mul hlogy, mul_one_div_cancel hr.ne', Real.rpow_one] at hpow
  calc
    _ < Real.exp (Real.log y) := Real.exp_lt_exp.mpr hpow
    _ = y := Real.exp_log hypos

/-- Majority prime divisibility below a dyadic window forces a superpolylog
gate lower bound; the strict majority is essential. -/
theorem qlpe_inverse_threshold (h : QLPE) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (c : IntSLP s), c.eval ≠ 0 →
      ∀ X : ℝ, 2 ≤ X →
      (dyadicPrimes X).card < 2*((dyadicPrimes X).filter
        fun (p:ℕ) => (p:ℤ) ∣ c.eval).card →
      Real.exp ((Real.log X / C) ^ (1 / (2+ε))) < (s:ℝ)+2 := by
  obtain ⟨C,hC,hqlpe⟩ := h ε hε
  refine ⟨C,hC,?_⟩
  intro s c hc X hX hd
  apply qlpe_threshold_inverse ε C X ((s:ℝ)+2) hε hC hX (by norm_num)
  by_contra! ht
  exact (not_le_of_gt hd) (hqlpe s c hc X hX ht)

/-- Generic all-prime nonzero multiple bound. -/
theorem qlpe_all_dyadic_inverse (h : QLPE) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (c : IntSLP s), c.eval ≠ 0 →
      ∀ X : ℝ, 2 ≤ X →
      (∀ p ∈ dyadicPrimes X, (p:ℤ) ∣ c.eval) →
      Real.exp ((Real.log X / C) ^ (1 / (2+ε))) < (s:ℝ)+2 := by
  obtain ⟨C,hC,hI⟩ := qlpe_inverse_threshold h ε hε
  refine ⟨C,hC,?_⟩
  intro s c hc X hX hd
  apply hI s c hc X hX
  rw [Finset.filter_true_of_mem hd]
  have := Finset.card_pos.mpr (dyadicPrimes_nonempty X hX)
  omega

/-- Divisibility by any prime-covering integer forces the quantitative inverse bound
at the exact real endpoint n/2 (without rounding the dyadic window). -/
theorem qlpe_prime_cover_inverse (h : QLPE) (ε : ℝ) (hε : 0 < ε)
    (g : ℕ → ℕ) (hg : ∀ n p : ℕ, p.Prime → p ≤ n → p ∣ g n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s n : ℕ) (c : IntSLP s), 4 ≤ n →
      c.eval ≠ 0 → (g n : ℤ) ∣ c.eval →
      Real.exp ((Real.log ((n:ℝ)/2) / C) ^ (1 / (2+ε))) < (s:ℝ)+2 := by
  obtain ⟨C,hC,hI⟩ := qlpe_all_dyadic_inverse h ε hε
  refine ⟨C,hC,?_⟩
  intro s n c hn hc hd
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  apply hI s c hc ((n:ℝ)/2) (by linarith)
  intro p hp
  obtain ⟨hp',_,hpn⟩ := (dyadicPrimes_mem_iff ((n:ℝ)/2) (by positivity) p).mp hp
  have hpn' : p ≤ n := by exact_mod_cast (show (p:ℝ) ≤ n by linarith)
  exact (Int.natCast_dvd_natCast.mpr (hg n p hp' hpn')).trans hd

theorem qlpe_factorial_inverse (h : QLPE) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s n : ℕ) (c : IntSLP s), 4 ≤ n →
      c.eval ≠ 0 → (n.factorial : ℤ) ∣ c.eval →
      Real.exp ((Real.log ((n:ℝ)/2) / C) ^ (1 / (2+ε))) < (s:ℝ)+2 :=
  qlpe_prime_cover_inverse h ε hε Nat.factorial
    (fun _n _p hp hpn => Nat.dvd_factorial hp.pos hpn)

theorem qlpe_primorial_inverse (h : QLPE) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s n : ℕ) (c : IntSLP s), 4 ≤ n →
      c.eval ≠ 0 → (primorial n : ℤ) ∣ c.eval →
      Real.exp ((Real.log ((n:ℝ)/2) / C) ^ (1 / (2+ε))) < (s:ℝ)+2 :=
  qlpe_prime_cover_inverse h ε hε primorial (fun n p hp hpn =>
    by
      unfold primorial
      exact Finset.dvd_prod_of_mem id (by simp [hp, hpn]))

theorem qlpe_lcm_inverse (h : QLPE) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s n : ℕ) (c : IntSLP s), 4 ≤ n →
      c.eval ≠ 0 → (Nat.lcmUpto n : ℤ) ∣ c.eval →
      Real.exp ((Real.log ((n:ℝ)/2) / C) ^ (1 / (2+ε))) < (s:ℝ)+2 :=
  qlpe_prime_cover_inverse h ε hε Nat.lcmUpto (fun n p hp hpn =>
    by
      unfold Nat.lcmUpto
      exact Finset.dvd_lcm (f := id) (by simp [hp.one_lt.le, hpn]))

/-- One common positive constant works for all three covering integers, in
the requested factored inverse form with the exact natural floor n/2. -/
theorem qlpe_factorial_primorial_lcm_lower (h : QLPE) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s n : ℕ) (P : IntSLP s), 4 ≤ n →
      P.eval ≠ 0 →
      ((n.factorial : ℤ) ∣ P.eval ∨ (primorial n : ℤ) ∣ P.eval ∨
        (Nat.lcmUpto n : ℤ) ∣ P.eval) →
      Real.exp (c * (Real.log (n/2:ℕ)) ^ (1 / (2+ε))) < (s:ℝ)+2 := by
  obtain ⟨C,hC,hI⟩ := qlpe_all_dyadic_inverse h ε hε
  let r := 1/(2+ε)
  let c := (C^r)⁻¹
  have hcp : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos hC r)
  refine ⟨c,hcp,?_⟩
  intro s n P hn hc hd
  let X : ℝ := ((n/2:ℕ):ℝ)
  have hX : 2 ≤ X := by dsimp [X]; exact_mod_cast (show 2≤n/2 by omega)
  have hXn : 2*X ≤ (n:ℝ) := by dsimp [X]; exact_mod_cast (show 2*(n/2)≤n by omega)
  have hdiv : ∀ p ∈ dyadicPrimes X, (p:ℤ) ∣ P.eval := by
    intro p hp
    obtain ⟨hprime,_,hle⟩ := (dyadicPrimes_mem_iff X (by linarith) p).mp hp
    have hpn : p ≤ n := by exact_mod_cast (hle.trans hXn)
    have hdn : p ∣ n.factorial := Nat.dvd_factorial hprime.pos hpn
    have hdp : p ∣ primorial n := by
      unfold primorial
      exact Finset.dvd_prod_of_mem id (by simp [hprime,hpn])
    have hdl : p ∣ Nat.lcmUpto n := by
      unfold Nat.lcmUpto
      exact Finset.dvd_lcm (f := id) (by simp [hprime.one_lt.le,hpn])
    rcases hd with hf | hp' | hl
    · exact (Int.natCast_dvd_natCast.mpr hdn).trans hf
    · exact (Int.natCast_dvd_natCast.mpr hdp).trans hp'
    · exact (Int.natCast_dvd_natCast.mpr hdl).trans hl
  have H := hI s P hc X hX hdiv
  change Real.exp (c * (Real.log X)^r) < _
  change Real.exp ((Real.log X / C)^r) < _ at H
  rw [Real.div_rpow (Real.log_nonneg (by linarith)) hC.le, div_eq_mul_inv, mul_comm] at H
  exact H

/-- The boundary case really can have equality: [2,4] contains 2 and 3,
and the one-addition integer 2 is divisible by exactly one of them. -/
theorem qlpe_half_equality_witness :
    (dyadicPrimes (2:ℝ)).card = 2 ∧
    ((dyadicPrimes (2:ℝ)).filter
      fun (p:ℕ) => (p:ℤ) ∣ (IntSLP.add IntSLP.one 0 0).eval).card = 1 := by
  have hwin : dyadicPrimes (2:ℝ) = {2,3} := by
    ext p
    rw [dyadicPrimes_mem_iff 2 (by norm_num)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp,hl,hu⟩
      have hl' : 2 ≤ p := by exact_mod_cast hl
      have hu' : p ≤ 4 := by exact_mod_cast (show (p:ℝ)≤4 by linarith)
      have hnot : p ≠ 4 := by
        intro he
        subst p
        norm_num at hp
      omega
    · rintro (rfl|rfl) <;> norm_num
  rw [hwin]
  change ({2,3}:Finset ℕ).card = 2 ∧ (({2,3}:Finset ℕ).filter fun (p:ℕ) => (p:ℤ) ∣ (2:ℤ)).card = 1
  decide

theorem log_nat_half_tendsto :
    Tendsto (fun n : ℕ => Real.log (n / 2 : ℕ)) atTop atTop := by
  have hdiv : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨2*b,fun n hn => by omega⟩
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hdiv)

theorem qlpe_absorb_linear_overhead (c a K : ℝ) (hc : 0 < c) (ha : 0 < a) :
    ∃ B : ℝ, ∀ x ≥ B, ∀ s : ℕ,
      Real.exp (c*x^a) < K*((s:ℝ)+2) →
      Real.exp ((c/2)*x^a) < (s:ℝ)+2 := by
  have ht : Tendsto (fun x : ℝ => x^a) atTop atTop := tendsto_rpow_atTop ha
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (ht.eventually_ge_atTop (2*Real.log (max K 1)/c))
  refine ⟨max 1 B,?_⟩
  intro x hx s hsmall
  have hxB := (le_max_right _ _).trans hx
  have hK : 0 < max K 1 := (show (0:ℝ)<1 by norm_num).trans_le (le_max_right _ _)
  have hlog := (div_le_iff₀ hc).mp (hB x hxB)
  have hen : max K 1 ≤ Real.exp ((c/2)*x^a) := by
    rw [← Real.exp_log hK]
    apply Real.exp_le_exp.mpr
    linarith
  have hk : K ≤ Real.exp ((c/2)*x^a) := (le_max_left _ _).trans hen
  have hsq : Real.exp ((c/2)*x^a)*Real.exp ((c/2)*x^a) = Real.exp (c*x^a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hs : 0 ≤ (s:ℝ)+2 := by positivity
  have hmul : Real.exp ((c/2)*x^a)*Real.exp ((c/2)*x^a) <
      Real.exp ((c/2)*x^a)*((s:ℝ)+2) := by
    rw [hsq]
    exact hsmall.trans_le (mul_le_mul_of_nonneg_right hk hs)
  exact lt_of_mul_lt_mul_left hmul (Real.exp_pos _).le

theorem stretched_exp_dominates_power (c a K d : ℝ) (hc : 0<c) (ha : 0<a)
    (hK : 0<K) :
    ∃ B : ℝ, ∀ x ≥ B, K*x^d < Real.exp (c*x^a) := by
  let u : ℝ := c/(4*(|d| + 1))
  have hu : 0<u := by dsimp [u]; positivity
  obtain ⟨B₁,hB₁⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop ha).def (c:=u) hu)
  obtain ⟨B₂,hB₂⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop ha).eventually_ge_atTop (4*|Real.log K|/c))
  refine ⟨max 1 (max B₁ B₂),?_⟩
  intro x hx
  have hx1 : 1≤x := (le_max_left _ _).trans hx
  have hx0 : 0<x := by linarith
  have hlog := hB₁ x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
  rw [Real.norm_of_nonneg (Real.log_nonneg hx1), Real.norm_of_nonneg (by positivity)] at hlog
  have hlogK := (div_le_iff₀ hc).mp (hB₂ x ((le_max_right _ _).trans ((le_max_right _ _).trans hx)))
  have h₁ : Real.log K ≤ c*x^a/4 := by linarith [le_abs_self (Real.log K)]
  have h₂ : d*Real.log x ≤ c*x^a/4 := by
    calc
      _ ≤ |d| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self d) (Real.log_nonneg hx1)
      _ ≤ |d| * (u*x^a) := mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
      _ ≤ c*x^a/4 := by
        dsimp [u]
        have hm : |d| * (c/(4*(|d| + 1))) ≤ c/4 := by
          have hden' : 0 < |d| + 1 := by positivity
          have hfrac : |d| / (|d| + 1) ≤ 1 := (div_le_one hden').mpr (by linarith)
          calc
            _ = (c/4)*(|d| / (|d| + 1)) := by field_simp
            _ ≤ (c/4)*1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
            _ = _ := mul_one _
        calc
          _ = (|d| * (c/(4*(|d| + 1))))*x^a := by ring
          _ ≤ (c/4)*x^a := mul_le_mul_of_nonneg_right hm (by positivity)
          _ = _ := by ring
  have hlt : Real.log K+d*Real.log x < c*x^a := by
    nlinarith [mul_pos hc (Real.rpow_pos_of_pos hx0 a)]
  apply (Real.log_lt_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hx0 _).ne',Real.log_rpow hx0,Real.log_exp]
  linarith

theorem log_nat_le_twice_log_half (n : ℕ) (hn : 6 ≤ n) :
    Real.log (n:ℝ) ≤ 2*Real.log (n/2:ℕ) := by
  let a := n/2
  have ha : 3 ≤ a := by dsimp [a]; omega
  have hna : n ≤ a^2 := by
    have hb : n ≤ 2*a+1 := by dsimp [a]; omega
    nlinarith
  have hpos : (0:ℝ) < n := by positivity
  have he : (n:ℝ) ≤ (a:ℝ)^2 := by exact_mod_cast hna
  have ht := Real.log_le_log hpos he
  rw [Real.log_pow] at ht
  simpa [a] using ht

theorem stretched_exp_beats_logpoly (c a K d : ℝ) (hc : 0<c) (ha : 0<a) :
    ∃ B : ℕ, ∀ n ≥ B,
      K*(Real.log (n:ℝ))^d+2 <
        Real.exp (c*(Real.log (n/2:ℕ))^a) := by
  let D := max d 0
  let K' := max K 1
  let M := K'*(2:ℝ)^D+3
  have hD : 0≤D := le_max_right _ _
  have hK' : 1≤K' := le_max_right _ _
  have hM : 0<M := by dsimp [M]; positivity
  obtain ⟨L,hL⟩ := stretched_exp_dominates_power c a M D hc ha hM
  obtain ⟨B,hB⟩ := eventually_atTop.mp (log_nat_half_tendsto.eventually_ge_atTop (max 1 L))
  refine ⟨max 6 B,?_⟩
  intro n hn
  let x := Real.log (n/2:ℕ)
  have hn6 : 6≤n := (le_max_left _ _).trans hn
  have hx1 : 1≤x := (le_max_left _ _).trans (hB n ((le_max_right _ _).trans hn))
  have hxL : L≤x := (le_max_right _ _).trans (hB n ((le_max_right _ _).trans hn))
  have hlog := log_nat_le_twice_log_half n hn6
  have hlog1 : 1≤Real.log (n:ℝ) := hx1.trans (Real.log_le_log (by exact_mod_cast (show 0<n/2 by omega))
    (by exact_mod_cast (Nat.div_le_self n 2)))
  have hpd : (Real.log (n:ℝ))^d ≤ (Real.log (n:ℝ))^D :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _)
  have hpD : (Real.log (n:ℝ))^D ≤ (2:ℝ)^D*x^D := by
    calc
      _ ≤ (2*x)^D := Real.rpow_le_rpow (by linarith) hlog hD
      _ = _ := Real.mul_rpow (by norm_num) (by linarith)
  have hxD : 1≤x^D := Real.one_le_rpow hx1 hD
  have hK : K≤K' := le_max_left _ _
  have hn0 : 0≤Real.log (n:ℝ) := by linarith
  have hm1 := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hn0 d)
  have hm2 := mul_le_mul_of_nonneg_left (hpd.trans hpD) (show 0≤K' by linarith)
  calc
    _ ≤ K'*(Real.log (n:ℝ))^d+2 := by linarith
    _ ≤ K'*((2:ℝ)^D*x^D)+2 := by linarith
    _ ≤ M*x^D := by dsimp [M]; nlinarith
    _ < _ := hL x hxL

/-- A nonzero evaluation with factorial divisibility and at most linear
specialization overhead. Evaluating blindly at n+1 is not sound. -/
theorem intPolySLP_factorial_multiple_witness {s : ℕ} (P : IntPolySLP s)
    (n : ℕ) (hP : P.eval ≠ 0)
    (hroots : ∀ i : ℕ, 1 ≤ i → i ≤ n → P.eval.eval (i:ℤ) = 0) :
    ∃ k : ℕ, ∃ c : IntSLP k, c.eval ≠ 0 ∧
      (n.factorial:ℤ) ∣ c.eval ∧ k ≤ 3*s+5 := by
  have hn := consecutive_roots_degree_ge P.eval n hP hroots
  have hd := intPolySLP_degree P
  obtain ⟨t,_,ht,hne⟩ := exists_nonzero_eval_above P.eval n hP
  have ht' : t < 2^(s+2) := by
    have hh : 0<2^s := Nat.pow_pos (by decide)
    rw [pow_add]
    norm_num
    omega
  have hsize : t.size ≤ s+2 := Nat.size_le.mpr ht'
  obtain ⟨k,seed,hseed,hk⟩ := intSLP_synthesize_nat t
  let c := IntPolySLP.specialize seed P
  have hval : c.eval = P.eval.eval (t:ℤ) := by
    rw [intPolySLP_specialize_eval seed P (intSLP_register_zero seed),hseed]
  refine ⟨k+s,c,?_,?_,by omega⟩
  · rwa [hval]
  · rw [hval]
    exact consecutive_roots_factorial_dvd_eval P.eval n t hroots

theorem qlpe_consecutive_root_polyslp_lower (h : QLPE) (ε : ℝ) (hε : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∃ B : ℕ, ∀ n ≥ B, ∀ (s : ℕ) (P : IntPolySLP s),
      P.eval ≠ 0 → (∀ i : ℕ, 1 ≤ i → i ≤ n → P.eval.eval (i:ℤ) = 0) →
      Real.exp (c * (Real.log (n/2:ℕ))^(1/(2+ε))) < (s:ℝ)+2 := by
  obtain ⟨c,hc,hcLower⟩ := qlpe_factorial_primorial_lcm_lower h ε hε
  let a : ℝ := 1/(2+ε)
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨L,hL⟩ := qlpe_absorb_linear_overhead c a 4 hc ha
  obtain ⟨B,hB⟩ := eventually_atTop.mp (log_nat_half_tendsto.eventually_ge_atTop L)
  refine ⟨c/2,by positivity,max 4 B,?_⟩
  intro n hn s P hP hroots
  obtain ⟨k,Q,hQ,hd,hk⟩ := intPolySLP_factorial_multiple_witness P n hP hroots
  have hlarge : Real.exp (c * (Real.log (n/2:ℕ))^a) < (k:ℝ)+2 :=
    hcLower k n Q ((le_max_left _ _).trans hn) hQ (Or.inl hd)
  have hkR : (k:ℝ)+2 ≤ 4*((s:ℝ)+2) := by
    have hh : k+2≤4*(s+2) := by omega
    exact_mod_cast hh
  exact hL (Real.log (n/2:ℕ)) (hB n ((le_max_right _ _).trans hn)) s (hlarge.trans_le hkR)

theorem qlpe_consecutive_root_polyslp_superpolylog (h : QLPE) (K d : ℝ) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ (s : ℕ) (P : IntPolySLP s),
      P.eval ≠ 0 → (∀ i : ℕ, 1 ≤ i → i ≤ n → P.eval.eval (i:ℤ) = 0) →
      K*(Real.log (n:ℝ))^d < (s:ℝ) := by
  obtain ⟨c,hc,B,hB⟩ := qlpe_consecutive_root_polyslp_lower h 1 (by norm_num)
  obtain ⟨N,hN⟩ := stretched_exp_beats_logpoly c (1/(2+1)) K d hc (by norm_num)
  refine ⟨max B N,?_⟩
  intro n hn s P hP hroots
  have h := (hN n ((le_max_right _ _).trans hn)).trans
    (hB n ((le_max_left _ _).trans hn) s P hP hroots)
  linarith

def fermatProductSLP (k : ℕ) : IntSLP (k+2) :=
  .sub (squareSLP k) (Fin.last (k+1)) 0

theorem fermatProductSLP_eval (k : ℕ) :
    (fermatProductSLP k).eval = (2:ℤ)^(2^k:ℕ)-1 := by
  simp only [fermatProductSLP,IntSLP.eval,IntSLP.registers,Fin.snoc_last]
  change (squareSLP k).eval - (squareSLP k).registers 0 = _
  rw [intSLP_repeated_squaring,intSLP_register_zero]

theorem fermat_product_identity (k : ℕ) :
    (∏ j ∈ Finset.range k, ((2:ℤ)^(2^j:ℕ)+1)) = (2:ℤ)^(2^k:ℕ)-1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ,ih,pow_succ (2:ℕ) k,pow_mul,pow_two]
    ring

theorem fermatProductSLP_factor (k j : ℕ) (hj : j<k) :
    ((2:ℤ)^(2^j:ℕ)+1) ∣ (fermatProductSLP k).eval := by
  rw [fermatProductSLP_eval,← fermat_product_identity]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)

theorem fermatProductSLP_four :
    (fermatProductSLP 4).eval = 65535 ∧
    (3:ℤ) ∣ (fermatProductSLP 4).eval ∧
    (5:ℤ) ∣ (fermatProductSLP 4).eval ∧
    (17:ℤ) ∣ (fermatProductSLP 4).eval ∧
    (257:ℤ) ∣ (fermatProductSLP 4).eval := by
  rw [fermatProductSLP_eval]
  norm_num

/-- Enlarge the constant so the threshold itself is at least two even
for the smallest circuit. The real dyadic interval is then nonempty. -/
theorem qlpe_small_prime_witness (h : QLPE) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (s : ℕ) (c : IntSLP s), c.eval ≠ 0 →
      let X := Real.exp (C*(Real.log (s+2))^(2+ε))
      (dyadicPrimes X).card ≤ 2*((dyadicPrimes X).filter
        fun (p:ℕ) => ¬ (p:ℤ) ∣ c.eval).card ∧
        ∃ p : ℕ, p.Prime ∧ X ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*X ∧ ¬ (p:ℤ) ∣ c.eval := by
  obtain ⟨C,hC,hW⟩ := qlpe_half_nondivisors h ε hε
  let D := max C (Real.log 2 / (Real.log 2)^(2+ε))
  have hD : 0<D := hC.trans_le (le_max_left _ _)
  refine ⟨D,hD,?_⟩
  intro s c hc
  dsimp only
  let X := Real.exp (D*(Real.log (s+2))^(2+ε))
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hslog : Real.log 2 ≤ Real.log ((s:ℝ)+2) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) s])
  have hpow : (Real.log 2)^(2+ε) ≤ (Real.log ((s:ℝ)+2))^(2+ε) :=
    Real.rpow_le_rpow hlog2.le hslog (by linarith)
  have hpow2 : 0 < (Real.log 2)^(2+ε) := Real.rpow_pos_of_pos hlog2 _
  have hD2 := (div_le_iff₀ hpow2).mp (le_max_right C (Real.log 2/(Real.log 2)^(2+ε)))
  have hX : 2≤X := by
    change (2:ℝ) ≤ Real.exp (D*(Real.log ((s:ℝ)+2))^(2+ε))
    calc
      (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (hD2.trans (mul_le_mul_of_nonneg_left hpow hD.le))
  have hT : Real.exp (C*(Real.log (s+2))^(2+ε)) ≤ X := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (show C≤D from le_max_left _ _)
      (Real.rpow_nonneg (hlog2.le.trans hslog) _)
  obtain ⟨hHalf,p,hp,hnd⟩ := hW s c hc X hX hT
  obtain ⟨hprime,hlo,hhi⟩ := (dyadicPrimes_mem_iff X (by linarith) p).mp hp
  exact ⟨hHalf,p,hprime,hlo,hhi,hnd⟩

theorem qlpe_zero_test_by_small_primes (h : QLPE) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (s : ℕ) (c : IntSLP s),
      c.eval = 0 ↔ ∀ p : ℕ, p.Prime →
        (p:ℝ) ≤ 2*Real.exp (C*(Real.log (s+2))^(2+ε)) → (p:ℤ) ∣ c.eval := by
  obtain ⟨C,hC,hW⟩ := qlpe_small_prime_witness h ε hε
  refine ⟨C,hC,?_⟩
  intro s c
  constructor
  · intro hc p _ _
    rw [hc]
    exact dvd_zero _
  · intro hp
    by_contra hc
    obtain ⟨_,p,hprime,_,hle,hnd⟩ := hW s c hc
    exact hnd (hp p hprime hle)

/-- The same wire DAG evaluated directly in the native residue ring.
No construction of the exponentially long integer is needed. -/
def IntSLP.modRegisters (m : ℕ) : {s : ℕ} → IntSLP s → Fin (s+1) → ZMod m
  | _, .one => fun _ => 1
  | _, .add c i j => Fin.snoc (c.modRegisters m) (c.modRegisters m i + c.modRegisters m j)
  | _, .sub c i j => Fin.snoc (c.modRegisters m) (c.modRegisters m i - c.modRegisters m j)
  | _, .mul c i j => Fin.snoc (c.modRegisters m) (c.modRegisters m i * c.modRegisters m j)

theorem intSLP_modRegisters_eq (m : ℕ) {s : ℕ} (c : IntSLP s) (i : Fin (s+1)) :
    c.modRegisters m i = ((c.registers i:ℤ):ZMod m) := by
  induction c with
  | one => simp [IntSLP.modRegisters,IntSLP.registers]
  | add c a b ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [IntSLP.modRegisters,IntSLP.registers,ih]
    · simp [IntSLP.modRegisters,IntSLP.registers,ih]
  | sub c a b ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [IntSLP.modRegisters,IntSLP.registers,ih]
    · simp [IntSLP.modRegisters,IntSLP.registers,ih]
  | mul c a b ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [IntSLP.modRegisters,IntSLP.registers,ih]
    · simp [IntSLP.modRegisters,IntSLP.registers,ih]

def IntSLP.modEval (m : ℕ) {s : ℕ} (c : IntSLP s) : ZMod m :=
  c.modRegisters m (Fin.last s)

theorem intSLP_modEval_zero_iff_dvd (m : ℕ) {s : ℕ} (c : IntSLP s) :
    c.modEval m = 0 ↔ (m:ℤ) ∣ c.eval := by
  unfold IntSLP.modEval IntSLP.eval
  rw [intSLP_modRegisters_eq]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd c.eval m

theorem qlpe_modular_zero_test (h : QLPE) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (s : ℕ) (c : IntSLP s),
      c.eval = 0 ↔ ∀ p : ℕ, p.Prime →
        (p:ℝ) ≤ 2*Real.exp (C*(Real.log (s+2))^(2+ε)) → c.modEval p = 0 := by
  obtain ⟨C,hC,hT⟩ := qlpe_zero_test_by_small_primes h ε hε
  refine ⟨C,hC,?_⟩
  intro s c
  simpa only [intSLP_modEval_zero_iff_dvd] using hT s c

theorem nat_size_log_bound (n : ℕ) :
    (n.size:ℝ) ≤ 1+Real.log ((n:ℝ)+2)/Real.log 2 := by
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  by_cases hn : n=0
  · subst n
    simp only [Nat.size_zero,Nat.cast_zero,zero_add]
    positivity
  · have hs : 0<n.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
    have hp : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
    have hpr : (2:ℝ)^(n.size-1) ≤ (n:ℝ)+2 := by
      have h : (2:ℝ)^(n.size-1) ≤ (n:ℝ) := by exact_mod_cast hp
      linarith
    have hlog := Real.log_le_log (by positivity : 0<(2:ℝ)^(n.size-1)) hpr
    rw [Real.log_pow,Nat.cast_sub (by omega : 1≤n.size),Nat.cast_one] at hlog
    have hh := (le_div_iff₀ hl).mpr hlog
    linarith

theorem intSLP_synthesize_log_bound (z : ℤ) :
    ∃ s : ℕ, ∃ c : IntSLP s, c.eval=z ∧
      (s:ℝ) ≤ 5+2*Real.log ((z.natAbs:ℝ)+2)/Real.log 2 := by
  obtain ⟨s,c,hc,hs⟩ := intSLP_synthesize z
  refine ⟨s,c,hc,?_⟩
  have hsR : (s:ℝ) ≤ 2*(z.natAbs.size:ℝ)+3 := by exact_mod_cast hs
  rw [mul_div_assoc]
  linarith [nat_size_log_bound z.natAbs]

theorem qlpe_ultimate_cover_superpolylog (h : QLPE) (K d : ℝ) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ (s : ℕ) (c : IntSLP s), c.eval ≠ 0 →
      ((n.factorial:ℤ) ∣ c.eval ∨ (primorial n:ℤ) ∣ c.eval ∨
        (Nat.lcmUpto n:ℤ) ∣ c.eval) →
      K*(Real.log (n:ℝ))^d < (s:ℝ) := by
  obtain ⟨b,hb,hL⟩ := qlpe_factorial_primorial_lcm_lower h 1 (by norm_num)
  obtain ⟨B,hB⟩ := stretched_exp_beats_logpoly b (1/(2+1)) K d hb (by norm_num)
  refine ⟨max 4 B,?_⟩
  intro n hn s c hc hd
  have hh := (hB n ((le_max_right _ _).trans hn)).trans
    (hL s n c ((le_max_left _ _).trans hn) hc hd)
  linarith

theorem fermat_four_prime_factors :
    (3:ℕ).Prime ∧ (5:ℕ).Prime ∧ (17:ℕ).Prime ∧ (257:ℕ).Prime ∧
      (3:ℤ) ∣ (fermatProductSLP 4).eval ∧
      (5:ℤ) ∣ (fermatProductSLP 4).eval ∧
      (17:ℤ) ∣ (fermatProductSLP 4).eval ∧
      (257:ℤ) ∣ (fermatProductSLP 4).eval := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,fermatProductSLP_four.2⟩

/-- Three consecutive roots, including the two naive evaluation choices
for the one-root promise. The nonzero circuit is an actual five-gate DAG. -/
def specializationTrapSLP : IntPolySLP 5 :=
  .mul (.mul (.sub (.sub (.add .init 0 0) 1 0) 1 2) 1 3) 5 4

theorem specializationTrapSLP_eval :
    specializationTrapSLP.eval = (Polynomial.X:Polynomial ℤ) *
      (Polynomial.X-1)*(Polynomial.X-C 2) := by
  norm_num [specializationTrapSLP,IntPolySLP.eval,IntPolySLP.registers,
    Fin.snoc, Matrix.cons_val_zero,Matrix.cons_val_succ]
  rfl

theorem specializationTrapSLP_nonzero_and_roots :
    specializationTrapSLP.eval ≠ 0 ∧ specializationTrapSLP.eval.eval 0 = 0 ∧
      specializationTrapSLP.eval.eval 1 = 0 ∧ specializationTrapSLP.eval.eval 2 = 0 := by
  rw [specializationTrapSLP_eval]
  refine ⟨mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero _),?_⟩
  · simpa using (X_sub_C_ne_zero (1:ℤ))
  · norm_num

end NextRiemannChallenge
