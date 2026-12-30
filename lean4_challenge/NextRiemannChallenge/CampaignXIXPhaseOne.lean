module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.PolyUFZTFToSchinzelH
public import NextRiemannChallenge.QLPEImplications
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge

/-- The dyadic prime count is at most the Chebyshev theta budget divided
by the logarithm of the lower endpoint. -/
theorem dyadicPrimeCard_log_bound (N : ℕ) (hN : 2 ≤ N) :
    (((Finset.Ico N (2*N)).filter Nat.Prime).card : ℝ) * Real.log N ≤
      2 * Real.log 4 * (N : ℝ) := by
  let S := (Finset.Ico N (2*N)).filter Nat.Prime
  have hs : S ⊆ (Finset.Ioc 0 (2*N)).filter Nat.Prime := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    have hi := Finset.mem_Ico.mp h.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,h.2⟩
  have hlog : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  calc
    (S.card : ℝ) * Real.log N = ∑ p ∈ S, Real.log (N:ℝ) := by simp
    _ ≤ ∑ p ∈ S, Real.log (p:ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hi := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
      exact Real.log_le_log hlog (by exact_mod_cast hi.1)
    _ ≤ ∑ p ∈ (Finset.Ioc 0 (2*N)).filter Nat.Prime, Real.log (p:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => Real.log_natCast_nonneg _)
    _ = Chebyshev.theta ((2*N : ℕ):ℝ) := by rw [Chebyshev.theta, Nat.floor_natCast]
    _ ≤ Real.log 4 * ((2*N : ℕ):ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = 2 * Real.log 4 * (N:ℝ) := by push_cast; ring

/-- In dyadic windows arbitrarily far out, the prime/nonprime count ratio
gets arbitrarily small.  This uses only elementary Chebyshev upper bounds;
neither the prime number theorem nor any unproved conjecture is needed. -/
theorem exists_dyadic_prime_density_ratio (δ : ℝ) (hδ : 0 < δ) (B : ℕ) :
    ∃ N ≥ B, 2 ≤ N ∧
      let a := ((Finset.Ico N (2*N)).filter Nat.Prime).card
      let b := N-a
      0 < b ∧ (a:ℝ)/(b:ℝ) < δ := by
  let L : ℝ := 4 * Real.log 4 + 4 * Real.log 4 / δ + 1
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp L)
  let N := max (max B 2) n
  have hNB : B ≤ N := (le_max_left B 2).trans (le_max_left _ _)
  have hN : 2 ≤ N := (le_max_right B 2).trans (le_max_left _ _)
  have hnn : n ≤ N := le_max_right _ _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : L < Real.log (N:ℝ) := by
    have hx : Real.exp L < (N:ℝ) := hn.trans_le (by exact_mod_cast hnn)
    exact (Real.lt_log_iff_exp_lt hNpos).2 hx
  let a := ((Finset.Ico N (2*N)).filter Nat.Prime).card
  let b := N-a
  have ha : a ≤ N := by
    dsimp [a]
    simpa [Nat.card_Ico, show 2*N-N = N by omega] using
      (Finset.card_filter_le (s:=Finset.Ico N (2*N)) (p:=Nat.Prime))
  have htheta : (a:ℝ) * Real.log N ≤ 2 * Real.log 4 * (N:ℝ) :=
    dyadicPrimeCard_log_bound N hN
  have hC : 0 < Real.log (4:ℝ) := Real.log_pos (by norm_num)
  have hdivpos : 0 < 4 * Real.log 4 / δ := by positivity
  have hL1 : 4 * Real.log 4 < Real.log (N:ℝ) := by
    dsimp [L] at hlog
    linarith
  have hL2 : 4 * Real.log 4 / δ < Real.log (N:ℝ) := by
    dsimp [L] at hlog
    linarith
  have ha0 : (0:ℝ) ≤ a := by positivity
  have hahalf : (a:ℝ) < (N:ℝ)/2 := by
    by_contra! hh
    have hap : 0 < (a:ℝ) := by linarith
    have ht := mul_lt_mul_of_pos_left hL1 hap
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*Real.log 4 by positivity)]
  have hadelta : (a:ℝ) < δ*(N:ℝ)/2 := by
    by_contra! hh
    have hap : 0 < (a:ℝ) := lt_of_lt_of_le (by positivity) hh
    have hterm : 0 ≤ 4 * Real.log 4 / δ := by positivity
    have ht := mul_lt_mul_of_pos_left hL2 hap
    have hc := mul_le_mul_of_nonneg_left hh hterm
    have he : (4 * Real.log 4 / δ) * (δ*(N:ℝ)/2) = 2*Real.log 4*(N:ℝ) := by
      field_simp [ne_of_gt hδ]
      ring
    rw [he] at hc
    nlinarith
  have halb : (b:ℝ) = (N:ℝ)-(a:ℝ) := by
    dsimp [b]
    exact Nat.cast_sub ha
  have hbpos : (0:ℝ) < b := by rw [halb]; linarith
  have hb : 0 < b := by exact_mod_cast hbpos
  refine ⟨N,hNB,hN,hb,?_⟩
  apply (div_lt_iff₀ hbpos).2
  rw [halb]
  have hm := mul_lt_mul_of_pos_left (show (N:ℝ)/2 < (N:ℝ)-(a:ℝ) by linarith) hδ
  linarith

end NextRiemannChallenge

namespace NextRiemannChallenge
open scoped BigOperators
open Finset

/-- Literal frozen integer SLPs constructed from the least-significant-bit-first
binary encodings of 29 and 23. No large coefficients or oracle. -/
def marginalSLP29 : Sigma IntSLP := binarySLP [true,false,true,true,true]
def marginalSLP23 : Sigma IntSLP := binarySLP [true,true,true,false,true]

theorem marginalSLP29_eval : marginalSLP29.2.eval = 29 := by
  rw [marginalSLP29,binarySLP_eval]
  decide

theorem marginalSLP23_eval : marginalSLP23.2.eval = 23 := by
  rw [marginalSLP23,binarySLP_eval]
  decide

theorem marginalSLP29_nonzero : marginalSLP29.2.eval ≠ 0 := by
  rw [marginalSLP29_eval]
  decide

theorem marginalSLP29_size : marginalSLP29.1 ≤ 11 := by
  exact binarySLP_size [true,false,true,true,true]

theorem marginalSLP23_size : marginalSLP23.1 ≤ 11 := by
  exact binarySLP_size [true,true,true,false,true]

theorem marginalDyadic20 :
    dyadicPrimes (20 : ℝ) = ({23,29,31,37} : Finset ℕ) := by
  ext n
  rw [dyadicPrimes]
  have hf : Nat.floor (2*(20 : ℝ)) + 1 = 41 := by norm_num
  rw [hf]
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
  rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Nat.cast_le]
  by_cases h : n < 41
  · interval_cases n <;> decide
  · omega

theorem marginalDyadic20_card : (dyadicPrimes (20 : ℝ)).card = 4 := by
  rw [marginalDyadic20]
  decide

/-- The diagonal twin tuple at n=29 is the only simultaneous-prime tuple
in the specified fixed dyadic window. -/
noncomputable def marginalTwinInputs : Finset ℕ :=
  (Finset.Ico 20 40).filter (fun n => n.Prime ∧ (n+2).Prime)

theorem marginalTwinInputs_exact : marginalTwinInputs = {29} := by
  ext n
  simp only [marginalTwinInputs,Finset.mem_filter,Finset.mem_Ico,Finset.mem_singleton]
  by_cases h : 20 ≤ n ∧ n < 40
  · obtain ⟨h₁,h₂⟩ := h
    interval_cases n <;> decide
  · simp [h]
    omega

theorem marginalTwinInputs_card : marginalTwinInputs.card = 1 := by
  rw [marginalTwinInputs_exact]
  decide

noncomputable def marginalCaptured (c : ℤ) : Finset ℕ :=
  (dyadicPrimes 20).filter (fun p => (p:ℤ) ∣ c)

noncomputable def marginalUncapturedTwinInputs (c : ℤ) : Finset ℕ :=
  marginalTwinInputs.filter (fun n => ¬ (n:ℤ) ∣ c ∧ ¬ ((n+2:ℕ):ℤ) ∣ c)

theorem marginalCapture29_exact : marginalCaptured marginalSLP29.2.eval = {29} := by
  rw [marginalCaptured,marginalSLP29_eval,marginalDyadic20]
  decide

theorem marginalCapture23_exact : marginalCaptured marginalSLP23.2.eval = {23} := by
  rw [marginalCaptured,marginalSLP23_eval,marginalDyadic20]
  decide

theorem marginalCapture29_half :
    2*(marginalCaptured marginalSLP29.2.eval).card ≤ (dyadicPrimes (20 : ℝ)).card := by
  rw [marginalCapture29_exact,marginalDyadic20_card]
  decide

theorem marginalCapture23_half :
    2*(marginalCaptured marginalSLP23.2.eval).card ≤ (dyadicPrimes (20 : ℝ)).card := by
  rw [marginalCapture23_exact,marginalDyadic20_card]
  decide

theorem marginalCapture29_no_escape :
    marginalUncapturedTwinInputs marginalSLP29.2.eval = ∅ := by
  rw [marginalUncapturedTwinInputs,marginalTwinInputs_exact,marginalSLP29_eval]
  decide

theorem marginalCapture23_escape :
    marginalUncapturedTwinInputs marginalSLP23.2.eval = {29} := by
  rw [marginalUncapturedTwinInputs,marginalTwinInputs_exact,marginalSLP23_eval]
  decide

/-- Two actual SLPs agree on the ambient captured-prime count, and the
twin-input count is fixed, yet their escaping twin counts differ. This
is a finite marginal obstruction, not a violation of QLPE's eventual scale. -/
theorem marginalSameCounts_differentOverlap :
    (marginalCaptured marginalSLP29.2.eval).card =
      (marginalCaptured marginalSLP23.2.eval).card ∧
    (marginalUncapturedTwinInputs marginalSLP29.2.eval).card = 0 ∧
    (marginalUncapturedTwinInputs marginalSLP23.2.eval).card = 1 := by
  rw [marginalCapture29_exact,marginalCapture23_exact,marginalCapture29_no_escape,marginalCapture23_escape]
  decide

end NextRiemannChallenge

namespace NextRiemannChallenge
open Polynomial

theorem marginalTwinFamily_values (n : ℕ) :
    (∀ P ∈ ([X, X+C 2] : List (Polynomial ℤ)), Nat.Prime ((P.eval (n:ℤ)).toNat)) ↔
      n.Prime ∧ (n+2).Prime := by
  have h1 : ((X : Polynomial ℤ).eval (n:ℤ)).toNat=n := by simp
  have h2 : ((X+C 2 : Polynomial ℤ).eval (n:ℤ)).toNat=n+2 := by
    rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    exact ⟨by simpa only [h1] using h X (Or.inl rfl),
      by simpa only [h2] using h (X+C 2) (Or.inr rfl)⟩
  · rintro ⟨ha,hb⟩ P (rfl|rfl)
    · simpa only [h1] using ha
    · simpa only [h2] using hb

theorem marginalTwinFamilyCount :
    familyPrimeCount ([X, X+C 2] : List (Polynomial ℤ))
      (fun P n => ((P.eval (n:ℤ)).toNat)) (Finset.Ico 20 40) = 1 := by
  rw [← marginalTwinInputs_card]
  unfold familyPrimeCount marginalTwinInputs
  congr 1
  ext n
  simp only [Finset.mem_filter,marginalTwinFamily_values]

theorem marginalTwinFamily_intercepted (n : ℕ) (hn : n ∈ Finset.Ico 20 40)
    (h : ∀ P ∈ ([X, X+C 2] : List (Polynomial ℤ)), Nat.Prime ((P.eval (n:ℤ)).toNat)) :
    ∃ P ∈ ([X, X+C 2] : List (Polynomial ℤ)), P.eval (n:ℤ) ∣ marginalSLP29.2.eval := by
  have hm : n ∈ marginalTwinInputs := by
    simp only [marginalTwinInputs,Finset.mem_filter]
    exact ⟨hn,(marginalTwinFamily_values n).mp h⟩
  rw [marginalTwinInputs_exact,Finset.mem_singleton] at hm
  subst n
  exact ⟨X,by simp,by rw [marginalSLP29_eval]; norm_num⟩

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- The joint statistic's capture coordinate is counted over input rows, not
merely ambient dyadic primes. These two genuine SLPs even agree on that
binary coordinate's full finite marginal. -/
noncomputable def marginalCapturedRows (c : ℤ) : Finset ℕ :=
  (Finset.Ico 20 40).filter (fun n => (n:ℤ) ∣ c ∨ ((n+2:ℕ):ℤ) ∣ c)

theorem marginalCaptureRows29_exact : marginalCapturedRows marginalSLP29.2.eval = {27,29} := by
  rw [marginalCapturedRows,marginalSLP29_eval]
  decide

theorem marginalCaptureRows23_exact : marginalCapturedRows marginalSLP23.2.eval = {21,23} := by
  rw [marginalCapturedRows,marginalSLP23_eval]
  decide

theorem marginalSameRows_differentOverlap :
    (marginalCapturedRows marginalSLP29.2.eval).card = (marginalCapturedRows marginalSLP23.2.eval).card ∧
    (marginalCapturedRows marginalSLP29.2.eval).card = 2 ∧
    (marginalTwinInputs).card = 1 ∧
    (marginalUncapturedTwinInputs marginalSLP29.2.eval).card = 0 ∧
    (marginalUncapturedTwinInputs marginalSLP23.2.eval).card = 1 := by
  rw [marginalCaptureRows29_exact,marginalCaptureRows23_exact,marginalTwinInputs_card,
    marginalCapture29_no_escape,marginalCapture23_escape]
  decide

end NextRiemannChallenge

namespace NextRiemannChallenge
namespace CampaignXIX
open Polynomial Finset
open scoped BigOperators

/-- Both dyadic endpoint conventions are required because the frozen
polynomial and SLP targets use distinct conventions. -/
noncomputable def markedWindow (x : ℝ) (closed : Bool) : Finset ℕ :=
  (Finset.range (Nat.floor (2*x)+1)).filter fun n =>
    x ≤ (n : ℝ) ∧ (closed = true ∨ (n : ℝ) < 2*x)

theorem markedWindow_mem (x : ℝ) (hx : 0 ≤ x) (closed : Bool) (n : ℕ) :
    n ∈ markedWindow x closed ↔
      x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*x ∧ (closed = true ∨ (n : ℝ) < 2*x) := by
  simp only [markedWindow,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  rw [Nat.le_floor_iff (by positivity : 0 ≤ 2*x)]
  tauto

theorem markedWindow_nat_halfOpen (N : ℕ) :
    markedWindow (N : ℝ) false = Finset.Ico N (2*N) := by
  ext n
  rw [markedWindow_mem _ (by positivity)]
  simp only [Bool.false_eq_true,false_or,Finset.mem_Ico]
  constructor
  · rintro ⟨h1,_,h2⟩
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  · rintro ⟨h1,h2⟩
    have h1' : (N:ℝ) ≤ n := by exact_mod_cast h1
    have h2' : (n:ℝ) < 2*(N:ℝ) := by exact_mod_cast h2
    exact ⟨h1',h2'.le,h2'⟩

def primeTuple (Ps : List (Polynomial ℤ)) (n : ℕ) : Prop :=
  ∀ P ∈ Ps, Nat.Prime (P.eval (n : ℤ)).natAbs

def capturesTuple (Ps : List (Polynomial ℤ)) (v : ℤ) (n : ℕ) : Prop :=
  ∃ P ∈ Ps, ((P.eval (n : ℤ)).natAbs : ℤ) ∣ v

def excessFactors (Ps : List (Polynomial ℤ)) (n : ℕ) : ℕ :=
  (Ps.map fun P => (P.eval (n : ℤ)).natAbs.primeFactors.card - 1).sum

/-- One joint generating function, not separate conjecture flags. The u
marker distinguishes strict prime tuples from all other inputs; the w
marker records whether any evaluated factor is captured by the SLP. -/
noncomputable def markedPartition (Ps : List (Polynomial ℤ)) (W : Finset ℕ)
    (v : ℤ) (z u w : ℂ) : ℂ := by
  classical
  exact ∑ n ∈ W, z ^ excessFactors Ps n *
    u ^ (if primeTuple Ps n then 0 else 1 : ℕ) *
    w ^ (if capturesTuple Ps v n then 1 else 0 : ℕ)

noncomputable def primeTuples (Ps : List (Polynomial ℤ)) (W : Finset ℕ) : Finset ℕ := by
  classical
  exact W.filter (primeTuple Ps)

noncomputable def nonprimeTuples (Ps : List (Polynomial ℤ)) (W : Finset ℕ) : Finset ℕ := by
  classical
  exact W.filter fun n => ¬ primeTuple Ps n

noncomputable def capturedTuples (Ps : List (Polynomial ℤ)) (W : Finset ℕ) (v : ℤ) : Finset ℕ := by
  classical
  exact (primeTuples Ps W).filter (capturesTuple Ps v)

noncomputable def escapedTuples (Ps : List (Polynomial ℤ)) (W : Finset ℕ) (v : ℤ) : Finset ℕ := by
  classical
  exact (primeTuples Ps W).filter fun n => ¬ capturesTuple Ps v n

def tube (δ : ℝ) (z : ℂ) : Prop :=
  ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧ ‖z - (t : ℂ)‖ < δ

theorem tube_zero {δ : ℝ} (hδ : 0 < δ) : tube δ 0 :=
  ⟨0,by norm_num,by simpa using hδ⟩

theorem tube_one {δ : ℝ} (hδ : 0 < δ) : tube δ 1 :=
  ⟨1,by norm_num,by simpa using hδ⟩

/-- The candidate subjected to the crucible, not a proposed admitted seat.
The same family-fixed tube is required in the analytic z coordinate and
strict-prime marker u; the escape coordinate includes the open unit disk.
Eligibility is the frozen quadratic-log circuit threshold. -/
def MixedPrimeEscapeTube : Prop :=
  ∀ Ps : List (Polynomial ℤ), PrimePolynomialFamily Ps →
    Ps.Pairwise (fun P Q => ¬ Associated P Q) → Admissible Ps →
    ∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (s : ℕ) (c : IntSLP s), c.eval ≠ 0 →
      ∀ x : ℝ, 2 ≤ x →
      Real.exp (C * (Real.log (s+2)) ^ (2+ε)) ≤ x →
      ∀ closed : Bool,
      (∀ n ∈ markedWindow x closed, ∀ P ∈ Ps, 2 ≤ P.eval (n : ℤ)) →
      ∀ z u w : ℂ, tube δ z → tube δ u → (tube δ w ∨ ‖w‖ < 1) →
        markedPartition Ps (markedWindow x closed) c.eval z u w ≠ 0

theorem markedPartition_all_one (Ps : List (Polynomial ℤ)) (W : Finset ℕ) (v : ℤ) :
    markedPartition Ps W v 1 1 1 = (W.card : ℂ) := by
  simp [markedPartition]

theorem markedPartition_unmarked (Ps : List (Polynomial ℤ)) (N : ℕ) (v : ℤ) (z : ℂ)
    (hN : 0 < N) :
    markedPartition Ps (Finset.Ico N (2*N)) v z 1 1 = (N : ℂ) * PolyPartition Ps N z := by
  simp only [markedPartition,excessFactors,one_pow,mul_one,PolyPartition]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem markedPartition_primeSlice (Ps : List (Polynomial ℤ)) (W : Finset ℕ)
    (v : ℤ) (w : ℂ) :
    markedPartition Ps W v 1 0 w =
      ((escapedTuples Ps W v).card : ℂ) + ((capturedTuples Ps W v).card : ℂ) * w := by
  classical
  have hterm : ∀ n : ℕ, (1:ℂ) ^ excessFactors Ps n *
      (0:ℂ) ^ (if primeTuple Ps n then 0 else 1 : ℕ) *
      w ^ (if capturesTuple Ps v n then 1 else 0 : ℕ) =
        (if primeTuple Ps n ∧ ¬ capturesTuple Ps v n then 1 else 0) +
        (if primeTuple Ps n ∧ capturesTuple Ps v n then w else 0) := by
    intro n
    by_cases hp : primeTuple Ps n <;> by_cases hc : capturesTuple Ps v n <;>
      simp [hp,hc]
  unfold markedPartition
  simp_rw [hterm,Finset.sum_add_distrib,← Finset.sum_filter]
  simp [escapedTuples,capturedTuples,primeTuples,Finset.filter_filter]

theorem markedPartition_nonprimeSlice (Ps : List (Polynomial ℤ)) (W : Finset ℕ)
    (v : ℤ) (u : ℂ) :
    markedPartition Ps W v 1 u 1 =
      ((primeTuples Ps W).card : ℂ) + ((nonprimeTuples Ps W).card : ℂ) * u := by
  classical
  have hterm : ∀ n : ℕ, (1:ℂ) ^ excessFactors Ps n *
      u ^ (if primeTuple Ps n then 0 else 1 : ℕ) *
      (1:ℂ) ^ (if capturesTuple Ps v n then 1 else 0 : ℕ) =
        (if primeTuple Ps n then 1 else 0) +
        (if ¬ primeTuple Ps n then u else 0) := by
    intro n
    by_cases hp : primeTuple Ps n <;> simp [hp]
  unfold markedPartition
  simp_rw [hterm,Finset.sum_add_distrib,← Finset.sum_filter]
  simp [primeTuples,nonprimeTuples]

theorem captured_escaped_card (Ps : List (Polynomial ℤ)) (W : Finset ℕ) (v : ℤ) :
    (capturedTuples Ps W v).card + (escapedTuples Ps W v).card = (primeTuples Ps W).card := by
  classical
  exact Finset.card_filter_add_card_filter_not _

/-- The exact closest-zero radius of a nonconstant affine partition with
nonnegative integer coefficients. This is unconditional and sharp. -/
theorem affinePartition_disk_iff (a b : ℕ) (hb : 0 < b) (δ : ℝ) :
    (∀ w : ℂ, ‖w‖ < δ → (a:ℂ)+(b:ℂ)*w ≠ 0) ↔ δ ≤ (a:ℝ)/(b:ℝ) := by
  have hbR : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hbC : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hnonneg : 0 ≤ (a:ℝ)/(b:ℝ) := by positivity
  let root : ℂ := (-((a:ℝ)/(b:ℝ)) : ℝ)
  have hz : (a:ℂ)+(b:ℂ)*root = 0 := by
    dsimp [root]
    push_cast
    field_simp
    ring
  have hn : ‖root‖ = (a:ℝ)/(b:ℝ) := by
    simp [root]
  constructor
  · intro h
    by_contra! hlt
    exact h root (hn ▸ hlt) hz
  · intro h w hw hzero
    have hre : w = root := by
      have he : (b:ℂ)*w = (b:ℂ)*root := by linear_combination hzero - hz
      exact mul_left_cancel₀ hbC he
    rw [hre,hn] at hw
    exact (not_lt_of_ge h) hw

theorem singletonX_family : PrimePolynomialFamily [(Polynomial.X : Polynomial ℤ)] := by
  refine ⟨by simp,?_⟩
  intro P hP
  simp only [List.mem_singleton] at hP
  subst P
  simp [Polynomial.irreducible_X]

theorem singletonX_admissible : Admissible [(Polynomial.X : Polynomial ℤ)] := by
  intro p hp
  refine ⟨1,?_⟩
  intro P hP
  simp only [List.mem_singleton] at hP
  subst P
  have h1 : ¬ (p:ℤ) ∣ (1:ℤ) :=
    fun h => hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h))
  simpa using h1

theorem singletonX_primeTuple (n : ℕ) :
    primeTuple [(Polynomial.X : Polynomial ℤ)] n ↔ n.Prime := by
  simp [primeTuple]

theorem singletonX_capturesTuple (v : ℤ) (n : ℕ) :
    capturesTuple [(Polynomial.X : Polynomial ℤ)] v n ↔ (n:ℤ) ∣ v := by
  simp [capturesTuple]

theorem singletonX_closed_primes (x : ℝ) (hx : 0 ≤ x) :
    primeTuples [(Polynomial.X : Polynomial ℤ)] (markedWindow x true) = dyadicPrimes x := by
  classical
  ext n
  simp only [primeTuples,Finset.mem_filter,singletonX_primeTuple]
  rw [markedWindow_mem _ hx,dyadicPrimes_mem_iff _ hx]
  simp; tauto

theorem singletonX_halfOpen_primes (N : ℕ) :
    primeTuples [(Polynomial.X : Polynomial ℤ)] (Finset.Ico N (2*N)) =
      (Finset.Ico N (2*N)).filter Nat.Prime := by
  classical
  ext n
  simp [primeTuples,singletonX_primeTuple]

theorem singletonX_positive (x : ℝ) (hx : 2 ≤ x) (closed : Bool) :
    ∀ n ∈ markedWindow x closed, ∀ P ∈ [(Polynomial.X : Polynomial ℤ)], 2 ≤ P.eval (n : ℤ) := by
  intro n hn P hP
  simp only [List.mem_singleton] at hP
  subst P
  have h := (markedWindow_mem x (by linarith) closed n).mp hn
  simp only [Polynomial.eval_X]
  exact_mod_cast hx.trans h.1

/-- Projection onto the original diagonal tube, with its literal half-open
integer window and normalization. -/
theorem mixedTube_implies_polyUFZTF (h : MixedPrimeEscapeTube) : PolyUFZTF := by
  intro Ps hf hpair ha
  obtain ⟨δ,C,hδ,hC,hL⟩ := h Ps hf hpair ha 1 (by norm_num)
  let B : ℕ := max 3 (Nat.ceil (Real.exp (C*(Real.log (0+2))^(2+(1:ℝ)))))
  refine ⟨δ,hδ,B,le_max_left _ _,?_⟩
  intro N hN hpos z hz
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  have hN2 : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hT : Real.exp (C*(Real.log (0+2))^(2+(1:ℝ))) ≤ (N:ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hP : ∀ n ∈ markedWindow (N:ℝ) false, ∀ P ∈ Ps, 2 ≤ P.eval (n:ℤ) := by
    rw [markedWindow_nat_halfOpen]
    exact hpos
  have hc : (IntSLP.one).eval ≠ 0 := by decide
  have hzero := hL 0 IntSLP.one hc (N:ℝ) hN2 (by simpa using hT) false hP
    z 1 1 hz (tube_one hδ) (Or.inl (tube_one hδ))
  rw [markedWindow_nat_halfOpen,markedPartition_unmarked _ _ _ _ (by omega)] at hzero
  exact fun hbad => hzero (by simp [hbad])

theorem singletonX_prime_nonprime_card (N : ℕ) :
    (nonprimeTuples [(Polynomial.X : Polynomial ℤ)] (Finset.Ico N (2*N))).card =
      N - ((Finset.Ico N (2*N)).filter Nat.Prime).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.Ico N (2*N)) (p := primeTuple [(Polynomial.X : Polynomial ℤ)])
  change (primeTuples [(Polynomial.X : Polynomial ℤ)] (Finset.Ico N (2*N))).card +
    (nonprimeTuples [(Polynomial.X : Polynomial ℤ)] (Finset.Ico N (2*N))).card =
    (Finset.Ico N (2*N)).card at h
  rw [singletonX_halfOpen_primes,Nat.card_Ico] at h
  omega

/-- Tight boundary for this projected mark: exactly the original dyadic
majority inequality, including the equality and zero-capture cases. -/
theorem singletonPrimeSlice_disk_iff (x : ℝ) (hx : 2 ≤ x) (v : ℤ) :
    (∀ w : ℂ, ‖w‖ < 1 →
      markedPartition [(Polynomial.X : Polynomial ℤ)] (markedWindow x true) v 1 0 w ≠ 0) ↔
    2*((dyadicPrimes x).filter fun (p:ℕ) => (p:ℤ) ∣ v).card ≤ (dyadicPrimes x).card := by
  let W := markedWindow x true
  let Ps : List (Polynomial ℤ) := [Polynomial.X]
  let a := (escapedTuples Ps W v).card
  let b := (capturedTuples Ps W v).card
  have hpr : primeTuples Ps W = dyadicPrimes x := singletonX_closed_primes x (by linarith)
  have hb : capturedTuples Ps W v = (dyadicPrimes x).filter fun (p:ℕ) => (p:ℤ) ∣ v := by
    classical
    ext n
    simp [capturedTuples,hpr,Ps,singletonX_capturesTuple]
  have hab : b+a = (dyadicPrimes x).card := by
    rw [← hpr]
    exact captured_escaped_card Ps W v
  have hpos : 0 < (dyadicPrimes x).card := Finset.card_pos.mpr (dyadicPrimes_nonempty x hx)
  rw [← hb]
  change (∀ w : ℂ, ‖w‖ < 1 → markedPartition Ps W v 1 0 w ≠ 0) ↔ 2*b ≤ _
  simp only [markedPartition_primeSlice]
  change (∀ w : ℂ, ‖w‖ < 1 → (a:ℂ)+(b:ℂ)*w ≠ 0) ↔ 2*b ≤ _
  by_cases hb0 : b = 0
  · have ha : 0 < a := by omega
    have haC : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    simp [hb0,haC]
  have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
  rw [affinePartition_disk_iff a b hbpos 1]
  rw [le_div_iff₀ (by exact_mod_cast hbpos : 0 < (b:ℝ)),one_mul]
  constructor
  · intro h
    have hba : b ≤ a := by exact_mod_cast h
    omega
  · intro h
    have hba : b ≤ a := by omega
    exact_mod_cast hba

/-- Projection onto the exact frozen quadratic-log majority threshold.
The strict-prime marker removes proper powers before taking the w slice. -/
theorem mixedTube_implies_QLPE (h : MixedPrimeEscapeTube) : QLPE := by
  intro ε hε
  obtain ⟨δ,C,hδ,hC,hL⟩ :=
    h [Polynomial.X] singletonX_family (by simp) singletonX_admissible ε hε
  refine ⟨C,hC,?_⟩
  intro s c hc x hx hT
  apply (singletonPrimeSlice_disk_iff x hx c.eval).mp
  intro w hw
  exact hL s c hc x hx hT true (singletonX_positive x hx true) 1 0 w
    (tube_one hδ) (tube_zero hδ) (Or.inr hw)

/-- This is a comparator identity, not an additional proposed conjecture:
the singleton conditional-prime slice recovers precisely frozen QLPE. -/
theorem QLPE_iff_singletonSlice :
    QLPE ↔
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, ∀ c : IntSLP s,
      c.eval ≠ 0 → ∀ x : ℝ, 2 ≤ x →
      Real.exp (C*(Real.log (s+2))^(2+ε)) ≤ x →
      ∀ w : ℂ, ‖w‖ < 1 →
        markedPartition [(Polynomial.X : Polynomial ℤ)] (markedWindow x true) c.eval 1 0 w ≠ 0 := by
  constructor
  · intro h ε hε
    obtain ⟨C,hC,hL⟩ := h ε hε
    exact ⟨C,hC,fun s c hc x hx hT =>
      (singletonPrimeSlice_disk_iff x hx c.eval).mpr (hL s c hc x hx hT)⟩
  · intro h ε hε
    obtain ⟨C,hC,hL⟩ := h ε hε
    exact ⟨C,hC,fun s c hc x hx hT =>
      (singletonPrimeSlice_disk_iff x hx c.eval).mp (hL s c hc x hx hT)⟩

/-- Concrete positive calibration: at the exact half-capture boundary the
open escape disk is genuinely zero-free, not an empty prime slice. -/
theorem singletonSlice_half_capture_calibration :
    (∀ w : ℂ, ‖w‖ < 1 →
      markedPartition [(Polynomial.X : Polynomial ℤ)] (markedWindow 2 true)
        (IntSLP.add IntSLP.one 0 0).eval 1 0 w ≠ 0) := by
  apply (singletonPrimeSlice_disk_iff 2 (by norm_num) _).mpr
  rw [qlpe_half_equality_witness.1,qlpe_half_equality_witness.2]

/-- Counterexample-first obstruction: even c=1 and z=w=1 leave an affine
nonprime-marker factor with a zero arbitrarily near the tube endpoint 0.
The scale N may exceed any prescribed threshold. -/
theorem singletonX_binaryMarker_no_uniform_disk (δ : ℝ) (hδ : 0 < δ) (B : ℕ) :
    ∃ N ≥ B, 2 ≤ N ∧ ∃ u : ℂ, ‖u‖ < δ ∧
      markedPartition [(Polynomial.X : Polynomial ℤ)] (Finset.Ico N (2*N)) 1 1 u 1 = 0 := by
  obtain ⟨N,hNB,hN,hb,hratio⟩ := exists_dyadic_prime_density_ratio δ hδ B
  let a := ((Finset.Ico N (2*N)).filter Nat.Prime).card
  let b := N-a
  have H : ¬ (∀ u : ℂ, ‖u‖ < δ → (a:ℂ)+(b:ℂ)*u ≠ 0) := by
    intro h
    have hle := (affinePartition_disk_iff a b hb δ).mp h
    exact (not_lt_of_ge hle) hratio
  push Not at H
  obtain ⟨u,hu,hzero⟩ := H
  refine ⟨N,hNB,hN,u,hu,?_⟩
  rw [markedPartition_nonprimeSlice,singletonX_halfOpen_primes,singletonX_prime_nonprime_card]
  exact hzero

/-- The full three-coordinate candidate fails analytically on the admissible
degree-one singleton and the zero-gate SLP. No frozen conjecture is refuted. -/
theorem mixedPrimeEscapeTube_refuted : ¬ MixedPrimeEscapeTube := by
  intro h
  obtain ⟨δ,C,hδ,hC,hL⟩ :=
    h [Polynomial.X] singletonX_family (by simp) singletonX_admissible 1 (by norm_num)
  let B := Nat.ceil (Real.exp (C*(Real.log (0+2))^(2+(1:ℝ))))
  obtain ⟨N,hNB,hN,u,hu,hzero⟩ := singletonX_binaryMarker_no_uniform_disk δ hδ B
  have hx : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hBc : Real.exp (C*(Real.log (0+2))^(2+(1:ℝ))) ≤ (B:ℝ) := by
    exact Nat.le_ceil _
  have hT : Real.exp (C*(Real.log (0+2))^(2+(1:ℝ))) ≤ (N:ℝ) :=
    hBc.trans (by exact_mod_cast hNB)
  have hc : (IntSLP.one).eval ≠ 0 := by decide
  have hz := hL 0 IntSLP.one hc (N:ℝ) hx (by simpa using hT) false
    (singletonX_positive _ hx false) 1 u 1 (tube_one hδ)
    ⟨0,by norm_num,by simpa using hu⟩ (Or.inl (tube_one hδ))
  rw [markedWindow_nat_halfOpen] at hz
  have he : (IntSLP.one).eval = 1 := rfl
  rw [he] at hz
  exact hz hzero


/-- All u/z marginal values ignore the SLP, not just their counts. -/
theorem markedPartition_ignore_capture (Ps : List (Polynomial ℤ)) (W : Finset ℕ)
    (v v' : ℤ) (z u : ℂ) :
    markedPartition Ps W v z u 1 = markedPartition Ps W v' z u 1 := by
  simp [markedPartition]

noncomputable def capturedRows (Ps : List (Polynomial ℤ)) (W : Finset ℕ) (v : ℤ) : Finset ℕ := by
  classical
  exact W.filter (capturesTuple Ps v)

noncomputable def escapedRows (Ps : List (Polynomial ℤ)) (W : Finset ℕ) (v : ℤ) : Finset ℕ := by
  classical
  exact W.filter fun n => ¬ capturesTuple Ps v n

theorem captured_escaped_rows_card (Ps : List (Polynomial ℤ)) (W : Finset ℕ) (v : ℤ) :
    (capturedRows Ps W v).card + (escapedRows Ps W v).card = W.card := by
  classical
  exact Finset.card_filter_add_card_filter_not _

theorem markedPartition_captureMarginal (Ps : List (Polynomial ℤ)) (W : Finset ℕ)
    (v : ℤ) (w : ℂ) :
    markedPartition Ps W v 1 1 w =
      ((escapedRows Ps W v).card : ℂ) + ((capturedRows Ps W v).card : ℂ)*w := by
  classical
  have hterm : ∀ n : ℕ, (1:ℂ) ^ excessFactors Ps n *
      (1:ℂ) ^ (if primeTuple Ps n then 0 else 1 : ℕ) *
      w ^ (if capturesTuple Ps v n then 1 else 0 : ℕ) =
        (if ¬ capturesTuple Ps v n then 1 else 0) +
        (if capturesTuple Ps v n then w else 0) := by
    intro n
    by_cases hc : capturesTuple Ps v n <;> simp [hc]
  unfold markedPartition
  simp_rw [hterm,Finset.sum_add_distrib,← Finset.sum_filter]
  simp [capturedRows,escapedRows]

theorem twin_primeTuple (n : ℕ) :
    primeTuple ([Polynomial.X, Polynomial.X + Polynomial.C 2] : List (Polynomial ℤ)) n ↔
      n.Prime ∧ (n+2).Prime := by
  have h1 : ((Polynomial.X : Polynomial ℤ).eval (n:ℤ)).natAbs = n := by simp
  have h2 : ((Polynomial.X + Polynomial.C 2 : Polynomial ℤ).eval (n:ℤ)).natAbs = n+2 := by
    rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    change ((n:ℤ) + ((2:ℕ):ℤ)).natAbs = n+2
    rw [← Int.natCast_add,Int.natAbs_natCast]
  simp only [primeTuple,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    exact ⟨by simpa only [h1] using h _ (Or.inl rfl),
      by simpa only [h2] using h _ (Or.inr rfl)⟩
  · rintro ⟨ha,hb⟩ P (rfl|rfl)
    · simpa only [h1] using ha
    · simpa only [h2] using hb

theorem twin_capturesTuple (v : ℤ) (n : ℕ) :
    capturesTuple ([Polynomial.X, Polynomial.X + Polynomial.C 2] : List (Polynomial ℤ)) v n ↔
      (n:ℤ) ∣ v ∨ ((n+2:ℕ):ℤ) ∣ v := by
  have h1 : ((Polynomial.X : Polynomial ℤ).eval (n:ℤ)).natAbs = n := by simp
  have h2 : ((Polynomial.X + Polynomial.C 2 : Polynomial ℤ).eval (n:ℤ)).natAbs = n+2 := by
    rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    change ((n:ℤ) + ((2:ℕ):ℤ)).natAbs = n+2
    rw [← Int.natCast_add,Int.natAbs_natCast]
  simp only [capturesTuple,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨P,(rfl|rfl),h⟩
    · exact Or.inl (by simpa only [h1] using h)
    · exact Or.inr (by simpa only [h2] using h)
  · rintro (ha|hb)
    · exact ⟨Polynomial.X,Or.inl rfl,by simpa only [h1] using ha⟩
    · exact ⟨Polynomial.X+Polynomial.C 2,Or.inr rfl,by simpa only [h2] using hb⟩

noncomputable abbrev twinPs : List (Polynomial ℤ) := [Polynomial.X,Polynomial.X+Polynomial.C 2]
abbrev window20 : Finset ℕ := Finset.Ico 20 40

theorem twin_primeRows_exact : primeTuples twinPs window20 = marginalTwinInputs := by
  classical
  ext n
  simp only [primeTuples,marginalTwinInputs,Finset.mem_filter]
  have h : primeTuple twinPs n ↔ n.Prime ∧ (n+2).Prime := twin_primeTuple n
  rw [h]

theorem twin_capturedRows_exact (v : ℤ) :
    capturedRows twinPs window20 v = marginalCapturedRows v := by
  classical
  ext n
  simp only [capturedRows,marginalCapturedRows,Finset.mem_filter]
  have h : capturesTuple twinPs v n ↔ (n:ℤ) ∣ v ∨ ((n+2:ℕ):ℤ) ∣ v := twin_capturesTuple v n
  rw [h]

theorem twin_escapedTuples_exact (v : ℤ) :
    escapedTuples twinPs window20 v = marginalUncapturedTwinInputs v := by
  classical
  ext n
  simp only [escapedTuples,twin_primeRows_exact,marginalUncapturedTwinInputs,Finset.mem_filter]
  have h : capturesTuple twinPs v n ↔ (n:ℤ) ∣ v ∨ ((n+2:ℕ):ℤ) ∣ v := twin_capturesTuple v n
  rw [h,not_or]

/-- Genuine mixed-cell screen: the two SLPs produce identical separate
mark marginals as functions, yet distinct joint values at (1,0,0). This is
a finite exact obstruction to marginal reconstruction, not an asymptotic
refutation of either frozen target. -/
theorem mixedMarks_sameMarginals_differentJoint :
    (∀ z u : ℂ, markedPartition twinPs window20 marginalSLP29.2.eval z u 1 =
      markedPartition twinPs window20 marginalSLP23.2.eval z u 1) ∧
    (∀ w : ℂ, markedPartition twinPs window20 marginalSLP29.2.eval 1 1 w =
      markedPartition twinPs window20 marginalSLP23.2.eval 1 1 w) ∧
    markedPartition twinPs window20 marginalSLP29.2.eval 1 0 0 = 0 ∧
    markedPartition twinPs window20 marginalSLP23.2.eval 1 0 0 = 1 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := marginalSameRows_differentOverlap
  refine ⟨fun z u => markedPartition_ignore_capture _ _ _ _ z u,?_,?_,?_⟩
  · intro w
    rw [markedPartition_captureMarginal,markedPartition_captureMarginal]
    have hc : (capturedRows twinPs window20 marginalSLP29.2.eval).card =
        (capturedRows twinPs window20 marginalSLP23.2.eval).card := by
      rw [twin_capturedRows_exact,twin_capturedRows_exact]
      exact h1
    have hn1 := captured_escaped_rows_card twinPs window20 marginalSLP29.2.eval
    have hn2 := captured_escaped_rows_card twinPs window20 marginalSLP23.2.eval
    have he : (escapedRows twinPs window20 marginalSLP29.2.eval).card =
        (escapedRows twinPs window20 marginalSLP23.2.eval).card := by omega
    rw [hc,he]
  · rw [markedPartition_primeSlice,twin_escapedTuples_exact,h4]
    simp
  · rw [markedPartition_primeSlice,twin_escapedTuples_exact,h5]
    simp


/-- The independent projection proof followed by the frozen all-degree
proper-power deletion theorem. The refutation is not used in this bridge. -/
theorem mixedTube_implies_schinzelH (h : MixedPrimeEscapeTube) : SchinzelH :=
  polyUFZTF_implies_schinzelH (mixedTube_implies_polyUFZTF h)

/-- The intended mixed law, independently of the projection theorems:
a majority of the actual prime tuples escapes every eligible nonzero SLP,
and at least one tuple escapes. Empty prime slices cannot satisfy it. -/
theorem mixedTube_mixed_slice (h : MixedPrimeEscapeTube)
    (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps)
    (hpair : Ps.Pairwise (fun P Q => ¬ Associated P Q)) (ha : Admissible Ps)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (c : IntSLP s), c.eval ≠ 0 →
      ∀ x : ℝ, 2 ≤ x →
      Real.exp (C * (Real.log (s+2)) ^ (2+ε)) ≤ x →
      ∀ closed : Bool,
      (∀ n ∈ markedWindow x closed, ∀ P ∈ Ps, 2 ≤ P.eval (n : ℤ)) →
      0 < (escapedTuples Ps (markedWindow x closed) c.eval).card ∧
        (capturedTuples Ps (markedWindow x closed) c.eval).card ≤
          (escapedTuples Ps (markedWindow x closed) c.eval).card := by
  obtain ⟨δ,C,hδ,hC,hL⟩ := h Ps hf hpair ha ε hε
  refine ⟨C,hC,?_⟩
  intro s c hc x hx hT closed hpos
  let a := (escapedTuples Ps (markedWindow x closed) c.eval).card
  let b := (capturedTuples Ps (markedWindow x closed) c.eval).card
  have hD : ∀ w : ℂ, ‖w‖ < 1 → (a:ℂ)+(b:ℂ)*w ≠ 0 := by
    intro w hw
    have hz := hL s c hc x hx hT closed hpos 1 0 w
      (tube_one hδ) (tube_zero hδ) (Or.inr hw)
    rw [markedPartition_primeSlice] at hz
    exact hz
  have h0 := hD 0 (by simp)
  have haC : (a:ℂ) ≠ 0 := by simpa using h0
  have haN : 0 < a := by
    by_contra! hh
    have he : a = 0 := by omega
    simp [he] at haC
  refine ⟨haN,?_⟩
  change b ≤ a
  by_cases hb0 : b = 0
  · omega
  have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
  have hratio := (affinePartition_disk_iff a b hbpos 1).mp hD
  have hreal := (le_div_iff₀ (by exact_mod_cast hbpos : 0 < (b:ℝ))).mp hratio
  rw [one_mul] at hreal
  exact_mod_cast hreal

end CampaignXIX
end NextRiemannChallenge
