module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.CampaignXIXPhaseOne
public import NextRiemannChallenge.QLPEImplications
public import Mathlib.Tactic.IntervalCases
public import Mathlib.NumberTheory.Fermat

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge
open Polynomial Finset
open scoped BigOperators

/-- An eight-gate constant-free straight-line program, with register file
1,2,4,6,16,17,36,37,629. Its output is the product of the two actual
prime values of X²+1 in the chosen input window. -/
def captureLandauSLP : IntSLP 8 :=
  .mul (.add (.mul (.add (.mul (.add (.mul (.add .one 0 0) 1 1) 2 1) 2 2) 4 0) 3 3) 6 0) 5 7

theorem captureLandauSLP_eval : captureLandauSLP.eval = 629 := by decide

theorem captureLandauSLP_nonzero : captureLandauSLP.eval ≠ 0 := by
  rw [captureLandauSLP_eval]
  decide

theorem captureLandauSLP_product :
    captureLandauSLP.eval =
      ((X^2+1 : Polynomial ℤ).eval 4) * ((X^2+1 : Polynomial ℤ).eval 6) := by
  rw [captureLandauSLP_eval]
  norm_num

/-- The input scale is `[4,8)`; in particular the output scale is not
interchangeable with the input scale. -/
noncomputable def captureLandauInputs : Finset ℕ :=
  (Finset.Ico 4 8).filter (fun n => (n^2+1).Prime)

theorem captureLandauInputs_exact : captureLandauInputs = {4,6} := by
  rw [captureLandauInputs]
  decide

theorem captureLandauInputs_card : captureLandauInputs.card = 2 := by
  rw [captureLandauInputs_exact]
  decide

theorem captureLandauPolynomial_eval (n : ℕ) :
    ((X^2+1 : Polynomial ℤ).eval (n:ℤ)).toNat = n^2+1 := by
  have h : 0 ≤ (n:ℤ)^2+1 := by positivity
  simp only [Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one]
  exact_mod_cast Int.toNat_of_nonneg h

theorem captureLandauFamilyCount :
    familyPrimeCount [(X^2+1 : Polynomial ℤ)]
      (fun P n => ((P.eval (n:ℤ)).toNat)) (Finset.Ico 4 8) = 2 := by
  calc
    _ = captureLandauInputs.card := by
      unfold familyPrimeCount captureLandauInputs
      congr 1
      ext n
      simp only [Finset.mem_filter,List.mem_singleton,forall_eq,captureLandauPolynomial_eval]
    _ = 2 := captureLandauInputs_card

theorem captureLandauAllPrimeValues (n : ℕ) (hn : n∈Finset.Ico 4 8)
    (hp : (((X^2+1 : Polynomial ℤ).eval (n:ℤ)).toNat).Prime) :
    ((X^2+1 : Polynomial ℤ).eval (n:ℤ)) ∣ captureLandauSLP.eval := by
  have hm : n∈captureLandauInputs := by
    simp only [captureLandauInputs,Finset.mem_filter]
    exact ⟨hn,by rwa [captureLandauPolynomial_eval] at hp⟩
  rw [captureLandauInputs_exact] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl <;> norm_num [captureLandauSLP_eval]

noncomputable def captureLandauEscapes (c : ℤ) : Finset ℕ :=
  captureLandauInputs.filter (fun n => ¬ ((n:ℤ)^2+1) ∣ c)

theorem captureLandauEscapes629 : captureLandauEscapes captureLandauSLP.eval=∅ := by
  rw [captureLandauEscapes,captureLandauInputs_exact,captureLandauSLP_eval]
  decide

theorem captureLandauEscapes1 : captureLandauEscapes IntSLP.one.eval = {4,6} := by
  rw [captureLandauEscapes,captureLandauInputs_exact]
  decide

theorem captureLandauEscapesContrast :
    (captureLandauEscapes captureLandauSLP.eval).card = 0 ∧
    (captureLandauEscapes IntSLP.one.eval).card = 2 := by
  rw [captureLandauEscapes629,captureLandauEscapes1]
  decide

theorem captureDyadic4 : dyadicPrimes (4 : ℝ) = ({5,7} : Finset ℕ) := by
  ext n
  rw [dyadicPrimes]
  have hf : Nat.floor (2*(4 : ℝ)) + 1 = 9 := by norm_num
  rw [hf]
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,Nat.cast_le]
  by_cases h : n<9
  · interval_cases n <;> decide
  · omega

theorem captureDyadic16 : dyadicPrimes (16 : ℝ) = ({17,19,23,29,31} : Finset ℕ) := by
  ext n
  rw [dyadicPrimes]
  have hf : Nat.floor (2*(16 : ℝ)) + 1 = 33 := by norm_num
  rw [hf]
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
  rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num,Nat.cast_le]
  by_cases h : n<33
  · interval_cases n <;> decide
  · omega

theorem captureDyadic32 : dyadicPrimes (32 : ℝ) = ({37,41,43,47,53,59,61} : Finset ℕ) := by
  ext n
  rw [dyadicPrimes]
  have hf : Nat.floor (2*(32 : ℝ)) + 1 = 65 := by norm_num
  rw [hf]
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
  rw [show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num,Nat.cast_le]
  by_cases h : n<65
  · interval_cases n <;> decide
  · omega

noncomputable def captureAmbient (c : ℤ) (Y : ℝ) : Finset ℕ :=
  (dyadicPrimes Y).filter (fun p => (p:ℤ) ∣ c)

theorem captureAmbient4 : captureAmbient captureLandauSLP.eval 4 = ∅ := by
  rw [captureAmbient,captureDyadic4,captureLandauSLP_eval]
  decide

theorem captureAmbient16 : captureAmbient captureLandauSLP.eval 16 = {17} := by
  rw [captureAmbient,captureDyadic16,captureLandauSLP_eval]
  decide

theorem captureAmbient32 : captureAmbient captureLandauSLP.eval 32 = {37} := by
  rw [captureAmbient,captureDyadic32,captureLandauSLP_eval]
  decide

theorem captureAmbientOne4 : captureAmbient IntSLP.one.eval 4 = ∅ := by
  rw [captureAmbient,captureDyadic4]
  decide

/-- On the actual prime-value scales both half-density inequalities hold,
while every prime-valued input is captured. No eventual threshold on the
circuit length and dyadic scale is asserted. -/
theorem captureValueScaleHalf :
    2*(captureAmbient captureLandauSLP.eval 16).card ≤ (dyadicPrimes 16).card ∧
    2*(captureAmbient captureLandauSLP.eval 32).card ≤ (dyadicPrimes 32).card := by
  rw [captureAmbient16,captureAmbient32,captureDyadic16,captureDyadic32]
  decide

theorem captureInputScaleIndistinguishable :
    (captureAmbient captureLandauSLP.eval 4).card =
      (captureAmbient IntSLP.one.eval 4).card ∧
    (captureAmbient captureLandauSLP.eval 4).card = 0 ∧
    (captureLandauEscapes captureLandauSLP.eval).card = 0 ∧
    (captureLandauEscapes IntSLP.one.eval).card = 2 := by
  rw [captureAmbient4,captureAmbientOne4,captureLandauEscapes629,captureLandauEscapes1]
  decide

theorem captureLandauAdmissible :
    PrimePolynomialFamily [(X^2+1 : Polynomial ℤ)] ∧ Admissible [(X^2+1 : Polynomial ℤ)] :=
  ⟨primePolynomialFamily_landau,admissible_landau⟩

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- The alternating-series divisibility identity, formalized without a
factorization oracle. In particular a²+1 divides a^{2(2k+1)}+1. This is
an algebraic source of exact capture on odd exponent chains, not a
statement of the number of prime values in those chains. -/
theorem captureOddPowerDivides (a : ℤ) (k : ℕ) :
    a+1 ∣ a^(2*k+1)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨a^2*c-(a-1),?_⟩
    rw [show (2*(k+1)+1) = (2*k+1)+2 by omega,pow_add]
    calc
      a^(2*k+1)*a^2+1 =
        a^2*(a^(2*k+1)+1) - (a+1)*(a-1) := by ring
      _ = (a+1)*(a^2*c-(a-1)) := by rw [hc]; ring

theorem captureLandauOddPowerDivides (a : ℤ) (k : ℕ) :
    (a^2+1) ∣ a^(2*(2*k+1))+1 := by
  rw [pow_mul]
  exact captureOddPowerDivides (a^2) k

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- The same algebraic capture chain cannot itself supply new strict
prime values of X²+1: odd exponents greater than one introduce a proper
positive divisor. This excludes conflating algebraic capture with the
mixed strict-prime noncapture problem. -/
theorem captureLandauOddPowerNotPrime (a k : ℕ) (ha : 2 ≤ a) (hk : 0 < k) :
    ¬ Nat.Prime ((a^(2*k+1))^2+1) := by
  intro hp
  have hi := captureLandauOddPowerDivides (a:ℤ) k
  rw [show 2*(2*k+1)=(2*k+1)*2 by omega,pow_mul] at hi
  have hd : a^2+1 ∣ (a^(2*k+1))^2+1 := by exact_mod_cast hi
  have hs : a^2 < a^((2*k+1)*2) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  rw [pow_mul] at hs
  rcases (Nat.dvd_prime hp).mp hd with h|h
  · have hpos : 0 < a^2 := pow_pos (by omega) _
    omega
  · omega

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- Linear-size constructive capture upper bound for all Landau values
up to the chosen cutoff. It uses the saved counter and product, not
large built-in integer constants. -/
def captureLandauCounter (n : ℕ) : Fin (4*n+2) := ⟨4*n-2,by omega⟩

def captureLandauProductTrace : (n : ℕ) → IntSLP (4*n+1)
  | 0 => .add .one 0 0
  | n+1 =>
    let c := captureLandauProductTrace n
    let i := IntSLP.add c (captureLandauCounter n) 0
    let z := IntSLP.mul i (Fin.last (4*n+2)) (Fin.last (4*n+2))
    let p := IntSLP.add z (Fin.last (4*n+3)) 0
    IntSLP.mul p (Fin.last (4*n+1)).castSucc.castSucc.castSucc (Fin.last (4*n+4))

theorem captureLandauProductTrace_counter (n : ℕ) :
    (captureLandauProductTrace n).registers (captureLandauCounter n) = ((n+1:ℕ):ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi : captureLandauCounter (n+1) =
        (Fin.last (4*n+2)).castSucc.castSucc.castSucc := by
      apply Fin.ext
      simp [captureLandauCounter]
      omega
    rw [captureLandauProductTrace,hi,intSLP_mul_old_register,intSLP_add_old_register,
      intSLP_mul_old_register]
    change (IntSLP.add (captureLandauProductTrace n) (captureLandauCounter n) 0).eval = _
    rw [intSLP_eval_add,ih,intSLP_register_zero]
    push_cast; ring

theorem captureLandauProductTrace_eval (n : ℕ) :
    (captureLandauProductTrace n).eval = ∏ i ∈ Finset.range (n+1), (((i:ℤ)+1)^2+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [captureLandauProductTrace,intSLP_eval_mul,intSLP_add_old_register,
      intSLP_mul_old_register,intSLP_add_old_register]
    change (captureLandauProductTrace n).eval *
      (IntSLP.add (IntSLP.mul (IntSLP.add (captureLandauProductTrace n)
        (captureLandauCounter n) 0) (Fin.last (4*n+2)) (Fin.last (4*n+2)))
        (Fin.last (4*n+3)) 0).eval = _
    rw [intSLP_eval_add,intSLP_register_zero]
    change (captureLandauProductTrace n).eval *
      ((IntSLP.mul (IntSLP.add (captureLandauProductTrace n)
        (captureLandauCounter n) 0) (Fin.last (4*n+2)) (Fin.last (4*n+2))).eval+1) = _
    rw [intSLP_eval_mul]
    change (captureLandauProductTrace n).eval *
      ((IntSLP.add (captureLandauProductTrace n) (captureLandauCounter n) 0).eval *
        (IntSLP.add (captureLandauProductTrace n) (captureLandauCounter n) 0).eval+1) = _
    rw [intSLP_eval_add,captureLandauProductTrace_counter,intSLP_register_zero,ih,
      Finset.prod_range_succ (fun i : ℕ => ((i:ℤ)+1)^2+1) (n+1)]
    push_cast; ring

theorem captureLandauProductTrace_dvd (n i : ℕ) (hi : i<n+1) :
    ((i:ℤ)+1)^2+1 ∣ (captureLandauProductTrace n).eval := by
  rw [captureLandauProductTrace_eval]
  exact Finset.dvd_prod_of_mem (fun j : ℕ => ((j:ℤ)+1)^2+1) (Finset.mem_range.mpr hi)

end NextRiemannChallenge

namespace NextRiemannChallenge
open scoped BigOperators

theorem captureLandauProductTrace_positive (n : ℕ) :
    0 < (captureLandauProductTrace n).eval := by
  rw [captureLandauProductTrace_eval]
  exact Finset.prod_pos (fun i _ => by positivity)

theorem captureLandauProductTrace_nonzero (n : ℕ) :
    (captureLandauProductTrace n).eval ≠ 0 :=
  ne_of_gt (captureLandauProductTrace_positive n)

end NextRiemannChallenge

namespace NextRiemannChallenge

open Finset

/-- The canonical smallest prime factor of the Fermat number. -/
def fermatCapturePrime (k : ℕ) : ℕ := (Nat.fermatNumber k).minFac

theorem fermatCapturePrime_prime (k : ℕ) : (fermatCapturePrime k).Prime :=
  Nat.minFac_prime (Nat.fermatNumber_ne_one k)

theorem fermatCapturePrime_dvd (k : ℕ) :
    fermatCapturePrime k ∣ Nat.fermatNumber k :=
  Nat.minFac_dvd _

theorem fermatPrimeFactor_gt_two_pow (k p : ℕ) (hp : p.Prime)
    (hd : p ∣ Nat.fermatNumber k) : 2^(k+1) < p := by
  have hp2 : p ≠ 2 := by
    intro he
    exact (Nat.odd_fermatNumber k).not_two_dvd_nat (he ▸ hd)
  obtain ⟨a,ha⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2
    (show p ∣ 2^(2^k)+1 from hd)
  have ha1 : 1 ≤ a := by
    by_contra hn
    have hz : a = 0 := by omega
    rw [hz,zero_mul,zero_add] at ha
    exact hp.ne_one ha
  have hmul : 2^(k+1) ≤ a*2^(k+1) := by simpa using Nat.mul_le_mul_right (2^(k+1)) ha1
  omega

theorem fermatCapturePrime_gt_two_pow (k : ℕ) :
    2^(k+1) < fermatCapturePrime k :=
  fermatPrimeFactor_gt_two_pow k (fermatCapturePrime k)
    (fermatCapturePrime_prime k) (fermatCapturePrime_dvd k)

/-- The strengthened classical congruence for every k >= 2. -/
theorem fermatCapturePrime_stronger_congruence (k : ℕ) (hk : 1 < k) :
    ∃ a : ℕ, 0 < a ∧ fermatCapturePrime k = a*2^(k+2)+1 := by
  obtain ⟨a,ha⟩ := Nat.fermat_primeFactors_one_lt k (fermatCapturePrime k) hk
    (fermatCapturePrime_prime k) (fermatCapturePrime_dvd k)
  refine ⟨a,?_ ,ha⟩
  by_contra hn
  have hz : a = 0 := by omega
  rw [hz,zero_mul,zero_add] at ha
  exact (fermatCapturePrime_prime k).ne_one ha

/-- Distinct Fermat numbers have pairwise disjoint prime divisors. -/
theorem fermatCapturePrime_injective : Function.Injective fermatCapturePrime := by
  intro j k hjk
  by_contra hne
  have hc := Nat.coprime_fermatNumber_fermatNumber hne
  have hd₁ := fermatCapturePrime_dvd j
  have hd₂ := fermatCapturePrime_dvd k
  rw [← hjk] at hd₂
  have hd := Nat.dvd_gcd hd₁ hd₂
  change (Nat.fermatNumber j).gcd (Nat.fermatNumber k) = 1 at hc
  rw [hc] at hd
  exact (fermatCapturePrime_prime j).not_dvd_one hd

theorem fermatProductSLP_nonzero (k : ℕ) : (fermatProductSLP k).eval ≠ 0 := by
  rw [fermatProductSLP_eval]
  have h : (2:ℤ)^1 ≤ (2:ℤ)^(2^k:ℕ) :=
    pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow
  norm_num at h
  omega

/-- The product SLP captures every divisor of each included Fermat factor. -/
theorem fermatProductSLP_captures_factor (k j p : ℕ) (hj : j < k)
    (hd : p ∣ Nat.fermatNumber j) :
    (p : ℤ) ∣ (fermatProductSLP k).eval := by
  have h : (p:ℤ) ∣ (Nat.fermatNumber j:ℤ) := Int.natCast_dvd_natCast.mpr hd
  exact h.trans (by simpa [Nat.fermatNumber] using fermatProductSLP_factor k j hj)

/-- Exactly k+3 arithmetic gates after the initial 1 suffice to capture this exponentially growing prime. -/
theorem fermatCapturePrime_slp (k : ℕ) :
    (fermatCapturePrime k : ℤ) ∣ (fermatProductSLP (k+1)).eval :=
  fermatProductSLP_captures_factor (k+1) k (fermatCapturePrime k)
    (Nat.lt_succ_self k) (fermatCapturePrime_dvd k)

/-- The diagonal prime is exponentially large in k, whereas the exact frozen
QLPE scale for the k+3-gate program is exp(C (log(k+5))^(2+ε)). -/
theorem fermatCapture_threshold (C ε : ℝ) (hC : 0 < C) (_hε : 0 < ε) :
    ∃ B : ℕ, ∀ k ≥ B,
      Real.exp (C * (Real.log ((k:ℝ)+5))^(2+ε)) < (2:ℝ)^k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨b,hb⟩ := stretched_exp_dominates_power 1 1
    (2*C/Real.log 2) (2+ε) (by norm_num) (by norm_num) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp b)
  refine ⟨max 5 N,?_⟩
  intro k hk
  have hk5 : (5:ℕ) ≤ k := (le_max_left _ _).trans hk
  have hkN : N ≤ k := (le_max_right _ _).trans hk
  have hk5r : (5:ℝ) ≤ k := by exact_mod_cast hk5
  have hkNr : (N:ℝ) ≤ k := by exact_mod_cast hkN
  have hpos : 0 < (k:ℝ)+5 := by positivity
  have hlog : b ≤ Real.log ((k:ℝ)+5) := by
    have he : Real.exp b ≤ (k:ℝ)+5 := by linarith
    simpa using Real.log_le_log (Real.exp_pos b) he
  have H := hb (Real.log ((k:ℝ)+5)) hlog
  rw [Real.rpow_one,one_mul,Real.exp_log hpos] at H
  have H' : (2*C*(Real.log ((k:ℝ)+5))^(2+ε))/Real.log 2 < (k:ℝ)+5 := by
    calc
      _ = (2*C/Real.log 2)*(Real.log ((k:ℝ)+5))^(2+ε) := by ring
      _ < _ := H
  have H'' := (div_lt_iff₀ hlog2).mp H'
  have Hbound : C*(Real.log ((k:ℝ)+5))^(2+ε) < (k:ℝ)*Real.log 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk5r) hlog2.le]
  calc
    Real.exp (C*(Real.log ((k:ℝ)+5))^(2+ε))
      < Real.exp ((k:ℝ)*Real.log 2) := Real.exp_lt_exp.mpr Hbound
    _ = (2:ℝ)^k := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : 0 < (2:ℝ))]

/-- No threshold of the frozen quasipolynomial shape can force every prime
in a dyadic window to escape. This is an exact counterexample to the
pointwise strengthening, not a contradiction of the half-density QLPE. -/
theorem fermatCapture_arbitrarily_large (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε)
    (R : ℕ) :
    ∃ s : ℕ, ∃ c : IntSLP s, ∃ p : ℕ,
      R < p ∧ 2 ≤ (p:ℝ) ∧ c.eval ≠ 0 ∧
      Real.exp (C*(Real.log ((s:ℝ)+2))^(2+ε)) ≤ (p:ℝ) ∧
      p ∈ dyadicPrimes (p:ℝ) ∧ (p:ℤ) ∣ c.eval := by
  obtain ⟨B,hB⟩ := fermatCapture_threshold C ε hC hε
  let k := max B R
  let p := fermatCapturePrime k
  have hkB : B ≤ k := le_max_left _ _
  have hkR : R ≤ k := le_max_right _ _
  have hp : p.Prime := fermatCapturePrime_prime k
  have hpgt : 2^(k+1) < p := fermatCapturePrime_gt_two_pow k
  have hpR : R < p := by
    have hk2 : k ≤ 2^k := Nat.le_of_lt Nat.lt_two_pow_self
    have hk3 : 2^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact ((hkR.trans hk2).trans hk3).trans_lt hpgt
  have hpp : (2:ℝ)^k ≤ p := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_succ k)).trans hpgt.le
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hmem : p ∈ dyadicPrimes (p:ℝ) :=
    (dyadicPrimes_mem_iff (p:ℝ) (by positivity) p).mpr ⟨hp,le_rfl,by linarith⟩
  refine ⟨k+3, fermatProductSLP (k+1), p, hpR,hp2,fermatProductSLP_nonzero (k+1),?_,hmem,
    fermatCapturePrime_slp k⟩
  have hh := (hB k hkB).le.trans hpp
  push_cast
  simpa only [show ((k:ℝ)+3)+2 = (k:ℝ)+5 by ring] using hh


/-- The pointwise obstruction is in fact at a genuinely exponential scale
in gate count, strictly larger than every fixed quasipolynomial scale. -/
theorem fermatCapture_exponential_gate_scale (k : ℕ) (hk : 3 ≤ k) :
    Real.exp ((Real.log 2/2)*((k:ℝ)+3)) < (fermatCapturePrime k:ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkr : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (2:ℝ)^k < (fermatCapturePrime k:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_succ k)).trans_lt
      (fermatCapturePrime_gt_two_pow k)
  calc
    Real.exp ((Real.log 2/2)*((k:ℝ)+3))
      ≤ Real.exp ((k:ℝ)*Real.log 2) := Real.exp_le_exp.mpr (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hkr) hlog2.le])
    _ = (2:ℝ)^k := by rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : 0 < (2:ℝ))]
    _ < (fermatCapturePrime k:ℝ) := hp

/-- A single size-(k+3) product captures k+1 different Fermat prime divisors,
not necessarily in one common dyadic interval. -/
theorem fermatProductSLP_distinct_captures (k : ℕ) :
    ∃ P : Finset ℕ, P.card = k+1 ∧
      ∀ p ∈ P, p.Prime ∧ (p:ℤ) ∣ (fermatProductSLP (k+1)).eval := by
  refine ⟨(Finset.range (k+1)).image fermatCapturePrime,?_,?_⟩
  · rw [Finset.card_image_of_injective _ fermatCapturePrime_injective,Finset.card_range]
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    refine ⟨fermatCapturePrime_prime j,?_⟩
    exact fermatProductSLP_captures_factor (k+1) j (fermatCapturePrime j)
      (Finset.mem_range.mp hj) (fermatCapturePrime_dvd j)

/-- The all-prime strengthening with exactly QLPE's scale is false, for
every proposed positive constant; the original half-count statement is
not asserted or contradicted here. -/
theorem fermatCapture_not_uniform_all_escape (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ¬ ∀ (s : ℕ) (c : IntSLP s), c.eval ≠ 0 → ∀ X : ℝ, 2 ≤ X →
      Real.exp (C*(Real.log ((s:ℝ)+2))^(2+ε)) ≤ X →
        ∀ p ∈ dyadicPrimes X, ¬ (p:ℤ) ∣ c.eval := by
  intro h
  obtain ⟨s,c,p,_,hp2,hc,hscale,hmem,hd⟩ :=
    fermatCapture_arbitrarily_large C ε hC hε 0
  exact h s c hc p hp2 hscale p hmem hd

end NextRiemannChallenge

namespace NextRiemannChallenge
namespace CampaignXIX

/-- Every integer level of a nonconstant polynomial contains at most its degree
many natural inputs, even when counting a completely arbitrary finite window. -/
theorem polynomial_nat_fiber_card_le_degree (P : Polynomial ℤ) (hP : 0 < P.natDegree)
    (W : Finset ℕ) (p : ℤ) :
    (W.filter fun n : ℕ => P.eval (n:ℤ) = p).card ≤ P.natDegree := by
  classical
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, by intro a b h; exact Int.ofNat.inj h⟩
  let E := (W.filter fun n : ℕ => P.eval (n:ℤ) = p).map e
  have hdeg : (P - Polynomial.C p).natDegree = P.natDegree :=
    Polynomial.natDegree_sub_C
  have hne : P - Polynomial.C p ≠ 0 := by
    intro h
    rw [h,Polynomial.natDegree_zero] at hdeg
    omega
  have hsub : E.val ⊆ (P - Polynomial.C p).roots := by
    intro z hz
    have hz' : z ∈ E := hz
    rcases Finset.mem_map.mp hz' with ⟨n,hn,rfl⟩
    apply (Polynomial.mem_roots hne).2
    change (P - Polynomial.C p).eval (n:ℤ) = 0
    simp [(Finset.mem_filter.mp hn).2]
  have h := Polynomial.card_le_degree_of_subset_roots hsub
  rw [hdeg] at h
  simpa [E] using h

/-- A union bound over actual prime factors and actual polynomial fibers.
No estimate of the distribution of SLP prime divisors is assumed. -/
theorem capturedTuples_card_degree_primeFactors (Ps : List (Polynomial ℤ))
    (W : Finset ℕ) (v : ℤ) (hv : v ≠ 0)
    (hdeg : ∀ P ∈ Ps, 0 < P.natDegree)
    (hpos : ∀ n ∈ W, ∀ P ∈ Ps, 2 ≤ P.eval (n:ℤ)) :
    (capturedTuples Ps W v).card ≤
      (∑ P ∈ Ps.toFinset, P.natDegree) * v.natAbs.primeFactors.card := by
  classical
  let U : Finset ℕ := Ps.toFinset.biUnion (fun P =>
    v.natAbs.primeFactors.biUnion (fun p =>
      W.filter fun n : ℕ => P.eval (n:ℤ) = (p:ℤ)))
  have hsub : capturedTuples Ps W v ⊆ U := by
    intro n hn
    have hcap := Finset.mem_filter.mp (show n ∈ (primeTuples Ps W).filter (capturesTuple Ps v) from hn)
    have hprime := Finset.mem_filter.mp (show n ∈ W.filter (primeTuple Ps) from hcap.1)
    rcases hcap.2 with ⟨P,hP,hdiv⟩
    let p := (P.eval (n:ℤ)).natAbs
    have hp : p.Prime := hprime.2 P hP
    have hdvd : p ∣ v.natAbs := by
      rw [← Int.natAbs_natCast p,Int.natAbs_dvd_natAbs]
      exact hdiv
    have hnv : v.natAbs ≠ 0 := by simpa using hv
    have hpMem : p ∈ v.natAbs.primeFactors := hp.mem_primeFactors hdvd hnv
    have hval : P.eval (n:ℤ) = (p:ℤ) :=
      (Int.natAbs_of_nonneg (show 0 ≤ P.eval (n:ℤ) by
        have := hpos n hprime.1 P hP
        omega)).symm
    exact Finset.mem_biUnion.mpr ⟨P,List.mem_toFinset.mpr hP,
      Finset.mem_biUnion.mpr ⟨p,hpMem,Finset.mem_filter.mpr ⟨hprime.1,hval⟩⟩⟩
  calc
    (capturedTuples Ps W v).card ≤ U.card := Finset.card_le_card hsub
    _ ≤ ∑ P ∈ Ps.toFinset,
        (v.natAbs.primeFactors.biUnion (fun p =>
          W.filter fun n : ℕ => P.eval (n:ℤ) = (p:ℤ))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ P ∈ Ps.toFinset, v.natAbs.primeFactors.card * P.natDegree := by
      apply Finset.sum_le_sum
      intro P hP
      calc
        _ ≤ ∑ p ∈ v.natAbs.primeFactors,
              (W.filter fun n : ℕ => P.eval (n:ℤ) = (p:ℤ)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ v.natAbs.primeFactors, P.natDegree := by
          apply Finset.sum_le_sum
          intro p _
          exact polynomial_nat_fiber_card_le_degree P (hdeg P (List.mem_toFinset.mp hP)) W (p:ℤ)
        _ = _ := by simp
    _ = (∑ P ∈ Ps.toFinset, P.natDegree) * v.natAbs.primeFactors.card := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun P _ => Nat.mul_comm _ _)

/-- The existing SLP magnitude estimate gives a concrete logarithmic-depth
capture bound, independent of any conjectural quadratic-log strength. -/
theorem capturedTuples_card_slp_magnitude (Ps : List (Polynomial ℤ)) (W : Finset ℕ)
    {s : ℕ} (c : IntSLP s) (hv : c.eval ≠ 0)
    (hdeg : ∀ P ∈ Ps, 0 < P.natDegree)
    (hpos : ∀ n ∈ W, ∀ P ∈ Ps, 2 ≤ P.eval (n:ℤ)) :
    ((capturedTuples Ps W c.eval).card : ℝ) ≤
      ((∑ P ∈ Ps.toFinset, P.natDegree):ℝ) * (2+(2:ℝ)^s) := by
  classical
  have hnat := capturedTuples_card_degree_primeFactors Ps W c.eval hv hdeg hpos
  have hnatR : ((capturedTuples Ps W c.eval).card : ℝ) ≤
      ((∑ P ∈ Ps.toFinset, P.natDegree):ℝ) * (c.eval.natAbs.primeFactors.card:ℝ) := by
    exact_mod_cast hnat
  have hnpos : 0 < c.eval.natAbs := Int.natAbs_pos.mpr hv
  have hpf := primeFactors_card_log_bound c.eval.natAbs 2 hnpos (by norm_num)
  have hmag : (c.eval.natAbs:ℝ) ≤ (2:ℝ)^(2^s : ℕ) := by
    exact_mod_cast intSLP_eval_magnitude c
  have hlog := Real.log_le_log (show 0 < (c.eval.natAbs:ℝ) by exact_mod_cast hnpos) hmag
  rw [Real.log_pow] at hlog
  have hlog2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hdiv : Real.log c.eval.natAbs / Real.log 2 ≤ (2:ℝ)^s := by
    apply (div_le_iff₀ hlog2).2
    exact_mod_cast hlog
  apply hnatR.trans
  apply mul_le_mul_of_nonneg_left
  · change (c.eval.natAbs.primeFactors.card:ℝ) ≤ 2 + Real.log (c.eval.natAbs:ℝ) / Real.log 2 at hpf
    exact hpf.trans (add_le_add_right hdiv 2)
  · positivity


/-- Each distinct prime contributes a factor at least two to the product.
This sharpens the logarithmic estimate without invoking real logarithms. -/
theorem intSLP_primeFactors_card_sharp {s : ℕ} (c : IntSLP s)
    (hv : c.eval ≠ 0) : c.eval.natAbs.primeFactors.card ≤ 2^s := by
  let n := c.eval.natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr hv
  have hpow : 2^n.primeFactors.card ≤ n := by
    calc
      2^n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p := by
        apply Finset.prod_le_prod
        intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    (hpow.trans (intSLP_eval_magnitude c))

theorem capturedTuples_card_slp_sharp (Ps : List (Polynomial ℤ)) (W : Finset ℕ)
    {s : ℕ} (c : IntSLP s) (hv : c.eval ≠ 0)
    (hdeg : ∀ P ∈ Ps, 0 < P.natDegree)
    (hpos : ∀ n ∈ W, ∀ P ∈ Ps, 2 ≤ P.eval (n:ℤ)) :
    (capturedTuples Ps W c.eval).card ≤
      (∑ P ∈ Ps.toFinset, P.natDegree) * 2^s := by
  exact (capturedTuples_card_degree_primeFactors Ps W c.eval hv hdeg hpos).trans
    (Nat.mul_le_mul_left _ (intSLP_primeFactors_card_sharp c hv))

theorem capturedTuples_card_slp_sharp_real (Ps : List (Polynomial ℤ)) (W : Finset ℕ)
    {s : ℕ} (c : IntSLP s) (hv : c.eval ≠ 0)
    (hdeg : ∀ P ∈ Ps, 0 < P.natDegree)
    (hpos : ∀ n ∈ W, ∀ P ∈ Ps, 2 ≤ P.eval (n:ℤ)) :
    ((capturedTuples Ps W c.eval).card : ℝ) ≤
      ((∑ P ∈ Ps.toFinset, P.natDegree):ℝ) * (2:ℝ)^s := by
  exact_mod_cast capturedTuples_card_slp_sharp Ps W c hv hdeg hpos

end CampaignXIX
end NextRiemannChallenge

namespace NextRiemannChallenge
namespace CampaignXX
open CampaignXIX Polynomial Finset

/-- Preflight for the unselected total-multiplicity analytic direction.
For a positive signed total S and positive marked mass B, the exact disk
condition on the affine capture slice is S < 2B, not S < B. -/
theorem signed_capture_disk_root_iff (S B : ℝ) (hS : 0 < S) (hB : 0 < B) :
    (∃ w : ℂ, ‖w‖ < 1 ∧ (S:ℂ)+(w-1)*(B:ℂ) = 0) ↔ S < 2*B := by
  let r : ℝ := 1-S/B
  have hroot : (S:ℂ)+((r:ℂ)-1)*(B:ℂ) = 0 := by
    dsimp [r]
    push_cast
    field_simp [hB.ne']
    ring
  have hBC : (B:ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have huniq (w : ℂ) (h : (S:ℂ)+(w-1)*(B:ℂ) = 0) : w = (r:ℂ) := by
    have he : w*(B:ℂ) = (r:ℂ)*(B:ℂ) := by linear_combination h - hroot
    exact mul_right_cancel₀ hBC he
  have hr : |r| < 1 ↔ S < 2*B := by
    rw [abs_lt]
    dsimp [r]
    have hp : 0 < S/B := div_pos hS hB
    constructor
    · intro h
      have ht : S/B < 2 := by linarith
      exact (div_lt_iff₀ hB).mp ht
    · intro h
      have ht : S/B < 2 := (div_lt_iff₀ hB).mpr h
      exact ⟨by linarith,by linarith⟩
  constructor
  · rintro ⟨w,hw,hz⟩
    rw [huniq w hz] at hw
    exact hr.mp (by simpa using hw)
  · intro h
    exact ⟨(r:ℂ),by simpa using hr.mpr h,hroot⟩

theorem signed_capture_positive_root_iff (S B : ℝ) (hS : 0 < S) (hB : 0 < B) :
    (∃ w : ℝ, 0 < w ∧ w < 1 ∧ S+(w-1)*B = 0) ↔ S < B := by
  let r := 1-S/B
  have hz : S+(r-1)*B = 0 := by
    dsimp [r]
    field_simp
    ring
  constructor
  · rintro ⟨w,hw,_,h⟩
    nlinarith [mul_pos hw hB]
  · intro h
    have hratio := (div_lt_iff₀ hB).mpr (by simpa using h : S < 1*B)
    exact ⟨r,by dsimp [r]; linarith,by dsimp [r]; linarith [div_pos hS hB],hz⟩

/-- The one chosen candidate: an actual conditional strict-prime escape
count. A single max inequality makes the empty-slice failure explicit.
The family-fixed threshold is exactly the frozen M3 scale; no moving
family, unbounded constants, or empirical normalization. -/
def ConditionalStrictPrimeEscape : Prop :=
  ∀ Ps : List (Polynomial ℤ), PrimePolynomialFamily Ps → Admissible Ps →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (s : ℕ) (c : IntSLP s), c.eval ≠ 0 →
      ∀ x : ℝ, 2 ≤ x →
      Real.exp (C*(Real.log (s+2))^(2+ε)) ≤ x →
      ∀ closed : Bool,
      (∀ n ∈ markedWindow x closed, ∀ P ∈ Ps, 2 ≤ P.eval (n:ℤ)) →
      max 1 (capturedTuples Ps (markedWindow x closed) c.eval).card ≤
        (escapedTuples Ps (markedWindow x closed) c.eval).card

/-- Duplicating a polynomial cannot alter the two prime-slice row sets. -/
theorem primeTuple_membership_invariant (Ps Qs : List (Polynomial ℤ))
    (h : ∀ P : Polynomial ℤ, P ∈ Qs ↔ P ∈ Ps) (n : ℕ) :
    primeTuple Qs n ↔ primeTuple Ps n := by
  unfold primeTuple
  simp only [h]

theorem capturesTuple_membership_invariant (Ps Qs : List (Polynomial ℤ))
    (h : ∀ P : Polynomial ℤ, P ∈ Qs ↔ P ∈ Ps) (v : ℤ) (n : ℕ) :
    capturesTuple Qs v n ↔ capturesTuple Ps v n := by
  unfold capturesTuple
  simp only [h]

theorem capturedTuples_membership_invariant (Ps Qs : List (Polynomial ℤ))
    (h : ∀ P : Polynomial ℤ, P ∈ Qs ↔ P ∈ Ps) (W : Finset ℕ) (v : ℤ) :
    capturedTuples Qs W v = capturedTuples Ps W v := by
  classical
  ext n
  simp only [capturedTuples,primeTuples,Finset.mem_filter,
    primeTuple_membership_invariant Ps Qs h,capturesTuple_membership_invariant Ps Qs h]

theorem escapedTuples_membership_invariant (Ps Qs : List (Polynomial ℤ))
    (h : ∀ P : Polynomial ℤ, P ∈ Qs ↔ P ∈ Ps) (W : Finset ℕ) (v : ℤ) :
    escapedTuples Qs W v = escapedTuples Ps W v := by
  classical
  ext n
  simp only [escapedTuples,primeTuples,Finset.mem_filter,
    primeTuple_membership_invariant Ps Qs h,capturesTuple_membership_invariant Ps Qs h]

/-- The count condition is precisely the open unit disk condition on the
actual conditional strict-prime slice, even for empty or zero-capture rows.
This identity is not an additional candidate. -/
theorem conditional_count_iff_primeSlice (Ps : List (Polynomial ℤ)) (W : Finset ℕ) (v : ℤ) :
    max 1 (capturedTuples Ps W v).card ≤ (escapedTuples Ps W v).card ↔
      ∀ w : ℂ, ‖w‖ < 1 → markedPartition Ps W v 1 0 w ≠ 0 := by
  let a := (escapedTuples Ps W v).card
  let b := (capturedTuples Ps W v).card
  change max 1 b ≤ a ↔ _
  simp only [markedPartition_primeSlice]
  change max 1 b ≤ a ↔ ∀ w : ℂ, ‖w‖ < 1 → (a:ℂ)+(b:ℂ)*w ≠ 0
  by_cases hb0 : b = 0
  · rw [hb0]
    simp only [Nat.cast_zero,zero_mul,add_zero,max_eq_left (by omega : 0≤1)]
    constructor
    · intro ha w _
      exact_mod_cast (show a ≠ 0 by omega)
    · intro h
      have ha : (a:ℂ) ≠ 0 := h 0 (by simp)
      have ha' : a ≠ 0 := by exact_mod_cast ha
      omega
  have hb : 0 < b := Nat.pos_of_ne_zero hb0
  rw [affinePartition_disk_iff a b hb 1,le_div_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ)),one_mul]
  constructor
  · intro h
    have hba := (le_max_right 1 b).trans h
    exact_mod_cast hba
  · intro h
    have hba : b ≤ a := by exact_mod_cast h
    exact max_le (by omega) hba

theorem conditional_count_nondegenerate (Ps : List (Polynomial ℤ)) (W : Finset ℕ) (v : ℤ)
    (h : max 1 (capturedTuples Ps W v).card ≤ (escapedTuples Ps W v).card) :
    ∃ n ∈ W, primeTuple Ps n ∧ ∀ P ∈ Ps, ¬ ((P.eval (n:ℤ)).natAbs : ℤ) ∣ v := by
  classical
  have hpos : 0 < (escapedTuples Ps W v).card := lt_of_lt_of_le Nat.zero_lt_one
    ((le_max_left 1 _).trans h)
  obtain ⟨n,hn⟩ := Finset.card_pos.mp hpos
  simp only [escapedTuples,primeTuples,Finset.mem_filter] at hn
  refine ⟨n,hn.1.1,hn.1.2,?_⟩
  intro P hP hd
  exact hn.2 ⟨P,hP,hd⟩

theorem singleton_count_iff_ambient_QLPE (x : ℝ) (hx : 2 ≤ x) (v : ℤ) :
    max 1 (capturedTuples [(Polynomial.X : Polynomial ℤ)] (markedWindow x true) v).card ≤
      (escapedTuples [(Polynomial.X : Polynomial ℤ)] (markedWindow x true) v).card ↔
        2*((dyadicPrimes x).filter fun (p:ℕ) => (p:ℤ) ∣ v).card ≤ (dyadicPrimes x).card := by
  rw [conditional_count_iff_primeSlice]
  exact singletonPrimeSlice_disk_iff x hx v

theorem conditionalEscape_implies_QLPE (h : ConditionalStrictPrimeEscape) : QLPE := by
  intro ε hε
  obtain ⟨C,hC,hL⟩ := h [Polynomial.X] singletonX_family singletonX_admissible ε hε
  refine ⟨C,hC,?_⟩
  intro s c hc x hx hT
  exact (singleton_count_iff_ambient_QLPE x hx c.eval).mp
    (hL s c hc x hx hT true (singletonX_positive x hx true))

/-- Exact anti-wrapper calibration: the singleton sublaw has no new
independent consequence beyond the original M3 quantifiers. -/
theorem QLPE_iff_singleton_conditionalEscape :
    QLPE ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, ∀ c : IntSLP s,
      c.eval ≠ 0 → ∀ x : ℝ, 2 ≤ x →
      Real.exp (C*(Real.log (s+2))^(2+ε)) ≤ x →
      max 1 (capturedTuples [(Polynomial.X : Polynomial ℤ)] (markedWindow x true) c.eval).card ≤
        (escapedTuples [(Polynomial.X : Polynomial ℤ)] (markedWindow x true) c.eval).card := by
  constructor
  · intro h ε hε
    obtain ⟨C,hC,hL⟩ := h ε hε
    exact ⟨C,hC,fun s c hc x hx hT => (singleton_count_iff_ambient_QLPE x hx c.eval).mpr
      (hL s c hc x hx hT)⟩
  · intro h ε hε
    obtain ⟨C,hC,hL⟩ := h ε hε
    exact ⟨C,hC,fun s c hc x hx hT => (singleton_count_iff_ambient_QLPE x hx c.eval).mp
      (hL s c hc x hx hT)⟩

theorem conditionalEscape_implies_schinzelH (h : ConditionalStrictPrimeEscape) : SchinzelH := by
  intro Ps hf ha B
  obtain ⟨C,hC,hL⟩ := h Ps hf ha 1 (by norm_num)
  obtain ⟨D,hD⟩ := primePolynomialFamily_eval_eventually_ge_two Ps hf
  let T : ℝ := Real.exp (C*(Real.log (0+2))^(2+(1:ℝ)))
  let N : ℕ := max (max (B+1) (max D 2)) (Nat.ceil T)
  have hN2 : 2 ≤ N := (le_max_right D 2).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hND : D ≤ N := (le_max_left D 2).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hNB : B < N := (Nat.lt_succ_self B).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hx : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN2
  have hT : T ≤ (N:ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast (le_max_right _ _ : Nat.ceil T ≤ N))
  have hpos : ∀ n ∈ markedWindow (N:ℝ) false, ∀ P ∈ Ps, 2 ≤ P.eval (n:ℤ) := by
    rw [markedWindow_nat_halfOpen]
    intro n hn
    exact hD n (hND.trans (Finset.mem_Ico.mp hn).1)
  have hc : (IntSLP.one).eval ≠ 0 := by decide
  have hcount := hL 0 IntSLP.one hc (N:ℝ) hx (by simpa [T] using hT) false hpos
  obtain ⟨n,hn,hp,_⟩ := conditional_count_nondegenerate Ps _ _ hcount
  have hlow : N ≤ n := by rw [markedWindow_nat_halfOpen] at hn; exact (Finset.mem_Ico.mp hn).1
  refine ⟨n,hNB.trans_le hlow,?_⟩
  intro P hP
  have hnonneg := hpos n hn P hP
  have he : (P.eval (n:ℤ)).toNat = (P.eval (n:ℤ)).natAbs := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (by omega),Int.natAbs_of_nonneg (by omega)]
  rw [he]
  exact hp P hP

/-- A nonzero circuit must have a nonzero residue simultaneously on
every prime value in at least one actual admissible-family tuple. -/
theorem conditionalEscape_modularWitness (h : ConditionalStrictPrimeEscape)
    (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps) (ha : Admissible Ps)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (c : IntSLP s), c.eval ≠ 0 →
      ∀ x : ℝ, 2 ≤ x →
      Real.exp (C*(Real.log (s+2))^(2+ε)) ≤ x →
      ∀ closed : Bool,
      (∀ n ∈ markedWindow x closed, ∀ P ∈ Ps, 2 ≤ P.eval (n:ℤ)) →
      ∃ n ∈ markedWindow x closed, primeTuple Ps n ∧
        ∀ P ∈ Ps, c.modEval (P.eval (n:ℤ)).natAbs ≠ 0 := by
  obtain ⟨C,hC,hL⟩ := h Ps hf ha ε hε
  refine ⟨C,hC,?_⟩
  intro s c hc x hx hT closed hpos
  obtain ⟨n,hn,hp,he⟩ := conditional_count_nondegenerate Ps _ _ (hL s c hc x hx hT closed hpos)
  refine ⟨n,hn,hp,?_⟩
  intro P hP hzero
  exact he P hP ((intSLP_modEval_zero_iff_dvd _ c).mp hzero)


/-- All actual prime tuples are uncaptured by the zero-gate output 1. -/
theorem primeTuple_not_capture_one (Ps : List (Polynomial ℤ)) (n : ℕ)
    (hp : primeTuple Ps n) : ¬ capturesTuple Ps 1 n := by
  rintro ⟨P,hP,hd⟩
  have hprime := hp P hP
  have hd' : (P.eval (n:ℤ)).natAbs ∣ (1:ℕ) := by
    exact Int.natCast_dvd_natCast.mp hd
  exact hprime.ne_one (Nat.dvd_one.mp hd')

theorem capturedTuples_one_empty (Ps : List (Polynomial ℤ)) (W : Finset ℕ) :
    capturedTuples Ps W 1 = ∅ := by
  classical
  ext n
  simp only [capturedTuples,primeTuples,Finset.mem_filter,Finset.notMem_empty,iff_false]
  rintro ⟨⟨_,hp⟩,hc⟩
  exact primeTuple_not_capture_one Ps n hp hc

theorem escapedTuples_one_eq (Ps : List (Polynomial ℤ)) (W : Finset ℕ) :
    escapedTuples Ps W 1 = primeTuples Ps W := by
  classical
  ext n
  simp only [escapedTuples,primeTuples,Finset.mem_filter]
  exact ⟨fun h => h.1,fun h => ⟨h,primeTuple_not_capture_one Ps n h.2⟩⟩

theorem conditional_count_one_iff (Ps : List (Polynomial ℤ)) (W : Finset ℕ) :
    max 1 (capturedTuples Ps W 1).card ≤ (escapedTuples Ps W 1).card ↔
      (primeTuples Ps W).Nonempty := by
  rw [capturedTuples_one_empty,escapedTuples_one_eq]
  simp only [Finset.card_empty,max_eq_left (by omega : 0 ≤ 1)]
  exact ⟨fun h => Finset.card_pos.mp (by omega),fun h => by have := Finset.card_pos.mpr h; omega⟩

/-- The unmarked c=1 slice already has the stronger frozen M2 count
consequence. The SLP-dependent majority does not follow from these counts. -/
theorem polyUFZTF_oneSlice_count_lower (h : PolyUFZTF)
    (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps) (ha : Admissible Ps)
    (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, ∀ N ≥ B, (N:ℝ)^(1-η) ≤
      ((escapedTuples Ps (Finset.Ico N (2*N)) 1).card : ℝ) := by
  obtain ⟨B,hB⟩ := polyUFZTF_schinzel_primeCount_lower h Ps hf ha η hη
  obtain ⟨D,hD⟩ := primePolynomialFamily_eval_eventually_ge_two Ps hf
  refine ⟨max B D,?_⟩
  intro N hN
  rw [escapedTuples_one_eq]
  have hcount := hB N ((le_max_left _ _).trans hN)
  classical
  have he : primeTuples Ps (Finset.Ico N (2*N)) =
    (Finset.Ico N (2*N)).filter (fun (n : ℕ) => ∀ P ∈ Ps, Nat.Prime (P.eval (n:ℤ)).toNat) := by
    classical
    ext n
    simp only [primeTuples,Finset.mem_filter]
    constructor
    · rintro ⟨hn,hp⟩
      refine ⟨hn,?_⟩
      intro P hP
      have hnonneg : 0 ≤ P.eval (n:ℤ) := by
        have hh := hD n (((le_max_right _ _).trans hN).trans (Finset.mem_Ico.mp hn).1) P hP
        omega
      have hEq : (P.eval (n:ℤ)).toNat = (P.eval (n:ℤ)).natAbs := by
        apply Int.ofNat_inj.mp
        rw [Int.toNat_of_nonneg hnonneg,Int.natAbs_of_nonneg hnonneg]
      rw [hEq]
      exact hp P hP
    · rintro ⟨hn,hp⟩
      refine ⟨hn,?_⟩
      intro P hP
      have hnonneg : 0 ≤ P.eval (n:ℤ) := by
        have hh := hD n (((le_max_right _ _).trans hN).trans (Finset.mem_Ico.mp hn).1) P hP
        omega
      have hEq : (P.eval (n:ℤ)).toNat = (P.eval (n:ℤ)).natAbs := by
        apply Int.ofNat_inj.mp
        rw [Int.toNat_of_nonneg hnonneg,Int.natAbs_of_nonneg hnonneg]
      rw [← hEq]
      exact hp P hP
  rw [he]
  exact hcount

open Filter

theorem integer_polynomial_eval_eventually_ge (P : Polynomial ℤ)
    (hdeg : 0 < P.natDegree) (hlead : 0 < P.leadingCoeff) (K : ℤ) :
    ∃ B : ℕ, ∀ n ≥ B, K ≤ P.eval (n : ℤ) := by
  let Q := P.map (Int.castRingHom ℝ)
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hQdeg : 0 < Q.degree := by
    change 0 < (P.map (Int.castRingHom ℝ)).degree
    rw [Polynomial.degree_map_eq_of_injective hinj]
    exact Polynomial.natDegree_pos_iff_degree_pos.mp hdeg
  have hQlc : 0 ≤ Q.leadingCoeff := by
    change 0 ≤ (P.map (Int.castRingHom ℝ)).leadingCoeff
    rw [Polynomial.leadingCoeff_map_of_injective hinj]
    change (0 : ℝ) ≤ (P.leadingCoeff : ℝ)
    exact_mod_cast hlead.le
  have ht : Tendsto (fun n : ℕ => Q.eval (n : ℝ)) atTop atTop :=
    (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hQdeg hQlc).comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (K:ℝ))
  refine ⟨B, ?_⟩
  intro n hn
  have he := hB n hn
  change (K : ℝ) ≤ (P.map (Int.castRingHom ℝ)).eval (n : ℝ) at he
  rw [Polynomial.eval_map, Polynomial.eval₂_at_natCast] at he
  change (K : ℝ) ≤ (↑(P.eval (n : ℤ) : ℤ) : ℝ) at he
  exact_mod_cast he

theorem primePolynomialFamily_eval_eventually_ge (Ps : List (Polynomial ℤ))
    (hf : PrimePolynomialFamily Ps) (K : ℤ) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ P ∈ Ps, K ≤ P.eval (n:ℤ) := by
  have hall := hf.2
  clear hf
  induction Ps with
  | nil => exact ⟨0,by simp⟩
  | cons P Ps ih =>
    obtain ⟨B,hB⟩ := integer_polynomial_eval_eventually_ge P
      (hall P (by simp)).2.1 (hall P (by simp)).2.2 K
    obtain ⟨D,hD⟩ := ih (fun Q hQ => hall Q (by simp [hQ]))
    refine ⟨max B D,?_⟩
    intro n hn Q hQ
    rcases List.mem_cons.mp hQ with rfl|hQ
    · exact hB n ((le_max_left _ _).trans hn)
    · exact hD n ((le_max_right _ _).trans hn) Q hQ

/-- Removing the uniform circuit-dependent dyadic scale collapses escape
for each fixed integer output to classical Schinzel H. This is an exact
quantifier comparator, not the selected law. -/
theorem schinzelH_iff_fixedOutputEscape :
    SchinzelH ↔ ∀ Ps : List (Polynomial ℤ), PrimePolynomialFamily Ps → Admissible Ps →
    ∀ v : ℤ, v ≠ 0 → ∀ B : ℕ, ∃ n : ℕ, B < n ∧
      (∀ P ∈ Ps, Nat.Prime (P.eval (n:ℤ)).toNat ∧ ¬ ((P.eval (n:ℤ)).natAbs : ℤ) ∣ v) := by
  constructor
  · intro h Ps hf ha v hv B
    obtain ⟨D,hD⟩ := primePolynomialFamily_eval_eventually_ge Ps hf ((v.natAbs:ℤ)+1)
    obtain ⟨n,hn,hp⟩ := h Ps hf ha (max B D)
    refine ⟨n,(le_max_left _ _).trans_lt hn,?_⟩
    intro P hP
    refine ⟨hp P hP,?_⟩
    have hval := hD n ((le_max_right _ _).trans hn.le) P hP
    have hgt : v.natAbs < (P.eval (n:ℤ)).natAbs := by omega
    intro hd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hv) (Int.natCast_dvd.mp hd)
    exact (not_le_of_gt hgt) hle
  · intro h Ps hf ha B
    obtain ⟨n,hn,hp⟩ := h Ps hf ha 1 (by decide) B
    exact ⟨n,hn,fun P hP => (hp P hP).1⟩

/-- Actual polynomial-SLP specialization gives a sparse prime-image
root witness, preserving the exact k+s gate overhead of the seed call.
This is a consequence of the selected mixed law, not an independent
classical lower-bound conjecture. -/
theorem conditionalEscape_shiftedPrimeRootWitness (h : ConditionalStrictPrimeEscape)
    (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps) (ha : Admissible Ps)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (seed : IntSLP k) (s : ℕ) (F : IntPolySLP s),
      F.eval.eval seed.eval ≠ 0 →
      ∀ x : ℝ, 2 ≤ x →
      Real.exp (C*(Real.log (k+s+2))^(2+ε)) ≤ x →
      ∀ closed : Bool,
      (∀ n ∈ markedWindow x closed, ∀ P ∈ Ps, 2 ≤ P.eval (n:ℤ)) →
      ∃ n ∈ markedWindow x closed, primeTuple Ps n ∧
        ∀ P ∈ Ps, F.eval.eval (seed.eval+((P.eval (n:ℤ)).natAbs:ℤ)) ≠ 0 := by
  obtain ⟨C,hC,hL⟩ := h Ps hf ha ε hε
  refine ⟨C,hC,?_⟩
  intro k seed s F hF x hx hT closed hpos
  let c := F.specialize seed
  have hval : c.eval = F.eval.eval seed.eval :=
    intPolySLP_specialize_eval seed F (intSLP_register_zero seed)
  have hc : c.eval ≠ 0 := hval ▸ hF
  have hcount := hL (k+s) c hc x hx (by simpa using hT) closed hpos
  obtain ⟨n,hn,hp,he⟩ := conditional_count_nondegenerate Ps _ _ hcount
  refine ⟨n,hn,hp,?_⟩
  intro P hP hroot
  let m : ℤ := ((P.eval (n:ℤ)).natAbs:ℤ)
  have hd := Polynomial.sub_dvd_eval_sub (seed.eval+m) seed.eval F.eval
  have hroot' : F.eval.eval (seed.eval+m)=0 := hroot
  rw [hroot',zero_sub,add_sub_cancel_left,dvd_neg] at hd
  exact he P hP (hval.symm ▸ hd)

/-- Preflight semantic distinction: total multiplicity and distinct prime
count cannot be exchanged without changing the original partition. -/
theorem omega_multiplicity_excess_four :
    (4:ℕ).primeFactorsList.length - 1 = 1 ∧
    (4:ℕ).primeFactors.card - 1 = 0 := by
  rw [show (4:ℕ)=2^2 by norm_num,Nat.prime_two.primeFactorsList_pow,
    Nat.primeFactors_pow 2 (by decide : (2:ℕ)≠0),Nat.prime_two.primeFactors]
  decide

theorem omega_length_six : (6:ℕ).primeFactorsList.length = 2 := by
  have h := (Nat.perm_primeFactorsList_mul (by decide : (2:ℕ)≠0)
    (by decide : (3:ℕ)≠0)).length_eq
  rw [Nat.primeFactorsList_prime Nat.prime_two,Nat.primeFactorsList_prime Nat.prime_three] at h
  exact h

theorem singleton_omega_negative_finite_slice :
    (∑ n ∈ Finset.Ico 4 8, (-(3/4):ℚ)^((n:ℕ).primeFactorsList.length-1)) = 1/2 := by
  rw [show Finset.Ico 4 8 = ({4,5,6,7}:Finset ℕ) by decide]
  have h4 := omega_multiplicity_excess_four.1
  have h5 := Nat.primeFactorsList_prime (by decide : Nat.Prime 5)
  have h7 := Nat.primeFactorsList_prime (by decide : Nat.Prime 7)
  norm_num [h4,h5,h7,omega_length_six]

/-- Finite negative-real capture screen, not an eventual-scale violation:
one (half of the two primes) is captured at [4,8). -/
theorem singleton_omega_negative_marked_zero :
    (∑ n ∈ Finset.Ico 4 8, (-(3/4):ℚ)^((n:ℕ).primeFactorsList.length-1) *
      (1/2:ℚ)^(if (n:ℕ) ∣ 5 then 1 else 0 : ℕ)) = 0 := by
  rw [show Finset.Ico 4 8 = ({4,5,6,7}:Finset ℕ) by decide]
  have h4 := omega_multiplicity_excess_four.1
  have h5 := Nat.primeFactorsList_prime (by decide : Nat.Prime 5)
  have h7 := Nat.primeFactorsList_prime (by decide : Nat.Prime 7)
  norm_num [h4,h5,h7,omega_length_six]


/-- A real finite-slice control with the original diagonal M2 premise and
the elementary double-exponential magnitude estimate. The resulting gate
regime is logarithmic in the input scale, not the quadratic-log frontier. -/
theorem polyUFZTF_elementary_mixed_escape (h : PolyUFZTF)
    (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps) (ha : Admissible Ps)
    (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, ∀ N ≥ B, ∀ (s : ℕ) (c : IntSLP s), c.eval ≠ 0 →
      2*((∑ P ∈ Ps.toFinset, P.natDegree):ℝ)*(2:ℝ)^s < (N:ℝ)^(1-η) →
      max 1 (capturedTuples Ps (Finset.Ico N (2*N)) c.eval).card ≤
        (escapedTuples Ps (Finset.Ico N (2*N)) c.eval).card := by
  obtain ⟨B,hB⟩ := polyUFZTF_oneSlice_count_lower h Ps hf ha η hη
  obtain ⟨D,hD⟩ := primePolynomialFamily_eval_eventually_ge_two Ps hf
  refine ⟨max B D,?_⟩
  intro N hN s c hc hsize
  let W := Finset.Ico N (2*N)
  have hpos : ∀ n ∈ W, ∀ P ∈ Ps, 2 ≤ P.eval (n:ℤ) := by
    intro n hn
    exact hD n (((le_max_right _ _).trans hN).trans (Finset.mem_Ico.mp hn).1)
  have hcap := capturedTuples_card_slp_sharp_real Ps W c hc
    (fun P hP => (hf.2 P hP).2.1) hpos
  have htot := hB N ((le_max_left _ _).trans hN)
  rw [escapedTuples_one_eq] at htot
  let a := (escapedTuples Ps W c.eval).card
  let b := (capturedTuples Ps W c.eval).card
  have hab : b+a = (primeTuples Ps W).card := captured_escaped_card Ps W c.eval
  have habR : (b:ℝ)+(a:ℝ) = ((primeTuples Ps W).card:ℝ) := by exact_mod_cast hab
  change (b:ℝ) ≤ _ at hcap
  change (N:ℝ)^(1-η) ≤ ((primeTuples Ps W).card:ℝ) at htot
  have hlt : (b:ℝ)<(a:ℝ) := by linarith
  have hltN : b < a := by exact_mod_cast hlt
  change max 1 b ≤ a
  omega

noncomputable abbrev landauPs : List (Polynomial ℤ) := [((Polynomial.X)^2+1 : Polynomial ℤ)]

theorem landau_primeTuple_iff (n : ℕ) :
    primeTuple landauPs n ↔ (n^2+1).Prime := by
  have hP : ((Polynomial.X^2+1 : Polynomial ℤ).eval (n:ℤ)).natAbs = n^2+1 := by
    rw [Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one]
    have h : (0:ℤ) ≤ (n:ℤ)^2+1 := by positivity
    apply Int.ofNat_inj.mp
    rw [Int.natAbs_of_nonneg h]
    push_cast
    ring
  simp only [primeTuple,landauPs,List.mem_singleton,forall_eq,hP]

theorem landau_capturesTuple_iff (v : ℤ) (n : ℕ) :
    capturesTuple landauPs v n ↔ ((n:ℤ)^2+1) ∣ v := by
  have h : (0:ℤ) ≤ (n:ℤ)^2+1 := by positivity
  simp only [capturesTuple,landauPs,List.mem_singleton,exists_eq_left]
  rw [Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_one,
    Int.natAbs_of_nonneg h]

theorem landau_primeTuples_exact : primeTuples landauPs (Finset.Ico 4 8) = {4,6} := by
  rw [← captureLandauInputs_exact]
  classical
  ext n
  simp only [primeTuples,captureLandauInputs,Finset.mem_filter,landau_primeTuple_iff]

theorem landau_escapedTuples_exact (v : ℤ) :
    escapedTuples landauPs (Finset.Ico 4 8) v = captureLandauEscapes v := by
  classical
  ext n
  simp only [escapedTuples,captureLandauEscapes,Finset.mem_filter,landau_capturesTuple_iff]
  have h : primeTuples landauPs (Finset.Ico 4 8) = captureLandauInputs := by
    rw [landau_primeTuples_exact,captureLandauInputs_exact]
  rw [h]

/-- Exact selected-law finite screen with actual strict prime tuples and
an eight-gate division-free program. It fails on this window although
the ambient half-density control holds at all three tested scales.
The eventual family-fixed threshold is deliberately not asserted. -/
theorem landau_conditional_count_finite_failure :
    ¬ max 1 (capturedTuples landauPs (Finset.Ico 4 8) captureLandauSLP.eval).card ≤
      (escapedTuples landauPs (Finset.Ico 4 8) captureLandauSLP.eval).card := by
  rw [landau_escapedTuples_exact,captureLandauEscapes629,Finset.card_empty]
  omega

theorem landau_conditional_count_finite_positive :
    max 1 (capturedTuples landauPs (Finset.Ico 4 8) IntSLP.one.eval).card ≤
      (escapedTuples landauPs (Finset.Ico 4 8) IntSLP.one.eval).card := by
  have h : IntSLP.one.eval = 1 := rfl
  rw [h,conditional_count_one_iff,landau_primeTuples_exact]
  exact ⟨4,by simp⟩

/-- The mixed partition at the exact conditional-prime origin separates
the two actual circuits; the ambient input-prime marks agree. -/
theorem landau_mixed_origin_separation :
    markedPartition landauPs (Finset.Ico 4 8) captureLandauSLP.eval 1 0 0 = 0 ∧
    markedPartition landauPs (Finset.Ico 4 8) IntSLP.one.eval 1 0 0 = 2 := by
  rw [markedPartition_primeSlice,markedPartition_primeSlice,
    landau_escapedTuples_exact,landau_escapedTuples_exact,
    captureLandauEscapes629,captureLandauEscapes1]
  norm_num

def omegaCaptureSLP : IntSLP 3 :=
  .add (.mul (.add .one 0 0) 1 1) 2 0

theorem omegaCaptureSLP_eval : omegaCaptureSLP.eval = 5 := by decide

theorem omegaCaptureSLP_finite_signed_zero :
    (∑ n ∈ Finset.Ico 4 8, (-(3/4):ℚ)^((n:ℕ).primeFactorsList.length-1) *
      (1/2:ℚ)^(if ((n:ℕ):ℤ) ∣ omegaCaptureSLP.eval then 1 else 0 : ℕ)) = 0 := by
  rw [omegaCaptureSLP_eval]
  simp only [show (5:ℤ)=((5:ℕ):ℤ) by rfl,Int.natCast_dvd_natCast]
  exact singleton_omega_negative_marked_zero


/-- At the literal frozen threshold, a genuinely captured singleton
strict-prime row exists arbitrarily far out. A zero-capture strengthening
of the selected half-escape law is therefore impossible. -/
theorem singleton_conditional_all_escape_refuted (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ¬ ∀ (s : ℕ) (c : IntSLP s), c.eval ≠ 0 → ∀ x : ℝ, 2 ≤ x →
      Real.exp (C*(Real.log (s+2))^(2+ε)) ≤ x →
      (capturedTuples [(Polynomial.X : Polynomial ℤ)] (markedWindow x true) c.eval).card = 0 := by
  intro h
  obtain ⟨s,c,p,_,hp2,hc,hscale,hmem,hd⟩ := fermatCapture_arbitrarily_large C ε hC hε 0
  have hzero := h s c hc (p:ℝ) hp2 (by simpa using hscale)
  have hp : p ∈ capturedTuples [(Polynomial.X : Polynomial ℤ)] (markedWindow (p:ℝ) true) c.eval := by
    classical
    simp only [capturedTuples,Finset.mem_filter,singletonX_capturesTuple]
    rw [singletonX_closed_primes (p:ℝ) (by positivity)]
    exact ⟨hmem,hd⟩
  have hpCard := Finset.card_pos.mpr ⟨p,hp⟩
  omega

end CampaignXX
end NextRiemannChallenge
