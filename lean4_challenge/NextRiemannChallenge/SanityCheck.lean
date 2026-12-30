module

public import NextRiemannChallenge.Challenge
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge
open Polynomial Finset Filter
open scoped BigOperators Topology

theorem admissible_twin_primes : Admissible [X, X + C 2] := by
  intro p hp
  refine ⟨-1, ?_⟩
  have h1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by
    exact fun h => hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h))
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl
  · simpa using h1
  · simp only [eval_add, eval_X, eval_C]
    norm_num
    exact h1

theorem not_admissible_consecutive : ¬ Admissible [X, X + 1] := by
  intro h
  obtain ⟨n, hn⟩ := h 2 Nat.prime_two
  have h0 : ¬ (2 : ℤ) ∣ n := by
    simpa using hn X (by simp)
  have h1 : ¬ (2 : ℤ) ∣ n + 1 := by
    have h' := hn (X + 1) (by simp)
    change ¬ (2 : ℤ) ∣ (X + 1 : Polynomial ℤ).eval n at h'
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at h'
    exact h'
  omega

theorem admissible_landau : Admissible [X ^ 2 + 1] := by
  intro p hp
  refine ⟨0, ?_⟩
  intro P hP
  simp only [List.mem_singleton] at hP
  subst P
  have h1 : ¬ (p : ℤ) ∣ (1 : ℤ) := by
    exact fun h => hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h))
  simpa using h1

theorem schinzel_implies_twin_primes (h : SchinzelH) :
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧ n.Prime ∧ (n + 2).Prime := by
  have hf : PrimePolynomialFamily [X, X + C 2] := by
    refine ⟨by simp, ?_⟩
    intro P hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp [irreducible_X]
    · have hi : Irreducible (X + C (2 : ℤ)) := by
        simpa [sub_eq_add_neg] using (irreducible_X_sub_C (-2 : ℤ))
      exact ⟨hi, by rw [natDegree_X_add_C]; decide, by rw [leadingCoeff_X_add_C]; decide⟩
  intro B
  obtain ⟨n, hn, hP⟩ := h _ hf admissible_twin_primes B
  refine ⟨n, hn, ?_, ?_⟩
  · simpa using hP X (by simp)
  · have h' := hP (X + C 2) (by simp)
    change Nat.Prime ((X + C 2 : Polynomial ℤ).eval (n : ℤ)).toNat at h'
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h'
    convert h' using 1
    omega

theorem schinzel_implies_landau_n2_plus_1 (h : SchinzelH) :
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧ (n ^ 2 + 1).Prime := by
  have hmon : (X ^ 2 + (1 : Polynomial ℤ)).Monic := by
    simpa using (monic_X_pow_add_C (1 : ℤ) (by decide : (2 : ℕ) ≠ 0))
  have hd : (X ^ 2 + (1 : Polynomial ℤ)).natDegree = 2 := by
    simp
  have hi : Irreducible (X ^ 2 + (1 : Polynomial ℤ)) := by
    by_contra hni
    obtain ⟨a, b, hab, hs⟩ := (hmon.not_irreducible_iff_exists_add_mul_eq_coeff hd).mp hni
    have ha : a * b = 1 := by simpa [coeff_X_pow, coeff_one] using hab.symm
    have hb : a + b = 0 := by simpa [coeff_X_pow, coeff_one] using hs.symm
    have hb' : b = -a := by omega
    rw [hb'] at ha
    nlinarith [sq_nonneg a]
  have hf : PrimePolynomialFamily [X ^ 2 + 1] := by
    refine ⟨by simp, ?_⟩
    intro P hp
    simp only [List.mem_singleton] at hp
    subst P
    exact ⟨hi, by rw [hd]; decide, by rw [hmon.leadingCoeff]; decide⟩
  intro B
  obtain ⟨n, hn, hh⟩ := h _ hf admissible_landau B
  refine ⟨n, hn, ?_⟩
  have h' := hh (X ^ 2 + 1) (by simp)
  change Nat.Prime ((X ^ 2 + 1 : Polynomial ℤ).eval (n : ℤ)).toNat at h'
  rw [Polynomial.eval_add, Polynomial.eval_X_pow, Polynomial.eval_one] at h'
  have he : (n : ℤ)^2 + 1 = ((n^2+1 : ℕ) : ℤ) := by push_cast; rfl
  rw [he, Int.toNat_natCast] at h'
  exact h'

theorem goldbach_four : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 := by
  exact ⟨2, 2, by decide, by decide, by decide⟩

theorem goldbach_six : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 6 := by
  exact ⟨3, 3, by decide, by decide, by decide⟩

theorem goldbach_eight : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 8 := by
  exact ⟨3, 5, by decide, by decide, by decide⟩

theorem goldbach_ten : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 10 := by
  exact ⟨3, 7, by decide, by decide, by decide⟩

theorem liouville_multiplicativity (n m : ℕ) :
    ArithmeticFunction.liouville (n * m) =
      ArithmeticFunction.liouville n * ArithmeticFunction.liouville m :=
  ArithmeticFunction.liouville_apply_mul n m

theorem liouville_small_values :
    ArithmeticFunction.liouville 1 = 1 ∧ ArithmeticFunction.liouville 2 = -1 ∧
      ArithmeticFunction.liouville 4 = 1 ∧ ArithmeticFunction.liouville 6 = 1 := by
  refine ⟨ArithmeticFunction.liouville_apply_one, ?_, ?_, ?_⟩
  · rw [ArithmeticFunction.liouville_apply (by decide : 2 ≠ 0),
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]
    norm_num
  · rw [show (4 : ℕ) = 2 * 2 by decide, ArithmeticFunction.liouville_apply_mul]
    have h : ArithmeticFunction.liouville 2 = -1 := by
      rw [ArithmeticFunction.liouville_apply (by decide : 2 ≠ 0),
        ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]
      norm_num
    rw [h]
    norm_num
  · rw [show (6 : ℕ) = 2 * 3 by decide, ArithmeticFunction.liouville_apply_mul]
    rw [ArithmeticFunction.liouville_apply (by decide : 2 ≠ 0),
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
      ArithmeticFunction.liouville_apply (by decide : 3 ≠ 0),
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 3)]
    norm_num

theorem odd_zeta_indep_implies_zeta3_transcendental (h : OddZetaAlgebraicIndependence) :
    Transcendental ℚ (riemannZeta 3) := by
  simpa [oddZetaFamily] using h.transcendental (some 0)

theorem odd_zeta_indep_implies_zeta5_transcendental (h : OddZetaAlgebraicIndependence) :
    Transcendental ℚ (riemannZeta 5) := by
  simpa [oddZetaFamily] using h.transcendental (some 1)

def squareSLP : (k : ℕ) → IntSLP (k + 1)
  | 0 => .add .one 0 0
  | k + 1 => .mul (squareSLP k) (Fin.last _) (Fin.last _)

theorem intSLP_repeated_squaring (k : ℕ) : (squareSLP k).eval = (2 : ℤ) ^ (2 ^ k : ℕ) := by
  induction k with
  | zero => norm_num [squareSLP, IntSLP.eval, IntSLP.registers]
  | succ k ih =>
    change (IntSLP.mul (squareSLP k) (Fin.last _) (Fin.last _)).eval = _
    simp only [IntSLP.eval, IntSLP.registers, Fin.snoc_last]
    change (squareSLP k).eval * (squareSLP k).eval = _
    rw [ih, pow_succ (2 : ℕ) k, pow_mul, pow_two]

theorem qlpe_implies_factorial_lower_bound (h : QLPE) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s n : ℕ) (c : IntSLP s), 4 ≤ n →
      c.eval ≠ 0 → (n.factorial : ℤ) ∣ c.eval →
        (n / 2 : ℕ) < Real.exp (C * (Real.log (s + 2)) ^ (2 + ε)) := by
  obtain ⟨C, hC, hh⟩ := h ε hε
  refine ⟨C, hC, ?_⟩
  intro s n c hn hc hd
  let X := n / 2
  have hX : 2 ≤ X := by dsimp [X]; omega
  have hXn : 2 * X ≤ n := by dsimp [X]; omega
  have hXr : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  change (X : ℝ) < _
  by_contra! ht
  have H := hh s c hc (X : ℝ) hXr ht
  have hf : Nat.floor (2 * (X : ℝ)) = 2 * X := by
    rw [show (2 : ℝ) * (X : ℝ) = ((2 * X : ℕ) : ℝ) by push_cast; rfl]
    exact Nat.floor_natCast _
  have hmem : ∀ p ∈ dyadicPrimes (X : ℝ), p.Prime ∧ X ≤ p ∧ p ≤ 2 * X := by
    intro p hp
    simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_range, hf, Nat.lt_succ_iff] at hp
    exact ⟨hp.2.1, by exact_mod_cast hp.2.2, hp.1⟩
  have hall : ((dyadicPrimes (X : ℝ)).filter fun (p : ℕ) => (p : ℤ) ∣ c.eval) =
      dyadicPrimes (X : ℝ) := by
    apply Finset.filter_true_of_mem
    intro p hp
    obtain ⟨hprime, _, hle⟩ := hmem p hp
    exact (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hprime.pos (hle.trans hXn))).trans hd
  have hpos : 0 < (dyadicPrimes (X : ℝ)).card := by
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul X (by omega)
    apply Finset.card_pos.mpr
    refine ⟨p, ?_⟩
    simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_range, hf, Nat.lt_succ_iff]
    exact ⟨hle, hp, by exact_mod_cast hlt.le⟩
  rw [hall] at H
  omega

theorem qlpe_factorial_log_bound (h : QLPE) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s n : ℕ) (c : IntSLP s), 4 ≤ n →
      c.eval ≠ 0 → (n.factorial : ℤ) ∣ c.eval →
        Real.log (n / 2 : ℕ) < C * (Real.log (s + 2)) ^ (2 + ε) := by
  obtain ⟨C, hC, hh⟩ := qlpe_implies_factorial_lower_bound h ε hε
  refine ⟨C, hC, ?_⟩
  intro s n c hn hc hd
  have hpos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n / 2 by omega)
  have ht := Real.log_lt_log hpos (hh s n c hn hc hd)
  rwa [Real.log_exp] at ht

theorem qlpe_factorial_superpolylog (h : QLPE) (K : ℝ) (hK : 1 ≤ K) (d : ℕ) :
    ∃ B : ℝ, ∀ (s n : ℕ) (c : IntSLP s), 4 ≤ n →
      B ≤ Real.log (n / 2 : ℕ) → c.eval ≠ 0 → (n.factorial : ℤ) ∣ c.eval →
        K * (Real.log (n / 2 : ℕ)) ^ d < (s : ℝ) + 2 := by
  obtain ⟨C, hC, hh⟩ := qlpe_factorial_log_bound h 1 (by norm_num)
  let A : ℝ := C * (Real.log K + (d : ℝ) + 1) ^ 3
  have hk : 0 ≤ Real.log K := Real.log_nonneg hK
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).def (inv_pos.mpr hA))
  refine ⟨max B (Real.exp 1), ?_⟩
  intro s n c hn hnb hc hd
  let x := Real.log ((n / 2 : ℕ) : ℝ)
  have hxexp : Real.exp 1 ≤ x := (le_max_right _ _).trans hnb
  have hx : 0 < x := (Real.exp_pos _).trans_le hxexp
  have hlogx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hxexp
  have hlim := hB x ((le_max_left _ _).trans hnb)
  change ‖Real.log x ^ (3 : ℕ)‖ ≤ A⁻¹ * ‖x‖ at hlim
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hx.le] at hlim
  have hax : A * Real.log x ^ 3 ≤ x := by
    calc
      A * Real.log x ^ 3 ≤ A * (A⁻¹ * x) := mul_le_mul_of_nonneg_left hlim hA.le
      _ = x := by rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
  by_contra! hsmall
  have hsg : 0 < (s : ℝ) + 2 := by positivity
  have hslog : Real.log ((s : ℝ) + 2) ≤ (Real.log K + (d : ℝ) + 1) * Real.log x := by
    calc
      Real.log ((s : ℝ) + 2) ≤ Real.log (K * x ^ d) := Real.log_le_log hsg hsmall
      _ = Real.log K + (d : ℝ) * Real.log x := by
        rw [Real.log_mul (by positivity) (pow_ne_zero _ hx.ne'), Real.log_pow]
      _ ≤ _ := by nlinarith [mul_nonneg hk (sub_nonneg.mpr hlogx)]
  have hsl : 0 ≤ Real.log ((s : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hcub : C * Real.log ((s : ℝ) + 2) ^ (3 : ℕ) ≤ x := by
    calc
      _ ≤ C * ((Real.log K + (d : ℝ) + 1) * Real.log x) ^ (3 : ℕ) := by gcongr
      _ = A * Real.log x ^ 3 := by dsimp [A]; ring
      _ ≤ x := hax
  have hcontra := hh s n c hn hc hd
  change x < C * Real.log ((s : ℝ) + 2) ^ ((2 : ℝ) + 1) at hcontra
  rw [show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast] at hcontra
  exact (not_lt_of_ge hcub) hcontra

theorem polyPartition_at_one (Ps : List (Polynomial ℤ)) (X : ℕ) (hX : 0 < X) :
    PolyPartition Ps X 1 = 1 := by
  have h : 2 * X - X = X := by omega
  have hx : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  simp [PolyPartition, Nat.card_Ico, h, hx]

end NextRiemannChallenge

namespace NextRiemannChallenge

def twoCliqueCircuit : BoolCircuit (Fin 2 × Fin 2) 1 :=
  .snoc .nil (.input (0, 1))

theorem boolCircuit_two_clique (G : SimpleGraph (Fin 2)) :
    twoCliqueCircuit.eval (graphBits G) 0 = true ↔
      ∃ S : Finset (Fin 2), G.IsNClique 2 S := by
  classical
  change decide (G.Adj 0 1) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨Finset.univ, ⟨?_, by simp⟩⟩
    intro a _ b _ hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact h
    · exact h.symm
    · exact (hab rfl).elim
  · rintro ⟨S, hS⟩
    have hs : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS.card_eq)
    subst S
    exact hS.isClique (by simp) (by simp) (by decide : (0 : Fin 2) ≠ 1)

-- The second gate uses the same first wire twice; the circuit still has two gates.
def reusedWireCircuit : BoolCircuit Unit 2 :=
  .snoc (.snoc .nil (.input ())) (.conj 0 0)

theorem boolCircuit_wire_reuse (x : Unit → Bool) :
    reusedWireCircuit.eval x (Fin.last 1) = x () := by
  change (x () && x ()) = x ()
  cases x () <;> rfl

theorem Formula.bounded_mono {n k : ℕ} {p : Formula} (h : n ≤ k)
    (hp : Formula.Bounded n p) : Formula.Bounded k p := by
  induction p with
  | var i => exact Nat.lt_of_lt_of_le hp h
  | bot => trivial
  | imp p q ihp ihq =>
    exact ⟨ihp hp.1, ihq hp.2⟩

theorem Formula.eval_congr {n : ℕ} {p : Formula} {v w : ℕ → Prop}
    (hp : Formula.Bounded n p) (h : ∀ i < n, v i ↔ w i) : p.eval v ↔ p.eval w := by
  induction p with
  | var i => exact h i hp
  | bot => rfl
  | imp p q ihp ihq =>
    exact imp_congr (ihp hp.1) (ihq hp.2)

theorem Formula.bounded_equiv {p q : Formula} {n : ℕ}
    (hp : Formula.Bounded n p) (hq : Formula.Bounded n q) :
    Formula.Bounded n (p.equiv q) := by
  simp [Formula.Bounded, Formula.equiv, Formula.neg, hp, hq]

theorem Formula.eval_equiv (p q : Formula) (v : ℕ → Prop) :
    (p.equiv q).eval v ↔ (p.eval v ↔ q.eval v) := by
  simp only [Formula.equiv, Formula.neg, Formula.eval]
  tauto

theorem FregeRule.sound {Γ : List Formula} {p : Formula} (h : FregeRule Γ p)
    (v : ℕ → Prop) (hv : ∀ q ∈ Γ, q.eval v) : p.eval v := by
  cases h with
  | ax1 p q =>
    simp only [Formula.eval]
    tauto
  | ax2 p q r =>
    simp only [Formula.eval]
    tauto
  | ax3 p q =>
    simp only [Formula.neg, Formula.eval]
    tauto
  | mp hp hpq => exact (hv _ hpq) (hv _ hp)

theorem ExtendedFrege.bounds {n k : ℕ} {Γ : List Formula}
    (h : ExtendedFrege n k Γ) :
    n ≤ k ∧ ∀ p ∈ Γ, Formula.Bounded k p := by
  induction h with
  | nil => simp
  | frege _ _ hb ih =>
    refine ⟨ih.1, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hb
    · exact ih.2 q hq
  | @extend k Γ p _ hb ih =>
    refine ⟨Nat.le_trans ih.1 (Nat.le_succ k), ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Formula.bounded_equiv (Nat.lt_succ_self k)
        (Formula.bounded_mono (Nat.le_succ k) hb)
    · exact Formula.bounded_mono (Nat.le_succ k) (ih.2 q hq)

-- The extension lines need not individually be tautologies: one extends each valuation
-- of the non-extension variables to satisfy all lines, then restricts to the conclusion.
theorem ExtendedFrege.model_extension {n k : ℕ} {Γ : List Formula}
    (h : ExtendedFrege n k Γ) (v : ℕ → Prop) :
    ∃ w : ℕ → Prop, (∀ i < n, w i ↔ v i) ∧ ∀ p ∈ Γ, p.eval w := by
  induction h with
  | nil =>
    exact ⟨v, fun _ _ => Iff.rfl, by simp⟩
  | frege _ rule _ ih =>
    obtain ⟨w, agree, truth⟩ := ih
    refine ⟨w, agree, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact FregeRule.sound rule w truth
    · exact truth q hq
  | @extend k Γ p prev hb ih =>
    obtain ⟨w, agree, truth⟩ := ih
    let w' : ℕ → Prop := fun i => if i = k then p.eval w else w i
    have old : ∀ i < k, w' i ↔ w i := by
      intro i hi
      simp [w', Nat.ne_of_lt hi]
    refine ⟨w', ?_, ?_⟩
    · intro i hi
      exact (old i (Nat.lt_of_lt_of_le hi prev.bounds.1)).trans (agree i hi)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · apply (Formula.eval_equiv (.var k) p w').mpr
        change w' k ↔ p.eval w'
        have hv : w' k ↔ p.eval w := by simp [w']
        exact hv.trans (Formula.eval_congr hb old).symm
      · exact (Formula.eval_congr (prev.bounds.2 q hq) old).mpr (truth q hq)

theorem efrege_sound {p : Formula} {Γ : List Formula} (h : EFProof p Γ) :
    p.Tautology := by
  obtain ⟨n, k, bound, proof, mem⟩ := h
  intro v
  obtain ⟨w, agree, truth⟩ := proof.model_extension v
  exact (Formula.eval_congr bound agree).mp (truth p mem)

theorem efrege_not_bot (Γ : List Formula) : ¬ EFProof .bot Γ :=
  fun h => (efrege_sound h) (fun _ => False)

theorem efrege_identity :
    ∃ Γ : List Formula, EFProof ((Formula.var 0).imp (.var 0)) Γ := by
  let p := Formula.var 0
  let a := p.imp ((p.imp p).imp p)
  let b := p.imp (p.imp p)
  let c := a.imp (b.imp (p.imp p))
  let d := b.imp (p.imp p)
  have da : ExtendedFrege 1 1 [a] :=
    .frege .nil (.ax1 p (p.imp p)) (by simp [a, p, Formula.Bounded])
  have db : ExtendedFrege 1 1 [b, a] :=
    .frege da (.ax1 p p) (by simp [b, p, Formula.Bounded])
  have dc : ExtendedFrege 1 1 [c, b, a] :=
    .frege db (.ax2 p (p.imp p) p) (by simp [c, a, b, p, Formula.Bounded])
  have dd : ExtendedFrege 1 1 [d, c, b, a] := by
    apply ExtendedFrege.frege dc
    · exact FregeRule.mp (p := a) (by simp) (List.mem_cons.mpr (Or.inl rfl))
    · simp [d, b, p, Formula.Bounded]
  have de : ExtendedFrege 1 1 [p.imp p, d, c, b, a] := by
    apply ExtendedFrege.frege dd
    · exact FregeRule.mp (p := b) (by simp) (by simp [d])
    · simp [p, Formula.Bounded]
  exact ⟨_, 1, 1, by simp [Formula.Bounded], de, by simp [p]⟩

end NextRiemannChallenge

namespace NextRiemannChallenge
universe ur vr
section RotaSanity
variable (K : Type ur) (V : Type vr) [Field K] [AddCommGroup V] [Module K V]

theorem rota_one : RotaBasis K V 1 := by
  intro b
  refine ⟨fun _ => Equiv.refl _, ?_⟩
  intro c
  rw [linearIndependent_unique_iff]
  exact (b default).linearIndependent.ne_zero c

theorem rota_pair (B : Module.Basis (Fin 2) K V) (i j : Fin 2)
    (hij : i ≠ j) (x : V) (hx : B.equivFun x j ≠ 0) :
    LinearIndependent K ![B i, x] := by
  apply LinearIndependent.pair_iff.mpr
  intro s t h
  have hj := congrArg (fun z : V => B.equivFun z j) h
  have hx' : B.repr x j ≠ 0 := hx
  have ht : t = 0 := by
    simpa [hij, mul_eq_zero, hx'] using hj
  have hi := congrArg (fun z : V => B.equivFun z i) h
  have hs : s = 0 := by simpa [ht] using hi
  exact ⟨hs, ht⟩

theorem rota_two : RotaBasis K V 2 := by
  classical
  intro b
  let A : Fin 2 → Fin 2 → K := fun i j => (b 0).equivFun (b 1 j) i
  have hcol (j : Fin 2) : A 0 j ≠ 0 ∨ A 1 j ≠ 0 := by
    by_contra h
    have h0 : (b 0).equivFun (b 1 j) 0 = 0 := not_not.mp (fun hn => h (Or.inl hn))
    have h1 : (b 0).equivFun (b 1 j) 1 = 0 := not_not.mp (fun hn => h (Or.inr hn))
    have he := (b 0).sum_equivFun (b 1 j)
    simp only [Fin.sum_univ_two, h0, h1, zero_smul, add_zero] at he
    exact ((b 1).linearIndependent.ne_zero j) he.symm
  have hrow (i : Fin 2) : A i 0 ≠ 0 ∨ A i 1 ≠ 0 := by
    by_contra h
    have h0 : (b 0).equivFun (b 1 0) i = 0 := not_not.mp (fun hn => h (Or.inl hn))
    have h1 : (b 0).equivFun (b 1 1) i = 0 := not_not.mp (fun hn => h (Or.inr hn))
    have he := (b 1).sum_equivFun (b 0 i)
    rw [Fin.sum_univ_two] at he
    have hh := congrArg (fun z : V => (b 0).equivFun z i) he
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, h0, h1,
      smul_zero, add_zero, Module.Basis.equivFun_self] at hh
    exact zero_ne_one hh
  have hmatch : (A 1 0 ≠ 0 ∧ A 0 1 ≠ 0) ∨ (A 1 1 ≠ 0 ∧ A 0 0 ≠ 0) := by
    obtain h10 | h11 := hrow 1
    · by_cases h01 : A 0 1 ≠ 0
      · exact Or.inl ⟨h10, h01⟩
      · exact Or.inr ⟨(hcol 1).resolve_left h01, (hrow 0).resolve_right h01⟩
    · by_cases h00 : A 0 0 ≠ 0
      · exact Or.inr ⟨h11, h00⟩
      · exact Or.inl ⟨(hcol 0).resolve_left h00, (hrow 0).resolve_left h00⟩
  obtain ⟨h10, h01⟩ | ⟨h11, h00⟩ := hmatch
  · refine ⟨fun _ => Equiv.refl _, ?_⟩
    intro c
    fin_cases c
    · have hf : (fun r : Fin 2 => b r 0) = ![b 0 0, b 1 0] := by
        funext r
        fin_cases r <;> rfl
      change LinearIndependent K (fun r : Fin 2 => b r 0)
      rw [hf]
      exact rota_pair K V (b 0) 0 1 (by decide) _ h10
    · have hf : (fun r : Fin 2 => b r 1) = ![b 0 1, b 1 1] := by
        funext r
        fin_cases r <;> rfl
      change LinearIndependent K (fun r : Fin 2 => b r 1)
      rw [hf]
      exact rota_pair K V (b 0) 1 0 (by decide) _ h01
  · let σ : Fin 2 → Equiv.Perm (Fin 2) :=
      fun r => if r = 0 then Equiv.refl _ else Equiv.swap 0 1
    refine ⟨σ, ?_⟩
    intro c
    fin_cases c
    · have hf : (fun r : Fin 2 => b r (σ r 0)) = ![b 0 0, b 1 1] := by
        funext r
        fin_cases r <;> simp [σ]
      change LinearIndependent K (fun r : Fin 2 => b r (σ r 0))
      rw [hf]
      exact rota_pair K V (b 0) 0 1 (by decide) _ h11
    · have hf : (fun r : Fin 2 => b r (σ r 1)) = ![b 0 1, b 1 0] := by
        funext r
        fin_cases r <;> simp [σ]
      change LinearIndependent K (fun r : Fin 2 => b r (σ r 1))
      rw [hf]
      exact rota_pair K V (b 0) 1 0 (by decide) _ h00
end RotaSanity
end NextRiemannChallenge

namespace NextRiemannChallenge
open Polynomial Finset Filter
open scoped BigOperators Topology

/-- The constant coefficient at z=0 detects a simultaneous prime-power tuple,
not necessarily a simultaneous prime tuple. -/
theorem prime_powers_of_polyPartition_zero_ne (Ps : List (Polynomial ℤ)) (N : ℕ)
    (hpos : ∀ n ∈ Finset.Ico N (2 * N), ∀ P ∈ Ps, 2 ≤ P.eval (n : ℤ))
    (hzero : PolyPartition Ps N 0 ≠ 0) :
    ∃ n ∈ Finset.Ico N (2 * N), ∀ P ∈ Ps, IsPrimePow ((P.eval (n : ℤ)).natAbs) := by
  classical
  have hex : ∃ n ∈ Finset.Ico N (2 * N),
      ((Ps.map fun P => ((P.eval (n : ℤ)).natAbs.primeFactors.card - 1)).sum) = 0 := by
    by_contra! h
    apply hzero
    unfold PolyPartition
    have hz : (∑ n ∈ Finset.Ico N (2 * N), (0 : ℂ) ^ ((Ps.map fun P =>
        ((P.eval (n : ℤ)).natAbs.primeFactors.card - 1)).sum)) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      exact zero_pow (h n hn)
    rw [hz, zero_div]
  obtain ⟨n, hn, hsum⟩ := hex
  refine ⟨n, hn, ?_⟩
  intro P hp
  have hc : ((P.eval (n : ℤ)).natAbs.primeFactors.card - 1) = 0 := by
    have hm : ((P.eval (n : ℤ)).natAbs.primeFactors.card - 1) ∈
        (Ps.map fun P => ((P.eval (n : ℤ)).natAbs.primeFactors.card - 1)) :=
      List.mem_map.mpr ⟨P, hp, rfl⟩
    have hle := List.le_sum_of_mem hm
    omega
  have habs : 1 < (P.eval (n : ℤ)).natAbs := by
    have hh := hpos n hn P hp
    omega
  have hpf : 0 < (P.eval (n : ℤ)).natAbs.primeFactors.card := by
    exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr habs)
  exact isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)

/-- Positive leading coefficient and positive degree ensure that every sufficiently
large natural evaluation is at least two. -/
theorem integer_polynomial_eval_eventually_ge_two (P : Polynomial ℤ)
    (hdeg : 0 < P.natDegree) (hlead : 0 < P.leadingCoeff) :
    ∃ B : ℕ, ∀ n ≥ B, 2 ≤ P.eval (n : ℤ) := by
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
  obtain ⟨B, hB⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 2)
  refine ⟨B, ?_⟩
  intro n hn
  have he := hB n hn
  change (2 : ℝ) ≤ (P.map (Int.castRingHom ℝ)).eval (n : ℝ) at he
  rw [Polynomial.eval_map, Polynomial.eval₂_at_natCast] at he
  change (2 : ℝ) ≤ (↑(P.eval (n : ℤ) : ℤ) : ℝ) at he
  exact_mod_cast he

theorem primePolynomialFamily_eval_eventually_ge_two (Ps : List (Polynomial ℤ))
    (hf : PrimePolynomialFamily Ps) :
    ∃ B : ℕ, ∀ n ≥ B, ∀ P ∈ Ps, 2 ≤ P.eval (n : ℤ) := by
  have hall := hf.2
  clear hf
  induction Ps with
  | nil => exact ⟨0, by simp⟩
  | cons P Ps ih =>
    obtain ⟨B₁, h₁⟩ := integer_polynomial_eval_eventually_ge_two P
      (hall P (by simp)).2.1 (hall P (by simp)).2.2
    obtain ⟨B₂, h₂⟩ := ih (fun Q hQ => hall Q (by simp [hQ]))
    refine ⟨max B₁ B₂, ?_⟩
    intro n hn Q hQ
    simp only [List.mem_cons] at hQ
    rcases hQ with rfl | hQ
    · exact h₁ n ((le_max_left _ _).trans hn)
    · exact h₂ n ((le_max_right _ _).trans hn) Q hQ

theorem polyUFZTF_implies_simultaneous_prime_powers (h : PolyUFZTF)
    (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps)
    (hnonassoc : Ps.Pairwise (fun P Q => ¬ Associated P Q)) (ha : Admissible Ps) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N ≥ N₀, PolyPartition Ps N 0 ≠ 0 ∧
      ∃ n ∈ Finset.Ico N (2 * N), ∀ P ∈ Ps, IsPrimePow ((P.eval (n : ℤ)).natAbs) := by
  obtain ⟨δ, hδ, B, hB, hUF⟩ := h Ps hf hnonassoc ha
  obtain ⟨C, hC⟩ := primePolynomialFamily_eval_eventually_ge_two Ps hf
  refine ⟨max B C, hB.trans (le_max_left _ _), ?_⟩
  intro N hN
  have hp : ∀ n ∈ Finset.Ico N (2 * N), ∀ P ∈ Ps, 2 ≤ P.eval (n : ℤ) := by
    intro n hn
    exact hC n ((le_max_right _ _).trans (hN.trans (Finset.mem_Ico.mp hn).1))
  have hz : PolyPartition Ps N 0 ≠ 0 :=
    hUF N ((le_max_left _ _).trans hN) hp 0 ⟨0, by norm_num, by simpa using hδ⟩
  exact ⟨hz, prime_powers_of_polyPartition_zero_ne Ps N hp hz⟩

theorem primePolynomialFamily_twin : PrimePolynomialFamily [X, X + C 2] := by
  refine ⟨by simp, ?_⟩
  intro P hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp [irreducible_X]
  · have hi : Irreducible (X + C (2 : ℤ)) := by
      simpa [sub_eq_add_neg] using (irreducible_X_sub_C (-2 : ℤ))
    exact ⟨hi, by rw [natDegree_X_add_C]; decide, by rw [leadingCoeff_X_add_C]; decide⟩

theorem twin_pairwise_nonassociate : ([X, X + C 2] : List (Polynomial ℤ)).Pairwise
    (fun P Q => ¬ Associated P Q) := by
  refine List.pairwise_cons.mpr ⟨?_, by simp⟩
  intro Q hQ
  simp only [List.mem_singleton] at hQ
  subst Q
  intro h
  have hd := Polynomial.X_dvd_iff.mp h.dvd
  norm_num at hd

theorem primePolynomialFamily_landau : PrimePolynomialFamily [X ^ 2 + 1] := by
  have hmon : (X ^ 2 + (1 : Polynomial ℤ)).Monic := by
    simpa using (monic_X_pow_add_C (1 : ℤ) (by decide : (2 : ℕ) ≠ 0))
  have hd : (X ^ 2 + (1 : Polynomial ℤ)).natDegree = 2 := by simp
  have hi : Irreducible (X ^ 2 + (1 : Polynomial ℤ)) := by
    by_contra hni
    obtain ⟨a, b, hab, hs⟩ := (hmon.not_irreducible_iff_exists_add_mul_eq_coeff hd).mp hni
    have ha : a * b = 1 := by simpa [coeff_X_pow, coeff_one] using hab.symm
    have hb : a + b = 0 := by simpa [coeff_X_pow, coeff_one] using hs.symm
    have hb' : b = -a := by omega
    rw [hb'] at ha
    nlinarith [sq_nonneg a]
  refine ⟨by simp, ?_⟩
  intro P hp
  simp only [List.mem_singleton] at hp
  subst P
  exact ⟨hi, by rw [hd]; decide, by rw [hmon.leadingCoeff]; decide⟩

theorem polyUFZTF_implies_twin_prime_powers (h : PolyUFZTF) :
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧ IsPrimePow n ∧ IsPrimePow (n + 2) := by
  obtain ⟨N₀, _, hN⟩ := polyUFZTF_implies_simultaneous_prime_powers h [X, X + C 2]
    primePolynomialFamily_twin twin_pairwise_nonassociate admissible_twin_primes
  intro B
  let N := max N₀ (B + 1)
  obtain ⟨_, n, hn, hP⟩ := hN N (le_max_left _ _)
  have hbound : B < n := by
    have hle := (le_max_right N₀ (B + 1)).trans (Finset.mem_Ico.mp hn).1
    exact Nat.lt_of_succ_le hle
  refine ⟨n, hbound, ?_, ?_⟩
  · simpa using hP X (by simp)
  · have h' := hP (X + C 2) (by simp)
    change IsPrimePow ((X + C 2 : Polynomial ℤ).eval (n : ℤ)).natAbs at h'
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h'
    convert h' using 1
    omega

theorem polyUFZTF_implies_landau_prime_powers (h : PolyUFZTF) :
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧ IsPrimePow (n ^ 2 + 1) := by
  obtain ⟨N₀, _, hN⟩ := polyUFZTF_implies_simultaneous_prime_powers h [X ^ 2 + 1]
    primePolynomialFamily_landau (by simp) admissible_landau
  intro B
  let N := max N₀ (B + 1)
  obtain ⟨_, n, hn, hP⟩ := hN N (le_max_left _ _)
  have hbound : B < n := by
    have hle := (le_max_right N₀ (B + 1)).trans (Finset.mem_Ico.mp hn).1
    exact Nat.lt_of_succ_le hle
  refine ⟨n, hbound, ?_⟩
  have h' := hP (X ^ 2 + 1) (by simp)
  change IsPrimePow ((X ^ 2 + 1 : Polynomial ℤ).eval (n : ℤ)).natAbs at h'
  rw [Polynomial.eval_add, Polynomial.eval_X_pow, Polynomial.eval_one] at h'
  have he : (n : ℤ)^2 + 1 = ((n^2+1 : ℕ) : ℤ) := by push_cast; rfl
  rw [he, Int.natAbs_natCast] at h'
  exact h'

theorem not_primePolynomialFamily_nonprimitive : ¬ PrimePolynomialFamily [C 2 * X] := by
  intro h
  have hirr := (h.2 (C 2 * X) (by simp)).1
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · have h2 := Polynomial.isUnit_C.mp hu
    norm_num [Int.isUnit_iff_abs_eq] at h2
  · exact not_isUnit_X hu

theorem not_primePolynomialFamily_reducible : ¬ PrimePolynomialFamily [X ^ 2 - 1] := by
  intro h
  have hirr := (h.2 (X ^ 2 - 1) (by simp)).1
  have hfac : (X ^ 2 - 1 : Polynomial ℤ) = (X - 1) * (X + 1) := by ring
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · have hd : (X - (1 : Polynomial ℤ)).natDegree = 1 := by
      simpa using natDegree_X_sub_C (1 : ℤ)
    have hdeg := natDegree_eq_zero_of_isUnit hu
    omega
  · have hd : (X + (1 : Polynomial ℤ)).natDegree = 1 := by
      simp
    have hdeg := natDegree_eq_zero_of_isUnit hu
    omega

/-- The published all-order statement with Icc 1 N implies the retained range-indexed
calibration; the shift of cutoff notation is exact, not asymptotic. -/
theorem multiPointChowla_of_Icc
    (hAll : ∀ k : ℕ, 1 ≤ k → ∀ h : Fin k → ℕ, Function.Injective h →
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N,
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + h i) : ℝ)) / (N : ℝ))
        atTop (𝓝 0)) : MultiPointChowla := by
  intro k hk h hinj
  have hsum (N : ℕ) : (∑ n ∈ Finset.Icc 1 N,
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + h i) : ℝ)) =
      ∑ n ∈ Finset.range N,
        ∏ i : Fin k, (ArithmeticFunction.liouville (n + 1 + h i) : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
  convert hAll k (by omega) h hinj using 1
  funext N
  rw [hsum]

end NextRiemannChallenge

namespace NextRiemannChallenge

theorem Formula.exists_bounded (p : Formula) : ∃ n : ℕ, Formula.Bounded n p := by
  induction p with
  | var i => exact ⟨i+1, Nat.lt_succ_self i⟩
  | bot => exact ⟨0, trivial⟩
  | imp p q ihp ihq =>
    obtain ⟨n, hp⟩ := ihp
    obtain ⟨k, hq⟩ := ihq
    exact ⟨max n k, Formula.bounded_mono (le_max_left _ _) hp,
      Formula.bounded_mono (le_max_right _ _) hq⟩

-- An explicit Hilbert proof of explosion, using the third Hilbert rule and identity.
theorem efrege_ex_falso (p : Formula) : ∃ Γ : List Formula, EFProof (.imp .bot p) Γ := by
  obtain ⟨n, hp⟩ := p.exists_bounded
  let g0 : List Formula := []
  have h0 : ExtendedFrege n n g0 := .nil
  let f1 := (Formula.bot.imp (Formula.bot.imp Formula.bot))
  let g1 := f1 :: g0
  have h1 : ExtendedFrege n n g1 :=
    .frege h0 (.ax1 Formula.bot Formula.bot) (by simp [f1, Formula.Bounded])
  let f2 := (Formula.bot.imp ((Formula.bot.imp Formula.bot).imp Formula.bot))
  let g2 := f2 :: g1
  have h2 : ExtendedFrege n n g2 :=
    .frege h1 (.ax1 Formula.bot (Formula.bot.imp Formula.bot)) (by simp [f2, Formula.Bounded])
  let f3 := ((Formula.bot.imp ((Formula.bot.imp Formula.bot).imp Formula.bot)).imp ((Formula.bot.imp (Formula.bot.imp Formula.bot)).imp (Formula.bot.imp Formula.bot)))
  let g3 := f3 :: g2
  have h3 : ExtendedFrege n n g3 :=
    .frege h2 (.ax2 Formula.bot (Formula.bot.imp Formula.bot) Formula.bot) (by simp [f3, Formula.Bounded])
  let f4 := ((Formula.bot.imp (Formula.bot.imp Formula.bot)).imp (Formula.bot.imp Formula.bot))
  let g4 := f4 :: g3
  have h4 : ExtendedFrege n n g4 :=
    .frege h3 (.mp (p := f2) (List.getElem_mem (l := g3) (n := 1) (show 1 < 3 by decide)) (List.getElem_mem (l := g3) (n := 0) (show 0 < 3 by decide))) (by simp [f4, Formula.Bounded])
  let f5 := (Formula.bot.imp Formula.bot)
  let g5 := f5 :: g4
  have h5 : ExtendedFrege n n g5 :=
    .frege h4 (.mp (p := f1) (List.getElem_mem (l := g4) (n := 3) (show 3 < 4 by decide)) (List.getElem_mem (l := g4) (n := 0) (show 0 < 4 by decide))) (by simp [f5, Formula.Bounded])
  let f6 := ((Formula.bot.imp Formula.bot).imp ((p.imp Formula.bot).imp (Formula.bot.imp Formula.bot)))
  let g6 := f6 :: g5
  have h6 : ExtendedFrege n n g6 :=
    .frege h5 (.ax1 (Formula.bot.imp Formula.bot) (p.imp Formula.bot)) (by simp [f6, Formula.Bounded, hp])
  let f7 := ((p.imp Formula.bot).imp (Formula.bot.imp Formula.bot))
  let g7 := f7 :: g6
  have h7 : ExtendedFrege n n g7 :=
    .frege h6 (.mp (p := f5) (List.getElem_mem (l := g6) (n := 1) (show 1 < 6 by decide)) (List.getElem_mem (l := g6) (n := 0) (show 0 < 6 by decide))) (by simp [f7, Formula.Bounded, hp])
  let f8 := (((p.imp Formula.bot).imp (Formula.bot.imp Formula.bot)).imp (Formula.bot.imp p))
  let g8 := f8 :: g7
  have h8 : ExtendedFrege n n g8 :=
    .frege h7 (.ax3 p Formula.bot) (by simp [f8, Formula.Bounded, hp])
  let f9 := (Formula.bot.imp p)
  let g9 := f9 :: g8
  have h9 : ExtendedFrege n n g9 :=
    .frege h8 (.mp (p := f7) (List.getElem_mem (l := g8) (n := 1) (show 1 < 8 by decide)) (List.getElem_mem (l := g8) (n := 0) (show 0 < 8 by decide))) (by simp [f9, Formula.Bounded, hp])
  exact ⟨g9, n, n, by simp [Formula.Bounded, hp], h9, (List.getElem_mem (l := g9) (n := 0) (show 0 < 9 by decide))⟩

-- Double negation elimination, not merely its semantic truth.
theorem efrege_dne (p : Formula) : ∃ Γ : List Formula, EFProof (p.neg.neg.imp p) Γ := by
  obtain ⟨n, hp⟩ := p.exists_bounded
  let g0 : List Formula := []
  have h0 : ExtendedFrege n n g0 := .nil
  let f1 := ((p.imp Formula.bot).imp ((p.imp Formula.bot).imp (p.imp Formula.bot)))
  let g1 := f1 :: g0
  have h1 : ExtendedFrege n n g1 :=
    .frege h0 (.ax1 (p.imp Formula.bot) (p.imp Formula.bot)) (by simp [f1, Formula.Bounded, hp])
  let f2 := ((p.imp Formula.bot).imp (((p.imp Formula.bot).imp (p.imp Formula.bot)).imp (p.imp Formula.bot)))
  let g2 := f2 :: g1
  have h2 : ExtendedFrege n n g2 :=
    .frege h1 (.ax1 (p.imp Formula.bot) ((p.imp Formula.bot).imp (p.imp Formula.bot))) (by simp [f2, Formula.Bounded, hp])
  let f3 := (((p.imp Formula.bot).imp (((p.imp Formula.bot).imp (p.imp Formula.bot)).imp (p.imp Formula.bot))).imp (((p.imp Formula.bot).imp ((p.imp Formula.bot).imp (p.imp Formula.bot))).imp ((p.imp Formula.bot).imp (p.imp Formula.bot))))
  let g3 := f3 :: g2
  have h3 : ExtendedFrege n n g3 :=
    .frege h2 (.ax2 (p.imp Formula.bot) ((p.imp Formula.bot).imp (p.imp Formula.bot)) (p.imp Formula.bot)) (by simp [f3, Formula.Bounded, hp])
  let f4 := (((p.imp Formula.bot).imp ((p.imp Formula.bot).imp (p.imp Formula.bot))).imp ((p.imp Formula.bot).imp (p.imp Formula.bot)))
  let g4 := f4 :: g3
  have h4 : ExtendedFrege n n g4 :=
    .frege h3 (.mp (p := f2) (List.getElem_mem (l := g3) (n := 1) (show 1 < 3 by decide)) (List.getElem_mem (l := g3) (n := 0) (show 0 < 3 by decide))) (by simp [f4, Formula.Bounded, hp])
  let f5 := ((p.imp Formula.bot).imp (p.imp Formula.bot))
  let g5 := f5 :: g4
  have h5 : ExtendedFrege n n g5 :=
    .frege h4 (.mp (p := f1) (List.getElem_mem (l := g4) (n := 3) (show 3 < 4 by decide)) (List.getElem_mem (l := g4) (n := 0) (show 0 < 4 by decide))) (by simp [f5, Formula.Bounded, hp])
  let f6 := ((p.imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot)))
  let g6 := f6 :: g5
  have h6 : ExtendedFrege n n g6 :=
    .frege h5 (.ax1 (p.imp Formula.bot) ((p.imp Formula.bot).imp Formula.bot)) (by simp [f6, Formula.Bounded, hp])
  let f7 := (((p.imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot))).imp ((p.imp Formula.bot).imp ((p.imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot)))))
  let g7 := f7 :: g6
  have h7 : ExtendedFrege n n g7 :=
    .frege h6 (.ax1 ((p.imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot))) (p.imp Formula.bot)) (by simp [f7, Formula.Bounded, hp])
  let f8 := ((p.imp Formula.bot).imp ((p.imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot))))
  let g8 := f8 :: g7
  have h8 : ExtendedFrege n n g8 :=
    .frege h7 (.mp (p := f6) (List.getElem_mem (l := g7) (n := 1) (show 1 < 7 by decide)) (List.getElem_mem (l := g7) (n := 0) (show 0 < 7 by decide))) (by simp [f8, Formula.Bounded, hp])
  let f9 := (((p.imp Formula.bot).imp ((p.imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot)))).imp (((p.imp Formula.bot).imp (p.imp Formula.bot)).imp ((p.imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot)))))
  let g9 := f9 :: g8
  have h9 : ExtendedFrege n n g9 :=
    .frege h8 (.ax2 (p.imp Formula.bot) (p.imp Formula.bot) (((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot))) (by simp [f9, Formula.Bounded, hp])
  let f10 := (((p.imp Formula.bot).imp (p.imp Formula.bot)).imp ((p.imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot))))
  let g10 := f10 :: g9
  have h10 : ExtendedFrege n n g10 :=
    .frege h9 (.mp (p := f8) (List.getElem_mem (l := g9) (n := 1) (show 1 < 9 by decide)) (List.getElem_mem (l := g9) (n := 0) (show 0 < 9 by decide))) (by simp [f10, Formula.Bounded, hp])
  let f11 := (((p.imp Formula.bot).imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp ((p.imp Formula.bot).imp Formula.bot)))
  let g11 := f11 :: g10
  have h11 : ExtendedFrege n n g11 :=
    .frege h10 (.ax1 ((p.imp Formula.bot).imp Formula.bot) ((p.imp Formula.bot).imp Formula.bot)) (by simp [f11, Formula.Bounded, hp])
  let f12 := (((p.imp Formula.bot).imp Formula.bot).imp ((((p.imp Formula.bot).imp Formula.bot).imp ((p.imp Formula.bot).imp Formula.bot)).imp ((p.imp Formula.bot).imp Formula.bot)))
  let g12 := f12 :: g11
  have h12 : ExtendedFrege n n g12 :=
    .frege h11 (.ax1 ((p.imp Formula.bot).imp Formula.bot) (((p.imp Formula.bot).imp Formula.bot).imp ((p.imp Formula.bot).imp Formula.bot))) (by simp [f12, Formula.Bounded, hp])
  let f13 := ((((p.imp Formula.bot).imp Formula.bot).imp ((((p.imp Formula.bot).imp Formula.bot).imp ((p.imp Formula.bot).imp Formula.bot)).imp ((p.imp Formula.bot).imp Formula.bot))).imp ((((p.imp Formula.bot).imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp ((p.imp Formula.bot).imp Formula.bot))).imp (((p.imp Formula.bot).imp Formula.bot).imp ((p.imp Formula.bot).imp Formula.bot))))
  let g13 := f13 :: g12
  have h13 : ExtendedFrege n n g13 :=
    .frege h12 (.ax2 ((p.imp Formula.bot).imp Formula.bot) (((p.imp Formula.bot).imp Formula.bot).imp ((p.imp Formula.bot).imp Formula.bot)) ((p.imp Formula.bot).imp Formula.bot)) (by simp [f13, Formula.Bounded, hp])
  let f14 := ((((p.imp Formula.bot).imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp ((p.imp Formula.bot).imp Formula.bot))).imp (((p.imp Formula.bot).imp Formula.bot).imp ((p.imp Formula.bot).imp Formula.bot)))
  let g14 := f14 :: g13
  have h14 : ExtendedFrege n n g14 :=
    .frege h13 (.mp (p := f12) (List.getElem_mem (l := g13) (n := 1) (show 1 < 13 by decide)) (List.getElem_mem (l := g13) (n := 0) (show 0 < 13 by decide))) (by simp [f14, Formula.Bounded, hp])
  let f15 := (((p.imp Formula.bot).imp Formula.bot).imp ((p.imp Formula.bot).imp Formula.bot))
  let g15 := f15 :: g14
  have h15 : ExtendedFrege n n g15 :=
    .frege h14 (.mp (p := f11) (List.getElem_mem (l := g14) (n := 3) (show 3 < 14 by decide)) (List.getElem_mem (l := g14) (n := 0) (show 0 < 14 by decide))) (by simp [f15, Formula.Bounded, hp])
  let f16 := ((((p.imp Formula.bot).imp Formula.bot).imp ((p.imp Formula.bot).imp Formula.bot)).imp ((((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot)).imp (((p.imp Formula.bot).imp Formula.bot).imp Formula.bot)))
  let g16 := f16 :: g15
  have h16 : ExtendedFrege n n g16 :=
    .frege h15 (.ax2 ((p.imp Formula.bot).imp Formula.bot) (p.imp Formula.bot) Formula.bot) (by simp [f16, Formula.Bounded, hp])
  let f17 := ((((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot)).imp (((p.imp Formula.bot).imp Formula.bot).imp Formula.bot))
  let g17 := f17 :: g16
  have h17 : ExtendedFrege n n g17 :=
    .frege h16 (.mp (p := f15) (List.getElem_mem (l := g16) (n := 1) (show 1 < 16 by decide)) (List.getElem_mem (l := g16) (n := 0) (show 0 < 16 by decide))) (by simp [f17, Formula.Bounded, hp])
  let f18 := (((((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot)).imp (((p.imp Formula.bot).imp Formula.bot).imp Formula.bot)).imp ((p.imp Formula.bot).imp ((((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot)).imp (((p.imp Formula.bot).imp Formula.bot).imp Formula.bot))))
  let g18 := f18 :: g17
  have h18 : ExtendedFrege n n g18 :=
    .frege h17 (.ax1 ((((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot)).imp (((p.imp Formula.bot).imp Formula.bot).imp Formula.bot)) (p.imp Formula.bot)) (by simp [f18, Formula.Bounded, hp])
  let f19 := ((p.imp Formula.bot).imp ((((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot)).imp (((p.imp Formula.bot).imp Formula.bot).imp Formula.bot)))
  let g19 := f19 :: g18
  have h19 : ExtendedFrege n n g19 :=
    .frege h18 (.mp (p := f17) (List.getElem_mem (l := g18) (n := 1) (show 1 < 18 by decide)) (List.getElem_mem (l := g18) (n := 0) (show 0 < 18 by decide))) (by simp [f19, Formula.Bounded, hp])
  let f20 := (((p.imp Formula.bot).imp ((((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot)).imp (((p.imp Formula.bot).imp Formula.bot).imp Formula.bot))).imp (((p.imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot))).imp ((p.imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp Formula.bot))))
  let g20 := f20 :: g19
  have h20 : ExtendedFrege n n g20 :=
    .frege h19 (.ax2 (p.imp Formula.bot) (((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot)) (((p.imp Formula.bot).imp Formula.bot).imp Formula.bot)) (by simp [f20, Formula.Bounded, hp])
  let f21 := (((p.imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp (p.imp Formula.bot))).imp ((p.imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp Formula.bot)))
  let g21 := f21 :: g20
  have h21 : ExtendedFrege n n g21 :=
    .frege h20 (.mp (p := f19) (List.getElem_mem (l := g20) (n := 1) (show 1 < 20 by decide)) (List.getElem_mem (l := g20) (n := 0) (show 0 < 20 by decide))) (by simp [f21, Formula.Bounded, hp])
  let f22 := ((p.imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp Formula.bot))
  let g22 := f22 :: g21
  have h22 : ExtendedFrege n n g22 :=
    .frege h21 (.mp (p := f6) (List.getElem_mem (l := g21) (n := 15) (show 15 < 21 by decide)) (List.getElem_mem (l := g21) (n := 0) (show 0 < 21 by decide))) (by simp [f22, Formula.Bounded, hp])
  let f23 := (((p.imp Formula.bot).imp (((p.imp Formula.bot).imp Formula.bot).imp Formula.bot)).imp (((p.imp Formula.bot).imp Formula.bot).imp p))
  let g23 := f23 :: g22
  have h23 : ExtendedFrege n n g23 :=
    .frege h22 (.ax3 p ((p.imp Formula.bot).imp Formula.bot)) (by simp [f23, Formula.Bounded, hp])
  let f24 := (((p.imp Formula.bot).imp Formula.bot).imp p)
  let g24 := f24 :: g23
  have h24 : ExtendedFrege n n g24 :=
    .frege h23 (.mp (p := f22) (List.getElem_mem (l := g23) (n := 1) (show 1 < 23 by decide)) (List.getElem_mem (l := g23) (n := 0) (show 0 < 23 by decide))) (by simp [f24, Formula.Bounded, hp])
  exact ⟨g24, n, n, by simp [Formula.Bounded, Formula.neg, hp], h24, (List.getElem_mem (l := g24) (n := 0) (show 0 < 24 by decide))⟩

-- The fresh variable v1 abbreviates v0. The trace uses its extension
-- equivalence to obtain v1 → v0, then composes with ⊥ → v1 to derive ⊥ → v0.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem efrege_uses_extend :
    ∃ Γ : List Formula, ExtendedFrege 1 2 Γ ∧
      (Formula.var 1).equiv (.var 0) ∈ Γ ∧
      EFProof (.imp .bot (.var 0)) Γ := by
  let p := Formula.var 0
  let q := Formula.var 1
  let g0 : List Formula := []
  have h0 : ExtendedFrege 1 1 g0 := .nil
  let f1 := (((q.imp p).imp ((p.imp q).imp Formula.bot)).imp Formula.bot)
  let g1 := f1 :: g0
  have h1 : ExtendedFrege 1 2 g1 :=
    .extend h0 (p := p) (by simp [p, Formula.Bounded])
  let f2 := (Formula.bot.imp (Formula.bot.imp Formula.bot))
  let g2 := f2 :: g1
  have h2 : ExtendedFrege 1 2 g2 :=
    .frege h1 (.ax1 Formula.bot Formula.bot) (by simp [f2, Formula.Bounded])
  let f3 := (Formula.bot.imp ((Formula.bot.imp Formula.bot).imp Formula.bot))
  let g3 := f3 :: g2
  have h3 : ExtendedFrege 1 2 g3 :=
    .frege h2 (.ax1 Formula.bot (Formula.bot.imp Formula.bot)) (by simp [f3, Formula.Bounded])
  let f4 := ((Formula.bot.imp ((Formula.bot.imp Formula.bot).imp Formula.bot)).imp ((Formula.bot.imp (Formula.bot.imp Formula.bot)).imp (Formula.bot.imp Formula.bot)))
  let g4 := f4 :: g3
  have h4 : ExtendedFrege 1 2 g4 :=
    .frege h3 (.ax2 Formula.bot (Formula.bot.imp Formula.bot) Formula.bot) (by simp [f4, Formula.Bounded])
  let f5 := ((Formula.bot.imp (Formula.bot.imp Formula.bot)).imp (Formula.bot.imp Formula.bot))
  let g5 := f5 :: g4
  have h5 : ExtendedFrege 1 2 g5 :=
    .frege h4 (.mp (p := f3) (List.getElem_mem (l := g4) (n := 1) (show 1 < 4 by decide)) (List.getElem_mem (l := g4) (n := 0) (show 0 < 4 by decide))) (by simp [f5, Formula.Bounded])
  let f6 := (Formula.bot.imp Formula.bot)
  let g6 := f6 :: g5
  have h6 : ExtendedFrege 1 2 g6 :=
    .frege h5 (.mp (p := f2) (List.getElem_mem (l := g5) (n := 3) (show 3 < 5 by decide)) (List.getElem_mem (l := g5) (n := 0) (show 0 < 5 by decide))) (by simp [f6, Formula.Bounded])
  let f7 := ((Formula.bot.imp Formula.bot).imp ((q.imp Formula.bot).imp (Formula.bot.imp Formula.bot)))
  let g7 := f7 :: g6
  have h7 : ExtendedFrege 1 2 g7 :=
    .frege h6 (.ax1 (Formula.bot.imp Formula.bot) (q.imp Formula.bot)) (by simp [f7, Formula.Bounded, q])
  let f8 := ((q.imp Formula.bot).imp (Formula.bot.imp Formula.bot))
  let g8 := f8 :: g7
  have h8 : ExtendedFrege 1 2 g8 :=
    .frege h7 (.mp (p := f6) (List.getElem_mem (l := g7) (n := 1) (show 1 < 7 by decide)) (List.getElem_mem (l := g7) (n := 0) (show 0 < 7 by decide))) (by simp [f8, Formula.Bounded, q])
  let f9 := (((q.imp Formula.bot).imp (Formula.bot.imp Formula.bot)).imp (Formula.bot.imp q))
  let g9 := f9 :: g8
  have h9 : ExtendedFrege 1 2 g9 :=
    .frege h8 (.ax3 q Formula.bot) (by simp [f9, Formula.Bounded, q])
  let f10 := (Formula.bot.imp q)
  let g10 := f10 :: g9
  have h10 : ExtendedFrege 1 2 g10 :=
    .frege h9 (.mp (p := f8) (List.getElem_mem (l := g9) (n := 1) (show 1 < 9 by decide)) (List.getElem_mem (l := g9) (n := 0) (show 0 < 9 by decide))) (by simp [f10, Formula.Bounded, q])
  let f11 := ((q.imp p).imp ((q.imp p).imp (q.imp p)))
  let g11 := f11 :: g10
  have h11 : ExtendedFrege 1 2 g11 :=
    .frege h10 (.ax1 (q.imp p) (q.imp p)) (by simp [f11, Formula.Bounded, p, q])
  let f12 := ((q.imp p).imp (((q.imp p).imp (q.imp p)).imp (q.imp p)))
  let g12 := f12 :: g11
  have h12 : ExtendedFrege 1 2 g12 :=
    .frege h11 (.ax1 (q.imp p) ((q.imp p).imp (q.imp p))) (by simp [f12, Formula.Bounded, p, q])
  let f13 := (((q.imp p).imp (((q.imp p).imp (q.imp p)).imp (q.imp p))).imp (((q.imp p).imp ((q.imp p).imp (q.imp p))).imp ((q.imp p).imp (q.imp p))))
  let g13 := f13 :: g12
  have h13 : ExtendedFrege 1 2 g13 :=
    .frege h12 (.ax2 (q.imp p) ((q.imp p).imp (q.imp p)) (q.imp p)) (by simp [f13, Formula.Bounded, p, q])
  let f14 := (((q.imp p).imp ((q.imp p).imp (q.imp p))).imp ((q.imp p).imp (q.imp p)))
  let g14 := f14 :: g13
  have h14 : ExtendedFrege 1 2 g14 :=
    .frege h13 (.mp (p := f12) (List.getElem_mem (l := g13) (n := 1) (show 1 < 13 by decide)) (List.getElem_mem (l := g13) (n := 0) (show 0 < 13 by decide))) (by simp [f14, Formula.Bounded, p, q])
  let f15 := ((q.imp p).imp (q.imp p))
  let g15 := f15 :: g14
  have h15 : ExtendedFrege 1 2 g15 :=
    .frege h14 (.mp (p := f11) (List.getElem_mem (l := g14) (n := 3) (show 3 < 14 by decide)) (List.getElem_mem (l := g14) (n := 0) (show 0 < 14 by decide))) (by simp [f15, Formula.Bounded, p, q])
  let f16 := (((q.imp p).imp (q.imp p)).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp (q.imp p))))
  let g16 := f16 :: g15
  have h16 : ExtendedFrege 1 2 g16 :=
    .frege h15 (.ax1 ((q.imp p).imp (q.imp p)) ((q.imp p).imp Formula.bot)) (by simp [f16, Formula.Bounded, p, q])
  let f17 := (((q.imp p).imp Formula.bot).imp ((q.imp p).imp (q.imp p)))
  let g17 := f17 :: g16
  have h17 : ExtendedFrege 1 2 g17 :=
    .frege h16 (.mp (p := f15) (List.getElem_mem (l := g16) (n := 1) (show 1 < 16 by decide)) (List.getElem_mem (l := g16) (n := 0) (show 0 < 16 by decide))) (by simp [f17, Formula.Bounded, p, q])
  let f18 := (((q.imp p).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot)))
  let g18 := f18 :: g17
  have h18 : ExtendedFrege 1 2 g18 :=
    .frege h17 (.ax1 ((q.imp p).imp Formula.bot) ((q.imp p).imp Formula.bot)) (by simp [f18, Formula.Bounded, p, q])
  let f19 := (((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp ((q.imp p).imp Formula.bot)))
  let g19 := f19 :: g18
  have h19 : ExtendedFrege 1 2 g19 :=
    .frege h18 (.ax1 ((q.imp p).imp Formula.bot) (((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot))) (by simp [f19, Formula.Bounded, p, q])
  let f20 := ((((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp ((q.imp p).imp Formula.bot))).imp ((((q.imp p).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot))).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot))))
  let g20 := f20 :: g19
  have h20 : ExtendedFrege 1 2 g20 :=
    .frege h19 (.ax2 ((q.imp p).imp Formula.bot) (((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot)) ((q.imp p).imp Formula.bot)) (by simp [f20, Formula.Bounded, p, q])
  let f21 := ((((q.imp p).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot))).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot)))
  let g21 := f21 :: g20
  have h21 : ExtendedFrege 1 2 g21 :=
    .frege h20 (.mp (p := f19) (List.getElem_mem (l := g20) (n := 1) (show 1 < 20 by decide)) (List.getElem_mem (l := g20) (n := 0) (show 0 < 20 by decide))) (by simp [f21, Formula.Bounded, p, q])
  let f22 := (((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot))
  let g22 := f22 :: g21
  have h22 : ExtendedFrege 1 2 g22 :=
    .frege h21 (.mp (p := f18) (List.getElem_mem (l := g21) (n := 3) (show 3 < 21 by decide)) (List.getElem_mem (l := g21) (n := 0) (show 0 < 21 by decide))) (by simp [f22, Formula.Bounded, p, q])
  let f23 := (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((q.imp p).imp Formula.bot)))
  let g23 := f23 :: g22
  have h23 : ExtendedFrege 1 2 g23 :=
    .frege h22 (.ax1 ((q.imp p).imp Formula.bot) (q.imp p)) (by simp [f23, Formula.Bounded, p, q])
  let f24 := ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((q.imp p).imp Formula.bot))).imp (((q.imp p).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((q.imp p).imp Formula.bot)))))
  let g24 := f24 :: g23
  have h24 : ExtendedFrege 1 2 g24 :=
    .frege h23 (.ax1 (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((q.imp p).imp Formula.bot))) ((q.imp p).imp Formula.bot)) (by simp [f24, Formula.Bounded, p, q])
  let f25 := (((q.imp p).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((q.imp p).imp Formula.bot))))
  let g25 := f25 :: g24
  have h25 : ExtendedFrege 1 2 g25 :=
    .frege h24 (.mp (p := f23) (List.getElem_mem (l := g24) (n := 1) (show 1 < 24 by decide)) (List.getElem_mem (l := g24) (n := 0) (show 0 < 24 by decide))) (by simp [f25, Formula.Bounded, p, q])
  let f26 := ((((q.imp p).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((q.imp p).imp Formula.bot)))).imp ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((q.imp p).imp Formula.bot)))))
  let g26 := f26 :: g25
  have h26 : ExtendedFrege 1 2 g26 :=
    .frege h25 (.ax2 ((q.imp p).imp Formula.bot) ((q.imp p).imp Formula.bot) ((q.imp p).imp ((q.imp p).imp Formula.bot))) (by simp [f26, Formula.Bounded, p, q])
  let f27 := ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((q.imp p).imp Formula.bot))))
  let g27 := f27 :: g26
  have h27 : ExtendedFrege 1 2 g27 :=
    .frege h26 (.mp (p := f25) (List.getElem_mem (l := g26) (n := 1) (show 1 < 26 by decide)) (List.getElem_mem (l := g26) (n := 0) (show 0 < 26 by decide))) (by simp [f27, Formula.Bounded, p, q])
  let f28 := (((q.imp p).imp ((q.imp p).imp Formula.bot)).imp (((q.imp p).imp (q.imp p)).imp ((q.imp p).imp Formula.bot)))
  let g28 := f28 :: g27
  have h28 : ExtendedFrege 1 2 g28 :=
    .frege h27 (.ax2 (q.imp p) (q.imp p) Formula.bot) (by simp [f28, Formula.Bounded, p, q])
  let f29 := ((((q.imp p).imp ((q.imp p).imp Formula.bot)).imp (((q.imp p).imp (q.imp p)).imp ((q.imp p).imp Formula.bot))).imp (((q.imp p).imp Formula.bot).imp (((q.imp p).imp ((q.imp p).imp Formula.bot)).imp (((q.imp p).imp (q.imp p)).imp ((q.imp p).imp Formula.bot)))))
  let g29 := f29 :: g28
  have h29 : ExtendedFrege 1 2 g29 :=
    .frege h28 (.ax1 (((q.imp p).imp ((q.imp p).imp Formula.bot)).imp (((q.imp p).imp (q.imp p)).imp ((q.imp p).imp Formula.bot))) ((q.imp p).imp Formula.bot)) (by simp [f29, Formula.Bounded, p, q])
  let f30 := (((q.imp p).imp Formula.bot).imp (((q.imp p).imp ((q.imp p).imp Formula.bot)).imp (((q.imp p).imp (q.imp p)).imp ((q.imp p).imp Formula.bot))))
  let g30 := f30 :: g29
  have h30 : ExtendedFrege 1 2 g30 :=
    .frege h29 (.mp (p := f28) (List.getElem_mem (l := g29) (n := 1) (show 1 < 29 by decide)) (List.getElem_mem (l := g29) (n := 0) (show 0 < 29 by decide))) (by simp [f30, Formula.Bounded, p, q])
  let f31 := ((((q.imp p).imp Formula.bot).imp (((q.imp p).imp ((q.imp p).imp Formula.bot)).imp (((q.imp p).imp (q.imp p)).imp ((q.imp p).imp Formula.bot)))).imp ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((q.imp p).imp Formula.bot))).imp (((q.imp p).imp Formula.bot).imp (((q.imp p).imp (q.imp p)).imp ((q.imp p).imp Formula.bot)))))
  let g31 := f31 :: g30
  have h31 : ExtendedFrege 1 2 g31 :=
    .frege h30 (.ax2 ((q.imp p).imp Formula.bot) ((q.imp p).imp ((q.imp p).imp Formula.bot)) (((q.imp p).imp (q.imp p)).imp ((q.imp p).imp Formula.bot))) (by simp [f31, Formula.Bounded, p, q])
  let f32 := ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((q.imp p).imp Formula.bot))).imp (((q.imp p).imp Formula.bot).imp (((q.imp p).imp (q.imp p)).imp ((q.imp p).imp Formula.bot))))
  let g32 := f32 :: g31
  have h32 : ExtendedFrege 1 2 g32 :=
    .frege h31 (.mp (p := f30) (List.getElem_mem (l := g31) (n := 1) (show 1 < 31 by decide)) (List.getElem_mem (l := g31) (n := 0) (show 0 < 31 by decide))) (by simp [f32, Formula.Bounded, p, q])
  let f33 := (((q.imp p).imp Formula.bot).imp (((q.imp p).imp (q.imp p)).imp ((q.imp p).imp Formula.bot)))
  let g33 := f33 :: g32
  have h33 : ExtendedFrege 1 2 g33 :=
    .frege h32 (.mp (p := f23) (List.getElem_mem (l := g32) (n := 9) (show 9 < 32 by decide)) (List.getElem_mem (l := g32) (n := 0) (show 0 < 32 by decide))) (by simp [f33, Formula.Bounded, p, q])
  let f34 := ((((q.imp p).imp Formula.bot).imp (((q.imp p).imp (q.imp p)).imp ((q.imp p).imp Formula.bot))).imp ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp (q.imp p))).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot))))
  let g34 := f34 :: g33
  have h34 : ExtendedFrege 1 2 g34 :=
    .frege h33 (.ax2 ((q.imp p).imp Formula.bot) ((q.imp p).imp (q.imp p)) ((q.imp p).imp Formula.bot)) (by simp [f34, Formula.Bounded, p, q])
  let f35 := ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp (q.imp p))).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot)))
  let g35 := f35 :: g34
  have h35 : ExtendedFrege 1 2 g35 :=
    .frege h34 (.mp (p := f33) (List.getElem_mem (l := g34) (n := 1) (show 1 < 34 by decide)) (List.getElem_mem (l := g34) (n := 0) (show 0 < 34 by decide))) (by simp [f35, Formula.Bounded, p, q])
  let f36 := ((Formula.bot.imp Formula.bot).imp ((((p.imp q).imp Formula.bot).imp Formula.bot).imp (Formula.bot.imp Formula.bot)))
  let g36 := f36 :: g35
  have h36 : ExtendedFrege 1 2 g36 :=
    .frege h35 (.ax1 (Formula.bot.imp Formula.bot) (((p.imp q).imp Formula.bot).imp Formula.bot)) (by simp [f36, Formula.Bounded, p, q])
  let f37 := ((((p.imp q).imp Formula.bot).imp Formula.bot).imp (Formula.bot.imp Formula.bot))
  let g37 := f37 :: g36
  have h37 : ExtendedFrege 1 2 g37 :=
    .frege h36 (.mp (p := f6) (List.getElem_mem (l := g36) (n := 30) (show 30 < 36 by decide)) (List.getElem_mem (l := g36) (n := 0) (show 0 < 36 by decide))) (by simp [f37, Formula.Bounded, p, q])
  let f38 := (((((p.imp q).imp Formula.bot).imp Formula.bot).imp (Formula.bot.imp Formula.bot)).imp (Formula.bot.imp ((p.imp q).imp Formula.bot)))
  let g38 := f38 :: g37
  have h38 : ExtendedFrege 1 2 g38 :=
    .frege h37 (.ax3 ((p.imp q).imp Formula.bot) Formula.bot) (by simp [f38, Formula.Bounded, p, q])
  let f39 := (Formula.bot.imp ((p.imp q).imp Formula.bot))
  let g39 := f39 :: g38
  have h39 : ExtendedFrege 1 2 g39 :=
    .frege h38 (.mp (p := f37) (List.getElem_mem (l := g38) (n := 1) (show 1 < 38 by decide)) (List.getElem_mem (l := g38) (n := 0) (show 0 < 38 by decide))) (by simp [f39, Formula.Bounded, p, q])
  let f40 := ((Formula.bot.imp ((p.imp q).imp Formula.bot)).imp ((q.imp p).imp (Formula.bot.imp ((p.imp q).imp Formula.bot))))
  let g40 := f40 :: g39
  have h40 : ExtendedFrege 1 2 g40 :=
    .frege h39 (.ax1 (Formula.bot.imp ((p.imp q).imp Formula.bot)) (q.imp p)) (by simp [f40, Formula.Bounded, p, q])
  let f41 := ((q.imp p).imp (Formula.bot.imp ((p.imp q).imp Formula.bot)))
  let g41 := f41 :: g40
  have h41 : ExtendedFrege 1 2 g41 :=
    .frege h40 (.mp (p := f39) (List.getElem_mem (l := g40) (n := 1) (show 1 < 40 by decide)) (List.getElem_mem (l := g40) (n := 0) (show 0 < 40 by decide))) (by simp [f41, Formula.Bounded, p, q])
  let f42 := (((q.imp p).imp (Formula.bot.imp ((p.imp q).imp Formula.bot))).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((p.imp q).imp Formula.bot))))
  let g42 := f42 :: g41
  have h42 : ExtendedFrege 1 2 g42 :=
    .frege h41 (.ax2 (q.imp p) Formula.bot ((p.imp q).imp Formula.bot)) (by simp [f42, Formula.Bounded, p, q])
  let f43 := (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((p.imp q).imp Formula.bot)))
  let g43 := f43 :: g42
  have h43 : ExtendedFrege 1 2 g43 :=
    .frege h42 (.mp (p := f41) (List.getElem_mem (l := g42) (n := 1) (show 1 < 42 by decide)) (List.getElem_mem (l := g42) (n := 0) (show 0 < 42 by decide))) (by simp [f43, Formula.Bounded, p, q])
  let f44 := ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((p.imp q).imp Formula.bot))).imp (((q.imp p).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((p.imp q).imp Formula.bot)))))
  let g44 := f44 :: g43
  have h44 : ExtendedFrege 1 2 g44 :=
    .frege h43 (.ax1 (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((p.imp q).imp Formula.bot))) ((q.imp p).imp Formula.bot)) (by simp [f44, Formula.Bounded, p, q])
  let f45 := (((q.imp p).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((p.imp q).imp Formula.bot))))
  let g45 := f45 :: g44
  have h45 : ExtendedFrege 1 2 g45 :=
    .frege h44 (.mp (p := f43) (List.getElem_mem (l := g44) (n := 1) (show 1 < 44 by decide)) (List.getElem_mem (l := g44) (n := 0) (show 0 < 44 by decide))) (by simp [f45, Formula.Bounded, p, q])
  let f46 := ((((q.imp p).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((p.imp q).imp Formula.bot)))).imp ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((p.imp q).imp Formula.bot)))))
  let g46 := f46 :: g45
  have h46 : ExtendedFrege 1 2 g46 :=
    .frege h45 (.ax2 ((q.imp p).imp Formula.bot) ((q.imp p).imp Formula.bot) ((q.imp p).imp ((p.imp q).imp Formula.bot))) (by simp [f46, Formula.Bounded, p, q])
  let f47 := ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp (((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((p.imp q).imp Formula.bot))))
  let g47 := f47 :: g46
  have h47 : ExtendedFrege 1 2 g47 :=
    .frege h46 (.mp (p := f45) (List.getElem_mem (l := g46) (n := 1) (show 1 < 46 by decide)) (List.getElem_mem (l := g46) (n := 0) (show 0 < 46 by decide))) (by simp [f47, Formula.Bounded, p, q])
  let f48 := ((((q.imp p).imp ((p.imp q).imp Formula.bot)).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp (((q.imp p).imp ((p.imp q).imp Formula.bot)).imp Formula.bot)))
  let g48 := f48 :: g47
  have h48 : ExtendedFrege 1 2 g48 :=
    .frege h47 (.ax1 (((q.imp p).imp ((p.imp q).imp Formula.bot)).imp Formula.bot) ((q.imp p).imp Formula.bot)) (by simp [f48, Formula.Bounded, p, q])
  let f49 := (((q.imp p).imp Formula.bot).imp (((q.imp p).imp ((p.imp q).imp Formula.bot)).imp Formula.bot))
  let g49 := f49 :: g48
  have h49 : ExtendedFrege 1 2 g49 :=
    .frege h48 (.mp (p := f1) (List.getElem_mem (l := g48) (n := 47) (show 47 < 48 by decide)) (List.getElem_mem (l := g48) (n := 0) (show 0 < 48 by decide))) (by simp [f49, Formula.Bounded, p, q])
  let f50 := ((((q.imp p).imp Formula.bot).imp (((q.imp p).imp ((p.imp q).imp Formula.bot)).imp Formula.bot)).imp ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((p.imp q).imp Formula.bot))).imp (((q.imp p).imp Formula.bot).imp Formula.bot)))
  let g50 := f50 :: g49
  have h50 : ExtendedFrege 1 2 g50 :=
    .frege h49 (.ax2 ((q.imp p).imp Formula.bot) ((q.imp p).imp ((p.imp q).imp Formula.bot)) Formula.bot) (by simp [f50, Formula.Bounded, p, q])
  let f51 := ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp ((p.imp q).imp Formula.bot))).imp (((q.imp p).imp Formula.bot).imp Formula.bot))
  let g51 := f51 :: g50
  have h51 : ExtendedFrege 1 2 g51 :=
    .frege h50 (.mp (p := f49) (List.getElem_mem (l := g50) (n := 1) (show 1 < 50 by decide)) (List.getElem_mem (l := g50) (n := 0) (show 0 < 50 by decide))) (by simp [f51, Formula.Bounded, p, q])
  let f52 := (((q.imp p).imp Formula.bot).imp Formula.bot)
  let g52 := f52 :: g51
  have h52 : ExtendedFrege 1 2 g52 :=
    .frege h51 (.mp (p := f43) (List.getElem_mem (l := g51) (n := 8) (show 8 < 51 by decide)) (List.getElem_mem (l := g51) (n := 0) (show 0 < 51 by decide))) (by simp [f52, Formula.Bounded, p, q])
  let f53 := (((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot)))
  let g53 := f53 :: g52
  have h53 : ExtendedFrege 1 2 g53 :=
    .frege h52 (.ax1 ((q.imp p).imp Formula.bot) (((q.imp p).imp Formula.bot).imp Formula.bot)) (by simp [f53, Formula.Bounded, p, q])
  let f54 := ((((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot))).imp (((q.imp p).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot)))))
  let g54 := f54 :: g53
  have h54 : ExtendedFrege 1 2 g54 :=
    .frege h53 (.ax1 (((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot))) ((q.imp p).imp Formula.bot)) (by simp [f54, Formula.Bounded, p, q])
  let f55 := (((q.imp p).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot))))
  let g55 := f55 :: g54
  have h55 : ExtendedFrege 1 2 g55 :=
    .frege h54 (.mp (p := f53) (List.getElem_mem (l := g54) (n := 1) (show 1 < 54 by decide)) (List.getElem_mem (l := g54) (n := 0) (show 0 < 54 by decide))) (by simp [f55, Formula.Bounded, p, q])
  let f56 := ((((q.imp p).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot)))).imp ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp (((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot)))))
  let g56 := f56 :: g55
  have h56 : ExtendedFrege 1 2 g56 :=
    .frege h55 (.ax2 ((q.imp p).imp Formula.bot) ((q.imp p).imp Formula.bot) ((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot))) (by simp [f56, Formula.Bounded, p, q])
  let f57 := ((((q.imp p).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp (((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot))))
  let g57 := f57 :: g56
  have h57 : ExtendedFrege 1 2 g57 :=
    .frege h56 (.mp (p := f55) (List.getElem_mem (l := g56) (n := 1) (show 1 < 56 by decide)) (List.getElem_mem (l := g56) (n := 0) (show 0 < 56 by decide))) (by simp [f57, Formula.Bounded, p, q])
  let f58 := ((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp Formula.bot)))
  let g58 := f58 :: g57
  have h58 : ExtendedFrege 1 2 g58 :=
    .frege h57 (.ax1 (((q.imp p).imp Formula.bot).imp Formula.bot) (((q.imp p).imp Formula.bot).imp Formula.bot)) (by simp [f58, Formula.Bounded, p, q])
  let f59 := ((((q.imp p).imp Formula.bot).imp Formula.bot).imp (((((q.imp p).imp Formula.bot).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp Formula.bot)).imp (((q.imp p).imp Formula.bot).imp Formula.bot)))
  let g59 := f59 :: g58
  have h59 : ExtendedFrege 1 2 g59 :=
    .frege h58 (.ax1 (((q.imp p).imp Formula.bot).imp Formula.bot) ((((q.imp p).imp Formula.bot).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp Formula.bot))) (by simp [f59, Formula.Bounded, p, q])
  let f60 := (((((q.imp p).imp Formula.bot).imp Formula.bot).imp (((((q.imp p).imp Formula.bot).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp Formula.bot)).imp (((q.imp p).imp Formula.bot).imp Formula.bot))).imp (((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp Formula.bot))).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp Formula.bot))))
  let g60 := f60 :: g59
  have h60 : ExtendedFrege 1 2 g60 :=
    .frege h59 (.ax2 (((q.imp p).imp Formula.bot).imp Formula.bot) ((((q.imp p).imp Formula.bot).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp Formula.bot)) (((q.imp p).imp Formula.bot).imp Formula.bot)) (by simp [f60, Formula.Bounded, p, q])
  let f61 := (((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp Formula.bot))).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp Formula.bot)))
  let g61 := f61 :: g60
  have h61 : ExtendedFrege 1 2 g61 :=
    .frege h60 (.mp (p := f59) (List.getElem_mem (l := g60) (n := 1) (show 1 < 60 by decide)) (List.getElem_mem (l := g60) (n := 0) (show 0 < 60 by decide))) (by simp [f61, Formula.Bounded, p, q])
  let f62 := ((((q.imp p).imp Formula.bot).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp Formula.bot))
  let g62 := f62 :: g61
  have h62 : ExtendedFrege 1 2 g62 :=
    .frege h61 (.mp (p := f58) (List.getElem_mem (l := g61) (n := 3) (show 3 < 61 by decide)) (List.getElem_mem (l := g61) (n := 0) (show 0 < 61 by decide))) (by simp [f62, Formula.Bounded, p, q])
  let f63 := (((((q.imp p).imp Formula.bot).imp Formula.bot).imp (((q.imp p).imp Formula.bot).imp Formula.bot)).imp (((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp Formula.bot)))
  let g63 := f63 :: g62
  have h63 : ExtendedFrege 1 2 g63 :=
    .frege h62 (.ax2 (((q.imp p).imp Formula.bot).imp Formula.bot) ((q.imp p).imp Formula.bot) Formula.bot) (by simp [f63, Formula.Bounded, p, q])
  let f64 := (((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp Formula.bot))
  let g64 := f64 :: g63
  have h64 : ExtendedFrege 1 2 g64 :=
    .frege h63 (.mp (p := f62) (List.getElem_mem (l := g63) (n := 1) (show 1 < 63 by decide)) (List.getElem_mem (l := g63) (n := 0) (show 0 < 63 by decide))) (by simp [f64, Formula.Bounded, p, q])
  let f65 := ((((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp Formula.bot)).imp (((q.imp p).imp Formula.bot).imp (((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp Formula.bot))))
  let g65 := f65 :: g64
  have h65 : ExtendedFrege 1 2 g65 :=
    .frege h64 (.ax1 (((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp Formula.bot)) ((q.imp p).imp Formula.bot)) (by simp [f65, Formula.Bounded, p, q])
  let f66 := (((q.imp p).imp Formula.bot).imp (((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp Formula.bot)))
  let g66 := f66 :: g65
  have h66 : ExtendedFrege 1 2 g66 :=
    .frege h65 (.mp (p := f64) (List.getElem_mem (l := g65) (n := 1) (show 1 < 65 by decide)) (List.getElem_mem (l := g65) (n := 0) (show 0 < 65 by decide))) (by simp [f66, Formula.Bounded, p, q])
  let f67 := ((((q.imp p).imp Formula.bot).imp (((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot)).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp Formula.bot))).imp ((((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot))).imp (((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp Formula.bot))))
  let g67 := f67 :: g66
  have h67 : ExtendedFrege 1 2 g67 :=
    .frege h66 (.ax2 ((q.imp p).imp Formula.bot) ((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot)) ((((q.imp p).imp Formula.bot).imp Formula.bot).imp Formula.bot)) (by simp [f67, Formula.Bounded, p, q])
  let f68 := ((((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp ((q.imp p).imp Formula.bot))).imp (((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp Formula.bot)))
  let g68 := f68 :: g67
  have h68 : ExtendedFrege 1 2 g68 :=
    .frege h67 (.mp (p := f66) (List.getElem_mem (l := g67) (n := 1) (show 1 < 67 by decide)) (List.getElem_mem (l := g67) (n := 0) (show 0 < 67 by decide))) (by simp [f68, Formula.Bounded, p, q])
  let f69 := (((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp Formula.bot))
  let g69 := f69 :: g68
  have h69 : ExtendedFrege 1 2 g69 :=
    .frege h68 (.mp (p := f53) (List.getElem_mem (l := g68) (n := 15) (show 15 < 68 by decide)) (List.getElem_mem (l := g68) (n := 0) (show 0 < 68 by decide))) (by simp [f69, Formula.Bounded, p, q])
  let f70 := ((((q.imp p).imp Formula.bot).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp Formula.bot)).imp ((((q.imp p).imp Formula.bot).imp Formula.bot).imp (q.imp p)))
  let g70 := f70 :: g69
  have h70 : ExtendedFrege 1 2 g70 :=
    .frege h69 (.ax3 (q.imp p) (((q.imp p).imp Formula.bot).imp Formula.bot)) (by simp [f70, Formula.Bounded, p, q])
  let f71 := ((((q.imp p).imp Formula.bot).imp Formula.bot).imp (q.imp p))
  let g71 := f71 :: g70
  have h71 : ExtendedFrege 1 2 g71 :=
    .frege h70 (.mp (p := f69) (List.getElem_mem (l := g70) (n := 1) (show 1 < 70 by decide)) (List.getElem_mem (l := g70) (n := 0) (show 0 < 70 by decide))) (by simp [f71, Formula.Bounded, p, q])
  let f72 := (q.imp p)
  let g72 := f72 :: g71
  have h72 : ExtendedFrege 1 2 g72 :=
    .frege h71 (.mp (p := f52) (List.getElem_mem (l := g71) (n := 19) (show 19 < 71 by decide)) (List.getElem_mem (l := g71) (n := 0) (show 0 < 71 by decide))) (by simp [f72, Formula.Bounded, p, q])
  let f73 := ((q.imp p).imp (Formula.bot.imp (q.imp p)))
  let g73 := f73 :: g72
  have h73 : ExtendedFrege 1 2 g73 :=
    .frege h72 (.ax1 (q.imp p) Formula.bot) (by simp [f73, Formula.Bounded, p, q])
  let f74 := (Formula.bot.imp (q.imp p))
  let g74 := f74 :: g73
  have h74 : ExtendedFrege 1 2 g74 :=
    .frege h73 (.mp (p := f72) (List.getElem_mem (l := g73) (n := 1) (show 1 < 73 by decide)) (List.getElem_mem (l := g73) (n := 0) (show 0 < 73 by decide))) (by simp [f74, Formula.Bounded, p, q])
  let f75 := ((Formula.bot.imp (q.imp p)).imp ((Formula.bot.imp q).imp (Formula.bot.imp p)))
  let g75 := f75 :: g74
  have h75 : ExtendedFrege 1 2 g75 :=
    .frege h74 (.ax2 Formula.bot q p) (by simp [f75, Formula.Bounded, p, q])
  let f76 := ((Formula.bot.imp q).imp (Formula.bot.imp p))
  let g76 := f76 :: g75
  have h76 : ExtendedFrege 1 2 g76 :=
    .frege h75 (.mp (p := f74) (List.getElem_mem (l := g75) (n := 1) (show 1 < 75 by decide)) (List.getElem_mem (l := g75) (n := 0) (show 0 < 75 by decide))) (by simp [f76, Formula.Bounded, p, q])
  let f77 := (Formula.bot.imp p)
  let g77 := f77 :: g76
  have h77 : ExtendedFrege 1 2 g77 :=
    .frege h76 (.mp (p := f10) (List.getElem_mem (l := g76) (n := 66) (show 66 < 76 by decide)) (List.getElem_mem (l := g76) (n := 0) (show 0 < 76 by decide))) (by simp [f77, Formula.Bounded, p])
  refine ⟨g77, h77, ?_, ?_⟩
  · exact (List.getElem_mem (l := g77) (n := 76) (show 76 < 77 by decide))
  · exact ⟨1, 2, by simp [Formula.Bounded], h77, (List.getElem_mem (l := g77) (n := 0) (show 0 < 77 by decide))⟩

def zeroOneCliqueCircuit (n : ℕ) : BoolCircuit (Fin n × Fin n) 1 :=
  .snoc .nil (.const true)

theorem boolCircuit_zero_clique {n : ℕ} (G : SimpleGraph (Fin n)) :
    (zeroOneCliqueCircuit n).eval (graphBits G) 0 = true ↔
      ∃ S : Finset (Fin n), G.IsNClique 0 S := by
  constructor
  · intro _
    exact ⟨∅, by simp⟩
  · intro _
    rfl

theorem boolCircuit_one_clique {n : ℕ} (h : 0 < n) (G : SimpleGraph (Fin n)) :
    (zeroOneCliqueCircuit n).eval (graphBits G) 0 = true ↔
      ∃ S : Finset (Fin n), G.IsNClique 1 S := by
  constructor
  · intro _
    exact ⟨{⟨0, h⟩}, by simp [SimpleGraph.isNClique_singleton]⟩
  · intro _
    rfl

theorem cliqueLowerBound_nondegenerate (h : CliqueLowerBound) (d a : ℕ) (ha : 0 < a) :
    ∃ n k : ℕ, 2 ≤ k ∧ 0 < n ∧ k ≤ n ∧
      ∀ (s : ℕ) (c : BoolCircuit (Fin n × Fin n) s) (out : Fin s),
        (∀ G : SimpleGraph (Fin n), c.eval (graphBits G) out = true ↔
          ∃ S : Finset (Fin n), G.IsNClique k S) → a * (n + 1)^d < s := by
  obtain ⟨n, k, hn, hkn, hw⟩ := h d a ha
  refine ⟨n, k, ?_, hn, hkn, hw⟩
  by_contra! hsmall
  have hka : k = 0 ∨ k = 1 := by omega
  have hpos : 0 < a * (n + 1)^d := Nat.mul_pos ha (Nat.pow_pos (by omega))
  rcases hka with rfl | rfl
  · have he := hw 1 (zeroOneCliqueCircuit n) 0 (fun G => boolCircuit_zero_clique G)
    omega
  · have he := hw 1 (zeroOneCliqueCircuit n) 0 (fun G => boolCircuit_one_clique hn G)
    omega

end NextRiemannChallenge
