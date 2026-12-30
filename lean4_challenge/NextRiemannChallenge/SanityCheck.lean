module

public import NextRiemannChallenge.Challenge
public import Mathlib.NumberTheory.Bertrand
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
