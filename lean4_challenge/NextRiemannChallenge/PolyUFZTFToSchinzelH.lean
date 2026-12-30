module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.Polynomial
public import NextRiemannChallenge.Challenge
public import NextRiemannChallenge.PolyUFZTFImplications

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial Finset Filter
open scoped BigOperators Topology

namespace NextRiemannChallenge
open Polynomial

/-- Positive-degree integer irreducibility supplies primitivity; no monicity premise. -/
theorem int_irreducible_rat_map (P : Polynomial ℤ) (hp : Irreducible P)
    (hd : 0 < P.natDegree) : Irreducible (P.map (Int.castRingHom ℚ)) :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (hp.isPrimitive hd.ne')).mp hp

/-- Irreducible integer polynomials are not nontrivial rational polynomial powers. -/
theorem rat_map_sub_pow_ne_zero (P : Polynomial ℤ) (Q : Polynomial ℚ)
    (hp : Irreducible P) (hd : 0 < P.natDegree) (j : ℕ) (hj : 2 ≤ j) :
    P.map (Int.castRingHom ℚ) - Q ^ j ≠ 0 := by
  intro h
  have h' := sub_eq_zero.mp h
  have hi := int_irreducible_rat_map P hp hd
  rw [h'] at hi
  exact (not_irreducible_pow (by omega : j ≠ 1)) hi

/-- The interpolation graph intersects P(x)=Q(x)^j in at most max(deg P,j deg Q) integer abscissae. -/
theorem rat_intersection_card_le (P : Polynomial ℤ) (Q : Polynomial ℚ)
    (hp : Irreducible P) (hd : 0 < P.natDegree) (j : ℕ) (hj : 2 ≤ j)
    (S : Finset ℤ)
    (hS : ∀ x ∈ S, ((P.eval x : ℤ) : ℚ) = Q.eval (x : ℚ) ^ j) :
    S.card ≤ max P.natDegree (j * Q.natDegree) := by
  classical
  let T := S.map ⟨fun x : ℤ => (x : ℚ), Int.cast_injective⟩
  let F := P.map (Int.castRingHom ℚ) - Q ^ j
  have hF : F ≠ 0 := rat_map_sub_pow_ne_zero P Q hp hd j hj
  have hT : T.val ⊆ F.roots := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (show x ∈ T from hx)
    apply (Polynomial.mem_roots hF).mpr
    change F.eval (u : ℚ) = 0
    dsimp [F]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_map]
    change P.eval₂ (Int.castRingHom ℚ) ((Int.castRingHom ℚ) u) - _ = 0
    rw [Polynomial.eval₂_at_apply]
    exact sub_eq_zero.mpr (hS u hu)
  have hcard := Polynomial.card_le_degree_of_subset_roots hT
  have hFdeg : F.natDegree ≤ max P.natDegree (j * Q.natDegree) := by
    dsimp [F]
    apply (Polynomial.natDegree_sub_le _ _).trans
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective P,
      Polynomial.natDegree_pow]
  simpa [T] using hcard.trans hFdeg


/-- A primitive nonmonic cubic (Eisenstein at the prime 2). -/
noncomputable def nonmonicCubic : Polynomial ℤ := C 3 * X ^ 3 + C 2

theorem nonmonic_cubic_natDegree : nonmonicCubic.natDegree = 3 := by
  unfold nonmonicCubic
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_C_mul_X_pow 3 3 (by decide)
  · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X_pow 3 3 (by decide)]
    decide

theorem nonmonic_cubic_leadingCoeff : nonmonicCubic.leadingCoeff = 3 := by
  unfold nonmonicCubic
  rw [Polynomial.leadingCoeff_add_of_degree_lt']
  · exact Polynomial.leadingCoeff_C_mul_X_pow 3 3
  · rw [Polynomial.degree_C (by decide), Polynomial.degree_C_mul_X_pow 3 (by decide)]
    decide

theorem nonmonic_cubic_primitive : nonmonicCubic.IsPrimitive := by
  intro a ha
  obtain ⟨Q, hQ⟩ := ha
  have h2 : a ∣ (2 : ℤ) := ⟨Q.coeff 0, by
    simpa [nonmonicCubic] using congrArg (fun P : Polynomial ℤ => P.coeff 0) hQ⟩
  have h3 : a ∣ (3 : ℤ) := ⟨Q.coeff 3, by
    simpa [nonmonicCubic, Polynomial.coeff_C_mul_X_pow] using
      congrArg (fun P : Polynomial ℤ => P.coeff 3) hQ⟩
  have h1 : a ∣ (3 - 2 : ℤ) := dvd_sub h3 h2
  exact isUnit_of_dvd_one (by norm_num at h1 ⊢; exact h1)

theorem nonmonic_cubic_irreducible : Irreducible nonmonicCubic := by
  have hdeg : nonmonicCubic.degree = 3 := by
    rw [Polynomial.degree_eq_natDegree (by
      intro h
      have hd := nonmonic_cubic_natDegree
      rw [h, Polynomial.natDegree_zero] at hd
      omega), nonmonic_cubic_natDegree]
    norm_num
  apply Polynomial.irreducible_of_eisenstein_criterion
    (P := Ideal.span ({(2:ℤ)} : Set ℤ)) (Ideal.isPrime_span_singleton_of_prime Int.prime_two)
  · rw [nonmonic_cubic_leadingCoeff, Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [hdeg] at hn
    have hn' : n < 3 := by exact_mod_cast hn
    have hn3 : n ≠ 3 := by omega
    by_cases hz : n = 0
    · subst n
      simp [nonmonicCubic]
    · simp [nonmonicCubic, hn3, hz]
  · rw [hdeg]
    decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [nonmonicCubic]
  · exact nonmonic_cubic_primitive

theorem nonmonic_cubic_mapped_irreducible :
    Irreducible (nonmonicCubic.map (Int.castRingHom ℚ)) :=
  int_irreducible_rat_map _ nonmonic_cubic_irreducible (by rw [nonmonic_cubic_natDegree]; decide)

theorem nonmonic_cubic_not_monic : ¬ nonmonicCubic.Monic := by
  rw [Polynomial.Monic, nonmonic_cubic_leadingCoeff]
  decide

theorem nonmonic_cubic_positive_degree_lead :
    0 < nonmonicCubic.natDegree ∧ 0 < nonmonicCubic.leadingCoeff := by
  rw [nonmonic_cubic_natDegree, nonmonic_cubic_leadingCoeff]
  decide

theorem nonmonic_cubic_family : PrimePolynomialFamily [nonmonicCubic] := by
  refine ⟨by decide, ?_⟩
  intro P hP
  simp only [List.mem_singleton] at hP
  subst P
  exact ⟨nonmonic_cubic_irreducible, nonmonic_cubic_positive_degree_lead⟩

theorem nonmonic_cubic_admissible : Admissible [nonmonicCubic] := by
  intro p hp
  by_cases h : p = 2
  · subst p
    refine ⟨1, ?_⟩
    intro P hP
    simp only [List.mem_singleton] at hP
    subst P
    norm_num [nonmonicCubic]
  · refine ⟨0, ?_⟩
    intro P hP
    simp only [List.mem_singleton] at hP
    subst P
    have hv : nonmonicCubic.eval 0 = 2 := by norm_num [nonmonicCubic]
    rw [hv]
    intro hb
    have hb' : p ∣ 2 := Int.natCast_dvd_natCast.mp hb
    exact h ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hb')

end NextRiemannChallenge

namespace NextRiemannChallenge

def interpDen (A : Finset ℕ) (i : ℕ) : ℤ :=
  ∏ j ∈ A.erase i, ((i : ℤ) - (j : ℤ))

def interpNum (A : Finset ℕ) (x i : ℕ) : ℤ :=
  ∏ j ∈ A.erase i, ((x : ℤ) - (j : ℤ))

def interpCommon (A : Finset ℕ) : ℤ := ∏ i ∈ A, interpDen A i

theorem interpDen_ne_zero (A : Finset ℕ) (i : ℕ) : interpDen A i ≠ 0 := by
  rw [interpDen]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have h := (Finset.mem_erase.mp hj).1
  exact sub_ne_zero.mpr (fun he => h (by exact_mod_cast he.symm))

theorem interpCommon_ne_zero (A : Finset ℕ) : interpCommon A ≠ 0 := by
  rw [interpCommon]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => interpDen_ne_zero A i)

theorem natCast_injOn (A : Finset ℕ) (K : Type*) [AddMonoidWithOne K] [CharZero K] :
    Set.InjOn (fun i : ℕ => (i : K)) (A : Set ℕ) := by
  intro i _ j _ h
  exact Nat.cast_injective h

theorem interp_eval_formula {K : Type*} [Field K] [CharZero K] (A : Finset ℕ)
    (u : ℕ → K) (x : ℕ) :
    (Lagrange.interpolate A (fun i : ℕ => (i : K)) u).eval (x : K) =
      ∑ i ∈ A, u i * (interpNum A x i : K) / (interpDen A i : K) := by
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro i _
  rw [Lagrange.basis, Polynomial.eval_prod]
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, interpDen, interpNum, Int.cast_prod,
    Int.cast_sub, Int.cast_natCast, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  ring

theorem interpNum_abs_le (A : Finset ℕ) (i x : ℕ) (hi : i ∈ A)
    (H : ℝ) (hd : ∀ j ∈ A, |(x : ℝ) - (j : ℝ)| ≤ H) :
    |(interpNum A x i : ℝ)| ≤ H ^ (A.card - 1) := by
  simp only [interpNum, Int.cast_prod, Int.cast_sub, Int.cast_natCast, Finset.abs_prod]
  calc
    ∏ j ∈ A.erase i, |(x : ℝ) - (j : ℝ)| ≤ ∏ _j ∈ A.erase i, H :=
      Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j hj => hd j (Finset.mem_of_mem_erase hj))
    _ = _ := by simp [Finset.card_erase_of_mem hi]

theorem interpDen_abs_ge_one (A : Finset ℕ) (i : ℕ) :
    (1 : ℝ) ≤ |(interpDen A i : ℝ)| := by
  have h := interpDen_ne_zero A i
  have hz : (1 : ℤ) ≤ |interpDen A i| := by
    by_contra! hh
    have := abs_lt.mp hh
    omega
  exact_mod_cast hz

theorem interpCommon_abs_le (A : Finset ℕ) (H : ℝ)
    (hd : ∀ i ∈ A, ∀ j ∈ A, |(i : ℝ) - (j : ℝ)| ≤ H) :
    |(interpCommon A : ℝ)| ≤ H ^ (A.card * (A.card - 1)) := by
  simp only [interpCommon, Int.cast_prod, Finset.abs_prod]
  calc
    ∏ i ∈ A, |(interpDen A i : ℝ)| ≤ ∏ _i ∈ A, H ^ (A.card - 1) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun i hi => interpNum_abs_le A i i hi H (hd i hi))
    _ = _ := by rw [Finset.prod_const, ← pow_mul, Nat.mul_comm]

theorem interp_lattice_integer (A : Finset ℕ) (y : ℕ → ℕ) (x : ℕ) :
    ∃ z : ℤ, (z : ℝ) = (interpCommon A : ℝ) *
      ((((Lagrange.interpolate A (fun i : ℕ => (i : ℚ))
        (fun i : ℕ => (y i : ℚ))).eval (x : ℚ) : ℚ) : ℝ) - y x) := by
  refine ⟨(∑ i ∈ A, (y i : ℤ) * interpNum A x i * ∏ j ∈ A.erase i, interpDen A j)
      - interpCommon A * (y x : ℤ), ?_⟩
  rw [interp_eval_formula]
  push_cast
  rw [mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hDen : (interpDen A i : ℝ) ≠ 0 := by exact_mod_cast interpDen_ne_zero A i
  have hD : interpCommon A = interpDen A i * ∏ j ∈ A.erase i, interpDen A j :=
    (Finset.mul_prod_erase A (interpDen A) hi).symm
  rw [hD]
  push_cast
  field_simp [hDen]

theorem interpolate_rat_eval_sub_small (S A : Finset ℕ) (hAS : A ⊆ S)
    (y : ℕ → ℕ) (q : ℝ[X]) (hq : q.natDegree < A.card)
    (H ε : ℝ) (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hd : ∀ i ∈ S, ∀ j ∈ S, |(i : ℝ) - (j : ℝ)| ≤ H)
    (ha : ∀ i ∈ S, |(y i : ℝ) - q.eval (i : ℝ)| ≤ ε)
    (x : ℕ) (hx : x ∈ S) :
    |((((Lagrange.interpolate A (fun i : ℕ => (i : ℚ))
        (fun i : ℕ => (y i : ℚ))).eval (x : ℚ) : ℚ) : ℝ) - y x)| ≤
      ε * (1 + (A.card : ℝ) * H ^ (A.card - 1)) := by
  let Q := Lagrange.interpolate A (fun i : ℕ => (i : ℚ)) (fun i : ℕ => (y i : ℚ))
  have hdq : q.degree < (A.card : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hq)
  have hq' := Lagrange.eq_interpolate (natCast_injOn A ℝ) hdq
  have hqeval := congrArg (fun p : ℝ[X] => p.eval (x : ℝ)) hq'
  rw [interp_eval_formula] at hqeval
  have hdiff : ((Q.eval (x : ℚ) : ℚ) : ℝ) - q.eval (x : ℝ) =
      ∑ i ∈ A, ((y i : ℝ) - q.eval (i : ℝ)) *
        (interpNum A x i : ℝ) / (interpDen A i : ℝ) := by
    dsimp [Q]
    rw [interp_eval_formula, hqeval]
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hterm (i : ℕ) (hi : i ∈ A) :
      |(((y i : ℝ) - q.eval (i : ℝ)) *
        (interpNum A x i : ℝ) / (interpDen A i : ℝ))| ≤ ε * H ^ (A.card - 1) := by
    rw [abs_div, abs_mul]
    have hd₁ := interpDen_abs_ge_one A i
    have hn := interpNum_abs_le A i x hi H (fun j hj => hd x hx j (hAS hj))
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd₁)).2
    calc
      |(y i : ℝ) - q.eval (i : ℝ)| * |(interpNum A x i : ℝ)| ≤ ε * H ^ (A.card - 1) :=
        mul_le_mul (ha i (hAS hi)) hn (abs_nonneg _) hε
      _ ≤ ε * H ^ (A.card - 1) * |(interpDen A i : ℝ)| := by
        exact le_mul_of_one_le_right (mul_nonneg hε (pow_nonneg hH _)) hd₁
  have happrox : |((Q.eval (x : ℚ) : ℚ) : ℝ) - q.eval (x : ℝ)| ≤
      (A.card : ℝ) * (ε * H ^ (A.card - 1)) := by
    rw [hdiff]
    calc
      _ ≤ ∑ i ∈ A, |(((y i : ℝ) - q.eval (i : ℝ)) *
        (interpNum A x i : ℝ) / (interpDen A i : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ A, ε * H ^ (A.card - 1) := Finset.sum_le_sum hterm
      _ = _ := by simp
  change |((Q.eval (x : ℚ) : ℚ) : ℝ) - y x| ≤ _
  calc
    _ ≤ |((Q.eval (x : ℚ) : ℚ) : ℝ) - q.eval (x : ℝ)| + |q.eval (x : ℝ) - y x| := abs_sub_le _ _ _
    _ ≤ (A.card : ℝ) * (ε * H ^ (A.card - 1)) + ε :=
      add_le_add happrox (by rw [abs_sub_comm]; exact ha x hx)
    _ = _ := by ring

theorem interpolate_lattice_exact (S A : Finset ℕ) (hAS : A ⊆ S)
    (y : ℕ → ℕ) (q : ℝ[X]) (hq : q.natDegree < A.card)
    (H ε : ℝ) (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hd : ∀ i ∈ S, ∀ j ∈ S, |(i : ℝ) - (j : ℝ)| ≤ H)
    (ha : ∀ i ∈ S, |(y i : ℝ) - q.eval (i : ℝ)| ≤ ε)
    (hsmall : ε * (1 + (A.card : ℝ) * H ^ (A.card - 1)) *
      H ^ (A.card * (A.card - 1)) < 1) :
    ∀ x ∈ S, (Lagrange.interpolate A (fun i : ℕ => (i : ℚ))
      (fun i : ℕ => (y i : ℚ))).eval (x : ℚ) = (y x : ℚ) := by
  intro x hx
  let Q := Lagrange.interpolate A (fun i : ℕ => (i : ℚ)) (fun i : ℕ => (y i : ℚ))
  obtain ⟨z, hz⟩ := interp_lattice_integer A y x
  have hzlt : |(z : ℝ)| < 1 := by
    rw [hz, abs_mul]
    calc
      _ ≤ H ^ (A.card * (A.card - 1)) *
          (ε * (1 + (A.card : ℝ) * H ^ (A.card - 1))) :=
        mul_le_mul (interpCommon_abs_le A H (fun i hi j hj => hd i (hAS hi) j (hAS hj)))
          (interpolate_rat_eval_sub_small S A hAS y q hq H ε hH hε hd ha x hx)
          (abs_nonneg _) (pow_nonneg hH _)
      _ < 1 := by rw [mul_comm]; exact hsmall
  have hzi : |z| < 1 := by exact_mod_cast hzlt
  have hz0 : z = 0 := by
    have := abs_lt.mp hzi
    omega
  rw [hz0, Int.cast_zero] at hz
  have hD : (interpCommon A : ℝ) ≠ 0 := by exact_mod_cast interpCommon_ne_zero A
  have hsub := (mul_eq_zero.mp hz.symm).resolve_left hD
  have he := sub_eq_zero.mp hsub
  exact_mod_cast he

end NextRiemannChallenge

namespace NextRiemannChallenge
open Polynomial Finset

/-- Integer points on an irreducible polynomial-power curve in a sufficiently
short interval: a real Taylor approximant is only used for the error bound,
while the exact interpolating polynomial has rational coefficients. -/
theorem short_interval_power_card_le (P : ℤ[X]) (hp : Irreducible P)
    (hdP : 0 < P.natDegree) (j r a H : ℕ) (hj : 2 ≤ j) (hr : 1 ≤ r)
    (hH : 1 ≤ H) (S : Finset ℕ) (y : ℕ → ℕ) (q : ℝ[X])
    (hq : q.natDegree < r) (ε : ℝ) (hε : 0 ≤ ε)
    (hinterval : ∀ n ∈ S, a ≤ n ∧ n < a + H)
    (hpower : ∀ n ∈ S, (y n : ℤ)^j = P.eval (n : ℤ))
    (happrox : ∀ n ∈ S, |(y n : ℝ) - q.eval (n : ℝ)| ≤ ε)
    (hsmall : ε * (1 + (r : ℝ) * (H : ℝ) ^ (r - 1)) *
      (H : ℝ) ^ (r * (r - 1)) < 1) :
    S.card ≤ max P.natDegree (j * (r - 1)) := by
  by_cases hrS : r ≤ S.card
  · obtain ⟨A, hAS, hA⟩ := Finset.exists_subset_card_eq hrS
    let Q := Lagrange.interpolate A (fun i : ℕ => (i : ℚ)) (fun i : ℕ => (y i : ℚ))
    have hgap : ∀ i ∈ S, ∀ k ∈ S, |(i : ℝ) - (k : ℝ)| ≤ (H : ℝ) := by
      intro i hi k hk
      obtain ⟨hil, hiu⟩ := hinterval i hi
      obtain ⟨hkl, hku⟩ := hinterval k hk
      rw [abs_le]
      constructor
      · have : -(H : ℤ) ≤ (i : ℤ) - (k : ℤ) := by omega
        exact_mod_cast this
      · have : (i : ℤ) - (k : ℤ) ≤ (H : ℤ) := by omega
        exact_mod_cast this
    have hmatch : ∀ n ∈ S, Q.eval (n : ℚ) = (y n : ℚ) :=
      interpolate_lattice_exact S A hAS y q (by rwa [hA]) (H : ℝ) ε
        (le_trans (by norm_num : (0 : ℝ) ≤ 1) (by exact_mod_cast hH)) hε hgap happrox (by simpa only [hA] using hsmall)
    have hQdeg : Q.natDegree ≤ r - 1 := by
      apply Polynomial.natDegree_le_of_degree_le
      simpa only [Q, hA] using
        (Lagrange.degree_interpolate_le (fun i : ℕ => (y i : ℚ)) (natCast_injOn A ℚ))
    let T := S.map ⟨fun n : ℕ => (n : ℤ), Nat.cast_injective⟩
    have hT : ∀ x ∈ T, ((P.eval x : ℤ) : ℚ) = Q.eval (x : ℚ)^j := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hx
      have hpw := congrArg (fun v : ℤ => (v : ℚ)) (hpower n hn)
      push_cast at hpw
      change ((P.eval (n : ℤ) : ℤ) : ℚ) = Q.eval (((n : ℤ) : ℚ))^j
      rw [Int.cast_natCast, hmatch n hn]
      exact hpw.symm
    have hb := rat_intersection_card_le P Q hp hdP j hj T hT
    have hb' : S.card ≤ max P.natDegree (j * Q.natDegree) := by simpa [T] using hb
    exact hb'.trans (max_le_max le_rfl (Nat.mul_le_mul_left j hQdeg))
  · have hs : S.card ≤ r - 1 := by omega
    have hmul : r - 1 ≤ j * (r - 1) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (r - 1) (show 1 ≤ j by omega)
    exact hs.trans (hmul.trans (le_max_right _ _))

end NextRiemannChallenge

namespace NextRiemannChallenge
open Polynomial Filter Set
open scoped Topology BigOperators

noncomputable def rootDerivPoly (P : ℝ[X]) (β : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | r + 1 => P * (rootDerivPoly P β r).derivative +
      C (β - (r:ℝ)) * P.derivative * (rootDerivPoly P β r)

theorem rootDerivPoly_degree (P : ℝ[X]) (β : ℝ) (hd : 2 ≤ P.natDegree) (r : ℕ) :
    (rootDerivPoly P β r).natDegree ≤ r * (P.natDegree - 1) := by
  induction r with
  | zero => simp [rootDerivPoly]
  | succ r ih =>
    cases r with
    | zero =>
      simp [rootDerivPoly]
      exact natDegree_mul_le.trans (by simp)
    | succ s =>
      let R := rootDerivPoly P β (s+1)
      have hR : R.natDegree ≤ (s+1)*(P.natDegree-1) := ih
      have hrpos : 0 < (s+1)*(P.natDegree-1) := Nat.mul_pos (by omega) (by omega)
      have hRder : R.derivative.natDegree ≤ (s+1)*(P.natDegree-1)-1 :=
        (natDegree_derivative_le R).trans (Nat.sub_le_sub_right hR 1)
      have hpder : P.derivative.natDegree ≤ P.natDegree-1 := natDegree_derivative_le P
      change (P * R.derivative + C (β - ((s+1:ℕ):ℝ)) * P.derivative * R).natDegree ≤ _
      refine (natDegree_add_le _ _).trans (max_le_iff.mpr ⟨?_,?_⟩)
      · apply (natDegree_mul_le).trans
        rw [Nat.succ_mul]
        omega
      · apply (natDegree_mul_le).trans
        have hC := (natDegree_mul_le (p := C (β - ((s+1:ℕ):ℝ))) (q := P.derivative))
        simp only [natDegree_C, zero_add] at hC
        rw [Nat.succ_mul]
        omega

theorem root_iteratedDeriv_eq (P : ℝ[X]) (β : ℝ) (r : ℕ) (x : ℝ)
    (hx : 0 < P.eval x) :
    iteratedDeriv r (fun y => (P.eval y) ^ β) x =
      (P.eval x) ^ (β - (r:ℝ)) * (rootDerivPoly P β r).eval x := by
  induction r generalizing x with
  | zero => simp [rootDerivPoly]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hnear : ∀ᶠ y in 𝓝 x, 0 < P.eval y :=
      (P.hasDerivAt x).continuousAt.eventually (lt_mem_nhds hx)
    have hEq : iteratedDeriv r (fun y => (P.eval y) ^ β) =ᶠ[𝓝 x]
        (fun y => (P.eval y) ^ (β - (r:ℝ)) * (rootDerivPoly P β r).eval y) :=
      hnear.mono fun y hy => ih y hy
    rw [hEq.deriv_eq]
    have hrpow := (Real.hasDerivAt_rpow_const (p := β-(r:ℝ)) (Or.inl (ne_of_gt hx))).comp
      x (P.hasDerivAt x)
    have hprod := hrpow.mul ((rootDerivPoly P β r).hasDerivAt x)
    have hprod' : HasDerivAt
        (fun y => (P.eval y) ^ (β - (r:ℝ)) * (rootDerivPoly P β r).eval y)
        ((β-(r:ℝ))*(P.eval x)^(β-(r:ℝ)-1)*P.derivative.eval x*(rootDerivPoly P β r).eval x +
          (P.eval x)^(β-(r:ℝ))*(rootDerivPoly P β r).derivative.eval x) x := by
      exact hprod
    rw [hprod'.deriv]
    simp only [rootDerivPoly, eval_add, eval_mul, eval_C]
    have he : β - ((r+1:ℕ):ℝ) = β - (r:ℝ) - 1 := by push_cast; ring
    rw [he]
    have he' : (P.eval x) ^ (β - (r:ℝ)) =
        (P.eval x) ^ (β - (r:ℝ)-1) * P.eval x := by
      calc
        _ = (P.eval x) ^ ((β - (r:ℝ)-1)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]
    rw [he']
    ring

theorem root_contDiffAt (P : ℝ[X]) (β : ℝ) (r : ℕ) (x : ℝ) (hx : 0 < P.eval x) :
    ContDiffAt ℝ r (fun y => (P.eval y) ^ β) x := by
  have hP : ContDiff ℝ r (fun y : ℝ => P.eval y) := by
    simpa using P.contDiff_aeval (𝕜 := ℝ) r
  exact (Real.contDiffAt_rpow_const_of_ne (p := β) (n := r) (ne_of_gt hx)).comp
    x hP.contDiffAt

theorem polynomial_positive_lower (P : ℝ[X]) (hp : 0 < P.leadingCoeff) :
    ∀ᶠ x : ℝ in atTop, (P.leadingCoeff/2) * x ^ P.natDegree ≤ P.eval x := by
  have ht : ∀ᶠ x : ℝ in atTop, P.leadingCoeff/2 < P.eval x / x ^ P.natDegree :=
    (tendsto_order.1 P.tendsTo_atTop_div_nhds_leadingCoeff).1 _ (by linarith)
  filter_upwards [ht, eventually_ge_atTop (1:ℝ)] with x hx hx1
  exact (lt_div_iff₀ (pow_pos (by linarith) _)).mp hx |>.le

theorem polynomial_abs_upper (P : ℝ[X]) (D : ℕ) (hd : P.natDegree ≤ D) :
    ∀ᶠ x : ℝ in atTop, |P.eval x| ≤ (|P.leadingCoeff|+1)*x^D := by
  have ht : ∀ᶠ x : ℝ in atTop, |P.eval x / x^P.natDegree| < |P.leadingCoeff|+1 :=
    (tendsto_order.1 P.tendsTo_atTop_div_nhds_leadingCoeff.abs).2 _ (by linarith)
  filter_upwards [ht, eventually_ge_atTop (1:ℝ)] with x hx hx1
  have hxpow : 0 < x^P.natDegree := pow_pos (by linarith) _
  rw [abs_div, abs_of_pos hxpow] at hx
  exact ((div_lt_iff₀ hxpow).mp hx).le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hd) (by positivity))

theorem root_derivative_inverse_bound (P : ℝ[X]) (β : ℝ) (hβ : β ≤ 1)
    (hd : 2 ≤ P.natDegree) (hp : 0 < P.leadingCoeff) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ x ≥ B,
      1 ≤ P.eval x ∧
        |iteratedDeriv (P.natDegree+1) (fun y => (P.eval y)^β) x| ≤ A/x := by
  let d := P.natDegree
  let r := d+1
  let R := rootDerivPoly P β r
  let D := r*(d-1)
  let c := P.leadingCoeff/2
  let M := |R.leadingCoeff|+1
  have hc : 0<c := by dsimp [c]; linarith
  have hM : 0<M := by dsimp [M]; positivity
  have hD : D+1=d*d := by
    dsimp [D,r]
    obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by dsimp [d]; omega)
    rw [he]
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  have hdegR : R.natDegree ≤ D := rootDerivPoly_degree P β hd r
  have hlow := polynomial_positive_lower P hp
  have hup := polynomial_abs_upper R D hdegR
  have hPinf : Tendsto (fun x : ℝ => P.eval x) atTop atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
      (natDegree_pos_iff_degree_pos.mp (by omega)) hp.le
  have hone : ∀ᶠ x : ℝ in atTop, 1 ≤ P.eval x := hPinf.eventually_ge_atTop 1
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hlow.and (hup.and hone))
  refine ⟨M/c^d, max B 1, by positivity, le_max_right _ _, ?_⟩
  intro x hx
  have hxB := (le_max_left B 1).trans hx
  have hx1 := (le_max_right B 1).trans hx
  have hx0 : 0 < x := by linarith
  obtain ⟨hP,hR,hP1⟩ := hB x hxB
  have hP0 : 0 < P.eval x := by linarith
  refine ⟨hP1, ?_⟩
  change |iteratedDeriv r (fun y => (P.eval y)^β) x| ≤ (M/c^d)/x
  rw [root_iteratedDeriv_eq P β r x hP0, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hP0 _)]
  have hExp : β-(r:ℝ) ≤ -(d:ℝ) := by dsimp [r]; push_cast; linarith
  have hRpow := Real.rpow_le_rpow_of_exponent_le hP1 hExp
  rw [Real.rpow_neg hP0.le, Real.rpow_natCast] at hRpow
  have hden : c^d*x^(d*d) ≤ (P.eval x)^d := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hP d
  have hinv : ((P.eval x)^d)⁻¹ ≤ (c^d*x^(d*d))⁻¹ :=
    inv_anti₀ (by positivity) hden
  calc
    _ ≤ (c^d*x^(d*d))⁻¹*(M*x^D) :=
      mul_le_mul (hRpow.trans hinv) hR (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [←hD,pow_succ]
      field_simp

/-- Taylor polynomial of degree at most d=P.natDegree. Its error on a right interval
of length H at a≥X≥B is at most C H^(d+1)/X. This intentionally uses the weaker
decay x^(-1), sufficient for the integer-determinant argument. -/
theorem root_taylor_short_interval (P : ℝ[X]) (β : ℝ) (hβ : β ≤ 1)
    (hd : 2 ≤ P.natDegree) (hp : 0 < P.leadingCoeff) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ X ≥ B, ∀ a ≥ X, ∀ H > 0,
      ∃ Q : ℝ[X], Q.natDegree < P.natDegree+1 ∧
        ∀ t ∈ Icc (0:ℝ) H, |(P.eval (a+t))^β - Q.eval t| ≤ (A/X)*H^(P.natDegree+1) := by
  obtain ⟨A,B,hA,hB,hbound⟩ := root_derivative_inverse_bound P β hβ hd hp
  refine ⟨A,B,hA,hB,?_⟩
  intro X hXB a ha H hH
  let d := P.natDegree
  let f := fun x : ℝ => (P.eval x)^β
  let S := Icc a (a+H)
  let Q : ℝ[X] := ∑ i ∈ Finset.range (d+1),
    C (((i.factorial:ℝ)⁻¹) * iteratedDerivWithin i f S a) * Polynomial.X^i
  have hXpos : 0<X := by linarith
  have hpos (x : ℝ) (hx : x ∈ S) : 0 < P.eval x := by
    have hxB := hXB.trans (ha.trans hx.1)
    linarith [(hbound x hxB).1]
  have hf : ContDiffOn ℝ (d+1) f S := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    exact_mod_cast root_contDiffAt P β (d+1) x (hpos x hx)
  have huniq : UniqueDiffOn ℝ S := uniqueDiffOn_Icc (by linarith)
  have hder (x : ℝ) (hx : x ∈ S) : ‖iteratedDerivWithin (d+1) f S x‖ ≤ A/X := by
    have hcd : ContDiffAt ℝ (d+1:ℕ) f x := root_contDiffAt P β _ x (hpos x hx)
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq hcd hx, Real.norm_eq_abs]
    exact (hbound x (hXB.trans (ha.trans hx.1))).2.trans
      (div_le_div_of_nonneg_left hA.le hXpos (ha.trans hx.1))
  have hQdeg : Q.natDegree ≤ d := by
    dsimp [Q]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact natDegree_mul_le.trans (by
      simp only [natDegree_C,zero_add,natDegree_X_pow]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hQeval (t : ℝ) : Q.eval t = taylorWithinEval f d S a (a+t) := by
    rw [taylor_within_apply]
    simp only [Q,Polynomial.eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
      smul_eq_mul,add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨Q, Nat.lt_succ_of_le hQdeg, ?_⟩
  intro t ht
  have hx : a+t ∈ S := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htaylor := taylor_mean_remainder_bound hf hx hder
  rw [← hQeval t, Real.norm_eq_abs, add_sub_cancel_left] at htaylor
  change |f (a+t)-Q.eval t| ≤ _
  have hfact : 1 ≤ (d.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_pos d
  calc
    _ ≤ A/X*t^(d+1)/(d.factorial:ℝ) := htaylor
    _ ≤ A/X*t^(d+1) := div_le_self (by positivity [ht.1]) hfact
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 _) (by positivity)

theorem root_taylor_absolute (P : ℝ[X]) (β : ℝ) (hβ : β ≤ 1)
    (hd : 2 ≤ P.natDegree) (hp : 0 < P.leadingCoeff) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ X ≥ B, ∀ a ≥ X, ∀ H > 0,
      ∃ Q : ℝ[X], Q.natDegree < P.natDegree+1 ∧
        ∀ t ∈ Icc a (a+H), |(P.eval t)^β - Q.eval t| ≤ (A/X)*H^(P.natDegree+1) := by
  obtain ⟨A,B,hA,hB,h⟩ := root_taylor_short_interval P β hβ hd hp
  refine ⟨A,B,hA,hB,?_⟩
  intro X hX a ha H hH
  obtain ⟨Q,hQ,herr⟩ := h X hX a ha H hH
  refine ⟨Q.comp (Polynomial.X - C a),?_,?_⟩
  · have he := natDegree_comp_le (p := Q) (q := Polynomial.X - C a)
    rw [natDegree_X_sub_C,mul_one] at he
    exact he.trans_lt hQ
  · intro t ht
    have ht' : t-a ∈ Icc (0:ℝ) H := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have he := herr (t-a) ht'
    have ha' : a+(t-a)=t := by ring
    rw [ha'] at he
    simpa [eval_comp] using he

end NextRiemannChallenge

namespace NextRiemannChallenge

/-- Genuine prime powers with exponent at least e0. -/
noncomputable def highPowerCount (f : ℕ → ℕ) (S : Finset ℕ) (e0 : ℕ) : ℕ := by
  classical
  exact (S.filter fun n => ∃ p e : ℕ, p.Prime ∧ e0 ≤ e ∧ p^e = f n).card

theorem highPowerCount_le (f : ℕ → ℕ) (S : Finset ℕ) (L E e0 : ℕ)
    (hLE : E ≤ L * e0)
    (hi : Set.InjOn f ↑S)
    (hb : ∀ x ∈ S, f x < 2^E)
    :
    highPowerCount f S e0 ≤ 2^L * E := by
  classical
  let bad := S.filter (fun x => ∃ p e : ℕ, p.Prime ∧ e0 ≤ e ∧ p^e = f x)
  let target := (Finset.range (2^L)).product (Finset.range E)
  have hex (x : bad) : ∃ p e : ℕ, p.Prime ∧ e0 ≤ e ∧ p^e = f x := by
    have hx := Finset.mem_filter.mp x.property
    exact hx.2
  choose p e hp he hval using hex
  have hxS (x : bad) : x.val ∈ S := (Finset.mem_filter.mp x.property).1
  have hpBound (x : bad) : p x < 2^L := by
    apply lt_of_not_ge
    intro hpBig
    have h1 : (2:ℕ)^E ≤ (2^L)^e0 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hLE
    have h2 := Nat.pow_le_pow_left hpBig e0
    have h3 := Nat.pow_le_pow_right (hp x).pos (he x)
    have h4 : (2:ℕ)^E ≤ f x := by
      rw [← hval x]
      exact h1.trans (h2.trans h3)
    exact (not_le_of_gt (hb x (hxS x))) h4
  have heBound (x : bad) : e x < E := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    have h2 := Nat.pow_le_pow_left (hp x).two_le (e x)
    exact h2.trans_lt ((hval x).symm ▸ hb x (hxS x))
  let map : bad → target := fun x => ⟨(p x,e x), by
    simp [target, Finset.mem_range, hpBound x, heBound x]⟩
  have hm : Function.Injective map := by
    intro x y hmap
    apply Subtype.ext
    apply hi (hxS x) (hxS y)
    have hcoords := congrArg Subtype.val hmap
    change (p x,e x) = (p y,e y) at hcoords
    have hpp := congrArg Prod.fst hcoords
    change p x = p y at hpp
    have hee := congrArg Prod.snd hcoords
    change e x = e y at hee
    rw [← hval x, ← hval y, hpp, hee]
  have hcard := Finset.card_le_card_of_injective hm
  simpa [highPowerCount, bad, target] using hcard

/-- Every positive-leading integer polynomial of positive degree has a uniform
upper bound C*n^degree and eventually nonnegative values. -/
theorem polynomial_eval_natAbs_pow_bound (P : Polynomial ℤ)
    (hdeg : 0 < P.natDegree) (hlead : 0 < P.leadingCoeff) :
    ∃ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, (P.eval (n:ℤ)).natAbs ≤ C*n^P.natDegree := by
  let Q := P.map (Int.castRingHom ℝ)
  have hQdeg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hT : Tendsto (fun n : ℕ => Q.eval (n:ℝ) / (n:ℝ)^Q.natDegree) atTop (𝓝 Q.leadingCoeff) :=
    (Q.tendsTo_atTop_div_nhds_leadingCoeff).comp tendsto_natCast_atTop_atTop
  obtain ⟨C,hC⟩ := exists_nat_gt Q.leadingCoeff
  obtain ⟨B₁,hB₁⟩ := eventually_atTop.mp (hT.eventually_lt_const hC)
  obtain ⟨B₂,hB₂⟩ := integer_polynomial_eval_eventually_ge_two P hdeg hlead
  refine ⟨C,max 1 (max B₁ B₂),?_⟩
  intro n hn
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hnB₁ : B₁ ≤ n := by omega
  have hnB₂ : B₂ ≤ n := by omega
  have hQval : Q.eval (n:ℝ) = (↑(P.eval (n:ℤ) : ℤ):ℝ) := by
    dsimp [Q]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    rfl
  have hcast : ((P.eval (n:ℤ)).natAbs:ℝ) = (↑(P.eval (n:ℤ) : ℤ):ℝ) := by
    have heq : (↑(P.eval (n:ℤ)).natAbs:ℤ) = P.eval (n:ℤ) := Int.natAbs_of_nonneg (by linarith [hB₂ n hnB₂])
    have hh := congrArg (fun z:ℤ => (z:ℝ)) heq
    simpa only [Int.cast_natCast] using hh
  have h := (div_le_iff₀ (show 0 < (n:ℝ)^Q.natDegree by positivity)).mp (hB₁ n hnB₁).le
  rw [hQdeg,hQval,←hcast] at h
  exact_mod_cast h

/-- Eventual injectivity on natural inputs of positive-leading nonconstant polynomials. -/
theorem polynomial_natAbs_eventually_injective (P : Polynomial ℤ)
    (hdeg : 0 < P.natDegree) (hlead : 0 < P.leadingCoeff) :
    ∃ N : ℕ, Set.InjOn (fun n : ℕ => (P.eval (n:ℤ)).natAbs) (Set.Ici N) := by
  let Q := P.map (Int.castRingHom ℝ)
  have hQdeg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hQlc : 0 < Q.leadingCoeff := by
    change 0 < (P.map (Int.castRingHom ℝ)).leadingCoeff
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    change (0:ℝ) < (P.leadingCoeff:ℝ)
    exact_mod_cast hlead
  have hDlc : 0 < Q.derivative.leadingCoeff := by
    rw [Polynomial.leadingCoeff_derivative, hQdeg]
    positivity
  have hT : Tendsto (fun x:ℝ => Q.derivative.eval x / x^Q.derivative.natDegree) atTop (𝓝 Q.derivative.leadingCoeff) := Q.derivative.tendsTo_atTop_div_nhds_leadingCoeff
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hT.eventually_const_lt hDlc)
  let B' : ℝ := max 1 B
  have hmono : StrictMonoOn (fun x:ℝ => Q.eval x) (Set.Ioi B') := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi B') Q.continuous.continuousOn
    intro x hx
    rw [interior_Ioi] at hx
    have hxB : B < x := lt_of_le_of_lt (le_max_right _ _) hx
    have hxpos : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
      ((le_max_left _ _).trans (le_of_lt hx))
    rw [(Q.hasDerivAt x).deriv]
    exact (div_pos_iff_of_pos_right (show 0 < x^Q.derivative.natDegree by positivity)).mp
      (hB x hxB.le)
  obtain ⟨N,hN⟩ := exists_nat_gt B'
  obtain ⟨N₂,hN₂⟩ := integer_polynomial_eval_eventually_ge_two P hdeg hlead
  refine ⟨max N N₂, ?_⟩
  intro a ha b hb hab
  have ha' : N ≤ a := (le_max_left _ _).trans ha
  have hb' : N ≤ b := (le_max_left _ _).trans hb
  have haI : (a:ℝ) ∈ Set.Ioi B' := hN.trans_le (show (N:ℝ) ≤ (a:ℝ) by exact_mod_cast ha')
  have hbI : (b:ℝ) ∈ Set.Ioi B' := hN.trans_le (show (N:ℝ) ≤ (b:ℝ) by exact_mod_cast hb')
  have hval (n:ℕ) (hn : N₂ ≤ n) :
      Q.eval (n:ℝ) = ((P.eval (n:ℤ)).natAbs:ℝ) := by
    have hcast : (↑(P.eval (n:ℤ)).natAbs:ℤ) = P.eval (n:ℤ) :=
      Int.natAbs_of_nonneg (by linarith [hN₂ n hn])
    dsimp [Q]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    change (↑(P.eval (n:ℤ)):ℝ) = _
    have hh := congrArg (fun z:ℤ => (z:ℝ)) hcast
    simpa only [Int.cast_natCast] using hh.symm
  change (P.eval (a:ℤ)).natAbs = (P.eval (b:ℤ)).natAbs at hab
  have heq : Q.eval (a:ℝ) = Q.eval (b:ℝ) := by
    rw [hval a ((le_max_right _ _).trans ha), hval b ((le_max_right _ _).trans hb), hab]
  exact_mod_cast hmono.injOn haI hbI heq

theorem sq_le_two_pow_of_four_le (m:ℕ) (hm:4 ≤ m) : m*m ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    calc
      (m+1)*(m+1) ≤ 2*(m*m) := by nlinarith
      _ ≤ 2*2^m := Nat.mul_le_mul_left _ ih
      _ = 2^m*2 := Nat.mul_comm _ _

/-- Elementary high-exponent deletion with an explicit degree-dependent
power saving.  The use of dyadic logarithm is only to eliminate moving floors. -/
theorem high_exponent_proper_power_bound (P : Polynomial ℤ)
    (hdeg : 0 < P.natDegree) (hlead : 0 < P.leadingCoeff) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ B : ℕ, ∀ X ≥ B,
      (highPowerCount (fun n : ℕ => (P.eval (n:ℤ)).natAbs)
        (Finset.Ico X (2*X)) (P.natDegree+1):ℝ) ≤ C * (X:ℝ)^(1-κ) := by
  let d := P.natDegree
  let K := 4*(d+1)
  let L := 4*d+1
  let e := L*(d+1)
  have hd : 0 < d := hdeg
  have hK : 0 < K := by dsimp [K]; omega
  obtain ⟨C,N,hN⟩ := polynomial_eval_natAbs_pow_bound P hdeg hlead
  obtain ⟨N',hN'⟩ := polynomial_natAbs_eventually_injective P hdeg hlead
  let m₀ := 4+C+N+N'+K*d+d+e
  refine ⟨2/(K:ℝ), by positivity, ?_,1,by norm_num,2^(K*m₀),?_⟩
  · have hKr : (2:ℝ)<K := by exact_mod_cast (show 2<K by dsimp [K]; omega)
    exact (div_lt_one (by positivity)).2 hKr
  intro X hX
  let m := Nat.log (2^K) X
  have hbase : 1 < 2^K := Nat.one_lt_pow hK.ne' (by decide)
  have hXpos : 0 < X := (Nat.pow_pos (by decide)).trans_le hX
  have hm₀ : m₀ ≤ m := by
    apply Nat.le_log_of_pow_le hbase
    rw [pow_mul] at hX
    exact hX
  have hm4 : 4≤m := by dsimp [m₀] at hm₀; omega
  have hCm : C≤m := by dsimp [m₀] at hm₀; omega
  have hNm : N≤m := by dsimp [m₀] at hm₀; omega
  have hN'm : N'≤m := by dsimp [m₀] at hm₀; omega
  have hEm : e≤m := by dsimp [m₀] at hm₀; omega
  have hgap : K*d+d≤m := by dsimp [m₀] at hm₀; omega
  have hlo : 2^(K*m) ≤ X := by
    change 2^(K*Nat.log (2^K) X) ≤ X
    rw [pow_mul]
    exact Nat.pow_log_le_self (2^K) hXpos.ne'
  have hhi : X < 2^(K*(m+1)) := by
    change X < 2^(K*(Nat.log (2^K) X+1))
    rw [pow_mul]
    exact Nat.lt_pow_succ_log_self hbase X
  have hmX : m ≤ X := (show m≤2^m from Nat.lt_two_pow_self.le).trans
    ((Nat.pow_le_pow_right (by decide) (show m≤K*m by nlinarith)).trans hlo)
  let S := Finset.Ico X (2*X)
  have hcnt : highPowerCount (fun n:ℕ => (P.eval (n:ℤ)).natAbs) S (d+1) ≤ 2^(L*m)*(e*m) := by
    apply highPowerCount_le _ _ (L*m) (e*m) (d+1)
    · dsimp [e]; ring_nf; exact le_rfl
    · exact hN'.mono (fun n hn => (hN'm.trans hmX).trans (Finset.mem_Ico.mp hn).1)
    · intro n hn
      have hnhi : n < 2^(K*(m+1)+1) := by
        rw [pow_succ, mul_comm]
        exact (Finset.mem_Ico.mp hn).2.trans (Nat.mul_lt_mul_of_pos_left hhi (by decide))
      have hNn := hNm.trans (hmX.trans (Finset.mem_Ico.mp hn).1)
      calc
        (P.eval (n:ℤ)).natAbs ≤ C*n^d := hN n hNn
        _ ≤ 2^m*n^d := Nat.mul_le_mul_right _ (hCm.trans Nat.lt_two_pow_self.le)
        _ < 2^m*(2^(K*(m+1)+1))^d := Nat.mul_lt_mul_of_pos_left
          (Nat.pow_lt_pow_left hnhi hd.ne') (Nat.pow_pos (by decide))
        _ = 2^(m+(K*(m+1)+1)*d) := by rw [←pow_mul,←pow_add]
        _ ≤ 2^(e*m) := by
          apply Nat.pow_le_pow_right (by decide)
          dsimp [e,L,K] at *
          nlinarith
  have hbad : 2^(L*m)*(e*m) ≤ 2^((L+1)*m) := by
    calc
      _ ≤ 2^(L*m)*2^m := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right m hEm).trans (sq_le_two_pow_of_four_le m hm4))
      _ = _ := by rw [←pow_add]; congr 1; ring
  have hσ : (1-2/(K:ℝ)) = ((L+1:ℕ):ℝ)/(K:ℝ) := by
    have hK0 : (K:ℝ) ≠ 0 := by positivity
    field_simp
    dsimp [K,L]
    push_cast
    ring
  have hσ0 : 0 ≤ (1-2/(K:ℝ)) := by
    rw [hσ]; positivity
  have hp := Real.rpow_le_rpow (show 0≤((2^(K*m):ℕ):ℝ) by positivity)
    (show ((2^(K*m):ℕ):ℝ)≤(X:ℝ) by exact_mod_cast hlo) hσ0
  rw [hσ] at hp ⊢
  have hEq : (((2^(K*m):ℕ):ℝ)^(((L+1:ℕ):ℝ)/(K:ℝ))) = ((2^((L+1)*m):ℕ):ℝ) := by
    push_cast
    rw [←Real.rpow_natCast (2:ℝ) (K*m), ←Real.rpow_mul (by norm_num : (0:ℝ)≤2), ←Real.rpow_natCast (2:ℝ) ((L+1)*m)]
    congr 1
    push_cast
    have hK0 : (K:ℝ) ≠ 0 := by positivity
    field_simp
  rw [hEq] at hp
  rw [one_mul]
  exact (show (highPowerCount (fun n:ℕ => (P.eval (n:ℤ)).natAbs) S (d+1):ℝ) ≤
      ((2^((L+1)*m):ℕ):ℝ) by exact_mod_cast hcnt.trans hbad).trans hp

noncomputable def boundedExponentCount (f : ℕ → ℕ) (S : Finset ℕ) (e : ℕ) : ℕ := by
  classical
  exact (S.filter fun n => ∃ y : ℕ, y ^ e = f n).card

theorem card_block_cover_le (S : Finset ℕ) (X H K : ℕ) (hH : 0 < H)
    (hS : S ⊆ Finset.Ico X (2 * X))
    (hblock : ∀ a : ℕ, X ≤ a → a ≤ 2 * X →
      (S.filter fun n => a ≤ n ∧ n < a + H).card ≤ K) :
    S.card ≤ (X / H + 1) * K := by
  classical
  let A := fun i : ℕ => S.filter fun n => X + i * H ≤ n ∧ n < X + i * H + H
  have hsub : S ⊆ (Finset.range (X/H+1)).biUnion A := by
    intro n hn
    have hn' := Finset.mem_Ico.mp (hS hn)
    let i := (n-X)/H
    have hi : i ≤ X/H := Nat.div_le_div_right (by omega)
    have hm : (n-X)%H + i*H = n-X := by
      simpa [i,mul_comm] using (Nat.mod_add_div (n-X) H)
    have hmod := Nat.mod_lt (n-X) hH
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hn,by omega,by omega⟩⟩
  calc
    _ ≤ ((Finset.range (X/H+1)).biUnion A).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (X/H+1), (A i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range (X/H+1), K := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ X/H := by have := Finset.mem_range.mp hi; omega
      have hip : i*H ≤ X := (Nat.mul_le_mul_right H hi').trans (Nat.div_mul_le_self X H)
      exact hblock (X+i*H) (by omega) (by omega)
    _ = _ := by simp

/-- Family-uniform constants obtained by taking finite maxima. -/
theorem simultaneous_deletion_bound
    (Ps : List (Polynomial ℤ))
    (h : ∀ P ∈ Ps, ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ B : ℕ, ∀ X ≥ B,
        (properPowerCount (fun n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)):ℝ) ≤ C * (X:ℝ)^σ) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ B : ℕ, ∀ X ≥ B, ∀ P ∈ Ps,
        (properPowerCount (fun n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)):ℝ) ≤ C * (X:ℝ)^σ := by
  induction Ps with
  | nil => exact ⟨0,by norm_num,by norm_num,0,by norm_num,1,by simp⟩
  | cons P Ps ih =>
    obtain ⟨s,hs0,hs,C,hC,B,hB⟩ := h P (by simp)
    obtain ⟨t,ht0,ht,D,hD,N,hN⟩ := ih (fun Q hQ => h Q (by simp [hQ]))
    refine ⟨max s t,le_trans hs0 (le_max_left _ _),max_lt hs ht,max C D,
      le_trans hC (le_max_left _ _),max 1 (max B N),?_⟩
    intro X hX Q hQ
    have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (le_max_left 1 (max B N)).trans hX
    have hXB : B ≤ X := (le_max_left B N).trans ((le_max_right _ _).trans hX)
    have hXN : N ≤ X := (le_max_right B N).trans ((le_max_right _ _).trans hX)
    rcases List.mem_cons.mp hQ with rfl | hQ
    · exact (hB X hXB).trans (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)) (by positivity) (hC.trans (le_max_left _ _)))
    · exact (hN X hXN Q hQ).trans (mul_le_mul (le_max_right _ _)
        (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_right _ _)) (by positivity) (hD.trans (le_max_right _ _)))

theorem family_count_gap_of_individual_deletion
    (Ps : List (Polynomial ℤ))
    (h : ∀ P ∈ Ps, ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ B : ℕ, ∀ X ≥ B,
        (properPowerCount (fun n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)):ℝ) ≤ C * (X:ℝ)^σ) :
    ∃ σ : ℝ, σ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ B : ℕ, ∀ X ≥ B,
      (familyPowerCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)):ℝ) ≤
      (familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)):ℝ) + C*(X:ℝ)^σ := by
  obtain ⟨σ,hσ0,hσ,C,hC,B,hB⟩ := simultaneous_deletion_bound Ps h
  refine ⟨σ,hσ,(Ps.length:ℝ)*C,by positivity,B,?_⟩
  intro X hX
  let K := Nat.floor (C*(X:ℝ)^σ)
  have hk : ∀ P ∈ Ps, properPowerCount (fun n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)) ≤ K := by
    intro P hp
    exact (Nat.le_floor_iff (by positivity)).mpr (hB X hX P hp)
  have hcount := familyCount_transfer Ps (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)) K hk
  have hreal : (familyPowerCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)):ℝ) ≤
      (familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)):ℝ) + (Ps.length:ℝ)*(K:ℝ) := by
    exact_mod_cast hcount
  have hk' : (K:ℝ) ≤ C*(X:ℝ)^σ := Nat.floor_le (by positivity)
  exact hreal.trans (by rw [mul_assoc]; gcongr)

/-- A transfer lemma, to be instantiated only with a proved deletion theorem. -/
theorem polyUFZTF_count_of_deletion (h : PolyUFZTF)
    (hdel : ∀ P : Polynomial ℤ, Irreducible P → 0 < P.natDegree → 0 < P.leadingCoeff →
      ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ B : ℕ, ∀ X ≥ B,
        (properPowerCount (fun n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)):ℝ) ≤ C * (X:ℝ)^σ)
    (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps) (ha : Admissible Ps)
    (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, ∀ X ≥ B, (X:ℝ)^(1-η) ≤
      (familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).toNat) (Finset.Ico X (2*X)):ℝ) := by
  obtain ⟨Qs,hfQ,hnaQ,haQ,hm⟩ := prime_family_dedup Ps hf ha
  let g := fun X : ℕ => familyPowerCount Qs (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X))
  let p := fun X : ℕ => familyPrimeCount Qs (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X))
  obtain ⟨σ,hσ,C,hC,B,hB⟩ := family_count_gap_of_individual_deletion Qs
    (fun P hP => hdel P (hfQ.2 P hP).1 (hfQ.2 P hP).2.1 (hfQ.2 P hP).2.2)
  have hg : ∀ α : ℝ, 0 < α → ∃ N : ℕ, ∀ X ≥ N, (X:ℝ)^(1-α) ≤ (g X:ℝ) := by
    intro α hα
    obtain ⟨N,_,hN⟩ := polyUFZTF_powerCount_lower h Qs hfQ hnaQ haQ α hα
    exact ⟨N,hN⟩
  obtain ⟨N,hN⟩ := powerSaving_count_transfer g p C σ hC hσ hg ⟨B,hB⟩ η hη
  obtain ⟨M,hM⟩ := primePolynomialFamily_eval_eventually_ge_two Ps hf
  refine ⟨max M N,?_⟩
  intro X hX
  have hq := hN X ((le_max_right _ _).trans hX)
  have he : familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).toNat) (Finset.Ico X (2*X)) = p X := by
    classical
    unfold p familyPrimeCount
    congr 1
    ext n
    by_cases hn : n ∈ Finset.Ico X (2*X)
    · simp only [Finset.mem_filter,hn,true_and]
      have hp : ∀ P ∈ Ps, (P.eval (n:ℤ)).toNat = (P.eval (n:ℤ)).natAbs := by
        intro P hP
        have hp' : 0 ≤ P.eval (n:ℤ) := le_trans (by decide)
          (hM n (((le_max_left _ _).trans hX).trans (Finset.mem_Ico.mp hn).1) P hP)
        apply Int.ofNat_inj.mp
        rw [Int.toNat_of_nonneg hp',Int.natAbs_of_nonneg hp']
      constructor
      · intro hp' P hP
        rw [← hp P ((hm P).mp hP)]
        exact hp' P ((hm P).mp hP)
      · intro hp' P hP
        rw [hp P hP]
        exact hp' P ((hm P).mpr hP)
    · simp [Finset.mem_filter,hn]
  rw [he]
  exact hq

/-- A growing integer window, small enough for the rational interpolation error,
and a power-saving bound on the number of windows. -/
theorem short_window_scale (r : ℕ) (hr : 0 < r) (C : ℝ) (hC : 0 ≤ C) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ B : ℕ, ∀ X ≥ B, ∃ H : ℕ,
      0 < H ∧ H ≤ X ∧
      (C / (X:ℝ) * (H:ℝ)^r) * (1 + (r:ℝ)*(H:ℝ)^(r-1)) *
          (H:ℝ)^(r*(r-1)) < 1 ∧
      ((X/H+1:ℕ):ℝ) ≤ 3*(X:ℝ)^(1-α) := by
  let N : ℕ := r+r+r*(r-1)
  have hN : 0 < N := by dsimp [N]; omega
  let α : ℝ := 1/(2*(N:ℝ))
  have hα : 0 < α := by positivity
  have hαlt : α < 1 := by
    dsimp [α]
    apply (div_lt_iff₀ (by positivity)).mpr
    have h : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
    linarith
  have hαN : α*(N:ℝ) = 1/2 := by
    dsimp [α]
    have h : (N:ℝ) ≠ 0 := by positivity
    field_simp
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  obtain ⟨B₁,hB₁⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 2)
  have ht2 : Tendsto (fun X : ℕ => C*(1+(r:ℝ))*(X:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)).const_mul (C*(1+(r:ℝ)))
    simpa using h
  obtain ⟨B₂,hB₂⟩ := eventually_atTop.mp (ht2.eventually_lt_const (show (0:ℝ)<1 by norm_num))
  refine ⟨α,hα,hαlt,max 1 (max B₁ B₂),?_⟩
  intro X hX
  have hX1 : 1 ≤ X := (le_max_left _ _).trans hX
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hX1
  have hx : (0:ℝ) < X := by positivity
  have hXB₁ : B₁ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXB₂ : B₂ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  let H := Nat.floor ((X:ℝ)^α)
  have hpow2 := hB₁ X hXB₁
  have hH2 : 2 ≤ H := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hpow2)
  have hH : 0 < H := by omega
  have hHR1 : (1:ℝ) ≤ H := by exact_mod_cast (show 1≤H by omega)
  have hHR : (0:ℝ) < H := by positivity
  have hHle : (H:ℝ) ≤ (X:ℝ)^α := Nat.floor_le (by positivity)
  have hHfloor : (X:ℝ)^α < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have hHlo : (X:ℝ)^α / 2 ≤ (H:ℝ) := by linarith
  have hHX : H ≤ X := by
    have hh := hHle.trans (Real.rpow_le_rpow_of_exponent_le hx1 hαlt.le)
    rw [Real.rpow_one] at hh
    exact_mod_cast hh
  refine ⟨H,hH,hHX,?_,?_⟩
  · have hfac : 1 + (r:ℝ)*(H:ℝ)^(r-1) ≤ (1+(r:ℝ))*(H:ℝ)^r := by
      have h1 : (1:ℝ) ≤ (H:ℝ)^r := one_le_pow₀ hHR1
      have h2 : (H:ℝ)^(r-1) ≤ (H:ℝ)^r := pow_le_pow_right₀ hHR1 (Nat.sub_le _ _)
      rw [add_mul,one_mul]
      exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hHN : (H:ℝ)^N ≤ (X:ℝ)^(1/2:ℝ) := by
      calc
        _ ≤ ((X:ℝ)^α)^N := pow_le_pow_left₀ (by positivity) hHle _
        _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul hx.le,hαN]
    calc
      _ ≤ (C / (X:ℝ) * (H:ℝ)^r) * ((1+(r:ℝ))*(H:ℝ)^r) *
          (H:ℝ)^(r*(r-1)) := by gcongr
      _ = C*(1+(r:ℝ)) / (X:ℝ) * (H:ℝ)^N := by
        dsimp [N]
        rw [pow_add,pow_add]
        ring
      _ ≤ C*(1+(r:ℝ)) / (X:ℝ) * (X:ℝ)^(1/2:ℝ) := by gcongr
      _ = C*(1+(r:ℝ))*(X:ℝ)^(-(1/2:ℝ)) := by
        have he : (X:ℝ)^(1/2:ℝ)/(X:ℝ) = (X:ℝ)^(-(1/2:ℝ)) := by
          calc
            _ = (X:ℝ)^(1/2:ℝ)/(X:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
            _ = (X:ℝ)^((1/2:ℝ)-1) := (Real.rpow_sub hx _ _).symm
            _ = _ := by congr 1; ring
        rw [div_mul_eq_mul_div, mul_div_assoc, he]
      _ < 1 := hB₂ X hXB₂
  · have hdiv : ((X/H:ℕ):ℝ) ≤ 2*(X:ℝ)^(1-α) := by
      calc
        _ ≤ (X:ℝ)/(H:ℝ) := Nat.cast_div_le
        _ ≤ (X:ℝ)/((X:ℝ)^α/2) := div_le_div_of_nonneg_left hx.le (by positivity) hHlo
        _ = 2*(X:ℝ)^(1-α) := by
          rw [div_div_eq_mul_div,Real.rpow_sub hx,Real.rpow_one]
          ring
    have hone : (1:ℝ) ≤ (X:ℝ)^(1-α) :=
      Real.one_le_rpow hx1 (by linarith)
    rw [Nat.cast_add,Nat.cast_one]
    linarith

/-- From local short-interval occupancy to a full-block power-saving count. -/
theorem fixedExponentCount_from_local (f : ℕ → ℕ) (j r K : ℕ) (hr : 0 < r)
    (C : ℝ) (hC : 0 ≤ C) (B : ℕ)
    (hlocal : ∀ X ≥ B, ∀ H : ℕ, 0 < H → H ≤ X →
      (C/(X:ℝ)*(H:ℝ)^r)*(1+(r:ℝ)*(H:ℝ)^(r-1))*(H:ℝ)^(r*(r-1)) < 1 →
      ∀ a : ℕ, X ≤ a → a ≤ 2*X →
        boundedExponentCount f ((Finset.Ico X (2*X)).filter
          fun n => a ≤ n ∧ n < a+H) j ≤ K) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∃ D : ℝ, 0 ≤ D ∧ ∃ B' : ℕ, ∀ X ≥ B',
       (boundedExponentCount f (Finset.Ico X (2*X)) j:ℝ) ≤ D*(X:ℝ)^σ := by
  obtain ⟨α,hα,hαlt,B₁,hB₁⟩ := short_window_scale r hr C hC
  refine ⟨1-α,by linarith,by linarith,3*(K:ℝ),by positivity,max B B₁,?_⟩
  intro X hX
  obtain ⟨H,hH,hHX,hsmall,hcount⟩ := hB₁ X ((le_max_right _ _).trans hX)
  classical
  let S := (Finset.Ico X (2*X)).filter fun n => ∃ y : ℕ, y^j=f n
  have hS := card_block_cover_le S X H K hH (Finset.filter_subset _ _) (by
    intro a ha ha'
    have he : (S.filter fun n => a ≤ n ∧ n < a+H) =
        (((Finset.Ico X (2*X)).filter fun n => a ≤ n ∧ n < a+H).filter
          fun n => ∃ y : ℕ, y^j=f n) := by
      ext n
      simp [S, and_assoc, and_comm, and_left_comm]
    rw [he]
    exact hlocal X ((le_max_left _ _).trans hX) H hH hHX hsmall a ha ha')
  change (S.card:ℝ) ≤ _
  calc
    _ ≤ ((X/H+1:ℕ):ℝ)*(K:ℝ) := by exact_mod_cast hS
    _ ≤ (3*(X:ℝ)^(1-α))*(K:ℝ) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by ring

theorem finite_count_saving_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℕ)
    (h : ∀ i ∈ S, ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ B : ℕ, ∀ X ≥ B, (f i X:ℝ) ≤ C*(X:ℝ)^σ) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ B : ℕ, ∀ X ≥ B,
      (∑ i ∈ S, (f i X:ℝ)) ≤ C*(X:ℝ)^σ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by norm_num,by norm_num,0,by norm_num,1,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,ha0,ha,C,hC,B,hB⟩ := h i (by simp)
    obtain ⟨b,hb0,hb,D,hD,N,hN⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨max a b,ha0.trans (le_max_left _ _),max_lt ha hb,C+D,by positivity,max 1 (max B N),?_⟩
    intro X hX
    have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (le_max_left 1 (max B N)).trans hX
    have hXB : B ≤ X := (le_max_left B N).trans ((le_max_right _ _).trans hX)
    have hXN : N ≤ X := (le_max_right B N).trans ((le_max_right _ _).trans hX)
    rw [Finset.sum_insert hi,add_mul]
    exact add_le_add
      ((hB X hXB).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left _ _)) hC))
      ((hN X hXN).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_right _ _)) hD))

theorem properPowerCount_split_bound (f : ℕ → ℕ) (S : Finset ℕ) (d : ℕ) :
    properPowerCount f S ≤
      (∑ j ∈ Finset.Icc 2 d, boundedExponentCount f S j) +
        highPowerCount f S (d+1) := by
  classical
  let A := fun j : ℕ => S.filter fun n => ∃ y : ℕ, y^j = f n
  let U := (Finset.Icc 2 d).biUnion A
  let H := S.filter fun n => ∃ p e : ℕ, p.Prime ∧ d+1 ≤ e ∧ p^e = f n
  have hsub : (S.filter fun n => IsPrimePow (f n) ∧ ¬ Nat.Prime (f n)) ⊆ U ∪ H := by
    intro n hn
    obtain ⟨hnS,hp,hnot⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,e,hp,he,heq⟩ := primePower_nonprime_exponent _ hp hnot
    by_cases hd : e ≤ d
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e,Finset.mem_Icc.mpr ⟨he,hd⟩,
        Finset.mem_filter.mpr ⟨hnS,p,heq⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnS,p,e,hp,by omega,heq⟩)
  change (S.filter fun n => IsPrimePow (f n) ∧ ¬ Nat.Prime (f n)).card ≤ _
  calc
    _ ≤ (U ∪ H).card := Finset.card_le_card hsub
    _ ≤ U.card + H.card := Finset.card_union_le _ _
    _ ≤ _ := by
      apply Nat.add_le_add
      · exact Finset.card_biUnion_le
      · rfl

theorem integer_root_eq_rpow (P : Polynomial ℤ) (j n y : ℕ) (hj : 0 < j)
    (hy : (y:ℤ)^j = P.eval (n:ℤ)) :
    ((P.map (Int.castRingHom ℝ)).eval (n:ℝ))^(1/(j:ℝ)) = (y:ℝ) := by
  have hval : (P.map (Int.castRingHom ℝ)).eval (n:ℝ) = (y:ℝ)^j := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    change (↑(P.eval (n:ℤ)):ℝ) = (y:ℝ)^j
    exact_mod_cast hy.symm
  rw [hval, ← Real.rpow_natCast_mul (by positivity : 0 ≤ (y:ℝ))]
  have hh : (j:ℝ)*(1/(j:ℝ)) = 1 := by
    have hne : (j:ℝ) ≠ 0 := by positivity
    field_simp
  rw [hh,Real.rpow_one]

/-- Apply a real polynomial approximation to the exact integer-power graph. -/
theorem polynomial_fixed_power_saving_from_taylor (P : Polynomial ℤ)
    (hp : Irreducible P) (hd : 0 < P.natDegree) (hlead : 0 < P.leadingCoeff)
    (j r : ℕ) (hj : 2 ≤ j) (hr : 0 < r)
    (ht : ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ X ≥ B, ∀ a ≥ X, ∀ H > 0,
      ∃ q : Polynomial ℝ, q.natDegree < r ∧
        ∀ x ∈ Set.Icc a (a+H),
          |((P.map (Int.castRingHom ℝ)).eval x)^(1/(j:ℝ)) - q.eval x| ≤ (A/X)*H^r) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ B : ℕ, ∀ X ≥ B,
      (boundedExponentCount (fun n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)) j:ℝ) ≤ C*(X:ℝ)^σ := by
  obtain ⟨A,B,hA,hB,ht⟩ := ht
  obtain ⟨N,hN⟩ := integer_polynomial_eval_eventually_ge_two P hd hlead
  obtain ⟨M,hM⟩ := exists_nat_ge B
  apply fixedExponentCount_from_local (fun n => (P.eval (n:ℤ)).natAbs) j r
    (max P.natDegree (j*(r-1))) hr A hA.le (max (max 1 M) N)
  intro X hX H hH _ hsmall a ha _
  have hXR : B ≤ (X:ℝ) := hM.trans (by exact_mod_cast
    (le_trans (le_max_right 1 M) ((le_max_left (max 1 M) N).trans hX)))
  have hXpos : 0 < X := (by omega : 0 < 1).trans_le ((le_max_left 1 M).trans ((le_max_left _ _).trans hX))
  obtain ⟨q,hq,hqa⟩ := ht X hXR a (by exact_mod_cast ha) H (by positivity)
  classical
  let S := ((Finset.Ico X (2*X)).filter fun n => a ≤ n ∧ n < a+H).filter
    fun n : ℕ => ∃ y : ℕ, y^j = (P.eval (n:ℤ)).natAbs
  let y := fun n : ℕ => if h : ∃ y : ℕ, y^j = (P.eval (n:ℤ)).natAbs then Classical.choose h else 0
  have hpow : ∀ n ∈ S, (y n:ℤ)^j = P.eval (n:ℤ) := by
    intro n hn
    have he := (Finset.mem_filter.mp hn).2
    have hq := Classical.choose_spec he
    have hnX := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
    have hpos : 0 ≤ P.eval (n:ℤ) :=
      le_trans (by norm_num) (hN n ((le_max_right _ _).trans (hX.trans hnX)))
    have hval : ((y n)^j:ℕ) = (P.eval (n:ℤ)).natAbs := by
      simpa [y,he] using hq
    exact_mod_cast ((congrArg (fun t : ℕ => (t:ℤ)) hval).trans (Int.natAbs_of_nonneg hpos))
  have hinterval : ∀ n ∈ S, a ≤ n ∧ n<a+H :=
    fun n hn => (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
  have happrox : ∀ n ∈ S, |(y n:ℝ)-q.eval (n:ℝ)| ≤ (A/(X:ℝ))*(H:ℝ)^r := by
    intro n hn
    rw [← integer_root_eq_rpow P j n (y n) (by omega) (hpow n hn)]
    obtain ⟨hlo,hhi⟩ := hinterval n hn
    have hmem : (n:ℝ) ∈ Set.Icc (a:ℝ) ((a:ℝ)+(H:ℝ)) := by
      constructor
      · exact_mod_cast hlo
      · exact_mod_cast hhi.le
    exact hqa _ hmem
  exact short_interval_power_card_le P hp hd j r a H hj hr hH S y q hq
    ((A/(X:ℝ))*(H:ℝ)^r) (by positivity) hinterval hpow happrox hsmall

theorem polynomial_fixed_power_saving (P : Polynomial ℤ)
    (hp : Irreducible P) (hlead : 0 < P.leadingCoeff)
    (j : ℕ) (hj : 2 ≤ j) (hjd : j ≤ P.natDegree) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ B : ℕ, ∀ X ≥ B,
      (boundedExponentCount (fun n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)) j:ℝ) ≤ C*(X:ℝ)^σ := by
  let R := P.map (Int.castRingHom ℝ)
  have hRdeg : R.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hRlead : 0 < R.leadingCoeff := by
    change 0 < (P.map (Int.castRingHom ℝ)).leadingCoeff
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
    change (0:ℝ) < (P.leadingCoeff:ℝ)
    exact_mod_cast hlead
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1≤j by omega)
  have hβ : 1/(j:ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    simpa using hj1
  have ht := root_taylor_absolute R (1/(j:ℝ)) hβ (by rw [hRdeg]; omega) hRlead
  apply polynomial_fixed_power_saving_from_taylor P hp (by omega) hlead j (P.natDegree+1) hj (by omega)
  simpa only [hRdeg,R] using ht

/-- The unconditional deletion theorem, for an arbitrary fixed irreducible
positive-leading integer polynomial. Neither monicity nor a uniform height
bound is required. The count is in every sufficiently large integer block. -/
theorem polynomial_properPowerCount_saving (P : Polynomial ℤ)
    (hp : Irreducible P) (hd : 0 < P.natDegree) (hlead : 0 < P.leadingCoeff) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ B : ℕ, ∀ X ≥ B,
      (properPowerCount (fun n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)):ℝ) ≤
        C*(X:ℝ)^(1-κ) := by
  let d := P.natDegree
  let f := fun n : ℕ => (P.eval (n:ℤ)).natAbs
  obtain ⟨s,hs0,hs,C,hC,B,hB⟩ := finite_count_saving_sum (Finset.Icc 2 d)
    (fun j X => boundedExponentCount f (Finset.Ico X (2*X)) j)
    (fun j hj => polynomial_fixed_power_saving P hp hlead j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)
  obtain ⟨κ,hκ,hκ1,D,hD,N,hN⟩ := high_exponent_proper_power_bound P hd hlead
  let t := max s (1-κ)
  have ht1 : t < 1 := max_lt hs (by linarith)
  have ht0 : 0 < t := (sub_pos.mpr hκ1).trans_le (le_max_right _ _)
  refine ⟨1-t,by linarith,by linarith,C+D,by positivity,max 1 (max B N),?_⟩
  intro X hX
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (le_max_left 1 (max B N)).trans hX
  have hXB : B ≤ X := (le_max_left B N).trans ((le_max_right _ _).trans hX)
  have hXN : N ≤ X := (le_max_right B N).trans ((le_max_right _ _).trans hX)
  have hsplit := properPowerCount_split_bound f (Finset.Ico X (2*X)) d
  have hsplitR : (properPowerCount f (Finset.Ico X (2*X)):ℝ) ≤
      (∑ j ∈ Finset.Icc 2 d, (boundedExponentCount f (Finset.Ico X (2*X)) j:ℝ)) +
      (highPowerCount f (Finset.Ico X (2*X)) (d+1):ℝ) := by
    exact_mod_cast hsplit
  have h₁ := hB X hXB
  have h₂ := hN X hXN
  change (highPowerCount f (Finset.Ico X (2*X)) (d+1):ℝ) ≤ D*(X:ℝ)^(1-κ) at h₂
  have hsmall := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_left s (1-κ))) hC
  have hlarge := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (le_max_right s (1-κ))) hD
  have he : 1-(1-t)=t := by ring
  rw [he,add_mul]
  exact hsplitR.trans (add_le_add (h₁.trans hsmall) (h₂.trans hlarge))

theorem polyUFZTF_schinzel_primeCount_lower (h : PolyUFZTF)
    (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps) (ha : Admissible Ps)
    (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, ∀ X ≥ B, (X:ℝ)^(1-η) ≤
      (familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).toNat) (Finset.Ico X (2*X)):ℝ) := by
  apply polyUFZTF_count_of_deletion h _ Ps hf ha η hη
  intro P hp hd hlead
  obtain ⟨κ,hκ,hκ1,C,hC,B,hB⟩ := polynomial_properPowerCount_saving P hp hd hlead
  exact ⟨1-κ,by linarith,by linarith,C,hC,B,hB⟩

theorem polyUFZTF_implies_schinzelH (h : PolyUFZTF) : SchinzelH := by
  intro Ps hf ha B
  obtain ⟨N,hN⟩ := polyUFZTF_schinzel_primeCount_lower h Ps hf ha (1/2) (by norm_num)
  let X := max N (B+1)
  have hX : 0<X := (Nat.succ_pos B).trans_le (le_max_right _ _)
  have hc := hN X (le_max_left _ _)
  have hcard : 0 < familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).toNat) (Finset.Ico X (2*X)) := by
    have hr : (0:ℝ) < (X:ℝ)^(1-(1/2:ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    exact_mod_cast hr.trans_le hc
  classical
  unfold familyPrimeCount at hcard
  obtain ⟨n,hn⟩ := Finset.card_pos.mp hcard
  obtain ⟨hI,hprime⟩ := Finset.mem_filter.mp hn
  exact ⟨n,(Nat.lt_succ_self B).trans_le ((le_max_right _ _).trans (Finset.mem_Ico.mp hI).1),hprime⟩

theorem nonmonic_cubic_ne_rational_power (Q : Polynomial ℚ) (j : ℕ) (hj : 2 ≤ j) :
    nonmonicCubic.map (Int.castRingHom ℚ) - Q^j ≠ 0 :=
  rat_map_sub_pow_ne_zero nonmonicCubic Q nonmonic_cubic_irreducible
    nonmonic_cubic_positive_degree_lead.1 j hj

theorem nonmonic_cubic_primeCount_lower (h : PolyUFZTF) (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, ∀ X ≥ B, (X:ℝ)^(1-η) ≤
      (familyPrimeCount [nonmonicCubic] (fun P n => (P.eval (n:ℤ)).toNat)
        (Finset.Ico X (2*X)):ℝ) :=
  polyUFZTF_schinzel_primeCount_lower h _ nonmonic_cubic_family nonmonic_cubic_admissible η hη

theorem degree_one_low_exponents_empty : Finset.Icc (2:ℕ) 1 = ∅ := by decide

theorem negative_small_value_example :
    ((Polynomial.X - C (2:ℤ)).eval 0 = -2) ∧
      Irreducible (Polynomial.X - C (2:ℤ)) ∧
      0 < (Polynomial.X - C (2:ℤ)).natDegree ∧
      0 < (Polynomial.X - C (2:ℤ)).leadingCoeff := by
  exact ⟨by simp,irreducible_X_sub_C 2,by rw [natDegree_X_sub_C]; decide,by rw [leadingCoeff_X_sub_C]; decide⟩

theorem negative_small_value_deletion :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∃ C' : ℝ, 0 ≤ C' ∧ ∃ B : ℕ, ∀ X ≥ B,
      (properPowerCount (fun n => ((Polynomial.X - C (2:ℤ)).eval (n:ℤ)).natAbs)
         (Finset.Ico X (2*X)):ℝ) ≤ C'*(X:ℝ)^(1-κ) :=
  polynomial_properPowerCount_saving _ negative_small_value_example.2.1
    negative_small_value_example.2.2.1 negative_small_value_example.2.2.2

theorem quadratic_landau_general_deletion :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∃ C' : ℝ, 0 ≤ C' ∧ ∃ B : ℕ, ∀ X ≥ B,
      (properPowerCount (fun n => (((Polynomial.X:Polynomial ℤ)^2+1).eval (n:ℤ)).natAbs)
         (Finset.Ico X (2*X)):ℝ) ≤ C'*(X:ℝ)^(1-κ) := by
  have h := primePolynomialFamily_landau.2 ((Polynomial.X:Polynomial ℤ)^2+1) (by simp)
  exact polynomial_properPowerCount_saving _ h.1 h.2.1 h.2.2

end NextRiemannChallenge
