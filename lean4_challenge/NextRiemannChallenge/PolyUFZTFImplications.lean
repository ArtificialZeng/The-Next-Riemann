module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.SanityCheck
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Log

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge
open Polynomial Finset Filter
open scoped BigOperators Topology

/-- For each root outside a disk of radius δ, the factor norm may increase
by at most 1+1/δ when evaluating at 1 rather than 0. -/
theorem root_norm_product_bound (δ : ℝ) (hδ : 0 < δ) (rs : Multiset ℂ)
    (hr : ∀ z ∈ rs, δ ≤ ‖z‖) :
    ‖(rs.map fun z => (1 : ℂ) - z).prod‖ ≤
      ‖(rs.map fun z => (0 : ℂ) - z).prod‖ * (1+δ⁻¹)^rs.card := by
  induction rs using Multiset.induction_on with
  | empty => simp
  | cons z rs ih =>
    have hz := hr z (by simp)
    have hr' : ∀ w ∈ rs, δ ≤ ‖w‖ := fun w hw => hr w (by simp [hw])
    have hfac : ‖(1:ℂ)-z‖ ≤ ‖(0:ℂ)-z‖ * (1+δ⁻¹) := by
      calc
        _ ≤ ‖(1:ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ := by simp
        _ ≤ _ := by
          rw [zero_sub, norm_neg, mul_add, mul_one]
          have hd : (1:ℝ) ≤ ‖z‖ * δ⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀ hδ, one_mul]
            exact hz
          linarith
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ]
    calc
      _ ≤ (‖(0:ℂ)-z‖ * (1+δ⁻¹)) *
          (‖(rs.map fun z => (0:ℂ)-z).prod‖ * (1+δ⁻¹)^rs.card) := by gcongr; exact ih hr'
      _ = _ := by ring

theorem zero_free_disk_polynomial_ratio (p : Polynomial ℂ) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ z : ℂ, ‖z‖ < δ → p.eval z ≠ 0) :
    ‖p.eval 1‖ ≤ ‖p.eval 0‖ * (1+δ⁻¹)^p.natDegree := by
  have hp : p ≠ 0 := by
    intro hp
    exact h 0 (by simpa using hδ) (by simp [hp])
  have hs : p.Splits := IsAlgClosed.splits p
  have hroots : ∀ z ∈ p.roots, δ ≤ ‖z‖ := by
    intro z hz
    by_contra! hc
    exact h z hc ((Polynomial.mem_roots hp).mp hz)
  have hr := root_norm_product_bound δ hδ p.roots hroots
  rw [hs.eval_eq_prod_roots 1, hs.eval_eq_prod_roots 0, norm_mul, norm_mul]
  calc
    _ ≤ ‖p.leadingCoeff‖ *
      (‖(p.roots.map fun z => (0:ℂ)-z).prod‖ * (1+δ⁻¹)^p.roots.card) := by gcongr
    _ = _ := by rw [← hs.natDegree_eq_card_roots, mul_assoc]

/-- For any cutoff K≥2, distinct primes below K cost at most K positions; each
larger prime consumes at least log K of the logarithm of the integer. -/
theorem primeFactors_card_log_bound (n K : ℕ) (hn : 0 < n) (hK : 2 ≤ K) :
    (n.primeFactors.card : ℝ) ≤ K + Real.log n / Real.log K := by
  classical
  let S := n.primeFactors
  let L := S.filter fun p => K ≤ p
  let U := S.filter fun p => p < K
  have hcard : S.card = L.card + U.card := by
    rw [← Finset.card_union_of_disjoint (s := L) (t := U)]
    · congr 1
      ext p
      by_cases hk : K ≤ p
      · simp [L,U,hk,not_lt_of_ge hk]
      · simp [L,U,hk,lt_of_not_ge hk]
    · apply Finset.disjoint_left.mpr
      simp [L,U]
      omega
  have hU : U.card ≤ K := by
    have hsub : U ⊆ Finset.range K := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range K)
  have hL : K^L.card ≤ n := by
    calc
      K^L.card = ∏ _p ∈ L, K := by simp
      _ ≤ ∏ p ∈ L, p := by
        apply Finset.prod_le_prod
        intro p hp
        exact (Finset.mem_filter.mp hp).2
      _ ≤ ∏ p ∈ S, p := by
        apply Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _)
        intro p hp _
        exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hkpos : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hklog : 0 < Real.log (K:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hlog : (L.card : ℝ) * Real.log K ≤ Real.log n := by
    have h := Real.log_le_log (show 0 < (K:ℝ)^L.card by positivity)
      (show (K:ℝ)^L.card ≤ (n:ℝ) by exact_mod_cast hL)
    rwa [Real.log_pow] at h
  have hL' : (L.card:ℝ) ≤ Real.log n / Real.log K := by
    exact (le_div_iff₀ hklog).mpr hlog
  change (S.card : ℝ) ≤ _
  rw [hcard, Nat.cast_add]
  linarith [(show (U.card:ℝ) ≤ K by exact_mod_cast hU)]

/-- Integer polynomial values on the dyadic windows have polynomial height,
with a uniform logarithmic growth bound. -/
theorem polynomial_eval_log_bound (P : Polynomial ℤ)
    (hdeg : 0 < P.natDegree) (hlead : 0 < P.leadingCoeff) :
    ∃ D : ℝ, 0 < D ∧ ∃ B : ℕ, ∀ X ≥ B, ∀ n ∈ Finset.Ico X (2*X),
      0 < (P.eval (n:ℤ)).natAbs ∧ Real.log (P.eval (n:ℤ)).natAbs ≤ D * Real.log X := by
  let Q := P.map (Int.castRingHom ℝ)
  have hQdeg : Q.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective P
  have hT : Tendsto (fun n : ℕ => Q.eval (n:ℝ) / (n:ℝ)^Q.natDegree) atTop (𝓝 Q.leadingCoeff) :=
    (Q.tendsTo_atTop_div_nhds_leadingCoeff).comp tendsto_natCast_atTop_atTop
  let C : ℝ := |Q.leadingCoeff|+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hCL : Q.leadingCoeff < C := by dsimp [C]; linarith [le_abs_self Q.leadingCoeff]
  obtain ⟨B₁,hB₁⟩ := eventually_atTop.mp (hT.eventually_lt_const hCL)
  obtain ⟨B₂,hB₂⟩ := integer_polynomial_eval_eventually_ge_two P hdeg hlead
  have htlog : Tendsto (fun n:ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨B₃,hB₃⟩ := eventually_atTop.mp
    (htlog.eventually_ge_atTop (Real.log C + (Q.natDegree:ℝ)*Real.log 2))
  refine ⟨(Q.natDegree:ℝ)+1, by positivity, max 2 (max B₁ (max B₂ B₃)), ?_⟩
  intro X hX n hn
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hXB₁ : B₁ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXB₂ : B₂ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hXB₃ : B₃ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hNX := (Finset.mem_Ico.mp hn).1
  have hnX := (Finset.mem_Ico.mp hn).2
  have hnp : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hXp : (0:ℝ) < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hnle : (n:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hnX.le
  have hpos : 2 ≤ P.eval (n:ℤ) := hB₂ n (hXB₂.trans hNX)
  have hnabs : 0 < (P.eval (n:ℤ)).natAbs := by omega
  have hr := hB₁ n (hXB₁.trans hNX)
  have hQval : Q.eval (n:ℝ) = (↑(P.eval (n:ℤ) : ℤ):ℝ) := by
    dsimp [Q]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_natCast]
    rfl
  have hcast : ((P.eval (n:ℤ)).natAbs:ℝ) = (↑(P.eval (n:ℤ) : ℤ):ℝ) := by
    have heq : (↑(P.eval (n:ℤ)).natAbs:ℤ) = P.eval (n:ℤ) := Int.natAbs_of_nonneg (by omega)
    have hh := congrArg (fun z:ℤ => (z:ℝ)) heq
    simpa only [Int.cast_natCast] using hh
  have hbound : ((P.eval (n:ℤ)).natAbs:ℝ) ≤ C * (2*(X:ℝ))^Q.natDegree := by
    rw [hcast, ← hQval]
    calc
      _ ≤ C * (n:ℝ)^Q.natDegree := (div_le_iff₀ (by positivity)).mp hr.le
      _ ≤ _ := by gcongr
  refine ⟨hnabs, ?_⟩
  have hl := Real.log_le_log (show 0 < ((P.eval (n:ℤ)).natAbs:ℝ) by exact_mod_cast hnabs) hbound
  rw [Real.log_mul hC.ne' (by positivity), Real.log_pow, Real.log_mul (by norm_num) hXp.ne'] at hl
  have hconst := hB₃ X hXB₃
  nlinarith

theorem polynomial_primeFactors_sublog (P : Polynomial ℤ)
    (hdeg : 0 < P.natDegree) (hlead : 0 < P.leadingCoeff)
    (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, ∀ X ≥ B, ∀ n ∈ Finset.Ico X (2*X),
      ((P.eval (n:ℤ)).natAbs.primeFactors.card:ℝ) ≤ η * Real.log X := by
  obtain ⟨D,hD,B₁,hB₁⟩ := polynomial_eval_log_bound P hdeg hlead
  have htlog : Tendsto (fun n:ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K₀,hK₀⟩ := eventually_atTop.mp (htlog.eventually_ge_atTop (2*D/η))
  let K := max 2 K₀
  have hK : 2 ≤ K := le_max_left _ _
  have hKlog := hK₀ K (le_max_right _ _)
  have hlogK : 0 < Real.log (K:ℝ) := Real.log_pos (by exact_mod_cast (show 1<K by omega))
  have hsmall : D / Real.log K ≤ η/2 := by
    have hh := (div_le_iff₀ hη).mp hKlog
    apply (div_le_iff₀ hlogK).mpr
    linarith
  obtain ⟨B₂,hB₂⟩ := eventually_atTop.mp (htlog.eventually_ge_atTop (2*(K:ℝ)/η))
  refine ⟨max 2 (max B₁ B₂), ?_⟩
  intro X hX n hn
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hlogX : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
  obtain ⟨hpos,hlog⟩ := hB₁ X ((le_max_left _ _).trans ((le_max_right _ _).trans hX)) n hn
  have hKX := hB₂ X ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hlarge : (K:ℝ) ≤ η/2 * Real.log X := by
    have hh := (div_le_iff₀ hη).mp hKX
    linarith
  calc
    _ ≤ K + Real.log (P.eval (n:ℤ)).natAbs / Real.log K := primeFactors_card_log_bound _ K hpos hK
    _ ≤ K + (D / Real.log K) * Real.log X := by
      rw [div_mul_eq_mul_div]
      gcongr
    _ ≤ η * Real.log X := by
      have hh := mul_le_mul_of_nonneg_right hsmall hlogX
      linarith

noncomputable def primeExponent (Ps : List (Polynomial ℤ)) (n : ℕ) : ℕ :=
  (Ps.map fun P => ((P.eval (n:ℤ)).natAbs.primeFactors.card-1)).sum

theorem primeExponent_sublog (Ps : List (Polynomial ℤ))
    (hp : ∀ P ∈ Ps, 0 < P.natDegree ∧ 0 < P.leadingCoeff)
    (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, ∀ X ≥ B, ∀ n ∈ Finset.Ico X (2*X),
      (primeExponent Ps n:ℝ) ≤ η * Real.log X := by
  induction Ps generalizing η with
  | nil =>
    refine ⟨2, ?_⟩
    intro X hX n hn
    simp [primeExponent]
    exact mul_nonneg hη.le (Real.log_nonneg (by exact_mod_cast (show 1≤X by omega)))
  | cons P Ps ih =>
    obtain ⟨B₁,hB₁⟩ := polynomial_primeFactors_sublog P
      (hp P (by simp)).1 (hp P (by simp)).2 (η/2) (by positivity)
    obtain ⟨B₂,hB₂⟩ := ih (fun Q hQ => hp Q (by simp [hQ])) (η/2) (by positivity)
    refine ⟨max B₁ B₂, ?_⟩
    intro X hX n hn
    have ha := hB₁ X ((le_max_left _ _).trans hX) n hn
    have hb := hB₂ X ((le_max_right _ _).trans hX) n hn
    have he : (primeExponent (P::Ps) n:ℝ) =
      (((P.eval (n:ℤ)).natAbs.primeFactors.card-1:ℕ):ℝ) + (primeExponent Ps n:ℝ) := by
      simp [primeExponent, Nat.cast_add]
    rw [he]
    have hsub : (((P.eval (n:ℤ)).natAbs.primeFactors.card-1:ℕ):ℝ) ≤
        ((P.eval (n:ℤ)).natAbs.primeFactors.card:ℝ) := by exact_mod_cast Nat.sub_le _ _
    linarith

noncomputable def powerCount (Ps : List (Polynomial ℤ)) (X : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico X (2*X)).filter fun (n:ℕ) => ∀ P ∈ Ps, IsPrimePow (P.eval (n:ℤ)).natAbs).card

theorem primeExponent_zero_iff (Ps : List (Polynomial ℤ)) (n : ℕ)
    (hpos : ∀ P ∈ Ps, 2 ≤ P.eval (n:ℤ)) :
    primeExponent Ps n = 0 ↔ ∀ P ∈ Ps, IsPrimePow (P.eval (n:ℤ)).natAbs := by
  constructor
  · intro h P hp
    have hm : ((P.eval (n:ℤ)).natAbs.primeFactors.card-1) ∈
        (Ps.map fun P => ((P.eval (n:ℤ)).natAbs.primeFactors.card-1)) :=
      List.mem_map.mpr ⟨P,hp,rfl⟩
    have he := List.le_sum_of_mem hm
    change (Ps.map fun P => ((P.eval (n:ℤ)).natAbs.primeFactors.card-1)).sum = 0 at h
    have habs : 1 < (P.eval (n:ℤ)).natAbs := by have hh := hpos P hp; omega
    have hc := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr habs)
    exact isPrimePow_iff_card_primeFactors_eq_one.mpr (by omega)
  · intro h
    unfold primeExponent
    have hh : ∀ x ∈ (Ps.map fun P => ((P.eval (n:ℤ)).natAbs.primeFactors.card-1)), x=0 := by
      intro x hx
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hx
      rw [isPrimePow_iff_card_primeFactors_eq_one.mp (h P hP)]
    exact List.sum_eq_zero_iff_forall_eq_nat.mpr hh

noncomputable def partitionPolynomial (Ps : List (Polynomial ℤ)) (N : ℕ) : Polynomial ℂ :=
  ∑ n ∈ Finset.Ico N (2*N), Polynomial.X ^ primeExponent Ps n

theorem partitionPolynomial_eval (Ps : List (Polynomial ℤ)) (N : ℕ) (z : ℂ) :
    (partitionPolynomial Ps N).eval z = ∑ n ∈ Finset.Ico N (2*N), z ^ primeExponent Ps n := by
  simp [partitionPolynomial, Polynomial.eval_finsetSum]

theorem partitionPolynomial_eval_one (Ps : List (Polynomial ℤ)) (N : ℕ) :
    (partitionPolynomial Ps N).eval 1 = (N:ℂ) := by
  have h : 2*N-N=N := by omega
  simp [partitionPolynomial_eval, Nat.card_Ico, h]

theorem partitionPolynomial_eval_zero (Ps : List (Polynomial ℤ)) (N : ℕ)
    (hpos : ∀ n ∈ Finset.Ico N (2*N), ∀ P ∈ Ps, 2 ≤ P.eval (n:ℤ)) :
    (partitionPolynomial Ps N).eval 0 = (powerCount Ps N:ℂ) := by
  classical
  rw [partitionPolynomial_eval, powerCount]
  symm
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hi := primeExponent_zero_iff Ps n (hpos n hn)
  by_cases h : primeExponent Ps n = 0
  · have hh := hi.mp h
    rw [ite_eq_left hh, h]
    simp
  · have hh := fun h' => h (hi.mpr h')
    rw [ite_eq_right hh, zero_pow h]

theorem polyUFZTF_powerCount_lower (h : PolyUFZTF)
    (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps)
    (hna : Ps.Pairwise (fun P Q => ¬ Associated P Q)) (ha : Admissible Ps)
    (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, 3 ≤ B ∧ ∀ X ≥ B, ((X:ℝ) ^ (1-η)) ≤ (powerCount Ps X:ℝ) := by
  obtain ⟨δ,hδ,B₁,hB₁,hUF⟩ := h Ps hf hna ha
  obtain ⟨B₂,hB₂⟩ := primePolynomialFamily_eval_eventually_ge_two Ps hf
  let C : ℝ := 1+δ⁻¹
  have hC : 1 < C := by dsimp [C]; linarith [inv_pos.mpr hδ]
  have hCp : 0 < C := by linarith
  have hlogC : 0 < Real.log C := Real.log_pos hC
  obtain ⟨B₃,hB₃⟩ := primeExponent_sublog Ps (fun P hP => (hf.2 P hP).2)
    (η/Real.log C) (by positivity)
  refine ⟨max B₁ (max B₂ B₃), hB₁.trans (le_max_left _ _), ?_⟩
  intro X hX
  have hXB₁ : B₁ ≤ X := (le_max_left _ _).trans hX
  have hXB₂ : B₂ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXB₃ : B₃ ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hXp : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hlogX : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
  have hXC : (X:ℂ) ≠ 0 := by exact_mod_cast (show X≠0 by omega)
  have hpos : ∀ n ∈ Finset.Ico X (2*X), ∀ P ∈ Ps, 2 ≤ P.eval (n:ℤ) :=
    fun n hn => hB₂ n (hXB₂.trans (Finset.mem_Ico.mp hn).1)
  let p := partitionPolynomial Ps X
  have hp : ∀ z:ℂ, ‖z‖ < δ → p.eval z ≠ 0 := by
    intro z hz hz0
    have hu := hUF X hXB₁ hpos z ⟨0, by norm_num, by simpa using hz⟩
    apply hu
    change (partitionPolynomial Ps X).eval z = 0 at hz0
    rw [partitionPolynomial_eval] at hz0
    change (∑ n ∈ Finset.Ico X (2*X), z ^ primeExponent Ps n) / (X:ℂ) = 0
    rw [hz0,zero_div]
  have hratio := zero_free_disk_polynomial_ratio p δ hδ hp
  change ‖(partitionPolynomial Ps X).eval 1‖ ≤
    ‖(partitionPolynomial Ps X).eval 0‖ * C^p.natDegree at hratio
  rw [partitionPolynomial_eval_one, partitionPolynomial_eval_zero Ps X hpos] at hratio
  simp only [Complex.norm_natCast] at hratio
  have hdNat : p.natDegree ≤ Nat.floor ((η/Real.log C)*Real.log X) := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro n hn
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one]
    exact (Nat.le_floor_iff (by positivity)).mpr (hB₃ X hXB₃ n hn)
  have hd : (p.natDegree:ℝ) ≤ (η/Real.log C)*Real.log X :=
    (Nat.le_floor_iff (by positivity)).mp hdNat
  have hpow : C^p.natDegree ≤ (X:ℝ)^η := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hCp, Real.rpow_def_of_pos hXp]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ Real.log C * ((η/Real.log C)*Real.log X) := mul_le_mul_of_nonneg_left hd hlogC.le
      _ = _ := by field_simp
  have hmul : (X:ℝ) ≤ (powerCount Ps X:ℝ) * (X:ℝ)^η :=
    hratio.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  rw [Real.rpow_sub hXp, Real.rpow_one]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hXp _)).mpr (by simpa [mul_comm] using hmul)



noncomputable def properPowerCount (f : ℕ → ℕ) (S : Finset ℕ) : ℕ := by
  classical
  exact (S.filter (fun x => IsPrimePow (f x) ∧ ¬ Nat.Prime (f x))).card

theorem primePower_nonprime_exponent (z : ℕ) (hp : IsPrimePow z)
    (hn : ¬ Nat.Prime z) :
    ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ p ^ e = z := by
  obtain ⟨p,e,hp,he,hv⟩ := (isPrimePow_nat_iff z).mp hp
  refine ⟨p,e,hp,?_,hv⟩
  by_contra hbad
  have he1 : e = 1 := by omega
  rw [he1,pow_one] at hv
  exact hn (hv ▸ hp)

theorem properPowerCount_le (f : ℕ → ℕ) (S : Finset ℕ) (L E e0 : ℕ)
    (hLE : E ≤ L * e0)
    (hi : Set.InjOn f ↑S)
    (hb : ∀ x ∈ S, f x < 2^E)
    (he0 : ∀ x ∈ S, IsPrimePow (f x) → ¬ Nat.Prime (f x) →
      ∃ p e : ℕ, p.Prime ∧ e0 ≤ e ∧ p^e = f x) :
    properPowerCount f S ≤ 2^L * E := by
  classical
  let bad := S.filter (fun x => IsPrimePow (f x) ∧ ¬ Nat.Prime (f x))
  let target := (Finset.range (2^L)).product (Finset.range E)
  have hex (x : bad) : ∃ p e : ℕ, p.Prime ∧ e0 ≤ e ∧ p^e = f x := by
    have hx := Finset.mem_filter.mp x.property
    exact he0 x hx.1 hx.2.1 hx.2.2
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
  simpa [properPowerCount, bad, target] using hcard

theorem properPowerCount_linear_bound (f : ℕ → ℕ) (S : Finset ℕ) (L E : ℕ)
    (hLE : E ≤ L * 2) (hi : Set.InjOn f ↑S)
    (hb : ∀ x ∈ S, f x < 2^E) :
    properPowerCount f S ≤ 2^L * E :=
  properPowerCount_le f S L E 2 hLE hi hb (fun x _ hp hn =>
    primePower_nonprime_exponent (f x) hp hn)

theorem square_add_one_ne_square (n p : ℕ) (hn : 1 ≤ n) : n^2 + 1 ≠ p^2 := by
  intro he
  have hlt : n < p := by
    apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    omega
  have h := Nat.pow_le_pow_left (Nat.succ_le_of_lt hlt) 2
  nlinarith only [h,he,hn]

theorem square_add_one_proper_exponent (n : ℕ) (hn : 1 ≤ n)
    (hp : IsPrimePow (n^2+1)) (hnp : ¬ Nat.Prime (n^2+1)) :
    ∃ p e : ℕ, p.Prime ∧ 3 ≤ e ∧ p^e = n^2+1 := by
  obtain ⟨p,e,hp,he,hval⟩ := primePower_nonprime_exponent _ hp hnp
  refine ⟨p,e,hp,?_,hval⟩
  by_contra h
  have he2 : e = 2 := by omega
  rw [he2] at hval
  exact square_add_one_ne_square n p hn hval.symm

theorem square_add_one_injective : Function.Injective (fun n : ℕ => n^2+1) := by
  intro x y h
  change x^2+1 = y^2+1 at h
  have he : x^2 = y^2 := by omega
  exact (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp he

/-- For X=2^(12m) and X≤n<2X, each proper power n²+1 has exponent≥3.
    Its base is <2^(8m+1) and its exponent is <24m+2. -/
theorem square_add_one_bad_bound (m : ℕ) :
    properPowerCount (fun n => n^2+1) (Finset.Ico (2^(12*m)) (2*2^(12*m)))
      ≤ 2^(8*m+1) * (24*m+2) := by
  apply properPowerCount_le _ _ _ _ 3 (by omega)
  · exact square_add_one_injective.injOn
  · intro n hn
    have hlo : 2^(12*m) ≤ n := (Finset.mem_Ico.mp hn).1
    have hhi : n < 2*2^(12*m) := (Finset.mem_Ico.mp hn).2
    have hx : 2^(12*m) > 0 := Nat.pow_pos (by decide)
    have hpow : 2 * 2^(12*m) = 2^(12*m+1) := by rw [pow_succ,mul_comm]
    rw [show 24*m+2 = (12*m+1)*2 by omega, pow_mul, ← hpow]
    have hn1 : n+1 ≤ 2*2^(12*m) := Nat.succ_le_of_lt hhi
    have hp := Nat.pow_le_pow_left hn1 2
    nlinarith only [hp,hlo,hx]
  · intro n hn hp hnp
    have hlo : 2^(12*m) ≤ n := (Finset.mem_Ico.mp hn).1
    have hx : 2^(12*m) > 0 := Nat.pow_pos (by decide)
    exact square_add_one_proper_exponent n (by omega) hp hnp

theorem linear_bad_bound (m : ℕ) (f : ℕ → ℕ)
    (hinj : Set.InjOn f ↑(Finset.Ico (2^(12*m)) (2*2^(12*m))))
    (hb : ∀ n ∈ Finset.Ico (2^(12*m)) (2*2^(12*m)), f n < 2^(13*m+1)) :
    properPowerCount f (Finset.Ico (2^(12*m)) (2*2^(12*m))) ≤
      2^(7*m+1)*(13*m+1) := by
  apply properPowerCount_linear_bound _ _ _ _ (by omega) hinj hb

theorem twice_linear_lt_two_pow (m : ℕ) (hm : 16 ≤ m) :
    2*(24*m+2) < 2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases h : 16 ≤ m
      · have hh := ih h
        rw [pow_succ]
        omega
      · have h15 : m = 15 := by omega
        subst m
        decide

theorem quadratic_bad_bound_lt_lower (m : ℕ) (hm : 16 ≤ m) :
    2^(8*m+1)*(24*m+2) < 2^(9*m) := by
  rw [pow_succ, show 9*m = 8*m + m by omega, pow_add, mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (twice_linear_lt_two_pow m hm) (Nat.pow_pos (by decide))

theorem linear_family_bad_bound_lt_lower (m : ℕ) (hm : 16 ≤ m) (r : ℕ) (hr : r ≤ 2^m) :
    r * (2^(7*m+1)*(13*m+1)) < 2^(9*m) := by
  calc
    _ ≤ 2^m*(2^(7*m+1)*(13*m+1)) := Nat.mul_le_mul_right _ hr
    _ = 2^(8*m+1)*(13*m+1) := by rw [← mul_assoc, ← pow_add]; congr 2; omega
    _ ≤ 2^(8*m+1)*(24*m+2) := Nat.mul_le_mul_left _ (by omega)
    _ < _ := quadratic_bad_bound_lt_lower m hm

noncomputable def familyPowerCount {α : Type*} (fs : List α) (f : α → ℕ → ℕ)
    (S : Finset ℕ) : ℕ := by
  classical
  exact (S.filter (fun n => ∀ t ∈ fs, IsPrimePow (f t n))).card

noncomputable def familyPrimeCount {α : Type*} (fs : List α) (f : α → ℕ → ℕ)
    (S : Finset ℕ) : ℕ := by
  classical
  exact (S.filter (fun n => ∀ t ∈ fs, Nat.Prime (f t n))).card

theorem familyBadCount_le {α : Type*} (fs : List α) (f : α → ℕ → ℕ)
    (S : Finset ℕ) (B : ℕ) (hB : ∀ t ∈ fs, properPowerCount (f t) S ≤ B) :
    ((S.filter (fun n => ∃ t ∈ fs, IsPrimePow (f t n) ∧ ¬ Nat.Prime (f t n))).card) ≤
      fs.length * B := by
  classical
  induction fs with
  | nil => simp
  | cons a fs ih =>
      have ha : properPowerCount (f a) S ≤ B := hB _ (by simp)
      have ht := ih (fun t ht => hB t (by simp [ht]))
      have hsplit : (S.filter (fun n => ∃ t ∈ a::fs, IsPrimePow (f t n) ∧ ¬ Nat.Prime (f t n))) =
          (S.filter (fun n => IsPrimePow (f a n) ∧ ¬ Nat.Prime (f a n))) ∪
          (S.filter (fun n => ∃ t ∈ fs, IsPrimePow (f t n) ∧ ¬ Nat.Prime (f t n))) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_union, List.mem_cons]
        constructor
        · rintro ⟨hS,t,ht,hpow⟩
          rcases ht with rfl | ht
          · exact Or.inl ⟨hS,hpow⟩
          · exact Or.inr ⟨hS,t,ht,hpow⟩
        · rintro (⟨hS,hpow⟩ | ⟨hS,t,ht,hpow⟩)
          · exact ⟨hS,a,Or.inl rfl,hpow⟩
          · exact ⟨hS,t,Or.inr ht,hpow⟩
      rw [hsplit]
      simp only [List.length_cons, Nat.succ_mul]
      exact (Finset.card_union_le _ _).trans (by
        exact Nat.add_le_add ha ht |> fun H => by simpa [properPowerCount,Nat.add_comm] using H)

theorem familyCount_transfer {α : Type*} (fs : List α) (f : α → ℕ → ℕ)
    (S : Finset ℕ) (B : ℕ) (hB : ∀ t ∈ fs, properPowerCount (f t) S ≤ B) :
    familyPowerCount fs f S ≤ familyPrimeCount fs f S + fs.length * B := by
  classical
  let pow := S.filter (fun n => ∀ t ∈ fs, IsPrimePow (f t n))
  let prime := S.filter (fun n => ∀ t ∈ fs, Nat.Prime (f t n))
  let bad := S.filter (fun n => ∃ t ∈ fs, IsPrimePow (f t n) ∧ ¬ Nat.Prime (f t n))
  have hsub : pow ⊆ prime ∪ bad := by
    intro n hn
    obtain ⟨hS,hpow⟩ := Finset.mem_filter.mp hn
    by_cases hprime : ∀ t ∈ fs, Nat.Prime (f t n)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS,hprime⟩)
    · obtain ⟨t,ht⟩ := not_forall.mp hprime
      have hp : t ∈ fs ∧ ¬ Nat.Prime (f t n) := not_imp.mp ht
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS,t,hp.1,hpow t hp.1,hp.2⟩)
  change pow.card ≤ prime.card + fs.length * B
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (familyBadCount_le fs f S B hB) _))

theorem familyPrimeExists_of_count {α : Type*} (fs : List α) (f : α → ℕ → ℕ)
    (S : Finset ℕ) (B : ℕ) (hB : ∀ t ∈ fs, properPowerCount (f t) S ≤ B)
    (hlarge : fs.length * B < familyPowerCount fs f S) :
    ∃ n ∈ S, ∀ t ∈ fs, Nat.Prime (f t n) := by
  have h := familyCount_transfer fs f S B hB
  have hpos : 0 < familyPrimeCount fs f S := by omega
  classical
  unfold familyPrimeCount at hpos
  obtain ⟨n,hn⟩ := Finset.card_pos.mp hpos
  exact ⟨n,(Finset.mem_filter.mp hn).1,(Finset.mem_filter.mp hn).2⟩



open Polynomial

theorem positive_associated_eq (P Q : Polynomial ℤ) (hp : 0 < P.leadingCoeff)
    (hq : 0 < Q.leadingCoeff) (h : Associated P Q) : P = Q := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨c,hc,hcEq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hcEq] at hu
  obtain hc1 | hcNeg := Int.isUnit_eq_one_or hc
  · simpa [hc1] using hu
  · have he : -P = Q := by simpa [hcNeg] using hu
    have hlead := congrArg Polynomial.leadingCoeff he
    rw [Polynomial.leadingCoeff_neg] at hlead
    linarith only [hp,hq,hlead]

theorem prime_family_dedup (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps)
    (ha : Admissible Ps) :
    ∃ Qs : List (Polynomial ℤ), PrimePolynomialFamily Qs ∧
      Qs.Pairwise (fun P Q => ¬ Associated P Q) ∧ Admissible Qs ∧
      (∀ P : Polynomial ℤ, P ∈ Qs ↔ P ∈ Ps) := by
  classical
  let Qs := Ps.toFinset.toList
  have hm (P : Polynomial ℤ) : P ∈ Qs ↔ P ∈ Ps := by simp [Qs]
  refine ⟨Qs,⟨?_,fun P hP => hf.2 P ((hm P).mp hP)⟩,?_,?_,hm⟩
  · intro he
    apply hf.1
    have hp : ∀ P : Polynomial ℤ, P ∉ Ps := by
      intro P hP
      have h := (hm P).mpr hP
      simp [he] at h
    cases Ps with
    | nil => rfl
    | cons P Ps => exact False.elim (hp P (by simp))
  · have hnd : Qs.Nodup := Finset.nodup_toList _
    exact hnd.imp_of_mem (fun hP hQ hne hassoc =>
      hne (positive_associated_eq _ _ (hf.2 _ ((hm _).mp hP)).2.2
        (hf.2 _ ((hm _).mp hQ)).2.2 hassoc))
  · intro p hp
    obtain ⟨n,hn⟩ := ha p hp
    exact ⟨n,fun P hP => hn P ((hm P).mp hP)⟩

theorem affine_eval_formula (P : Polynomial ℤ) (hd : P.natDegree = 1) (n : ℤ) :
    P.eval n = P.coeff 1 * n + P.coeff 0 := by
  calc
    P.eval n = (C (P.coeff 1) * X + C (P.coeff 0)).eval n :=
      congrArg (fun Q : Polynomial ℤ => Q.eval n) (eq_X_add_C_of_natDegree_le_one hd.le)
    _ = _ := by simp

theorem affine_eval_natAbs_bound (P : Polynomial ℤ) (hd : P.natDegree = 1) (m : ℕ)
    (hcoeff : (P.coeff 1).natAbs + (P.coeff 0).natAbs ≤ 2^m)
    (n : ℕ) (hn : n ∈ Finset.Ico (2^(12*m)) (2*2^(12*m))) :
    (P.eval (n:ℤ)).natAbs < 2^(13*m+1) := by
  have hlo := (Finset.mem_Ico.mp hn).1
  have hhi := (Finset.mem_Ico.mp hn).2
  have hn1 : 1 ≤ n := le_trans (Nat.pow_pos (by decide)) hlo
  calc
    _ = _ := congrArg Int.natAbs (affine_eval_formula P hd (n:ℤ))
    _ ≤ (P.coeff 1 * (n:ℤ)).natAbs + (P.coeff 0).natAbs := Int.natAbs_add_le _ _
    _ = (P.coeff 1).natAbs*n + (P.coeff 0).natAbs := by simp [Int.natAbs_mul]
    _ ≤ ((P.coeff 1).natAbs+(P.coeff 0).natAbs)*n := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (P.coeff 0).natAbs hn1) _
    _ ≤ 2^m*n := Nat.mul_le_mul_right n hcoeff
    _ < 2^m*(2*2^(12*m)) := Nat.mul_lt_mul_of_pos_left hhi (Nat.pow_pos (by decide))
    _ = _ := by rw [mul_left_comm (2^m) 2,← pow_add,mul_comm,← pow_succ]; congr 1; omega

theorem affine_eval_natAbs_injOn (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hp : 0 < P.leadingCoeff) (S : Finset ℕ)
    (hpos : ∀ n ∈ S, 0 ≤ P.eval (n:ℤ)) :
    Set.InjOn (fun n : ℕ => (P.eval (n:ℤ)).natAbs) ↑S := by
  intro n hn t ht h
  have hn' : 0 ≤ P.eval (n:ℤ) := hpos n hn
  have ht' : 0 ≤ P.eval (t:ℤ) := hpos t ht
  have he := congrArg (fun z : ℕ => (z:ℤ)) h
  change ((P.eval (n:ℤ)).natAbs:ℤ) = ((P.eval (t:ℤ)).natAbs:ℤ) at he
  rw [Int.natAbs_of_nonneg hn',Int.natAbs_of_nonneg ht',
    affine_eval_formula P hd,affine_eval_formula P hd] at he
  have hc : 0 < P.coeff 1 := by simpa [Polynomial.leadingCoeff,hd] using hp
  have hnt : (n:ℤ) = (t:ℤ) := mul_left_cancel₀ (ne_of_gt hc) (add_right_cancel he)
  exact_mod_cast hnt

theorem finite_coeff_bound (Ps : List (Polynomial ℤ)) :
    ∃ C : ℕ, ∀ P ∈ Ps, (P.coeff 1).natAbs + (P.coeff 0).natAbs ≤ C := by
  induction Ps with
  | nil => exact ⟨0, by simp⟩
  | cons P Ps ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨max ((P.coeff 1).natAbs + (P.coeff 0).natAbs) C, ?_⟩
    intro Q hQ
    rcases List.mem_cons.mp hQ with rfl | hQ
    · exact le_max_left _ _
    · exact (hC Q hQ).trans (le_max_right _ _)

theorem dyadic_rpow_three_quarters (m : ℕ) :
    ((2^(12*m) : ℕ) : ℝ) ^ (1 - (1/4:ℝ)) = (2^(9*m) : ℕ) := by
  push_cast
  rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ))]
  have he : ((12*m:ℕ):ℝ) * (1-(1/4:ℝ)) = ((9*m:ℕ):ℝ) := by push_cast; ring
  rw [he,Real.rpow_natCast]

/-- Generic transfer from the exact 3/4 exponent lower count; no zero-free theorem itself assumed here. -/
theorem dyadic_lower_three_quarters (g : ℕ → ℕ) (B : ℕ)
    (hl : ∀ X ≥ B, ((X:ℝ) ^ (1-(1/4:ℝ))) ≤ (g X:ℝ))
    (m : ℕ) (hm : B ≤ 2^(12*m)) : 2^(9*m) ≤ g (2^(12*m)) := by
  have h := hl (2^(12*m)) hm
  rw [dyadic_rpow_three_quarters] at h
  exact_mod_cast h

theorem affine_family_primes_of_count (Ps : List (Polynomial ℤ))
    (hf : PrimePolynomialFamily Ps) (hd : ∀ P ∈ Ps, P.natDegree = 1)
    (B₀ : ℕ) (hLower : ∀ X ≥ B₀,
      ((X:ℝ)^(1-(1/4:ℝ))) ≤
        (familyPowerCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)) : ℝ)) :
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∀ P ∈ Ps, Nat.Prime (P.eval (n:ℤ)).toNat := by
  obtain ⟨N,hN⟩ := primePolynomialFamily_eval_eventually_ge_two Ps hf
  obtain ⟨C,hC⟩ := finite_coeff_bound Ps
  intro B
  let m := max 16 (B+1+N+C+Ps.length+B₀)
  have hm16 : 16 ≤ m := le_max_left _ _
  have hmL : B+1+N+C+Ps.length+B₀ ≤ m := le_max_right _ _
  have hmPow : m < 2^m := Nat.lt_two_pow_self
  have hsmallPow : 2^m ≤ 2^(12*m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hNpow : N ≤ 2^(12*m) := by omega
  have hCpow : C ≤ 2^m := by omega
  have hPslength : Ps.length ≤ 2^m := by omega
  have hB0pow : B₀ ≤ 2^(12*m) := by omega
  let g := fun X : ℕ => familyPowerCount Ps
      (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X))
  have hlarge := dyadic_lower_three_quarters g B₀ hLower m hB0pow
  have hb : ∀ P ∈ Ps, properPowerCount (fun n : ℕ => (P.eval (n:ℤ)).natAbs)
        (Finset.Ico (2^(12*m)) (2*2^(12*m))) ≤ 2^(7*m+1)*(13*m+1) := by
    intro P hP
    apply linear_bad_bound m
    · apply affine_eval_natAbs_injOn P (hd P hP) (hf.2 P hP).2.2
      intro n hn
      exact le_trans (by decide) (hN n (hNpow.trans (Finset.mem_Ico.mp hn).1) P hP)
    · exact affine_eval_natAbs_bound P (hd P hP) m ((hC P hP).trans hCpow)
  have hlt := (linear_family_bad_bound_lt_lower m hm16 Ps.length hPslength).trans_le hlarge
  obtain ⟨n,hn,hprime⟩ := familyPrimeExists_of_count Ps
    (fun P n => (P.eval (n:ℤ)).natAbs)
    (Finset.Ico (2^(12*m)) (2*2^(12*m))) (2^(7*m+1)*(13*m+1)) hb hlt
  have hnL := (Finset.mem_Ico.mp hn).1
  refine ⟨n,by omega,?_⟩
  intro P hP
  have hpos : 0 ≤ P.eval (n:ℤ) := le_trans (by decide)
    (hN n (hNpow.trans hnL) P hP)
  have he : (P.eval (n:ℤ)).toNat = (P.eval (n:ℤ)).natAbs := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg hpos,Int.natAbs_of_nonneg hpos]
  rw [he]
  exact hprime P hP

theorem landau_primes_of_count (B₀ : ℕ) (hLower : ∀ X ≥ B₀,
    ((X:ℝ)^(1-(1/4:ℝ))) ≤
      (familyPowerCount [()] (fun _ n => n^2+1) (Finset.Ico X (2*X)) : ℝ)) :
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧ Nat.Prime (n^2+1) := by
  intro B
  let m := max 16 (B+1+B₀)
  have hm16 : 16 ≤ m := le_max_left _ _
  have hmL : B+1+B₀ ≤ m := le_max_right _ _
  have hmPow : m < 2^m := Nat.lt_two_pow_self
  have hsmallPow : 2^m ≤ 2^(12*m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hB0pow : B₀ ≤ 2^(12*m) := by omega
  let g := fun X : ℕ => familyPowerCount [()] (fun _ n => n^2+1) (Finset.Ico X (2*X))
  have hlarge := dyadic_lower_three_quarters g B₀ hLower m hB0pow
  have hb : ∀ t ∈ ([()] : List Unit),
      properPowerCount (fun n => n^2+1) (Finset.Ico (2^(12*m)) (2*2^(12*m))) ≤
        2^(8*m+1)*(24*m+2) := fun _ _ => square_add_one_bad_bound m
  have hlt : ([()] : List Unit).length * (2^(8*m+1)*(24*m+2)) <
      g (2^(12*m)) := by simpa using (quadratic_bad_bound_lt_lower m hm16).trans_le hlarge
  obtain ⟨n,hn,hprime⟩ := familyPrimeExists_of_count [()] (fun _ n => n^2+1)
    (Finset.Ico (2^(12*m)) (2*2^(12*m))) _ hb hlt
  have hnL := (Finset.mem_Ico.mp hn).1
  exact ⟨n,by omega,hprime () (by simp)⟩


end NextRiemannChallenge

namespace NextRiemannChallenge
open Polynomial

/-- Conditional Dickson conclusion for every admissible irreducible positive-leading
    affine family, including repeated entries in the frozen spec. -/
theorem polyUFZTF_implies_dickson (h : PolyUFZTF)
    (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps)
    (ha : Admissible Ps) (hd : ∀ P ∈ Ps, P.natDegree = 1) :
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∀ P ∈ Ps, Nat.Prime (P.eval (n:ℤ)).toNat := by
  obtain ⟨Qs,hQf,hQpair,hQa,hm⟩ := prime_family_dedup Ps hf ha
  obtain ⟨B₀,_,hLower⟩ := polyUFZTF_powerCount_lower h Qs hQf hQpair hQa (1/4) (by norm_num)
  have hdQ : ∀ P ∈ Qs, P.natDegree = 1 := fun P hP => hd P ((hm P).mp hP)
  intro B
  obtain ⟨n,hn,hprime⟩ := affine_family_primes_of_count Qs hQf hdQ B₀
    (fun N hN => by simpa only [powerCount,familyPowerCount] using hLower N hN) B
  exact ⟨n,hn,fun P hP => hprime P ((hm P).mpr hP)⟩

theorem polyUFZTF_implies_twin_primes (h : PolyUFZTF) :
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧ n.Prime ∧ (n+2).Prime := by
  intro B
  have hdeg : ∀ P ∈ ([X, X + C 2] : List (Polynomial ℤ)), P.natDegree = 1 := by
    intro P hP
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hP
    rcases hP with rfl | rfl
    · exact natDegree_X
    · exact natDegree_X_add_C _
  obtain ⟨n,hn,hP⟩ := polyUFZTF_implies_dickson h _
    primePolynomialFamily_twin admissible_twin_primes hdeg B
  refine ⟨n,hn,?_,?_⟩
  · simpa using hP X (by simp)
  · have hp := hP (X + C 2) (by simp)
    change Nat.Prime ((X + C 2 : Polynomial ℤ).eval (n : ℤ)).toNat at hp
    rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C] at hp
    convert hp using 1
    omega

theorem landau_count_identification (N : ℕ) :
    powerCount [((X:Polynomial ℤ)^2+1)] N =
      familyPowerCount [()] (fun _ n => n^2+1) (Finset.Ico N (2*N)) := by
  classical
  unfold powerCount familyPowerCount
  congr 1
  ext n
  have he : (((X:Polynomial ℤ)^2+1).eval (n:ℤ)).natAbs = n^2+1 := by
    have hh : ((X:Polynomial ℤ)^2+1).eval (n:ℤ) = ((n^2+1:ℕ):ℤ) := by
      push_cast
      simp
    rw [hh,Int.natAbs_natCast]
  simp only [Finset.mem_filter,List.mem_singleton,forall_eq,he]
  simp

theorem polyUFZTF_implies_landau_n2_plus_1 (h : PolyUFZTF) :
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧ (n^2+1).Prime := by
  obtain ⟨B₀,_,hLower⟩ := polyUFZTF_powerCount_lower h [X^2+1] primePolynomialFamily_landau
    (by simp) admissible_landau (1/4) (by norm_num)
  exact landau_primes_of_count B₀
    (fun N hN => by simpa only [landau_count_identification] using hLower N hN)

end NextRiemannChallenge

namespace NextRiemannChallenge
set_option maxRecDepth 4096 in
/-- Exact finite mutation test for the external attempted bound on primes
representable by x²+y² with x>y≥2. This is not a counterexample to Landau. -/
theorem external_landau_count_countermodel :
    ∃ S : Finset ℕ, S.card = 16 ∧
      ∀ p ∈ S, p.Prime ∧ p ≤ 200 ∧ ∃ x y : ℕ, 2 ≤ y ∧ y < x ∧ p = x^2+y^2 := by
  refine ⟨{13,29,41,61,53,73,89,113,97,109,149,181,137,157,193,173}, by decide, ?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨by decide, by decide, ?_⟩
  · exact ⟨3,2,by decide,by decide,by decide⟩
  · exact ⟨5,2,by decide,by decide,by decide⟩
  · exact ⟨5,4,by decide,by decide,by decide⟩
  · exact ⟨6,5,by decide,by decide,by decide⟩
  · exact ⟨7,2,by decide,by decide,by decide⟩
  · exact ⟨8,3,by decide,by decide,by decide⟩
  · exact ⟨8,5,by decide,by decide,by decide⟩
  · exact ⟨8,7,by decide,by decide,by decide⟩
  · exact ⟨9,4,by decide,by decide,by decide⟩
  · exact ⟨10,3,by decide,by decide,by decide⟩
  · exact ⟨10,7,by decide,by decide,by decide⟩
  · exact ⟨10,9,by decide,by decide,by decide⟩
  · exact ⟨11,4,by decide,by decide,by decide⟩
  · exact ⟨11,6,by decide,by decide,by decide⟩
  · exact ⟨12,7,by decide,by decide,by decide⟩
  · exact ⟨13,2,by decide,by decide,by decide⟩

theorem external_landau_count_exceeds_square_root : (200:ℕ) < 16^2 := by decide

end NextRiemannChallenge

namespace NextRiemannChallenge
open Polynomial Finset Filter
open scoped BigOperators Topology
open Polynomial Finset Filter
open scoped BigOperators Topology

/-- A fixed power-saving deletion estimate preserves every exponent 1−η
of a family of counts that satisfies these exponents before deletion. -/
theorem powerSaving_count_transfer (g p : ℕ → ℕ) (C σ : ℝ)
    (_hC : 0 ≤ C) (hσ : σ < 1)
    (hg : ∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ X ≥ B, (X:ℝ)^(1-η) ≤ (g X:ℝ))
    (hb : ∃ B : ℕ, ∀ X ≥ B, (g X:ℝ) ≤ (p X:ℝ) + C*(X:ℝ)^σ)
    (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, ∀ X ≥ B, (X:ℝ)^(1-η) ≤ (p X:ℝ) := by
  let β := min (η/2) ((1-σ)/2)
  have hβ : 0 < β := lt_min (by positivity) (by linarith)
  have hηβ : 0 < η - β := by
    have h := min_le_left (η/2) ((1-σ)/2)
    change β ≤ η/2 at h
    linarith
  have hσβ : 0 < 1-β-σ := by
    have h := min_le_right (η/2) ((1-σ)/2)
    change β ≤ (1-σ)/2 at h
    linarith
  obtain ⟨B₁,hB₁⟩ := hg β hβ
  obtain ⟨B₂,hB₂⟩ := hb
  have ht₁ : Tendsto (fun X : ℕ => (X:ℝ)^(-(η-β))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hηβ).comp tendsto_natCast_atTop_atTop
  have ht₂ : Tendsto (fun X : ℕ => C*(X:ℝ)^(-(1-β-σ))) atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_neg_atTop hσβ).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ => (n:ℝ)) atTop atTop)).const_mul C
    simpa using ht
  obtain ⟨B₃,hB₃⟩ := eventually_atTop.mp (ht₁.eventually_lt_const (show (0:ℝ)<1/2 by norm_num))
  obtain ⟨B₄,hB₄⟩ := eventually_atTop.mp (ht₂.eventually_lt_const (show (0:ℝ)<1/2 by norm_num))
  refine ⟨max 2 (max B₁ (max B₂ (max B₃ B₄))), ?_⟩
  intro X hX
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hXr := (le_max_right _ _).trans hX
  have hX1 : B₁ ≤ X := (le_max_left _ _).trans hXr
  have hXr' := (le_max_right _ _).trans hXr
  have hXb : B₂ ≤ X := (le_max_left _ _).trans hXr'
  have hXr'' := (le_max_right _ _).trans hXr'
  have hX3 : B₃ ≤ X := (le_max_left _ _).trans hXr''
  have hX4 : B₄ ≤ X := (le_max_right _ _).trans hXr''
  have hx : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have he₁ : (X:ℝ)^(1-η) = (X:ℝ)^(1-β)*(X:ℝ)^(-(η-β)) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have he₂ : (X:ℝ)^σ = (X:ℝ)^(1-β)*(X:ℝ)^(-(1-β-σ)) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hh : (X:ℝ)^(1-η) + C*(X:ℝ)^σ ≤ (X:ℝ)^(1-β) := by
    rw [he₁,he₂]
    calc
      _ = (X:ℝ)^(1-β)*((X:ℝ)^(-(η-β)) + C*(X:ℝ)^(-(1-β-σ))) := by ring
      _ ≤ (X:ℝ)^(1-β)*1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hB₃ X hX3,hB₄ X hX4]
      _ = _ := mul_one _
  linarith [hB₁ X hX1,hB₂ X hXb,hh]

theorem affine_bad_absorb_allX (m : ℕ) (hm : 20 ≤ m) :
    2^7*(13*m+13) ≤ 2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 20 ≤ m
    · have hh := ih h
      rw [pow_succ]
      omega
    · have h19 : m = 19 := by omega
      subst m
      decide

theorem affine_family_bad_allX (Ps : List (Polynomial ℤ))
    (hf : PrimePolynomialFamily Ps) (hd : ∀ P ∈ Ps, P.natDegree = 1) :
    ∃ B : ℕ, ∀ X ≥ B,
      (familyPowerCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)):ℝ) ≤
      (familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)):ℝ) +
        (X:ℝ)^(3/4:ℝ) := by
  obtain ⟨N,hN⟩ := primePolynomialFamily_eval_eventually_ge_two Ps hf
  obtain ⟨C,hC⟩ := finite_coeff_bound Ps
  let m₀ := max 20 (N+C+Ps.length)
  refine ⟨2^(12*m₀), ?_⟩
  intro X hX
  let m := Nat.log (2^12) X
  have hXpos : 0 < X := (Nat.pow_pos (by decide)).trans_le hX
  have hm₀ : m₀ ≤ m := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_mul] at hX
    exact hX
  have hm20 : 20 ≤ m := (le_max_left _ _).trans hm₀
  have hmL : N+C+Ps.length ≤ m := (le_max_right _ _).trans hm₀
  have hmPow : m < 2^m := Nat.lt_two_pow_self
  have hNpow : N ≤ 2^m := by omega
  have hCpow : C ≤ 2^m := by omega
  have hlen : Ps.length ≤ 2^m := by omega
  have hlo : 2^(12*m) ≤ X := by
    change 2^(12*Nat.log (2^12) X) ≤ X
    rw [pow_mul]
    exact Nat.pow_log_le_self (2^12) hXpos.ne'
  have hhi : X < 2^(12*(m+1)) := by
    change X < 2^(12*(Nat.log (2^12) X+1))
    rw [pow_mul]
    exact Nat.lt_pow_succ_log_self (b := 2^12) (by decide) X
  have hNpow' : N ≤ X := hNpow.trans ((Nat.pow_le_pow_right (by decide) (show m≤12*m by omega)).trans hlo)
  let S := Finset.Ico X (2*X)
  have hb : ∀ P ∈ Ps, properPowerCount (fun n:ℕ => (P.eval (n:ℤ)).natAbs) S ≤
      2^(7*m+7)*(13*m+13) := by
    intro P hP
    apply properPowerCount_linear_bound _ _ _ _ (by omega)
    · apply affine_eval_natAbs_injOn P (hd P hP) (hf.2 P hP).2.2 S
      intro n hn
      exact le_trans (by decide) (hN n (hNpow'.trans (Finset.mem_Ico.mp hn).1) P hP)
    · intro n hn
      have hn1 : 1 ≤ n := hXpos.trans_le (Finset.mem_Ico.mp hn).1
      have hnhi := (Finset.mem_Ico.mp hn).2
      calc
        _ = _ := congrArg Int.natAbs (affine_eval_formula P (hd P hP) (n:ℤ))
        _ ≤ (P.coeff 1 * (n:ℤ)).natAbs + (P.coeff 0).natAbs := Int.natAbs_add_le _ _
        _ = (P.coeff 1).natAbs*n + (P.coeff 0).natAbs := by simp [Int.natAbs_mul]
        _ ≤ ((P.coeff 1).natAbs+(P.coeff 0).natAbs)*n := by
          rw [Nat.add_mul]
          exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (P.coeff 0).natAbs hn1) _
        _ ≤ 2^m*n := Nat.mul_le_mul_right n ((hC P hP).trans hCpow)
        _ < 2^m*(2*2^(12*(m+1))) := Nat.mul_lt_mul_of_pos_left
            (hnhi.trans (Nat.mul_lt_mul_of_pos_left hhi (by decide))) (Nat.pow_pos (by decide))
        _ = _ := by rw [mul_left_comm (2^m) 2,← pow_add,mul_comm,← pow_succ]; congr 1; omega
  have ht := familyCount_transfer Ps (fun P n => (P.eval (n:ℤ)).natAbs) S _ hb
  have hbad : Ps.length * (2^(7*m+7)*(13*m+13)) ≤ 2^(9*m) := by
    calc
      _ ≤ 2^m*(2^(7*m+7)*(13*m+13)) := Nat.mul_le_mul_right _ hlen
      _ = 2^(8*m)*(2^7*(13*m+13)) := by
        rw [← mul_assoc,← pow_add, show m+(7*m+7)=8*m+7 by omega,pow_add,mul_assoc]
      _ ≤ 2^(8*m)*2^m := Nat.mul_le_mul_left _ (affine_bad_absorb_allX m hm20)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hpow : (2^(9*m):ℕ) ≤ (X:ℝ)^(3/4:ℝ) := by
    have h := Real.rpow_le_rpow (show 0 ≤ ((2^(12*m):ℕ):ℝ) by positivity)
      (show ((2^(12*m):ℕ):ℝ) ≤ (X:ℝ) by exact_mod_cast hlo) (by norm_num : (0:ℝ)≤3/4)
    rw [show (3/4:ℝ)=1-(1/4:ℝ) by norm_num,dyadic_rpow_three_quarters] at h
    convert h using 1; norm_num
  have ht' : (familyPowerCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) S:ℝ) ≤
    (familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) S:ℝ) +
      ((Ps.length * (2^(7*m+7)*(13*m+13)):ℕ):ℝ) := by exact_mod_cast ht
  have hhbad := (show ((Ps.length * (2^(7*m+7)*(13*m+13)):ℕ):ℝ) ≤
    (2^(9*m):ℕ) by exact_mod_cast hbad).trans hpow
  change (familyPowerCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) S:ℝ) ≤
    (familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) S:ℝ) + (X:ℝ)^(3/4:ℝ)
  linarith

theorem affine_family_primeCount_lower (h : PolyUFZTF)
    (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps)
    (hna : Ps.Pairwise (fun P Q => ¬ Associated P Q)) (ha : Admissible Ps)
    (hd : ∀ P ∈ Ps, P.natDegree = 1) (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, ∀ X ≥ B, (X:ℝ)^(1-η) ≤
      (familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)):ℝ) := by
  let g := fun X : ℕ => familyPowerCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X))
  let p := fun X : ℕ => familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X))
  apply powerSaving_count_transfer g p 1 (3/4) (by norm_num) (by norm_num) _ _ η hη
  · intro α hα
    obtain ⟨B,_,hB⟩ := polyUFZTF_powerCount_lower h Ps hf hna ha α hα
    exact ⟨B,fun X hX => hB X hX⟩
  · obtain ⟨B,hB⟩ := affine_family_bad_allX Ps hf hd
    exact ⟨B,fun X hX => by simpa [g,p] using hB X hX⟩

theorem affine_family_primeCount_lower_dedup (h : PolyUFZTF)
    (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps)
    (ha : Admissible Ps) (hd : ∀ P ∈ Ps, P.natDegree = 1) (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, ∀ X ≥ B, (X:ℝ)^(1-η) ≤
      (familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)):ℝ) := by
  obtain ⟨Qs,hfQ,hnaQ,haQ,hm⟩ := prime_family_dedup Ps hf ha
  obtain ⟨B,hB⟩ := affine_family_primeCount_lower h Qs hfQ hnaQ haQ
    (fun P hP => hd P ((hm P).mp hP)) η hη
  refine ⟨B, ?_⟩
  intro X hX
  have he : familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)) =
      familyPrimeCount Qs (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)) := by
    classical
    unfold familyPrimeCount
    congr 1
    ext n
    simp only [Finset.mem_filter,hm]
  rw [he]
  exact hB X hX

theorem landau_bad_absorb_allX (m : ℕ) (hm : 20 ≤ m) :
    2^9*(24*m+26) ≤ 2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 20 ≤ m
    · have hh := ih h
      rw [pow_succ]
      omega
    · have h19 : m = 19 := by omega
      subst m
      decide

theorem landau_family_bad_allX :
    ∃ B : ℕ, ∀ X ≥ B,
      (familyPowerCount [()] (fun _ n => n^2+1) (Finset.Ico X (2*X)):ℝ) ≤
      (familyPrimeCount [()] (fun _ n => n^2+1) (Finset.Ico X (2*X)):ℝ) + (X:ℝ)^(3/4:ℝ) := by
  refine ⟨2^(12*20), ?_⟩
  intro X hX
  let m := Nat.log (2^12) X
  have hXpos : 0 < X := (Nat.pow_pos (by decide)).trans_le hX
  have hm20 : 20 ≤ m := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_mul] at hX
    exact hX
  have hlo : 2^(12*m) ≤ X := by
    change 2^(12*Nat.log (2^12) X) ≤ X
    rw [pow_mul]
    exact Nat.pow_log_le_self (2^12) hXpos.ne'
  have hhi : X < 2^(12*(m+1)) := by
    change X < 2^(12*(Nat.log (2^12) X+1))
    rw [pow_mul]
    exact Nat.lt_pow_succ_log_self (b := 2^12) (by decide) X
  let S := Finset.Ico X (2*X)
  have hb : properPowerCount (fun n => n^2+1) S ≤ 2^(8*m+9)*(24*m+26) := by
    apply properPowerCount_le _ _ _ _ 3 (by omega)
    · exact square_add_one_injective.injOn
    · intro n hn
      have hn0 : 1 ≤ n := hXpos.trans_le (Finset.mem_Ico.mp hn).1
      have hnhi := (Finset.mem_Ico.mp hn).2
      have hpow : 2*2^(12*(m+1)) = 2^(12*m+13) := by
        rw [show 12*m+13 = 12*(m+1)+1 by omega,pow_succ,mul_comm]
      have hn1 : n+1 ≤ 2*2^(12*(m+1)) := Nat.succ_le_of_lt (hnhi.trans (Nat.mul_lt_mul_of_pos_left hhi (by decide)))
      rw [show 24*m+26 = (12*m+13)*2 by omega,pow_mul,← hpow]
      have hp := Nat.pow_le_pow_left hn1 2
      nlinarith only [hp,hn0]
    · intro n hn hp hnp
      exact square_add_one_proper_exponent n (hXpos.trans_le (Finset.mem_Ico.mp hn).1) hp hnp
  have ht := familyCount_transfer [()] (fun _ n => n^2+1) S _ (fun _ _ => hb)
  have hbad : 2^(8*m+9)*(24*m+26) ≤ 2^(9*m) := by
    calc
      _ = 2^(8*m)*(2^9*(24*m+26)) := by rw [pow_add,mul_assoc]
      _ ≤ 2^(8*m)*2^m := Nat.mul_le_mul_left _ (landau_bad_absorb_allX m hm20)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hpow : (2^(9*m):ℕ) ≤ (X:ℝ)^(3/4:ℝ) := by
    have h := Real.rpow_le_rpow (show 0 ≤ ((2^(12*m):ℕ):ℝ) by positivity)
      (show ((2^(12*m):ℕ):ℝ) ≤ (X:ℝ) by exact_mod_cast hlo) (by norm_num : (0:ℝ)≤3/4)
    rw [show (3/4:ℝ)=1-(1/4:ℝ) by norm_num,dyadic_rpow_three_quarters] at h
    convert h using 1; norm_num
  simp only [List.length_cons,List.length_nil, Nat.zero_add, one_mul] at ht
  have ht' : (familyPowerCount [()] (fun _ n => n^2+1) S:ℝ) ≤
    (familyPrimeCount [()] (fun _ n => n^2+1) S:ℝ) +
      (((2^(8*m+9)*(24*m+26)):ℕ):ℝ) := by exact_mod_cast ht
  have hhbad := (show (((2^(8*m+9)*(24*m+26)):ℕ):ℝ) ≤ (2^(9*m):ℕ) by exact_mod_cast hbad).trans hpow
  change (familyPowerCount [()] (fun _ n => n^2+1) S:ℝ) ≤
    (familyPrimeCount [()] (fun _ n => n^2+1) S:ℝ) + (X:ℝ)^(3/4:ℝ)
  linarith

theorem polyUFZTF_landau_primeCount_lower (h : PolyUFZTF) (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, ∀ X ≥ B, (X:ℝ)^(1-η) ≤
      (familyPrimeCount [()] (fun _ n => n^2+1) (Finset.Ico X (2*X)):ℝ) := by
  let g := fun X : ℕ => familyPowerCount [()] (fun _ n => n^2+1) (Finset.Ico X (2*X))
  let p := fun X : ℕ => familyPrimeCount [()] (fun _ n => n^2+1) (Finset.Ico X (2*X))
  apply powerSaving_count_transfer g p 1 (3/4) (by norm_num) (by norm_num) _ _ η hη
  · intro α hα
    obtain ⟨B,_,hB⟩ := polyUFZTF_powerCount_lower h [((X:Polynomial ℤ)^2+1)] primePolynomialFamily_landau (by simp)
      admissible_landau α hα
    exact ⟨B,fun X hX => by simpa only [g,← landau_count_identification] using hB X hX⟩
  · obtain ⟨B,hB⟩ := landau_family_bad_allX
    exact ⟨B,fun X hX => by simpa [g,p] using hB X hX⟩

end NextRiemannChallenge

namespace NextRiemannChallenge
open Polynomial Finset Filter
open scoped BigOperators Topology
theorem affine_family_primeCount_toNat_lower (h : PolyUFZTF)
    (Ps : List (Polynomial ℤ)) (hf : PrimePolynomialFamily Ps)
    (ha : Admissible Ps) (hd : ∀ P ∈ Ps, P.natDegree = 1) (η : ℝ) (hη : 0 < η) :
    ∃ B : ℕ, ∀ X ≥ B, (X:ℝ)^(1-η) ≤
      (familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).toNat) (Finset.Ico X (2*X)):ℝ) := by
  obtain ⟨B,hB⟩ := affine_family_primeCount_lower_dedup h Ps hf ha hd η hη
  obtain ⟨N,hN⟩ := primePolynomialFamily_eval_eventually_ge_two Ps hf
  refine ⟨max B N, ?_⟩
  intro X hX
  have he : familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).toNat) (Finset.Ico X (2*X)) =
      familyPrimeCount Ps (fun P n => (P.eval (n:ℤ)).natAbs) (Finset.Ico X (2*X)) := by
    classical
    unfold familyPrimeCount
    congr 1
    ext n
    by_cases hn : n ∈ Finset.Ico X (2*X)
    · simp only [Finset.mem_filter,hn,true_and]
      have hfN : ∀ P ∈ Ps, (P.eval (n:ℤ)).toNat = (P.eval (n:ℤ)).natAbs := by
        intro P hP
        have hpos : 0 ≤ P.eval (n:ℤ) := le_trans (by decide)
          (hN n (((le_max_right _ _).trans hX).trans (Finset.mem_Ico.mp hn).1) P hP)
        apply Int.ofNat_inj.mp
        rw [Int.toNat_of_nonneg hpos,Int.natAbs_of_nonneg hpos]
      constructor <;> intro hP P hp
      · rw [← hfN P hp]
        exact hP P hp
      · rw [hfN P hp]
        exact hP P hp
    · simp [Finset.mem_filter,hn]
  rw [he]
  exact hB X ((le_max_left _ _).trans hX)

end NextRiemannChallenge
