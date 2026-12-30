module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.Matrix
public import NextRiemannChallenge.QuantumPCPSanity

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge.CampaignXXIV
open QuantumPCP
open scoped BigOperators Matrix

noncomputable def pureDensity {ι : Type*} (ψ : ι → ℝ) : Matrix ι ι ℝ :=
  fun u v => ψ u * ψ v

noncomputable def densityTrace {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℝ) : ℝ :=
  ∑ u, ρ u u

noncomputable def partialTrace {n k : ℕ} (a : LocalTerm n k)
    (ρ : Matrix (QState n) (QState n) ℝ) : Matrix (QState k) (QState k) ℝ := by
  classical
  exact fun u v => ∑ z : Outside a → Fin 2, ρ (join a z u) (join a z v)

noncomputable def densityEnergy {n k : ℕ} (a : LocalTerm n k)
    (ρ : Matrix (QState k) (QState k) ℝ) : ℝ :=
  ∑ u, ∑ v, (a.entry u v : ℝ) * ρ v u

noncomputable def densityHamEnergy {n k : ℕ} (as : List (LocalTerm n k))
    (ρ : Matrix (QState n) (QState n) ℝ) : ℝ :=
  (as.map (fun a => densityEnergy a (partialTrace a ρ))).sum / as.length

theorem densityEnergy_matrixTrace {n k : ℕ} (a : LocalTerm n k)
    (ρ : Matrix (QState k) (QState k) ℝ) :
    densityEnergy a ρ = Matrix.trace ((a.entry.map (fun x : ℚ => (x:ℝ))) * ρ) := by
  rfl

theorem densityTrace_matrixTrace {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℝ) :
    densityTrace ρ = Matrix.trace ρ := rfl

theorem pureDensity_trace {ι : Type*} [Fintype ι] (ψ : ι → ℝ) :
    densityTrace (pureDensity ψ) = normSq ψ := by
  simp [densityTrace, pureDensity, normSq, pow_two]

theorem partialTrace_trace {n k : ℕ} (a : LocalTerm n k)
    (ρ : Matrix (QState n) (QState n) ℝ) :
    densityTrace (partialTrace a ρ) = densityTrace ρ := by
  classical
  unfold densityTrace partialTrace
  rw [Finset.sum_comm]
  calc
    _ = ∑ p : (Outside a → Fin 2) × QState k, ρ (join a p.1 p.2) (join a p.1 p.2) :=
      (Fintype.sum_prod_type _).symm
    _ = _ := Fintype.sum_equiv (stateEquiv a).symm _ _ (fun _ => rfl)

theorem partialTrace_pureEnergy {n k : ℕ} (a : LocalTerm n k) (ψ : QState n → ℝ) :
    densityEnergy a (partialTrace a (pureDensity ψ)) = termEnergy a ψ := by
  classical
  unfold densityEnergy partialTrace pureDensity termEnergy localEnergy
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ u : QState k, ∑ z : Outside a → Fin 2, ∑ v : QState k,
          (a.entry u v : ℝ) * (ψ (join a z v) * ψ (join a z u)) := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑ z : Outside a → Fin 2, ∑ u : QState k, ∑ v : QState k,
          (a.entry u v : ℝ) * (ψ (join a z v) * ψ (join a z u)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring

theorem densityHamEnergy_pure {n k : ℕ} (as : List (LocalTerm n k)) (ψ : QState n → ℝ) :
    densityHamEnergy as (pureDensity ψ) = hamEnergy as ψ := by
  simp [densityHamEnergy, hamEnergy, partialTrace_pureEnergy]

noncomputable def gramDensity {ι J : Type*} [Fintype J] (ψ : J → ι → ℝ) :
    Matrix ι ι ℝ := fun u v => ∑ j, ψ j u * ψ j v

theorem gramDensity_trace {ι J : Type*} [Fintype ι] [Fintype J] (ψ : J → ι → ℝ) :
    densityTrace (gramDensity ψ) = ∑ j, normSq (ψ j) := by
  unfold densityTrace gramDensity normSq
  rw [Finset.sum_comm]
  simp [pow_two]

theorem gramDensity_psd {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq ι]
    (ψ : J → ι → ℝ) : (gramDensity ψ).PosSemidef := by
  classical
  let B : Matrix ι J ℝ := fun i j => ψ j i
  have h : gramDensity ψ = B * B.conjTranspose := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, star_trivial]
    rfl
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose B

theorem partialTrace_gramDensity {n k : ℕ} {J : Type*} [Fintype J]
    (a : LocalTerm n k) (ψ : J → QState n → ℝ) :
    partialTrace a (gramDensity ψ) =
      gramDensity (fun p : (Outside a → Fin 2) × J => fun u => ψ p.2 (join a p.1 u)) := by
  classical
  ext u v
  simp [partialTrace, gramDensity, Fintype.sum_prod_type]

theorem partialTrace_gramDensity_psd {n k : ℕ} {J : Type*} [Fintype J]
    (a : LocalTerm n k) (ψ : J → QState n → ℝ) :
    (partialTrace a (gramDensity ψ)).PosSemidef := by
  classical
  rw [partialTrace_gramDensity]
  exact gramDensity_psd _

theorem partialTrace_gramEnergy {n k : ℕ} {J : Type*} [Fintype J]
    (a : LocalTerm n k) (ψ : J → QState n → ℝ) :
    densityEnergy a (partialTrace a (gramDensity ψ)) = ∑ j, termEnergy a (ψ j) := by
  classical
  unfold densityEnergy partialTrace gramDensity termEnergy localEnergy
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ u : QState k, ∑ v : QState k, ∑ j : J, ∑ z : Outside a → Fin 2,
          (a.entry u v : ℝ) * (ψ j (join a z v) * ψ j (join a z u)) := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      exact Finset.sum_comm
    _ = ∑ u : QState k, ∑ j : J, ∑ v : QState k, ∑ z : Outside a → Fin 2,
          (a.entry u v : ℝ) * (ψ j (join a z v) * ψ j (join a z u)) := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑ j : J, ∑ u : QState k, ∑ v : QState k, ∑ z : Outside a → Fin 2,
          (a.entry u v : ℝ) * (ψ j (join a z v) * ψ j (join a z u)) := Finset.sum_comm
    _ = ∑ j : J, ∑ u : QState k, ∑ z : Outside a → Fin 2, ∑ v : QState k,
          (a.entry u v : ℝ) * (ψ j (join a z v) * ψ j (join a z u)) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑ j : J, ∑ z : Outside a → Fin 2, ∑ u : QState k, ∑ v : QState k,
          (a.entry u v : ℝ) * (ψ j (join a z v) * ψ j (join a z u)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring

theorem densityHamEnergy_gram {n k : ℕ} {J : Type*} [Fintype J]
    (as : List (LocalTerm n k)) (ψ : J → QState n → ℝ) :
    densityHamEnergy as (gramDensity ψ) = ∑ j, hamEnergy as (ψ j) := by
  unfold densityHamEnergy hamEnergy
  rw [← Finset.sum_div]
  congr 1
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [partialTrace_gramEnergy, ih, Finset.sum_add_distrib]

theorem densityHamEnergy_gram_lower {n k : ℕ} {J : Type*} [Fintype J]
    (as : List (LocalTerm n k)) (α : ℝ)
    (H : ∀ ψ : QState n → ℝ, normSq ψ = 1 → α ≤ hamEnergy as ψ)
    (ψ : J → QState n → ℝ) (hTr : densityTrace (gramDensity ψ) = 1) :
    α ≤ densityHamEnergy as (gramDensity ψ) := by
  have hh (v : QState n → ℝ) : α * normSq v ≤ hamEnergy as v := by
    by_cases hv : normSq v = 0
    · have he : hamEnergy as v = 0 := by rw [normSq_eq_zero v hv, hamEnergy_zero]
      simp [hv, he]
    · have hp := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hv)
      obtain ⟨w, hw, hwE⟩ := real_normalize as v hp
      have h := H w hw
      rw [hwE] at h
      exact (le_div_iff₀ hp).mp h
  rw [densityHamEnergy_gram]
  rw [gramDensity_trace] at hTr
  calc
    α = α * (∑ j, normSq (ψ j)) := by rw [hTr,mul_one]
    _ = ∑ j, α * normSq (ψ j) := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum (fun j _ => hh (ψ j))

/-- Actual real-matrix PSD has an unconditional finite Gram decomposition. -/
theorem psd_exists_gramDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℝ) (h : ρ.PosSemidef) :
    ∃ ψ : ι → ι → ℝ, ρ = gramDensity ψ := by
  classical
  let U : Matrix ι ι ℝ := h.isHermitian.eigenvectorUnitary
  let l : ι → ℝ := h.isHermitian.eigenvalues
  refine ⟨fun j i => U i j * Real.sqrt (l j), ?_⟩
  have hs : ρ = U * Matrix.diagonal l * U.conjTranspose := by
    change ρ = U * Matrix.diagonal l * star U
    simpa [U, l, Unitary.conjStarAlgAut_apply] using h.isHermitian.spectral_theorem
  rw [hs]
  ext i k
  simp only [Matrix.mul_apply, gramDensity, Matrix.conjTranspose_apply, star_trivial]
  -- contract the diagonal first, then expand the final multiplication.
  rw [show (∑ j, (∑ x, U i x * Matrix.diagonal l x j) * U k j) =
    ∑ j, (U i j * l j) * U k j by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Matrix.mul_apply, Matrix.mul_diagonal]]
  apply Finset.sum_congr rfl
  intro j _
  have ht : (Real.sqrt (l j))^2 = l j := Real.sq_sqrt (h.eigenvalues_nonneg j)
  calc
    U i j * l j * U k j = U i j * (Real.sqrt (l j))^2 * U k j := by rw [ht]
    _ = _ := by ring

theorem partialTrace_psd {n k : ℕ} (a : LocalTerm n k) (ρ : Matrix (QState n) (QState n) ℝ)
    (h : ρ.PosSemidef) : (partialTrace a ρ).PosSemidef := by
  classical
  obtain ⟨ψ, rfl⟩ := psd_exists_gramDensity ρ h
  exact partialTrace_gramDensity_psd a ψ

theorem densityHamEnergy_psd_lower {n k : ℕ}
    (as : List (LocalTerm n k)) (α : ℝ)
    (H : ∀ ψ : QState n → ℝ, normSq ψ = 1 → α ≤ hamEnergy as ψ)
    (ρ : Matrix (QState n) (QState n) ℝ) (h : ρ.PosSemidef)
    (hTr : densityTrace ρ = 1) : α ≤ densityHamEnergy as ρ := by
  classical
  obtain ⟨ψ, rfl⟩ := psd_exists_gramDensity ρ h
  exact densityHamEnergy_gram_lower as α H ψ hTr

def RealDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℝ) : Prop :=
  ρ.PosSemidef ∧ densityTrace ρ = 1

theorem partialTrace_realDensity {n k : ℕ} (a : LocalTerm n k)
    (ρ : Matrix (QState n) (QState n) ℝ) (h : RealDensity ρ) :
    RealDensity (partialTrace a ρ) :=
  ⟨partialTrace_psd a ρ h.1, (partialTrace_trace a ρ).trans h.2⟩

theorem realDensity_convex {ι : Type*} [Fintype ι] :
    Convex ℝ {ρ : Matrix ι ι ℝ | RealDensity ρ} := by
  intro x hx y hy a b ha hb hab
  change RealDensity x at hx
  change RealDensity y at hy
  refine ⟨(hx.1.smul ha).add (hy.1.smul hb), ?_⟩
  simp only [densityTrace, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  change a * densityTrace x + b * densityTrace y = 1
  rw [hx.2,hy.2,mul_one,mul_one,hab]

theorem realDensity_closed {ι : Type*} [Fintype ι] :
    IsClosed {ρ : Matrix ι ι ℝ | RealDensity ρ} := by
  change IsClosed ({ρ : Matrix ι ι ℝ | ρ.PosSemidef} ∩ {ρ | densityTrace ρ = 1})
  apply isClosed_setOfPred_posSemidef.inter
  simp_rw [densityTrace_matrixTrace]
  exact isClosed_eq continuous_id.matrix_trace continuous_const

theorem realDensity_entry_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℝ) (h : RealDensity ρ) (u v : ι) : |ρ u v| ≤ 1 := by
  classical
  obtain ⟨ψ, rfl⟩ := psd_exists_gramDensity ρ h.1
  have hsum : (∑ j, normSq (ψ j)) = 1 := (gramDensity_trace ψ).symm.trans h.2
  have hcoord (i : ι) : (∑ j, ψ j i ^ 2) ≤ 1 := by
    rw [← hsum]
    apply Finset.sum_le_sum
    intro j _
    exact Finset.single_le_sum (fun k _ => sq_nonneg (ψ j k)) (Finset.mem_univ i)
  unfold gramDensity
  calc
    |∑ j, ψ j u * ψ j v| ≤ ∑ j, |ψ j u * ψ j v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (ψ j u ^ 2 + ψ j v ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      nlinarith [sq_nonneg (|ψ j u| - |ψ j v|), sq_abs (ψ j u), sq_abs (ψ j v)]
    _ = ((∑ j, ψ j u ^ 2) + (∑ j, ψ j v ^ 2)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ 1 := by linarith [hcoord u, hcoord v]

theorem realDensity_compact {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsCompact {ρ : Matrix ι ι ℝ | RealDensity ρ} := by
  apply (isCompact_Icc (α := ℝ) (a := -1) (b := 1)).matrix.of_isClosed_subset
    realDensity_closed
  intro ρ h i j
  exact abs_le.mp (realDensity_entry_abs_le_one ρ h i j)

def densitySet (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (Matrix ι ι ℝ) :=
  {ρ | RealDensity ρ}

theorem densitySet_compact (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompact (densitySet ι) := realDensity_compact

theorem densitySet_convex (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Convex ℝ (densitySet ι) := realDensity_convex

noncomputable def complexRealDensity {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℝ :=
  gramDensity (fun j : Fin 2 => fun i => if j = 0 then (ψ i).re else (ψ i).im)

theorem complexRealDensity_trace {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    densityTrace (complexRealDensity ψ) = complexNormSq ψ := by
  rw [complexRealDensity, gramDensity_trace, complexNormSq_eq, Fin.sum_univ_two]
  simp

theorem complexRealDensity_realDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → ℂ) (hψ : complexNormSq ψ = 1) : RealDensity (complexRealDensity ψ) := by
  exact ⟨gramDensity_psd _, (complexRealDensity_trace ψ).trans hψ⟩

theorem complexRealDensity_energy {n k : ℕ} (as : List (LocalTerm n k))
    (ψ : QState n → ℂ) :
    densityHamEnergy as (complexRealDensity ψ) = complexHamEnergy as ψ := by
  rw [complexRealDensity, densityHamEnergy_gram, complexHamEnergy_eq, Fin.sum_univ_two]
  simp

theorem complexRealDensity_expectation {n k : ℕ} (as : List (LocalTerm n k))
    (ha : ∀ a ∈ as, a.Valid) (ψ : QState n → ℂ) :
    complexHamExpectation as ψ = (densityHamEnergy as (complexRealDensity ψ) : ℂ) := by
  rw [complexHamExpectation_eq as ha, complexRealDensity_energy]

end NextRiemannChallenge.CampaignXXIV

namespace NextRiemannChallenge.CampaignXXIV

open NextRiemannChallenge.QuantumPCP
open scoped BigOperators

def triQ2 (a b : Fin 2) : QState 2 := ![a,b]
def triQ3 (a b c : Fin 2) : QState 3 := ![a,b,c]

def triEquiv2 : (Fin 2 × Fin 2) ≃ QState 2 where
  toFun p := triQ2 p.1 p.2
  invFun u := (u 0,u 1)
  left_inv p := by rcases p with ⟨a,b⟩; rfl
  right_inv u := by funext i; fin_cases i <;> rfl

def triEquiv3 : (Fin 2 × Fin 2 × Fin 2) ≃ QState 3 where
  toFun p := triQ3 p.1 p.2.1 p.2.2
  invFun u := (u 0,u 1,u 2)
  left_inv p := by rcases p with ⟨a,b,c⟩; rfl
  right_inv u := by funext i; fin_cases i <;> rfl

theorem tri_sum2 {R : Type} [AddCommMonoid R] (f : QState 2 → R) :
    ∑ u, f u = ∑ a : Fin 2, ∑ b : Fin 2, f (triQ2 a b) := by
  calc
    _ = ∑ p : Fin 2 × Fin 2, f (triEquiv2 p) :=
      Fintype.sum_equiv triEquiv2.symm _ _ (fun u => congrArg f (triEquiv2.apply_symm_apply u).symm)
    _ = _ := Fintype.sum_prod_type _

theorem tri_sum3 {R : Type} [AddCommMonoid R] (f : QState 3 → R) :
    ∑ u, f u = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, f (triQ3 a b c) := by
  calc
    _ = ∑ p : Fin 2 × Fin 2 × Fin 2, f (triEquiv3 p) :=
      Fintype.sum_equiv triEquiv3.symm _ _ (fun u => congrArg f (triEquiv3.apply_symm_apply u).symm)
    _ = ∑ a : Fin 2, ∑ p : Fin 2 × Fin 2, f (triQ3 a p.1 p.2) := Fintype.sum_prod_type _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact Fintype.sum_prod_type _

def triSupport (i j : Fin 3) (h : i ≠ j) : Fin 2 ↪ Fin 3 where
  toFun := ![i,j]
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

def triSwap (u : QState 2) : QState 2 := triQ2 (u 1) (u 0)

def triEntry (u v : QState 2) : ℚ :=
  ((if u 0=v 0 ∧ u 1=v 1 then 1 else 0) + (if u 0=v 1 ∧ u 1=v 0 then 1 else 0)) / 2

def triTerm (i j : Fin 3) (h : i ≠ j) : LocalTerm 3 2 :=
  ⟨triSupport i j h, triEntry⟩

def tri12 : LocalTerm 3 2 := triTerm 0 1 (by decide)
def tri23 : LocalTerm 3 2 := triTerm 1 2 (by decide)
def tri13 : LocalTerm 3 2 := triTerm 0 2 (by decide)

theorem triLocalEnergy (i j : Fin 3) (h : i ≠ j) (ψ : QState 2 → ℝ) :
    localEnergy (triTerm i j h) ψ =
      ψ (triQ2 0 0)^2 + ψ (triQ2 1 1)^2 +
      (ψ (triQ2 0 1)+ψ (triQ2 1 0))^2/2 := by
  unfold localEnergy
  simp_rw [tri_sum2, Fin.sum_univ_two]
  norm_num [triTerm,triEntry,triSwap,triQ2,funext_iff,Fin.forall_fin_succ]
  ring

theorem triNorm2 (ψ : QState 2 → ℝ) :
    normSq ψ = ψ (triQ2 0 0)^2 + ψ (triQ2 0 1)^2 +
      ψ (triQ2 1 0)^2 + ψ (triQ2 1 1)^2 := by
  simp only [normSq, tri_sum2, Fin.sum_univ_two]
  ring

theorem triTerm_valid (i j : Fin 3) (h : i ≠ j) : (triTerm i j h).Valid := by
  constructor
  · intro u v
    rw [← triEquiv2.apply_symm_apply u, ← triEquiv2.apply_symm_apply v]
    rcases triEquiv2.symm u with ⟨a,b⟩
    rcases triEquiv2.symm v with ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num [triTerm,triEntry,triEquiv2,triQ2]
  · intro ψ
    rw [triLocalEnergy,triNorm2]
    constructor
    · positivity
    · nlinarith [sq_nonneg (ψ (triQ2 0 1)-ψ (triQ2 1 0))]

def triSinglet (c : ℝ) : QState 2 → ℝ := fun u =>
  if u = triQ2 0 1 then c else if u = triQ2 1 0 then -c else 0

theorem triSinglet_norm (c : ℝ) (hc : c^2=1/2) : normSq (triSinglet c)=1 := by
  rw [triNorm2]
  norm_num [triSinglet,triQ2,funext_iff,Fin.forall_fin_succ]
  nlinarith

theorem triSinglet_zero (c : ℝ) (i j : Fin 3) (h : i ≠ j) :
    localEnergy (triTerm i j h) (triSinglet c)=0 := by
  rw [triLocalEnergy]
  norm_num [triSinglet,triQ2,funext_iff,Fin.forall_fin_succ]

def triOneMarginal (c : ℝ) (swap : Bool) (a b : Fin 2) : ℝ :=
  ∑ k : Fin 2, if swap then triSinglet c (triQ2 k a)*triSinglet c (triQ2 k b)
  else triSinglet c (triQ2 a k)*triSinglet c (triQ2 b k)

theorem triOneMarginal_eq (c : ℝ) (hc : c^2=1/2) (swap : Bool) (a b : Fin 2) :
    triOneMarginal c swap a b = if a=b then 1/2 else 0 := by
  cases swap <;> fin_cases a <;> fin_cases b <;>
    norm_num [triOneMarginal,Fin.sum_univ_two,triSinglet,triQ2,funext_iff,Fin.forall_fin_succ] <;> nlinarith

def triOutsideEquiv (a : LocalTerm 3 2) (k : Outside a)
    (hk : ∀ j : Outside a, j=k) : (Outside a → Fin 2) ≃ Fin 2 where
  toFun z := z k
  invFun b := fun _ => b
  left_inv z := by funext j; rw [hk j]
  right_inv b := rfl

theorem triOutsideSum (a : LocalTerm 3 2) (k : Outside a)
    (hk : ∀ j : Outside a, j=k) (ψ : QState 3 → ℝ) :
    termEnergy a ψ = ∑ b : Fin 2, localEnergy a (fun u => ψ (join a (fun _ => b) u)) := by
  classical
  unfold termEnergy
  exact Fintype.sum_equiv (triOutsideEquiv a k hk) _ _ (fun z => by
    have hz : z = fun _ => z k := by funext j; rw [hk j]
    exact congrArg (fun z => localEnergy a (fun u => ψ (join a z u))) hz)

def triOut12 : Outside tri12 := ⟨2, by
  rintro ⟨j,h⟩
  fin_cases j
  · change (0 : Fin 3) = 2 at h; contradiction
  · change (1 : Fin 3) = 2 at h; contradiction⟩
def triOut23 : Outside tri23 := ⟨0, by
  rintro ⟨j,h⟩
  fin_cases j
  · change (1 : Fin 3) = 0 at h; contradiction
  · change (2 : Fin 3) = 0 at h; contradiction⟩
def triOut13 : Outside tri13 := ⟨1, by
  rintro ⟨j,h⟩
  fin_cases j
  · change (0 : Fin 3) = 1 at h; contradiction
  · change (2 : Fin 3) = 1 at h; contradiction⟩

theorem triOut12_unique (j : Outside tri12) : j=triOut12 := by
  apply Subtype.ext
  rcases j with ⟨j,hj⟩
  fin_cases j
  · exact (hj ⟨0,rfl⟩).elim
  · exact (hj ⟨1,rfl⟩).elim
  · rfl
theorem triOut23_unique (j : Outside tri23) : j=triOut23 := by
  apply Subtype.ext
  rcases j with ⟨j,hj⟩
  fin_cases j
  · rfl
  · exact (hj ⟨0,rfl⟩).elim
  · exact (hj ⟨1,rfl⟩).elim
theorem triOut13_unique (j : Outside tri13) : j=triOut13 := by
  apply Subtype.ext
  rcases j with ⟨j,hj⟩
  fin_cases j
  · exact (hj ⟨0,rfl⟩).elim
  · rfl
  · exact (hj ⟨1,rfl⟩).elim

theorem triJoin12 (b : Fin 2) (u : QState 2) :
    join tri12 (fun _ => b) u = triQ3 (u 0) (u 1) b := by
  funext i
  fin_cases i
  · exact join_local tri12 (fun _ => b) u 0
  · exact join_local tri12 (fun _ => b) u 1
  · exact join_outside tri12 (fun _ => b) u triOut12

theorem triJoin23 (b : Fin 2) (u : QState 2) :
    join tri23 (fun _ => b) u = triQ3 b (u 0) (u 1) := by
  funext i
  fin_cases i
  · exact join_outside tri23 (fun _ => b) u triOut23
  · exact join_local tri23 (fun _ => b) u 0
  · exact join_local tri23 (fun _ => b) u 1

theorem triJoin13 (b : Fin 2) (u : QState 2) :
    join tri13 (fun _ => b) u = triQ3 (u 0) b (u 1) := by
  funext i
  fin_cases i
  · exact join_local tri13 (fun _ => b) u 0
  · exact join_outside tri13 (fun _ => b) u triOut13
  · exact join_local tri13 (fun _ => b) u 1

theorem triEnergyIdentity (ψ : QState 3 → ℝ) :
    termEnergy tri12 ψ + termEnergy tri23 ψ + termEnergy tri13 ψ =
      3/2 * normSq ψ +
      3/2 * (ψ (triQ3 0 0 0)^2 + ψ (triQ3 1 1 1)^2) +
      ((ψ (triQ3 0 0 1)+ψ (triQ3 0 1 0)+ψ (triQ3 1 0 0))^2+
       (ψ (triQ3 0 1 1)+ψ (triQ3 1 0 1)+ψ (triQ3 1 1 0))^2)/2 := by
  rw [triOutsideSum tri12 triOut12 triOut12_unique,
      triOutsideSum tri23 triOut23 triOut23_unique,
      triOutsideSum tri13 triOut13 triOut13_unique]
  simp_rw [triJoin12,triJoin23,triJoin13]
  unfold tri12 tri23 tri13
  simp_rw [triLocalEnergy,Fin.sum_univ_two]
  simp [normSq,tri_sum3,Fin.sum_univ_two,triQ2]
  ring

def triInstance : LHInstance 2 :=
  ⟨3,[tri12,tri23,tri13],0,1/2⟩

theorem triInstance_valid : triInstance.Valid := by
  have h12 : tri12.Valid := triTerm_valid _ _ _
  have h23 : tri23.Valid := triTerm_valid _ _ _
  have h13 : tri13.Valid := triTerm_valid _ _ _
  change 2 ≤ 3 ∧ [tri12,tri23,tri13] ≠ [] ∧ 0 ≤ (0 : ℚ) ∧ (0:ℚ)<1/2 ∧
    (1/2:ℚ) ≤ 1 ∧ ∀ A ∈ [tri12,tri23,tri13], A.Valid
  norm_num [h12,h23,h13]

theorem triInstance_no : triInstance.No := by
  intro ψ hψ
  change normSq (ψ : QState 3 → ℝ) = 1 at hψ
  change ((1/2:ℚ):ℝ) ≤ hamEnergy [tri12,tri23,tri13] ψ
  norm_num [hamEnergy]
  have H := triEnergyIdentity ψ
  have hn : normSq (ι := QState 3) ψ = 1 := hψ
  rw [hn] at H
  nlinarith [sq_nonneg (ψ (triQ3 0 0 0)),sq_nonneg (ψ (triQ3 1 1 1)),
    sq_nonneg (ψ (triQ3 0 0 1)+ψ (triQ3 0 1 0)+ψ (triQ3 1 0 0)),
    sq_nonneg (ψ (triQ3 0 1 1)+ψ (triQ3 1 0 1)+ψ (triQ3 1 1 0))]

def triMinimizer (c : ℝ) : QState 3 → ℝ := fun u =>
  if u=triQ3 0 0 1 then c else if u=triQ3 0 1 0 then -c else 0

theorem triMinimizer_norm (c : ℝ) (hc : c^2=1/2) :
    normSq (triMinimizer c)=1 := by
  norm_num [normSq,tri_sum3,Fin.sum_univ_two,triMinimizer,triQ3,funext_iff,Fin.forall_fin_succ]
  nlinarith

theorem triMinimizer_energy (c : ℝ) (hc : c^2=1/2) :
    hamEnergy [tri12,tri23,tri13] (triMinimizer c)=1/2 := by
  have H := triEnergyIdentity (triMinimizer c)
  rw [triMinimizer_norm c hc] at H
  norm_num [triMinimizer,triQ3,funext_iff,Fin.forall_fin_succ] at H
  norm_num [hamEnergy]
  linarith

noncomputable def triGlobalEntry (a : LocalTerm 3 2) : Matrix (QState 3) (QState 3) ℚ := by
  classical
  exact fun u v =>
    if (∀ k : Outside a, u k.val = v k.val) then
      a.entry (fun i => u (a.support i)) (fun i => v (a.support i)) else 0

theorem triOutsideEq12 (u v : QState 3) :
    (∀ k : Outside tri12, u k.val = v k.val) ↔ u 2=v 2 := by
  constructor
  · intro h; exact h triOut12
  · intro h k; rw [triOut12_unique k]; exact h

theorem triOutsideEq23 (u v : QState 3) :
    (∀ k : Outside tri23, u k.val = v k.val) ↔ u 0=v 0 := by
  constructor
  · intro h; exact h triOut23
  · intro h k; rw [triOut23_unique k]; exact h

theorem triGlobal12_formula (u v : QState 3) :
    triGlobalEntry tri12 u v =
      if u 2=v 2 then triEntry (triQ2 (u 0) (u 1)) (triQ2 (v 0) (v 1)) else 0 := by
  unfold triGlobalEntry
  simp only [triOutsideEq12]; rfl

theorem triGlobal23_formula (u v : QState 3) :
    triGlobalEntry tri23 u v =
      if u 0=v 0 then triEntry (triQ2 (u 1) (u 2)) (triQ2 (v 1) (v 2)) else 0 := by
  unfold triGlobalEntry
  simp only [triOutsideEq23]; rfl

theorem triNoncommuting :
    triGlobalEntry tri12 * triGlobalEntry tri23 ≠
      (triGlobalEntry tri23 * triGlobalEntry tri12 : Matrix (QState 3) (QState 3) ℚ) := by
  intro h
  have hv := congrFun (congrFun h (triQ3 0 0 1)) (triQ3 1 0 0)
  simp only [Matrix.mul_apply,triGlobal12_formula,triGlobal23_formula] at hv
  norm_num [tri_sum3,Fin.sum_univ_two,triEntry,triQ2,triQ3] at hv

theorem triTerm_projector (i j : Fin 3) (h : i ≠ j) :
    (triTerm i j h).entry * (triTerm i j h).entry = (triTerm i j h).entry := by
  ext u v
  rw [← triEquiv2.apply_symm_apply u, ← triEquiv2.apply_symm_apply v]
  rcases triEquiv2.symm u with ⟨a,b⟩
  rcases triEquiv2.symm v with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Matrix.mul_apply] <;>
    norm_num [tri_sum2,Fin.sum_univ_two,triTerm,triEntry,triEquiv2,triQ2]

end NextRiemannChallenge.CampaignXXIV

namespace NextRiemannChallenge.CampaignXXIV

open QuantumPCP
open scoped BigOperators

def triSingleSupport (i : Fin 2) : Fin 1 ↪ Fin 2 where
  toFun := fun _ => i
  inj' := fun _ _ _ => Subsingleton.elim _ _

def triLeft : LocalTerm 2 1 := ⟨triSingleSupport 0, 0⟩
def triRight : LocalTerm 2 1 := ⟨triSingleSupport 1, 0⟩

def triLeftOut : Outside triLeft := ⟨1, by
  rintro ⟨j,h⟩
  change (0:Fin 2)=1 at h
  contradiction⟩

def triRightOut : Outside triRight := ⟨0, by
  rintro ⟨j,h⟩
  change (1:Fin 2)=0 at h
  contradiction⟩

theorem triLeftOut_unique (j : Outside triLeft) : j=triLeftOut := by
  apply Subtype.ext
  rcases j with ⟨j,hj⟩
  fin_cases j
  · exact (hj ⟨0,rfl⟩).elim
  · rfl

theorem triRightOut_unique (j : Outside triRight) : j=triRightOut := by
  apply Subtype.ext
  rcases j with ⟨j,hj⟩
  fin_cases j
  · rfl
  · exact (hj ⟨0,rfl⟩).elim

def triSingleOutsideEquiv (a : LocalTerm 2 1) (k : Outside a)
    (hk : ∀ j : Outside a, j=k) : (Outside a → Fin 2) ≃ Fin 2 where
  toFun z := z k
  invFun b := fun _ => b
  left_inv z := by funext j; rw [hk j]
  right_inv b := rfl

theorem triSingleTraceSum (a : LocalTerm 2 1) (k : Outside a)
    (hk : ∀ j : Outside a, j=k) (ρ : Matrix (QState 2) (QState 2) ℝ)
    (u v : QState 1) :
    partialTrace a ρ u v = ∑ b : Fin 2, ρ (join a (fun _ => b) u) (join a (fun _ => b) v) := by
  classical
  unfold partialTrace
  exact Fintype.sum_equiv (triSingleOutsideEquiv a k hk) _ _ (fun z => by
    have hz : z = fun _ => z k := by funext j; rw [hk j]
    exact congrArg (fun z => ρ (join a z u) (join a z v)) hz)

theorem triJoinLeft (b : Fin 2) (u : QState 1) :
    join triLeft (fun _ => b) u = triQ2 (u 0) b := by
  funext i
  fin_cases i
  · exact join_local triLeft (fun _=>b) u 0
  · exact join_outside triLeft (fun _=>b) u triLeftOut

theorem triJoinRight (b : Fin 2) (u : QState 1) :
    join triRight (fun _ => b) u = triQ2 b (u 0) := by
  funext i
  fin_cases i
  · exact join_outside triRight (fun _=>b) u triRightOut
  · exact join_local triRight (fun _=>b) u 0

noncomputable def triSingletDensity (c : ℝ) : Matrix (QState 2) (QState 2) ℝ :=
  pureDensity (triSinglet c)

theorem triSingletDensity_real (c : ℝ) (hc : c^2=1/2) :
    RealDensity (triSingletDensity c) := by
  constructor
  · have H : triSingletDensity c = gramDensity (fun (_ : Fin 1) => triSinglet c) := by
      ext u v
      simp [triSingletDensity,pureDensity,gramDensity]
    rw [H]
    exact gramDensity_psd _
  · rw [triSingletDensity,pureDensity_trace]
    exact triSinglet_norm c hc

theorem triSingletDensity_zero (c : ℝ) (i j : Fin 3) (h : i ≠ j) :
    densityEnergy (triTerm i j h) (triSingletDensity c) = 0 := by
  calc
    _ = localEnergy (triTerm i j h) (triSinglet c) := by
      unfold densityEnergy localEnergy triSingletDensity pureDensity
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = 0 := triSinglet_zero c i j h

theorem triSingletDensity_left (c : ℝ) (hc : c^2=1/2) (u v : QState 1) :
    partialTrace triLeft (triSingletDensity c) u v = if u 0=v 0 then 1/2 else 0 := by
  rw [triSingleTraceSum triLeft triLeftOut triLeftOut_unique]
  simp_rw [triJoinLeft]
  exact triOneMarginal_eq c hc false (u 0) (v 0)

theorem triSingletDensity_right (c : ℝ) (hc : c^2=1/2) (u v : QState 1) :
    partialTrace triRight (triSingletDensity c) u v = if u 0=v 0 then 1/2 else 0 := by
  rw [triSingleTraceSum triRight triRightOut triRightOut_unique]
  simp_rw [triJoinRight]
  exact triOneMarginal_eq c hc true (u 0) (v 0)

theorem triSingletDensity_overlap (c : ℝ) (hc : c^2=1/2) :
    partialTrace triLeft (triSingletDensity c) = partialTrace triRight (triSingletDensity c) := by
  ext u v
  rw [triSingletDensity_left c hc,triSingletDensity_right c hc]

theorem triGlobalDensityBound (ρ : Matrix (QState 3) (QState 3) ℝ) (hρ : RealDensity ρ) :
    1/2 ≤ densityHamEnergy [tri12,tri23,tri13] ρ := by
  apply densityHamEnergy_psd_lower _ _ _ _ hρ.1 hρ.2
  intro ψ hψ
  have H := triInstance_no ψ hψ
  change ((1/2:ℚ):ℝ) ≤ hamEnergy [tri12,tri23,tri13] ψ at H
  norm_num at H ⊢
  exact H

theorem triNoCommonExtension (c : ℝ) (ρ : Matrix (QState 3) (QState 3) ℝ)
    (hρ : RealDensity ρ)
    (h12 : partialTrace tri12 ρ = triSingletDensity c)
    (h23 : partialTrace tri23 ρ = triSingletDensity c)
    (h13 : partialTrace tri13 ρ = triSingletDensity c) : False := by
  have he := triGlobalDensityBound ρ hρ
  have hE12 : densityEnergy tri12 (triSingletDensity c)=0 := triSingletDensity_zero c _ _ _
  have hE23 : densityEnergy tri23 (triSingletDensity c)=0 := triSingletDensity_zero c _ _ _
  have hE13 : densityEnergy tri13 (triSingletDensity c)=0 := triSingletDensity_zero c _ _ _
  simp [densityHamEnergy,h12,h23,h13,hE12,hE23,hE13] at he
  norm_num at he

theorem triOverlapObstruction :
    ∃ ρ : Matrix (QState 2) (QState 2) ℝ,
      RealDensity ρ ∧
      partialTrace triLeft ρ = partialTrace triRight ρ ∧
      (∀ a ∈ [tri12,tri23,tri13], densityEnergy a ρ=0) ∧
      ¬ ∃ σ : Matrix (QState 3) (QState 3) ℝ, RealDensity σ ∧
         ∀ a ∈ [tri12,tri23,tri13], partialTrace a σ = ρ := by
  let c := Real.sqrt (1/2)
  have hc : c^2=1/2 := Real.sq_sqrt (by norm_num)
  refine ⟨triSingletDensity c, triSingletDensity_real c hc,
    triSingletDensity_overlap c hc, ?_, ?_⟩
  · intro a ha
    simp at ha
    rcases ha with rfl | rfl | rfl <;> exact triSingletDensity_zero c _ _ _
  · rintro ⟨σ, hσ,hs⟩
    exact triNoCommonExtension c σ hσ (hs tri12 (by simp)) (hs tri23 (by simp)) (hs tri13 (by simp))

end NextRiemannChallenge.CampaignXXIV

namespace NextRiemannChallenge.CampaignXXIV
open QuantumPCP
open scoped BigOperators

/-- Complement of the normalized Bell projector onto (|00⟩+|11⟩)/√2. -/
noncomputable def bellTerm : LocalTerm 2 2 := by
  classical
  exact ⟨Function.Embedding.refl _, fun u v => (if u = v then 1 else 0) -
    (if u 0 = u 1 ∧ v 0 = v 1 then 1/2 else 0)⟩

def bellWord (i j : Fin 2) : QState 2 := fun t => if t = 0 then i else j

def bellEquiv : QState 2 ≃ Fin 2 × Fin 2 where
  toFun := fun u => (u 0, u 1)
  invFun := fun p => bellWord p.1 p.2
  left_inv := by
    intro u
    funext t
    fin_cases t <;> rfl
  right_inv := by
    intro p
    rfl

theorem bell_sum (f : QState 2 → ℝ) :
    (∑ u, f u) = f (bellWord 0 0) + f (bellWord 0 1) +
      (f (bellWord 1 0) + f (bellWord 1 1)) := by
  calc
    _ = ∑ p : Fin 2 × Fin 2, f (bellEquiv.symm p) :=
      Fintype.sum_equiv bellEquiv _ _ (fun u => by simp)
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two]; rfl

theorem bell_norm_explicit (ψ : QState 2 → ℝ) :
    normSq ψ = ψ (bellWord 0 0)^2 + ψ (bellWord 0 1)^2 +
      (ψ (bellWord 1 0)^2 + ψ (bellWord 1 1)^2) := bell_sum _

theorem bell_energy_explicit (ψ : QState 2 → ℝ) :
    localEnergy bellTerm ψ = normSq ψ - (ψ (bellWord 0 0) + ψ (bellWord 1 1))^2/2 := by
  classical
  unfold localEnergy
  rw [bell_sum]
  simp_rw [bell_sum]
  rw [bell_norm_explicit]
  norm_num [bellTerm, bellWord, funext_iff, Fin.forall_fin_two]
  ring

theorem bellTerm_valid : bellTerm.Valid := by
  classical
  constructor
  · intro u v
    simp [bellTerm, eq_comm, and_comm]
  · intro ψ
    rw [bell_energy_explicit]
    constructor
    · rw [bell_norm_explicit]
      nlinarith [sq_nonneg (ψ (bellWord 0 0) - ψ (bellWord 1 1)),
        sq_nonneg (ψ (bellWord 0 1)), sq_nonneg (ψ (bellWord 1 0))]
    · nlinarith [sq_nonneg (ψ (bellWord 0 0) + ψ (bellWord 1 1))]

theorem bell_termEnergy (ψ : QState 2 → ℝ) :
    termEnergy bellTerm ψ = localEnergy bellTerm ψ := by
  classical
  have : IsEmpty (Outside bellTerm) := ⟨fun i => i.property ⟨i.val, rfl⟩⟩
  have hjoin : ∀ z : Outside bellTerm → Fin 2, ∀ u : QState 2, join bellTerm z u = u := by
    intro z u
    funext j
    exact join_local bellTerm z u j
  unfold termEnergy
  simp_rw [hjoin]
  simp

theorem bell_ham_energy (ψ : QState 2 → ℝ) :
    hamEnergy [bellTerm] ψ = localEnergy bellTerm ψ := by
  simp [hamEnergy, bell_termEnergy]

noncomputable def bellState : QState 2 → ℝ := fun u =>
  if u 0 = u 1 then Real.sqrt (1/2) else 0

theorem bell_entangled_zero :
    normSq bellState = 1 ∧ hamEnergy [bellTerm] bellState = 0 := by
  have hs : Real.sqrt (1/2 : ℝ)^2 = 1/2 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [bell_norm_explicit]
    change Real.sqrt (1/2)^2 + 0^2 + (0^2 + Real.sqrt (1/2)^2) = 1
    nlinarith [hs]
  · rw [bell_ham_energy, bell_energy_explicit, bell_norm_explicit]
    change Real.sqrt (1/2)^2 + 0^2 + (0^2 + Real.sqrt (1/2)^2) -
      (Real.sqrt (1/2) + Real.sqrt (1/2))^2/2 = 0
    nlinarith [hs]

/-- Every normalized real product state is separated by energy at least 1/2. -/
theorem bell_real_product_gap (a b : Fin 2 → ℝ)
    (ha : a 0^2 + a 1^2 = 1) (hb : b 0^2 + b 1^2 = 1) :
    (1/2:ℝ) ≤ hamEnergy [bellTerm] (fun u => a (u 0) * b (u 1)) := by
  rw [bell_ham_energy, bell_energy_explicit, bell_norm_explicit]
  norm_num [bellWord]
  have hn : (a 0^2+a 1^2)*(b 0^2+b 1^2) = 1 := by rw [ha,hb,mul_one]
  nlinarith [sq_nonneg (a 0*b 1-a 1*b 0)]

/-- The product-state lower bound is attained by |00⟩. -/
theorem bell_product_gap_sharp :
    ∃ a b : Fin 2 → ℝ, a 0^2+a 1^2=1 ∧ b 0^2+b 1^2=1 ∧
      hamEnergy [bellTerm] (fun u => a (u 0)*b (u 1)) = 1/2 := by
  refine ⟨fun i => if i=0 then 1 else 0, fun i => if i=0 then 1 else 0, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [bell_ham_energy, bell_energy_explicit, bell_norm_explicit]
    norm_num [bellWord]

theorem bell_complex_product_gap (a b : Fin 2 → ℂ)
    (ha : Complex.normSq (a 0) + Complex.normSq (a 1) = 1)
    (hb : Complex.normSq (b 0) + Complex.normSq (b 1) = 1) :
    (1/2:ℝ) ≤ complexHamEnergy [bellTerm] (fun u => a (u 0) * b (u 1)) := by
  rw [complexHamEnergy_eq, bell_ham_energy, bell_ham_energy,
    bell_energy_explicit, bell_energy_explicit,
    bell_norm_explicit, bell_norm_explicit]
  norm_num [bellWord, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] at *
  have hn := congrArg₂ (· * ·) ha hb
  norm_num at hn
  nlinarith [sq_nonneg ((a 0).re * (b 1).re - (a 1).re * (b 0).re +
      (a 0).im * (b 1).im - (a 1).im * (b 0).im),
    sq_nonneg ((a 0).im * (b 1).re - (a 0).re * (b 1).im -
      (a 1).im * (b 0).re + (a 1).re * (b 0).im)]

noncomputable def bellLH : LHInstance 2 := ⟨2,[bellTerm],0,1/2⟩

theorem bellLH_valid : bellLH.Valid := by
  simp only [LHInstance.Valid, bellLH]
  norm_num
  intro A hA
  rw [List.mem_singleton.mp hA]
  exact bellTerm_valid

theorem bellLH_yes : bellLH.Yes := by
  obtain ⟨hn, he⟩ := bell_entangled_zero
  exact ⟨bellState, hn, by simp [bellLH, he]⟩

end NextRiemannChallenge.CampaignXXIV

namespace NextRiemannChallenge.CampaignXXIV

open scoped BigOperators Pointwise
open Set

noncomputable def coordinateEnergy {ι : Type*} [Fintype ι] (w x : ι → ℝ) : ℝ :=
  ∑ i, w i * x i

theorem continuous_coordinateEnergy {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    Continuous (coordinateEnergy w) := by
  unfold coordinateEnergy
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))

theorem coordinateEnergy_halfspace_convex {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (a : ℝ) : Convex ℝ {x | a ≤ coordinateEnergy w x} := by
  intro x hx y hy c d hc hd hcd
  change a ≤ coordinateEnergy w x at hx
  change a ≤ coordinateEnergy w y at hy
  change a ≤ coordinateEnergy w (c • x + d • y)
  have h : coordinateEnergy w (c • x + d • y) =
      c * coordinateEnergy w x + d * coordinateEnergy w y := by
    simp only [coordinateEnergy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  rw [h]
  calc
    a = c*a + d*a := by rw [← add_mul, hcd, one_mul]
    _ ≤ c * coordinateEnergy w x + d * coordinateEnergy w y :=
      add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)

theorem continuous_functional_coordinateEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
    f x = coordinateEnergy (fun i => f (Pi.single i 1)) x := by
  classical
  have h : (∑ i, x i • Pi.single i (1:ℝ)) = x := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne
      simp [Ne.symm hne]
    · simp
  calc
    f x = f (∑ i, x i • Pi.single i (1:ℝ)) := by rw [h]
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul, coordinateEnergy]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Exact finite-coordinate support characterization: an all-energy test determines a
closed convex body, rather than introducing an independent local-to-global conjecture. -/
theorem coordinate_energy_support_iff {ι : Type*} [Fintype ι]
    (S : Set (ι → ℝ)) (hs : Convex ℝ S) (hc : IsClosed S) (x : ι → ℝ) :
    x ∈ S ↔ ∀ (w : ι → ℝ) (a : ℝ),
      (∀ y ∈ S, a ≤ coordinateEnergy w y) → a ≤ coordinateEnergy w x := by
  classical
  constructor
  · exact fun hx w a h => h x hx
  · intro h
    by_contra hn
    obtain ⟨f,a,hxa,hsf⟩ := geometric_hahn_banach_point_closed hs hc hn
    let w : ι → ℝ := fun i => f (Pi.single i 1)
    have hf : ∀ y : ι → ℝ, f y = coordinateEnergy w y := continuous_functional_coordinateEnergy f
    have ha : ∀ y ∈ S, a ≤ coordinateEnergy w y := by
      intro y hy
      exact le_of_lt (hf y ▸ hsf y hy)
    have hb := h w a ha
    rw [← hf] at hb
    exact (not_lt_of_ge hb) hxa

/-- The same test only needs pure points when the mixed body is the closed convex hull. -/
theorem coordinate_energy_closed_convexHull_iff {ι : Type*} [Fintype ι]
    (P : Set (ι → ℝ)) (x : ι → ℝ) :
    x ∈ closure (convexHull ℝ P) ↔ ∀ (w : ι → ℝ) (a : ℝ),
      (∀ y ∈ P, a ≤ coordinateEnergy w y) → a ≤ coordinateEnergy w x := by
  rw [coordinate_energy_support_iff _ (convex_convexHull ℝ P).closure isClosed_closure]
  constructor
  · intro h w a hp
    apply h w a
    have hsub : convexHull ℝ P ⊆ {y | a ≤ coordinateEnergy w y} :=
      convexHull_min hp (coordinateEnergy_halfspace_convex w a)
    have hclosed : IsClosed {y | a ≤ coordinateEnergy w y} :=
      isClosed_le continuous_const (continuous_coordinateEnergy w)
    exact closure_minimal hsub hclosed
  · intro h w a hp
    apply h w a
    intro y hy
    exact hp y (subset_closure (subset_convexHull ℝ P hy))


theorem coordinateEnergy_add {ι : Type*} [Fintype ι] (w x y : ι → ℝ) :
    coordinateEnergy w (x+y) = coordinateEnergy w x + coordinateEnergy w y := by
  simp [coordinateEnergy, Pi.add_apply, mul_add, Finset.sum_add_distrib]

noncomputable def coordinateAdversary {ι : Type*} (w : ι → ℝ) (ε : ℝ) : ι → ℝ :=
  fun i => if 0 ≤ w i then -ε else ε

theorem coordinateAdversary_mem_box {ι : Type*} (w : ι → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    coordinateAdversary w ε ∈ Set.Icc (fun _ : ι => -ε) (fun _ : ι => ε) := by
  constructor <;> intro i <;> simp only [coordinateAdversary] <;> split <;> linarith

theorem coordinateAdversary_energy {ι : Type*} [Fintype ι] (w : ι → ℝ) (ε : ℝ) :
    coordinateEnergy w (coordinateAdversary w ε) = -ε * ∑ i, |w i| := by
  rw [coordinateEnergy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold coordinateAdversary
  split
  next hi => rw [abs_of_nonneg hi]; ring
  next hi => rw [abs_of_neg (lt_of_not_ge hi)]; ring

theorem coordinateEnergy_perturbation {ι : Type*} [Fintype ι]
    (w x z : ι → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (hx : ‖z-x‖ ≤ ε) :
    coordinateEnergy w z ≤ coordinateEnergy w x + ε * ∑ i, |w i| := by
  have hix := (pi_norm_le_iff_of_nonneg hε).mp hx
  have hdiff : coordinateEnergy w z - coordinateEnergy w x = ∑ i, w i*(z i-x i) := by
    simp [coordinateEnergy, mul_sub, Finset.sum_sub_distrib]
  have hsum : (∑ i, w i*(z i-x i)) ≤ ε * ∑ i, |w i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : |z i-x i| ≤ ε := by simpa [Real.norm_eq_abs] using hix i
    calc
      w i * (z i-x i) ≤ |w i * (z i-x i)| := le_abs_self _
      _ = |w i| * |z i-x i| := abs_mul _ _
      _ ≤ |w i| * ε := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
      _ = ε * |w i| := mul_comm _ _
  linarith

/-- One global approximant for every coordinate is equivalent to separate approximants
for every linear objective, when the target body is compact and convex. The precise
error is the dual ℓ¹ norm of the objective coefficients. -/
theorem coordinate_simultaneous_rounding_iff {ι : Type*} [Fintype ι]
    (S : Set (ι → ℝ)) (hcv : Convex ℝ S) (hc : IsCompact S)
    (x : ι → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    (∀ w : ι → ℝ, ∃ z ∈ S, coordinateEnergy w z ≤ coordinateEnergy w x + ε * ∑ i, |w i|) ↔
      ∃ z ∈ S, ‖z-x‖ ≤ ε := by
  classical
  constructor
  · intro h
    by_contra hn
    let B : Set (ι → ℝ) := Set.Icc (fun _ => -ε) (fun _ => ε)
    have hB : Convex ℝ B := convex_Icc _ _
    have hBc : IsCompact B := isCompact_Icc
    have hx : x ∉ S+B := by
      intro hm
      obtain ⟨z,hz,b,hb,hzb⟩ := Set.mem_add.mp hm
      apply hn
      refine ⟨z,hz,(pi_norm_le_iff_of_nonneg hε).mpr ?_⟩
      intro i
      have hxi : z i + b i = x i := congrFun hzb i
      have hlo : -ε ≤ b i := hb.1 i
      have hhi : b i ≤ ε := hb.2 i
      change ‖z i-x i‖ ≤ ε
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    obtain ⟨f,a,hfa,hsep⟩ := geometric_hahn_banach_point_closed (hcv.add hB)
      (hc.add hBc).isClosed hx
    let w : ι → ℝ := fun i => f (Pi.single i 1)
    have hf : ∀ y : ι → ℝ, f y = coordinateEnergy w y := continuous_functional_coordinateEnergy f
    obtain ⟨z,hz,hzw⟩ := h w
    let b := coordinateAdversary w ε
    have hb : b ∈ B := coordinateAdversary_mem_box w ε hε
    have hbig := hsep (z+b) (Set.mem_add.mpr ⟨z,hz,b,hb,rfl⟩)
    rw [hf, coordinateEnergy_add, coordinateAdversary_energy] at hbig
    rw [hf] at hfa
    linarith
  · rintro ⟨z,hz,hzx⟩ w
    exact ⟨z,hz,coordinateEnergy_perturbation w x z ε hε hzx⟩


noncomputable def coordinateFunctional {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    (ι → ℝ) →L[ℝ] ℝ where
  toFun := coordinateEnergy w
  map_add' := coordinateEnergy_add w
  map_smul' := by
    intro a x
    simp only [coordinateEnergy, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  cont := continuous_coordinateEnergy w

theorem coordinateFunctional_apply {ι : Type*} [Fintype ι] (w x : ι → ℝ) :
    coordinateFunctional w x = coordinateEnergy w x := rfl

theorem coordinateFunctional_norm {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    ‖coordinateFunctional w‖ = ∑ i, |w i| := by
  have hsum : 0 ≤ ∑ i, |w i| := Finset.sum_nonneg (fun i _ => abs_nonneg (w i))
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ hsum
    intro x
    have h := coordinateEnergy_perturbation w 0 x ‖x‖ (norm_nonneg _) (by simp)
    have hn := coordinateEnergy_perturbation w 0 (-x) ‖x‖ (norm_nonneg _) (by simp)
    rw [coordinateFunctional_apply, Real.norm_eq_abs, abs_le]
    have hz : coordinateEnergy w 0 = 0 := by simp [coordinateEnergy]
    rw [hz, zero_add] at h hn
    have hneg : coordinateEnergy w (-x) = -coordinateEnergy w x := by
      simp [coordinateEnergy, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [hneg] at hn
    constructor <;> linarith
  · let b := coordinateAdversary w 1
    have hb : ‖b‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr (by
      intro i
      simp only [b, coordinateAdversary]
      split <;> norm_num)
    have h := (coordinateFunctional w).le_opNorm b
    rw [coordinateFunctional_apply, coordinateAdversary_energy, Real.norm_eq_abs, neg_one_mul,
      abs_neg, abs_of_nonneg hsum] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hb (norm_nonneg (coordinateFunctional w)))

theorem coordinateFunctional_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →L[ℝ] ℝ) :
    coordinateFunctional (fun i => f (Pi.single i 1)) = f := by
  ext x
  rw [coordinateFunctional_apply, continuous_functional_coordinateEnergy f x]

/-- Native normed-space version with the exact operator norm; no coordinate-wise loss. -/
theorem functional_simultaneous_rounding_iff {ι : Type*} [Fintype ι]
    (S : Set (ι → ℝ)) (hcv : Convex ℝ S) (hc : IsCompact S)
    (x : ι → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    (∀ f : (ι → ℝ) →L[ℝ] ℝ, ∃ z ∈ S, f z ≤ f x + ε * ‖f‖) ↔
      ∃ z ∈ S, ‖z-x‖ ≤ ε := by
  classical
  rw [← coordinate_simultaneous_rounding_iff S hcv hc x ε hε]
  constructor
  · intro h w
    obtain ⟨z,hz,hf⟩ := h (coordinateFunctional w)
    refine ⟨z,hz,?_⟩
    simpa only [coordinateFunctional_apply, coordinateFunctional_norm] using hf
  · intro h f
    let w : ι → ℝ := fun i => f (Pi.single i 1)
    obtain ⟨z,hz,hf⟩ := h w
    refine ⟨z,hz,?_⟩
    have hfw : coordinateFunctional w = f := coordinateFunctional_basis f
    rw [← hfw, coordinateFunctional_apply, coordinateFunctional_apply, coordinateFunctional_norm]
    exact hf

end NextRiemannChallenge.CampaignXXIV

namespace NextRiemannChallenge.CampaignXXIV

open QuantumPCP
open scoped BigOperators Matrix

/-- Support changes never inspect the local operator. -/
def supportTerm {n k : ℕ} (e : Fin k ↪ Fin n) : LocalTerm n k :=
  ⟨e, 0⟩

abbrev MarginalFamily (n : ℕ) :=
  (k : ℕ) → (Fin k ↪ Fin n) → Matrix (QState k) (QState k) ℝ

/-- Complete cardinality-level relaxation, including all nested subregions and
all reorderings of each support. No global extendibility is assumed. -/
def CompatibleLevel {n : ℕ} (r : ℕ) (ρ : MarginalFamily n) : Prop :=
  (∀ k ≤ r, ∀ e : Fin k ↪ Fin n, (ρ k e).PosSemidef ∧ densityTrace (ρ k e) = 1) ∧
  ∀ j k : ℕ, k ≤ r → ∀ (e : Fin k ↪ Fin n) (f : Fin j ↪ Fin k),
    partialTrace (supportTerm f) (ρ k e) = ρ j (f.trans e)

abbrev MarginalCoordinates (m k : ℕ) := Fin m × QState k × QState k

noncomputable def marginalVector {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (ρ : Matrix (QState n) (QState n) ℝ) : MarginalCoordinates m k → ℝ :=
  fun i => partialTrace (as i.1) ρ i.2.1 i.2.2

noncomputable def familyVector {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (ρ : MarginalFamily n) : MarginalCoordinates m k → ℝ :=
  fun i => ρ k (as i.1).support i.2.1 i.2.2

/-- Program-independent finite-dimensional global marginal body. -/
noncomputable def marginalProjection {n k m : ℕ} (as : Fin m → LocalTerm n k) :
    Matrix (QState n) (QState n) ℝ →ₗ[ℝ] (MarginalCoordinates m k → ℝ) where
  toFun := marginalVector as
  map_add' x y := by
    funext i
    simp [marginalVector, partialTrace, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp [marginalVector, partialTrace, Matrix.smul_apply, Finset.mul_sum]

theorem marginalProjection_apply {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (ρ : Matrix (QState n) (QState n) ℝ) :
    marginalProjection as ρ = marginalVector as ρ := rfl

theorem continuous_marginalProjection {n k m : ℕ} (as : Fin m → LocalTerm n k) :
    Continuous (marginalProjection as) := by
  change Continuous (marginalVector as)
  apply continuous_pi
  intro i
  unfold marginalVector partialTrace
  exact continuous_finsetSum _ (fun z _ =>
    (continuous_apply (join (as i.1) z i.2.2)).comp
      (continuous_apply (join (as i.1) z i.2.1)))

noncomputable def marginalBody {n k m : ℕ} (as : Fin m → LocalTerm n k) :
    Set (MarginalCoordinates m k → ℝ) :=
  marginalProjection as '' densitySet (QState n)

theorem marginalBody_compact {n k m : ℕ} (as : Fin m → LocalTerm n k) :
    IsCompact (marginalBody as) :=
  (densitySet_compact (QState n)).image (continuous_marginalProjection as)

theorem marginalBody_convex {n k m : ℕ} (as : Fin m → LocalTerm n k) :
    Convex ℝ (marginalBody as) :=
  (densitySet_convex (QState n)).linear_image (marginalProjection as)

/-- Real coefficients acting on the actual matrix entries; these are exactly
linear local expectation objectives, not scalar state proxies. -/
noncomputable def hamiltonianWeights {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (i : MarginalCoordinates m k) : ℝ :=
  (as i.1).entry i.2.2 i.2.1 / (m : ℝ)

theorem hamiltonianWeights_energy {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (ρ : Matrix (QState n) (QState n) ℝ) :
    coordinateEnergy (hamiltonianWeights as) (marginalVector as ρ) =
      densityHamEnergy (List.ofFn as) ρ := by
  classical
  unfold coordinateEnergy densityHamEnergy
  simp only [Fintype.sum_prod_type, List.map_ofFn, List.sum_ofFn, List.length_ofFn,
    hamiltonianWeights, marginalVector, densityEnergy]
  simp only [Function.comp_apply, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem hamiltonianWeights_pure {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (ψ : QState n → ℝ) :
    coordinateEnergy (hamiltonianWeights as) (marginalVector as (pureDensity ψ)) =
      hamEnergy (List.ofFn as) ψ := by
  rw [hamiltonianWeights_energy, densityHamEnergy_pure]

/-- Candidate: the same error guarantee for every objective can be made
observable-independent, using one actual global mixed state. -/
def ObservableIndependentRounding {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (x : MarginalCoordinates m k → ℝ) (ε : ℝ) : Prop :=
  ∃ ρ ∈ densitySet (QState n), ‖marginalVector as ρ - x‖ ≤ ε

def ObjectiveWiseRounding {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (x : MarginalCoordinates m k → ℝ) (ε : ℝ) : Prop :=
  ∀ w : MarginalCoordinates m k → ℝ, ∃ ρ ∈ densitySet (QState n),
    coordinateEnergy w (marginalVector as ρ) ≤ coordinateEnergy w x + ε * ∑ i, |w i|

theorem observableIndependentRounding_iff {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (x : MarginalCoordinates m k → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    ObjectiveWiseRounding as x ε ↔ ObservableIndependentRounding as x ε := by
  have h := coordinate_simultaneous_rounding_iff (marginalBody as) (marginalBody_convex as)
    (marginalBody_compact as) x ε hε
  simpa [ObjectiveWiseRounding, ObservableIndependentRounding, marginalBody,
    marginalProjection_apply, Set.exists_mem_image] using h

/-- The uniform quantifier over a whole compatible level does not change
the equivalence, even when the level and supports vary with problem size. -/
theorem uniform_level_rounding_iff {n k m r : ℕ} (as : Fin m → LocalTerm n k)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (∀ σ : MarginalFamily n, CompatibleLevel r σ →
        ObjectiveWiseRounding as (familyVector as σ) ε) ↔
    (∀ σ : MarginalFamily n, CompatibleLevel r σ →
        ObservableIndependentRounding as (familyVector as σ) ε) := by
  constructor
  · intro h σ hσ
    exact (observableIndependentRounding_iff as _ ε hε).mp (h σ hσ)
  · intro h σ hσ
    exact (observableIndependentRounding_iff as _ ε hε).mpr (h σ hσ)

end NextRiemannChallenge.CampaignXXIV

namespace NextRiemannChallenge.CampaignXXIV
open QuantumPCP
open scoped BigOperators Matrix

theorem pureDensity_realDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → ℝ) (hn : normSq ψ = 1) : RealDensity (pureDensity ψ) := by
  refine ⟨?_, (pureDensity_trace ψ).trans hn⟩
  have h : pureDensity ψ = gramDensity (fun _ : Unit => ψ) := by
    ext u v
    simp [pureDensity, gramDensity]
  rw [h]
  exact gramDensity_psd _

/-- Exact trace against the frozen globally embedded operator, including for mixed states. -/
theorem partialTrace_extendedMatrix_trace {n k : ℕ} (a : LocalTerm n k)
    (ρ : Matrix (QState n) (QState n) ℝ) :
    densityEnergy a (partialTrace a ρ) = Matrix.trace (extendedMatrix a * ρ) := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  symm
  calc
    _ = ∑ p : (Outside a → Fin 2) × QState k,
          ∑ y, extendedMatrix a (join a p.1 p.2) y * ρ y (join a p.1 p.2) := by
      apply Fintype.sum_equiv (stateEquiv a)
      intro x
      simp [join]
    _ = ∑ p : (Outside a → Fin 2) × QState k,
        ∑ q : (Outside a → Fin 2) × QState k,
          extendedMatrix a (join a p.1 p.2) (join a q.1 q.2) *
            ρ (join a q.1 q.2) (join a p.1 p.2) := by
      apply Finset.sum_congr rfl
      intro p _
      apply Fintype.sum_equiv (stateEquiv a)
      intro y
      simp [join]
    _ = ∑ z : Outside a → Fin 2, ∑ u : QState k, ∑ w : Outside a → Fin 2, ∑ v : QState k,
          extendedMatrix a (join a z u) (join a w v) * ρ (join a w v) (join a z u) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro u _
      exact Fintype.sum_prod_type _
    _ = ∑ z : Outside a → Fin 2, ∑ u : QState k, ∑ v : QState k,
          (a.entry u v : ℝ) * ρ (join a z v) (join a z u) := by
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_eq_single z]
      · simp [extendedMatrix_join]
      · intro w _ hw
        simp [extendedMatrix_join, Ne.symm hw]
      · simp
    _ = _ := by
      unfold densityEnergy partialTrace
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]

theorem hamiltonian_energy_lower_iff_mixed {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (α : ℝ) :
    (∀ ψ : QState n → ℝ, normSq ψ = 1 → α ≤ hamEnergy (List.ofFn as) ψ) ↔
    (∀ ρ ∈ densitySet (QState n),
      α ≤ coordinateEnergy (hamiltonianWeights as) (marginalVector as ρ)) := by
  constructor
  · intro h ρ hρ
    change RealDensity ρ at hρ
    rw [hamiltonianWeights_energy]
    exact densityHamEnergy_psd_lower _ α h ρ hρ.1 hρ.2
  · intro h ψ hn
    rw [← hamiltonianWeights_pure]
    exact h _ (pureDensity_realDensity ψ hn)

/-- The classical finite-coordinate dual is dimension dependent only through the
explicit local matrix size; its energy test uses the full frozen Hamiltonian. -/
theorem uniform_hamiltonian_rounding {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (x : MarginalCoordinates m k → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ObjectiveWiseRounding as x ε) :
    ∃ ρ ∈ densitySet (QState n),
      ‖marginalVector as ρ - x‖ ≤ ε ∧
      densityHamEnergy (List.ofFn as) ρ ≤
        coordinateEnergy (hamiltonianWeights as) x +
          ε * ∑ i, |hamiltonianWeights as i| := by
  obtain ⟨ρ, hρ, hr⟩ := (observableIndependentRounding_iff as x ε hε).mp h
  refine ⟨ρ, hρ, hr, ?_⟩
  rw [← hamiltonianWeights_energy]
  unfold coordinateEnergy
  have hs : (∑ i, hamiltonianWeights as i * marginalVector as ρ i) -
      ∑ i, hamiltonianWeights as i * x i ≤ ε * ∑ i, |hamiltonianWeights as i| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hri : |marginalVector as ρ i - x i| ≤ ε :=
      (norm_le_pi_norm (marginalVector as ρ - x) i).trans hr
    calc
      _ = hamiltonianWeights as i * (marginalVector as ρ i - x i) := by ring
      _ ≤ |hamiltonianWeights as i * (marginalVector as ρ i - x i)| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; nlinarith [abs_nonneg (hamiltonianWeights as i)]
  linarith

/-- Arbitrary real-weight local matrix observables have the same pure and mixed
ground-energy lower bounds; no promise of an efficient optimizer is made. -/
theorem objective_gram_energy {n k m : ℕ} {J : Type*} [Fintype J]
    (as : Fin m → LocalTerm n k) (w : MarginalCoordinates m k → ℝ)
    (ψ : J → QState n → ℝ) :
    coordinateEnergy w (marginalVector as (gramDensity ψ)) =
      ∑ j, coordinateEnergy w (marginalVector as (pureDensity (ψ j))) := by
  have he : gramDensity ψ = ∑ j, pureDensity (ψ j) := by
    ext u v
    simp [gramDensity, pureDensity, Matrix.sum_apply]
  simp only [← coordinateFunctional_apply, ← marginalProjection_apply, he, map_sum]

theorem objective_pure_energy_scale {n k m : ℕ}
    (as : Fin m → LocalTerm n k) (w : MarginalCoordinates m k → ℝ)
    (ψ : QState n → ℝ) (c : ℝ) :
    coordinateEnergy w (marginalVector as (pureDensity (fun i => c * ψ i))) =
      c^2 * coordinateEnergy w (marginalVector as (pureDensity ψ)) := by
  have he : pureDensity (fun i => c * ψ i) = c^2 • pureDensity ψ := by
    ext u v
    simp [pureDensity, Matrix.smul_apply]
    ring
  simp only [← coordinateFunctional_apply, ← marginalProjection_apply, he,
    map_smul, smul_eq_mul]

theorem objective_pure_lower_iff_density_lower {n k m : ℕ}
    (as : Fin m → LocalTerm n k) (w : MarginalCoordinates m k → ℝ) (α : ℝ) :
    (∀ ψ : QState n → ℝ, normSq ψ = 1 →
      α ≤ coordinateEnergy w (marginalVector as (pureDensity ψ))) ↔
    (∀ ρ ∈ densitySet (QState n), α ≤ coordinateEnergy w (marginalVector as ρ)) := by
  constructor
  · intro h ρ hρ
    change RealDensity ρ at hρ
    obtain ⟨ψ, rfl⟩ := psd_exists_gramDensity ρ hρ.1
    have hn := hρ.2
    rw [gramDensity_trace] at hn
    have hb (v : QState n → ℝ) : α * normSq v ≤
        coordinateEnergy w (marginalVector as (pureDensity v)) := by
      by_cases hz : normSq v = 0
      · have he : v = 0 := normSq_eq_zero v hz
        subst v
        simp [hz, pureDensity, marginalVector, partialTrace, coordinateEnergy]
      · have hp : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hz)
        let c := (Real.sqrt (normSq v))⁻¹
        have hs : c^2 = (normSq v)⁻¹ := by
          dsimp [c]
          rw [inv_pow, Real.sq_sqrt hp.le]
        have hv : normSq (fun i => c * v i) = 1 := by
          unfold normSq
          simp_rw [mul_pow]
          rw [← Finset.mul_sum, hs]
          exact inv_mul_cancel₀ hz
        have hnorm := h _ hv
        rw [objective_pure_energy_scale, hs, inv_mul_eq_div] at hnorm
        exact (le_div_iff₀ hp).mp hnorm
    rw [objective_gram_energy]
    calc
      α = α * (∑ j, normSq (ψ j)) := by rw [hn,mul_one]
      _ = ∑ j, α * normSq (ψ j) := Finset.mul_sum _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hb (ψ j))
  · intro h ψ hn
    exact h _ (pureDensity_realDensity ψ hn)

/-- The exact-state version of the same law: all lower-energy tests on
normalized pure states characterize real density-matrix representability. -/
theorem exact_marginal_energy_characterization {n k m : ℕ}
    (as : Fin m → LocalTerm n k) (x : MarginalCoordinates m k → ℝ) :
    (∃ ρ ∈ densitySet (QState n), marginalVector as ρ = x) ↔
      ∀ (w : MarginalCoordinates m k → ℝ) (α : ℝ),
        (∀ ψ : QState n → ℝ, normSq ψ = 1 →
          α ≤ coordinateEnergy w (marginalVector as (pureDensity ψ))) →
        α ≤ coordinateEnergy w x := by
  have h := coordinate_energy_support_iff (marginalBody as) (marginalBody_convex as)
    (marginalBody_compact as).isClosed x
  simp only [marginalBody, Set.mem_image, marginalProjection_apply] at h
  rw [h]
  simp_rw [objective_pure_lower_iff_density_lower]
  constructor
  · intro hf w a ha
    apply hf w a
    rintro y ⟨ρ,hρ,rfl⟩
    exact ha ρ hρ
  · intro hf w a ha
    apply hf w a
    intro ρ hρ
    exact ha _ ⟨ρ,hρ,rfl⟩

theorem objective_mixed_has_pure_no_higher {n k m : ℕ}
    (as : Fin m → LocalTerm n k) (w : MarginalCoordinates m k → ℝ)
    (ρ : Matrix (QState n) (QState n) ℝ) (hρ : RealDensity ρ) :
    ∃ ψ : QState n → ℝ, normSq ψ = 1 ∧
      coordinateEnergy w (marginalVector as (pureDensity ψ)) ≤
        coordinateEnergy w (marginalVector as ρ) := by
  classical
  obtain ⟨v, rfl⟩ := psd_exists_gramDensity ρ hρ.1
  have hsum := hρ.2
  rw [gramDensity_trace] at hsum
  let e := coordinateEnergy w (marginalVector as (gramDensity v))
  by_contra hnone
  push Not at hnone
  have hpos (j : QState n) (hj : 0 < normSq (v j)) :
      e * normSq (v j) < coordinateEnergy w (marginalVector as (pureDensity (v j))) := by
    let c := (Real.sqrt (normSq (v j)))⁻¹
    have hs : c^2 = (normSq (v j))⁻¹ := by
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt hj.le]
    have hv : normSq (fun i => c * v j i) = 1 := by
      unfold normSq
      simp_rw [mul_pow]
      rw [← Finset.mul_sum, hs]
      exact inv_mul_cancel₀ hj.ne'
    have hnorm := hnone _ hv
    rw [objective_pure_energy_scale, hs, inv_mul_eq_div] at hnorm
    exact (lt_div_iff₀ hj).mp hnorm
  have hnon (j : QState n) :
      e * normSq (v j) ≤ coordinateEnergy w (marginalVector as (pureDensity (v j))) := by
    rcases (normSq_nonneg (v j)).eq_or_lt with hz | hp
    · have he := normSq_eq_zero (v j) hz.symm
      simp [he, normSq, pureDensity, marginalVector, partialTrace, coordinateEnergy]
    · exact (hpos j hp).le
  have hsome : ∃ j : QState n, 0 < normSq (v j) := by
    by_contra hh
    push Not at hh
    have hz (j : QState n) : normSq (v j) = 0 := le_antisymm (hh j) (normSq_nonneg _)
    simp [hz] at hsum
  obtain ⟨j,hj⟩ := hsome
  have hs : (∑ j, e * normSq (v j)) <
      ∑ j, coordinateEnergy w (marginalVector as (pureDensity (v j))) :=
    Finset.sum_lt_sum (fun i _ => hnon i) ⟨j, Finset.mem_univ j, hpos j hj⟩
  rw [← Finset.mul_sum, hsum, mul_one, ← objective_gram_energy] at hs
  exact lt_irrefl e hs

def PureObjectiveWiseRounding {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (x : MarginalCoordinates m k → ℝ) (ε : ℝ) : Prop :=
  ∀ w : MarginalCoordinates m k → ℝ, ∃ ψ : QState n → ℝ, normSq ψ = 1 ∧
    coordinateEnergy w (marginalVector as (pureDensity ψ)) ≤
      coordinateEnergy w x + ε * ∑ i, |w i|

theorem pureObjectiveWiseRounding_iff {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (x : MarginalCoordinates m k → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    PureObjectiveWiseRounding as x ε ↔ ObservableIndependentRounding as x ε := by
  rw [← observableIndependentRounding_iff as x ε hε]
  constructor
  · intro h w
    obtain ⟨ψ,hn,hψ⟩ := h w
    exact ⟨pureDensity ψ, pureDensity_realDensity ψ hn,hψ⟩
  · intro h w
    obtain ⟨ρ,hρ,hE⟩ := h w
    obtain ⟨ψ,hn,hψ⟩ := objective_mixed_has_pure_no_higher as w ρ hρ
    exact ⟨ψ,hn,hψ.trans hE⟩

theorem localObservable_trace {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (w : MarginalCoordinates m k → ℝ) (ρ : Matrix (QState n) (QState n) ℝ) :
    coordinateEnergy w (marginalVector as ρ) =
      ∑ j : Fin m, Matrix.trace
        (Matrix.of (fun u v : QState k => w (j,v,u)) *
          partialTrace (as j) ρ) := by
  unfold coordinateEnergy
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, marginalVector]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_comm

end NextRiemannChallenge.CampaignXXIV

namespace NextRiemannChallenge.CampaignXXIV
open QuantumPCP
open scoped BigOperators Matrix

theorem partialTrace_support_eq {n k : ℕ} (a b : LocalTerm n k)
    (h : a.support = b.support) (ρ : Matrix (QState n) (QState n) ℝ) :
    partialTrace a ρ = partialTrace b ρ := by
  cases a
  cases b
  simp only at h
  subst h
  rfl

noncomputable def zeroBasisState (n : ℕ) : QState n → ℝ := by
  classical
  exact fun u => if u = 0 then 1 else 0

theorem zeroBasis_norm (n : ℕ) : normSq (zeroBasisState n) = 1 := by
  classical
  simp [normSq, zeroBasisState, apply_ite (fun a : ℝ => a^2)]

theorem join_zero_iff {n k : ℕ} (a : LocalTerm n k)
    (z : Outside a → Fin 2) (u : QState k) :
    join a z u = 0 ↔ z = 0 ∧ u = 0 := by
  classical
  constructor
  · intro h
    constructor
    · funext i
      rw [← join_outside a z u i, h]
      rfl
    · funext i
      rw [← join_local a z u i, h]
      rfl
  · rintro ⟨rfl,rfl⟩
    funext i
    by_cases hi : i ∈ Set.range a.support
    · obtain ⟨j,rfl⟩ := hi
      exact join_local a 0 0 j
    · exact join_outside a 0 0 ⟨i,hi⟩

theorem partialTrace_zeroBasis {n k : ℕ} (a : LocalTerm n k) :
    partialTrace a (pureDensity (zeroBasisState n)) = pureDensity (zeroBasisState k) := by
  classical
  ext u v
  unfold partialTrace pureDensity zeroBasisState
  simp_rw [join_zero_iff]
  by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu,hv]

theorem compatibleLevel_nonempty (n r : ℕ) :
    ∃ σ : MarginalFamily n, CompatibleLevel r σ := by
  refine ⟨fun k _ => pureDensity (zeroBasisState k), ?_⟩
  constructor
  · intro k _ e
    exact pureDensity_realDensity _ (zeroBasis_norm k)
  · intro j k hk e f
    exact partialTrace_zeroBasis _

theorem marginal_fullLevel_extension {n k m r : ℕ}
    (as : Fin m → LocalTerm n k) (σ : MarginalFamily n)
    (hσ : CompatibleLevel r σ) (hr : n ≤ r) :
    ∃ ρ ∈ densitySet (QState n), marginalVector as ρ = familyVector as σ := by
  let ρ := σ n (Function.Embedding.refl _)
  refine ⟨ρ, hσ.1 n hr _, ?_⟩
  funext i
  unfold marginalVector familyVector
  rw [partialTrace_support_eq (as i.1) (supportTerm (as i.1).support) rfl]
  have h := hσ.2 k n hr (Function.Embedding.refl _) (as i.1).support
  have hE : (as i.1).support.trans (Function.Embedding.refl _) = (as i.1).support := by
    ext t
    rfl
  rw [hE] at h
  exact congrFun (congrFun h i.2.1) i.2.2

end NextRiemannChallenge.CampaignXXIV

namespace NextRiemannChallenge.CampaignXXIV
open QuantumPCP
open scoped BigOperators Matrix

theorem triGlobal_cast_entry (a : LocalTerm 3 2) (u v : QState 3) :
    extendedMatrix a u v = (triGlobalEntry a u v : ℝ) := by
  classical
  unfold extendedMatrix triGlobalEntry
  rw [stateEquiv_apply, stateEquiv_apply]
  change (if (fun i : Outside a => u i.val) = (fun i : Outside a => v i.val) then
    (a.entry (fun i => u (a.support i)) (fun i => v (a.support i)) : ℝ) else 0) =
    ((if ∀ i : Outside a, u i.val = v i.val then
      a.entry (fun i => u (a.support i)) (fun i => v (a.support i)) else 0 : ℚ) : ℝ)
  by_cases h : ∀ i : Outside a, u i.val = v i.val
  · have he : (fun i : Outside a => u i.val) = (fun i : Outside a => v i.val) := funext h
    rw [ite_eq_left he, ite_eq_left h]
  · have he : (fun i : Outside a => u i.val) ≠ (fun i : Outside a => v i.val) := by
      intro he
      exact h (fun i => congrFun he i)
    rw [ite_eq_right he, ite_eq_right h]
    norm_num

theorem triangle_frozen_operators_noncommuting :
    extendedMatrix tri12 * extendedMatrix tri23 ≠ extendedMatrix tri23 * extendedMatrix tri12 := by
  intro h
  apply triNoncommuting
  ext u v
  have hv := congrFun (congrFun h u) v
  simp only [Matrix.mul_apply, triGlobal_cast_entry] at hv ⊢
  exact_mod_cast hv

/-- The singlet local consistency witness fails the energy-test hypothesis:
it cannot be repaired at zero tolerance by a common mixed state. -/
theorem triangle_observable_independence_fails_zero :
    ¬ ∃ ρ ∈ densitySet (QState 3),
      marginalVector (fun j : Fin 3 => ![tri12,tri23,tri13] j) ρ =
        (fun i : MarginalCoordinates 3 2 =>
          triSingletDensity (Real.sqrt (1/2)) i.2.1 i.2.2) := by
  rintro ⟨ρ,hρ,h⟩
  apply triNoCommonExtension (Real.sqrt (1/2)) ρ hρ
  all_goals
    ext u v
  · exact congrFun h (0,u,v)
  · exact congrFun h (1,u,v)
  · exact congrFun h (2,u,v)

end NextRiemannChallenge.CampaignXXIV

namespace NextRiemannChallenge.CampaignXXIV
open QuantumPCP
open scoped BigOperators Matrix

theorem mixed_pure_ground_minimum_attained {n k m : ℕ}
    (as : Fin m → LocalTerm n k) (w : MarginalCoordinates m k → ℝ) :
    ∃ ψ : QState n → ℝ, normSq ψ = 1 ∧
      ∀ ρ ∈ densitySet (QState n),
        coordinateEnergy w (marginalVector as (pureDensity ψ)) ≤
          coordinateEnergy w (marginalVector as ρ) := by
  let f := fun ρ : Matrix (QState n) (QState n) ℝ =>
    coordinateEnergy w (marginalProjection as ρ)
  have hcont : Continuous f := (continuous_coordinateEnergy w).comp (continuous_marginalProjection as)
  have hne : (densitySet (QState n)).Nonempty :=
    ⟨pureDensity (zeroBasisState n), pureDensity_realDensity _ (zeroBasis_norm n)⟩
  obtain ⟨ρ,hρ,hmin⟩ := (densitySet_compact (QState n)).exists_isMinOn hne hcont.continuousOn
  obtain ⟨ψ,hn,hψ⟩ := objective_mixed_has_pure_no_higher as w ρ hρ
  refine ⟨ψ,hn,?_⟩
  intro σ hσ
  exact hψ.trans (hmin hσ)

theorem frozen_hamiltonian_ground_minimum_attained {n k m : ℕ}
    (as : Fin m → LocalTerm n k) :
    ∃ ψ : QState n → ℝ, normSq ψ = 1 ∧
      ∀ ρ ∈ densitySet (QState n),
        hamEnergy (List.ofFn as) ψ ≤ densityHamEnergy (List.ofFn as) ρ := by
  obtain ⟨ψ,hn,h⟩ := mixed_pure_ground_minimum_attained as (hamiltonianWeights as)
  refine ⟨ψ,hn,?_⟩
  intro ρ hρ
  rw [← hamiltonianWeights_pure, ← hamiltonianWeights_energy]
  exact h ρ hρ

end NextRiemannChallenge.CampaignXXIV
