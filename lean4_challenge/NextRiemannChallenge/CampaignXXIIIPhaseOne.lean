module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import NextRiemannChallenge.CampaignXXIIPhaseOne

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators

namespace NextRiemannChallenge.CampaignXXIII
open Matrix

def localA {R : Type*} [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  !![4, 15; 1, 4]

def localB {R : Type*} [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  !![3, 7; 2, 5]

def localC {R : Type*} [Ring R] (u v : R) : Matrix (Fin 2) (Fin 2) R :=
  !![2*v-u, v+7*u; u,v]

theorem localA_det {R : Type*} [CommRing R] : (localA : Matrix (Fin 2) (Fin 2) R).det = 1 := by
  simp [localA, Matrix.det_fin_two] ; ring

theorem localB_det {R : Type*} [CommRing R] : (localB : Matrix (Fin 2) (Fin 2) R).det = 1 := by
  simp [localB, Matrix.det_fin_two] ; ring

theorem localA_trace {R : Type*} [Ring R] : (localA : Matrix (Fin 2) (Fin 2) R).trace = 8 := by
  simp [localA, Matrix.trace, Fin.sum_univ_two] ; norm_num

theorem localB_trace {R : Type*} [Ring R] : (localB : Matrix (Fin 2) (Fin 2) R).trace = 8 := by
  simp [localB, Matrix.trace, Fin.sum_univ_two] ; norm_num

theorem localC_intertwines {R : Type*} [CommRing R] (u v : R) :
    localA * localC u v = localC u v * localB := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [localA, localB, localC, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem localC_det {R : Type*} [CommRing R] (u v : R) :
    (localC u v).det = 2*v^2 - 2*u*v - 7*u^2 := by
  simp [localC, Matrix.det_fin_two] ; ring

theorem integral_intertwiner_det (C : Matrix (Fin 2) (Fin 2) ℤ)
    (h : localA * C = C * localB) :
    C.det = 2*(C 1 1)^2 - 2*(C 1 0)*(C 1 1) - 7*(C 1 0)^2 := by
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 0
  simp [localA, localB, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1
  have hx : C 0 0 = 2*C 1 1-C 1 0 := by linarith
  have hy : C 0 1 = C 1 1+7*C 1 0 := by linarith
  rw [Matrix.det_fin_two, hx, hy] ; ring

theorem local_det_mod5_ne_one (u v : ZMod 5) :
    2*v^2-2*u*v-7*u^2 ≠ 1 := by
  fin_cases u <;> fin_cases v <;> decide

theorem local_det_mod5_ne_neg_one (u v : ZMod 5) :
    2*v^2-2*u*v-7*u^2 ≠ -1 := by
  fin_cases u <;> fin_cases v <;> decide

theorem local_pair_no_integral_unimodular_intertwiner
    (C : Matrix (Fin 2) (Fin 2) ℤ) (h : localA * C = C * localB) :
    C.det ≠ 1 ∧ C.det ≠ -1 := by
  have hd := integral_intertwiner_det C h
  constructor
  · intro hc
    rw [hc] at hd
    have H := congrArg (fun x : ℤ => (x : ZMod 5)) hd
    push_cast at H
    exact local_det_mod5_ne_one _ _ H.symm
  · intro hc
    rw [hc] at hd
    have H := congrArg (fun x : ℤ => (x : ZMod 5)) hd
    push_cast at H
    exact local_det_mod5_ne_neg_one _ _ H.symm

theorem local_pair_no_integral_unit :
    ¬ ∃ C : Matrix (Fin 2) (Fin 2) ℤ, IsUnit C ∧ localA * C = C * localB := by
  rintro ⟨C, hC, h⟩
  have hd := (Matrix.isUnit_iff_isUnit_det C).mp hC
  have hn := local_pair_no_integral_unimodular_intertwiner C h
  rcases Int.isUnit_iff.mp hd with h1 | h1
  · exact hn.1 h1
  · exact hn.2 h1

theorem local_pair_rational_intertwiner :
    ∃ C : Matrix (Fin 2) (Fin 2) ℚ, IsUnit C ∧ localA * C = C * localB := by
  refine ⟨localC 0 1, ?_, localC_intertwines 0 1⟩
  rw [Matrix.isUnit_iff_isUnit_det, localC_det]
  norm_num

theorem local_oddpart_det_coprime {N k u : ℕ} (hu : Odd u) (hN : N = 2^k*u) :
    (7*u^2+2*u-2).Coprime N := by
  have hu_pos : 0 < u := by obtain ⟨r, hr⟩ := hu; omega
  let D := 7*u^2+2*u-2
  have hD : D+2 = 7*u^2+2*u := by dsimp [D]; omega
  have hDodd : ¬ 2 ∣ D := by
    have hh : Odd (7*u^2) := (by exact ⟨3, by decide⟩ : Odd (7:ℕ)).mul (hu.pow)
    obtain ⟨r, hr⟩ := hh
    rintro ⟨v, hv⟩
    omega
  change D.Coprime N
  by_contra hh
  obtain ⟨p, hp, hpD, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
  rw [hN, hp.dvd_mul] at hpN
  rcases hpN with hp2 | hpu
  · have hpe : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2)
    exact hDodd (hpe ▸ hpD)
  · have hpSum : p ∣ 7*u^2+2*u := by
      exact Nat.dvd_add (dvd_mul_of_dvd_right (dvd_pow hpu (by decide : 2 ≠ 0)) 7)
        (dvd_mul_of_dvd_right hpu 2)
    rw [← hD] at hpSum
    have hp2 : p ∣ 2 := (Nat.dvd_add_iff_right hpD).mpr hpSum
    have hpe : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    exact hDodd (hpe ▸ hpD)

theorem local_pair_every_modulus (N : ℕ) (hN : 0 < N) :
    ∃ C : Matrix (Fin 2) (Fin 2) (ZMod N), IsUnit C ∧ localA * C = C * localB := by
  obtain ⟨k,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd (ne_of_gt hN)
  have hu_pos : 0 < u := by obtain ⟨r, hr⟩ := hu; omega
  refine ⟨localC (u : ZMod N) 1, ?_, localC_intertwines _ _⟩
  rw [Matrix.isUnit_iff_isUnit_det, localC_det]
  have hD : 2 ≤ 7*u^2+2*u := by omega
  have hunit : IsUnit (((7*u^2+2*u-2 : ℕ) : ZMod N)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (local_oddpart_det_coprime hu he)
  rw [Nat.cast_sub hD] at hunit
  push_cast at hunit
  convert hunit.neg using 1 ; ring

end NextRiemannChallenge.CampaignXXIII

namespace NextRiemannChallenge.CampaignXXIII
def localA3 {R : Type*} [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  !![4,15,0; 1,4,0; 0,0,1]

def localB3 {R : Type*} [Ring R] : Matrix (Fin 3) (Fin 3) R :=
  !![3,7,0; 2,5,0; 0,0,1]

def localBlockC {R : Type*} [Ring R] (C : Matrix (Fin 2) (Fin 2) R) (z : R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![C 0 0,C 0 1,0; C 1 0,C 1 1,0; 0,0,z]

def localTopC {R : Type*} (C : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 2) (Fin 2) R := !![C 0 0,C 0 1; C 1 0,C 1 1]

theorem localA3_det {R : Type*} [CommRing R] : (localA3 : Matrix (Fin 3) (Fin 3) R).det = 1 := by
  simp [localA3, Matrix.det_fin_three]; ring

theorem localB3_det {R : Type*} [CommRing R] : (localB3 : Matrix (Fin 3) (Fin 3) R).det = 1 := by
  simp [localB3, Matrix.det_fin_three]; ring

theorem localBlockC_det {R : Type*} [CommRing R] (C : Matrix (Fin 2) (Fin 2) R) (z : R) :
    (localBlockC C z).det = C.det*z := by
  simp [localBlockC, Matrix.det_fin_three, Matrix.det_fin_two]; ring

theorem localBlockC_intertwines {R : Type*} [Ring R] (C : Matrix (Fin 2) (Fin 2) R)
    (z : R) (h : localA * C = C * localB) :
    localA3 * localBlockC C z = localBlockC C z * localB3 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [localA, localB, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [localA3, localB3, localBlockC, Matrix.mul_apply, Fin.sum_univ_three] <;> assumption

theorem integral_block_offdiagonal (C : Matrix (Fin 3) (Fin 3) ℤ)
    (h : localA3 * C = C * localB3) :
    C 0 2 = 0 ∧ C 1 2 = 0 ∧ C 2 0 = 0 ∧ C 2 1 = 0 := by
  have h02 := congrFun (congrFun h 0) 2
  have h12 := congrFun (congrFun h 1) 2
  have h20 := congrFun (congrFun h 2) 0
  have h21 := congrFun (congrFun h 2) 1
  simp [localA3, localB3, Matrix.mul_apply, Fin.sum_univ_three] at h02 h12 h20 h21
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem integral_block_top_intertwines (C : Matrix (Fin 3) (Fin 3) ℤ)
    (h : localA3 * C = C * localB3) :
    localA * (localTopC C) = (localTopC C) * localB := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [localA3, localB3, Matrix.mul_apply, Fin.sum_univ_three] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [localTopC, localA, localB, Matrix.mul_apply, Fin.sum_univ_two] <;> assumption

theorem integral_block_intertwiner_det (C : Matrix (Fin 3) (Fin 3) ℤ)
    (h : localA3 * C = C * localB3) :
    C.det = (localTopC C).det * C 2 2 := by
  obtain ⟨h02,h12,h20,h21⟩ := integral_block_offdiagonal C h
  simp [Matrix.det_fin_three, Matrix.det_fin_two, localTopC, h02,h12,h20,h21]; ring

theorem local_block_pair_no_integral_unit :
    ¬ ∃ C : Matrix (Fin 3) (Fin 3) ℤ, IsUnit C ∧ localA3 * C = C * localB3 := by
  rintro ⟨C,hC,h⟩
  have hd := (Matrix.isUnit_iff_isUnit_det C).mp hC
  rw [integral_block_intertwiner_det C h] at hd
  have ht : IsUnit (localTopC C) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hd)
  exact local_pair_no_integral_unit ⟨_,ht,integral_block_top_intertwines C h⟩

theorem local_block_pair_every_modulus (N : ℕ) (hN : 0 < N) :
    ∃ C : Matrix (Fin 3) (Fin 3) (ZMod N), C.det = 1 ∧ localA3 * C = C * localB3 := by
  obtain ⟨C,hC,h⟩ := local_pair_every_modulus N hN
  obtain ⟨d,hd⟩ := (Matrix.isUnit_iff_isUnit_det C).mp hC
  refine ⟨localBlockC C (↑(d⁻¹) : ZMod N),?_,localBlockC_intertwines C _ h⟩
  rw [localBlockC_det, ← hd, ← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem local_block_pair_rational :
    ∃ C : Matrix (Fin 3) (Fin 3) ℚ, C.det = 1 ∧ localA3 * C = C * localB3 := by
  obtain ⟨C,hC,h⟩ := local_pair_rational_intertwiner
  obtain ⟨d,hd⟩ := (Matrix.isUnit_iff_isUnit_det C).mp hC
  refine ⟨localBlockC C (↑(d⁻¹) : ℚ),?_,localBlockC_intertwines C _ h⟩
  rw [localBlockC_det, ← hd, ← Units.val_mul, mul_inv_cancel, Units.val_one]

def localA3SL {R : Type*} [CommRing R] : Matrix.SpecialLinearGroup (Fin 3) R :=
  ⟨localA3,localA3_det⟩

def localB3SL {R : Type*} [CommRing R] : Matrix.SpecialLinearGroup (Fin 3) R :=
  ⟨localB3,localB3_det⟩

theorem local_block_SL_no_integral_conjugator :
    ¬ ∃ C : Matrix.SpecialLinearGroup (Fin 3) ℤ, localA3SL = C * localB3SL * C⁻¹ := by
  rintro ⟨C,h⟩
  have h' : (localA3SL : Matrix.SpecialLinearGroup (Fin 3) ℤ) * C = C * localB3SL := by
    rw [h, mul_assoc (C * localB3SL), inv_mul_cancel, mul_one]
  have hm := congrArg (fun D : Matrix.SpecialLinearGroup (Fin 3) ℤ =>
    (D : Matrix (Fin 3) (Fin 3) ℤ)) h'
  change localA3 * (C : Matrix (Fin 3) (Fin 3) ℤ) =
    (C : Matrix (Fin 3) (Fin 3) ℤ) * localB3 at hm
  have hu : IsUnit (C : Matrix (Fin 3) (Fin 3) ℤ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [C.property]; exact isUnit_one)
  exact local_block_pair_no_integral_unit ⟨_,hu,hm⟩

theorem local_block_SL_conjugacy_every_modulus (N : ℕ) (hN : 0 < N) :
    ∃ C : Matrix.SpecialLinearGroup (Fin 3) (ZMod N), localA3SL = C * localB3SL * C⁻¹ := by
  obtain ⟨C,hC,h⟩ := local_block_pair_every_modulus N hN
  let D : Matrix.SpecialLinearGroup (Fin 3) (ZMod N) := ⟨C,hC⟩
  have h' : localA3SL * D = D * localB3SL := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    exact congrFun (congrFun h i) j
  refine ⟨D,?_⟩
  calc
    localA3SL = (localA3SL * D) * D⁻¹ := by simp [mul_assoc]
    _ = D * localB3SL * D⁻¹ := by rw [h']

theorem local_block_SL_conjugacy_rational :
    ∃ C : Matrix.SpecialLinearGroup (Fin 3) ℚ, localA3SL = C * localB3SL * C⁻¹ := by
  obtain ⟨C,hC,h⟩ := local_block_pair_rational
  let D : Matrix.SpecialLinearGroup (Fin 3) ℚ := ⟨C,hC⟩
  have h' : localA3SL * D = D * localB3SL := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    exact congrFun (congrFun h i) j
  refine ⟨D,?_⟩
  calc
    localA3SL = (localA3SL * D) * D⁻¹ := by simp [mul_assoc]
    _ = D * localB3SL * D⁻¹ := by rw [h']

theorem localA3SL_reduce (N : ℕ) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (localA3SL (R := ℤ)) =
      localA3SL (R := ZMod N) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [localA3SL, localA3, Matrix.SpecialLinearGroup.map, Matrix.map_apply]

theorem localB3SL_reduce (N : ℕ) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (localB3SL (R := ℤ)) =
      localB3SL (R := ZMod N) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [localB3SL, localB3, Matrix.SpecialLinearGroup.map, Matrix.map_apply]

theorem local_block_SL_all_reductions_conjugate (N : ℕ) (hN : 0 < N) :
    ∃ C : Matrix.SpecialLinearGroup (Fin 3) (ZMod N),
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (localA3SL (R := ℤ)) =
        C * Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (localB3SL (R := ℤ)) * C⁻¹ := by
  rw [localA3SL_reduce, localB3SL_reduce]
  exact local_block_SL_conjugacy_every_modulus N hN

end NextRiemannChallenge.CampaignXXIII

namespace NextRiemannChallenge.CampaignXXIII
open CampaignXXII

def commonConj {I G : Type*} [Group G] (a b : I → G) : Prop :=
  ∃ g : G, ∀ i, g * a i * g⁻¹ = b i

theorem commonConj_map {I G H : Type*} [Group G] [Group H]
    (f : G →* H) {a b : I → G} (h : commonConj a b) :
    commonConj (f ∘ a) (f ∘ b) := by
  obtain ⟨g,hg⟩ := h
  exact ⟨f g,fun i => by simpa using congrArg f (hg i)⟩

theorem commonConj_obstruction {I G H : Type*} [Group G] [Group H]
    (f : G →* H) {a b : I → G} (h : ¬commonConj (f ∘ a) (f ∘ b)) :
    ¬commonConj a b := fun hc => h (commonConj_map f hc)

def tupleX : GroupSLP 3 1 := .snoc .nil (.input 0)
def tupleY : GroupSLP 3 1 := .snoc .nil (.input 1)
def tupleZYZInv : GroupSLP 3 5 :=
  .snoc (.snoc (.snoc (.snoc (.snoc .nil (.input 2))
    (.input 1)) (.mul 0 1)) (.inv 0)) (.mul 2 3)

theorem tupleZYZInv_eval {G : Type*} [Group G] (env : Fin 3 → G) :
    tupleZYZInv.eval env = env 2 * env 1 * (env 2)⁻¹ := rfl

def tupleA {G : Type*} [Group G] (env : Fin 3 → G) : Fin 2 → G :=
  ![tupleX.eval env,tupleY.eval env]
def tupleB {G : Type*} [Group G] (env : Fin 3 → G) : Fin 2 → G :=
  ![tupleX.eval env,tupleZYZInv.eval env]

theorem tuple_componentwise {G : Type*} [Group G] (env : Fin 3 → G) :
    ∀ i, ∃ g : G, g * tupleA env i * g⁻¹ = tupleB env i := by
  intro i
  fin_cases i
  · exact ⟨1, by simp [tupleA,tupleB]⟩
  · exact ⟨env 2, by rfl⟩

theorem tuple_abelian_blind {G : Type*} [CommGroup G] (env : Fin 3 → G) :
    tupleA env = tupleB env := by
  funext i
  fin_cases i
  · rfl
  · change env 1 = env 2 * env 1 * (env 2)⁻¹
    simp [mul_comm (env 2) (env 1), mul_assoc]

def permTupleEnv : Fin 3 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 1,Equiv.swap 2 3,Equiv.swap 1 3]

theorem permTuple_no_common :
    ¬ commonConj (tupleA permTupleEnv) (tupleB permTupleEnv) := by
  intro h
  obtain ⟨g,hg⟩ := h
  have hA : tupleA permTupleEnv 0 * tupleA permTupleEnv 1 =
      tupleA permTupleEnv 1 * tupleA permTupleEnv 0 := by decide
  have hB : tupleB permTupleEnv 0 * tupleB permTupleEnv 1 ≠
      tupleB permTupleEnv 1 * tupleB permTupleEnv 0 := by decide
  apply hB
  rw [← hg 0,← hg 1]
  calc
    g * tupleA permTupleEnv 0 * g⁻¹ * (g * tupleA permTupleEnv 1 * g⁻¹) =
        g * (tupleA permTupleEnv 0 * tupleA permTupleEnv 1) * g⁻¹ := by simp [mul_assoc]
    _ = g * (tupleA permTupleEnv 1 * tupleA permTupleEnv 0) * g⁻¹ := by rw [hA]
    _ = _ := by simp [mul_assoc]

theorem tupleA_natural {G H : Type*} [Group G] [Group H] (f : G →* H)
    (env : Fin 3 → G) : f ∘ tupleA env = tupleA (f ∘ env) := by
  funext i
  fin_cases i <;> simp [tupleA,GroupSLP.eval_hom]
theorem tupleB_natural {G H : Type*} [Group G] [Group H] (f : G →* H)
    (env : Fin 3 → G) : f ∘ tupleB env = tupleB (f ∘ env) := by
  funext i
  fin_cases i <;> simp [tupleB,GroupSLP.eval_hom]

theorem freeTuple_no_common :
    ¬ commonConj (tupleA (FreeGroup.of : Fin 3 → FreeGroup (Fin 3)))
      (tupleB FreeGroup.of) := by
  intro h
  have hc := commonConj_map (FreeGroup.lift permTupleEnv) h
  rw [tupleA_natural,tupleB_natural] at hc
  have he : (FreeGroup.lift permTupleEnv) ∘ FreeGroup.of = permTupleEnv := by
    funext i; simp
  rw [he] at hc
  exact permTuple_no_common hc

theorem freeTuple_all_abelian_homs {G : Type*} [CommGroup G]
    (f : FreeGroup (Fin 3) →* G) :
    f ∘ tupleA FreeGroup.of = f ∘ tupleB FreeGroup.of := by
  rw [tupleA_natural,tupleB_natural]
  exact tuple_abelian_blind (f ∘ FreeGroup.of)

/-- An explicit enumeration of words that reaches all 24 permutations. -/
def permTupleWords : Fin 24 → List (Fin 3) :=
  ![[],[0],[1],[2],[0,1],[0,2],[1,2],[2,0],[2,1],[0,1,2],[0,2,0],[0,2,1],[1,2,0],[1,2,1],[2,0,1],[0,1,2,0],[0,1,2,1],[0,2,0,1],[1,2,0,1],[2,0,1,2],[0,1,2,0,1],[0,2,0,1,2],[1,2,0,1,2],[0,1,2,0,1,2]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem permTupleWords_cover :
    ∀ σ : Equiv.Perm (Fin 4), ∃ k : Fin 24,
      ((permTupleWords k).map permTupleEnv).prod = σ := by
  decide

theorem permTupleQuotient_surjective :
    Function.Surjective (FreeGroup.lift permTupleEnv) := by
  intro σ
  obtain ⟨k,hk⟩ := permTupleWords_cover σ
  refine ⟨((permTupleWords k).map FreeGroup.of).prod, ?_⟩
  simpa [map_list_prod,List.map_map,Function.comp_def] using hk

/-- Canonical self-delimiting encoding of a table of natural numbers. -/
def encodePermNatTable : List ℕ → List Bool
  | [] => []
  | a::as => encodeNatBinary a ++ encodePermNatTable as

theorem encodePermNatTable_injective : Function.Injective encodePermNatTable := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons b bs =>
      have hh := congrArg List.length h
      simp [encodePermNatTable,encodeNatBinary_length] at hh
      omega
  | cons a as ih =>
    intro b h
    cases b with
    | nil =>
      have hh := congrArg List.length h
      simp [encodePermNatTable,encodeNatBinary_length] at hh
    | cons b bs =>
      obtain ⟨hab,hrest⟩ := encodeNatBinary_prefix a b
        (encodePermNatTable as) (encodePermNatTable bs) h
      rw [hab,ih hrest]

theorem encodePermNatTable_bound (xs : List ℕ) (b : ℕ)
    (h : ∀ x ∈ xs, x.size ≤ b) :
    (encodePermNatTable xs).length ≤ xs.length * (2*b+1) := by
  induction xs with
  | nil => simp [encodePermNatTable]
  | cons a as ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ as, x.size ≤ b := fun x hx => h x (by simp [hx])
    have hi := ih ht
    simp only [encodePermNatTable,List.length_append,encodeNatBinary_length,List.length_cons]
    rw [Nat.add_mul]
    omega

def permutationCertificateTable {n m : ℕ} (env : Fin n → Equiv.Perm (Fin m)) : List ℕ :=
  List.ofFn fun i : Fin (n*m) =>
    ((env (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2).val

def permutationCertificateTape {n m : ℕ} (env : Fin n → Equiv.Perm (Fin m)) : List Bool :=
  encodeNatBinary m ++ encodePermNatTable (permutationCertificateTable env)

theorem permutationCertificateTape_injective {n m : ℕ} :
    Function.Injective (@permutationCertificateTape n m) := by
  intro a b h
  unfold permutationCertificateTape at h
  have hh := (encodeNatBinary_prefix m m _ _ h).2
  have ht := encodePermNatTable_injective hh
  funext i
  apply Equiv.ext
  intro j
  apply Fin.ext
  have hhf := List.ofFn_injective ht
  have hv := congrFun hhf (finProdFinEquiv (i,j))
  simpa using hv

theorem permutationCertificateTape_length {n m : ℕ} (env : Fin n → Equiv.Perm (Fin m)) :
    (permutationCertificateTape env).length ≤
      (2*m.size+1) + n*m*(2*m.size+1) := by
  unfold permutationCertificateTape
  rw [List.length_append,encodeNatBinary_length]
  apply Nat.add_le_add_left
  have hb : ∀ x ∈ permutationCertificateTable env, x.size ≤ m.size := by
    intro x hx
    rcases List.mem_ofFn.mp hx with ⟨i,hi⟩
    rw [← hi]
    exact Nat.size_le_size (Nat.le_of_lt (Fin.isLt _))
  simpa [permutationCertificateTable] using encodePermNatTable_bound _ m.size hb

end NextRiemannChallenge.CampaignXXIII

namespace NextRiemannChallenge.CampaignXXIII

open NextRiemannChallenge.CampaignXXII

abbrev Row (n : ℕ) := Fin n → ℤ
abbrev KernelMatrix (n : ℕ) := Fin n → Fin n → ℤ

def rowProduct {n : ℕ} (a : Row n) (K : KernelMatrix n) : Row n :=
  fun j => ∑ i, a i * K i j

def pivUpdate {n : ℕ} (v : Row n) (K : KernelMatrix n) (j : Fin n) :
    KernelMatrix n :=
  fun i k => v j * K i k - K i j * v k

def KernelCert {n : ℕ} (L : List (Row n)) (D : ℤ) (K : KernelMatrix n) : Prop :=
  D ≠ 0 ∧
  (∀ a ∈ L, ∀ j, rowProduct a K j = 0) ∧
  (∀ (R : Type) [CommRing R] (x : Fin n → R),
     (∀ a ∈ L, ∑ i, (a i : R) * x i = 0) →
     ∀ i, ∑ j, (K i j : R) * x j = (D : R) * x i)

theorem rowProduct_update {n : ℕ} (a v : Row n) (K : KernelMatrix n)
    (j k : Fin n) :
    rowProduct a (pivUpdate v K j) k =
      v j * rowProduct a K k - rowProduct a K j * v k := by
  simp only [rowProduct, pivUpdate]
  calc
    _ = ∑ i, (v j * (a i * K i k) - (a i * K i j) * v k) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]

theorem kernelCert_nil (n : ℕ) :
    KernelCert ([] : List (Row n)) 1 (fun i j => if i = j then 1 else 0) := by
  refine ⟨by norm_num, by simp, ?_⟩
  intro R _ x _ i
  classical
  simp [Int.cast_ite, Finset.sum_ite_eq]

theorem kernelCert_cons_zero {n : ℕ} {L : List (Row n)} {D : ℤ}
    {K : KernelMatrix n} (h : KernelCert L D K) (a : Row n)
    (hz : ∀ j, rowProduct a K j = 0) : KernelCert (a :: L) D K := by
  refine ⟨h.1, ?_, ?_⟩
  · intro b hb j
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hz j
    · exact h.2.1 b hb j
  · intro R _ x hx
    exact h.2.2 R x (fun b hb => hx b (List.mem_cons_of_mem a hb))

theorem kernelCert_cons_pivot {n : ℕ} {L : List (Row n)} {D : ℤ}
    {K : KernelMatrix n} (h : KernelCert L D K) (a : Row n) (j : Fin n)
    (hj : rowProduct a K j ≠ 0) :
    KernelCert (a :: L) (rowProduct a K j * D)
      (pivUpdate (rowProduct a K) K j) := by
  refine ⟨mul_ne_zero hj h.1, ?_, ?_⟩
  · intro b hb k
    simp only [List.mem_cons] at hb
    rw [rowProduct_update]
    rcases hb with rfl | hb
    · ring
    · rw [h.2.1 b hb k, h.2.1 b hb j]
      ring
  · intro R _ x hx i
    have hK := h.2.2 R x (fun b hb => hx b (List.mem_cons_of_mem a hb))
    have hv : ∑ k, (rowProduct a K k : R) * x k = 0 := by
      calc
        _ = ∑ k, ∑ j, (a j : R) * ((K j k : R) * x k) := by
          apply Finset.sum_congr rfl
          intro k _
          simp only [rowProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
        _ = ∑ j, ∑ k, (a j : R) * ((K j k : R) * x k) := Finset.sum_comm
        _ = ∑ j, (a j : R) * ((D : R) * x j) := by
          simp only [← Finset.mul_sum, hK]
        _ = (D : R) * ∑ j, (a j : R) * x j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by rw [hx a (List.mem_cons_self), mul_zero]
    simp only [pivUpdate, Int.cast_sub, Int.cast_mul]
    calc
      _ = ∑ k, ((rowProduct a K j : R) * ((K i k : R) * x k) -
          (K i j : R) * ((rowProduct a K k : R) * x k)) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hK, hv]
        ring

theorem kernelCert_exists {n : ℕ} (L : List (Row n)) :
    ∃ D K, KernelCert L D K := by
  induction L with
  | nil => exact ⟨1, _, kernelCert_nil n⟩
  | cons a L ih =>
    obtain ⟨D,K,h⟩ := ih
    by_cases hz : ∀ j, rowProduct a K j = 0
    · exact ⟨D,K,kernelCert_cons_zero h a hz⟩
    · push Not at hz
      obtain ⟨j,hj⟩ := hz
      exact ⟨_,_,kernelCert_cons_pivot h a j hj⟩


def pivotBudget (n : ℕ) : ℕ := n * (2*n+1) + n*n*3 + 1

theorem bank_pivot {n s : ℕ} (c : IntSLP s) (a : Row n) (K : KernelMatrix n)
    (D : ℤ) (j : Fin n)
    (ha : ∀ i, Available c (a i))
    (hK : ∀ i k, Available c (K i k))
    (hD : Available c D) :
    ∃ (t : ℕ) (e : IntSLP t), t ≤ s+pivotBudget n ∧ BankExt c e ∧
       Available e (rowProduct a K j * D) ∧
       ∀ i k, Available e (pivUpdate (rowProduct a K) K j i k) := by
  classical
  obtain ⟨u,b,hcb,hv,hu⟩ := bank_extendFin c (rowProduct a K) (2*n+1) (by
    intro v f i hcf
    obtain ⟨t,e,ht,hfe,hout⟩ := bank_dot f a (fun k => K k i)
      (fun k => hcf _ (ha k)) (fun k => hcf _ (hK k i))
    exact ⟨t,e,hfe,hout,by omega⟩)
  obtain ⟨v,f,hbf,hf,hv'⟩ := bank_extendFinset b
    (Finset.univ : Finset (Fin n × Fin n))
    (fun ik => pivUpdate (rowProduct a K) K j ik.1 ik.2) 3 (by
      intro w g ik _ hbg
      have hcg := hcb.trans hbg
      obtain ⟨g1,hgg1,h1⟩ := bank_mul g (hbg _ (hv j)) (hcg _ (hK ik.1 ik.2))
      obtain ⟨g2,h12,h2⟩ := bank_mul g1 (hgg1 _ (hcg _ (hK ik.1 j)))
        (hgg1 _ (hbg _ (hv ik.2)))
      obtain ⟨g3,h23,h3⟩ := bank_sub g2 (h12 _ h1) h2
      exact ⟨w+1+1+1,g3,hgg1.trans (h12.trans h23),h3,by omega⟩)
  obtain ⟨e,hfe,hout⟩ := bank_mul f (hbf _ (hv j)) (hbf _ (hcb _ hD))
  refine ⟨v+1,e,?_,hcb.trans (hbf.trans hfe),hout,?_⟩
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hv'
    unfold pivotBudget
    omega
  · intro i k
    exact hfe _ (hf (i,k) (by simp))

theorem bank_kernelCert {n s : ℕ} (L : List (Row n)) (c : IntSLP s)
    (hL : ∀ a ∈ L, ∀ i, Available c (a i)) (hz : Available c 0) :
    ∃ (D : ℤ) (K : KernelMatrix n) (t : ℕ) (e : IntSLP t),
      t ≤ s+L.length*pivotBudget n ∧ BankExt c e ∧ KernelCert L D K ∧
      Available e D ∧ ∀ i k, Available e (K i k) := by
  induction L with
  | nil =>
    refine ⟨1,(fun i j => if i=j then 1 else 0),s,c,by simp,
      BankExt.refl c,kernelCert_nil n,bank_one c,?_⟩
    intro i k
    change Available c (if i = k then 1 else 0)
    split
    · exact bank_one c
    · exact hz
  | cons a L ih =>
    obtain ⟨D,K,t,e,ht,hce,hcert,hD,hK⟩ := ih
      (fun b hb i => hL b (List.mem_cons_of_mem a hb) i)
    by_cases hv : ∀ j, rowProduct a K j = 0
    · refine ⟨D,K,t,e,?_,hce,kernelCert_cons_zero hcert a hv,hD,hK⟩
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · push Not at hv
      obtain ⟨j,hj⟩ := hv
      obtain ⟨u,f,hu,hef,hD',hK'⟩ := bank_pivot e a K D j
        (fun i => hce _ (hL a (by simp) i)) hK hD
      refine ⟨_,_,u,f,?_,hce.trans hef,kernelCert_cons_pivot hcert a j hj,hD',hK'⟩
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega


theorem kernelCert_image_integral {n : ℕ} {L : List (Row n)} {D : ℤ}
    {K : KernelMatrix n} (h : KernelCert L D K) (z : Fin n → ℤ) :
    ∀ a ∈ L, ∑ i, a i * (∑ j, K i j * z j) = 0 := by
  intro a ha
  calc
    _ = ∑ i, ∑ j, (a i * K i j) * z j := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ j, ∑ i, (a i * K i j) * z j := Finset.sum_comm
    _ = ∑ j, rowProduct a K j * z j := by
      simp only [rowProduct, Finset.sum_mul]
    _ = 0 := by simp [h.2.1 a ha]

theorem kernelCert_image_mod {n p : ℕ} {L : List (Row n)} {D : ℤ}
    {K : KernelMatrix n} (h : KernelCert L D K) (x : Fin n → ZMod p)
    (hx : ∀ a ∈ L, ∑ i, (a i : ZMod p) * x i = 0) (hp : p ≠ 0) :
    ∃ z : Fin n → ℤ, (∀ a ∈ L, ∑ i, a i * z i = 0) ∧
      ∀ i, (z i : ZMod p) = (D : ZMod p) * x i := by
  let _ : NeZero p := ⟨hp⟩
  let w : Fin n → ℤ := fun i => (x i).val
  have hw (i : Fin n) : (w i : ZMod p) = x i := by
    simp [w]
  refine ⟨fun i => ∑ j, K i j * w j, kernelCert_image_integral h w, ?_⟩
  intro i
  simp only [Int.cast_sum, Int.cast_mul, hw]
  exact h.2.2 (ZMod p) x hx i

end NextRiemannChallenge.CampaignXXIII

namespace NextRiemannChallenge.CampaignXXIII

open scoped BigOperators
open Matrix
open NextRiemannChallenge.CampaignXXII

abbrev SqMat (d : ℕ) (R : Type) := Matrix (Fin d) (Fin d) R

/-- Invertible intertwiner, i.e. GL-conjugacy over a field.
For integer matrices the analogous global predicate requires a unit determinant,
not just a nonzero determinant. -/
def MatrixTupleConj {d : ℕ} {ι R : Type} [CommRing R]
    (A B : ι → SqMat d R) : Prop :=
  ∃ T : SqMat d R, IsUnit T.det ∧ ∀ i, A i*T = T*B i

def reshape {d : ℕ} {R : Type} (x : Fin (d*d) → R) : SqMat d R :=
  fun i j => x (finProdFinEquiv (i,j))

def flatten {d : ℕ} {R : Type} (M : SqMat d R) : Fin (d*d) → R :=
  fun k => M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem reshape_flatten {d : ℕ} {R : Type} (M : SqMat d R) :
    reshape (flatten M) = M := by
  ext i j
  simp [reshape,flatten]

theorem flatten_reshape {d : ℕ} {R : Type} (x : Fin (d*d) → R) :
    flatten (reshape x) = x := by
  funext k
  change x ((finProdFinEquiv : Fin d × Fin d ≃ Fin (d*d)) (finProdFinEquiv.symm k)) = x k
  rw [Equiv.apply_symm_apply]

/-- One exact coefficient row of the homogeneous intertwiner equations. -/
def interRow {d : ℕ} (A B : SqMat d ℤ) (i j : Fin d) : Fin (d*d) → ℤ :=
  fun k => (if (finProdFinEquiv.symm k).2 = j then A i (finProdFinEquiv.symm k).1 else 0) -
      (if (finProdFinEquiv.symm k).1 = i then B (finProdFinEquiv.symm k).2 j else 0)

theorem interRow_dot {d : ℕ} {R : Type} [CommRing R] (f : ℤ →+* R)
    (A B : SqMat d ℤ) (i j : Fin d) (x : Fin (d*d) → R) :
    (∑ k, f (interRow A B i j k)*x k) =
      ((f.mapMatrix A)*reshape x - reshape x*(f.mapMatrix B)) i j := by
  classical
  rw [← Fintype.sum_equiv (finProdFinEquiv : Fin d × Fin d ≃ Fin (d*d))
      (fun kl => f (interRow A B i j (finProdFinEquiv kl))*x (finProdFinEquiv kl))
      (fun k => f (interRow A B i j k)*x k) (fun _ => rfl)]
  simp only [interRow,Equiv.symm_apply_apply,map_sub,sub_mul,Finset.sum_sub_distrib]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Matrix.sub_apply,Matrix.mul_apply,reshape,RingHom.mapMatrix_apply,Matrix.map_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    simp [apply_ite,ite_mul]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp [apply_ite,ite_mul,mul_comm]

/-- The actual ordered coefficient rows, one per tuple member and matrix entry. -/
noncomputable def interRows {d t : ℕ} (A B : Fin t → SqMat d ℤ) :
    List (Fin (d*d) → ℤ) :=
  (Finset.univ : Finset (Fin t × Fin d × Fin d)).toList.map
    (fun ij => interRow (A ij.1) (B ij.1) ij.2.1 ij.2.2)

theorem interRows_length {d t : ℕ} (A B : Fin t → SqMat d ℤ) :
    (interRows A B).length = t*d*d := by
  simp [interRows,Fintype.card_prod,mul_assoc]

theorem interRows_kernel_iff {d t : ℕ} {R : Type} [CommRing R] (f : ℤ →+* R)
    (A B : Fin t → SqMat d ℤ) (x : Fin (d*d) → R) :
    (∀ r ∈ interRows A B, ∑ k, f (r k)*x k = 0) ↔
       ∀ j, f.mapMatrix (A j)*reshape x = reshape x*f.mapMatrix (B j) := by
  classical
  constructor
  · intro h a
    ext i j
    have hm : interRow (A a) (B a) i j ∈ interRows A B := by
      simp [interRows]
    have he := h _ hm
    rw [interRow_dot] at he
    exact sub_eq_zero.mp he
  · intro h r hr
    obtain ⟨⟨a,i,j⟩,_,rfl⟩ := List.mem_map.mp hr
    rw [interRow_dot,h a,sub_self]
    rfl

end NextRiemannChallenge.CampaignXXIII

namespace NextRiemannChallenge.CampaignXXIII

open scoped BigOperators
open Matrix
open NextRiemannChallenge.CampaignXXII

/-- A nonconjugate rational tuple remains nonconjugate over every prime
field avoiding the nonzero integer scale of the kernel certificate.
Lift a finite-field vector to integer coordinates, apply the INTEGER
kernel map, and reduce its zero determinant back. No polynomial
evaluation over a finite field is mistaken for a polynomial identity. -/
theorem kernelCert_nonconjugacy_transfer {d t : ℕ}
    (A B : Fin t → SqMat d ℤ)
    (hn : ¬ MatrixTupleConj (fun i => (Int.castRingHom ℚ).mapMatrix (A i))
       (fun i => (Int.castRingHom ℚ).mapMatrix (B i)))
    (D : ℤ) (K : KernelMatrix (d*d)) (hc : KernelCert (interRows A B) D K)
    (p : ℕ) (hp : p.Prime) (hd : ¬ (p:ℤ) ∣ D) :
    ¬ MatrixTupleConj (fun i => (Int.castRingHom (ZMod p)).mapMatrix (A i))
       (fun i => (Int.castRingHom (ZMod p)).mapMatrix (B i)) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rintro ⟨T,hunit,hT⟩
  let x := flatten T
  have hx : ∀ r ∈ interRows A B, ∑ k, (r k : ZMod p)*x k = 0 := by
    apply (interRows_kernel_iff (Int.castRingHom (ZMod p)) A B x).mpr
    simpa [x,reshape_flatten] using hT
  obtain ⟨y,hy,hmod⟩ := kernelCert_image_mod hc x hx hp.ne_zero
  have hyq : ∀ r ∈ interRows A B, ∑ k, (r k : ℚ)*(y k : ℚ) = 0 := by
    intro r hr
    exact_mod_cast hy r hr
  have hIntDet : (reshape y).det = 0 := by
    by_contra hne
    apply hn
    refine ⟨reshape (fun i => (y i:ℚ)),?_,?_⟩
    · apply isUnit_iff_ne_zero.mpr
      intro hq
      apply hne
      have hmat : (Int.castRingHom ℚ).mapMatrix (reshape y) =
          reshape (fun i => (y i:ℚ)) := by rfl
      rw [← hmat,← RingHom.map_det] at hq
      exact Int.cast_injective (α:=ℚ) (hq.trans (map_zero (Int.castRingHom ℚ)).symm)
    · exact (interRows_kernel_iff (Int.castRingHom ℚ) A B (fun i => (y i:ℚ))).mp hyq
  have hmat : (Int.castRingHom (ZMod p)).mapMatrix (reshape y) =
      (D:ZMod p) • T := by
    ext i j
    change (y (finProdFinEquiv (i,j)) : ZMod p) = _
    rw [hmod]
    simp [x,flatten,smul_eq_mul]
  have hzero : ((D:ZMod p) • T).det = 0 := by
    rw [← hmat,← RingHom.map_det,hIntDet,map_zero]
  rw [Matrix.det_smul] at hzero
  have hD : (D:ZMod p) ≠ 0 := fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp h)
  exact (isUnit_iff_ne_zero.mp hunit) ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hD))

/-- Resource compilation of the actual integer intertwiner rows using the
frozen inverse-aware matrix bank from Round LXXIII. -/
theorem group_interRows_bank {n d s t k : ℕ} (env : Fin n → SLInt d)
    (base : IntSLP k) (h1 : MatrixBank base (1 : SLInt d))
    (hgen : ∀ i, MatrixBank base (env i)) (c : GroupSLP n s)
    (u v : Fin t → Fin s) :
    ∃ (l : ℕ) (w : IntSLP l), l ≤ k+2*d*d*(2*d+1)*s+1+(t*d*d)*(d*d) ∧
      Available w 0 ∧ ∀ r ∈ interRows
        (fun i => ((c.registers (G:=SLInt d) env (u i)) : SqMat d ℤ))
        (fun i => ((c.registers (G:=SLInt d) env (v i)) : SqMat d ℤ)),
        ∀ j, Available w (r j) := by
  classical
  obtain ⟨l,b,hl,he,hbank⟩ := groupSLP_scalarBank env base h1 hgen c
  obtain ⟨b',hb',hz⟩ := bank_sub b (bank_one b) (bank_one b)
  have hz' : Available b' 0 := by simpa using hz
  let A : Fin t → SqMat d ℤ := fun i => c.registers (G:=SLInt d) env (u i)
  let B : Fin t → SqMat d ℤ := fun i => c.registers (G:=SLInt d) env (v i)
  let vals : (Fin t × Fin d × Fin d) × Fin (d*d) → ℤ :=
    fun z => interRow (A z.1.1) (B z.1.1) z.1.2.1 z.1.2.2 z.2
  obtain ⟨q,w,hew,hvals,hq⟩ := bank_extendFinset b'
    (Finset.univ : Finset ((Fin t × Fin d × Fin d) × Fin (d*d))) vals 1 (by
      intro m e z _ he'
      have hh := hb'.trans he'
      have hzero := he' _ hz'
      have hA : Available e (if (finProdFinEquiv.symm z.2).2 = z.1.2.2 then
          A z.1.1 z.1.2.1 (finProdFinEquiv.symm z.2).1 else 0) := by
        split
        · exact hh _ ((hbank (u z.1.1) _ _).1)
        · exact hzero
      have hB : Available e (if (finProdFinEquiv.symm z.2).1 = z.1.2.1 then
          B z.1.1 (finProdFinEquiv.symm z.2).2 z.1.2.2 else 0) := by
        split
        · exact hh _ ((hbank (v z.1.1) _ _).1)
        · exact hzero
      obtain ⟨out,hout,hval⟩ := bank_sub e hA hB
      exact ⟨m+1,out,hout,hval,le_rfl⟩)
  refine ⟨q,w,?_,hew _ hz',?_⟩
  · simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.mul_one] at hq
    rw [← Nat.mul_assoc t d d] at hq
    omega
  · intro r hr j
    obtain ⟨⟨a,i,k⟩,_,rfl⟩ := List.mem_map.mp hr
    exact hvals ((a,i,k),j) (by simp)

end NextRiemannChallenge.CampaignXXIII

namespace NextRiemannChallenge.CampaignXXIII

open NextRiemannChallenge.CampaignXXII
open Matrix

def groupTuple {n d s t : ℕ} {R : Type} [CommRing R]
    (env : Fin n → Matrix.SpecialLinearGroup (Fin d) R)
    (c : GroupSLP n s) (u : Fin t → Fin s) : Fin t → SqMat d R :=
  fun i => (c.registers (G:=Matrix.SpecialLinearGroup (Fin d) R) env (u i)).val

def SingleMatrixConj {d : ℕ} {R : Type} [CommRing R] (A B : SqMat d R) : Prop :=
  ∃ T : SqMat d R, IsUnit T.det ∧ A*T = T*B

/-- A genuinely simultaneous rational GL-orbit condition, with
individually conjugate and distinct components, no integral-genus claim.
The cost includes the length of the tuple as well as the shared DAG. -/
noncomputable def RationalOrbitEscape : Prop := by
  classical
  exact ∀ (d n : ℕ) (env : Fin n → SLInt d) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (s t : ℕ) (c : GroupSLP n s) (u v : Fin t → Fin s),
      let A := groupTuple ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)) ∘ env) c u
      let B := groupTuple ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)) ∘ env) c v
      2 ≤ t → Function.Injective A → Function.Injective B →
      (∀ i, SingleMatrixConj (A i) (B i)) →
      ¬ MatrixTupleConj A B →
      ∀ X : ℝ, 2 ≤ X →
        Real.exp (C*(Real.log ((s+t:ℕ)+2))^(2+ε)) ≤ X →
        (dyadicPrimes X).card ≤ 2*((dyadicPrimes X).filter
          (fun p => ¬ MatrixTupleConj
            (groupTuple (congruenceMap d p ∘ env) c u)
            (groupTuple (congruenceMap d p ∘ env) c v))).card

theorem groupTuple_map {n d s t : ℕ} {R : Type} [CommRing R]
    (f : ℤ →+* R) (env : Fin n → SLInt d) (c : GroupSLP n s) (u : Fin t → Fin s) :
    groupTuple (Matrix.SpecialLinearGroup.map f ∘ env) c u =
      fun i => f.mapMatrix (groupTuple env c u i) := by
  funext i
  unfold groupTuple
  rw [← c.registers_hom (Matrix.SpecialLinearGroup.map f) env]
  rfl

/-- Native scalar certificate for all primes outside one bad integer,
at affine cost in shared gate count plus number of tuple comparisons. -/
theorem orbit_scalar_certificate {d n s t k : ℕ} (env : Fin n → SLInt d)
    (base : IntSLP k) (h1 : MatrixBank base (1 : SLInt d))
    (hgen : ∀ i, MatrixBank base (env i)) (c : GroupSLP n s) (u v : Fin t → Fin s)
    (hn : ¬ MatrixTupleConj
      (groupTuple (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) ∘ env) c u)
      (groupTuple (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) ∘ env) c v)) :
    ∃ (l : ℕ) (w : IntSLP l),
      l ≤ k+2*d*d*(2*d+1)*s+2+(t*d*d)*(d*d+pivotBudget (d*d)) ∧ w.eval ≠ 0 ∧
      ∀ p : ℕ, p.Prime → ¬ (p:ℤ)∣w.eval →
        ¬ MatrixTupleConj (groupTuple (congruenceMap d p ∘ env) c u)
          (groupTuple (congruenceMap d p ∘ env) c v) := by
  classical
  obtain ⟨a,b,ha,hz,hrows⟩ := group_interRows_bank env base h1 hgen c u v
  let A := groupTuple env c u
  let B := groupTuple env c v
  obtain ⟨D,K,q,e,hq,_,hc,hD,_⟩ := bank_kernelCert (interRows A B) b hrows hz
  obtain ⟨w,_,hw⟩ := bank_eval e hD
  refine ⟨q+1,w,?_,by simpa [hw] using hc.1,?_⟩
  · rw [interRows_length] at hq
    simp only [Nat.mul_add] at *
    omega
  · intro p hp hnd
    rw [hw] at hnd
    rw [congruenceMap,groupTuple_map,groupTuple_map]
    rw [groupTuple_map,groupTuple_map] at hn
    exact kernelCert_nonconjugacy_transfer A B hn D K hc p hp hnd

theorem qlpe_implies_rationalOrbitEscape (h : QLPE) : RationalOrbitEscape := by
  classical
  intro d n env ε hε
  obtain ⟨k,b,h1,hgen⟩ := matrixBank_initial env
  obtain ⟨C,hC,hQ⟩ := qlpe_half_nondivisors h ε hε
  let M := k+2*d*d*(2*d+1)+2+d*d*(d*d+pivotBudget (d*d))
  let K := Real.log ((M:ℝ)+2)/Real.log 2+1
  refine ⟨C*K^(2+ε),?_,?_⟩
  · apply mul_pos hC
    apply Real.rpow_pos_of_pos
    dsimp [K]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogM : 0 ≤ Real.log ((M:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) M])
    positivity
  · intro s t c u v
    dsimp only
    intro _ _ _ _ hn X hX hT
    obtain ⟨l,w,hl,hne,hsep⟩ := orbit_scalar_certificate env b h1 hgen c u v hn
    have hbound : l ≤ M*((s+t)+1) := by
      dsimp [M]
      -- each nonnegative fixed per-gate coefficient is paid at most s+t times.
      have h₁ := Nat.mul_le_mul_left (2*d*d*(2*d+1)) (show s ≤ s+t by omega)
      have h₂ := Nat.mul_le_mul_left (d*d*(d*d+pivotBudget (d*d))) (show t ≤ s+t by omega)
      have hel : t*d*d*(d*d+pivotBudget (d*d)) =
          (d*d*(d*d+pivotBudget (d*d)))*t := by ring
      rw [hel] at hl
      simp only [Nat.mul_succ,Nat.add_mul] at *
      omega
    have hthreshold := (gate_threshold_transport M (s+t) l hbound ε C hε hC).trans hT
    have hh := (hQ l w hne X hX hthreshold).1
    have hsub : (dyadicPrimes X).filter (fun (p:ℕ) => ¬ (p:ℤ)∣w.eval) ⊆
        (dyadicPrimes X).filter (fun p => ¬ MatrixTupleConj
          (groupTuple (congruenceMap d p ∘ env) c u)
          (groupTuple (congruenceMap d p ∘ env) c v)) := by
      intro p hp
      obtain ⟨hp,hnd⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp,hsep p ((dyadicPrimes_mem_iff X (by linarith) p).mp hp).1 hnd⟩
    exact hh.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

end NextRiemannChallenge.CampaignXXIII

namespace NextRiemannChallenge.CampaignXXIII

open NextRiemannChallenge.CampaignXXII
open Matrix
open scoped BigOperators

def transvection {R : Type} [CommRing R] (a : R) : SqMat 3 R := (embedE a : SL3 R)

theorem transvection_add {R : Type} [CommRing R] (a b : R) :
    transvection a * transvection b = transvection (a+b) := by
  exact congrArg Subtype.val (embedE_mul a b)

theorem transvection_injective {R : Type} [CommRing R] :
    Function.Injective (@transvection R _) := by
  intro a b h
  have he := congrArg (fun M : SqMat 3 R => M 0 1) h
  simpa [transvection,embedE] using he

theorem transvection_single_conj (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    SingleMatrixConj (transvection a) (transvection b) := by
  refine ⟨Matrix.diagonal ![a,b,1],?_,?_⟩
  · rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_succ,ha,hb]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transvection,embedE,Matrix.mul_apply,Matrix.diagonal_apply,mul_comm]

/-- Both tuples have distinct entries over Q. Every component is individually
similar, but the relation second=first*first obstructs simultaneous similarity. -/
def orbitPairA {R : Type} [CommRing R] : Fin 2 → SqMat 3 R :=
  ![transvection 1,transvection 2]

def orbitPairB {R : Type} [CommRing R] (a : R) : Fin 2 → SqMat 3 R :=
  ![transvection 1,transvection (2+a*a)]

theorem orbitPairA_injective : Function.Injective (orbitPairA (R:=ℚ)) := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · have he := transvection_injective h
    norm_num at he
  · have he := transvection_injective h
    norm_num at he
  · rfl

theorem orbitPairB_injective (a : ℚ) : Function.Injective (orbitPairB a) := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · have he : (1:ℚ)=2+a*a := transvection_injective h
    nlinarith [sq_nonneg a]
  · have he : (2:ℚ)+a*a=1 := transvection_injective h
    nlinarith [sq_nonneg a]
  · rfl

theorem orbitPair_componentwise_conj (a : ℚ) :
    ∀ i, SingleMatrixConj (orbitPairA i) (orbitPairB a i) := by
  intro i
  fin_cases i
  · exact transvection_single_conj 1 1 (by norm_num) (by norm_num)
  · exact transvection_single_conj 2 (2+a*a) (by norm_num) (by nlinarith [sq_nonneg a])

theorem orbitPair_conj_iff {R : Type} [Field R] (a : R) :
    MatrixTupleConj orbitPairA (orbitPairB a) ↔ a=0 := by
  constructor
  · rintro ⟨T,hT,h⟩
    have h0 : transvection (1:R)*T = T*transvection 1 := h 0
    have h1 : transvection (2:R)*T = T*transvection (2+a*a) := h 1
    have hm : transvection (2:R)*T = T*transvection 2 := by
      have he := transvection_add (1:R) 1
      rw [show (1:R)+1=2 by ring] at he
      rw [← he, mul_assoc,h0,← mul_assoc,h0,mul_assoc]
    have he : T*transvection (2+a*a) = T*transvection 2 := h1.symm.trans hm
    have hf := congrArg (fun M : SqMat 3 R => T⁻¹ * M) he
    rw [← mul_assoc,← mul_assoc,Matrix.nonsing_inv_mul _ hT,one_mul,one_mul] at hf
    have hz := transvection_injective hf
    have hs : a*a=0 := by linear_combination hz
    exact (mul_eq_zero.mp hs).elim id id
  · intro h
    subst a
    refine ⟨1,by simp,?_⟩
    intro i
    fin_cases i <;> simp [orbitPairA,orbitPairB]

/-- Extend the frozen IntSLP using shared original wires; no new large
constant is inserted. Keep 1,2 and 2+output² as designated registers. -/
def orbitIntProgram {s : ℕ} (c : IntSLP s) : IntSLP (s+3) :=
  .add (.add (.mul c (Fin.last s) (Fin.last s)) 0 0)
       ⟨s+2,by omega⟩ ⟨s+1,by omega⟩

theorem orbitIntProgram_two {s : ℕ} (c : IntSLP s) :
    (orbitIntProgram c).registers ⟨s+2,by omega⟩ = 2 := by
  simp [orbitIntProgram,IntSLP.registers,Fin.snoc, intSLP_register_zero]

theorem orbitIntProgram_last {s : ℕ} (c : IntSLP s) :
    (orbitIntProgram c).registers (Fin.last (s+3)) = 2+c.eval*c.eval := by
  simp [orbitIntProgram,IntSLP.registers,Fin.snoc,IntSLP.eval,intSLP_register_zero]

def orbitGroupProgram {s : ℕ} (c : IntSLP s) : GroupSLP 3 (5+9*(s+3)) :=
  intEmbed (orbitIntProgram c)

def orbitSelectA (s : ℕ) : Fin 2 → Fin (5+9*(s+3)) :=
  ![intWire (s+3) 0,intWire (s+3) ⟨s+2,by omega⟩]

def orbitSelectB (s : ℕ) : Fin 2 → Fin (5+9*(s+3)) :=
  ![intWire (s+3) 0,intWire (s+3) (Fin.last (s+3))]

theorem orbitGroupProgram_A {s : ℕ} (c : IntSLP s) {R : Type} [CommRing R] :
    groupTuple (embedGenerators R) (orbitGroupProgram c) (orbitSelectA s) = orbitPairA := by
  funext i
  fin_cases i
  · change ((intEmbed (orbitIntProgram c)).registers (G:=SL3 R) (embedGenerators R)
        (intWire (s+3) 0) : SqMat 3 R) = transvection 1
    rw [(intEmbed_registers (R:=R) (orbitIntProgram c)).2 0,intSLP_register_zero]
    simp [transvection]
  · change ((intEmbed (orbitIntProgram c)).registers (G:=SL3 R) (embedGenerators R)
        (intWire (s+3) ⟨s+2,by omega⟩) : SqMat 3 R) = transvection 2
    rw [(intEmbed_registers (R:=R) (orbitIntProgram c)).2 ⟨s+2,by omega⟩,orbitIntProgram_two]
    simp [transvection]

theorem orbitGroupProgram_B {s : ℕ} (c : IntSLP s) {R : Type} [CommRing R] :
    groupTuple (embedGenerators R) (orbitGroupProgram c) (orbitSelectB s) =
      orbitPairB (c.eval : R) := by
  funext i
  fin_cases i
  · change ((intEmbed (orbitIntProgram c)).registers (G:=SL3 R) (embedGenerators R)
        (intWire (s+3) 0) : SqMat 3 R) = transvection 1
    rw [(intEmbed_registers (R:=R) (orbitIntProgram c)).2 0,intSLP_register_zero]
    simp [transvection]
  · change ((intEmbed (orbitIntProgram c)).registers (G:=SL3 R) (embedGenerators R)
        (intWire (s+3) (Fin.last (s+3))) : SqMat 3 R) =
        transvection (2+(c.eval:R)*(c.eval:R))
    rw [(intEmbed_registers (R:=R) (orbitIntProgram c)).2 (Fin.last (s+3)),orbitIntProgram_last]
    push_cast
    rfl

theorem embedGenerators_rat_map :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)) ∘ embedGenerators ℤ =
      embedGenerators ℚ := by
  funext i
  fin_cases i <;> apply Matrix.SpecialLinearGroup.ext <;> intro j k <;>
    fin_cases j <;> fin_cases k <;>
    simp [Matrix.SpecialLinearGroup.map, Matrix.map_apply, Function.comp_apply,
      embedGenerators, embedP, embedQ, embedE]

theorem rationalOrbitEscape_implies_qlpe (h : RationalOrbitEscape) : QLPE := by
  classical
  intro ε hε
  obtain ⟨C,hC,hL⟩ := h 3 3 (embedGenerators ℤ) ε hε
  let K := Real.log (((34:ℕ):ℝ)+2)/Real.log 2+1
  refine ⟨C*K^(2+ε),?_,?_⟩
  · apply mul_pos hC
    apply Real.rpow_pos_of_pos
    dsimp [K]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog36 : 0 ≤ Real.log (((34:ℕ):ℝ)+2) := Real.log_nonneg (by norm_num)
    positivity
  · intro s c hne X hX hT
    have hn : ¬ MatrixTupleConj (orbitPairA (R:=ℚ)) (orbitPairB (c.eval:ℚ)) := by
      intro hc
      apply hne
      exact_mod_cast (orbitPair_conj_iff _).mp hc
    have ht := gate_threshold_transport 34 s (5+9*(s+3)+2) (by omega) ε C hε hC
    have hL' := hL (5+9*(s+3)) 2 (orbitGroupProgram c) (orbitSelectA s) (orbitSelectB s)
    dsimp only at hL'
    rw [embedGenerators_rat_map,orbitGroupProgram_A,orbitGroupProgram_B] at hL'
    have hhalf := hL' (by decide) orbitPairA_injective (orbitPairB_injective _)
      (orbitPair_componentwise_conj _) hn X hX (ht.trans hT)
    have he : (dyadicPrimes X).filter (fun p => ¬ MatrixTupleConj
        (groupTuple (congruenceMap 3 p ∘ embedGenerators ℤ) (orbitGroupProgram c) (orbitSelectA s))
        (groupTuple (congruenceMap 3 p ∘ embedGenerators ℤ) (orbitGroupProgram c) (orbitSelectB s))) =
        (dyadicPrimes X).filter (fun (p:ℕ) => ¬ (p:ℤ)∣c.eval) := by
      ext p
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨hp,hh⟩ <;> refine ⟨hp,?_⟩
      · have hp' := (dyadicPrimes_mem_iff X (by linarith) p).mp hp
        let _ : Fact p.Prime := ⟨hp'.1⟩
        rw [congruenceMap,embedGenerators_map,orbitGroupProgram_A,orbitGroupProgram_B,orbitPair_conj_iff] at hh
        exact fun hd => hh ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd)
      · have hp' := (dyadicPrimes_mem_iff X (by linarith) p).mp hp
        let _ : Fact p.Prime := ⟨hp'.1⟩
        rw [congruenceMap,embedGenerators_map,orbitGroupProgram_A,orbitGroupProgram_B,orbitPair_conj_iff]
        exact fun hz => hh ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    rw [he] at hhalf
    have hsum := Finset.card_filter_add_card_filter_not
      (s := dyadicPrimes X) (p := fun (p:ℕ) => (p:ℤ)∣c.eval)
    omega

theorem rationalOrbitEscape_iff_qlpe : RationalOrbitEscape ↔ QLPE :=
  ⟨rationalOrbitEscape_implies_qlpe,qlpe_implies_rationalOrbitEscape⟩

end NextRiemannChallenge.CampaignXXIII

namespace NextRiemannChallenge.CampaignXXIII

theorem matrixTupleConj_iff_units {d : ℕ} {ι R : Type} [CommRing R]
    (A B : ι → SqMat d R) :
    MatrixTupleConj A B ↔ ∃ T : (SqMat d R)ˣ, ∀ i, A i*(T : SqMat d R) = (T : SqMat d R)*B i := by
  constructor
  · rintro ⟨T,hT,h⟩
    obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det T).mpr hT
    exact ⟨u,by simpa only [hu] using h⟩
  · rintro ⟨u,h⟩
    exact ⟨u,(Matrix.isUnit_iff_isUnit_det _).mp u.isUnit,h⟩

theorem matrixTupleConj_single_iff {d : ℕ} {R : Type} [CommRing R] (A B : SqMat d R) :
    MatrixTupleConj (fun _ : Unit => A) (fun _ : Unit => B) ↔ SingleMatrixConj A B := by
  constructor
  · rintro ⟨T,hT,h⟩
    exact ⟨T,hT,h ()⟩
  · rintro ⟨T,hT,h⟩
    exact ⟨T,hT,fun _ => h⟩

theorem local_pair_gl2_integral_nonconj :
    ¬ MatrixTupleConj (fun _ : Unit => (localA : SqMat 2 ℤ))
      (fun _ : Unit => localB) := by
  rintro ⟨T,hT,h⟩
  exact local_pair_no_integral_unit ⟨T,(Matrix.isUnit_iff_isUnit_det T).mpr hT,h ()⟩

theorem local_pair_gl2_rational_conj :
    MatrixTupleConj (fun _ : Unit => (localA : SqMat 2 ℚ)) (fun _ : Unit => localB) := by
  obtain ⟨T,hT,h⟩ := local_pair_rational_intertwiner
  exact ⟨T,(Matrix.isUnit_iff_isUnit_det T).mp hT,fun _ => h⟩

theorem local_pair_gl2_all_congruences (m : ℕ) (hm : 0 < m) :
    MatrixTupleConj (fun _ : Unit => (localA : SqMat 2 (ZMod m)))
      (fun _ : Unit => localB) := by
  obtain ⟨T,hT,h⟩ := local_pair_every_modulus m hm
  exact ⟨T,(Matrix.isUnit_iff_isUnit_det T).mp hT,fun _ => h⟩

/-- Every homomorphism factoring through an announced congruence reduction
is blind to the actual SL3 integral conjugacy counterexample.
The arithmetic CSP itself is not assumed or introduced as a new Lean theorem. -/
theorem local_block_factored_quotient_blind {G : Type} [Group G]
    (f : Matrix.SpecialLinearGroup (Fin 3) ℤ →* G)
    (m : ℕ) (hm : 0 < m)
    (g : Matrix.SpecialLinearGroup (Fin 3) (ZMod m) →* G)
    (hf : f = g.comp (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)))) :
    ∃ h : G, f localA3SL = h * f localB3SL * h⁻¹ := by
  obtain ⟨T,hT⟩ := local_block_SL_all_reductions_conjugate m hm
  refine ⟨g T,?_⟩
  rw [hf]
  simpa only [MonoidHom.comp_apply,map_mul,map_inv] using congrArg g hT

end NextRiemannChallenge.CampaignXXIII
namespace NextRiemannChallenge.CampaignXXIII
open NextRiemannChallenge.CampaignXXII
open scoped BigOperators

/-- Classical rational nonconjugacy has an actual separating prime,
without QLPE and without invoking any integral conjugacy hypothesis. -/
theorem rational_orbit_some_prime {d n s t : ℕ} (env : Fin n → SLInt d)
    (c : GroupSLP n s) (u v : Fin t → Fin s)
    (hn : ¬ MatrixTupleConj
      (groupTuple (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) ∘ env) c u)
      (groupTuple (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) ∘ env) c v)) :
    ∃ p : ℕ, p.Prime ∧
      ¬ MatrixTupleConj (groupTuple (congruenceMap d p ∘ env) c u)
        (groupTuple (congruenceMap d p ∘ env) c v) := by
  obtain ⟨k,b,h1,hgen⟩ := matrixBank_initial env
  obtain ⟨l,w,_,hne,hsep⟩ := orbit_scalar_certificate env b h1 hgen c u v hn
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (w.eval.natAbs+1)
  refine ⟨p,hprime,hsep p hprime ?_⟩
  intro hd
  have hn' : p ∣ w.eval.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  have hpos : 0 < w.eval.natAbs := Int.natAbs_pos.mpr hne
  have hh := Nat.le_of_dvd hpos hn'
  omega

/-- The QLPE-scale witness is non-vacuous for every eligible dyadic interval,
including strict simultaneous-only instances. -/
theorem qlpe_rational_orbit_common_prime (h : QLPE)
    (d n : ℕ) (env : Fin n → SLInt d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s t : ℕ) (c : GroupSLP n s) (u v : Fin t → Fin s),
      let A := groupTuple ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)) ∘ env) c u
      let B := groupTuple ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)) ∘ env) c v
      2 ≤ t → Function.Injective A → Function.Injective B →
      (∀ i, SingleMatrixConj (A i) (B i)) →
      ¬ MatrixTupleConj A B →
      ∀ X : ℝ, 2 ≤ X →
      Real.exp (C*(Real.log ((s+t:ℕ)+2))^(2+ε)) ≤ X →
      ∃ p ∈ dyadicPrimes X,
        ¬ MatrixTupleConj (groupTuple (congruenceMap d p ∘ env) c u)
          (groupTuple (congruenceMap d p ∘ env) c v) := by
  classical
  obtain ⟨C,hC,hB⟩ := qlpe_implies_rationalOrbitEscape h d n env ε hε
  refine ⟨C,hC,?_⟩
  intro s t c u v
  dsimp only
  intro ht ha hb hc hn X hX hT
  have hh := hB s t c u v ht ha hb hc hn X hX hT
  have hpos := Finset.card_pos.mpr (dyadicPrimes_nonempty X hX)
  have hg : 0 < ((dyadicPrimes X).filter (fun p => ¬ MatrixTupleConj
      (groupTuple (congruenceMap d p ∘ env) c u)
      (groupTuple (congruenceMap d p ∘ env) c v))).card := by omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hg
  exact ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩

end NextRiemannChallenge.CampaignXXIII
