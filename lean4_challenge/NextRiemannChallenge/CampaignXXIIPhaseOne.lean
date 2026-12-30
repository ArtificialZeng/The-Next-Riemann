module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finite.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import NextRiemannChallenge.Challenge
public import NextRiemannChallenge.ProofSystemFoundations
public import NextRiemannChallenge.QLPEImplications

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge.CampaignXXII

inductive GroupGate (n k : ℕ) where
  | one
  | input (i : Fin n)
  | mul (i j : Fin k)
  | inv (i : Fin k)

inductive GroupSLP (n : ℕ) : ℕ → Type where
  | nil : GroupSLP n 0
  | snoc {k : ℕ} : GroupSLP n k → GroupGate n k → GroupSLP n (k + 1)

def GroupGate.eval {n k : ℕ} {G : Type*} [Group G]
    (g : GroupGate n k) (env : Fin n → G) (r : Fin k → G) : G :=
  match g with
  | .one => 1
  | .input i => env i
  | .mul i j => r i * r j
  | .inv i => (r i)⁻¹

def GroupSLP.registers {n s : ℕ} {G : Type*} [Group G]
    (p : GroupSLP n s) (env : Fin n → G) : Fin s → G :=
  match p with
  | .nil => Fin.elim0
  | .snoc p g => Fin.snoc (p.registers env) (g.eval env (p.registers env))

def GroupSLP.eval {n s : ℕ} {G : Type*} [Group G]
    (p : GroupSLP n (s+1)) (env : Fin n → G) : G :=
  p.registers env (Fin.last s)

@[simp] theorem GroupSLP.registers_snoc_castSucc {n s : ℕ} {G : Type*} [Group G]
    (p : GroupSLP n s) (g : GroupGate n s) (env : Fin n → G) (i : Fin s) :
    (GroupSLP.snoc p g).registers env i.castSucc = p.registers env i := by
  simp [GroupSLP.registers]

@[simp] theorem GroupSLP.registers_snoc_last {n s : ℕ} {G : Type*} [Group G]
    (p : GroupSLP n s) (g : GroupGate n s) (env : Fin n → G) :
    (GroupSLP.snoc p g).registers env (Fin.last s) = g.eval env (p.registers env) := by
  simp [GroupSLP.registers]

theorem GroupGate.eval_hom {n k : ℕ} {G H : Type*} [Group G] [Group H]
    (g : GroupGate n k) (f : G →* H) (env : Fin n → G) (r : Fin k → G) :
    f (g.eval env r) = g.eval (f ∘ env) (f ∘ r) := by
  cases g <;> simp [GroupGate.eval]

theorem GroupSLP.registers_hom {n s : ℕ} {G H : Type*} [Group G] [Group H]
    (p : GroupSLP n s) (f : G →* H) (env : Fin n → G) :
    (f ∘ p.registers env) = p.registers (f ∘ env) := by
  induction p with
  | nil => funext i; exact Fin.elim0 i
  | @snoc k p g ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, GroupSLP.registers, Fin.snoc_last]
      rw [GroupGate.eval_hom, ih]
    · simp only [Function.comp_apply, GroupSLP.registers, Fin.snoc_castSucc]
      exact congrFun ih j

theorem GroupSLP.eval_hom {n s : ℕ} {G H : Type*} [Group G] [Group H]
    (p : GroupSLP n (s+1)) (f : G →* H) (env : Fin n → G) :
    f (p.eval env) = p.eval (f ∘ env) :=
  congrFun (p.registers_hom f env) (Fin.last s)

def GroupSLP.freeWord {n s : ℕ} (p : GroupSLP n (s+1)) : FreeGroup (Fin n) :=
  p.eval FreeGroup.of

theorem GroupSLP.freeWord_specialize {n s : ℕ} {G : Type*} [Group G]
    (p : GroupSLP n (s+1)) (env : Fin n → G) :
    FreeGroup.lift env p.freeWord = p.eval env := by
  rw [GroupSLP.freeWord, GroupSLP.eval_hom]
  congr 1
  funext i
  simp

def GroupSLP.presentedWord {n s : ℕ} (p : GroupSLP n (s+1))
    (rels : Set (FreeGroup (Fin n))) : PresentedGroup rels :=
  p.eval PresentedGroup.of

theorem GroupSLP.presentedWord_eq {n s : ℕ} (p : GroupSLP n (s+1))
    (rels : Set (FreeGroup (Fin n))) :
    PresentedGroup.mk rels p.freeWord = p.presentedWord rels :=
  p.eval_hom (PresentedGroup.mk rels) FreeGroup.of

theorem GroupSLP.presentedWord_specialize {n s : ℕ} {G : Type*} [Group G]
    (p : GroupSLP n (s+1)) (rels : Set (FreeGroup (Fin n))) (env : Fin n → G)
    (h : ∀ r ∈ rels, FreeGroup.lift env r = 1) :
    PresentedGroup.toGroup h (p.presentedWord rels) = p.eval env := by
  rw [GroupSLP.presentedWord, GroupSLP.eval_hom]
  congr 1
  funext i
  simp

def GroupSLP.permutationEval {n s m : ℕ} (p : GroupSLP n (s+1))
    (env : Fin n → Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) := p.eval env

def GroupGate.expanded {n k : ℕ} (g : GroupGate n k)
    (r : Fin k → List (Fin n × Bool)) : List (Fin n × Bool) :=
  match g with
  | .one => []
  | .input i => [(i,true)]
  | .mul i j => r i ++ r j
  | .inv i => FreeGroup.invRev (r i)

def GroupSLP.expandedRegisters {n s : ℕ} (p : GroupSLP n s) :
    Fin s → List (Fin n × Bool) :=
  match p with
  | .nil => Fin.elim0
  | .snoc p g => Fin.snoc p.expandedRegisters (g.expanded p.expandedRegisters)

def GroupSLP.expandedWord {n s : ℕ} (p : GroupSLP n (s+1)) : List (Fin n × Bool) :=
  p.expandedRegisters (Fin.last s)

theorem GroupGate.expanded_correct {n k : ℕ} (g : GroupGate n k)
    (r : Fin k → List (Fin n × Bool)) :
    FreeGroup.mk (g.expanded r) = g.eval FreeGroup.of (FreeGroup.mk ∘ r) := by
  cases g <;> simp [GroupGate.expanded, GroupGate.eval, ← FreeGroup.mul_mk,
    ← FreeGroup.inv_mk, FreeGroup.mk_eq_of, ← FreeGroup.one_eq_mk]

theorem GroupSLP.expandedRegisters_correct {n s : ℕ} (p : GroupSLP n s) :
    FreeGroup.mk ∘ p.expandedRegisters = p.registers FreeGroup.of := by
  induction p with
  | nil => funext i; exact Fin.elim0 i
  | @snoc k p g ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, GroupSLP.expandedRegisters, Fin.snoc_last,
        GroupSLP.registers_snoc_last]
      rw [GroupGate.expanded_correct, ih]
    · simp only [Function.comp_apply, GroupSLP.expandedRegisters, Fin.snoc_castSucc,
        GroupSLP.registers_snoc_castSucc]
      exact congrFun ih j

theorem GroupSLP.expandedWord_correct {n s : ℕ} (p : GroupSLP n (s+1)) :
    FreeGroup.mk p.expandedWord = p.freeWord :=
  congrFun p.expandedRegisters_correct (Fin.last s)

def repeatedGroupSquare (k : ℕ) : GroupSLP 1 (k+1) :=
  match k with
  | 0 => .snoc .nil (.input 0)
  | k+1 => .snoc (repeatedGroupSquare k) (.mul (Fin.last k) (Fin.last k))

theorem repeatedGroupSquare_length (k : ℕ) :
    (repeatedGroupSquare k).expandedWord.length = 2^k := by
  induction k with
  | zero => simp [repeatedGroupSquare, GroupSLP.expandedWord, GroupSLP.expandedRegisters, GroupGate.expanded, Fin.snoc]
  | succ k ih =>
    simp only [repeatedGroupSquare, GroupSLP.expandedWord, GroupSLP.expandedRegisters, Fin.snoc_last,
      GroupGate.expanded, List.length_append]
    change (repeatedGroupSquare k).expandedWord.length +
      (repeatedGroupSquare k).expandedWord.length = 2^(k+1)
    rw [ih, pow_succ]
    omega

theorem repeatedGroupSquare_eval {G : Type*} [Group G] (env : Fin 1 → G) (k : ℕ) :
    (repeatedGroupSquare k).eval env = env 0 ^ (2^k) := by
  induction k with
  | zero => simp [repeatedGroupSquare, GroupSLP.eval, GroupSLP.registers, GroupGate.eval, Fin.snoc]
  | succ k ih =>
    simp only [repeatedGroupSquare, GroupSLP.eval, GroupSLP.registers_snoc_last, GroupGate.eval]
    change (repeatedGroupSquare k).eval env * (repeatedGroupSquare k).eval env = _
    rw [ih, ← pow_add, pow_succ]
    congr 1
    omega

def groupComm {G : Type*} [Group G] (a b : G) : G := a*b*a⁻¹*b⁻¹

def commutatorSLP : GroupSLP 2 7 :=
  .snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil (.input 0))
    (.input 1)) (.mul 0 1)) (.inv 0)) (.inv 1)) (.mul 2 3)) (.mul 5 4)

theorem commutatorSLP_eval {G : Type*} [Group G] (env : Fin 2 → G) :
    commutatorSLP.eval env = groupComm (env 0) (env 1) := by
  rfl

theorem groupComm_abelian {G : Type*} [CommGroup G] (a b : G) :
    groupComm a b = 1 := by simp [groupComm, mul_assoc]

def iteratedGroupComm {G : Type*} [Group G] (a b : G) : ℕ → G
  | 0 => groupComm a b
  | k+1 => groupComm (iteratedGroupComm a b k) b

theorem iteratedGroupComm_abelian {G : Type*} [CommGroup G] (a b : G) (k : ℕ) :
    iteratedGroupComm a b k = 1 := by
  cases k <;> simp [iteratedGroupComm, groupComm_abelian]

theorem groupComm_nonabelian :
    groupComm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2) ≠ 1 := by
  decide

def twoSwapEnv (i : Fin 2) : Equiv.Perm (Fin 3) :=
  if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2

theorem commutatorSLP_permutation_nontrivial :
    commutatorSLP.permutationEval twoSwapEnv ≠ 1 := by
  rw [GroupSLP.permutationEval, commutatorSLP_eval]
  simpa [twoSwapEnv] using groupComm_nonabelian

theorem commutatorSLP_free_nontrivial :
    commutatorSLP.freeWord ≠ 1 := by
  intro h
  have hm := congrArg (FreeGroup.lift twoSwapEnv) h
  rw [GroupSLP.freeWord_specialize, map_one] at hm
  exact commutatorSLP_permutation_nontrivial hm

theorem commutatorSLP_presented_trivial :
    commutatorSLP.presentedWord {commutatorSLP.freeWord} = 1 := by
  rw [← GroupSLP.presentedWord_eq]
  exact PresentedGroup.one_of_mem (Set.mem_singleton _)

end NextRiemannChallenge.CampaignXXII

namespace NextRiemannChallenge.CampaignXXII

open Matrix
abbrev SL3 (R : Type*) [CommRing R] := Matrix.SpecialLinearGroup (Fin 3) R

def embedE {R : Type*} [CommRing R] (a : R) : SL3 R :=
  ⟨!![1,a,0;0,1,0;0,0,1], by simp [Matrix.det_fin_three]⟩

def embedE23 {R : Type*} [CommRing R] (a : R) : SL3 R :=
  ⟨!![1,0,0;0,1,a;0,0,1], by simp [Matrix.det_fin_three]⟩

def embedE13 {R : Type*} [CommRing R] (a : R) : SL3 R :=
  ⟨!![1,0,a;0,1,0;0,0,1], by simp [Matrix.det_fin_three]⟩

def embedP (R : Type*) [CommRing R] : SL3 R :=
  ⟨!![0,0,1;1,0,0;0,1,0], by simp [Matrix.det_fin_three]⟩

def embedQ (R : Type*) [CommRing R] : SL3 R :=
  ⟨!![1,0,0;0,0,1;0,-1,0], by simp [Matrix.det_fin_three]⟩

theorem embedE_mul {R : Type*} [CommRing R] (a b : R) :
    embedE a * embedE b = embedE (a+b) := by
  apply Subtype.ext
  change (!![1,a,0;0,1,0;0,0,1] : Matrix (Fin 3) (Fin 3) R) *
    !![1,b,0;0,1,0;0,0,1] = !![1,a+b,0;0,1,0;0,0,1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, add_comm]

theorem embedE_zero {R : Type*} [CommRing R] : embedE (0:R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [embedE]

theorem embedE_inv {R : Type*} [CommRing R] (a : R) :
    (embedE a)⁻¹ = embedE (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [embedE_mul, add_neg_cancel, embedE_zero]

theorem embedP_conj {R : Type*} [CommRing R] (a : R) :
    embedP R * embedE a * (embedP R)⁻¹ = embedE23 a := by
  apply (mul_inv_eq_iff_eq_mul).2
  apply Subtype.ext
  change (!![0,0,1;1,0,0;0,1,0] : Matrix (Fin 3) (Fin 3) R) * !![1,a,0;0,1,0;0,0,1] =
    !![1,0,0;0,1,a;0,0,1] * !![0,0,1;1,0,0;0,1,0]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem embedQ_conj {R : Type*} [CommRing R] (a : R) :
    embedQ R * embedE13 a * (embedQ R)⁻¹ = embedE a := by
  apply (mul_inv_eq_iff_eq_mul).2
  apply Subtype.ext
  change (!![1,0,0;0,0,1;0,-1,0] : Matrix (Fin 3) (Fin 3) R) * !![1,0,a;0,1,0;0,0,1] =
    !![1,a,0;0,1,0;0,0,1] * !![1,0,0;0,0,1;0,-1,0]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

theorem embed_comm {R : Type*} [CommRing R] (a b : R) :
    embedE a * embedE23 b * (embedE a)⁻¹ * (embedE23 b)⁻¹ =
      embedE13 (a*b) := by
  apply (mul_inv_eq_iff_eq_mul).2
  apply (mul_inv_eq_iff_eq_mul).2
  apply Subtype.ext
  change (!![1,a,0;0,1,0;0,0,1] : Matrix (Fin 3) (Fin 3) R) *
    !![1,0,0;0,1,b;0,0,1] =
      !![1,0,a*b;0,1,0;0,0,1] * !![1,0,0;0,1,b;0,0,1] *
        !![1,a,0;0,1,0;0,0,1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

def embedGenerators (R : Type*) [CommRing R] : Fin 3 → SL3 R :=
  ![embedP R, embedQ R, embedE 1]

def embedInit : GroupSLP 3 5 :=
  .snoc (.snoc (.snoc (.snoc (.snoc .nil (.input 0)) (.inv 0)) (.input 1)) (.inv 2)) (.input 2)

def liftWire {n : ℕ} (i : Fin n) (k : ℕ) : Fin (n+k) :=
  ⟨i.val, by omega⟩

def newWire (n k j : ℕ) (h : j < k) : Fin (n+k) :=
  ⟨n+j, by omega⟩

def intWire (s : ℕ) (i : Fin (s+1)) : Fin (5+9*s) :=
  ⟨4+9*i.val, by omega⟩

theorem groupReg_old {G : Type*} [Group G] {n k : ℕ}
    (p : GroupSLP n k) (g : GroupGate n k) (env : Fin n → G) (i : ℕ) (h : i < k) :
    (p.snoc g).registers env ⟨i, by omega⟩ = p.registers env ⟨i,h⟩ := by
  exact GroupSLP.registers_snoc_castSucc p g env ⟨i,h⟩

theorem groupReg_new {G : Type*} [Group G] {n k : ℕ}
    (p : GroupSLP n k) (g : GroupGate n k) (env : Fin n → G) :
    (p.snoc g).registers env ⟨k, by omega⟩ = g.eval env (p.registers env) := by
  exact GroupSLP.registers_snoc_last p g env

def step_add {n : ℕ} (p : GroupSLP 3 n) (a b _P _Pi _Q _Qi : Fin n) : GroupSLP 3 (n+9) :=
  let p1 := (p).snoc (.one)
  let p2 := (p1).snoc (.one)
  let p3 := (p2).snoc (.one)
  let p4 := (p3).snoc (.one)
  let p5 := (p4).snoc (.one)
  let p6 := (p5).snoc (.one)
  let p7 := (p6).snoc (.one)
  let p8 := (p7).snoc (.one)
  let p9 := (p8).snoc (.mul (liftWire a 8) (liftWire b 8))
  p9

def step_sub {n : ℕ} (p : GroupSLP 3 n) (a b _P _Pi _Q _Qi : Fin n) : GroupSLP 3 (n+9) :=
  let p1 := (p).snoc (.inv b)
  let p2 := (p1).snoc (.one)
  let p3 := (p2).snoc (.one)
  let p4 := (p3).snoc (.one)
  let p5 := (p4).snoc (.one)
  let p6 := (p5).snoc (.one)
  let p7 := (p6).snoc (.one)
  let p8 := (p7).snoc (.one)
  let p9 := (p8).snoc (.mul (liftWire a 8) (newWire n 8 0 (by omega)))
  p9

def step_mul {n : ℕ} (p : GroupSLP 3 n) (a b P Pi Q Qi : Fin n) : GroupSLP 3 (n+9) :=
  let p1 := (p).snoc (.mul P b)
  let p2 := (p1).snoc (.mul (newWire n 1 0 (by omega)) (liftWire Pi 1))
  let p3 := (p2).snoc (.inv (liftWire a 2))
  let p4 := (p3).snoc (.inv (newWire n 3 1 (by omega)))
  let p5 := (p4).snoc (.mul (liftWire a 4) (newWire n 4 1 (by omega)))
  let p6 := (p5).snoc (.mul (newWire n 5 4 (by omega)) (newWire n 5 2 (by omega)))
  let p7 := (p6).snoc (.mul (newWire n 6 5 (by omega)) (newWire n 6 3 (by omega)))
  let p8 := (p7).snoc (.mul (liftWire Q 7) (newWire n 7 6 (by omega)))
  let p9 := (p8).snoc (.mul (newWire n 8 7 (by omega)) (liftWire Qi 8))
  p9

def intEmbed : {s : ℕ} → IntSLP s → GroupSLP 3 (5+9*s)
  | _, .one => embedInit
  | s+1, .add c i j => step_add (intEmbed c) (intWire s i) (intWire s j)
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 5) (Nat.le_add_right 5 _)⟩ ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_add_right 5 _)⟩ ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 5) (Nat.le_add_right 5 _)⟩ ⟨3, Nat.lt_of_lt_of_le (by decide : 3 < 5) (Nat.le_add_right 5 _)⟩
  | s+1, .sub c i j => step_sub (intEmbed c) (intWire s i) (intWire s j)
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 5) (Nat.le_add_right 5 _)⟩ ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_add_right 5 _)⟩ ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 5) (Nat.le_add_right 5 _)⟩ ⟨3, Nat.lt_of_lt_of_le (by decide : 3 < 5) (Nat.le_add_right 5 _)⟩
  | s+1, .mul c i j => step_mul (intEmbed c) (intWire s i) (intWire s j)
      ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 5) (Nat.le_add_right 5 _)⟩ ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 5) (Nat.le_add_right 5 _)⟩ ⟨2, Nat.lt_of_lt_of_le (by decide : 2 < 5) (Nat.le_add_right 5 _)⟩ ⟨3, Nat.lt_of_lt_of_le (by decide : 3 < 5) (Nat.le_add_right 5 _)⟩



theorem step_add_old {G : Type*} [Group G] {n : ℕ}
    (p : GroupSLP 3 n) (env : Fin 3 → G) (a b P Pi Q Qi i : Fin n) :
    (step_add p a b P Pi Q Qi).registers env (liftWire i 9) = p.registers env i := by
  simp (disch := omega) only [step_add, liftWire, groupReg_old]

theorem step_add_last {G : Type*} [Group G] {n : ℕ}
    (p : GroupSLP 3 n) (env : Fin 3 → G) (a b P Pi Q Qi : Fin n) :
    (step_add p a b P Pi Q Qi).registers env ⟨n+8, by omega⟩ =
      p.registers env a * p.registers env b := by
  simp (disch := omega) only [step_add, liftWire, groupReg_old, groupReg_new, GroupGate.eval]

theorem step_sub_old {G : Type*} [Group G] {n : ℕ}
    (p : GroupSLP 3 n) (env : Fin 3 → G) (a b P Pi Q Qi i : Fin n) :
    (step_sub p a b P Pi Q Qi).registers env (liftWire i 9) = p.registers env i := by
  simp (disch := omega) only [step_sub, liftWire, groupReg_old]

theorem step_sub_last {G : Type*} [Group G] {n : ℕ}
    (p : GroupSLP 3 n) (env : Fin 3 → G) (a b P Pi Q Qi : Fin n) :
    (step_sub p a b P Pi Q Qi).registers env ⟨n+8, by omega⟩ =
      p.registers env a * (p.registers env b)⁻¹ := by
  simp (disch := omega) only [step_sub, liftWire, newWire, Nat.add_zero, groupReg_old, groupReg_new, GroupGate.eval]

theorem step_mul_old {G : Type*} [Group G] {n : ℕ}
    (p : GroupSLP 3 n) (env : Fin 3 → G) (a b P Pi Q Qi i : Fin n) :
    (step_mul p a b P Pi Q Qi).registers env (liftWire i 9) = p.registers env i := by
  simp (disch := omega) only [step_mul, liftWire, groupReg_old]

theorem step_mul_last {G : Type*} [Group G] {n : ℕ}
    (p : GroupSLP 3 n) (env : Fin 3 → G) (a b P Pi Q Qi : Fin n) :
    (step_mul p a b P Pi Q Qi).registers env ⟨n+8, by omega⟩ =
      p.registers env Q * (p.registers env a * (p.registers env P * p.registers env b * p.registers env Pi) * (p.registers env a)⁻¹ * (p.registers env P * p.registers env b * p.registers env Pi)⁻¹) * p.registers env Qi := by
  simp (disch := omega) only [step_mul, liftWire, newWire, Nat.add_zero, groupReg_old, groupReg_new, GroupGate.eval]

def staticWires {n : ℕ} (h : 4 ≤ n) : Fin 4 → Fin n := fun i => ⟨i.val, by omega⟩

theorem intEmbed_registers {R : Type*} [CommRing R] {s : ℕ} (c : IntSLP s) :
    (∀ i : Fin 4, (intEmbed c).registers (embedGenerators R) (staticWires (by omega) i) =
        (![embedP R, (embedP R)⁻¹, embedQ R, (embedQ R)⁻¹] : Fin 4 → SL3 R) i) ∧
    (∀ i : Fin (s+1), (intEmbed c).registers (embedGenerators R) (intWire s i) =
        embedE ((c.registers i : ℤ) : R)) := by
  induction c with
  | one =>
    constructor
    · intro i
      fin_cases i <;> simp [intEmbed, embedInit, staticWires, embedGenerators,
        GroupSLP.registers, GroupGate.eval, Fin.snoc]
    · intro i
      fin_cases i
      simp [intEmbed, embedInit, intWire, embedGenerators,
        GroupSLP.registers, GroupGate.eval, IntSLP.registers, Fin.snoc]

  | @add s c a b ih =>
    constructor
    · intro i
      change (step_add (intEmbed c) (intWire s a) (intWire s b) _ _ _ _).registers
        (embedGenerators R) (liftWire (staticWires (by omega) i) 9) = _
      rw [step_add_old]
      exact ih.1 i
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hi : intWire (s+1) (Fin.last (s+1)) = ⟨5+9*s+8, by omega⟩ := by
          apply Fin.ext
          simp [intWire]
          omega
        rw [hi]
        change (step_add (intEmbed c) (intWire s a) (intWire s b) _ _ _ _).registers
          (embedGenerators R) ⟨5+9*s+8, by omega⟩ = _
        rw [step_add_last]
        simp only [IntSLP.registers, Fin.snoc_last]
        rw [ih.2 a, ih.2 b]
        simp [embedE_mul]
      · change (step_add (intEmbed c) (intWire s a) (intWire s b) _ _ _ _).registers
          (embedGenerators R) (liftWire (intWire s j) 9) = _
        rw [step_add_old, ih.2 j]
        simp [IntSLP.registers]

  | @sub s c a b ih =>
    constructor
    · intro i
      change (step_sub (intEmbed c) (intWire s a) (intWire s b) _ _ _ _).registers
        (embedGenerators R) (liftWire (staticWires (by omega) i) 9) = _
      rw [step_sub_old]
      exact ih.1 i
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hi : intWire (s+1) (Fin.last (s+1)) = ⟨5+9*s+8, by omega⟩ := by
          apply Fin.ext
          simp [intWire]
          omega
        rw [hi]
        change (step_sub (intEmbed c) (intWire s a) (intWire s b) _ _ _ _).registers
          (embedGenerators R) ⟨5+9*s+8, by omega⟩ = _
        rw [step_sub_last]
        simp only [IntSLP.registers, Fin.snoc_last]
        rw [ih.2 a, ih.2 b]
        simp [embedE_inv, embedE_mul, sub_eq_add_neg]
      · change (step_sub (intEmbed c) (intWire s a) (intWire s b) _ _ _ _).registers
          (embedGenerators R) (liftWire (intWire s j) 9) = _
        rw [step_sub_old, ih.2 j]
        simp [IntSLP.registers]

  | @mul s c a b ih =>
    constructor
    · intro i
      change (step_mul (intEmbed c) (intWire s a) (intWire s b) _ _ _ _).registers
        (embedGenerators R) (liftWire (staticWires (by omega) i) 9) = _
      rw [step_mul_old]
      exact ih.1 i
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have hi : intWire (s+1) (Fin.last (s+1)) = ⟨5+9*s+8, by omega⟩ := by
          apply Fin.ext
          simp [intWire]
          omega
        rw [hi]
        change (step_mul (intEmbed c) (intWire s a) (intWire s b) _ _ _ _).registers
          (embedGenerators R) ⟨5+9*s+8, by omega⟩ = _
        rw [step_mul_last]
        simp only [IntSLP.registers, Fin.snoc_last]
        rw [ih.2 a, ih.2 b]
        have hP := ih.1 0
        have hPi := ih.1 1
        have hQ := ih.1 2
        have hQi := ih.1 3
        change (intEmbed c).registers (embedGenerators R) ⟨0, by omega⟩ = embedP R at hP
        change (intEmbed c).registers (embedGenerators R) ⟨1, by omega⟩ = (embedP R)⁻¹ at hPi
        change (intEmbed c).registers (embedGenerators R) ⟨2, by omega⟩ = embedQ R at hQ
        change (intEmbed c).registers (embedGenerators R) ⟨3, by omega⟩ = (embedQ R)⁻¹ at hQi
        rw [hP, hPi, hQ, hQi, embedP_conj, embed_comm, embedQ_conj]
        push_cast
        rfl

      · change (step_mul (intEmbed c) (intWire s a) (intWire s b) _ _ _ _).registers
          (embedGenerators R) (liftWire (intWire s j) 9) = _
        rw [step_mul_old, ih.2 j]
        simp [IntSLP.registers]

theorem intEmbed_eval {R : Type*} [CommRing R] {s : ℕ} (c : IntSLP s) :
    (intEmbed c).registers (embedGenerators R) ⟨4+9*s, by omega⟩ = embedE (c.eval : R) :=
  (intEmbed_registers c).2 (Fin.last s)

theorem embedE_eq_one {R : Type*} [CommRing R] (a : R) : embedE a = 1 ↔ a = 0 := by
  constructor
  · intro h
    have H := congrArg (fun M : SL3 R => M 0 1) h
    simpa [embedE, Matrix.one_apply] using H
  · intro h
    rw [h, embedE_zero]

theorem intEmbed_mod_prime {s : ℕ} (c : IntSLP s) (p : ℕ) :
    (intEmbed c).registers (embedGenerators (ZMod p)) ⟨4+9*s, by omega⟩ = 1 ↔
       (p : ℤ) ∣ c.eval := by
  rw [intEmbed_eval, embedE_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]


theorem embedGenerators_map (p : ℕ) :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))) ∘ embedGenerators ℤ =
      embedGenerators (ZMod p) := by
  funext i
  fin_cases i <;> apply Matrix.SpecialLinearGroup.ext <;> intro j k <;>
    fin_cases j <;> fin_cases k <;>
    simp [Matrix.SpecialLinearGroup.map, Matrix.map_apply, Function.comp_apply,
      embedGenerators, embedP, embedQ, embedE]

theorem intEmbed_reduce_prime {s : ℕ} (c : IntSLP s) (p : ℕ) :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)))
      ((intEmbed c).registers (embedGenerators ℤ) ⟨4+9*s, by omega⟩) = 1 ↔
       (p : ℤ) ∣ c.eval := by
  rw [← Function.comp_apply (f := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)))]
  rw [GroupSLP.registers_hom, embedGenerators_map, intEmbed_mod_prime]

end NextRiemannChallenge.CampaignXXII

namespace NextRiemannChallenge.CampaignXXII
open scoped BigOperators

def Available {s : ℕ} (c : IntSLP s) (x : ℤ) : Prop :=
  ∃ i, c.registers i = x

def BankExt {s t : ℕ} (c : IntSLP s) (d : IntSLP t) : Prop :=
  ∀ x, Available c x → Available d x

theorem BankExt.refl {s : ℕ} (c : IntSLP s) : BankExt c c :=
  fun _ h => h

theorem BankExt.trans {s t u : ℕ} {c : IntSLP s} {d : IntSLP t} {e : IntSLP u}
    (h : BankExt c d) (k : BankExt d e) : BankExt c e :=
  fun x hx => k x (h x hx)

theorem bankExt_add {s : ℕ} (c : IntSLP s) (i j : Fin (s+1)) :
    BankExt c (.add c i j) := by
  intro x hx
  obtain ⟨k,hk⟩ := hx
  exact ⟨k.castSucc, by simpa [IntSLP.registers] using hk⟩

theorem bankExt_sub {s : ℕ} (c : IntSLP s) (i j : Fin (s+1)) :
    BankExt c (.sub c i j) := by
  intro x hx
  obtain ⟨k,hk⟩ := hx
  exact ⟨k.castSucc, by simpa [IntSLP.registers] using hk⟩

theorem bankExt_mul {s : ℕ} (c : IntSLP s) (i j : Fin (s+1)) :
    BankExt c (.mul c i j) := by
  intro x hx
  obtain ⟨k,hk⟩ := hx
  exact ⟨k.castSucc, by simpa [IntSLP.registers] using hk⟩

theorem bank_one {s : ℕ} (c : IntSLP s) : Available c 1 := by
  induction c with
  | one => exact ⟨0, rfl⟩
  | add c i j ih => exact bankExt_add c i j 1 ih
  | sub c i j ih => exact bankExt_sub c i j 1 ih
  | mul c i j ih => exact bankExt_mul c i j 1 ih

theorem bank_add {s : ℕ} (c : IntSLP s) {x y : ℤ}
    (hx : Available c x) (hy : Available c y) :
    ∃ d : IntSLP (s+1), BankExt c d ∧ Available d (x+y) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨.add c i j, bankExt_add c i j, Fin.last (s+1), by simp [IntSLP.registers, hi, hj]⟩

theorem bank_sub {s : ℕ} (c : IntSLP s) {x y : ℤ}
    (hx : Available c x) (hy : Available c y) :
    ∃ d : IntSLP (s+1), BankExt c d ∧ Available d (x-y) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨.sub c i j, bankExt_sub c i j, Fin.last (s+1), by simp [IntSLP.registers, hi, hj]⟩

theorem bank_mul {s : ℕ} (c : IntSLP s) {x y : ℤ}
    (hx : Available c x) (hy : Available c y) :
    ∃ d : IntSLP (s+1), BankExt c d ∧ Available d (x*y) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨.mul c i j, bankExt_mul c i j, Fin.last (s+1), by simp [IntSLP.registers, hi, hj]⟩

theorem bank_extendList {s : ℕ} (c : IntSLP s) (L : List ℤ) (B : ℕ)
    (step : ∀ {u : ℕ} (b : IntSLP u) (v : ℤ), v ∈ L → BankExt c b →
      ∃ (t : ℕ) (d : IntSLP t), BankExt b d ∧ Available d v ∧ t ≤ u+B) :
    ∃ (t : ℕ) (d : IntSLP t), BankExt c d ∧ (∀ v ∈ L, Available d v) ∧
      t ≤ s+L.length*B := by
  induction L generalizing s with
  | nil =>
    exact ⟨s, c, BankExt.refl c, by simp, by simp⟩
  | cons v L ih =>
    obtain ⟨u,b,hcb,hv,hu⟩ := step c v (by simp) (BankExt.refl c)
    have hstep : ∀ {u' : ℕ} (b' : IntSLP u') (w : ℤ), w ∈ L → BankExt b b' →
      ∃ (t : ℕ) (d : IntSLP t), BankExt b' d ∧ Available d w ∧ t ≤ u'+B := by
      intro u' b' w hw hbb'
      exact step b' w (List.mem_cons_of_mem _ hw) (hcb.trans hbb')
    obtain ⟨t,d,hbd,hL,ht⟩ := ih b hstep
    refine ⟨t,d,hcb.trans hbd,?_,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hbd _ hv
      · exact hL w hw
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem bank_product {s : ℕ} (c : IntSLP s) (L : List ℤ)
    (hL : ∀ x ∈ L, Available c x) :
    ∃ (t : ℕ) (d : IntSLP t), t ≤ s+L.length ∧ BankExt c d ∧ Available d L.prod := by
  induction L generalizing s with
  | nil => exact ⟨s,c,by simp,BankExt.refl c,by simpa using bank_one c⟩
  | cons x L ih =>
    obtain ⟨t,d,ht,hcd,hprod⟩ := ih c (fun y hy => hL y (List.mem_cons_of_mem _ hy))
    obtain ⟨e,hde,hout⟩ := bank_mul d (hcd x (hL x (by simp))) hprod
    exact ⟨t+1,e,by simp only [List.length_cons]; omega,hcd.trans hde,by simpa using hout⟩

theorem bank_dot {s d : ℕ} (c : IntSLP s) (a b : Fin d → ℤ)
    (ha : ∀ i, Available c (a i)) (hb : ∀ i, Available c (b i)) :
    ∃ (t : ℕ) (e : IntSLP t), t ≤ s+2*d+1 ∧ BankExt c e ∧
      Available e (∑ i, a i*b i) := by
  induction d generalizing s with
  | zero =>
    obtain ⟨e,hce,hz⟩ := bank_sub c (bank_one c) (bank_one c)
    exact ⟨s+1,e,by omega,hce,by simpa using hz⟩
  | succ d ih =>
    obtain ⟨t,e,ht,hce,hrest⟩ := ih c (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ)
    obtain ⟨f,hef,hprod⟩ := bank_mul e (hce _ (ha 0)) (hce _ (hb 0))
    obtain ⟨g,hfg,hsum⟩ := bank_add f hprod (hef _ hrest)
    refine ⟨t+2,g,by omega,hce.trans (hef.trans hfg),?_⟩
    rw [Fin.sum_univ_succ]
    exact hsum

theorem bank_eval {s : ℕ} (c : IntSLP s) {x : ℤ} (hx : Available c x) :
    ∃ d : IntSLP (s+1), BankExt c d ∧ d.eval = x := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := bank_one c
  exact ⟨.mul c i j, bankExt_mul c i j, by simp [IntSLP.eval, IntSLP.registers, hi, hj]⟩

theorem bank_nat {s : ℕ} (c : IntSLP s) (n : ℕ) :
    ∃ (t : ℕ) (e : IntSLP t), t ≤ s+n+1 ∧ BankExt c e ∧ Available e (n : ℤ) := by
  induction n with
  | zero =>
    obtain ⟨e,hce,hz⟩ := bank_sub c (bank_one c) (bank_one c)
    exact ⟨s+1,e,by omega,hce,by simpa using hz⟩
  | succ n ih =>
    obtain ⟨t,e,ht,hce,hn⟩ := ih
    obtain ⟨f,hef,hf⟩ := bank_add e hn (bank_one e)
    exact ⟨t+1,f,by omega,hce.trans hef,by simpa using hf⟩

theorem bank_constant {s : ℕ} (c : IntSLP s) (z : ℤ) :
    ∃ (t : ℕ) (e : IntSLP t), t ≤ s+z.natAbs+3 ∧ BankExt c e ∧ Available e z := by
  cases z with
  | ofNat n =>
    obtain ⟨t,e,ht,hce,hn⟩ := bank_nat c n
    exact ⟨t,e,by simpa using (show t ≤ s+n+3 by omega),hce,hn⟩
  | negSucc n =>
    obtain ⟨t,e,ht,hce,hn⟩ := bank_nat c (n+1)
    obtain ⟨f,hef,hzero⟩ := bank_sub e (bank_one e) (bank_one e)
    have hz : Available f 0 := by simpa using hzero
    obtain ⟨g,hfg,hneg⟩ := bank_sub f hz (hef _ hn)
    refine ⟨t+2,g,?_,hce.trans (hef.trans hfg),?_⟩
    · simp only [Int.natAbs_negSucc]
      omega
    · convert hneg using 1; omega

theorem bank_constants (L : List ℤ) :
    ∃ (t : ℕ) (c : IntSLP t), ∀ z ∈ L, Available c z := by
  induction L with
  | nil => exact ⟨0,.one,by simp⟩
  | cons z L ih =>
    obtain ⟨s,c,hc⟩ := ih
    obtain ⟨t,e,ht,hce,hz⟩ := bank_constant c z
    exact ⟨t,e,fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hz
      · exact hce x (hc x hx)⟩

theorem bank_extendFin {s n : ℕ} (c : IntSLP s) (f : Fin n → ℤ) (B : ℕ)
    (step : ∀ {u : ℕ} (b : IntSLP u) (i : Fin n), BankExt c b →
      ∃ (t : ℕ) (d : IntSLP t), BankExt b d ∧ Available d (f i) ∧ t ≤ u+B) :
    ∃ (t : ℕ) (d : IntSLP t), BankExt c d ∧ (∀ i, Available d (f i)) ∧
      t ≤ s+n*B := by
  obtain ⟨t,d,hcd,hf,ht⟩ := bank_extendList c (List.ofFn f) B (by
    intro u b v hv hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact step b i hb)
  exact ⟨t,d,hcd,fun i => hf _ (List.mem_ofFn.mpr ⟨i,rfl⟩),by simpa using ht⟩

theorem bank_extendFinset {s : ℕ} {α : Type*} (c : IntSLP s)
    (F : Finset α) (f : α → ℤ) (B : ℕ)
    (step : ∀ {u : ℕ} (b : IntSLP u) (i : α), i ∈ F → BankExt c b →
      ∃ (t : ℕ) (d : IntSLP t), BankExt b d ∧ Available d (f i) ∧ t ≤ u+B) :
    ∃ (t : ℕ) (d : IntSLP t), BankExt c d ∧ (∀ i ∈ F, Available d (f i)) ∧
      t ≤ s+F.card*B := by
  obtain ⟨t,d,hcd,hf,ht⟩ := bank_extendList c (F.toList.map f) B (by
    intro u b v hv hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact step b i (Finset.mem_toList.mp hi) hb)
  refine ⟨t,d,hcd,?_,by simpa using ht⟩
  intro i hi
  exact hf _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)

end NextRiemannChallenge.CampaignXXII

namespace NextRiemannChallenge.CampaignXXII

open scoped BigOperators
open Matrix

abbrev SLInt (d : ℕ) := Matrix.SpecialLinearGroup (Fin d) ℤ

/-- Canonical congruence homomorphism: no enumeration of a finite group. -/
def congruenceMap (d p : ℕ) :
    SLInt d →* Matrix.SpecialLinearGroup (Fin d) (ZMod p) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))

theorem congruenceMap_entry (d p : ℕ) (g : SLInt d) (i j : Fin d) :
    congruenceMap d p g i j = (g i j : ZMod p) := rfl

theorem congruenceMap_groupRegisters {n s d : ℕ} (c : GroupSLP n s)
    (env : Fin n → SLInt d) (p : ℕ) (i : Fin s) :
    congruenceMap d p (c.registers env i) =
      c.registers (congruenceMap d p ∘ env) i :=
  congrFun (c.registers_hom (congruenceMap d p) env) i

theorem congruenceMap_nonidentity_of_entry {d p : ℕ} (g : SLInt d)
    (i j : Fin d) (h : ¬ (p : ℤ) ∣ g i j - (1 : SLInt d) i j) :
    congruenceMap d p g ≠ 1 := by
  intro he
  apply h
  have hh := congrArg (fun x : Matrix.SpecialLinearGroup (Fin d) (ZMod p) => x i j)
    (he.trans (map_one (congruenceMap d p)).symm)
  simp only [congruenceMap_entry] at hh
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [hh,sub_self]

/-- All selected registers are separated in THE SAME congruence quotient.
The dimension and generator tuple are fixed, but the DAG and arbitrary
selected batch vary. The prime is represented in binary. -/
def CongruenceBatchEscape : Prop :=
  ∀ (d n : ℕ) (env : Fin n → SLInt d) (ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (c : GroupSLP n s) (I : Finset (Fin s)),
      (∀ i ∈ I, c.registers env i ≠ 1) →
      ∀ X : ℝ, 2 ≤ X →
       Real.exp (C * (Real.log ((s:ℝ)+2)) ^ (2+ε)) ≤ X →
       (dyadicPrimes X).card ≤ 2 * ((dyadicPrimes X).filter
         (fun p => ∀ i ∈ I, c.registers (congruenceMap d p ∘ env) i ≠ 1)).card

/-- Affine gate count overhead can be absorbed without changing the
quadratic-log exponent or the dyadic quantifier. -/
theorem log_affine_gate_bound (A s t : ℕ) (ht : t ≤ A*(s+1)) :
    Real.log ((t:ℝ)+2) ≤ (Real.log ((A:ℝ)+2)/Real.log 2 + 1) * Real.log ((s:ℝ)+2) := by
  have hs : (0:ℝ) < (s:ℝ)+2 := by positivity
  have ha : (0:ℝ) < (A:ℝ)+2 := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hls : Real.log 2 ≤ Real.log ((s:ℝ)+2) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) s])
  have hla : 0 ≤ Real.log ((A:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) A, Nat.cast_nonneg (α:=ℝ) s, Nat.cast_nonneg (α:=ℝ) t])
  have hn : (t:ℝ)+2 ≤ ((A:ℝ)+2)*((s:ℝ)+2) := by
    have hh : (t:ℝ) ≤ (A:ℝ)*((s:ℝ)+1) := by exact_mod_cast ht
    nlinarith [show 0 ≤ (A:ℝ) by positivity, show 0 ≤ (s:ℝ) by positivity]
  calc
    Real.log ((t:ℝ)+2) ≤ Real.log (((A:ℝ)+2)*((s:ℝ)+2)) :=
      Real.log_le_log (by positivity) hn
    _ = Real.log ((A:ℝ)+2)+Real.log ((s:ℝ)+2) := by rw [Real.log_mul ha.ne' hs.ne']
    _ ≤ (Real.log ((A:ℝ)+2)/Real.log 2+1)*Real.log ((s:ℝ)+2) := by
      have hh := mul_le_mul_of_nonneg_left hls
        (div_nonneg hla hlog2.le)
      rw [div_mul_cancel₀ _ hlog2.ne'] at hh
      linarith

theorem gate_threshold_transport (A s t : ℕ) (ht : t ≤ A*(s+1))
    (ε C : ℝ) (hε : 0 < ε) (hC : 0 < C) :
    Real.exp (C*(Real.log ((t:ℝ)+2))^(2+ε)) ≤
    Real.exp ((C*(Real.log ((A:ℝ)+2)/Real.log 2+1)^(2+ε))*(Real.log ((s:ℝ)+2))^(2+ε)) := by
  let K := Real.log ((A:ℝ)+2)/Real.log 2+1
  have hk : 0 ≤ K := by
    dsimp [K]
    have hlogA : 0 ≤ Real.log ((A:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) A])
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have htlog : 0 ≤ Real.log ((t:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) A, Nat.cast_nonneg (α:=ℝ) s, Nat.cast_nonneg (α:=ℝ) t])
  have hslog : 0 ≤ Real.log ((s:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) A, Nat.cast_nonneg (α:=ℝ) s, Nat.cast_nonneg (α:=ℝ) t])
  have hpow := Real.rpow_le_rpow htlog (log_affine_gate_bound A s t ht)
      (show 0 ≤ 2+ε by linarith)
  change Real.exp (C*(Real.log ((t:ℝ)+2))^(2+ε)) ≤
    Real.exp ((C*K^(2+ε))*(Real.log ((s:ℝ)+2))^(2+ε))
  apply Real.exp_le_exp.mpr
  rw [Real.mul_rpow hk hslog] at hpow
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hpow hC.le

end NextRiemannChallenge.CampaignXXII

namespace NextRiemannChallenge.CampaignXXII

open scoped BigOperators
open Matrix

/-- The scalar bank records both a matrix and its inverse, so inversion
requires no determinant expansion and does not duplicate the program. -/
def MatrixBank {d k : ℕ} (b : IntSLP k) (g : SLInt d) : Prop :=
  ∀ i j : Fin d, Available b (g i j) ∧ Available b (g⁻¹ i j)

theorem matrixBank_mono {d k l : ℕ} {b : IntSLP k} {b' : IntSLP l}
    (ext : BankExt b b') {g : SLInt d} (h : MatrixBank b g) : MatrixBank b' g :=
  fun i j => ⟨ext _ (h i j).1,ext _ (h i j).2⟩

theorem matrixBank_inv {d k : ℕ} {b : IntSLP k} {g : SLInt d}
    (h : MatrixBank b g) : MatrixBank b g⁻¹ := by
  intro i j
  exact ⟨(h i j).2, by simpa using (h i j).1⟩

/-- A single scalar arithmetic bank supports both products using
two d-by-d sets of dot products, each bounded by 2d+1 gates. -/
theorem matrixBank_mul {d k : ℕ} (b : IntSLP k) (g h : SLInt d)
    (hg : MatrixBank b g) (hh : MatrixBank b h) :
    ∃ (l : ℕ) (b' : IntSLP l), l ≤ k + 2*d*d*(2*d+1) ∧ BankExt b b' ∧
      MatrixBank b' (g*h) := by
  classical
  let vals : Fin d × Fin d × Bool → ℤ :=
    fun ij => if ij.2.2 then (g*h) ij.1 ij.2.1
      else (h⁻¹*g⁻¹) ij.1 ij.2.1
  let L : List ℤ := (Finset.univ : Finset (Fin d × Fin d × Bool)).toList.map vals
  have hlen : L.length = 2*d*d := by
    simp [L,Fintype.card_prod]
    ring
  have hstep : ∀ {t : ℕ} (u : IntSLP t) (z : ℤ), z ∈ L → BankExt b u →
      ∃ (v : ℕ) (w : IntSLP v), BankExt u w ∧ Available w z ∧ v ≤ t+(2*d+1) := by
    intro t u z hz ext
    obtain ⟨⟨i,j,a⟩,_,rfl⟩ := List.mem_map.mp hz
    have hg' := matrixBank_mono ext hg
    have hh' := matrixBank_mono ext hh
    cases a
    · obtain ⟨v,w,hv,he,ha⟩ := bank_dot u (fun q => h⁻¹ i q) (fun q => g⁻¹ q j)
          (fun q => (hh' i q).2) (fun q => (hg' q j).2)
      refine ⟨v,w,he,?_,hv⟩
      simpa [vals,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply] using ha
    · obtain ⟨v,w,hv,he,ha⟩ := bank_dot u (fun q => g i q) (fun q => h q j)
          (fun q => (hg' i q).1) (fun q => (hh' q j).1)
      refine ⟨v,w,he,?_,hv⟩
      simpa [vals,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply] using ha
  obtain ⟨v,w,he,ha,hv⟩ := bank_extendList b L (2*d+1) hstep
  refine ⟨v,w,by simpa [hlen] using hv,he,?_⟩
  intro i j
  have hT : vals (i,j,true) ∈ L := by simp [L]
  have hF : vals (i,j,false) ∈ L := by simp [L]
  exact ⟨by simpa [vals] using ha _ hT,
    by simpa [vals,_root_.mul_inv_rev] using ha _ hF⟩

/-- Fixed generator data are legitimately paid for once; no growing
integer constant is smuggled into a constant-free scalar gate. -/
theorem matrixBank_initial {n d : ℕ} (env : Fin n → SLInt d) :
    ∃ (k : ℕ) (b : IntSLP k), MatrixBank b (1 : SLInt d) ∧ ∀ i, MatrixBank b (env i) := by
  classical
  let vals : Option (Fin n) × Fin d × Fin d × Bool → ℤ :=
    fun idx =>
      let g := idx.1.elim (1 : SLInt d) env
      if idx.2.2.2 then g idx.2.1 idx.2.2.1 else g⁻¹ idx.2.1 idx.2.2.1
  let L : List ℤ := (Finset.univ :
    Finset (Option (Fin n) × Fin d × Fin d × Bool)).toList.map vals
  obtain ⟨k,b,hb⟩ := bank_constants L
  have hmem (a : Option (Fin n)) (i j : Fin d) (f : Bool) : vals (a,i,j,f) ∈ L := by
    simp [L]
  refine ⟨k,b,?_,?_⟩
  · intro i j
    exact ⟨by simpa [vals] using hb _ (hmem none i j true),
      by simpa [vals] using hb _ (hmem none i j false)⟩
  · intro a i j
    exact ⟨by simpa [vals] using hb _ (hmem (some a) i j true),
      by simpa [vals] using hb _ (hmem (some a) i j false)⟩

theorem groupSLP_scalarBank {n d s k : ℕ} (env : Fin n → SLInt d)
    (base : IntSLP k) (h1 : MatrixBank base (1 : SLInt d))
    (hgen : ∀ i, MatrixBank base (env i)) (c : GroupSLP n s) :
    ∃ (l : ℕ) (b : IntSLP l), l ≤ k + 2*d*d*(2*d+1)*s ∧ BankExt base b ∧
      ∀ i : Fin s, MatrixBank b (c.registers env i) := by
  induction c with
  | nil => exact ⟨k,base,by simp,BankExt.refl _,fun i => Fin.elim0 i⟩
  | @snoc t c g ih =>
    obtain ⟨l,b,hl,he,hall⟩ := ih
    have hnew : ∃ (v : ℕ) (w : IntSLP v), v ≤ l+2*d*d*(2*d+1) ∧ BankExt b w ∧
        MatrixBank w (g.eval env (c.registers env)) := by
      cases g with
      | one =>
        exact ⟨l,b,by omega,BankExt.refl _,matrixBank_mono he h1⟩
      | input i =>
        exact ⟨l,b,by omega,BankExt.refl _,matrixBank_mono he (hgen i)⟩
      | inv i =>
        exact ⟨l,b,by omega,BankExt.refl _,matrixBank_inv (hall i)⟩
      | mul i j =>
        exact matrixBank_mul b _ _ (hall i) (hall j)
    obtain ⟨v,w,hv,hew,hw⟩ := hnew
    refine ⟨v,w,?_,he.trans hew,?_⟩
    · rw [Nat.mul_succ]
      omega
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [GroupSLP.registers] using hw
      · simpa [GroupSLP.registers] using matrixBank_mono hew (hall j)

end NextRiemannChallenge.CampaignXXII

namespace NextRiemannChallenge.CampaignXXII

open scoped BigOperators

theorem nonidentity_entry {d : ℕ} (g : SLInt d) (hg : g ≠ 1) :
    ∃ ij : Fin d × Fin d, g ij.1 ij.2 - (1 : SLInt d) ij.1 ij.2 ≠ 0 := by
  classical
  by_contra hh
  push Not at hh
  apply hg
  ext i j
  exact sub_eq_zero.mp (hh (i,j))

/-- One shared scalar SLP witnesses all selected nonidentity registers.
The final scalar is a product of one nonzero entry difference per register;
no enumeration of the congruence group or expanded word is used. -/
theorem batch_scalarWitness {n d s k : ℕ} (env : Fin n → SLInt d)
    (base : IntSLP k) (h1 : MatrixBank base (1 : SLInt d))
    (hgen : ∀ i, MatrixBank base (env i)) (c : GroupSLP n s) (I : Finset (Fin s))
    (hI : ∀ i ∈ I, c.registers env i ≠ 1) :
    ∃ (l : ℕ) (b : IntSLP l), l ≤ k+(2*d*d*(2*d+1)+2)*s+1 ∧ b.eval ≠ 0 ∧
      ∀ p : ℕ, ¬ (p : ℤ) ∣ b.eval →
        ∀ i ∈ I, c.registers (congruenceMap d p ∘ env) i ≠ 1 := by
  classical
  obtain ⟨t,b,ht,hb,hall⟩ := groupSLP_scalarBank env base h1 hgen c
  let pick : {i // i ∈ I} → Fin d × Fin d :=
    fun i => Classical.choose (nonidentity_entry (c.registers env i.val) (hI i.val i.prop))
  let val : {i // i ∈ I} → ℤ :=
    fun i => (c.registers env i.val) (pick i).1 (pick i).2 -
      (1 : SLInt d) (pick i).1 (pick i).2
  have hnz (i : {i // i ∈ I}) : val i ≠ 0 :=
    Classical.choose_spec (nonidentity_entry _ (hI i.val i.prop))
  let L : List ℤ := I.attach.toList.map val
  have hlen : L.length = I.card := by simp [L]
  have hstep : ∀ {u : ℕ} (e : IntSLP u) (z : ℤ), z ∈ L → BankExt b e →
      ∃ (v : ℕ) (w : IntSLP v), BankExt e w ∧ Available w z ∧ v ≤ u+1 := by
    intro u e z hz he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    have hA := (hall i.val (pick i).1 (pick i).2).1
    have hB := (h1 (pick i).1 (pick i).2).1
    obtain ⟨w,hew,hw⟩ := bank_sub e (he _ hA) (he _ (hb _ hB))
    exact ⟨u+1,w,hew,hw,le_rfl⟩
  obtain ⟨u,e,he,ha,hu⟩ := bank_extendList b L 1 hstep
  obtain ⟨v,w,hv,hew,hprod⟩ := bank_product e L ha
  obtain ⟨out,_,hout⟩ := bank_eval w hprod
  have hcard : I.card ≤ s := by
    simpa using (Finset.card_le_univ I)
  refine ⟨v+1,out,?_,?_,?_⟩
  · rw [hlen] at hu hv
    rw [Nat.add_mul]
    omega
  · rw [hout]
    apply List.prod_ne_zero
    intro hz
    obtain ⟨i,_,heq⟩ := List.mem_map.mp hz
    exact hnz i heq
  · intro p hp i hi
    let a : {i // i ∈ I} := ⟨i,hi⟩
    have hmem : val a ∈ L := by simp [L,a]
    have hdvd : val a ∣ L.prod := List.dvd_prod hmem
    have hnd : ¬ (p:ℤ) ∣ val a := by
      intro h
      apply hp
      rw [hout]
      exact dvd_trans h hdvd
    rw [← congruenceMap_groupRegisters]
    exact congruenceMap_nonidentity_of_entry _ (pick a).1 (pick a).2 hnd

theorem qlpe_implies_congruenceBatchEscape (h : QLPE) : CongruenceBatchEscape := by
  classical
  intro d n env ε hε
  obtain ⟨k,b,h1,hgen⟩ := matrixBank_initial env
  obtain ⟨C,hC,hQ⟩ := qlpe_half_nondivisors h ε hε
  let A := k+2*d*d*(2*d+1)+3
  let K := Real.log ((A:ℝ)+2)/Real.log 2+1
  refine ⟨C*K^(2+ε),?_,?_⟩
  · apply mul_pos hC
    apply Real.rpow_pos_of_pos
    dsimp [K]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogA : 0 ≤ Real.log ((A:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) A])
    positivity
  · intro s c I hI X hX hT
    obtain ⟨l,w,hl,hne,hsep⟩ := batch_scalarWitness env b h1 hgen c I hI
    have hbound : l ≤ A*(s+1) := by
      dsimp [A]
      simp only [Nat.mul_succ,Nat.add_mul] at *
      omega
    have ht := (gate_threshold_transport A s l hbound ε C hε hC).trans hT
    have hhalf := (hQ l w hne X hX ht).1
    have hsub : (dyadicPrimes X).filter (fun (p:ℕ) => ¬ (p:ℤ)∣w.eval) ⊆
        (dyadicPrimes X).filter (fun p => ∀ i ∈ I,
          c.registers (congruenceMap d p ∘ env) i ≠ 1) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp,hnd⟩
      exact Finset.mem_filter.mpr ⟨hp,hsep p hnd⟩
    exact hhalf.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

/-- The half-density statement is non-vacuous on every eligible dyadic
window and gives a common prime-indexed finite-matrix certificate. -/
theorem congruenceBatch_common_prime (h : CongruenceBatchEscape)
    (d n : ℕ) (env : Fin n → SLInt d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (c : GroupSLP n s) (I : Finset (Fin s)),
      (∀ i ∈ I, c.registers env i ≠ 1) →
      ∀ X : ℝ, 2 ≤ X →
      Real.exp (C*(Real.log (s+2))^(2+ε)) ≤ X →
      ∃ p ∈ dyadicPrimes X, ∀ i ∈ I,
        c.registers (congruenceMap d p ∘ env) i ≠ 1 := by
  classical
  obtain ⟨C,hC,hB⟩ := h d n env ε hε
  refine ⟨C,hC,?_⟩
  intro s c I hI X hX hT
  have hh := hB s c I hI X hX hT
  have hpos := Finset.card_pos.mpr (dyadicPrimes_nonempty X hX)
  have hg : 0 < ((dyadicPrimes X).filter
     (fun p => ∀ i ∈ I, c.registers (congruenceMap d p ∘ env) i ≠ 1)).card := by omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hg
  exact ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩

theorem congruenceBatchEscape_implies_qlpe (h : CongruenceBatchEscape) : QLPE := by
  classical
  intro ε hε
  obtain ⟨C,hC,hB⟩ := h 3 3 (embedGenerators ℤ) ε hε
  let K := Real.log (((9:ℕ):ℝ)+2)/Real.log 2+1
  refine ⟨C*K^(2+ε),?_,?_⟩
  · apply mul_pos hC
    apply Real.rpow_pos_of_pos
    dsimp [K]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog11 : 0 ≤ Real.log (((9:ℕ):ℝ)+2) := Real.log_nonneg (by norm_num)
    positivity
  · intro s c hne X hX hT
    let i : Fin (5+9*s) := ⟨4+9*s,by omega⟩
    have hne' : (intEmbed c).registers (embedGenerators ℤ) i ≠ 1 := by
      intro he
      apply hne
      have hz := (embedE_eq_one (c.eval : ℤ)).mp ((intEmbed_eval c).symm.trans he)
      simpa using hz
    have ht := gate_threshold_transport 9 s (5+9*s) (by omega) ε C hε hC
    have hhalf := hB (5+9*s) (intEmbed c) {i}
      (by simpa using hne') X hX (ht.trans hT)
    have he : (dyadicPrimes X).filter (fun p => ∀ j ∈ ({i}:Finset (Fin (5+9*s))),
        (intEmbed c).registers (congruenceMap 3 p ∘ embedGenerators ℤ) j ≠ 1) =
        (dyadicPrimes X).filter (fun (p:ℕ) => ¬ (p:ℤ)∣c.eval) := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_singleton,forall_eq]
      rw [congruenceMap,embedGenerators_map]
      exact and_congr_right (fun _ => not_congr (intEmbed_mod_prime c p))
    rw [he] at hhalf
    have hsum := Finset.card_filter_add_card_filter_not
      (s := dyadicPrimes X) (p := fun (p:ℕ) => (p:ℤ)∣c.eval)
    omega

/-- Collapse is exact, not an assertion that either open law is true. -/
theorem congruenceBatchEscape_iff_qlpe : CongruenceBatchEscape ↔ QLPE :=
  ⟨congruenceBatchEscape_implies_qlpe,qlpe_implies_congruenceBatchEscape⟩

/-- A prescribed prime cannot be a universal separator for every small
program: a genuine integer SLP for p yields a bona fide group program. -/
theorem designated_prime_defeated (p : ℕ) (hp : p.Prime) :
    ∃ (s : ℕ) (c : GroupSLP 3 s) (i : Fin s), s ≤ 18*p.size+14 ∧
      c.registers (embedGenerators ℤ) i ≠ 1 ∧
      c.registers (congruenceMap 3 p ∘ embedGenerators ℤ) i = 1 := by
  obtain ⟨s,c,hc,hs⟩ := intSLP_synthesize_nat p
  refine ⟨5+9*s,intEmbed c,⟨4+9*s,by omega⟩,by omega,?_,?_⟩
  · intro he
    have hz := (embedE_eq_one (c.eval : ℤ)).mp ((intEmbed_eval c).symm.trans he)
    apply hp.ne_zero
    exact_mod_cast hc.symm.trans hz
  · rw [congruenceMap,embedGenerators_map,intEmbed_mod_prime,hc]

end NextRiemannChallenge.CampaignXXII

namespace NextRiemannChallenge.CampaignXXII

/-- Two nonidentity values in one genuinely shared DAG. -/
def intTwoThree : IntSLP 2 :=
  .add (.add .one 0 0) 1 0

theorem intTwoThree_values :
    intTwoThree.registers (1 : Fin 3) = 2 ∧
    intTwoThree.registers (2 : Fin 3) = 3 := by decide

def twoThreeGroup : GroupSLP 3 (5+9*2) := intEmbed intTwoThree

theorem twoThreeGroup_nonidentity :
    twoThreeGroup.registers (embedGenerators ℤ) (intWire 2 1) ≠ 1 ∧
    twoThreeGroup.registers (embedGenerators ℤ) (intWire 2 2) ≠ 1 := by
  constructor
  · intro he
    have h := (intEmbed_registers (R := ℤ) intTwoThree).2 (1 : Fin 3)
    have hz := (embedE_eq_one (intTwoThree.registers (1 : Fin 3) : ℤ)).mp (h.symm.trans he)
    rw [intTwoThree_values.1] at hz
    norm_num at hz
  · intro he
    have h := (intEmbed_registers (R := ℤ) intTwoThree).2 (2 : Fin 3)
    have hz := (embedE_eq_one (intTwoThree.registers (2 : Fin 3) : ℤ)).mp (h.symm.trans he)
    rw [intTwoThree_values.2] at hz
    norm_num at hz

theorem twoThreeGroup_mod_iff (p : ℕ) :
    (twoThreeGroup.registers (congruenceMap 3 p ∘ embedGenerators ℤ) (intWire 2 1) = 1 ↔
      (p:ℤ)∣2) ∧
    (twoThreeGroup.registers (congruenceMap 3 p ∘ embedGenerators ℤ) (intWire 2 2) = 1 ↔
      (p:ℤ)∣3) := by
  rw [congruenceMap,embedGenerators_map]
  constructor
  · change (intEmbed intTwoThree).registers (embedGenerators (ZMod p)) (intWire 2 1) = 1 ↔ _
    rw [(intEmbed_registers (R := ZMod p) intTwoThree).2 (1 : Fin 3)]
    exact (embedE_eq_one _).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).trans
      (by rw [intTwoThree_values.1]))
  · change (intEmbed intTwoThree).registers (embedGenerators (ZMod p)) (intWire 2 2) = 1 ↔ _
    rw [(intEmbed_registers (R := ZMod p) intTwoThree).2 (2 : Fin 3)]
    exact (embedE_eq_one _).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).trans
      (by rw [intTwoThree_values.2]))

/-- A pair of individual half-good fractions need not intersect. The
common-prime law is not obtained by intersecting the two marginal bounds. -/
theorem twoThreeGroup_complementary :
    twoThreeGroup.registers (congruenceMap 3 2 ∘ embedGenerators ℤ) (intWire 2 1) = 1 ∧
    twoThreeGroup.registers (congruenceMap 3 2 ∘ embedGenerators ℤ) (intWire 2 2) ≠ 1 ∧
    twoThreeGroup.registers (congruenceMap 3 3 ∘ embedGenerators ℤ) (intWire 2 1) ≠ 1 ∧
    twoThreeGroup.registers (congruenceMap 3 3 ∘ embedGenerators ℤ) (intWire 2 2) = 1 := by
  refine ⟨(twoThreeGroup_mod_iff 2).1.mpr (by decide),
    fun h => (by decide : ¬ (2:ℤ) ∣ 3) ((twoThreeGroup_mod_iff 2).2.mp h),
    fun h => (by decide : ¬ (3:ℤ) ∣ 2) ((twoThreeGroup_mod_iff 3).1.mp h),
    (twoThreeGroup_mod_iff 3).2.mpr (by decide)⟩

end NextRiemannChallenge.CampaignXXII

namespace NextRiemannChallenge.CampaignXXII

theorem permutation_factorial_annihilates {m : ℕ} (g : Equiv.Perm (Fin m)) :
    g ^ m.factorial = 1 := by
  have h := pow_card_eq_one' (x := g)
  rw [Nat.card_perm, Nat.card_fin] at h
  exact h

theorem permutation_zpow_factorial_multiple {m n : ℕ} (hm : m ≤ n)
    (g : Equiv.Perm (Fin m)) (a : ℤ) (ha : (n.factorial : ℤ) ∣ a) :
    g ^ a = 1 := by
  have hd : (m.factorial : ℤ) ∣ (n.factorial : ℤ) := by
    exact_mod_cast Nat.factorial_dvd_factorial hm
  obtain ⟨b, hb⟩ := hd.trans ha
  rw [hb, zpow_mul, zpow_natCast, permutation_factorial_annihilates, one_zpow]

theorem factorial_multiple_invisible {G : Type*} [Group G] {m n : ℕ}
    (hm : m ≤ n) (f : G →* Equiv.Perm (Fin m)) (g : G) (a : ℤ)
    (ha : (n.factorial : ℤ) ∣ a) : f (g ^ a) = 1 := by
  rw [map_zpow]
  exact permutation_zpow_factorial_multiple hm (f g) a ha

theorem embedE_int_zpow (a : ℤ) :
    (embedE (1 : ℤ)) ^ a = embedE a := by
  induction a using Int.induction_on with
  | zero => simp [embedE_zero]
  | succ i ih => rw [zpow_add_one, ih, embedE_mul]
  | pred i ih =>
    rw [zpow_sub_one, ih, embedE_inv, embedE_mul]
    congr 1

theorem embedE_factorial_multiple_invisible {m n : ℕ} (hm : m ≤ n)
    (f : SL3 ℤ →* Equiv.Perm (Fin m)) (a : ℤ)
    (ha : (n.factorial : ℤ) ∣ a) : f (embedE a) = 1 := by
  rw [← embedE_int_zpow]
  exact factorial_multiple_invisible hm f (embedE (1 : ℤ)) a ha

theorem embedE_factorial_nontrivial (n : ℕ) :
    embedE (n.factorial : ℤ) ≠ 1 := by
  rw [ne_eq, embedE_eq_one]
  exact_mod_cast (Nat.factorial_ne_zero n)

theorem intEmbed_factorial_multiple_invisible {m n s : ℕ} (hm : m ≤ n)
    (f : SL3 ℤ →* Equiv.Perm (Fin m)) (c : IntSLP s)
    (ha : (n.factorial : ℤ) ∣ c.eval) :
    f ((intEmbed c).registers (embedGenerators ℤ) ⟨4+9*s, by omega⟩) = 1 := by
  rw [intEmbed_eval]
  exact embedE_factorial_multiple_invisible hm f c.eval ha

theorem intEmbed_nontrivial {s : ℕ} (c : IntSLP s) (hc : c.eval ≠ 0) :
    (intEmbed c).registers (embedGenerators ℤ) ⟨4+9*s, by omega⟩ ≠ 1 := by
  rw [intEmbed_eval, ne_eq, embedE_eq_one]
  exact hc

end NextRiemannChallenge.CampaignXXII

namespace NextRiemannChallenge.CampaignXXII

open scoped commutatorElement

/-- Two commutators and their commutator, with actual shared earlier wire indices. -/
def secondDerivedSLP : GroupSLP 4 19 :=
  (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.nil : GroupSLP 4 0) (.input 0)) (.input 1)) (.input 2)) (.input 3)) (.mul 0 1)) (.inv 0)) (.inv 1)) (.mul 4 5)) (.mul 7 6)) (.mul 2 3)) (.inv 2)) (.inv 3)) (.mul 9 10)) (.mul 12 11)) (.mul 8 13)) (.inv 8)) (.inv 13)) (.mul 14 15)) (.mul 17 16))

theorem secondDerivedSLP_eval {G : Type*} [Group G] (env : Fin 4 → G) :
    secondDerivedSLP.eval env =
      groupComm (groupComm (env 0) (env 1)) (groupComm (env 2) (env 3)) := rfl

theorem groupComm_derived_membership {G : Type*} [Group G] (a b : G) (k : ℕ)
    (ha : a ∈ Subgroup.derivedSeries G k) (hb : b ∈ Subgroup.derivedSeries G k) :
    groupComm a b ∈ Subgroup.derivedSeries G (k+1) := by
  rw [Subgroup.derivedSeries_succ]
  exact Subgroup.commutator_mem_commutator ha hb

theorem secondDerivedSLP_metabelian {G : Type*} [Group G] (env : Fin 4 → G)
    (h : Subgroup.derivedSeries G 2 = ⊥) : secondDerivedSLP.eval env = 1 := by
  have hall (i : Fin 4) : env i ∈ Subgroup.derivedSeries G 0 := by
    rw [Subgroup.derivedSeries_zero]
    trivial
  have h1 := groupComm_derived_membership (env 0) (env 1) 0 (hall 0) (hall 1)
  have h2 := groupComm_derived_membership (env 2) (env 3) 0 (hall 2) (hall 3)
  have h3 := groupComm_derived_membership _ _ 1 h1 h2
  rw [h] at h3
  exact (secondDerivedSLP_eval env).trans (Subgroup.mem_bot.mp h3)

def fourSwapEnv : Fin 4 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 1,Equiv.swap 1 2,Equiv.swap 0 1,Equiv.swap 1 3]

theorem secondDerivedSLP_nontrivial_S4 : secondDerivedSLP.eval fourSwapEnv ≠ 1 := by
  decide

end NextRiemannChallenge.CampaignXXII

namespace NextRiemannChallenge.CampaignXXII

/-- Fixed generator matrices are part of the group, not the certificate.
The quotient tape contains exactly one canonical binary prime parameter. -/
def congruenceCertificateTape (p : ℕ) : List Bool := encodeNatBinary p

theorem congruenceCertificateTape_injective : Function.Injective congruenceCertificateTape := by
  intro p q h
  exact (encodeNatBinary_prefix p q [] [] (by simpa [congruenceCertificateTape] using h)).1

theorem congruenceCertificateTape_length (p : ℕ) :
    (congruenceCertificateTape p).length = 2*p.size+1 :=
  encodeNatBinary_length p

theorem congruenceCertificateTape_dyadic_bound (p b : ℕ) (X : ℝ)
    (hX : 2 ≤ X) (hp : p ∈ dyadicPrimes X) (hb : 2*X < (2:ℝ)^b) :
    (congruenceCertificateTape p).length ≤ 2*b+1 := by
  have h := (dyadicPrimes_mem_iff X (by linarith) p).mp hp
  have hlt : (p:ℝ) < (2:ℝ)^b := lt_of_le_of_lt h.2.2 hb
  have hn : p < 2^b := by exact_mod_cast hlt
  have hs : p.size ≤ b := Nat.size_le.mpr hn
  rw [congruenceCertificateTape_length]
  omega

theorem actual_congruence_target_finite (p d : ℕ) (hp : p.Prime) :
    Finite (Matrix.SpecialLinearGroup (Fin d) (ZMod p)) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  infer_instance

/-- Unconditional simultaneous separation exists in a prime congruence
quotient, without a quantitative small-prime claim. -/
theorem batch_prime_exists {n d s : ℕ} (env : Fin n → SLInt d)
    (c : GroupSLP n s) (I : Finset (Fin s))
    (hI : ∀ i ∈ I, c.registers env i ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ ∀ i ∈ I, c.registers (congruenceMap d p ∘ env) i ≠ 1 := by
  obtain ⟨k,b,h1,hgen⟩ := matrixBank_initial env
  obtain ⟨l,w,_,hne,hs⟩ := batch_scalarWitness env b h1 hgen c I hI
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (w.eval.natAbs+1)
  refine ⟨p,hprime,hs p ?_⟩
  intro hd
  have hn : p ∣ w.eval.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  have hpos : 0 < w.eval.natAbs := Int.natAbs_pos.mpr hne
  have hh := Nat.le_of_dvd hpos hn
  omega

end NextRiemannChallenge.CampaignXXII
