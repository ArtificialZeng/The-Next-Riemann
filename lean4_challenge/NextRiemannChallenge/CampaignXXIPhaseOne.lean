module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import NextRiemannChallenge.NativeTM2Headers
public import NextRiemannChallenge.OptimalProofSystemSanity
public import NextRiemannChallenge.ProofSystemFoundations
public import NextRiemannChallenge.QLPEImplications

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter Topology

namespace NextRiemannChallenge.CampaignXXI

abbrev NCMat (d : ℕ) := Matrix (Fin d) (Fin d) ℚ

/-- Genuine straight-line gates. A computational gate refers only to a
strictly earlier wire, and may use the same wire twice. -/
inductive NCGate (n k : ℕ) where
  | input : Fin n → NCGate n k
  | const : ℚ → NCGate n k
  | add : Fin k → Fin k → NCGate n k
  | sub : Fin k → Fin k → NCGate n k
  | mul : Fin k → Fin k → NCGate n k
  | inv : Fin k → NCGate n k

inductive NCDAG (n : ℕ) : ℕ → Type where
  | nil : NCDAG n 0
  | snoc {k : ℕ} : NCDAG n k → NCGate n k → NCDAG n (k+1)

/-- Descriptive alias for the wire-reusing rational DAG carrier. -/
abbrev NCRatDAG := NCDAG

/-- Singular inverses are undefined, rather than silently mapped to Mathlib's
totalized matrix inverse. -/
noncomputable def NCGate.eval {n k d : ℕ} (g : NCGate n k)
    (env : Fin n → NCMat d) (r : Fin k → NCMat d) : Option (NCMat d) := by
  classical
  exact match g with
  | .input i => some (env i)
  | .const q => some (q • (1 : NCMat d))
  | .add i j => some (r i + r j)
  | .sub i j => some (r i - r j)
  | .mul i j => some (r i * r j)
  | .inv i => if IsUnit (r i) then some (r i)⁻¹ else none

noncomputable def NCDAG.registers {n d : ℕ} : {s : ℕ} → NCDAG n s →
    (Fin n → NCMat d) → Option (Fin s → NCMat d)
  | _, .nil, _ => some (Fin.elim0)
  | _, .snoc c g, env => do
    let r ← c.registers env
    let v ← g.eval env r
    pure (Fin.snoc r v)

noncomputable def NCDAG.eval {n d s : ℕ} (c : NCDAG n (s+1))
    (env : Fin n → NCMat d) : Option (NCMat d) :=
  (c.registers env).map (fun r => r (Fin.last s))

theorem ncGate_inverse_defined {n k d : ℕ} (i : Fin k) (env : Fin n → NCMat d)
    (r : Fin k → NCMat d) (h : IsUnit (r i)) :
    (NCGate.inv i).eval env r = some (r i)⁻¹ := by
  classical
  simp [NCGate.eval,h]

theorem ncGate_inverse_undefined {n k d : ℕ} (i : Fin k) (env : Fin n → NCMat d)
    (r : Fin k → NCMat d) (h : ¬ IsUnit (r i)) :
    (NCGate.inv i).eval env r = none := by
  classical
  simp [NCGate.eval,h]

theorem ncGate_inverse_certificate {n k d : ℕ} (i : Fin k) (env : Fin n → NCMat d)
    (r : Fin k → NCMat d) (V : NCMat d)
    (h : (NCGate.inv i).eval env r = some V) :
    V * r i = 1 ∧ r i * V = 1 := by
  classical
  by_cases hu : IsUnit (r i)
  · have he : (r i)⁻¹ = V := by simpa [NCGate.eval,hu] using h
    rw [← he]
    exact ⟨Matrix.nonsing_inv_mul (r i) ((Matrix.isUnit_iff_isUnit_det (r i)).mp hu),
      Matrix.mul_nonsing_inv (r i) ((Matrix.isUnit_iff_isUnit_det (r i)).mp hu)⟩
  · simp [NCGate.eval,hu] at h

theorem ncDAG_failure_propagates {n d k : ℕ} (c : NCDAG n k)
    (g : NCGate n k) (env : Fin n → NCMat d) (h : c.registers env = none) :
    (NCDAG.snoc c g).registers env = none := by
  simp [NCDAG.registers,h]

/-- Polynomial commutator DAG, with two reused input wires. -/
def commutatorDAG : NCDAG 2 5 :=
  .snoc (.snoc (.snoc (.snoc (.snoc .nil (.input 0)) (.input 1))
    (.mul 0 1)) (.mul 1 0)) (.sub 2 3)

def commutator {d : ℕ} (A B : NCMat d) : NCMat d := A*B-B*A

theorem commutatorDAG_eval {d : ℕ} (env : Fin 2 → NCMat d) :
    commutatorDAG.eval env = some (commutator (env 0) (env 1)) := by
  simp [commutatorDAG,NCDAG.eval,NCDAG.registers,NCGate.eval,commutator,Fin.snoc]

theorem commutator_scalar (A B : NCMat 1) : commutator A B = 0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [commutator,Matrix.mul_apply]
  ring

def ncA2 : NCMat 2 := !![0,1;0,0]
def ncB2 : NCMat 2 := !![0,0;1,0]
def ncD2 : NCMat 2 := !![1,0;0,-1]

theorem commutator_matrix2 : commutator ncA2 ncB2 = ncD2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [commutator,ncA2,ncB2,ncD2,Matrix.mul_apply,Fin.sum_univ_two]

theorem commutator_matrix2_nonzero : commutator ncA2 ncB2 ≠ 0 := by
  rw [commutator_matrix2]
  intro h
  have he := congrArg (fun M : NCMat 2 => M 0 0) h
  norm_num [ncD2] at he

/-- The Hall commutator polynomial has a genuine 2×2 identity, not just
commutativity on scalar inputs. -/
def hallPolynomial {d : ℕ} (A B C : NCMat d) : NCMat d :=
  commutator ((commutator A B)^2) C

theorem hall_identity_matrix2 (A B C : NCMat 2) : hallPolynomial A B C = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hallPolynomial,commutator,pow_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

def ncA3 : NCMat 3 := !![0,1,0;0,0,0;0,0,0]
def ncB3 : NCMat 3 := !![0,0,0;1,0,0;0,0,0]
def ncC3 : NCMat 3 := !![0,0,1;0,0,0;0,0,0]

theorem hall_matrix3_entry : hallPolynomial ncA3 ncB3 ncC3 0 2 = 1 := by
  norm_num [hallPolynomial,commutator,pow_two,ncA3,ncB3,ncC3,
    Matrix.mul_apply,Fin.sum_univ_three]

theorem hall_matrix3_nonzero : hallPolynomial ncA3 ncB3 ncC3 ≠ 0 := by
  intro h
  have he := congrArg (fun M : NCMat 3 => M 0 2) h
  rw [hall_matrix3_entry] at he
  norm_num at he

def hallDAG : NCDAG 3 10 :=
  .snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil
  (.input 0)) (.input 1)) (.input 2)) (.mul 0 1)) (.mul 1 0)) (.sub 3 4))
  (.mul 5 5)) (.mul 6 2)) (.mul 2 6)) (.sub 7 8)

theorem hallDAG_eval {d : ℕ} (env : Fin 3 → NCMat d) :
    hallDAG.eval env = some (hallPolynomial (env 0) (env 1) (env 2)) := by
  simp [hallDAG,NCDAG.eval,NCDAG.registers,NCGate.eval,hallPolynomial,commutator,pow_two,Fin.snoc]

/-- Unlike the commutator polynomial, the rational inverse commutator has
no domain on scalar inputs. The failure is not a zero evaluation. -/
def inverseCommutatorDAG : NCDAG 2 6 := .snoc commutatorDAG (.inv 4)

open Classical in
theorem inverseCommutatorDAG_eval {d : ℕ} (env : Fin 2 → NCMat d) :
    inverseCommutatorDAG.eval env =
      (if IsUnit (commutator (env 0) (env 1)) then
        some (commutator (env 0) (env 1))⁻¹ else none) := by
  classical
  simp [inverseCommutatorDAG,commutatorDAG,NCDAG.eval,NCDAG.registers,NCGate.eval,
    commutator,Fin.snoc]
  split <;> simp_all

theorem inverseCommutator_scalar_undefined (env : Fin 2 → NCMat 1) :
    inverseCommutatorDAG.eval env = none := by
  classical
  rw [inverseCommutatorDAG_eval,commutator_scalar]
  simp

theorem ncD2_isUnit : IsUnit ncD2 := by
  rw [Matrix.isUnit_iff_isUnit_det]
  norm_num [ncD2,Matrix.det_fin_two]

theorem inverseCommutator_matrix2_defined :
    inverseCommutatorDAG.eval ![ncA2,ncB2] = some ncD2⁻¹ := by
  classical
  rw [inverseCommutatorDAG_eval]
  simp [commutator_matrix2,ncD2_isUnit]

/-- A separately defined formula-tree syntax, used only to check what
literal DAG unfolding does to size. -/
inductive NCExpr (n : ℕ) where
  | input : Fin n → NCExpr n
  | const : ℚ → NCExpr n
  | add : NCExpr n → NCExpr n → NCExpr n
  | sub : NCExpr n → NCExpr n → NCExpr n
  | mul : NCExpr n → NCExpr n → NCExpr n
  | inv : NCExpr n → NCExpr n

def NCExpr.size {n : ℕ} : NCExpr n → ℕ
  | .input _ | .const _ => 1
  | .add a b | .sub a b | .mul a b => 1+a.size+b.size
  | .inv a => 1+a.size

def NCGate.expand {n k : ℕ} (g : NCGate n k) (r : Fin k → NCExpr n) : NCExpr n :=
  match g with
  | .input i => .input i
  | .const q => .const q
  | .add i j => .add (r i) (r j)
  | .sub i j => .sub (r i) (r j)
  | .mul i j => .mul (r i) (r j)
  | .inv i => .inv (r i)

def NCDAG.expandRegisters {n : ℕ} : {s : ℕ} → NCDAG n s → Fin s → NCExpr n
  | _, .nil => Fin.elim0
  | _, .snoc c g => Fin.snoc c.expandRegisters (g.expand c.expandRegisters)

def NCDAG.expand {n s : ℕ} (c : NCDAG n (s+1)) : NCExpr n :=
  c.expandRegisters (Fin.last s)

/-- k additional gates square the same saved wire, so the total gate count
is k+1. The first gate is supplied by immediate input or scalar constant. -/
def repeatedSquareDAG {n : ℕ} (g : NCGate n 0) : (k : ℕ) → NCDAG n (k+1)
  | 0 => .snoc .nil g
  | k+1 => .snoc (repeatedSquareDAG g k) (.mul (Fin.last k) (Fin.last k))

theorem repeatedSquareDAG_expand_succ {n : ℕ} (g : NCGate n 0) (k : ℕ) :
    (repeatedSquareDAG g (k+1)).expand =
      .mul (repeatedSquareDAG g k).expand (repeatedSquareDAG g k).expand := by
  simp [repeatedSquareDAG,NCDAG.expand,NCDAG.expandRegisters,NCGate.expand]

theorem repeatedSquareDAG_input_tree_size (k : ℕ) :
    (repeatedSquareDAG (NCGate.input 0 : NCGate 1 0) k).expand.size = 2^(k+1)-1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeatedSquareDAG_expand_succ,NCExpr.size,ih,pow_succ]
    have h : 0 < 2^(k+1) := by positivity
    omega

theorem repeatedSquareDAG_regs_succ {n d k : ℕ} (g : NCGate n 0)
    (env : Fin n → NCMat d) (r : Fin (k+1) → NCMat d)
    (h : (repeatedSquareDAG g k).registers env = some r) :
    (repeatedSquareDAG g (k+1)).registers env =
      some (Fin.snoc r (r (Fin.last k)*r (Fin.last k))) := by
  simp [repeatedSquareDAG,NCDAG.registers,h,NCGate.eval]

theorem repeatedSquareDAG_eval {n d : ℕ} (g : NCGate n 0)
    (env : Fin n → NCMat d) (A : NCMat d)
    (hg : g.eval env Fin.elim0 = some A) (k : ℕ) :
    ∃ r : Fin (k+1) → NCMat d,
      (repeatedSquareDAG g k).registers env = some r ∧ r (Fin.last k) = A^(2^k) := by
  induction k with
  | zero =>
    refine ⟨Fin.snoc Fin.elim0 A,?_,?_⟩
    · simp [repeatedSquareDAG,NCDAG.registers,hg]
    · simp [Fin.snoc_zero]
  | succ k ih =>
    obtain ⟨r,hr,hv⟩ := ih
    refine ⟨Fin.snoc r (r (Fin.last k)*r (Fin.last k)),
      repeatedSquareDAG_regs_succ g env r hr,?_⟩
    rw [Fin.snoc_last,hv,← pow_add,pow_succ]
    congr 1
    omega

theorem repeatedSquareDAG_output {n d : ℕ} (g : NCGate n 0)
    (env : Fin n → NCMat d) (A : NCMat d)
    (hg : g.eval env Fin.elim0 = some A) (k : ℕ) :
    (repeatedSquareDAG g k).eval env = some (A^(2^k)) := by
  obtain ⟨r,hr,hv⟩ := repeatedSquareDAG_eval g env A hg k
  simp [NCDAG.eval,hr,hv]

theorem repeatedSquareDAG_const2 {n d : ℕ} (env : Fin n → NCMat d) (k : ℕ) :
    (repeatedSquareDAG (NCGate.const 2) k).eval env =
      some (((2 : ℚ) • (1 : NCMat d))^(2^k)) :=
  repeatedSquareDAG_output _ env _ rfl k

end NextRiemannChallenge.CampaignXXI

namespace NextRiemannChallenge.CampaignXXI

/-- A nonempty operational domain is part of semantic correctness. -/
def NCDAG.HasDomain {n s : ℕ} (c : NCDAG n (s+1)) : Prop :=
  ∃ (d : ℕ), 0<d ∧ ∃ (env : Fin n → NCMat d) (V : NCMat d), c.eval env=some V

def NCDAG.AllDefinedZero {n s : ℕ} (c : NCDAG n (s+1)) : Prop :=
  ∀ (d : ℕ), 0<d → ∀ (env : Fin n → NCMat d) (V : NCMat d), c.eval env=some V → V=0

def NCDAG.Correct {n s : ℕ} (c : NCDAG n (s+1))
    (P : ∀ d : ℕ, (Fin n → NCMat d) → NCMat d → Prop) : Prop :=
  c.HasDomain ∧ ∀ d : ℕ, 0<d → ∀ env V, c.eval env=some V → P d env V

def NCDAG.ZeroIdentity {n s : ℕ} (c : NCDAG n (s+1)) : Prop :=
  c.Correct (fun _ _ V => V=0)

theorem ncZeroIdentity_iff {n s : ℕ} (c : NCDAG n (s+1)) :
    c.ZeroIdentity ↔ c.HasDomain ∧ c.AllDefinedZero := Iff.rfl

/-- An always-invalid inverse makes the universal zero condition vacuous. -/
def invZeroDAG : NCDAG 0 2 := .snoc (.snoc .nil (.const 0)) (.inv 0)

theorem invZeroDAG_invalid (d : ℕ) (hd : 0<d) (env : Fin 0 → NCMat d) :
    invZeroDAG.eval env = none := by
  classical
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  simp [invZeroDAG,NCDAG.eval,NCDAG.registers,NCGate.eval,Fin.snoc_zero]

theorem invZeroDAG_vacuous_but_not_identity :
    invZeroDAG.AllDefinedZero ∧ ¬invZeroDAG.ZeroIdentity := by
  constructor
  · intro d hd env V h
    rw [invZeroDAG_invalid d hd env] at h
    contradiction
  · intro h
    obtain ⟨d,hd,env,V,hv⟩ := h.1
    rw [invZeroDAG_invalid d hd env] at hv
    contradiction

/-- X·X⁻¹ agrees with the constant one wherever its own evaluation is
defined, but the operational partial maps have different domains. -/
def mulInverseDAG : NCDAG 1 3 :=
  .snoc (.snoc (.snoc .nil (.input 0)) (.inv 0)) (.mul 0 1)

def constOneDAG : NCDAG 1 1 := .snoc .nil (.const 1)

open Classical in
theorem mulInverseDAG_eval {d : ℕ} (env : Fin 1 → NCMat d) :
    mulInverseDAG.eval env =
      (if IsUnit (env 0) then some (1 : NCMat d) else none) := by
  classical
  by_cases h : IsUnit (env 0)
  · simp [mulInverseDAG,NCDAG.eval,NCDAG.registers,NCGate.eval,Fin.snoc,h,
      Matrix.mul_nonsing_inv (env 0) ((Matrix.isUnit_iff_isUnit_det (env 0)).mp h)]
  · simp [mulInverseDAG,NCDAG.eval,NCDAG.registers,NCGate.eval,Fin.snoc,h]

theorem mulInverseDAG_correct :
    mulInverseDAG.Correct (fun _ _ V => V=1) := by
  constructor
  · refine ⟨1,by decide,(fun _ => 1),1,?_⟩
    rw [mulInverseDAG_eval]
    simp
  · intro d _ env V h
    classical
    rw [mulInverseDAG_eval] at h
    split at h
    · exact (Option.some.inj h).symm
    · contradiction

theorem constOneDAG_total {d : ℕ} (env : Fin 1 → NCMat d) :
    constOneDAG.eval env = some 1 := by
  simp [constOneDAG,NCDAG.eval,NCDAG.registers,NCGate.eval,Fin.snoc_zero]

theorem inverseProduct_not_same_partial_map :
    (∀ d : ℕ, 0<d → ∀ env : Fin 1 → NCMat d, ∀ V,
      mulInverseDAG.eval env=some V → constOneDAG.eval env=some V) ∧
    ¬ (∀ d : ℕ, 0<d → ∀ env : Fin 1 → NCMat d,
      mulInverseDAG.eval env=constOneDAG.eval env) := by
  constructor
  · intro d hd env V h
    have he := mulInverseDAG_correct.2 d hd env V h
    rw [he,constOneDAG_total]
  · intro h
    have he := h 1 (by decide) (fun _ => 0)
    rw [mulInverseDAG_eval,constOneDAG_total] at he
    simp at he

end NextRiemannChallenge.CampaignXXI

namespace NextRiemannChallenge.CampaignXXI
open Turing

/-- A fixed-width independent sidecar is padding, not a certificate of a relation
between arithmetic and logical outputs. This map is total even on short words. -/
def paddedProofMap (t : List Bool) (P : ProofMap) : ProofMap :=
  fun w => P (w.drop t.length)

theorem dropFixed_native (k : ℕ) :
    Nonempty (TM2ComputableInPolyTime id id (fun w : List Bool => w.drop k)) := by
  induction k with
  | zero => exact ⟨Turing.idComputableInPolyTime id⟩
  | succ k ih =>
    obtain ⟨h⟩ := ih
    have h' := dropOne_native.comp h
    have he : (fun w : List Bool => w.drop (k+1)) = (fun w => w.tail.drop k) := by
      funext w
      cases w <;> simp
    rw [he]
    exact h'

theorem paddedProofMap_on_prefix (t : List Bool) (P : ProofMap) (w : List Bool) :
    paddedProofMap t P (t ++ w) = P w := by
  simp [paddedProofMap]

theorem paddedProofMap_range (t : List Bool) (P : ProofMap) :
    Set.range (paddedProofMap t P) = Set.range P := by
  ext u
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.drop t.length,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨t++w,paddedProofMap_on_prefix t P w⟩

theorem paddedProofMap_native_iff (t : List Bool) (P : ProofMap) :
    Nonempty (TM2ComputableInPolyTime id id (paddedProofMap t P)) ↔
      Nonempty (TM2ComputableInPolyTime id id P) := by
  constructor
  · rintro ⟨h⟩
    have hc := (prependBits_native t).comp h
    have he : (paddedProofMap t P ∘ prependBits t) = P := by
      funext w
      exact paddedProofMap_on_prefix t P w
    rw [← he]
    exact hc
  · rintro ⟨h⟩
    obtain ⟨hd⟩ := dropFixed_native t.length
    exact hd.comp h

theorem paddedProofMap_isProofSystem_iff (t : List Bool) (P : ProofMap) :
    IsProofSystem (paddedProofMap t P) ↔ IsProofSystem P := by
  constructor
  · rintro ⟨hn,hs,hc⟩
    refine ⟨(paddedProofMap_native_iff t P).mp hn, ?_, ?_⟩
    · intro w
      simpa only [paddedProofMap_on_prefix] using hs (t++w)
    · intro p hp
      obtain ⟨w,hw⟩ := hc p hp
      exact ⟨w.drop t.length,hw⟩
  · rintro ⟨hn,hs,hc⟩
    refine ⟨(paddedProofMap_native_iff t P).mpr hn,
      fun w => hs (w.drop t.length), ?_⟩
    intro p hp
    obtain ⟨w,hw⟩ := hc p hp
    exact ⟨t++w,(paddedProofMap_on_prefix t P w).trans hw⟩

theorem paddedProofMap_pSimulates (t : List Bool) (P : ProofMap) :
    PSimulates P (paddedProofMap t P) ∧ PSimulates (paddedProofMap t P) P := by
  exact ⟨⟨prependBits t,⟨prependBits_native t⟩,paddedProofMap_on_prefix t P⟩,
    ⟨fun w => w.drop t.length, dropFixed_native t.length,fun _ => rfl⟩⟩

theorem paddedProofMap_simulation_iff (t : List Bool) (P Q : ProofMap) :
    Simulates Q (paddedProofMap t P) ↔ Simulates Q P := by
  have h := paddedProofMap_pSimulates t P
  exact ⟨fun hq => simulates_trans (pSimulates_implies_simulates h.2) hq,
    fun hq => simulates_trans (pSimulates_implies_simulates h.1) hq⟩

theorem paddedProofMap_pSimulation_iff (t : List Bool) (P Q : ProofMap) :
    PSimulates Q (paddedProofMap t P) ↔ PSimulates Q P := by
  have h := paddedProofMap_pSimulates t P
  exact ⟨fun hq => pSimulates_trans h.2 hq,fun hq => pSimulates_trans h.1 hq⟩

theorem independent_sidecar_optimality_collapse (t : List Bool) :
    (¬ ∃ P, IsProofSystem (paddedProofMap t P) ∧
      ∀ Q, IsProofSystem Q → Simulates Q (paddedProofMap t P)) ↔
        NoOptimalProofSystem := by
  constructor <;> intro h <;> rintro ⟨P,hP,hopt⟩
  · exact h ⟨P,(paddedProofMap_isProofSystem_iff t P).mpr hP,
      fun Q hQ => (paddedProofMap_simulation_iff t P Q).mpr (hopt Q hQ)⟩
  · exact h ⟨P,(paddedProofMap_isProofSystem_iff t P).mp hP,
      fun Q hQ => (paddedProofMap_simulation_iff t P Q).mp (hopt Q hQ)⟩

theorem independent_sidecar_pOptimality_collapse (t : List Bool) :
    (¬ ∃ P, IsProofSystem (paddedProofMap t P) ∧
      ∀ Q, IsProofSystem Q → PSimulates Q (paddedProofMap t P)) ↔
        NoPOptimalProofSystem := by
  constructor <;> intro h <;> rintro ⟨P,hP,hopt⟩
  · exact h ⟨P,(paddedProofMap_isProofSystem_iff t P).mpr hP,
      fun Q hQ => (paddedProofMap_pSimulation_iff t P Q).mpr (hopt Q hQ)⟩
  · exact h ⟨P,(paddedProofMap_isProofSystem_iff t P).mp hP,
      fun Q hQ => (paddedProofMap_pSimulation_iff t P Q).mp (hopt Q hQ)⟩

/-- Arithmetic implication on a possibly noncommutative ring. The equation
for reflexivity is exactly the idempotence condition, not a free identity. -/
def arithmeticImp {R : Type} [Ring R] (a b : R) : R := 1-a+a*b

theorem arithmeticImp_self_iff {R : Type} [Ring R] (a : R) :
    arithmeticImp a a = 1 ↔ a*a = a := by
  unfold arithmeticImp
  constructor <;> intro h
  · apply add_left_cancel (a := 1-a)
    calc
      1-a+a*a = 1 := h
      _ = 1-a+a := by simp
  · rw [h]; simp

theorem formula_self_imp_tautology (i : ℕ) :
    (Formula.imp (.var i) (.var i)).Tautology := fun _ h => h

theorem reflexivity_not_free_arithmetic_identity :
    arithmeticImp (2 : ℚ) 2 ≠ 1 := by norm_num [arithmeticImp]

def idemA : Matrix (Fin 2) (Fin 2) ℚ := !![1,0;0,0]
def idemB : Matrix (Fin 2) (Fin 2) ℚ := !![1/2,1/2;1/2,1/2]

theorem idemA_idempotent : idemA*idemA = idemA := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [idemA,Matrix.mul_apply,Fin.sum_univ_two]

theorem idemB_idempotent : idemB*idemB = idemB := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [idemB,Matrix.mul_apply,Fin.sum_univ_two]

theorem product_not_idempotent : (idemA*idemB)*(idemA*idemB) ≠ idemA*idemB := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) h
  norm_num [idemA,idemB,Matrix.mul_apply,Fin.sum_univ_two] at he

theorem idempotent_input_not_enough :
    arithmeticImp (idemA*idemB) (idemA*idemB) ≠ 1 :=
  fun h => product_not_idempotent ((arithmeticImp_self_iff _).mp h)

theorem commuting_idempotents_closed {R : Type} [Ring R] (a b : R)
    (ha : a*a = a) (hb : b*b = b) (hc : Commute a b) :
    (a*b)*(a*b) = a*b := by
  calc
    (a*b)*(a*b) = a*(b*a)*b := by noncomm_ring
    _ = (a*a)*(b*b) := by rw [← hc.eq]; noncomm_ring
    _ = a*b := by rw [ha,hb]

/-- Embed Boolean gate values in any ring as 0 and 1, without assuming
the ring commutative. The range restriction is substantive. -/
def bitValue {R : Type} [Ring R] (b : Bool) : R :=
  if b then 1 else 0

def algebraicBoolGate {R I : Type} [Ring R] {k : ℕ}
    (x : I → R) (w : Fin k → R) : BoolGate I k → R
  | .input i => x i
  | .const b => bitValue b
  | .neg i => 1 - w i
  | .conj i j => w i*w j
  | .disj i j => w i+w j-w i*w j

theorem algebraicBoolGate_on_bits {R I : Type} [Ring R] {k : ℕ}
    (x : I → Bool) (w : Fin k → Bool) (g : BoolGate I k) :
    algebraicBoolGate (R := R) (fun i => bitValue (x i)) (fun i => bitValue (w i)) g =
      bitValue (g.eval x w) := by
  cases g with
  | input i => rfl
  | const b => rfl
  | neg i => cases hi : w i <;> simp [algebraicBoolGate,BoolGate.eval,bitValue,hi]
  | conj i j => cases hi : w i <;> cases hj : w j <;>
      simp [algebraicBoolGate,BoolGate.eval,bitValue,hi,hj]
  | disj i j => cases hi : w i <;> cases hj : w j <;>
      simp [algebraicBoolGate,BoolGate.eval,bitValue,hi,hj]

def algebraicBoolRegisters {R I : Type} [Ring R] (x : I → R) :
    {k : ℕ} → BoolCircuit I k → Fin k → R
  | _, .nil => Fin.elim0
  | _, .snoc c g => Fin.lastCases
      (algebraicBoolGate x (algebraicBoolRegisters x c) g)
      (algebraicBoolRegisters x c)

theorem algebraicBoolRegisters_on_bits {R I : Type} [Ring R] (x : I → Bool)
    {k : ℕ} (c : BoolCircuit I k) (i : Fin k) :
    algebraicBoolRegisters (R := R) (fun j => bitValue (x j)) c i =
      bitValue (c.eval x i) := by
  induction c with
  | nil => exact Fin.elim0 i
  | @snoc k c g ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [algebraicBoolRegisters,BoolCircuit.eval,Fin.lastCases_last]
      have he : algebraicBoolRegisters (R := R) (fun j => bitValue (x j)) c =
          fun j => bitValue (c.eval x j) := funext ih
      rw [he]
      exact algebraicBoolGate_on_bits x (c.eval x) g
    · simpa only [algebraicBoolRegisters,BoolCircuit.eval,Fin.lastCases_castSucc] using ih j

theorem algebraicBoolCircuit_true_iff {I : Type} (d : ℕ) (hd : 0 < d)
    (x : I → Bool) {k : ℕ} (c : BoolCircuit I k) (i : Fin k) :
    algebraicBoolRegisters (R := Matrix (Fin d) (Fin d) ℚ)
        (fun j => bitValue (x j)) c i = 1 ↔ c.eval x i = true := by
  rw [algebraicBoolRegisters_on_bits]
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  cases c.eval x i <;> simp [bitValue]

/-- A matrix-valued presentation with inputs restricted to central Boolean
bits is exactly the frozen circuit problem, not a stronger free identity. -/
def CentralBitCliqueLowerBound (dim : ℕ) : Prop :=
  ∀ d a : ℕ, 0 < a → ∃ n k : ℕ, 0 < n ∧ k ≤ n ∧
    ∀ (s : ℕ) (c : BoolCircuit (Fin n × Fin n) s) (out : Fin s),
      (∀ G : SimpleGraph (Fin n),
        algebraicBoolRegisters (R := Matrix (Fin dim) (Fin dim) ℚ)
          (fun i => bitValue (graphBits G i)) c out = 1 ↔
            ∃ S : Finset (Fin n), G.IsNClique k S) →
        a*(n+1)^d < s

theorem centralBitCliqueLowerBound_iff (dim : ℕ) (hd : 0 < dim) :
    CentralBitCliqueLowerBound dim ↔ CliqueLowerBound := by
  constructor
  · intro h d a ha
    obtain ⟨n,k,hn,hk,H⟩ := h d a ha
    refine ⟨n,k,hn,hk,fun s c out hc => H s c out ?_⟩
    intro G
    exact (algebraicBoolCircuit_true_iff dim hd (graphBits G) c out).trans (hc G)
  · intro h d a ha
    obtain ⟨n,k,hn,hk,H⟩ := h d a ha
    refine ⟨n,k,hn,hk,fun s c out hc => H s c out ?_⟩
    intro G
    exact (algebraicBoolCircuit_true_iff dim hd (graphBits G) c out).symm.trans (hc G)

end NextRiemannChallenge.CampaignXXI

namespace NextRiemannChallenge.CampaignXXI

/-- Literal shared-register arithmetic image of (A∧B)→(A∧B). -/
def productReflexivityDAG : NCDAG 2 7 :=
  .snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil
      (.input 0)) (.input 1)) (.mul 0 1)) (.const 1))
      (.sub 3 2)) (.mul 2 2)) (.add 4 5)

theorem productReflexivityDAG_eval {d : ℕ} (env : Fin 2 → NCMat d) :
    productReflexivityDAG.eval env =
      some (arithmeticImp (env 0 * env 1) (env 0 * env 1)) := by
  simp [productReflexivityDAG,NCDAG.eval,NCDAG.registers,NCGate.eval,arithmeticImp,Fin.snoc]

theorem productReflexivityDAG_on_commuting_idempotents {d : ℕ}
    (env : Fin 2 → NCMat d)
    (h0 : env 0 * env 0 = env 0) (h1 : env 1 * env 1 = env 1)
    (hc : Commute (env 0) (env 1)) :
    productReflexivityDAG.eval env = some 1 := by
  rw [productReflexivityDAG_eval,
    (arithmeticImp_self_iff _).mpr (commuting_idempotents_closed _ _ h0 h1 hc)]

theorem productReflexivityDAG_bad_idempotents :
    productReflexivityDAG.eval ![idemA,idemB] ≠ some 1 := by
  rw [productReflexivityDAG_eval]
  exact fun h => idempotent_input_not_enough (Option.some.inj h)

end NextRiemannChallenge.CampaignXXI

namespace NextRiemannChallenge.CampaignXXI

/-- The initial 1 is one constant wire; every original arithmetic gate
remains one gate with exactly the original earlier-wire indices. -/
def intSLPEmbed (n : ℕ) : {s : ℕ} → IntSLP s → NCDAG n (s+1)
  | _, .one => .snoc .nil (.const 1)
  | _, .add c i j => .snoc (intSLPEmbed n c) (.add i j)
  | _, .sub c i j => .snoc (intSLPEmbed n c) (.sub i j)
  | _, .mul c i j => .snoc (intSLPEmbed n c) (.mul i j)

/-- Integer scalar matrices are genuinely the image of a ring homomorphism. -/
def intScalarMatrix (d : ℕ) : ℤ →+* NCMat d :=
  (Matrix.scalar (Fin d)).comp (Int.castRingHom ℚ)

theorem intScalarMatrix_eq_smul (d : ℕ) (a : ℤ) :
    intScalarMatrix d a = (a:ℚ) • (1 : NCMat d) := by
  change Matrix.scalar (Fin d) (a:ℚ) = _
  rw [Matrix.scalar_apply,Matrix.smul_one_eq_diagonal]

theorem intSLPEmbed_registers {n d s : ℕ} (c : IntSLP s)
    (env : Fin n → NCMat d) :
    (intSLPEmbed n c).registers env =
      some (fun i => intScalarMatrix d (c.registers i)) := by
  induction c with
  | one =>
    change some (Fin.snoc (α := fun _ => NCMat d) Fin.elim0 ((1:ℚ) • (1 : NCMat d))) =
      some (fun _ => intScalarMatrix d 1)
    apply congrArg some
    funext i
    have hi : i = Fin.last 0 := by
      apply Fin.ext
      have h := i.isLt
      simp
    rw [hi,Fin.snoc_last,map_one,one_smul]
  | add c i j ih =>
    simp only [intSLPEmbed,NCDAG.registers,ih,NCGate.eval]
    change some (Fin.snoc (α := fun _ => NCMat d) (fun i => intScalarMatrix d (c.registers i))
      (intScalarMatrix d (c.registers i) + intScalarMatrix d (c.registers j))) = _
    apply congrArg some
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp only [Fin.snoc_last,IntSLP.registers,map_add]
    · simp only [Fin.snoc_castSucc,IntSLP.registers]
  | sub c i j ih =>
    simp only [intSLPEmbed,NCDAG.registers,ih,NCGate.eval]
    change some (Fin.snoc (α := fun _ => NCMat d) (fun i => intScalarMatrix d (c.registers i))
      (intScalarMatrix d (c.registers i) - intScalarMatrix d (c.registers j))) = _
    apply congrArg some
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp only [Fin.snoc_last,IntSLP.registers,map_sub]
    · simp only [Fin.snoc_castSucc,IntSLP.registers]
  | mul c i j ih =>
    simp only [intSLPEmbed,NCDAG.registers,ih,NCGate.eval]
    change some (Fin.snoc (α := fun _ => NCMat d) (fun i => intScalarMatrix d (c.registers i))
      (intScalarMatrix d (c.registers i) * intScalarMatrix d (c.registers j))) = _
    apply congrArg some
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp only [Fin.snoc_last,IntSLP.registers,map_mul]
    · simp only [Fin.snoc_castSucc,IntSLP.registers]

theorem intSLPEmbed_registers_smul {n d s : ℕ} (c : IntSLP s)
    (env : Fin n → NCMat d) :
    (intSLPEmbed n c).registers env =
      some (fun i => (c.registers i:ℚ) • (1 : NCMat d)) := by
  rw [intSLPEmbed_registers]
  congr 1
  funext i
  exact intScalarMatrix_eq_smul d _

theorem intSLPEmbed_eval {n d s : ℕ} (c : IntSLP s)
    (env : Fin n → NCMat d) :
    (intSLPEmbed n c).eval env = some ((c.eval:ℚ) • (1 : NCMat d)) := by
  simp [NCDAG.eval,intSLPEmbed_registers_smul,IntSLP.eval]

/-- At every positive matrix dimension the scalar embedding is injective. -/
theorem intScalarMatrix_eq_zero_iff (d : ℕ) (hd : 0 < d) (a : ℤ) :
    intScalarMatrix d a = 0 ↔ a = 0 := by
  constructor
  · intro h
    let i : Fin d := ⟨0,hd⟩
    have h' := congrArg (fun M : NCMat d => M i i) h
    have ha : (a:ℚ) = 0 := by
      change Matrix.scalar (Fin d) (a:ℚ) i i = (0:NCMat d) i i at h'
      rwa [Matrix.scalar_apply,Matrix.diagonal_apply_eq,Matrix.zero_apply] at h'
    exact_mod_cast ha
  · intro h
    simp [h]

theorem intSLPEmbed_zero_iff {n d s : ℕ} (c : IntSLP s)
    (env : Fin n → NCMat d) (hd : 0 < d) :
    (intSLPEmbed n c).eval env = some 0 ↔ c.eval = 0 := by
  rw [intSLPEmbed_eval,← intScalarMatrix_eq_smul,Option.some.injEq,
    intScalarMatrix_eq_zero_iff d hd]

theorem intSLPEmbed_nonzero {n d s : ℕ} (c : IntSLP s)
    (env : Fin n → NCMat d) (hd : 0 < d) (hc : c.eval ≠ 0) :
    ∃ M : NCMat d, (intSLPEmbed n c).eval env = some M ∧ M ≠ 0 := by
  refine ⟨intScalarMatrix d c.eval, ?_, fun h => hc ((intScalarMatrix_eq_zero_iff d hd _).mp h)⟩
  rw [intSLPEmbed_eval,intScalarMatrix_eq_smul]

/-- In dimension zero all closed scalar embeddings return zero but are
defined; this is why positive dimension is essential for the zero test. -/
theorem intSLPEmbed_dimension_zero {n s : ℕ} (c : IntSLP s)
    (env : Fin n → NCMat 0) : (intSLPEmbed n c).eval env = some 0 := by
  rw [intSLPEmbed_eval]
  congr 1
  exact Subsingleton.elim _ _

/-- Restricted residue semantics for closed, division-free, constant-free
integer gates. It rejects input, rational constants other than 1, and
inverse gates. No claim about rational denominators or general RIT is made. -/
def closedIntModGate {n k d : ℕ} (p : ℕ) (g : NCGate n k)
    (r : Fin k → Matrix (Fin d) (Fin d) (ZMod p)) :
    Option (Matrix (Fin d) (Fin d) (ZMod p)) :=
  match g with
  | .const q => if q = 1 then some 1 else none
  | .add i j => some (r i + r j)
  | .sub i j => some (r i - r j)
  | .mul i j => some (r i * r j)
  | .input _ | .inv _ => none

def closedIntModRegisters (p d : ℕ) {n : ℕ} :
    {s : ℕ} → NCDAG n s → Option (Fin s → Matrix (Fin d) (Fin d) (ZMod p))
  | _, .nil => some Fin.elim0
  | _, .snoc c g => do
    let r ← closedIntModRegisters p d c
    let v ← closedIntModGate p g r
    pure (Fin.snoc r v)

def closedIntModEval (p d : ℕ) {n s : ℕ} (c : NCDAG n (s+1)) :
    Option (Matrix (Fin d) (Fin d) (ZMod p)) :=
  (closedIntModRegisters p d c).map (fun r => r (Fin.last s))

theorem intSLPEmbed_modRegisters (p d n : ℕ) {s : ℕ} (c : IntSLP s) :
    closedIntModRegisters p d (intSLPEmbed n c) =
      some (fun i => Matrix.scalar (Fin d) (c.modRegisters p i)) := by
  induction c with
  | one =>
    change some (Fin.snoc (α := fun _ => Matrix (Fin d) (Fin d) (ZMod p)) Fin.elim0 (1 : Matrix (Fin d) (Fin d) (ZMod p))) = _
    apply congrArg some
    funext i
    have hi : i = Fin.last 0 := by
      apply Fin.ext
      have h := i.isLt
      simp
    rw [hi,Fin.snoc_last]
    exact (map_one (Matrix.scalar (Fin d))).symm
  | add c i j ih =>
    simp only [intSLPEmbed,closedIntModRegisters,ih,closedIntModGate]
    change some (Fin.snoc (α := fun _ => Matrix (Fin d) (Fin d) (ZMod p)) (fun i => Matrix.scalar (Fin d) (c.modRegisters p i))
      (Matrix.scalar (Fin d) (c.modRegisters p i) +
        Matrix.scalar (Fin d) (c.modRegisters p j))) = _
    apply congrArg some
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp only [Fin.snoc_last,IntSLP.modRegisters,map_add]
    · simp only [Fin.snoc_castSucc,IntSLP.modRegisters]
  | sub c i j ih =>
    simp only [intSLPEmbed,closedIntModRegisters,ih,closedIntModGate]
    change some (Fin.snoc (α := fun _ => Matrix (Fin d) (Fin d) (ZMod p)) (fun i => Matrix.scalar (Fin d) (c.modRegisters p i))
      (Matrix.scalar (Fin d) (c.modRegisters p i) -
        Matrix.scalar (Fin d) (c.modRegisters p j))) = _
    apply congrArg some
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp only [Fin.snoc_last,IntSLP.modRegisters,map_sub]
    · simp only [Fin.snoc_castSucc,IntSLP.modRegisters]
  | mul c i j ih =>
    simp only [intSLPEmbed,closedIntModRegisters,ih,closedIntModGate]
    change some (Fin.snoc (α := fun _ => Matrix (Fin d) (Fin d) (ZMod p)) (fun i => Matrix.scalar (Fin d) (c.modRegisters p i))
      (Matrix.scalar (Fin d) (c.modRegisters p i) *
        Matrix.scalar (Fin d) (c.modRegisters p j))) = _
    apply congrArg some
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · simp only [Fin.snoc_last,IntSLP.modRegisters,map_mul]
    · simp only [Fin.snoc_castSucc,IntSLP.modRegisters]

theorem intSLPEmbed_modEval (p d n : ℕ) {s : ℕ} (c : IntSLP s) :
    closedIntModEval p d (intSLPEmbed n c) =
      some (Matrix.scalar (Fin d) (c.modEval p)) := by
  simp [closedIntModEval,intSLPEmbed_modRegisters,IntSLP.modEval]

theorem intSLPEmbed_mod_zero_iff_dvd (p d n : ℕ) (hd : 0 < d) {s : ℕ} (c : IntSLP s) :
    closedIntModEval p d (intSLPEmbed n c) = some 0 ↔ (p:ℤ) ∣ c.eval := by
  rw [intSLPEmbed_modEval,Option.some.injEq,← intSLP_modEval_zero_iff_dvd]
  constructor
  · intro h
    let i : Fin d := ⟨0,hd⟩
    have h' := congrArg (fun M : Matrix (Fin d) (Fin d) (ZMod p) => M i i) h
    simpa [Matrix.scalar_apply] using h'
  · intro h
    simp only [h,map_zero]

/-- The original QLPE witness transfers unchanged to this exact integer-SLP
subfamily of matrix DAGs. It gives no bound for arbitrary nc rational gates. -/
theorem qlpe_intSLPEmbed_modular_zero_test (h : QLPE) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (s : ℕ) (c : IntSLP s) (n d : ℕ)
      (env : Fin n → NCMat d), 0 < d →
      ((intSLPEmbed n c).eval env = some 0 ↔ ∀ p : ℕ, p.Prime →
        (p:ℝ) ≤ 2*Real.exp (C*(Real.log (s+2))^(2+ε)) →
        closedIntModEval p d (intSLPEmbed n c) = some 0) := by
  obtain ⟨C,hC,hT⟩ := qlpe_zero_test_by_small_primes h ε hε
  refine ⟨C,hC,?_⟩
  intro s c n d env hd
  rw [intSLPEmbed_zero_iff c env hd]
  constructor
  · intro hc p hp hle
    exact (intSLPEmbed_mod_zero_iff_dvd p d n hd c).mpr ((hT s c).mp hc p hp hle)
  · intro hm
    apply (hT s c).mpr
    intro p hp hle
    exact (intSLPEmbed_mod_zero_iff_dvd p d n hd c).mp (hm p hp hle)


theorem closedIntModGate_reject_const {n k d : ℕ} (p : ℕ) (q : ℚ)
    (hq : q ≠ 1) (r : Fin k → Matrix (Fin d) (Fin d) (ZMod p)) :
    closedIntModGate p (NCGate.const q : NCGate n k) r = none := by
  simp [closedIntModGate,hq]

theorem closedIntModGate_reject_input {n k d : ℕ} (p : ℕ) (i : Fin n)
    (r : Fin k → Matrix (Fin d) (Fin d) (ZMod p)) :
    closedIntModGate p (NCGate.input i : NCGate n k) r = none := rfl

theorem closedIntModGate_reject_inv {n k d : ℕ} (p : ℕ) (i : Fin k)
    (r : Fin k → Matrix (Fin d) (Fin d) (ZMod p)) :
    closedIntModGate p (NCGate.inv i : NCGate n k) r = none := rfl

theorem intSLPEmbed_mod_nonzero (p d n : ℕ) (hd : 0 < d) {s : ℕ} (c : IntSLP s)
    (hc : ¬ (p:ℤ) ∣ c.eval) :
    ∃ M : Matrix (Fin d) (Fin d) (ZMod p),
      closedIntModEval p d (intSLPEmbed n c) = some M ∧ M ≠ 0 := by
  refine ⟨Matrix.scalar (Fin d) (c.modEval p),intSLPEmbed_modEval p d n c,?_⟩
  intro he
  apply hc
  apply (intSLPEmbed_mod_zero_iff_dvd p d n hd c).mp
  rw [intSLPEmbed_modEval,he]

/-- The actual embedded residue evaluator inherits the original half-count
bound on every permitted dyadic interval, with a defined nonzero witness
rather than accepting undefined inverse values. -/
theorem qlpe_intSLPEmbed_half_modular_nonzero (h : QLPE) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (s : ℕ) (c : IntSLP s) (n d : ℕ)
      (env : Fin n → NCMat d), 0 < d →
      (intSLPEmbed n c).eval env ≠ some 0 → ∀ X : ℝ, 2 ≤ X →
      Real.exp (C*(Real.log (s+2))^(2+ε)) ≤ X →
      (dyadicPrimes X).card ≤ 2*((dyadicPrimes X).filter
        (fun p => closedIntModEval p d (intSLPEmbed n c) ≠ some 0)).card ∧
      ∃ p ∈ dyadicPrimes X, ∃ M : Matrix (Fin d) (Fin d) (ZMod p),
        closedIntModEval p d (intSLPEmbed n c) = some M ∧ M ≠ 0 := by
  obtain ⟨C,hC,hT⟩ := qlpe_half_nondivisors h ε hε
  refine ⟨C,hC,?_⟩
  intro s c n d env hd hne X hX hscale
  have hc : c.eval ≠ 0 := fun he => hne ((intSLPEmbed_zero_iff c env hd).mpr he)
  obtain ⟨hcard,p,hp,hnd⟩ := hT s c hc X hX hscale
  refine ⟨?_,p,hp,intSLPEmbed_mod_nonzero p d n hd c hnd⟩
  have he : (dyadicPrimes X).filter
      (fun p => closedIntModEval p d (intSLPEmbed n c) ≠ some 0) =
      (dyadicPrimes X).filter (fun (p:ℕ) => ¬ (p:ℤ) ∣ c.eval) := by
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => not_congr (intSLPEmbed_mod_zero_iff_dvd p d n hd c))
  rw [he]
  exact hcard

end NextRiemannChallenge.CampaignXXI

namespace NextRiemannChallenge.CampaignXXI

/-- Exact frozen binary framing, not a unary encoding of the numerator. -/
theorem encodeNatBinary_double_pow_length (k : ℕ) :
    (encodeNatBinary (2^(2^k))).length = 2*(2^k+1)+1 := by
  rw [encodeNatBinary_length,Nat.size_pow]

/-- Every fixed polynomial power is eventually dominated by two to the
input index, including arbitrary fixed multiplicative constants. -/
theorem exponential_not_bounded_by_fixed_power (A D : ℕ) :
    ¬ ∀ k : ℕ, 2^k ≤ A*(k+1)^D := by
  intro h
  by_cases hA : A=0
  · have hh := h 0
    simp [hA] at hh
  have hAr : 0 < (A:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hA)
  have hp : 0 < (1:ℝ)/(2*(A:ℝ)) := by positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt D (show (1:ℝ)<2 by norm_num)
  have he : ∀ᶠ n : ℕ in atTop, (n:ℝ)^D/(2:ℝ)^n < 1/(2*(A:ℝ)) :=
    ht.eventually (gt_mem_nhds hp)
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let k := N
  have hlt : ((k+1:ℕ):ℝ)^D/(2:ℝ)^(k+1) < 1/(2*(A:ℝ)) :=
    hN (k+1) (by omega)
  have hh : (2:ℝ)^k ≤ (A:ℝ)*((k+1:ℕ):ℝ)^D := by exact_mod_cast h k
  have hh' : (2:ℝ)^(k+1) ≤ (2*(A:ℝ))*((k+1:ℕ):ℝ)^D := by
    rw [pow_succ]
    nlinarith
  have hratio : (1:ℝ)/(2*(A:ℝ)) ≤ ((k+1:ℕ):ℝ)^D/(2:ℝ)^(k+1) := by
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^(k+1))).2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2*(A:ℝ))).2
    -- The previous division was multiplied by a positive scalar.
    nlinarith
  exact not_lt_of_ge hratio hlt

/-- A polynomially encoded sequence cannot have provably exponential output
length under any total native polynomial-time Boolean-word machine. -/
theorem no_native_exponential_materializer (input : ℕ → List Bool)
    (A D : ℕ) (hin : ∀ k, (input k).length ≤ A*(k+1)^D)
    (f : List Bool → List Bool) (hout : ∀ k, 2^k ≤ (f (input k)).length) :
    ¬ Nonempty (Turing.TM2ComputableInPolyTime (fun w : List Bool => w) id f) := by
  rintro ⟨h⟩
  obtain ⟨C,e,_,hC⟩ := tm2_polytime_output_power_bound h
  apply exponential_not_bounded_by_fixed_power (C*(A+1)^e) (D*e)
  intro k
  have hlen : (input k).length+1 ≤ (A+1)*(k+1)^D := by
    have hp : 1 ≤ (k+1)^D := by
      have hpos : 0 < (k+1)^D := by positivity
      omega
    have h := hin k
    rw [Nat.add_mul,Nat.one_mul]
    omega
  calc
    2^k ≤ (f (input k)).length := hout k
    _ ≤ C*((input k).length+1)^e := hC (input k)
    _ ≤ C*((A+1)*(k+1)^D)^e :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen _)
    _ = C*(A+1)^e*(k+1)^(D*e) := by simp [mul_pow,pow_mul,mul_assoc]

/-- The repeated-square program family is canonically indexed by unary fuel.
The input encoding is injective, linear-size, and contains no result bits. -/
def squareProgramTape (k : ℕ) : List Bool := List.replicate k true ++ [false]

theorem squareProgramTape_length (k : ℕ) : (squareProgramTape k).length = k+1 := by
  simp [squareProgramTape]

theorem squareProgramTape_injective : Function.Injective squareProgramTape := by
  intro a b h
  have hl := congrArg List.length h
  simp only [squareProgramTape_length] at hl
  omega

theorem no_native_unary_exponential_materializer (f : List Bool → List Bool)
    (hout : ∀ k, 2^k ≤ (f (squareProgramTape k)).length) :
    ¬ Nonempty (Turing.TM2ComputableInPolyTime (fun w : List Bool => w) id f) := by
  exact no_native_exponential_materializer squareProgramTape 1 1
    (fun k => by simp [squareProgramTape_length]) f hout

end NextRiemannChallenge.CampaignXXI

namespace NextRiemannChallenge.CampaignXXI

/-- The adversarial family uses only the literal scalar 1 and genuine
preexisting-wire references, with no large constant hidden in its input. -/
def doubleSquareDAG : (k : ℕ) → NCDAG 0 (k+2)
  | 0 => .snoc (.snoc .nil (.const 1)) (.add 0 0)
  | k+1 => .snoc (doubleSquareDAG k) (.mul (Fin.last (k+1)) (Fin.last (k+1)))

theorem doubleSquareDAG_regs {d : ℕ} (env : Fin 0 → NCMat d) (k : ℕ) :
    ∃ r : Fin (k+2) → NCMat d,
      (doubleSquareDAG k).registers env = some r ∧
      r (Fin.last (k+1)) = ((2:ℚ)^(2^k)) • (1:NCMat d) := by
  induction k with
  | zero =>
    let r1 : Fin 1 → NCMat d := Fin.snoc Fin.elim0 (1:NCMat d)
    let r2 : Fin 2 → NCMat d := Fin.snoc r1 ((2:ℚ) • (1:NCMat d))
    refine ⟨r2,?_,?_⟩
    · simp [doubleSquareDAG,NCDAG.registers,NCGate.eval,r1,r2,Fin.snoc]
      simp [two_smul]
    · simp only [r2,Fin.snoc_last,pow_zero,pow_one]
  | succ k ih =>
    obtain ⟨r,hr,hv⟩ := ih
    refine ⟨Fin.snoc r (r (Fin.last (k+1))*r (Fin.last (k+1))),?_,?_⟩
    · simp [doubleSquareDAG,NCDAG.registers,NCGate.eval,hr]
    · rw [Fin.snoc_last,hv,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,← pow_add,pow_succ]
      congr 2
      omega

theorem doubleSquareDAG_eval {d : ℕ} (env : Fin 0 → NCMat d) (k : ℕ) :
    (doubleSquareDAG k).eval env = some (((2:ℚ)^(2^k)) • (1:NCMat d)) := by
  obtain ⟨r,hr,hv⟩ := doubleSquareDAG_regs env k
  simp [NCDAG.eval,hr,hv]

/-- Canonical signed rational bit word: sign, self-delimiting binary numerator
magnitude and positive reduced denominator. -/
def explicitRatTape (q : ℚ) : List Bool :=
  decide (q.num < 0) :: (encodeNatBinary q.num.natAbs ++ encodeNatBinary q.den)

theorem explicitRatTape_length (q : ℚ) :
    (explicitRatTape q).length =
      1+(encodeNatBinary q.num.natAbs).length+(encodeNatBinary q.den).length := by
  simp [explicitRatTape]
  omega

theorem explicitRatTape_num_le (q : ℚ) :
    (encodeNatBinary q.num.natAbs).length ≤ (explicitRatTape q).length := by
  rw [explicitRatTape_length]
  omega

theorem explicitRatTape_den_le (q : ℚ) :
    (encodeNatBinary q.den).length ≤ (explicitRatTape q).length := by
  rw [explicitRatTape_length]
  omega

/-- Three-bit operation tags distinguish all six actual typed gate types.
The wire and input indices are encoded by frozen self-delimiting binary coding. -/
def ncGateCode {n k : ℕ} : NCGate n k → List Bool
  | .input i => [false,false,false] ++ encodeNatBinary i.val
  | .const q => [false,false,true] ++ explicitRatTape q
  | .add i j => [false,true,false] ++ encodeNatBinary i.val ++ encodeNatBinary j.val
  | .sub i j => [false,true,true] ++ encodeNatBinary i.val ++ encodeNatBinary j.val
  | .mul i j => [true,false,false] ++ encodeNatBinary i.val ++ encodeNatBinary j.val
  | .inv i => [true,false,true] ++ encodeNatBinary i.val

def ncDAGBody {n : ℕ} : {s : ℕ} → NCDAG n s → List Bool
  | _, .nil => []
  | _, .snoc c g => ncDAGBody c ++ ncGateCode g

def ncDAGCode {n s : ℕ} (c : NCDAG n s) : List Bool :=
  encodeNatBinary n ++ encodeNatBinary s ++ ncDAGBody c

/-- Here the evaluated circuit is constant, so no environment values are
needed on the input tape. Dimension is explicitly included, not suppressed. -/
def ncTableauInputTape (d k : ℕ) : List Bool :=
  encodeNatBinary d ++ ncDAGCode (doubleSquareDAG k)

theorem encodeNatBinary_size_linear_bound (n : ℕ) :
    (encodeNatBinary n).length ≤ 2*n+1 := by
  rw [encodeNatBinary_length]
  have h := Nat.size_le.mpr n.lt_two_pow_self
  omega

theorem doubleSquareDAG_body_length_bound (k : ℕ) :
    (ncDAGBody (doubleSquareDAG k)).length ≤ 15*(k+1)^2 := by
  induction k with
  | zero =>
    norm_num [doubleSquareDAG,ncDAGBody,ncGateCode,explicitRatTape,encodeNatBinary_length]
  | succ k ih =>
    simp only [doubleSquareDAG,ncDAGBody,ncGateCode,List.length_append,List.length_cons,
      List.length_nil,Fin.val_last]
    have h := encodeNatBinary_size_linear_bound (k+1)
    nlinarith [Nat.zero_le k]

theorem ncTableauInputTape_length_bound (d k : ℕ) :
    (ncTableauInputTape d k).length ≤ ((encodeNatBinary d).length+25)*(k+1)^2 := by
  simp only [ncTableauInputTape,ncDAGCode,List.length_append]
  have h0 := encodeNatBinary_size_linear_bound 0
  have h1 := encodeNatBinary_size_linear_bound (k+2)
  have hb := doubleSquareDAG_body_length_bound k
  have hp : 1 ≤ (k+1)^2 := by
    have hpos : 0 < (k+1)^2 := by positivity
    omega
  have hm := Nat.mul_le_mul_left (encodeNatBinary d).length hp
  nlinarith [Nat.zero_le k]

/-- Actual row-major tape of every explicit reduced-rational matrix entry. -/
def ncMatrixTape {d : ℕ} (M : NCMat d) : List Bool :=
  (List.ofFn fun i : Fin d =>
    (List.ofFn fun j : Fin d => explicitRatTape (M i j)).flatten).flatten

def ncRegisterTape {s d : ℕ} (r : Fin s → NCMat d) : List Bool :=
  (List.ofFn fun j : Fin s => ncMatrixTape (r j)).flatten

theorem word_length_le_flatten_of_mem {words : List (List Bool)}
    {word : List Bool} (h : word ∈ words) : word.length ≤ words.flatten.length := by
  rw [List.length_flatten]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨word,h,rfl⟩)

theorem ncRegisterTape_entry_length {s d : ℕ} (r : Fin s → NCMat d)
    (j : Fin s) (i l : Fin d) :
    (explicitRatTape (r j i l)).length ≤ (ncRegisterTape r).length := by
  unfold ncRegisterTape ncMatrixTape
  apply le_trans (word_length_le_flatten_of_mem (words :=
    List.ofFn (fun l' : Fin d => explicitRatTape (r j i l'))) (by
      apply List.mem_ofFn.mpr
      exact ⟨l,rfl⟩))
  apply le_trans (word_length_le_flatten_of_mem (words :=
    List.ofFn (fun i' : Fin d =>
      (List.ofFn fun j' : Fin d => explicitRatTape (r j i' j')).flatten)) (by
      apply List.mem_ofFn.mpr
      exact ⟨i,rfl⟩))
  apply word_length_le_flatten_of_mem
  apply List.mem_ofFn.mpr
  exact ⟨j,rfl⟩

theorem doubleSquareDAG_last_entry {d : ℕ} (env : Fin 0 → NCMat d) (k : ℕ)
    (r : Fin (k+2) → NCMat d) (hr : (doubleSquareDAG k).registers env = some r)
    (i : Fin d) : r (Fin.last (k+1)) i i = ((2^(2^k):ℕ):ℚ) := by
  have he := doubleSquareDAG_eval env k
  simp only [NCDAG.eval,hr,Option.map_some,Option.some.injEq] at he
  rw [he]
  simp

theorem doubleSquareDAG_tableau_length {d : ℕ} (env : Fin 0 → NCMat d) (k : ℕ)
    (r : Fin (k+2) → NCMat d) (hr : (doubleSquareDAG k).registers env = some r)
    (i : Fin d) : 2*(2^k+1)+1 ≤ (ncRegisterTape r).length := by
  have he := doubleSquareDAG_last_entry env k r hr i
  have hnum : (r (Fin.last (k+1)) i i).num.natAbs = 2^(2^k) := by
    rw [he]
    simp
  have h1 := explicitRatTape_num_le (r (Fin.last (k+1)) i i)
  rw [hnum,encodeNatBinary_double_pow_length] at h1
  exact h1.trans (ncRegisterTape_entry_length r (Fin.last (k+1)) i i)

/-- An exact all-register tableau materializer is impossible at every fixed
nonzero dimension, even on this explicit input family with polynomial length. -/
theorem no_native_exact_register_materializer (d : ℕ) (hd : 0 < d)
    (f : List Bool → List Bool)
    (h : ∀ k, ∃ r : Fin (k+2) → NCMat d,
      (doubleSquareDAG k).registers (Fin.elim0 : Fin 0 → NCMat d) = some r ∧
      f (ncTableauInputTape d k) = ncRegisterTape r) :
    ¬ Nonempty (Turing.TM2ComputableInPolyTime (fun w : List Bool => w) id f) := by
  apply no_native_exponential_materializer (ncTableauInputTape d)
    ((encodeNatBinary d).length+25) 2 (ncTableauInputTape_length_bound d) f
  intro k
  obtain ⟨r,hr,he⟩ := h k
  rw [he]
  have hb := doubleSquareDAG_tableau_length (Fin.elim0 : Fin 0 → NCMat d)
    k r hr ⟨0,hd⟩
  omega

/-- Concrete non-vacuity: a two-gate constant program has an exact short
tableau (dimension 1), with a genuinely nonidentity final value. -/
theorem doubleSquareDAG_short_nonidentity :
    ∃ r : Fin 2 → NCMat 1,
      (doubleSquareDAG 0).registers (Fin.elim0 : Fin 0 → NCMat 1) = some r ∧
      r (Fin.last 1) 0 0 = 2 ∧ (ncRegisterTape r).length = 16 := by
  let r : Fin 2 → NCMat 1 := Fin.snoc (Fin.snoc Fin.elim0 (1:NCMat 1))
    ((2:ℚ) • (1:NCMat 1))
  refine ⟨r,?_,?_,?_⟩
  · simp [doubleSquareDAG,NCDAG.registers,NCGate.eval,r,Fin.snoc,two_smul]
  · simp only [r,Fin.snoc_last]
    simp
  · simp [ncRegisterTape,ncMatrixTape,r,List.ofFn_succ,Fin.snoc,explicitRatTape,
      encodeNatBinary_length]
    decide


/-- Explicit evaluation witnesses contain the matrix dimension, the input
matrices, and every evaluated register. No gate result is encoded symbolically. -/
def ncWitnessTape {n s d : ℕ} (env : Fin n → NCMat d) (r : Fin s → NCMat d) :
    List Bool := encodeNatBinary d ++ ncRegisterTape env ++ ncRegisterTape r

theorem ncWitnessTape_register_length {n s d : ℕ} (env : Fin n → NCMat d)
    (r : Fin s → NCMat d) : (ncRegisterTape r).length ≤ (ncWitnessTape env r).length := by
  simp [ncWitnessTape]
  omega

def NCDAG.HasNonzeroEvaluation {n s : ℕ} (c : NCDAG n (s+1)) : Prop :=
  ∃ (d : ℕ), 0 < d ∧ ∃ (env : Fin n → NCMat d) (V : NCMat d),
    c.eval env = some V ∧ V ≠ 0

theorem doubleSquareDAG_defined_nonzero {d : ℕ} (hd : 0 < d)
    (env : Fin 0 → NCMat d) (k : ℕ) :
    ∃ V : NCMat d, (doubleSquareDAG k).eval env = some V ∧ V ≠ 0 := by
  refine ⟨_,doubleSquareDAG_eval env k,?_⟩
  intro h
  let i : Fin d := ⟨0,hd⟩
  have he := congrArg (fun M : NCMat d => M i i) h
  simp at he

theorem doubleSquareDAG_hasNonzeroEvaluation (k : ℕ) :
    (doubleSquareDAG k).HasNonzeroEvaluation := by
  obtain ⟨V,hV,hne⟩ := doubleSquareDAG_defined_nonzero (by decide : 0 < (1:ℕ))
    (Fin.elim0 : Fin 0 → NCMat 1) k
  exact ⟨1,by decide,Fin.elim0,V,hV,hne⟩

theorem doubleSquareDAG_code_length_bound (k : ℕ) :
    (ncDAGCode (doubleSquareDAG k)).length ≤ 26*(k+1)^2 := by
  have h := ncTableauInputTape_length_bound 0 k
  simp [ncTableauInputTape,encodeNatBinary_length] at h
  omega

/-- Candidate subjected to the falsification test: global polynomial bit-size
for a complete explicit rational tableau of any genuinely nonzero DAG.
Witness dimension is existential and unrestricted. -/
def PolynomialExplicitTableau : Prop :=
  ∃ A D : ℕ, ∀ (n s : ℕ) (c : NCDAG n (s+1)), c.HasNonzeroEvaluation →
    ∃ (d : ℕ), 0 < d ∧ ∃ (env : Fin n → NCMat d) (r : Fin (s+1) → NCMat d),
      c.registers env = some r ∧ r (Fin.last s) ≠ 0 ∧
      (ncWitnessTape env r).length ≤ A*((ncDAGCode c).length+1)^D

/-- No positive dimension can save the explicit-bit tableau conjecture.
The repeated-square family uses only 1, addition, and wire-reused products. -/
theorem polynomialExplicitTableau_refuted : ¬ PolynomialExplicitTableau := by
  rintro ⟨A,D,h⟩
  apply exponential_not_bounded_by_fixed_power (A*27^D) (2*D)
  intro k
  obtain ⟨d,hd,env,r,hr,_,hlen⟩ := h 0 (k+1) (doubleSquareDAG k)
    (doubleSquareDAG_hasNonzeroEvaluation k)
  have hout := doubleSquareDAG_tableau_length env k r hr ⟨0,hd⟩
  have hcode := doubleSquareDAG_code_length_bound k
  have hin : (ncDAGCode (doubleSquareDAG k)).length+1 ≤ 27*(k+1)^2 := by
    have hpos : 0 < (k+1)^2 := by positivity
    omega
  calc
    2^k ≤ 2*(2^k+1)+1 := by omega
    _ ≤ (ncRegisterTape r).length := hout
    _ ≤ (ncWitnessTape env r).length := ncWitnessTape_register_length env r
    _ ≤ A*((ncDAGCode (doubleSquareDAG k)).length+1)^D := hlen
    _ ≤ A*(27*(k+1)^2)^D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin _)
    _ = A*27^D*(k+1)^(2*D) := by simp [mul_pow,pow_mul,mul_assoc]

end NextRiemannChallenge.CampaignXXI
namespace NextRiemannChallenge.CampaignXXI

theorem explicitRatTape_prefix (q r : ℚ) (xs ys : List Bool)
    (h : explicitRatTape q ++ xs = explicitRatTape r ++ ys) : q=r ∧ xs=ys := by
  simp only [explicitRatTape,List.cons_append,List.append_assoc,List.cons.injEq] at h
  have hsign : q.num < 0 ↔ r.num < 0 := by
    by_cases hq : q.num < 0 <;> by_cases hr : r.num < 0 <;> simp [hq,hr] at h ⊢
  obtain ⟨hn,ht⟩ := encodeNatBinary_prefix q.num.natAbs r.num.natAbs
    (encodeNatBinary q.den ++ xs) (encodeNatBinary r.den ++ ys) h.2
  obtain ⟨hd,he⟩ := encodeNatBinary_prefix q.den r.den xs ys ht
  refine ⟨?_,he⟩
  apply Rat.ext
  · rcases Int.natAbs_eq_natAbs_iff.mp hn with hn' | hn'
    · exact hn'
    · omega
  · exact hd

theorem explicitRatTape_injective : Function.Injective explicitRatTape := by
  intro q r h
  exact (explicitRatTape_prefix q r [] [] (by simpa using h)).1

theorem twoNatCodes_prefix (a b c d : ℕ) (xs ys : List Bool)
    (h : encodeNatBinary a ++ (encodeNatBinary b ++ xs) =
      encodeNatBinary c ++ (encodeNatBinary d ++ ys)) :
    a=c ∧ b=d ∧ xs=ys := by
  obtain ⟨h1,ht⟩ := encodeNatBinary_prefix a c _ _ h
  obtain ⟨h2,h3⟩ := encodeNatBinary_prefix b d xs ys ht
  exact ⟨h1,h2,h3⟩

theorem ncGateCode_prefix {n k : ℕ} (g g' : NCGate n k)
    (xs ys : List Bool) (h : ncGateCode g ++ xs = ncGateCode g' ++ ys) :
    g=g' ∧ xs=ys := by
  cases g <;> cases g' <;>
    simp only [ncGateCode,List.append_assoc,List.cons_append,List.nil_append,
      List.cons.injEq,Bool.false_eq_true,Bool.true_eq_false,true_and,false_and,
      and_false] at h
  · rename_i i j
    obtain ⟨hi,ht⟩ := encodeNatBinary_prefix i.val j.val xs ys h
    exact ⟨congrArg NCGate.input (Fin.ext hi),ht⟩
  · rename_i q r
    obtain ⟨hq,ht⟩ := explicitRatTape_prefix q r xs ys h
    exact ⟨congrArg NCGate.const hq,ht⟩
  · rename_i i j i' j'
    obtain ⟨hi,hj,ht⟩ := twoNatCodes_prefix i.val j.val i'.val j'.val xs ys h
    have h1 := Fin.ext hi
    have h2 := Fin.ext hj
    subst i'; subst j'
    exact ⟨rfl,ht⟩
  · rename_i i j i' j'
    obtain ⟨hi,hj,ht⟩ := twoNatCodes_prefix i.val j.val i'.val j'.val xs ys h
    have h1 := Fin.ext hi
    have h2 := Fin.ext hj
    subst i'; subst j'
    exact ⟨rfl,ht⟩
  · rename_i i j i' j'
    obtain ⟨hi,hj,ht⟩ := twoNatCodes_prefix i.val j.val i'.val j'.val xs ys h
    have h1 := Fin.ext hi
    have h2 := Fin.ext hj
    subst i'; subst j'
    exact ⟨rfl,ht⟩
  · rename_i i j
    obtain ⟨hi,ht⟩ := encodeNatBinary_prefix i.val j.val xs ys h
    exact ⟨congrArg NCGate.inv (Fin.ext hi),ht⟩

theorem ncGateCode_injective (n k : ℕ) : Function.Injective (@ncGateCode n k) := by
  intro g g' h
  exact (ncGateCode_prefix g g' [] [] (by simpa using h)).1

theorem ncDAGBody_prefix {n s : ℕ} (c c' : NCDAG n s) (xs ys : List Bool)
    (h : ncDAGBody c ++ xs = ncDAGBody c' ++ ys) : c=c' ∧ xs=ys := by
  induction c generalizing xs ys with
  | nil =>
    cases c'
    exact ⟨rfl,by simpa [ncDAGBody] using h⟩
  | @snoc k c g ih =>
    cases c' with
    | snoc c' g' =>
      simp only [ncDAGBody,List.append_assoc] at h
      obtain ⟨he,ht⟩ := ih c' _ _ h
      obtain ⟨hg,hrest⟩ := ncGateCode_prefix g g' xs ys ht
      subst c'; subst g'
      exact ⟨rfl,hrest⟩

theorem ncDAGCode_injective (n s : ℕ) : Function.Injective (@ncDAGCode n s) := by
  intro c c' h
  have hb : ncDAGBody c = ncDAGBody c' := by
    simpa [ncDAGCode,List.append_assoc] using h
  exact (ncDAGBody_prefix c c' [] [] (by simpa using hb)).1

end NextRiemannChallenge.CampaignXXI
namespace NextRiemannChallenge.CampaignXXI

/-- Reciprocal scalar identity matrices are genuine two-sided inverses. -/
theorem scalarIdentity_inv_pair {d : ℕ} (q : ℚ) (hq : q ≠ 0) :
    (q • (1:NCMat d)) * (q⁻¹ • (1:NCMat d)) = 1 ∧
      (q⁻¹ • (1:NCMat d)) * (q • (1:NCMat d)) = 1 := by
  constructor
  · rw [smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,mul_inv_cancel₀ hq,one_smul]
  · rw [smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,inv_mul_cancel₀ hq,one_smul]

theorem scalarIdentity_isUnit {d : ℕ} (q : ℚ) (hq : q ≠ 0) :
    IsUnit (q • (1:NCMat d)) :=
  ⟨⟨q • (1:NCMat d),q⁻¹ • (1:NCMat d),
    (scalarIdentity_inv_pair q hq).1,(scalarIdentity_inv_pair q hq).2⟩,rfl⟩

theorem scalarIdentity_nonsing_inv {d : ℕ} (q : ℚ) (hq : q ≠ 0) :
    (q • (1:NCMat d))⁻¹ = q⁻¹ • (1:NCMat d) := by
  let A := q • (1:NCMat d)
  let B := q⁻¹ • (1:NCMat d)
  have hu : IsUnit A := scalarIdentity_isUnit q hq
  have hAB : A*B=1 := (scalarIdentity_inv_pair q hq).1
  have hAinv : A⁻¹*A=1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hu)
  calc
    A⁻¹ = A⁻¹*1 := (mul_one _).symm
    _ = A⁻¹*(A*B) := by rw [hAB]
    _ = (A⁻¹*A)*B := by rw [mul_assoc]
    _ = B := by rw [hAinv,one_mul]

def inverseDoubleSquareDAG (k : ℕ) : NCDAG 0 (k+3) :=
  .snoc (doubleSquareDAG k) (.inv (Fin.last (k+1)))

theorem inverseDoubleSquareDAG_regs {d : ℕ} (env : Fin 0 → NCMat d) (k : ℕ) :
    ∃ r : Fin (k+3) → NCMat d,
      (inverseDoubleSquareDAG k).registers env = some r ∧
      r (Fin.last (k+2)) = ((2:ℚ)^(2^k))⁻¹ • (1:NCMat d) := by
  obtain ⟨r,hr,hv⟩ := doubleSquareDAG_regs env k
  refine ⟨Fin.snoc r (((2:ℚ)^(2^k))⁻¹ • (1:NCMat d)),?_,?_⟩
  · have hq : (2:ℚ)^(2^k) ≠ 0 := by positivity
    have hu : IsUnit (((2:ℚ)^(2^k)) • (1:NCMat d)) := scalarIdentity_isUnit _ hq
    simp [inverseDoubleSquareDAG,NCDAG.registers,NCGate.eval,hr,hv,hu,
      scalarIdentity_nonsing_inv ((2:ℚ)^(2^k)) hq]
  · exact Fin.snoc_last _ _

theorem inverseDoubleSquareDAG_eval {d : ℕ} (env : Fin 0 → NCMat d) (k : ℕ) :
    (inverseDoubleSquareDAG k).eval env =
      some (((2:ℚ)^(2^k))⁻¹ • (1:NCMat d)) := by
  obtain ⟨r,hr,hv⟩ := inverseDoubleSquareDAG_regs env k
  simp [NCDAG.eval,hr,hv]

theorem inverseDoubleSquareDAG_last_den {d : ℕ} (env : Fin 0 → NCMat d) (k : ℕ)
    (r : Fin (k+3) → NCMat d) (hr : (inverseDoubleSquareDAG k).registers env = some r)
    (i : Fin d) : (r (Fin.last (k+2)) i i).den = 2^(2^k) := by
  have h := inverseDoubleSquareDAG_eval env k
  simp only [NCDAG.eval,hr,Option.map_some,Option.some.injEq] at h
  rw [h]
  simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  rw [Rat.den_inv_of_ne_zero (by positivity)]
  have hn : (2:ℚ)^(2^k) = ((2^(2^k):ℕ):ℚ) := by norm_cast
  rw [hn]
  simp

/-- Exponential denominator bits arise even with every final entry of
absolute value at most one. This is not just output-magnitude inflation. -/
theorem inverseDoubleSquareDAG_final_entry_abs_le_one {d : ℕ}
    (env : Fin 0 → NCMat d) (k : ℕ) (r : Fin (k+3) → NCMat d)
    (hr : (inverseDoubleSquareDAG k).registers env = some r) (i j : Fin d) :
    |r (Fin.last (k+2)) i j| ≤ 1 := by
  have h := inverseDoubleSquareDAG_eval env k
  simp only [NCDAG.eval,hr,Option.map_some,Option.some.injEq] at h
  rw [h]
  by_cases hij : i=j
  · subst j
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2))
  · simp [hij]

theorem inverseDoubleSquareDAG_tableau_length {d : ℕ} (env : Fin 0 → NCMat d)
    (k : ℕ) (r : Fin (k+3) → NCMat d)
    (hr : (inverseDoubleSquareDAG k).registers env = some r) (i : Fin d) :
    2*(2^k+1)+1 ≤ (ncRegisterTape r).length := by
  have hden := inverseDoubleSquareDAG_last_den env k r hr i
  have h1 := explicitRatTape_den_le (r (Fin.last (k+2)) i i)
  rw [hden,encodeNatBinary_double_pow_length] at h1
  exact h1.trans (ncRegisterTape_entry_length r (Fin.last (k+2)) i i)

end NextRiemannChallenge.CampaignXXI
namespace NextRiemannChallenge.CampaignXXI

/-- Prime-field reduction is partial even for rational constants. It rejects
a denominator that reduces to zero and every singular inverse. -/
noncomputable def NCGate.primeEval {n k d p : ℕ} [Fact p.Prime]
    (g : NCGate n k) (env : Fin n → Matrix (Fin d) (Fin d) (ZMod p))
    (r : Fin k → Matrix (Fin d) (Fin d) (ZMod p)) :
    Option (Matrix (Fin d) (Fin d) (ZMod p)) := by
  classical
  exact match g with
  | .input i => some (env i)
  | .const q => if (q.den : ZMod p) = 0 then none else
      some (((q.num : ZMod p) / (q.den : ZMod p)) • 1)
  | .add i j => some (r i+r j)
  | .sub i j => some (r i-r j)
  | .mul i j => some (r i*r j)
  | .inv i => if IsUnit (r i) then some (r i)⁻¹ else none

noncomputable def NCDAG.primeRegisters {n d p : ℕ} [Fact p.Prime] :
    {s : ℕ} → NCDAG n s →
    (Fin n → Matrix (Fin d) (Fin d) (ZMod p)) →
    Option (Fin s → Matrix (Fin d) (Fin d) (ZMod p))
  | _, .nil, _ => some Fin.elim0
  | _, .snoc c g, env => do
    let r ← c.primeRegisters env
    let v ← g.primeEval env r
    pure (Fin.snoc r v)

noncomputable def NCDAG.primeEval {n d p s : ℕ} [Fact p.Prime] (c : NCDAG n (s+1))
    (env : Fin n → Matrix (Fin d) (Fin d) (ZMod p)) :
    Option (Matrix (Fin d) (Fin d) (ZMod p)) :=
  (c.primeRegisters env).map (fun r => r (Fin.last s))

theorem primeEval_inverse_undefined {n k d p : ℕ} [Fact p.Prime] (i : Fin k)
    (env : Fin n → Matrix (Fin d) (Fin d) (ZMod p))
    (r : Fin k → Matrix (Fin d) (Fin d) (ZMod p))
    (h : ¬ IsUnit (r i)) : (NCGate.inv i).primeEval env r = none := by
  classical
  simp [NCGate.primeEval,h]

theorem primeEval_zero_denominator_undefined {n k d p : ℕ} [Fact p.Prime] (q : ℚ)
    (env : Fin n → Matrix (Fin d) (Fin d) (ZMod p))
    (r : Fin k → Matrix (Fin d) (Fin d) (ZMod p))
    (h : (q.den : ZMod p) = 0) : (NCGate.const q).primeEval env r = none := by
  classical
  simp [NCGate.primeEval,h]

/-- For each prime p, even a two-wire closed rational inverse can be
defined over Q but undefined in characteristic p. -/
def invertPrimeDAG (p : ℕ) : NCDAG 0 2 :=
  .snoc (.snoc .nil (.const (p : ℚ))) (.inv 0)

theorem invertPrimeDAG_rational_defined (p : ℕ) (hp : p.Prime) {d : ℕ}
    (env : Fin 0 → NCMat d) :
    (invertPrimeDAG p).eval env = some ((p : ℚ)⁻¹ • (1 : NCMat d)) := by
  classical
  have hq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp [invertPrimeDAG,NCDAG.eval,NCDAG.registers,NCGate.eval,Fin.snoc,
    scalarIdentity_isUnit _ hq,scalarIdentity_nonsing_inv _ hq]

theorem invertPrimeDAG_mod_undefined (p d : ℕ) [Fact p.Prime] (hd : 0 < d)
    (env : Fin 0 → Matrix (Fin d) (Fin d) (ZMod p)) :
    (invertPrimeDAG p).primeEval env = none := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  simp [invertPrimeDAG,NCDAG.primeEval,NCDAG.primeRegisters,NCGate.primeEval,Fin.snoc]

end NextRiemannChallenge.CampaignXXI
