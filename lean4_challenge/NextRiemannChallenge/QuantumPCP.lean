module

public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Matrix.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge.QuantumPCP
open scoped BigOperators

abbrev QState (n : ℕ) := Fin n → Fin 2
structure LocalTerm (n k : ℕ) where
  support : Fin k ↪ Fin n
  entry : Matrix (QState k) (QState k) ℚ

structure LHInstance (k : ℕ) where
  n : ℕ
  terms : List (LocalTerm n k)
  a : ℚ
  b : ℚ

abbrev Outside {n k : ℕ} (a : LocalTerm n k) :=
  {i : Fin n // i ∉ Set.range a.support}

noncomputable def localSplit {n k : ℕ} (a : LocalTerm n k) :
    Fin k ⊕ Outside a ≃ Fin n := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective a.support a.support.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range a.support))

noncomputable def stateEquiv {n k : ℕ} (a : LocalTerm n k) :
    QState n ≃ ((Outside a → Fin 2) × QState k) :=
  (Equiv.arrowCongr (localSplit a).symm (Equiv.refl _)).trans
    ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Outside a => Fin 2)).trans
      (Equiv.prodComm _ _))

noncomputable def join {n k : ℕ} (a : LocalTerm n k) (z : Outside a → Fin 2)
    (u : QState k) : QState n := (stateEquiv a).symm (z, u)

noncomputable def normSq {ι : Type*} [Fintype ι] (ψ : ι → ℝ) : ℝ := ∑ x, ψ x ^ 2

noncomputable def localEnergy {n k : ℕ} (a : LocalTerm n k) (ψ : QState k → ℝ) : ℝ :=
  ∑ u, ∑ v, ψ u * (a.entry u v : ℝ) * ψ v

def LocalTerm.Valid {n k : ℕ} (a : LocalTerm n k) : Prop :=
  (∀ u v, a.entry u v = a.entry v u) ∧
    ∀ ψ, 0 ≤ localEnergy a ψ ∧ localEnergy a ψ ≤ normSq ψ

noncomputable def termEnergy {n k : ℕ} (a : LocalTerm n k) (ψ : QState n → ℝ) : ℝ := by
  classical
  exact ∑ z : Outside a → Fin 2, localEnergy a (fun u => ψ (join a z u))

noncomputable def hamEnergy {n k : ℕ} (as : List (LocalTerm n k)) (ψ : QState n → ℝ) : ℝ :=
  (as.map (fun a => termEnergy a ψ)).sum / as.length

/-- Self-delimiting block: unary bit length, delimiter, then the unmodified bits. -/
def bitFrame (x : List Bool) : List Bool := List.replicate x.length false ++ true :: x

def bitPack : List (List Bool) → List Bool
  | [] => []
  | x :: xs => bitFrame x ++ bitPack xs

/-- Lexicographic enumeration of the binary coordinate strings, including the empty string. -/
def qubitWords : (k : ℕ) → List (QState k)
  | 0 => [Fin.elim0]
  | k+1 => (qubitWords k).map (Fin.cons 0) ++ (qubitWords k).map (Fin.cons 1)

def encodeRat (x : ℚ) : List Bool :=
  bitPack [x.num.toNat.bits, (-x.num).toNat.bits, x.den.bits]

def encodeTerm {n k : ℕ} (t : LocalTerm n k) : List Bool :=
  bitPack [bitPack (List.ofFn fun i => (t.support i).val.bits),
    bitPack ((qubitWords k).map fun i =>
      bitPack ((qubitWords k).map fun j => encodeRat (t.entry i j)))]

/-- Unary qubit count; all remaining data are sparse, ordered, exact binary fields. -/
def encode {k : ℕ} (I : LHInstance k) : List Bool :=
  bitPack [List.replicate I.n true, bitPack (I.terms.map encodeTerm), encodeRat I.a, encodeRat I.b]

/-- All syntax is finite. Positivity, contraction and thresholds are mathematical promises. -/
def LHInstance.Valid {k : ℕ} (I : LHInstance k) : Prop :=
  k ≤ I.n ∧ I.terms ≠ [] ∧ 0 ≤ I.a ∧ I.a < I.b ∧ I.b ≤ 1 ∧
    ∀ A ∈ I.terms, A.Valid

def LHInstance.Yes {k : ℕ} (I : LHInstance k) : Prop :=
  ∃ ψ : QState I.n → ℝ, normSq ψ = 1 ∧ hamEnergy I.terms ψ ≤ (I.a : ℝ)

def LHInstance.No {k : ℕ} (I : LHInstance k) : Prop :=
  ∀ ψ : QState I.n → ℝ, normSq ψ = 1 → (I.b : ℝ) ≤ hamEnergy I.terms ψ

-- This is deterministic classical gap amplification, not the quantum-reduction/games variant.
-- The fixed output locality and energy-density gap precede all source exponents and inputs.
def HamiltonianQuantumPCP : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∃ a₀ b₀ : ℚ, 0 ≤ a₀ ∧ a₀ < b₀ ∧ b₀ ≤ 1 ∧
    ∀ c : ℕ, ∃ f : LHInstance 2 → LHInstance k,
      Nonempty (Turing.TM2ComputableInPolyTime encode encode f) ∧
      ∀ I : LHInstance 2, I.Valid →
        1 / ((I.n + 1 : ℕ) : ℚ)^c ≤ I.b - I.a →
        (I.Yes ∨ I.No) →
        (f I).Valid ∧ (f I).a = a₀ ∧ (f I).b = b₀ ∧
          (I.Yes → (f I).Yes) ∧ (I.No → (f I).No)

end NextRiemannChallenge.QuantumPCP
