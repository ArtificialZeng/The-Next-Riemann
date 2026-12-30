module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge
open Polynomial Finset Filter
open scoped BigOperators Topology

def Admissible (Ps : List (Polynomial ℤ)) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ n : ℤ, ∀ P ∈ Ps, ¬ (p : ℤ) ∣ P.eval n

def PrimePolynomialFamily (Ps : List (Polynomial ℤ)) : Prop :=
  Ps ≠ [] ∧ ∀ P ∈ Ps, Irreducible P ∧ 0 < P.natDegree ∧ 0 < P.leadingCoeff

def SchinzelH : Prop :=
  ∀ Ps, PrimePolynomialFamily Ps → Admissible Ps →
    ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∀ P ∈ Ps, Nat.Prime (P.eval (n : ℤ)).toNat

noncomputable def PolyPartition (Ps : List (Polynomial ℤ)) (X : ℕ) (z : ℂ) : ℂ :=
  (∑ n ∈ Finset.Ico X (2 * X), z ^ ((Ps.map fun P =>
    ((P.eval (n : ℤ)).natAbs.primeFactors.card - 1)).sum)) / (X : ℂ)

def PolyUFZTF : Prop :=
  ∀ Ps, PrimePolynomialFamily Ps → Ps.Pairwise (fun P Q => ¬ Associated P Q) →
    Admissible Ps → ∃ δ : ℝ, 0 < δ ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧
      ∀ X ≥ X₀, (∀ n ∈ Finset.Ico X (2 * X), ∀ P ∈ Ps, 2 ≤ P.eval (n : ℤ)) →
        ∀ z : ℂ, (∃ t : ℝ, t ∈ Set.Icc 0 1 ∧ ‖z - (t : ℂ)‖ < δ) →
          PolyPartition Ps X z ≠ 0

def StrongGoldbach : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

-- [QUARANTINED CALIBRATION ONLY: Dec 14 external all-orders correlation claim]
def MultiPointChowla : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ h : Fin k → ℕ, Function.Injective h →
    Tendsto (fun N : ℕ => ((∑ n ∈ Finset.range N,
      ∏ i : Fin k, (ArithmeticFunction.liouville (n + 1 + h i) : ℝ)) / (N : ℝ))) atTop (𝓝 0)

noncomputable def oddZetaFamily : Option ℕ → ℂ
  | none => (Real.pi : ℂ)
  | some n => riemannZeta ((2 * n + 3 : ℕ) : ℂ)

-- [QUARANTINED CALIBRATION ONLY: Dec 11 external claim over Qbar]
def OddZetaAlgebraicIndependence : Prop :=
  AlgebraicIndependent ℚ oddZetaFamily

-- Each gate extends a register file containing the initial 1 and all earlier results.
inductive IntSLP : ℕ → Type
  | one : IntSLP 0
  | add {n : ℕ} : IntSLP n → Fin (n + 1) → Fin (n + 1) → IntSLP (n + 1)
  | sub {n : ℕ} : IntSLP n → Fin (n + 1) → Fin (n + 1) → IntSLP (n + 1)
  | mul {n : ℕ} : IntSLP n → Fin (n + 1) → Fin (n + 1) → IntSLP (n + 1)

def IntSLP.registers : {s : ℕ} → IntSLP s → Fin (s + 1) → ℤ
  | _, .one => fun _ => 1
  | _, .add c i j => Fin.snoc c.registers (c.registers i + c.registers j)
  | _, .sub c i j => Fin.snoc c.registers (c.registers i - c.registers j)
  | _, .mul c i j => Fin.snoc c.registers (c.registers i * c.registers j)

def IntSLP.eval {s : ℕ} (c : IntSLP s) : ℤ := c.registers (Fin.last s)

noncomputable def dyadicPrimes (X : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor (2 * X) + 1)).filter fun p => p.Prime ∧ X ≤ (p : ℝ)

def QLPE : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, ∀ c : IntSLP s,
    c.eval ≠ 0 → ∀ X : ℝ, 2 ≤ X →
      Real.exp (C * (Real.log (s + 2)) ^ (2 + ε)) ≤ X →
        2 * ((dyadicPrimes X).filter fun (p : ℕ) => (p : ℤ) ∣ c.eval).card ≤ (dyadicPrimes X).card

end NextRiemannChallenge

namespace NextRiemannChallenge

-- Gates reference previously emitted wires, not recursively duplicated formulae.
inductive BoolGate (I : Type) (k : ℕ) where
  | input : I → BoolGate I k
  | const : Bool → BoolGate I k
  | neg : Fin k → BoolGate I k
  | conj : Fin k → Fin k → BoolGate I k
  | disj : Fin k → Fin k → BoolGate I k

inductive BoolCircuit (I : Type) : ℕ → Type where
  | nil : BoolCircuit I 0
  | snoc {k : ℕ} : BoolCircuit I k → BoolGate I k → BoolCircuit I (k + 1)

def BoolGate.eval {I : Type} {k : ℕ} (x : I → Bool) (w : Fin k → Bool) :
    BoolGate I k → Bool
  | .input i => x i
  | .const b => b
  | .neg i => !(w i)
  | .conj i j => w i && w j
  | .disj i j => w i || w j

def BoolCircuit.eval {I : Type} (x : I → Bool) :
    {k : ℕ} → BoolCircuit I k → Fin k → Bool
  | _, .nil => Fin.elim0
  | _, .snoc c g => Fin.lastCases (g.eval x (eval x c)) (eval x c)

noncomputable def graphBits {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Fin n × Fin n) → Bool := fun ij => @decide (G.Adj ij.1 ij.2) (Classical.propDecidable _)

-- One circuit for each (n, k); combining the n+1 possible k's costs only polynomial overhead.
def CliqueLowerBound : Prop :=
  ∀ d a : ℕ, 0 < a → ∃ n k : ℕ, 0 < n ∧ k ≤ n ∧
    ∀ (s : ℕ) (c : BoolCircuit (Fin n × Fin n) s) (out : Fin s),
      (∀ G : SimpleGraph (Fin n), c.eval (graphBits G) out = true ↔
        ∃ S : Finset (Fin n), G.IsNClique k S) → a * (n + 1)^d < s

inductive Formula where
  | var : ℕ → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula

def Formula.neg (p : Formula) : Formula := .imp p .bot
def Formula.equiv (p q : Formula) : Formula := ((p.imp q).imp (q.imp p).neg).neg

def Formula.eval : Formula → (ℕ → Prop) → Prop
  | .var i, v => v i
  | .bot, _ => False
  | .imp p q, v => p.eval v → q.eval v

def Formula.Tautology (p : Formula) : Prop := ∀ v : ℕ → Prop, p.eval v

def Formula.Bounded (n : ℕ) : Formula → Prop
  | .var i => i < n
  | .bot => True
  | .imp p q => Formula.Bounded n p ∧ Formula.Bounded n q

def Formula.size : Formula → ℕ
  | .var _ | .bot => 1
  | .imp p q => 1 + p.size + q.size

-- Łukasiewicz's Hilbert axioms (negation is implication into bottom), and modus ponens.
inductive FregeRule (Γ : List Formula) : Formula → Prop where
  | ax1 (p q : Formula) : FregeRule Γ (p.imp (q.imp p))
  | ax2 (p q r : Formula) : FregeRule Γ ((p.imp (q.imp r)).imp ((p.imp q).imp (p.imp r)))
  | ax3 (p q : Formula) : FregeRule Γ ((p.neg.imp q.neg).imp (q.imp p))
  | mp {p q : Formula} : p ∈ Γ → p.imp q ∈ Γ → FregeRule Γ q

-- The index is the next unused variable. All ordinary lines are bounded by it.
-- Extension variables are fresh and their defining formulas use only older variables.
inductive ExtendedFrege (n : ℕ) : ℕ → List Formula → Prop where
  | nil : ExtendedFrege n n []
  | frege {k : ℕ} {Γ : List Formula} {p : Formula} :
      ExtendedFrege n k Γ → FregeRule Γ p → Formula.Bounded k p →
        ExtendedFrege n k (p :: Γ)
  | extend {k : ℕ} {Γ : List Formula} {p : Formula} :
      ExtendedFrege n k Γ → Formula.Bounded k p →
        ExtendedFrege n (k + 1) ((Formula.var k).equiv p :: Γ)

-- Only conclusions free of extension variables count as theorems.
def EFProof (p : Formula) (Γ : List Formula) : Prop :=
  ∃ n k : ℕ, Formula.Bounded n p ∧ ExtendedFrege n k Γ ∧ p ∈ Γ

def ExtendedFregeLowerBound : Prop :=
  ∀ d a : ℕ, 0 < a → ∃ p : Formula, p.Tautology ∧
    ∀ Γ : List Formula, EFProof p Γ → a * (p.size + 1)^d < (Γ.map Formula.size).sum

end NextRiemannChallenge

namespace NextRiemannChallenge
universe ur vr
/-- Permute each given basis exactly once; every column must be independent. -/
def RotaBasis (K : Type ur) (V : Type vr) [Field K] [AddCommGroup V] [Module K V]
    (n : ℕ) : Prop :=
  ∀ b : Fin n → Module.Basis (Fin n) K V,
    ∃ σ : Fin n → Equiv.Perm (Fin n), ∀ c : Fin n,
      LinearIndependent K (fun r : Fin n => b r (σ r c))

def RotaBasisConjecture : Prop :=
  ∀ (K : Type ur) (V : Type vr) [Field K] [AddCommGroup V] [Module K V] (n : ℕ), RotaBasis K V n
end NextRiemannChallenge
