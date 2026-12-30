module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.TwoDefectNormalForm
universe u v

abbrev PackState (k r : ℕ) := Equiv.Perm (Fin k × Fin r)

def packValid {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (p : PackState k r) : Prop :=
  ∀ c : Fin k, LinearIndependent K (fun j : Fin r => b (p (c,j)).1 (p (c,j)).2)

/-- A quadratic move can redistribute ALL occurrences of two blocks.
It is not restricted to a single symmetric exchange. Slot order is
immaterial, and arbitrary relabeling within the two blocks is permitted. -/
def twoBlockMove {k r : ℕ} (p q : PackState k r) : Prop :=
  ∃ a b : Fin k, ∀ x : Fin k × Fin r, x.1 ≠ a → x.1 ≠ b → p x = q x

def packStep {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {k r : ℕ} (b : Fin k → Module.Basis (Fin r) K V) (p q : PackState k r) : Prop :=
  packValid b p ∧ packValid b q ∧ twoBlockMove p q

def packRainbow {n : ℕ} (p : PackState n n) : Prop :=
  ∀ c : Fin n, Function.Bijective (fun j : Fin n => (p (c,j)).1)

def packColours {n : ℕ} (p : PackState n n) (c : Fin n) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin n => (p (c,j)).1

/-- Total missing colour incidences. It counts multiplicity defects by
blocks, not vector rank deficiency. All intermediate blocks remain bases. -/
def packDefect {n : ℕ} (p : PackState n n) : ℕ :=
  ∑ c : Fin n, (n - (packColours p c).card)

def defectStep {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) (B : ℕ) (p q : PackState n n) : Prop :=
  packStep b p q ∧ packDefect p ≤ B ∧ packDefect q ≤ B

def RainbowNormalForm (slack : ℕ → ℕ) : Prop :=
  ∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (n : ℕ) (b : Fin n → Module.Basis (Fin n) K V),
    ∃ z : PackState n n, packValid b z ∧ packRainbow z ∧
      ∀ p : PackState n n, packValid b p →
        Relation.ReflTransGen (defectStep b (packDefect p + slack n)) p z

set_option linter.dupNamespace false in
/-- The selected constant-excess quadratic rainbow normal-form law.
Its two-unit allowance is sharp in the rank-three Latin calibration. -/
def TwoDefectNormalForm : Prop := RainbowNormalForm.{u,v} (fun _ => 2)

def SquareQuadraticConnectivity : Prop :=
  ∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V]
    (n : ℕ) (b : Fin n → Module.Basis (Fin n) K V) (p q : PackState n n),
      packValid b p → packValid b q → Relation.ReflTransGen (packStep b) p q

def InstanceNormalForm {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Fin n → Module.Basis (Fin n) K V) : Prop :=
  ∃ z : PackState n n, packValid b z ∧ packRainbow z ∧
    ∀ p : PackState n n, packValid b p →
      Relation.ReflTransGen (defectStep b (packDefect p+2)) p z

def packBlock {k r : ℕ} (p : PackState k r) (c : Fin k) : Finset (Fin k × Fin r) :=
  Finset.univ.image (fun j : Fin r => p (c,j))

end NextRiemannChallenge.TwoDefectNormalForm
