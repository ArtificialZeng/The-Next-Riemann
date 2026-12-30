module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import NextRiemannChallenge.ProofSystemFoundations
public import NextRiemannChallenge.NativeTM2Composition

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge

open Turing

abbrev ProofWord := List Bool
abbrev ProofMap := ProofWord → ProofWord

/-- Soundness on every input, including malformed certificates:
the output is an exact frozen formula encoding of a tautology. -/
def ProofMapSound (P : ProofMap) : Prop :=
  ∀ w, ∃ p : Formula, p.Tautology ∧ P w = encodeFormula p

/-- Surjectivity onto every encoded frozen tautology, without size restrictions. -/
def ProofMapComplete (P : ProofMap) : Prop :=
  ∀ p : Formula, p.Tautology → ∃ w, P w = encodeFormula p

/-- Native Cook–Reckhow proof systems are total raw-bit polynomial-time
functions with image exactly the encoded tautologies. -/
def IsProofSystem (P : ProofMap) : Prop :=
  Nonempty (TM2ComputableInPolyTime id id P) ∧
    ProofMapSound P ∧ ProofMapComplete P

/-- In source-first order, P simulates Q when every Q-proof has a P-proof of at most polynomial
length in the original Q-proof's bit length; no translator is required. -/
def Simulates (Q P : ProofMap) : Prop :=
  ∃ B : Polynomial ℕ, ∀ w, ∃ v, P v = Q w ∧ v.length ≤ B.eval w.length

/-- In source-first order, P p-simulates Q when the translator itself is a native polynomial-time
raw-bit function. -/
def PSimulates (Q P : ProofMap) : Prop :=
  ∃ f : ProofMap, Nonempty (TM2ComputableInPolyTime id id f) ∧
    ∀ w, P (f w) = Q w

/-- Polynomially bounded proofs measured in the exact encoded conclusion. -/
def PolyBounded (P : ProofMap) : Prop :=
  ∃ B : Polynomial ℕ, ∀ p : Formula, p.Tautology →
    ∃ w, P w = encodeFormula p ∧ w.length ≤ B.eval (encodeFormula p).length

/-- No optimal proof system (Krajíček–Pudlák). -/
def NoOptimalProofSystem : Prop :=
  ¬ ∃ P, IsProofSystem P ∧ ∀ Q, IsProofSystem Q → Simulates Q P

/-- No p-optimal proof system (Krajíček–Pudlák). -/
def NoPOptimalProofSystem : Prop :=
  ¬ ∃ P, IsProofSystem P ∧ ∀ Q, IsProofSystem Q → PSimulates Q P

/-- Cook–Reckhow nonexistence of polynomially bounded propositional proof systems. -/
def NoPolyBoundedProofSystem : Prop :=
  ¬ ∃ P, IsProofSystem P ∧ PolyBounded P

end NextRiemannChallenge
