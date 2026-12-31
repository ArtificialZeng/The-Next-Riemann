module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge.ThreeComplementCurrent
open scoped BigOperators
universe u v

/-- Edges are occurrences. Only their reference directions depend on the presentation. -/
structure CubicMultiGraph (V : Type u) (E : Type v) [Fintype E] [DecidableEq V] where
  src : E → V
  tgt : E → V
  loopless : ∀ e, src e ≠ tgt e
  degree : ∀ v, (Finset.univ.filter fun e => src e=v ∨ tgt e=v).card=3

variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] [DecidableEq E]

abbrev Incident (G : CubicMultiGraph V E) (e : E) (v : V) : Prop :=
  G.src e=v ∨ G.tgt e=v


def IsPerfectMatching (G : CubicMultiGraph V E) (M : Finset E) : Prop :=
  ∀ v, (M.filter fun e => Incident G e v).card=1

def BFCover (G : CubicMultiGraph V E) (Ms : Fin 6 → Finset E) : Prop :=
  (∀ i, IsPerfectMatching G (Ms i)) ∧
    (∀ e, (Finset.univ.filter fun i => e ∈ Ms i).card=2)

def Bridgeless (G : CubicMultiGraph V E) : Prop :=
  ∀ e, Relation.ReflTransGen
    (fun v w => ∃ f, f≠e ∧ ((G.src f=v ∧ G.tgt f=w) ∨ (G.tgt f=v ∧ G.src f=w)))
    (G.src e) (G.tgt e)

def Flow (G : CubicMultiGraph V E) (f : E → ZMod 5) : Prop :=
  ∀ v, ∑ e, ((if G.src e=v then f e else 0) - (if G.tgt e=v then f e else 0)) = 0

def NowhereZeroFlow (G : CubicMultiGraph V E) (f : E → ZMod 5) : Prop :=
  Flow G f ∧ ∀ e, f e ≠ 0

def ComplementSupported (G : CubicMultiGraph V E) (M : Finset E) (f : E → ZMod 5) : Prop :=
  Flow G f ∧ ∀ e ∈ M, f e=0

/-- The budget counts entire nonzero rows, not edges or cycles. -/
def ActiveComplementWitness (G : CubicMultiGraph V E) (k : ℕ) : Prop :=
  ∃ (Ms : Fin 6 → Finset E) (fs : Fin 6 → E → ZMod 5),
    BFCover G Ms ∧ (∀ i, ComplementSupported G (Ms i) (fs i)) ∧
      ((Finset.univ.filter fun i => fs i ≠ 0).card ≤ k) ∧
      NowhereZeroFlow G (fun e => ∑ i, fs i e)

def ClassOne (G : CubicMultiGraph V E) : Prop :=
  ∃ (A B : Finset E), IsPerfectMatching G A ∧ IsPerfectMatching G B ∧ Disjoint A B

def TutteFiveFlow : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E), Bridgeless G → ∃ f, NowhereZeroFlow G f

def BergeFulkerson : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E), Bridgeless G → ∃ Ms, BFCover G Ms

def ComplementCurrentLaw (k : ℕ) : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E), Bridgeless G → ActiveComplementWitness G k

/-- Specification #5. Open*: one common double cover, at most three active rows. -/
def ThreeComplementCurrentLaw : Prop := ComplementCurrentLaw.{u,v} 3
end NextRiemannChallenge.ThreeComplementCurrent
