module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Finset.Card
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.CutLocalizedFiveFlow
universe u v

/-- Distinct indices allow parallel edges. Directions are references for signs. -/
structure MultiGraph (V : Type u) (E : Type v) where
  src : E → V
  dst : E → V

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]

def cutEdges (G : MultiGraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => ¬ (G.src e ∈ S ↔ G.dst e ∈ S)

/- Ignore empty cuts, including those between components. -/
def CutBound (G : MultiGraph V E) (k : ℕ) : Prop :=
  ∀ S : Finset V, (cutEdges G S).Nonempty → k ≤ (cutEdges G S).card

def Bridgeless (G : MultiGraph V E) : Prop := CutBound G 2
def FourEdgeConnected (G : MultiGraph V E) : Prop := CutBound G 4
def InSmallCut (G : MultiGraph V E) (e : E) : Prop :=
  ∃ S : Finset V, e ∈ cutEdges G S ∧ (cutEdges G S).card ≤ 3

def divAt {R : Type*} [AddCommGroup R] (G : MultiGraph V E) (f : E → R) (x : V) : R :=
  (∑ e : E, if G.src e = x then f e else 0) - ∑ e : E, if G.dst e = x then f e else 0

def IsKirchhoffFlow (G : MultiGraph V E) (f : E → ℤ) : Prop :=
  ∀ x, divAt G f x = 0
def IsNZFlow (G : MultiGraph V E) (k : ℕ) (f : E → ℤ) : Prop :=
  IsKirchhoffFlow G f ∧ ∀ e, 1 ≤ |f e| ∧ |f e| < (k : ℤ)

/-- One signed circulation: cap four on small-cut edges, two elsewhere. -/
def Localized (G : MultiGraph V E) (f : E → ℤ) : Prop :=
  IsNZFlow G 5 f ∧ ∀ e, ¬ InSmallCut G e → |f e| ≤ 2
set_option linter.dupNamespace false in
/-- Specification 6. Original, Open*. -/
def CutLocalizedFiveFlow : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph V E), Bridgeless G → ∃ f, Localized G f

def ModularNZ (G : MultiGraph V E) (k : ℕ) (f : E → ZMod k) : Prop :=
  (∀ x, divAt G f x = 0) ∧ ∀ e, f e ≠ 0

def TutteFlow (r k : ℕ) : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph V E), CutBound G r → ∃ f, IsNZFlow G k f

def TutteFiveFlow : Prop := TutteFlow.{u,v} 2 5
def TutteThreeFlow : Prop := TutteFlow.{u,v} 4 3

def ModularTutteFlow (r k : ℕ) : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph V E), CutBound G r → ∃ f, ModularNZ G k f

end NextRiemannChallenge.CutLocalizedFiveFlow
