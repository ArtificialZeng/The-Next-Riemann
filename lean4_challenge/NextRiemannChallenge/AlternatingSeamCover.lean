module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.AlternatingSeamCover
universe u v

structure MultiGraph (V : Type u) (E : Type v) where
  src : E → V
  dst : E → V

variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V]
open Finset

/-- Occurrences, not endpoint pairs. Each loop contributes twice to degree. -/
def incEdges (G : MultiGraph V E) (A : Finset E) (x : V) :=
  (A.filter fun e => G.src e = x, A.filter fun e => G.dst e = x)
def degree (G : MultiGraph V E) (A : Finset E) (x : V) : ℕ :=
  (incEdges G A x).1.card + (incEdges G A x).2.card
def Cubic (G : MultiGraph V E) := ∀ x, degree G univ x = 3
def cutEdges (G : MultiGraph V E) (S : Finset V) :=
  univ.filter fun e => ¬ (G.src e ∈ S ↔ G.dst e ∈ S)
def Bridgeless (G : MultiGraph V E) := ∀ S, (cutEdges G S).card ≠ 1

def row (p : E → Bool) : Finset E := univ.filter fun e => p e
def hits {n : ℕ} (M : Fin n → E → Bool) (e : E) :=
  (univ.filter fun i => M i e).card
def IsPerfectMatching (G : MultiGraph V E) (p : E → Bool) :=
  ∀ x, degree G (row p) x = 1
def IsEvenSubgraph (G : MultiGraph V E) (p : E → Bool) :=
  ∀ x, degree G (row p) x % 2 = 0
def IsBFCover (G : MultiGraph V E) (M : Fin 6 → E → Bool) :=
  (∀ i, IsPerfectMatching G (M i)) ∧ ∀ e, hits M e = 2
def IsFiveCDC (G : MultiGraph V E) (C : Fin 5 → E → Bool) :=
  (∀ i, IsEvenSubgraph G (C i)) ∧ ∀ e, hits C e = 2

def firstThree (M : Fin 6 → E → Bool) (i : Fin 3) := M i.castSucc.castSucc.castSucc
def seamRule (a b : ℕ) : Prop :=
  (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ (b = 1 ∨ b = 2))
def IsAlternatingSeamCover (G : MultiGraph V E)
    (M : Fin 6 → E → Bool) (C : Fin 3 → E → Bool) :=
  IsBFCover G M ∧ (∀ i, IsEvenSubgraph G (C i)) ∧
    ∀ e, seamRule (hits (firstThree M) e) (hits C e)

set_option linter.dupNamespace false in
def AlternatingSeamCover : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : MultiGraph V E), Cubic G → Bridgeless G → ∃ M C, IsAlternatingSeamCover G M C

def BergeFulkerson : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : MultiGraph V E), Cubic G → Bridgeless G → ∃ M, IsBFCover G M
def FanRaspaud : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : MultiGraph V E), Cubic G → Bridgeless G → ∃ A : Fin 3 → E → Bool,
      (∀ i, IsPerfectMatching G (A i)) ∧ ∀ e, ¬ ∀ i, A i e = true
def CubicFiveCDC : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : MultiGraph V E), Cubic G → Bridgeless G → ∃ C, IsFiveCDC G C
def GeneralBridgelessFiveCDC : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : MultiGraph V E), Bridgeless G → ∃ C, IsFiveCDC G C

end NextRiemannChallenge.AlternatingSeamCover
