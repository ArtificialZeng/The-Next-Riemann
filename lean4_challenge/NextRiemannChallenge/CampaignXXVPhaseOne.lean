module

/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import NextRiemannChallenge.CampaignXXIVPhaseOne
public import NextRiemannChallenge.QuantumPCPSanity

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

noncomputable def localGateMatrix {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ) : Matrix (QState n) (QState n) ℝ := by
  classical
  exact fun x y => if (stateEquiv a x).1 = (stateEquiv a y).1 then
    U (stateEquiv a x).2 (stateEquiv a y).2 else 0

noncomputable def localGateApply {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ) (ψ : QState n → ℝ) : QState n → ℝ :=
  (localGateMatrix a U).mulVec ψ

noncomputable def localGateDensity {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ) (ρ : Matrix (QState n) (QState n) ℝ) :
    Matrix (QState n) (QState n) ℝ :=
  localGateMatrix a U * ρ * (localGateMatrix a U).transpose

theorem localGateMatrix_join {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ) (z w : Outside a → Fin 2) (u v : QState k) :
    localGateMatrix a U (join a z u) (join a w v) = (if z = w then U u v else 0) := by
  classical
  simp [localGateMatrix, join]

theorem localGateApply_join {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ) (ψ : QState n → ℝ)
    (z : Outside a → Fin 2) (u : QState k) :
    localGateApply a U ψ (join a z u) = ∑ v, U u v * ψ (join a z v) := by
  classical
  unfold localGateApply Matrix.mulVec dotProduct
  calc
    _ = ∑ p : (Outside a → Fin 2) × QState k,
      localGateMatrix a U (join a z u) (join a p.1 p.2) * ψ (join a p.1 p.2) := by
      apply Fintype.sum_equiv (stateEquiv a)
      intro x
      simp [join]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [localGateMatrix_join, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      simp

theorem localGateMatrix_transpose {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ) :
    (localGateMatrix a U).transpose = localGateMatrix a U.transpose := by
  classical
  ext x y
  by_cases h : (stateEquiv a x).1 = (stateEquiv a y).1
  · rw [Matrix.transpose_apply]
    unfold localGateMatrix
    rw [ite_eq_left h.symm, ite_eq_left h, Matrix.transpose_apply]
  · rw [Matrix.transpose_apply]
    unfold localGateMatrix
    rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem localGateMatrix_one {n k : ℕ} (a : LocalTerm n k) :
    localGateMatrix a (1 : Matrix (QState k) (QState k) ℝ) = 1 := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [localGateMatrix]
  · by_cases hz : (stateEquiv a x).1 = (stateEquiv a y).1
    · have hu : (stateEquiv a x).2 ≠ (stateEquiv a y).2 := by
        intro hu
        exact h ((stateEquiv a).injective (Prod.ext hz hu))
      simp [localGateMatrix, hz, h, hu]
    · simp [localGateMatrix, hz, h]

theorem localGateMatrix_mul {n k : ℕ} (a : LocalTerm n k)
    (U V : Matrix (QState k) (QState k) ℝ) :
    localGateMatrix a U * localGateMatrix a V = localGateMatrix a (U * V) := by
  classical
  ext x y
  obtain ⟨⟨z,u⟩, rfl⟩ := (stateEquiv a).symm.surjective x
  obtain ⟨⟨w,v⟩, rfl⟩ := (stateEquiv a).symm.surjective y
  change (localGateMatrix a U * localGateMatrix a V) (join a z u) (join a w v) =
    localGateMatrix a (U * V) (join a z u) (join a w v)
  rw [Matrix.mul_apply, localGateMatrix_join]
  calc
    _ = ∑ p : (Outside a → Fin 2) × QState k,
      localGateMatrix a U (join a z u) (join a p.1 p.2) *
        localGateMatrix a V (join a p.1 p.2) (join a w v) := by
      apply Fintype.sum_equiv (stateEquiv a)
      intro x
      simp [join]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [localGateMatrix_join, ite_mul, mul_ite, zero_mul, mul_zero]
      rw [Finset.sum_comm]
      by_cases h : z = w
      · subst w
        simp only [ite_true, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro j _
        simp
      · rw [ite_eq_right h]
        apply Finset.sum_eq_zero
        intro j _
        apply Finset.sum_eq_zero
        intro t _
        by_cases ht : z = t
        · have htw : t ≠ w := by simpa [← ht] using h
          simp [htw]
        · simp [ht]

theorem localGateMatrix_orthogonal {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ) (h : U.transpose * U = 1) :
    (localGateMatrix a U).transpose * localGateMatrix a U = 1 := by
  rw [localGateMatrix_transpose, localGateMatrix_mul, h, localGateMatrix_one]

theorem localGateApply_mul {n k : ℕ} (a : LocalTerm n k)
    (U V : Matrix (QState k) (QState k) ℝ) (ψ : QState n → ℝ) :
    localGateApply a U (localGateApply a V ψ) = localGateApply a (U * V) ψ := by
  classical
  unfold localGateApply
  rw [Matrix.mulVec_mulVec, localGateMatrix_mul]

theorem localGateApply_one {n k : ℕ} (a : LocalTerm n k) (ψ : QState n → ℝ) :
    localGateApply a 1 ψ = ψ := by
  classical
  unfold localGateApply
  rw [localGateMatrix_one, Matrix.one_mulVec]

theorem localGateApply_left_inverse {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ) (h : U.transpose * U = 1)
    (ψ : QState n → ℝ) : localGateApply a U.transpose (localGateApply a U ψ) = ψ := by
  rw [localGateApply_mul, h, localGateApply_one]

theorem gate_normSq_dot {ι : Type*} [Fintype ι] (ψ : ι → ℝ) :
    normSq ψ = dotProduct ψ ψ := by
  simp only [normSq, dotProduct, pow_two]

theorem localGateApply_norm {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ) (h : U.transpose * U = 1)
    (ψ : QState n → ℝ) : normSq (localGateApply a U ψ) = normSq ψ := by
  classical
  simp only [gate_normSq_dot, localGateApply]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    localGateMatrix_orthogonal a U h, Matrix.one_mulVec]

theorem localGateApply_norm_fibers {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ) (h : U.transpose * U = 1)
    (ψ : QState n → ℝ) :
    normSq (localGateApply a U ψ) = normSq ψ := by
  classical
  rw [← normSq_fibers a (localGateApply a U ψ), ← normSq_fibers a ψ]
  apply Finset.sum_congr rfl
  intro z _
  have hf : (fun u => localGateApply a U ψ (join a z u)) =
      U.mulVec (fun v => ψ (join a z v)) := by
    funext u
    exact localGateApply_join a U ψ z u
  rw [hf, gate_normSq_dot, gate_normSq_dot, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

theorem localGateDensity_psd {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ) (ρ : Matrix (QState n) (QState n) ℝ)
    (hρ : ρ.PosSemidef) : (localGateDensity a U ρ).PosSemidef := by
  classical
  unfold localGateDensity
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hρ.mul_mul_conjTranspose_same (localGateMatrix a U)

theorem localGateDensity_trace {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ) (h : U.transpose * U = 1)
    (ρ : Matrix (QState n) (QState n) ℝ) :
    densityTrace (localGateDensity a U ρ) = densityTrace ρ := by
  classical
  rw [densityTrace_matrixTrace, densityTrace_matrixTrace, localGateDensity,
    Matrix.trace_mul_cycle, localGateMatrix_orthogonal a U h, Matrix.one_mul]

theorem localGateDensity_valid {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ) (h : U.transpose * U = 1)
    (ρ : Matrix (QState n) (QState n) ℝ) (hρ : RealDensity ρ) :
    RealDensity (localGateDensity a U ρ) :=
  ⟨localGateDensity_psd a U ρ hρ.1, (localGateDensity_trace a U h ρ).trans hρ.2⟩

theorem localGateDensity_pure {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ) (ψ : QState n → ℝ) :
    localGateDensity a U (pureDensity ψ) = pureDensity (localGateApply a U ψ) := by
  classical
  let M := localGateMatrix a U
  change M * pureDensity ψ * M.transpose = pureDensity (M.mulVec ψ)
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, pureDensity, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mul_apply]
  simp only [pureDensity, ← mul_assoc, ← Finset.sum_mul]
  ring

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

/-- A physical gate: an injective site support and a real orthogonal matrix.
The support and matrix size are linked by the dependent arity. -/
structure LocalOrthGate (n : ℕ) where
  arity : ℕ
  support : Fin arity ↪ Fin n
  gate : Matrix (QState arity) (QState arity) ℝ
  orthogonal : gate.transpose * gate = 1

def LocalOrthGate.term {n : ℕ} (g : LocalOrthGate n) : LocalTerm n g.arity :=
  supportTerm g.support

noncomputable def LocalOrthGate.apply {n : ℕ} (g : LocalOrthGate n)
    (ψ : QState n → ℝ) : QState n → ℝ :=
  localGateApply g.term g.gate ψ

noncomputable def LocalOrthGate.density {n : ℕ} (g : LocalOrthGate n)
    (ρ : Matrix (QState n) (QState n) ℝ) : Matrix (QState n) (QState n) ℝ :=
  localGateDensity g.term g.gate ρ

theorem physical_gate_norm {n : ℕ} (g : LocalOrthGate n) (ψ : QState n → ℝ) :
    normSq (g.apply ψ) = normSq ψ :=
  localGateApply_norm g.term g.gate g.orthogonal ψ

theorem physical_gate_density_valid {n : ℕ} (g : LocalOrthGate n)
    (ρ : Matrix (QState n) (QState n) ℝ) (h : RealDensity ρ) :
    RealDensity (g.density ρ) :=
  localGateDensity_valid g.term g.gate g.orthogonal ρ h

theorem physical_gate_pure {n : ℕ} (g : LocalOrthGate n) (ψ : QState n → ℝ) :
    g.density (pureDensity ψ) = pureDensity (g.apply ψ) :=
  localGateDensity_pure g.term g.gate ψ

/-- Bounded-locality parallel layer. Every pair of distinct list positions has
disjoint support; repeated gates on the same nonempty support cannot be hidden. -/
structure ParallelLayer (n q : ℕ) where
  gates : List (LocalOrthGate n)
  arityBound : ∀ g ∈ gates, g.arity ≤ q
  disjoint : gates.Pairwise (fun g h => Disjoint (Set.range g.support) (Set.range h.support))

abbrev LayeredCircuit (n q : ℕ) := List (ParallelLayer n q)

noncomputable def gateListApply {n : ℕ} (gs : List (LocalOrthGate n))
    (ψ : QState n → ℝ) : QState n → ℝ :=
  gs.foldl (fun v g => g.apply v) ψ

noncomputable def gateListDensity {n : ℕ} (gs : List (LocalOrthGate n))
    (ρ : Matrix (QState n) (QState n) ℝ) : Matrix (QState n) (QState n) ℝ :=
  gs.foldl (fun v g => g.density v) ρ

noncomputable def circuitApply {n q : ℕ} (cs : LayeredCircuit n q)
    (ψ : QState n → ℝ) : QState n → ℝ :=
  cs.foldl (fun v L => gateListApply L.gates v) ψ

noncomputable def circuitDensity {n q : ℕ} (cs : LayeredCircuit n q)
    (ρ : Matrix (QState n) (QState n) ℝ) : Matrix (QState n) (QState n) ℝ :=
  cs.foldl (fun v L => gateListDensity L.gates v) ρ

theorem gateList_norm {n : ℕ} (gs : List (LocalOrthGate n)) (ψ : QState n → ℝ) :
    normSq (gateListApply gs ψ) = normSq ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change normSq (gateListApply gs (g.apply ψ)) = normSq ψ
    rw [ih, physical_gate_norm]

theorem circuit_norm {n q : ℕ} (cs : LayeredCircuit n q) (ψ : QState n → ℝ) :
    normSq (circuitApply cs ψ) = normSq ψ := by
  induction cs generalizing ψ with
  | nil => rfl
  | cons L cs ih =>
    change normSq (circuitApply cs (gateListApply L.gates ψ)) = normSq ψ
    rw [ih, gateList_norm]

theorem gateList_density_valid {n : ℕ} (gs : List (LocalOrthGate n))
    (ρ : Matrix (QState n) (QState n) ℝ) (h : RealDensity ρ) :
    RealDensity (gateListDensity gs ρ) := by
  induction gs generalizing ρ with
  | nil => exact h
  | cons g gs ih =>
    exact ih (g.density ρ) (physical_gate_density_valid g ρ h)

theorem circuit_density_valid {n q : ℕ} (cs : LayeredCircuit n q)
    (ρ : Matrix (QState n) (QState n) ℝ) (h : RealDensity ρ) :
    RealDensity (circuitDensity cs ρ) := by
  induction cs generalizing ρ with
  | nil => exact h
  | cons L cs ih =>
    exact ih _ (gateList_density_valid L.gates ρ h)

theorem gateList_pure {n : ℕ} (gs : List (LocalOrthGate n)) (ψ : QState n → ℝ) :
    gateListDensity gs (pureDensity ψ) = pureDensity (gateListApply gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change gateListDensity gs (g.density (pureDensity ψ)) =
      pureDensity (gateListApply gs (g.apply ψ))
    rw [physical_gate_pure, ih]

theorem circuit_pure {n q : ℕ} (cs : LayeredCircuit n q) (ψ : QState n → ℝ) :
    circuitDensity cs (pureDensity ψ) = pureDensity (circuitApply cs ψ) := by
  induction cs generalizing ψ with
  | nil => rfl
  | cons L cs ih =>
    change circuitDensity cs (gateListDensity L.gates (pureDensity ψ)) =
      pureDensity (circuitApply cs (gateListApply L.gates ψ))
    rw [gateList_pure, ih]

theorem circuit_append {n q : ℕ} (cs ds : LayeredCircuit n q) (ψ : QState n → ℝ) :
    circuitApply (cs ++ ds) ψ = circuitApply ds (circuitApply cs ψ) := by
  simp [circuitApply, List.foldl_append]

theorem circuit_density_append {n q : ℕ} (cs ds : LayeredCircuit n q)
    (ρ : Matrix (QState n) (QState n) ℝ) :
    circuitDensity (cs ++ ds) ρ = circuitDensity ds (circuitDensity cs ρ) := by
  simp [circuitDensity, List.foldl_append]

def singletonLayer {n q : ℕ} (g : LocalOrthGate n) (h : g.arity ≤ q) :
    ParallelLayer n q where
  gates := [g]
  arityBound := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact h
  disjoint := by simp

theorem singleton_layer_apply {n q : ℕ} (g : LocalOrthGate n) (h : g.arity ≤ q)
    (ψ : QState n → ℝ) : circuitApply [singletonLayer g h] ψ = g.apply ψ := rfl

/-- No depth proxy: membership requires the actual gate-list circuit and
a product input of individually normalized qubit states. -/
noncomputable def productVector {n : ℕ} (a : Fin n → Fin 2 → ℝ) : QState n → ℝ :=
  fun x => ∏ i, a i (x i)

def ProductInput {n : ℕ} (ψ : QState n → ℝ) : Prop :=
  ∃ a : Fin n → Fin 2 → ℝ, (∀ i, normSq (a i) = 1) ∧ ψ = productVector a

def DepthPrepared {n : ℕ} (q d : ℕ) (ψ : QState n → ℝ) : Prop :=
  ∃ cs : LayeredCircuit n q, cs.length ≤ d ∧
    ∃ v : QState n → ℝ, ProductInput v ∧ ψ = circuitApply cs v

theorem depth_zero_iff_product {n q : ℕ} (ψ : QState n → ℝ) :
    DepthPrepared q 0 ψ ↔ ProductInput ψ := by
  constructor
  · rintro ⟨cs,hcs,v,hv,rfl⟩
    have he : cs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hcs)
    subst cs
    exact hv
  · intro h
    exact ⟨[], by simp, ψ, h, rfl⟩

theorem depth_prepared_mono {n q d e : ℕ} (ψ : QState n → ℝ) (h : d ≤ e)
    (hp : DepthPrepared q d ψ) : DepthPrepared q e ψ := by
  obtain ⟨cs,hcs,v,hv,he⟩ := hp
  exact ⟨cs,hcs.trans h,v,hv,he⟩

/-- Local-channel preparation is an actual pure orthogonal circuit on a larger
product-input register followed by partial trace. No shared random seed or
postselection is hidden in the definition. -/
def ChannelPrepared {n : ℕ} (q d : ℕ) (ρ : Matrix (QState n) (QState n) ℝ) : Prop :=
  ∃ N : ℕ, ∃ a : Fin n ↪ Fin N, ∃ ψ : QState N → ℝ,
    DepthPrepared q d ψ ∧ normSq ψ = 1 ∧
      ρ = partialTrace (supportTerm a) (pureDensity ψ)

theorem channel_prepared_valid {n q d : ℕ} (ρ : Matrix (QState n) (QState n) ℝ)
    (h : ChannelPrepared q d ρ) : RealDensity ρ := by
  obtain ⟨N,a,ψ,_,hn,rfl⟩ := h
  exact partialTrace_realDensity _ _ (pureDensity_realDensity ψ hn)

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV

open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

noncomputable def lcRestrict {n k : ℕ} (a : LocalTerm n k) (x : QState n) : QState k :=
  (stateEquiv a x).2

noncomputable def lcPatch {n k : ℕ} (a : LocalTerm n k) (x : QState n)
    (u : QState k) : QState n := join a (stateEquiv a x).1 u

theorem lcRestrict_apply {n k : ℕ} (a : LocalTerm n k) (x : QState n)
    (j : Fin k) : lcRestrict a x j = x (a.support j) := by
  rw [lcRestrict,stateEquiv_apply]

theorem lcPatch_on {n k : ℕ} (a : LocalTerm n k) (x : QState n)
    (u : QState k) (j : Fin k) : lcPatch a x u (a.support j) = u j := by
  exact join_local a (stateEquiv a x).1 u j

theorem lcPatch_off {n k : ℕ} (a : LocalTerm n k) (x : QState n)
    (u : QState k) (j : Fin n) (hj : j ∉ Set.range a.support) :
    lcPatch a x u j = x j := by
  have h := join_outside a (stateEquiv a x).1 u ⟨j,hj⟩
  simpa only [lcPatch,stateEquiv_apply] using h

theorem lcPatch_self {n k : ℕ} (a : LocalTerm n k) (x : QState n) :
    lcPatch a x (lcRestrict a x) = x := by
  exact (stateEquiv a).symm_apply_apply x

def lcDisjoint {n k l : ℕ} (a : LocalTerm n k) (b : LocalTerm n l) : Prop :=
  ∀ i j, a.support i ≠ b.support j

theorem lcDisjoint_symm {n k l : ℕ} {a : LocalTerm n k} {b : LocalTerm n l}
    (h : lcDisjoint a b) : lcDisjoint b a := by
  intro i j e
  exact h j i e.symm

theorem lcRestrict_patch_disjoint {n k l : ℕ} (a : LocalTerm n k) (b : LocalTerm n l)
    (h : lcDisjoint a b) (x : QState n) (v : QState l) :
    lcRestrict a (lcPatch b x v) = lcRestrict a x := by
  funext i
  simp only [lcRestrict_apply]
  apply lcPatch_off
  rintro ⟨j,e⟩
  exact h i j e.symm

theorem lcPatch_disjoint_commute {n k l : ℕ} (a : LocalTerm n k) (b : LocalTerm n l)
    (h : lcDisjoint a b) (x : QState n) (u : QState k) (v : QState l) :
    lcPatch b (lcPatch a x u) v = lcPatch a (lcPatch b x v) u := by
  funext i
  by_cases ha : i ∈ Set.range a.support
  · obtain ⟨j,rfl⟩ := ha
    rw [lcPatch_on,lcPatch_off,lcPatch_on]
    rintro ⟨t,e⟩
    exact h j t e.symm
  · by_cases hb : i ∈ Set.range b.support
    · obtain ⟨j,rfl⟩ := hb
      rw [lcPatch_on,lcPatch_off _ _ _ _ ha,lcPatch_on]
    · rw [lcPatch_off _ _ _ _ hb,lcPatch_off _ _ _ _ ha,
        lcPatch_off _ _ _ _ ha,lcPatch_off _ _ _ _ hb]

theorem lcGate_mul_entry {n k : ℕ} (a : LocalTerm n k)
    (U : Matrix (QState k) (QState k) ℝ)
    (M : Matrix (QState n) (QState n) ℝ) (x y : QState n) :
    (localGateMatrix a U * M) x y =
      ∑ u, U (lcRestrict a x) u * M (lcPatch a x u) y := by
  have h := localGateApply_join a U (fun z => M z y) (stateEquiv a x).1 (stateEquiv a x).2
  change (localGateMatrix a U * M) (lcPatch a x (lcRestrict a x)) y = _ at h
  rw [lcPatch_self] at h
  exact h

theorem localGateMatrix_disjoint_commute {n k l : ℕ} (a : LocalTerm n k)
    (b : LocalTerm n l) (h : lcDisjoint a b)
    (A : Matrix (QState k) (QState k) ℝ) (B : Matrix (QState l) (QState l) ℝ) :
    localGateMatrix a A * localGateMatrix b B =
      localGateMatrix b B * localGateMatrix a A := by
  have H (M : Matrix (QState n) (QState n) ℝ) :
      localGateMatrix a A * (localGateMatrix b B * M) =
        localGateMatrix b B * (localGateMatrix a A * M) := by
    ext x y
    simp_rw [lcGate_mul_entry,
      lcRestrict_patch_disjoint b a (lcDisjoint_symm h),
      lcRestrict_patch_disjoint a b h,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro u _
    rw [lcPatch_disjoint_commute a b h]
    ring
  simpa using H (1 : Matrix (QState n) (QState n) ℝ)

theorem lcTrace_dual {n k : ℕ} (a : LocalTerm n k)
    (A : Matrix (QState k) (QState k) ℝ)
    (ρ : Matrix (QState n) (QState n) ℝ) :
    Matrix.trace (localGateMatrix a A * ρ) = Matrix.trace (A * partialTrace a ρ) := by
  classical
  unfold Matrix.trace
  calc
    _ = ∑ p : (Outside a → Fin 2) × QState k,
      (localGateMatrix a A * ρ) (join a p.1 p.2) (join a p.1 p.2) := by
      apply Fintype.sum_equiv (stateEquiv a)
      intro x
      simp [join]
    _ = ∑ z : Outside a → Fin 2, ∑ u : QState k, ∑ v : QState k,
        A u v * ρ (join a z v) (join a z u) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro u _
      have h := localGateApply_join a A (fun x => ρ x (join a z u)) z u
      exact h
    _ = ∑ u : QState k, ∑ v : QState k, ∑ z : Outside a → Fin 2,
        A u v * ρ (join a z v) (join a z u) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [← Finset.mul_sum,Matrix.mul_apply,partialTrace,Matrix.diag]

theorem lcTrace_test_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (u v : ι) :
    Matrix.trace (Matrix.of (fun i j => if i=v ∧ j=u then (1:ℝ) else 0) * M) = M u v := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,Matrix.of_apply,ite_mul,one_mul,zero_mul]
  simp [ite_and]

theorem partialTrace_disjoint_localGateDensity {n k l : ℕ} (a : LocalTerm n k)
    (b : LocalTerm n l) (h : lcDisjoint a b)
    (B : Matrix (QState l) (QState l) ℝ) (hB : B.transpose * B = 1)
    (ρ : Matrix (QState n) (QState n) ℝ) :
    partialTrace a (localGateDensity b B ρ) = partialTrace a ρ := by
  classical
  have H (A : Matrix (QState k) (QState k) ℝ) :
      Matrix.trace (A * partialTrace a (localGateDensity b B ρ)) =
        Matrix.trace (A * partialTrace a ρ) := by
    rw [← lcTrace_dual,← lcTrace_dual]
    unfold localGateDensity
    rw [← mul_assoc,← mul_assoc,
      localGateMatrix_disjoint_commute a b h A B]
    -- move the final transpose to the front and cancel
    rw [Matrix.trace_mul_comm,← mul_assoc,← mul_assoc,
      localGateMatrix_orthogonal b B hB,one_mul]
  ext u v
  have hh := H (Matrix.of (fun i j => if i=v ∧ j=u then 1 else 0))
  simpa only [lcTrace_test_entry] using hh

theorem lcOutside_eq_iff {n k : ℕ} (a : LocalTerm n k) (x y : QState n) :
    (stateEquiv a x).1 = (stateEquiv a y).1 ↔
      ∀ i, i ∉ Set.range a.support → x i = y i := by
  rw [stateEquiv_apply,stateEquiv_apply]
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  · intro h
    funext i
    exact h i.val i.property

/-- A nested support map gives the exact two-stage matrix lift, not merely a rank bound. -/
theorem localGateMatrix_nested {n k l : ℕ} (a : LocalTerm n k) (c : LocalTerm n l)
    (d : LocalTerm l k) (h : ∀ i, c.support (d.support i) = a.support i)
    (A : Matrix (QState k) (QState k) ℝ) :
    localGateMatrix c (localGateMatrix d A) = localGateMatrix a A := by
  classical
  ext x y
  have hr (z : QState n) :
      (stateEquiv d ((stateEquiv c z).2)).2 = (stateEquiv a z).2 := by
    funext i
    simp [stateEquiv_apply,h]
  have heq : ((stateEquiv c x).1 = (stateEquiv c y).1 ∧
      (stateEquiv d ((stateEquiv c x).2)).1 = (stateEquiv d ((stateEquiv c y).2)).1) ↔
      (stateEquiv a x).1 = (stateEquiv a y).1 := by
    rw [lcOutside_eq_iff,lcOutside_eq_iff,lcOutside_eq_iff]
    constructor
    · rintro ⟨hc,hd⟩ i hi
      by_cases hic : i ∈ Set.range c.support
      · obtain ⟨j,rfl⟩ := hic
        have hj : j ∉ Set.range d.support := by
          rintro ⟨p,rfl⟩
          exact hi ⟨p,(h p).symm⟩
        simpa only [stateEquiv_apply] using hd j hj
      · exact hc i hic
    · intro ha
      constructor
      · intro i hi
        apply ha i
        rintro ⟨j,rfl⟩
        exact hi ⟨d.support j,h j⟩
      · intro j hj
        have hja : c.support j ∉ Set.range a.support := by
          rintro ⟨i,hi⟩
          apply hj
          exact ⟨i,c.support.injective ((h i).trans hi)⟩
        simpa only [stateEquiv_apply] using ha (c.support j) hja
  simp only [localGateMatrix,hr]
  by_cases hc : (stateEquiv c x).1 = (stateEquiv c y).1
  · by_cases hd : (stateEquiv d ((stateEquiv c x).2)).1 =
          (stateEquiv d ((stateEquiv c y).2)).1
    · simp [hc,hd,heq.mp ⟨hc,hd⟩]
    · have ha : (stateEquiv a x).1 ≠ (stateEquiv a y).1 := fun e => hd (heq.mpr e).2
      simp [hc,hd,ha]
  · have ha : (stateEquiv a x).1 ≠ (stateEquiv a y).1 := fun e => hc (heq.mpr e).1
    simp [hc,ha]

noncomputable def lcSubEmbedding {n k l : ℕ} (a : LocalTerm n k) (c : LocalTerm n l)
    (h : Set.range a.support ⊆ Set.range c.support) : Fin k ↪ Fin l where
  toFun i := Classical.choose (h ⟨i,rfl⟩)
  inj' := by
    intro i j e
    apply a.support.injective
    exact (Classical.choose_spec (h ⟨i,rfl⟩)).symm.trans
      ((congrArg c.support e).trans (Classical.choose_spec (h ⟨j,rfl⟩)))

noncomputable def lcSubTerm {n k l : ℕ} (a : LocalTerm n k) (c : LocalTerm n l)
    (h : Set.range a.support ⊆ Set.range c.support) : LocalTerm l k :=
  ⟨lcSubEmbedding a c h,0⟩

theorem lcSubTerm_support {n k l : ℕ} (a : LocalTerm n k) (c : LocalTerm n l)
    (h : Set.range a.support ⊆ Set.range c.support) (i : Fin k) :
    c.support ((lcSubTerm a c h).support i) = a.support i :=
  Classical.choose_spec (h ⟨i,rfl⟩)

theorem lcConjugate_within {n k l m : ℕ} (a : LocalTerm n k) (b : LocalTerm n l)
    (c : LocalTerm n m) (ha : Set.range a.support ⊆ Set.range c.support)
    (hb : Set.range b.support ⊆ Set.range c.support)
    (A : Matrix (QState k) (QState k) ℝ) (B : Matrix (QState l) (QState l) ℝ) :
    ∃ C : Matrix (QState m) (QState m) ℝ,
      (localGateMatrix b B).transpose * localGateMatrix a A * localGateMatrix b B =
        localGateMatrix c C := by
  let a' := lcSubTerm a c ha
  let b' := lcSubTerm b c hb
  have hA := localGateMatrix_nested a c a' (lcSubTerm_support a c ha) A
  have hB := localGateMatrix_nested b c b' (lcSubTerm_support b c hb) B
  rw [← hA,← hB,localGateMatrix_transpose,localGateMatrix_mul,localGateMatrix_mul]
  exact ⟨_,rfl⟩

theorem lcConjugate_disjoint {n k l : ℕ} (a : LocalTerm n k) (b : LocalTerm n l)
    (h : lcDisjoint a b) (A : Matrix (QState k) (QState k) ℝ)
    (B : Matrix (QState l) (QState l) ℝ) (hB : B.transpose * B = 1) :
    (localGateMatrix b B).transpose * localGateMatrix a A * localGateMatrix b B =
      localGateMatrix a A := by
  rw [mul_assoc,localGateMatrix_disjoint_commute a b h A B,← mul_assoc,
    localGateMatrix_orthogonal b B hB,one_mul]

/-- A finite gate support in actual qubit coordinates. -/
def lcSupport {n k : ℕ} (a : LocalTerm n k) : Finset (Fin n) :=
  Finset.univ.image a.support

theorem lcSupport_iff {n k : ℕ} (a : LocalTerm n k) (i : Fin n) :
    i ∈ lcSupport a ↔ i ∈ Set.range a.support := by
  simp [lcSupport,Set.mem_range]

noncomputable def lcSupportTerm {n : ℕ} (S : Finset (Fin n)) :
    LocalTerm n (Fintype.card ↥S) :=
  ⟨{toFun := fun j => ((Fintype.equivFin ↥S).symm j).val,
    inj' := fun _i _j h =>
      (Fintype.equivFin ↥S).symm.injective (Subtype.ext h)}, 0⟩

theorem lcSupportTerm_range {n : ℕ} (S : Finset (Fin n)) :
    Set.range (lcSupportTerm S).support = (↑S : Set (Fin n)) := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    exact ((Fintype.equivFin ↥S).symm j).property
  · intro hi
    refine ⟨Fintype.equivFin ↥S ⟨i,hi⟩,?_⟩
    change ((Fintype.equivFin ↥S).symm (Fintype.equivFin ↥S ⟨i,hi⟩)).val=i
    rw [Equiv.symm_apply_apply]

def lcSupported {n : ℕ} (S : Finset (Fin n))
    (O : Matrix (QState n) (QState n) ℝ) : Prop :=
  ∃ k : ℕ, ∃ a : LocalTerm n k, Set.range a.support ⊆ (↑S : Set (Fin n)) ∧
    ∃ A : Matrix (QState k) (QState k) ℝ, O = localGateMatrix a A

structure LCGate (n : ℕ) where
  k : ℕ
  a : LocalTerm n k
  U : Matrix (QState k) (QState k) ℝ
  orthogonal : U.transpose * U = 1

noncomputable def lcBackwardGate {n : ℕ} (g : LCGate n)
    (O : Matrix (QState n) (QState n) ℝ) : Matrix (QState n) (QState n) ℝ :=
  (localGateMatrix g.a g.U).transpose * O * localGateMatrix g.a g.U

def lcGrow {n : ℕ} (S : Finset (Fin n)) (g : LCGate n) : Finset (Fin n) :=
  if Disjoint S (lcSupport g.a) then S else S ∪ lcSupport g.a

theorem lcBackwardGate_supported {n : ℕ} (S : Finset (Fin n)) (g : LCGate n)
    (O : Matrix (QState n) (QState n) ℝ) (hO : lcSupported S O) :
    lcSupported (lcGrow S g) (lcBackwardGate g O) := by
  classical
  obtain ⟨k,a,ha,A,rfl⟩ := hO
  unfold lcGrow
  split
  · rename_i hdis
    have hd : lcDisjoint a g.a := by
      intro i j h
      have hi := ha (show a.support i ∈ Set.range a.support from ⟨i,rfl⟩)
      have hj : g.a.support j ∈ lcSupport g.a := (lcSupport_iff _ _).mpr ⟨j,rfl⟩
      exact Finset.disjoint_left.mp hdis (show a.support i ∈ S from hi) (h.symm ▸ hj)
    rw [lcBackwardGate,lcConjugate_disjoint a g.a hd A g.U g.orthogonal]
    exact ⟨k,a,ha,A,rfl⟩
  · let T := S ∪ lcSupport g.a
    let c := lcSupportTerm T
    have hc : Set.range c.support = (↑T : Set (Fin n)) := lcSupportTerm_range T
    have ha' : Set.range a.support ⊆ Set.range c.support := by
      rw [hc]
      intro i hi
      exact Finset.mem_union_left _ (ha hi)
    have hb' : Set.range g.a.support ⊆ Set.range c.support := by
      rw [hc]
      intro i hi
      exact Finset.mem_union_right _ ((lcSupport_iff _ _).mpr hi)
    obtain ⟨C,hC⟩ := lcConjugate_within a g.a c ha' hb' A g.U
    exact ⟨_,c,by rw [hc],C,hC⟩

/-- Gate list is traversed in reverse chronological order; no empty-gate special case. -/
noncomputable def lcBackward {n : ℕ} (gs : List (LCGate n))
    (O : Matrix (QState n) (QState n) ℝ) : Matrix (QState n) (QState n) ℝ :=
  gs.foldl (fun X g => lcBackwardGate g X) O

def lcCone {n : ℕ} (gs : List (LCGate n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  gs.foldl lcGrow S

theorem lcBackward_supported {n : ℕ} (gs : List (LCGate n)) (S : Finset (Fin n))
    (O : Matrix (QState n) (QState n) ℝ) (hO : lcSupported S O) :
    lcSupported (lcCone gs S) (lcBackward gs O) := by
  induction gs generalizing S O with
  | nil => exact hO
  | cons g gs ih =>
    exact ih _ _ (lcBackwardGate_supported S g O hO)

theorem lcSupported_traceEq {n : ℕ} (S : Finset (Fin n))
    (O ρ σ : Matrix (QState n) (QState n) ℝ) (hO : lcSupported S O)
    (h : partialTrace (lcSupportTerm S) ρ = partialTrace (lcSupportTerm S) σ) :
    Matrix.trace (O * ρ) = Matrix.trace (O * σ) := by
  obtain ⟨k,a,ha,A,rfl⟩ := hO
  have hai : Set.range a.support ⊆ Set.range (lcSupportTerm S).support := by
    rw [lcSupportTerm_range]
    exact ha
  let d := lcSubTerm a (lcSupportTerm S) hai
  have hA := localGateMatrix_nested a (lcSupportTerm S) d
    (lcSubTerm_support a (lcSupportTerm S) hai) A
  rw [← hA,lcTrace_dual (lcSupportTerm S) _ ρ,lcTrace_dual (lcSupportTerm S) _ σ,h]

theorem lcGate_trace_backward {n : ℕ} (g : LCGate n)
    (O ρ : Matrix (QState n) (QState n) ℝ) :
    Matrix.trace (O * localGateDensity g.a g.U ρ) =
      Matrix.trace (lcBackwardGate g O * ρ) := by
  unfold localGateDensity lcBackwardGate
  rw [← mul_assoc,← mul_assoc,Matrix.trace_mul_comm,← mul_assoc,← mul_assoc]

/-- Reverse-chronological gate list, applied in chronological order to a density. -/
noncomputable def lcForward {n : ℕ} (gs : List (LCGate n))
    (ρ : Matrix (QState n) (QState n) ℝ) : Matrix (QState n) (QState n) ℝ :=
  gs.foldr (fun g X => localGateDensity g.a g.U X) ρ

theorem lcForward_trace {n : ℕ} (gs : List (LCGate n))
    (O ρ : Matrix (QState n) (QState n) ℝ) :
    Matrix.trace (O * lcForward gs ρ) = Matrix.trace (lcBackward gs O * ρ) := by
  induction gs generalizing O with
  | nil => rfl
  | cons g gs ih =>
    change Matrix.trace (O * localGateDensity g.a g.U (lcForward gs ρ)) =
      Matrix.trace (lcBackward gs (lcBackwardGate g O) * ρ)
    rw [lcGate_trace_backward, ih]

theorem lcCausalCone {n : ℕ} (gs : List (LCGate n)) (S : Finset (Fin n))
    (O ρ σ : Matrix (QState n) (QState n) ℝ) (hO : lcSupported S O)
    (h : partialTrace (lcSupportTerm (lcCone gs S)) ρ =
      partialTrace (lcSupportTerm (lcCone gs S)) σ) :
    Matrix.trace (O * lcForward gs ρ) = Matrix.trace (O * lcForward gs σ) := by
  rw [lcForward_trace,lcForward_trace]
  exact lcSupported_traceEq _ _ _ _ (lcBackward_supported gs S O hO) h

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

def LocalOrthGate.toLCGate {n : ℕ} (g : LocalOrthGate n) : LCGate n :=
  ⟨g.arity,g.term,g.gate,g.orthogonal⟩

theorem lcForward_gateList {n : ℕ} (gs : List (LocalOrthGate n))
    (ρ : Matrix (QState n) (QState n) ℝ) :
    lcForward (gs.reverse.map LocalOrthGate.toLCGate) ρ = gateListDensity gs ρ := by
  induction gs generalizing ρ with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,lcForward,List.foldr_append,
      List.foldr_cons,List.foldr_nil]
    change lcForward (gs.reverse.map LocalOrthGate.toLCGate) (g.density ρ) =
      gateListDensity gs (g.density ρ)
    exact ih _

theorem gateListDensity_layered {n q : ℕ} (cs : LayeredCircuit n q)
    (ρ : Matrix (QState n) (QState n) ℝ) :
    gateListDensity (cs.flatMap ParallelLayer.gates) ρ = circuitDensity cs ρ := by
  induction cs generalizing ρ with
  | nil => rfl
  | cons L cs ih =>
    simp only [List.flatMap_cons,gateListDensity,List.foldl_append]
    change gateListDensity (cs.flatMap ParallelLayer.gates) (gateListDensity L.gates ρ) =
      circuitDensity cs (gateListDensity L.gates ρ)
    exact ih _

def lcCircuitCone {n q : ℕ} (cs : LayeredCircuit n q) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  lcCone ((cs.flatMap ParallelLayer.gates).reverse.map LocalOrthGate.toLCGate) S

theorem lcCausalCone_circuit {n q : ℕ} (cs : LayeredCircuit n q) (S : Finset (Fin n))
    (O ρ σ : Matrix (QState n) (QState n) ℝ) (hO : lcSupported S O)
    (h : partialTrace (lcSupportTerm (lcCircuitCone cs S)) ρ =
      partialTrace (lcSupportTerm (lcCircuitCone cs S)) σ) :
    Matrix.trace (O * circuitDensity cs ρ) = Matrix.trace (O * circuitDensity cs σ) := by
  have H := lcCausalCone ((cs.flatMap ParallelLayer.gates).reverse.map LocalOrthGate.toLCGate)
    S O ρ σ hO h
  simpa only [lcForward_gateList,gateListDensity_layered] using H

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

theorem lcSupport_card {n k : ℕ} (a : LocalTerm n k) : (lcSupport a).card=k := by
  unfold lcSupport
  rw [Finset.card_image_of_injective _ a.support.injective]
  simp

theorem lcGrow_union_disjoint {n : ℕ} (S T : Finset (Fin n)) (g : LCGate n)
    (h : Disjoint T (lcSupport g.a)) :
    lcGrow (S ∪ T) g = lcGrow S g ∪ T := by
  unfold lcGrow
  simp only [Finset.disjoint_union_left, and_iff_left h]
  by_cases H : Disjoint S (lcSupport g.a)
  · simp [H]
  · simp [H,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm]

theorem lcCone_union_disjoint {n : ℕ} (gs : List (LCGate n)) (S T : Finset (Fin n))
    (h : ∀ g ∈ gs, Disjoint T (lcSupport g.a)) :
    lcCone gs (S ∪ T) = lcCone gs S ∪ T := by
  induction gs generalizing S with
  | nil => rfl
  | cons g gs ih =>
    change lcCone gs (lcGrow (S ∪ T) g) = lcCone gs (lcGrow S g) ∪ T
    rw [lcGrow_union_disjoint S T g (h g (by simp))]
    exact ih _ (fun a ha => h a (by simp [ha]))

theorem lcCone_card_layer {n q : ℕ} (gs : List (LCGate n)) (S : Finset (Fin n))
    (hq : 1 ≤ q) (hsize : ∀ g ∈ gs, g.k ≤ q)
    (hdis : gs.Pairwise (fun g h => Disjoint (lcSupport g.a) (lcSupport h.a))) :
    (lcCone gs S).card ≤ q*S.card := by
  induction gs generalizing S with
  | nil => exact Nat.le_mul_of_pos_left _ hq
  | cons g gs ih =>
    have hrest := List.pairwise_cons.mp hdis
    have H (T : Finset (Fin n)) := ih T (fun a ha => hsize a (by simp [ha])) hrest.2
    change (lcCone gs (lcGrow S g)).card ≤ _
    let T := lcSupport g.a
    by_cases hST : Disjoint S T
    · rw [show lcGrow S g=S by simp [lcGrow,T,hST]]
      exact H S
    · rw [show lcGrow S g=S ∪ T by simp [lcGrow,T,hST],
          ← Finset.sdiff_union_self_eq_union,
          lcCone_union_disjoint gs (S \ T) T (fun a ha => hrest.1 a ha)]
      have hTcard : T.card ≤ q := by
        change (lcSupport g.a).card ≤ q
        rw [lcSupport_card]
        exact hsize g (by simp)
      have hSTpos : 0 < (S ∩ T).card :=
        Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hST)
      have hsum := Finset.card_sdiff_add_card_inter S T
      have hlt : (S \ T).card + 1 ≤ S.card := by omega
      calc
        _ ≤ (lcCone gs (S \ T)).card + T.card := Finset.card_union_le _ _
        _ ≤ q*(S \ T).card+q := Nat.add_le_add (H _) hTcard
        _ = q*((S \ T).card+1) := by rw [Nat.mul_add,Nat.mul_one]
        _ ≤ _ := Nat.mul_le_mul_left q hlt

theorem lcParallelLayer_card {n q : ℕ} (L : ParallelLayer n q) (S : Finset (Fin n))
    (hq : 1 ≤ q) :
    (lcCone (L.gates.reverse.map LocalOrthGate.toLCGate) S).card ≤ q*S.card := by
  apply lcCone_card_layer _ _ hq
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    exact L.arityBound a (List.mem_reverse.mp ha)
  · rw [List.pairwise_map,List.pairwise_reverse]
    apply L.disjoint.imp
    intro g h hd
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hi' := (lcSupport_iff _ _).mp hi
    have hj' := (lcSupport_iff _ _).mp hj
    exact Set.disjoint_left.mp hd hj' hi'

theorem lcCircuitCone_cons {n q : ℕ} (L : ParallelLayer n q) (cs : LayeredCircuit n q)
    (S : Finset (Fin n)) :
    lcCircuitCone (L::cs) S =
      lcCone (L.gates.reverse.map LocalOrthGate.toLCGate) (lcCircuitCone cs S) := by
  simp [lcCircuitCone,lcCone,List.flatMap_cons,List.reverse_append,List.foldl_append]

/-- Depth d and arity q bound the output cone by q^d times the initial support. -/
theorem lcCircuitCone_card {n q : ℕ} (cs : LayeredCircuit n q) (S : Finset (Fin n))
    (hq : 1 ≤ q) :
    (lcCircuitCone cs S).card ≤ q^cs.length*S.card := by
  induction cs with
  | nil => simp [lcCircuitCone,lcCone]
  | cons L cs ih =>
    rw [lcCircuitCone_cons]
    calc
      _ ≤ q*(lcCircuitCone cs S).card := lcParallelLayer_card L _ hq
      _ ≤ q*(q^cs.length*S.card) := Nat.mul_le_mul_left q ih
      _ = _ := by simp [pow_succ,Nat.mul_comm,Nat.mul_left_comm]

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

theorem partialTrace_nested {N n k : ℕ} (e : Fin n ↪ Fin N) (f : Fin k ↪ Fin n)
    (ρ : Matrix (QState N) (QState N) ℝ) :
    partialTrace (supportTerm f) (partialTrace (supportTerm e) ρ) =
      partialTrace (supportTerm (f.trans e)) ρ := by
  classical
  have H (A : Matrix (QState k) (QState k) ℝ) :
      Matrix.trace (A * partialTrace (supportTerm f) (partialTrace (supportTerm e) ρ)) =
        Matrix.trace (A * partialTrace (supportTerm (f.trans e)) ρ) := by
    rw [← lcTrace_dual, ← lcTrace_dual, ← lcTrace_dual]
    rw [localGateMatrix_nested (supportTerm (f.trans e)) (supportTerm e)
      (supportTerm f) (fun _ => rfl)]
  ext u v
  have h := H (Matrix.of (fun i j => if i = v ∧ j = u then (1:ℝ) else 0))
  simpa only [lcTrace_test_entry] using h

theorem partialTrace_add {n k : ℕ} (a : LocalTerm n k)
    (ρ σ : Matrix (QState n) (QState n) ℝ) :
    partialTrace a (ρ + σ) = partialTrace a ρ + partialTrace a σ := by
  classical
  ext i j
  simp only [partialTrace, Matrix.add_apply, Finset.sum_add_distrib]

theorem partialTrace_smul {n k : ℕ} (a : LocalTerm n k) (c : ℝ)
    (ρ : Matrix (QState n) (QState n) ℝ) :
    partialTrace a (c • ρ) = c • partialTrace a ρ := by
  classical
  ext i j
  simp only [partialTrace, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem partialTrace_zero {n k : ℕ} (a : LocalTerm n k) :
    partialTrace a (0 : Matrix (QState n) (QState n) ℝ) = 0 := by
  classical
  ext i j
  simp [partialTrace]

theorem partialTrace_sum {n k : ℕ} {J : Type*} (s : Finset J)
    (a : LocalTerm n k) (ρ : J → Matrix (QState n) (QState n) ℝ) :
    partialTrace a (∑ j ∈ s, ρ j) = ∑ j ∈ s, partialTrace a (ρ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partialTrace_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, partialTrace_add, ih]

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

noncomputable def registerTensor {N n : ℕ} (a : LocalTerm N n)
    (η : (Outside a → Fin 2) → ℝ) (ψ : QState n → ℝ) : QState N → ℝ :=
  fun x => η (stateEquiv a x).1 * ψ (stateEquiv a x).2

theorem registerTensor_join {N n : ℕ} (a : LocalTerm N n)
    (η : (Outside a → Fin 2) → ℝ) (ψ : QState n → ℝ)
    (z : Outside a → Fin 2) (u : QState n) :
    registerTensor a η ψ (join a z u) = η z * ψ u := by
  simp [registerTensor, join]

def embedOrthGate {N n : ℕ} (a : LocalTerm N n) (g : LocalOrthGate n) :
    LocalOrthGate N where
  arity := g.arity
  support := g.support.trans a.support
  gate := g.gate
  orthogonal := g.orthogonal

def embedParallelLayer {N n q : ℕ} (a : LocalTerm N n) (L : ParallelLayer n q) :
    ParallelLayer N q where
  gates := L.gates.map (embedOrthGate a)
  arityBound := by
    intro g hg
    obtain ⟨g', hg', he⟩ := List.mem_map.mp hg
    subst g
    exact L.arityBound g' hg'
  disjoint := by
    rw [List.pairwise_map]
    apply L.disjoint.imp
    intro g h hdis
    rw [Set.disjoint_left] at hdis ⊢
    intro x hx hy
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    have hij : g.support i = h.support j :=
      a.support.injective (hi.trans hj.symm)
    exact hdis ⟨i,rfl⟩ ⟨j,hij.symm⟩

def embedCircuit {N n q : ℕ} (a : LocalTerm N n) (cs : LayeredCircuit n q) :
    LayeredCircuit N q :=
  cs.map (embedParallelLayer a)

theorem embedCircuit_length {N n q : ℕ} (a : LocalTerm N n) (cs : LayeredCircuit n q) :
    (embedCircuit a cs).length = cs.length := by simp [embedCircuit]

theorem localGateApply_registerTensor {N n : ℕ} (a : LocalTerm N n)
    (U : Matrix (QState n) (QState n) ℝ)
    (η : (Outside a → Fin 2) → ℝ) (ψ : QState n → ℝ) :
    localGateApply a U (registerTensor a η ψ) = registerTensor a η (U.mulVec ψ) := by
  classical
  funext x
  obtain ⟨⟨z,u⟩,rfl⟩ := (stateEquiv a).symm.surjective x
  change localGateApply a U (registerTensor a η ψ) (join a z u) =
    registerTensor a η (U.mulVec ψ) (join a z u)
  rw [localGateApply_join, registerTensor_join]
  simp_rw [registerTensor_join, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem embedOrthGate_tensor {N n : ℕ} (a : LocalTerm N n) (g : LocalOrthGate n)
    (η : (Outside a → Fin 2) → ℝ) (ψ : QState n → ℝ) :
    (embedOrthGate a g).apply (registerTensor a η ψ) =
      registerTensor a η (g.apply ψ) := by
  have h := localGateMatrix_nested (embedOrthGate a g).term a g.term (fun _ => rfl) g.gate
  change (localGateMatrix (embedOrthGate a g).term g.gate).mulVec (registerTensor a η ψ) =
    registerTensor a η ((localGateMatrix g.term g.gate).mulVec ψ)
  rw [← h]
  exact localGateApply_registerTensor a (localGateMatrix g.term g.gate) η ψ

theorem embedGateList_tensor {N n : ℕ} (a : LocalTerm N n) (gs : List (LocalOrthGate n))
    (η : (Outside a → Fin 2) → ℝ) (ψ : QState n → ℝ) :
    gateListApply (gs.map (embedOrthGate a)) (registerTensor a η ψ) =
      registerTensor a η (gateListApply gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change gateListApply (gs.map (embedOrthGate a))
      ((embedOrthGate a g).apply (registerTensor a η ψ)) =
      registerTensor a η (gateListApply gs (g.apply ψ))
    rw [embedOrthGate_tensor, ih]

theorem embedCircuit_tensor {N n q : ℕ} (a : LocalTerm N n) (cs : LayeredCircuit n q)
    (η : (Outside a → Fin 2) → ℝ) (ψ : QState n → ℝ) :
    circuitApply (embedCircuit a cs) (registerTensor a η ψ) =
      registerTensor a η (circuitApply cs ψ) := by
  induction cs generalizing ψ with
  | nil => rfl
  | cons L cs ih =>
    change circuitApply (embedCircuit a cs)
      (gateListApply (L.gates.map (embedOrthGate a)) (registerTensor a η ψ)) =
      registerTensor a η (circuitApply cs (gateListApply L.gates ψ))
    rw [embedGateList_tensor, ih]

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

theorem productVector_norm {n : ℕ} (a : Fin n → Fin 2 → ℝ)
    (ha : ∀ i, normSq (a i) = 1) : normSq (productVector a) = 1 := by
  classical
  unfold normSq productVector
  simp_rw [← Finset.prod_pow]
  calc
    _ = ∏ i : Fin n, ∑ b : Fin 2, a i b ^ 2 := (Fintype.prod_sum (fun i b => a i b ^ 2)).symm
    _ = 1 := by
      change (∏ i, normSq (a i)) = 1
      simp [ha]

theorem productInput_norm {n : ℕ} (ψ : QState n → ℝ) (h : ProductInput ψ) :
    normSq ψ = 1 := by
  obtain ⟨a,ha,rfl⟩ := h
  exact productVector_norm a ha

theorem depth_prepared_norm {n q d : ℕ} (ψ : QState n → ℝ)
    (h : DepthPrepared q d ψ) : normSq ψ = 1 := by
  obtain ⟨cs,_,v,hv,rfl⟩ := h
  rw [circuit_norm]
  exact productInput_norm _ hv

noncomputable def shallowMarginalBody {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (q d : ℕ) : Set (MarginalCoordinates m k → ℝ) :=
  {x | ∃ ψ : QState n → ℝ, DepthPrepared q d ψ ∧
    x = marginalVector as (pureDensity ψ)}

theorem shallowMarginalBody_subset {n k m q d : ℕ} (as : Fin m → LocalTerm n k) :
    shallowMarginalBody as q d ⊆ marginalBody as := by
  rintro x ⟨ψ,hψ,rfl⟩
  exact ⟨pureDensity ψ, pureDensity_realDensity ψ (depth_prepared_norm ψ hψ), rfl⟩

theorem shallowClosedHull_compact {n k m q d : ℕ} (as : Fin m → LocalTerm n k) :
    IsCompact (closure (convexHull ℝ (shallowMarginalBody as q d))) := by
  apply (marginalBody_compact as).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (marginalBody_compact as).isClosed
  exact convexHull_min (shallowMarginalBody_subset as) (marginalBody_convex as)

def ShallowObjectiveWise {n k m : ℕ} (as : Fin m → LocalTerm n k)
    (q d : ℕ) (x : MarginalCoordinates m k → ℝ) (ε : ℝ) : Prop :=
  ∀ w : MarginalCoordinates m k → ℝ, ∃ ψ : QState n → ℝ, DepthPrepared q d ψ ∧
    coordinateEnergy w (marginalVector as (pureDensity ψ)) ≤
      coordinateEnergy w x + ε * ∑ i, |w i|

/-- A finite ensemble of actual depth-limited circuit outputs. This is not a
common pure output: neither global free randomness nor channel depth is
assigned until an explicit physical realization is supplied. -/
structure ShallowEnsemble (n q d : ℕ) where
  count : ℕ
  weights : Fin count → ℝ
  nonneg : ∀ j, 0 ≤ weights j
  total : ∑ j, weights j = 1
  state : Fin count → QState n → ℝ
  shallow : ∀ j, DepthPrepared q d (state j)

noncomputable def ShallowEnsemble.density {n q d : ℕ} (E : ShallowEnsemble n q d) :
    Matrix (QState n) (QState n) ℝ :=
  ∑ j, E.weights j • pureDensity (E.state j)

theorem ensemble_density_valid {n q d : ℕ} (E : ShallowEnsemble n q d) :
    RealDensity E.density := by
  classical
  have he : E.density = gramDensity (fun j i => Real.sqrt (E.weights j) * E.state j i) := by
    ext u v
    simp only [ShallowEnsemble.density, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      pureDensity, gramDensity]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = Real.sqrt (E.weights j)^2 * (E.state j u * E.state j v) := by rw [Real.sq_sqrt (E.nonneg j)]
      _ = _ := by ring
  refine ⟨?_,?_⟩
  · rw [he]
    exact gramDensity_psd _
  · rw [he, gramDensity_trace]
    have hn (j : Fin E.count) : normSq (fun i => Real.sqrt (E.weights j) * E.state j i) = E.weights j := by
      unfold normSq
      simp_rw [mul_pow]
      rw [← Finset.mul_sum, Real.sq_sqrt (E.nonneg j)]
      change E.weights j * normSq (E.state j) = E.weights j
      rw [depth_prepared_norm _ (E.shallow j), mul_one]
    simp_rw [hn]
    exact E.total

theorem ensemble_marginal_sum {n k m q d : ℕ} (as : Fin m → LocalTerm n k)
    (E : ShallowEnsemble n q d) :
    marginalVector as E.density = ∑ j, E.weights j • marginalVector as (pureDensity (E.state j)) := by
  simp only [← marginalProjection_apply, ShallowEnsemble.density, map_sum, map_smul]

/-- Finite branch budget: any per-objective shallow guarantee admits a single
weighted ensemble at the same tolerance plus arbitrary positive slack.
No compactness of the nonconvex shallow manifold is assumed. -/
theorem shallow_objectives_bounded_ensemble {n k m q d : ℕ} (as : Fin m → LocalTerm n k)
    (x : MarginalCoordinates m k → ℝ) (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 < η)
    (h : ShallowObjectiveWise as q d x ε) :
    ∃ E : ShallowEnsemble n q d,
      E.count ≤ Fintype.card (MarginalCoordinates m k) + 1 ∧
      ‖marginalVector as E.density - x‖ ≤ ε + η := by
  classical
  let S := closure (convexHull ℝ (shallowMarginalBody as q d))
  have hC : Convex ℝ S := (convex_convexHull ℝ _).closure
  have hK : IsCompact S := shallowClosedHull_compact as
  have ht : ∀ w : MarginalCoordinates m k → ℝ, ∃ z ∈ S,
      coordinateEnergy w z ≤ coordinateEnergy w x + ε * ∑ i, |w i| := by
    intro w
    obtain ⟨ψ,hψ,hE⟩ := h w
    exact ⟨_, subset_closure (subset_convexHull ℝ _ ⟨ψ,hψ,rfl⟩), hE⟩
  obtain ⟨z,hz,hd⟩ := (coordinate_simultaneous_rounding_iff S hC hK x ε hε).mp ht
  obtain ⟨y,hy,hyz⟩ := Metric.mem_closure_iff.mp hz η hη
  have hdy : ‖y - x‖ ≤ ε + η := by
    rw [dist_eq_norm] at hyz
    have hnorm : ‖y - z‖ < η := by rw [norm_sub_rev]; exact hyz
    calc
      ‖y-x‖ = ‖(y-z)+(z-x)‖ := by congr 1; abel
      _ ≤ ‖y-z‖ + ‖z-x‖ := norm_add_le _ _
      _ ≤ ε+η := by linarith
  obtain ⟨J,inst,v,w,hv,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hy
  let : Fintype J := inst
  let e := Fintype.equivFin J
  have hcard : Fintype.card J ≤ Fintype.card (MarginalCoordinates m k) + 1 := by
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range v)) ≤
        Module.finrank ℝ (MarginalCoordinates m k → ℝ) := Submodule.finrank_le _
    have hc := hi.card_le_finrank_succ.trans (Nat.add_le_add_right hle 1)
    simpa [Module.finrank_fintype_fun_eq_card] using hc
  have hvs (j : J) : ∃ ψ : QState n → ℝ, DepthPrepared q d ψ ∧
      v j = marginalVector as (pureDensity ψ) := hv ⟨j,rfl⟩
  choose ψ hψ hve using hvs
  let E : ShallowEnsemble n q d :=
    { count := Fintype.card J
      weights := fun j => w (e.symm j)
      nonneg := fun j => (hw _).le
      total := by
        exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).trans hs
      state := fun j => ψ (e.symm j)
      shallow := fun j => hψ _ }
  refine ⟨E,hcard,?_⟩
  rw [ensemble_marginal_sum]
  have hsum : (∑ j : Fin (Fintype.card J), w (e.symm j) •
      marginalVector as (pureDensity (ψ (e.symm j)))) = y := by
    calc
      _ = ∑ j : J, w j • marginalVector as (pureDensity (ψ j)) :=
        Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ = y := by
        simp_rw [← hve]
        exact he
  change ‖(∑ j : Fin (Fintype.card J), w (e.symm j) •
    marginalVector as (pureDensity (ψ (e.symm j)))) - x‖ ≤ ε+η
  rw [hsum]
  exact hdy

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

/-- A full-support, genuine two-qubit orthogonal gate, Hadamard on the
span of |00> and |11>, and identity on its orthogonal complement. -/
noncomputable def bellPrepAmp : ℝ := Real.sqrt (1/2)

noncomputable def bellPrepGate : Matrix (QState 2) (QState 2) ℝ := by
  classical
  exact fun u v =>
    if u 0 = u 1 ∧ v 0 = v 1 then
      if u 0 = 1 ∧ v 0 = 1 then -bellPrepAmp else bellPrepAmp
    else if u = v then 1 else 0

theorem bellPrepGate_orthogonal :
    bellPrepGate.transpose * bellPrepGate = 1 := by
  classical
  ext u v
  obtain ⟨⟨i,j⟩,rfl⟩ := bellEquiv.symm.surjective u
  obtain ⟨⟨k,l⟩,rfl⟩ := bellEquiv.symm.surjective v
  have hs : bellPrepAmp^2 = 1/2 := Real.sq_sqrt (by norm_num)
  change (∑ w, bellPrepGate w (bellWord i j) * bellPrepGate w (bellWord k l)) =
    (1 : Matrix (QState 2) (QState 2) ℝ) (bellWord i j) (bellWord k l)
  rw [bell_sum]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [bellPrepGate, bellWord, Matrix.one_apply, funext_iff, Fin.forall_fin_two] <;>
    nlinarith [hs]

noncomputable def bellZeroState : QState 2 → ℝ := fun q =>
  if q 0 = 0 ∧ q 1 = 0 then 1 else 0

theorem bellZeroState_unit : normSq bellZeroState = 1 := by
  rw [bell_norm_explicit]
  norm_num [bellZeroState, bellWord]

theorem bellPrepGate_apply :
    bellPrepGate.mulVec bellZeroState = bellState := by
  funext u
  obtain ⟨⟨i,j⟩,rfl⟩ := bellEquiv.symm.surjective u
  change (∑ w, bellPrepGate (bellWord i j) w * bellZeroState w) =
    bellState (bellWord i j)
  rw [bell_sum]
  fin_cases i <;> fin_cases j <;>
    norm_num [bellZeroState, bellPrepGate, bellPrepAmp, bellState, bellWord, funext_iff, Fin.forall_fin_two]

/-- This checks the actual lifted gate, not an untyped matrix multiplication. -/
theorem bellPrepGate_lift :
    localGateMatrix bellTerm bellPrepGate = bellPrepGate := by
  classical
  ext x y
  have e : ∀ q : QState 2, (stateEquiv bellTerm q).2 = q := by
    intro q
    rw [stateEquiv_apply]
    rfl
  have : IsEmpty (Outside bellTerm) := ⟨fun i => i.property ⟨i.val, rfl⟩⟩
  have eq : (stateEquiv bellTerm x).1 = (stateEquiv bellTerm y).1 := Subsingleton.elim _ _
  simp [localGateMatrix, eq, e]

theorem bellDepthOne_zero_energy :
    normSq (localGateApply bellTerm bellPrepGate bellZeroState) = 1 ∧
    hamEnergy [bellTerm] (localGateApply bellTerm bellPrepGate bellZeroState) = 0 := by
  rw [localGateApply, bellPrepGate_lift, bellPrepGate_apply]
  exact bell_entangled_zero

/-- Tensor product of arbitrary real one-qubit matrices, on the actual QState basis. -/
noncomputable def twoQubitProductMatrix (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (QState 2) (QState 2) ℝ :=
  fun u v => A (u 0) (v 0) * B (u 1) (v 1)

def TwoQubitProductDensity (ρ : Matrix (QState 2) (QState 2) ℝ) : Prop :=
  ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, RealDensity A ∧ RealDensity B ∧
    ρ = twoQubitProductMatrix A B

theorem twoQubitProductMatrix_diag_det (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    twoQubitProductMatrix A B (bellWord 0 0) (bellWord 0 0) *
      twoQubitProductMatrix A B (bellWord 1 1) (bellWord 1 1) =
    twoQubitProductMatrix A B (bellWord 0 1) (bellWord 0 1) *
      twoQubitProductMatrix A B (bellWord 1 0) (bellWord 1 0) := by
  norm_num [twoQubitProductMatrix, bellWord]
  ring

noncomputable def classicalBitDensity (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  pureDensity (fun j => if j=i then 1 else 0)

theorem classicalBitDensity_valid (i : Fin 2) : RealDensity (classicalBitDensity i) := by
  apply pureDensity_realDensity
  fin_cases i <;> norm_num [normSq, Fin.sum_univ_two]

noncomputable def zzDensity (i : Fin 2) : Matrix (QState 2) (QState 2) ℝ :=
  twoQubitProductMatrix (classicalBitDensity i) (classicalBitDensity i)

theorem zzDensity_product (i : Fin 2) : TwoQubitProductDensity (zzDensity i) :=
  ⟨_,_,classicalBitDensity_valid i,classicalBitDensity_valid i,rfl⟩

noncomputable def zzMidpoint : Matrix (QState 2) (QState 2) ℝ :=
  (1/2:ℝ) • (zzDensity 0 + zzDensity 1)

theorem zzDensity_realDensity (i : Fin 2) : RealDensity (zzDensity i) := by
  let ψ : QState 2 → ℝ := fun u => if u 0=i ∧ u 1=i then 1 else 0
  have h : zzDensity i = pureDensity ψ := by
    ext u v
    simp only [zzDensity, twoQubitProductMatrix, classicalBitDensity, pureDensity, ψ]
    split <;> split <;> split <;> split <;> simp_all
  rw [h]
  apply pureDensity_realDensity
  rw [bell_norm_explicit]
  fin_cases i <;> norm_num [ψ, bellWord]

theorem zzMidpoint_realDensity : RealDensity zzMidpoint := by
  have hc := realDensity_convex (zzDensity_realDensity 0) (zzDensity_realDensity 1)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ)+(1/2)=1 by norm_num)
  change RealDensity ((1/2:ℝ) • zzDensity 0 + (1/2:ℝ) • zzDensity 1) at hc
  simpa only [zzMidpoint, smul_add] using hc

theorem zzMidpoint_not_product : ¬ TwoQubitProductDensity zzMidpoint := by
  rintro ⟨A,B,_,_,h⟩
  have hd := twoQubitProductMatrix_diag_det A B
  rw [← h] at hd
  norm_num [zzMidpoint, zzDensity, twoQubitProductMatrix, classicalBitDensity, pureDensity,
    bellWord, Matrix.smul_apply, Matrix.add_apply] at hd

theorem twoQubitProductDensity_not_convex :
    ¬ Convex ℝ {ρ : Matrix (QState 2) (QState 2) ℝ | TwoQubitProductDensity ρ} := by
  intro h
  have ha := zzDensity_product 0
  have hb := zzDensity_product 1
  have hc := h ha hb (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) + 1/2 = 1 by norm_num)
  apply zzMidpoint_not_product
  change TwoQubitProductDensity ((1/2:ℝ) • zzDensity 0 + (1/2:ℝ) • zzDensity 1) at hc
  simpa only [zzMidpoint, smul_add] using hc

theorem bellDepthOne_density :
    localGateDensity bellTerm bellPrepGate (pureDensity bellZeroState) =
      pureDensity bellState := by
  rw [localGateDensity_pure, localGateApply, bellPrepGate_lift, bellPrepGate_apply]

theorem bellDepthOne_density_zero_energy :
    RealDensity (localGateDensity bellTerm bellPrepGate (pureDensity bellZeroState)) ∧
    densityHamEnergy [bellTerm]
      (localGateDensity bellTerm bellPrepGate (pureDensity bellZeroState)) = 0 := by
  rw [bellDepthOne_density, densityHamEnergy_pure]
  exact ⟨pureDensity_realDensity _ bell_entangled_zero.1, bell_entangled_zero.2⟩

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

noncomputable def bellPhysicalGate : LocalOrthGate 2 :=
  ⟨2, Function.Embedding.refl _, bellPrepGate, bellPrepGate_orthogonal⟩

theorem bellPhysicalGate_apply :
    bellPhysicalGate.apply bellZeroState = bellState := by
  have hl : localGateMatrix bellPhysicalGate.term bellPrepGate = bellPrepGate := by
    classical
    ext x y
    have e : ∀ q : QState 2, (stateEquiv bellPhysicalGate.term q).2 = q := by
      intro q
      rw [stateEquiv_apply]
      rfl
    have : IsEmpty (Outside bellPhysicalGate.term) :=
      ⟨fun i => i.property ⟨i.val, rfl⟩⟩
    have eq : (stateEquiv bellPhysicalGate.term x).1 =
        (stateEquiv bellPhysicalGate.term y).1 := Subsingleton.elim _ _
    simp [localGateMatrix, eq, e]
  change (localGateMatrix bellPhysicalGate.term bellPrepGate).mulVec bellZeroState = bellState
  rw [hl, bellPrepGate_apply]

theorem bellZeroState_product : ProductInput bellZeroState := by
  refine ⟨fun _ j => if j = 0 then 1 else 0, ?_, ?_⟩
  · intro i
    norm_num [normSq, Fin.sum_univ_two]
  · funext u
    unfold bellZeroState productVector
    rw [Fin.prod_univ_two]
    by_cases h0 : u 0 = 0 <;> by_cases h1 : u 1 = 0 <;> simp [h0,h1]

theorem bell_depth_one : DepthPrepared 2 1 bellState := by
  refine ⟨[singletonLayer bellPhysicalGate (by decide)], by simp,
    bellZeroState,bellZeroState_product,?_⟩
  rw [singleton_layer_apply, bellPhysicalGate_apply]

theorem bell_not_depth_zero (q : ℕ) : ¬ DepthPrepared q 0 bellState := by
  rw [depth_zero_iff_product]
  rintro ⟨a,ha,h⟩
  have he : hamEnergy [bellTerm] bellState = 0 := bell_entangled_zero.2
  have h0 : a 0 0 ^ 2 + a 0 1 ^ 2 = 1 := by
    simpa [normSq, Fin.sum_univ_two] using ha 0
  have h1 : a 1 0 ^ 2 + a 1 1 ^ 2 = 1 := by
    simpa [normSq, Fin.sum_univ_two] using ha 1
  rw [h] at he
  unfold productVector at he
  simp only [Fin.prod_univ_two] at he
  have hg := bell_real_product_gap (a 0) (a 1) h0 h1
  linarith

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP
open scoped BigOperators

def catWord (n : ℕ) (b : Fin 2) : QState (n+1) := fun _ => b

theorem catWord_injective (n : ℕ) : Function.Injective (catWord n) := by
  intro b c h
  exact congrFun h 0

noncomputable def catAmplitude (n : ℕ) (x : QState (n+1)) : ℝ :=
  if x = catWord n 0 ∨ x = catWord n 1 then 1 / Real.sqrt 2 else 0

noncomputable def catSamplerMass (n : ℕ) (x : QState (n+1)) : ℝ :=
  ∑ b : Fin 2, if catWord n b = x then (1:ℝ)/2 else 0

theorem catAmplitude_sq (n : ℕ) (x : QState (n+1)) :
    catAmplitude n x ^ 2 = catSamplerMass n x := by
  classical
  have hd : catWord n 0 ≠ catWord n 1 := fun h => (by decide : (0:Fin 2) ≠ 1) (catWord_injective n h)
  by_cases h0 : x = catWord n 0
  · subst x
    simp [catAmplitude,catSamplerMass,Fin.sum_univ_two,hd,Ne.symm hd]
  · by_cases h1 : x = catWord n 1
    · subst x
      simp [catAmplitude,catSamplerMass,Fin.sum_univ_two,hd,Ne.symm hd]
    · simp [catAmplitude,catSamplerMass,Fin.sum_univ_two,h0,h1,Ne.symm h0,Ne.symm h1]

theorem catSamplerMass_nonneg (n : ℕ) (x : QState (n+1)) :
    0 ≤ catSamplerMass n x := by
  rw [← catAmplitude_sq]
  positivity

theorem catSamplerMass_sum (n : ℕ) :
    (∑ x : QState (n+1), catSamplerMass n x) = 1 := by
  classical
  unfold catSamplerMass
  rw [Finset.sum_comm]
  simp [eq_comm (a := catWord n _)]

theorem catAmplitude_normalized (n : ℕ) : normSq (catAmplitude n) = 1 := by
  unfold normSq
  simp_rw [catAmplitude_sq]
  exact catSamplerMass_sum n

noncomputable def catPairMass (n : ℕ) (i j : Fin (n+1)) (b c : Fin 2) : ℝ :=
  ∑ x : QState (n+1), if x i=b ∧ x j=c then catSamplerMass n x else 0

theorem catSampler_expectation (n : ℕ) (f : QState (n+1) → ℝ) :
    (∑ x : QState (n+1), catSamplerMass n x * f x) =
      (f (catWord n 0) + f (catWord n 1))/2 := by
  classical
  unfold catSamplerMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul, Fin.sum_univ_two]
  ring

theorem catPairMass_exact (n : ℕ) (i j : Fin (n+1)) (b c : Fin 2) :
    catPairMass n i j b c = if b=c then 1/2 else 0 := by
  classical
  let f : QState (n+1) → ℝ := fun x => if x i=b ∧ x j=c then 1 else 0
  have h : catPairMass n i j b c = ∑ x, catSamplerMass n x * f x := by
    unfold catPairMass
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x i=b ∧ x j=c <;> simp [f,hx]
  rw [h,catSampler_expectation]
  fin_cases b <;> fin_cases c <;> norm_num [f,catWord]

theorem catPair_not_independent (n : ℕ) (i j : Fin (n+1)) :
    ¬ ∃ f g : Fin 2 → ℝ, ∀ b c, catPairMass n i j b c = f b*g c := by
  rintro ⟨f,g,h⟩
  have h00 := h 0 0
  have h01 := h 0 1
  have h11 := h 1 1
  rw [catPairMass_exact] at h00 h01 h11
  norm_num at h00 h01 h11
  rcases h01 with hz | hz
  · rw [hz,zero_mul] at h00; norm_num at h00
  · rw [hz,mul_zero] at h11; norm_num at h11

def catPairSupport {N : ℕ} (i j : Fin N) (h : i≠j) : Fin 2 ↪ Fin N where
  toFun := ![i,j]
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all

def catParityTerm {N : ℕ} (i j : Fin N) (h : i≠j) : LocalTerm N 2 :=
  ⟨catPairSupport i j h, fun u v => if u=v ∧ u 0 ≠ u 1 then 1 else 0⟩

theorem catParityTerm_localEnergy {N : ℕ} (i j : Fin N) (h : i≠j) (ψ : QState 2 → ℝ) :
    localEnergy (catParityTerm i j h) ψ =
      ∑ u, if u 0 ≠ u 1 then ψ u^2 else 0 := by
  classical
  unfold localEnergy
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single u]
  · by_cases hu : u 0 = u 1 <;> simp [catParityTerm,hu,pow_two]
  · intro v _ hv
    simp [catParityTerm,Ne.symm hv]
  · simp

theorem catParityTerm_valid {N : ℕ} (i j : Fin N) (h : i≠j) :
    (catParityTerm i j h).Valid := by
  classical
  constructor
  · intro u v
    by_cases huv : u=v
    · subst v; rfl
    · simp [catParityTerm,huv,Ne.symm huv]
  · intro ψ
    rw [catParityTerm_localEnergy]
    constructor
    · apply Finset.sum_nonneg
      intro u _
      split <;> positivity
    · unfold normSq
      apply Finset.sum_le_sum
      intro u _
      split
      · exact le_rfl
      · positivity

theorem catParityTerm_zero {n : ℕ} (i j : Fin (n+1)) (h : i≠j) :
    termEnergy (catParityTerm i j h) (catAmplitude n) = 0 := by
  classical
  unfold termEnergy
  apply Finset.sum_eq_zero
  intro z _
  rw [catParityTerm_localEnergy]
  apply Finset.sum_eq_zero
  intro u _
  by_cases hu : u 0 = u 1
  · simp [hu]
  · have hn : ∀ b : Fin 2, join (catParityTerm i j h) z u ≠ catWord n b := by
      intro b he
      have h0 := join_local (catParityTerm i j h) z u 0
      have h1 := join_local (catParityTerm i j h) z u 1
      rw [he] at h0 h1
      simp [catWord] at h0 h1
      exact hu (h0.symm.trans h1)
    simp [catAmplitude,hu,hn 0,hn 1]

/-- The same ZZ constraint has a product ground state; this is not an NLTS witness. -/
noncomputable def catZeroProduct (n : ℕ) (x : QState (n+1)) : ℝ :=
  if x=catWord n 0 then 1 else 0

theorem catZeroProduct_factors (n : ℕ) (x : QState (n+1)) :
    catZeroProduct n x = ∏ i, if x i=0 then (1:ℝ) else 0 := by
  classical
  by_cases h : x=catWord n 0
  · subst x; simp [catZeroProduct,catWord]
  · have he : ∃ i, x i ≠ 0 := by
      by_contra hh
      push Not at hh
      apply h
      funext i
      exact hh i
    obtain ⟨i,hi⟩ := he
    rw [catZeroProduct,ite_eq_right h,Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [hi]

theorem catZeroProduct_normalized (n : ℕ) : normSq (catZeroProduct n) = 1 := by
  classical
  unfold normSq catZeroProduct
  simp [ite_pow]

theorem catParityTerm_zeroProduct {n : ℕ} (i j : Fin (n+1)) (h : i≠j) :
    termEnergy (catParityTerm i j h) (catZeroProduct n) = 0 := by
  classical
  unfold termEnergy
  apply Finset.sum_eq_zero
  intro z _
  rw [catParityTerm_localEnergy]
  apply Finset.sum_eq_zero
  intro u _
  by_cases hu : u 0 = u 1
  · simp [hu]
  · have hn : join (catParityTerm i j h) z u ≠ catWord n 0 := by
      intro he
      have h0 := join_local (catParityTerm i j h) z u 0
      have h1 := join_local (catParityTerm i j h) z u 1
      rw [he] at h0 h1
      simp [catWord] at h0 h1
      exact hu (h0.symm.trans h1)
    simp [catZeroProduct,hu,hn]

theorem catParityTerm_extendedMatrix {N : ℕ} (i j : Fin N) (h : i≠j) :
    extendedMatrix (catParityTerm i j h) =
      Matrix.diagonal (fun x : QState N => if x i≠x j then (1:ℝ) else 0) := by
  classical
  ext x y
  by_cases hxy : x=y
  · subst y
    have he : (catParityTerm i j h).entry ((stateEquiv (catParityTerm i j h) x).2)
        ((stateEquiv (catParityTerm i j h) x).2) =
          (if x i≠x j then (1:ℚ) else 0) := by
      rw [stateEquiv_apply]
      simp [catParityTerm,catPairSupport]
    by_cases hx : x i=x j <;> simp [extendedMatrix,he,Matrix.diagonal,hx]
  · by_cases ho : (stateEquiv (catParityTerm i j h) x).1 =
        (stateEquiv (catParityTerm i j h) y).1
    · have hl : (stateEquiv (catParityTerm i j h) x).2 ≠
          (stateEquiv (catParityTerm i j h) y).2 := by
        intro hl
        exact hxy ((stateEquiv (catParityTerm i j h)).injective (Prod.ext ho hl))
      have he : (catParityTerm i j h).entry ((stateEquiv (catParityTerm i j h) x).2)
          ((stateEquiv (catParityTerm i j h) y).2) = 0 := by
        change (if _ = _ ∧ _ then (1:ℚ) else 0) = 0
        simp [hl]
      simp [extendedMatrix,ho,he,Matrix.diagonal,hxy]
    · simp [extendedMatrix,ho,Matrix.diagonal,hxy]

theorem catParityTerms_commute {N : ℕ} (i j i' j' : Fin N)
    (h : i≠j) (h' : i'≠j') :
    Commute (extendedMatrix (catParityTerm i j h)) (extendedMatrix (catParityTerm i' j' h')) := by
  classical
  rw [catParityTerm_extendedMatrix,catParityTerm_extendedMatrix]
  simp [Commute,SemiconjBy,Matrix.diagonal_mul_diagonal,mul_comm]

theorem catParityTerm_projector {N : ℕ} (i j : Fin N) (h : i≠j) :
    extendedMatrix (catParityTerm i j h) * extendedMatrix (catParityTerm i j h) =
      extendedMatrix (catParityTerm i j h) := by
  classical
  rw [catParityTerm_extendedMatrix,Matrix.diagonal_mul_diagonal]
  congr 1
  funext u
  by_cases hu : u i=u j <;> simp [hu]

/-- GHZ's four Pauli-context constraints cannot share deterministic local outcomes.
No probabilistic mixture supported on such assignments can satisfy all four exactly. -/
theorem cat_no_common_pauli_assignment (x y : Fin 3 → ℝ)
    (hy : ∀ i, (y i)^2=1) :
    ¬ (x 0*x 1*x 2=1 ∧ x 0*y 1*y 2= -1 ∧ y 0*x 1*y 2= -1 ∧
      y 0*y 1*x 2= -1) := by
  rintro ⟨hxxx,hxyy,hyxy,hyyx⟩
  have hprod : (x 0*y 1*y 2)*(y 0*x 1*y 2)*(y 0*y 1*x 2)=x 0*x 1*x 2 := by
    calc
      _ = x 0*x 1*x 2*((y 0)^2*(y 1)^2*(y 2)^2) := by ring
      _ = _ := by rw [hy 0,hy 1,hy 2]; ring
  rw [hxyy,hyxy,hyyx,hxxx] at hprod
  norm_num at hprod

def catPauliX (a b : Fin 2) : ℂ := if a=b then 0 else 1

noncomputable def catPauliY (a b : Fin 2) : ℂ :=
  if a=b then 0 else if a=0 then -Complex.I else Complex.I

noncomputable def catPauliTensor (ys : Fin 3 → Bool) :
    Matrix (QState 3) (QState 3) ℂ :=
  fun x y => ∏ i, if ys i then catPauliY (x i) (y i) else catPauliX (x i) (y i)

noncomputable def catPauliVector (x : QState 3) : ℂ :=
  (if x=catWord 2 0 then 1 else 0) + (if x=catWord 2 1 then 1 else 0)

theorem catPauliTensor_action (ys : Fin 3 → Bool) (x : QState 3) :
    (catPauliTensor ys).mulVec catPauliVector x =
      catPauliTensor ys x (catWord 2 0) + catPauliTensor ys x (catWord 2 1) := by
  classical
  unfold Matrix.mulVec dotProduct catPauliVector
  simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
  simp

theorem catPauli_XXX :
    (catPauliTensor ![false,false,false]).mulVec catPauliVector = catPauliVector := by
  funext x
  rw [catPauliTensor_action]
  have hx : x = ![x 0,x 1,x 2] := by funext i; fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [catPauliTensor,catPauliX,catPauliVector,catWord,Fin.prod_univ_three,
      funext_iff,Fin.forall_fin_succ]

theorem catPauli_XYY :
    (catPauliTensor ![false,true,true]).mulVec catPauliVector = -catPauliVector := by
  funext x
  rw [catPauliTensor_action]
  have hx : x = ![x 0,x 1,x 2] := by funext i; fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [catPauliTensor,catPauliX,catPauliY,catPauliVector,catWord,Fin.prod_univ_three,
      funext_iff,Fin.forall_fin_succ,Pi.neg_apply,Complex.I_mul_I]

theorem catPauli_YXY :
    (catPauliTensor ![true,false,true]).mulVec catPauliVector = -catPauliVector := by
  funext x
  rw [catPauliTensor_action]
  have hx : x = ![x 0,x 1,x 2] := by funext i; fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [catPauliTensor,catPauliX,catPauliY,catPauliVector,catWord,Fin.prod_univ_three,
      funext_iff,Fin.forall_fin_succ,Pi.neg_apply,Complex.I_mul_I]

theorem catPauli_YYX :
    (catPauliTensor ![true,true,false]).mulVec catPauliVector = -catPauliVector := by
  funext x
  rw [catPauliTensor_action]
  have hx : x = ![x 0,x 1,x 2] := by funext i; fin_cases i <;> rfl
  rw [hx]
  generalize x 0 = a
  generalize x 1 = b
  generalize x 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [catPauliTensor,catPauliX,catPauliY,catPauliVector,catWord,Fin.prod_univ_three,
      funext_iff,Fin.forall_fin_succ,Pi.neg_apply,Complex.I_mul_I]


noncomputable def finiteOrbit (G : Type*) [Group G] [Fintype G] {X : Type*}
    [DecidableEq X] [MulAction G X] (seed : X) : Finset X :=
  Finset.univ.image (fun g : G => g • seed)

/-- Exact probability law of a normalized signed orbit state.  Invariance under
signed permutations preserves squared amplitudes even when signs themselves vary. -/
theorem signedOrbit_mass {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [DecidableEq X] [MulAction G X] (seed : X) (ψ : X → ℝ)
    (hunit : ∑ x, (ψ x)^2 = 1)
    (hsigned : ∀ g : G, ∀ x : X, ∃ σ : ℝ, σ^2=1 ∧ ψ (g • x) = σ*ψ x)
    (hzero : ∀ x ∉ finiteOrbit G seed, ψ x=0) (x : X) :
    (ψ x)^2 = if x ∈ finiteOrbit G seed then 1 / ((finiteOrbit G seed).card : ℝ) else 0 := by
  classical
  have hconst : ∀ x ∈ finiteOrbit G seed, (ψ x)^2 = (ψ seed)^2 := by
    intro x hx
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨σ,hσ,hs⟩ := hsigned g seed
    rw [hs,mul_pow,hσ,one_mul]
  have hsum : ((finiteOrbit G seed).card : ℝ) * (ψ seed)^2 = 1 := by
    calc
      _ = ∑ x ∈ finiteOrbit G seed, (ψ seed)^2 := by simp
      _ = ∑ x ∈ finiteOrbit G seed, (ψ x)^2 := by
        apply Finset.sum_congr rfl
        intro x hx
        exact (hconst x hx).symm
      _ = ∑ x : X, (ψ x)^2 := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        simp [hzero x hx]
      _ = 1 := hunit
  have hpos : 0 < (finiteOrbit G seed).card := Finset.card_pos.mpr
    ⟨seed,Finset.mem_image.mpr ⟨1,Finset.mem_univ _,one_smul _ _⟩⟩
  by_cases hx : x ∈ finiteOrbit G seed
  · rw [ite_eq_left hx,hconst x hx,eq_div_iff (by exact_mod_cast (ne_of_gt hpos))]
    rw [mul_comm]
    exact hsum
  · simp [hx,hzero x hx]

/-- Uniform input sampling of a map with equal nonempty fibers is exactly uniform
on its image; arbitrary raw seeds and collisions are accounted for. -/
theorem uniform_image_from_equal_fibers {A B : Type*} [Fintype A] [Nonempty A]
    [DecidableEq B] (f : A → B) (r : ℕ) (hr : 0<r)
    (hf : ∀ y ∈ Finset.univ.image f, (Finset.univ.filter (fun a => f a=y)).card=r)
    (y : B) :
    ((Finset.univ.filter (fun a => f a=y)).card : ℝ) / (Fintype.card A : ℝ) =
      if y∈Finset.univ.image f then 1 / ((Finset.univ.image f).card : ℝ) else 0 := by
  classical
  have hcount : Fintype.card A = (Finset.univ.image f).card*r := by
    calc
      _ = ∑ y ∈ Finset.univ.image f, (Finset.univ.filter (fun a => f a=y)).card :=
        Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_image_of_mem f (Finset.mem_univ a))
      _ = ∑ _y ∈ Finset.univ.image f, r := Finset.sum_congr rfl hf
      _ = _ := by simp
  have hi : 0 < (Finset.univ.image f).card := Finset.card_pos.mpr (Finset.univ_nonempty.image f)
  by_cases hy : y ∈ Finset.univ.image f
  · rw [ite_eq_left hy,hf y hy,hcount,Nat.cast_mul]
    field_simp [show (r:ℝ) ≠ 0 by exact_mod_cast (ne_of_gt hr),
      show ((Finset.univ.image f).card:ℝ) ≠ 0 by exact_mod_cast (ne_of_gt hi)]
  · have hz : (Finset.univ.filter (fun a => f a=y)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,he⟩ := Finset.mem_filter.mp hx
      exact hy (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,he⟩)
    simp [hy,hz]



theorem finiteOrbit_fiber_card_constant {G X : Type*} [Group G] [Fintype G]
    [DecidableEq X] [MulAction G X] (seed x : X) (hx : x∈finiteOrbit G seed) :
    (Finset.univ.filter (fun g : G => g • seed = x)).card =
      (Finset.univ.filter (fun g : G => g • seed = seed)).card := by
  classical
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  let e : {g : G // g • seed = a • seed} ≃ {g : G // g • seed = seed} := {
    toFun := fun g => ⟨a⁻¹*g.val, by simp [mul_smul,g.property]⟩
    invFun := fun g => ⟨a*g.val, by simp [mul_smul,g.property]⟩
    left_inv := by intro g; apply Subtype.ext; simp
    right_inv := by intro g; apply Subtype.ext; simp  }
  have H := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_subtype] at H
  exact H

theorem signedOrbit_exact_group_sampler {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [DecidableEq X] [MulAction G X] (seed : X) (ψ : X → ℝ)
    (hunit : ∑ x, (ψ x)^2 = 1)
    (hsigned : ∀ g : G, ∀ x : X, ∃ σ : ℝ, σ^2=1 ∧ ψ (g • x) = σ*ψ x)
    (hzero : ∀ x ∉ finiteOrbit G seed, ψ x=0) (x : X) :
    (ψ x)^2 = ((Finset.univ.filter (fun g : G => g • seed = x)).card : ℝ) / (Fintype.card G : ℝ) := by
  classical
  rw [signedOrbit_mass seed ψ hunit hsigned hzero x]
  let r := (Finset.univ.filter (fun g : G => g • seed = seed)).card
  have hr : 0<r := Finset.card_pos.mpr ⟨1,by simp⟩
  symm
  apply uniform_image_from_equal_fibers (fun g : G => g • seed) r hr
  intro y hy
  exact finiteOrbit_fiber_card_constant seed y hy

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

def GateDisjoint {n : ℕ} (g h : LocalOrthGate n) : Prop :=
  Disjoint (Set.range g.support) (Set.range h.support)

def CrossDisjoint {n : ℕ} (gs hs : List (LocalOrthGate n)) : Prop :=
  ∀ g ∈ gs, ∀ h ∈ hs, GateDisjoint g h

theorem physical_gates_commute {n : ℕ} (g h : LocalOrthGate n) (hd : GateDisjoint g h)
    (ψ : QState n → ℝ) : g.apply (h.apply ψ) = h.apply (g.apply ψ) := by
  have hd' : lcDisjoint g.term h.term := by
    intro i j he
    exact (Set.disjoint_left.mp hd) ⟨i,rfl⟩ ⟨j,he.symm⟩
  unfold LocalOrthGate.apply localGateApply
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    localGateMatrix_disjoint_commute g.term h.term hd' g.gate h.gate]

theorem gateList_append {n : ℕ} (gs hs : List (LocalOrthGate n)) (ψ : QState n → ℝ) :
    gateListApply (gs ++ hs) ψ = gateListApply hs (gateListApply gs ψ) := by
  simp [gateListApply, List.foldl_append]

theorem gate_gateList_commute {n : ℕ} (g : LocalOrthGate n) (hs : List (LocalOrthGate n))
    (hd : ∀ h ∈ hs, GateDisjoint g h) (ψ : QState n → ℝ) :
    g.apply (gateListApply hs ψ) = gateListApply hs (g.apply ψ) := by
  induction hs generalizing ψ with
  | nil => rfl
  | cons h hs ih =>
    change g.apply (gateListApply hs (h.apply ψ)) = gateListApply hs (h.apply (g.apply ψ))
    rw [ih (fun a ha => hd a (by simp [ha])), physical_gates_commute g h (hd h (by simp))]

theorem gateLists_commute {n : ℕ} (gs hs : List (LocalOrthGate n))
    (hd : CrossDisjoint gs hs) (ψ : QState n → ℝ) :
    gateListApply gs (gateListApply hs ψ) = gateListApply hs (gateListApply gs ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change gateListApply gs (g.apply (gateListApply hs ψ)) = gateListApply hs (gateListApply gs (g.apply ψ))
    rw [gate_gateList_commute g hs (hd g (by simp)), ih (fun a ha => hd a (by simp [ha]))]

def mergeLayer {n q : ℕ} (L M : ParallelLayer n q)
    (hd : CrossDisjoint L.gates M.gates) : ParallelLayer n q where
  gates := L.gates ++ M.gates
  arityBound := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact L.arityBound g h
    · exact M.arityBound g h
  disjoint := List.pairwise_append.mpr ⟨L.disjoint,M.disjoint,hd⟩

def CircuitDisjoint {n q : ℕ} (cs ds : LayeredCircuit n q) : Prop :=
  ∀ L ∈ cs, ∀ M ∈ ds, CrossDisjoint L.gates M.gates

theorem gateList_circuit_commute {n q : ℕ} (gs : List (LocalOrthGate n))
    (cs : LayeredCircuit n q)
    (hd : ∀ L ∈ cs, CrossDisjoint gs L.gates) (ψ : QState n → ℝ) :
    gateListApply gs (circuitApply cs ψ) = circuitApply cs (gateListApply gs ψ) := by
  induction cs generalizing ψ with
  | nil => rfl
  | cons L cs ih =>
    change gateListApply gs (circuitApply cs (gateListApply L.gates ψ)) =
      circuitApply cs (gateListApply L.gates (gateListApply gs ψ))
    rw [ih (fun M hM => hd M (by simp [hM])), gateLists_commute gs L.gates (hd L (by simp))]

/-- Merge two schedules on disjoint registers, padding with idle layers.
Depth is the maximum of the two input depths, not their sum. -/
def parallelCombine {n q : ℕ} :
    (cs ds : LayeredCircuit n q) → CircuitDisjoint cs ds → LayeredCircuit n q
  | [], ds, _ => ds
  | cs, [], _ => cs
  | L::cs, M::ds, hd =>
    mergeLayer L M (hd L (by simp) M (by simp)) ::
      parallelCombine cs ds (fun a ha b hb => hd a (by simp [ha]) b (by simp [hb]))

theorem parallelCombine_length {n q : ℕ} (cs ds : LayeredCircuit n q)
    (hd : CircuitDisjoint cs ds) :
    (parallelCombine cs ds hd).length = max cs.length ds.length := by
  induction cs generalizing ds with
  | nil => simp [parallelCombine]
  | cons L cs ih =>
    cases ds with
    | nil => simp [parallelCombine]
    | cons M ds =>
      let hd' : CircuitDisjoint cs ds := fun a ha b hb => hd a (by simp [ha]) b (by simp [hb])
      change (parallelCombine cs ds hd').length + 1 = max (cs.length+1) (ds.length+1)
      rw [ih ds hd']
      omega

theorem parallelCombine_apply {n q : ℕ} (cs ds : LayeredCircuit n q)
    (hd : CircuitDisjoint cs ds) (ψ : QState n → ℝ) :
    circuitApply (parallelCombine cs ds hd) ψ = circuitApply ds (circuitApply cs ψ) := by
  induction cs generalizing ds ψ with
  | nil => rfl
  | cons L cs ih =>
    cases ds with
    | nil => rfl
    | cons M ds =>
      let hd' : CircuitDisjoint cs ds := fun a ha b hb => hd a (by simp [ha]) b (by simp [hb])
      let hM : ∀ a ∈ cs, CrossDisjoint M.gates a.gates :=
        fun a ha g hg h hh => (hd a (by simp [ha]) M (by simp) h hh g hg).symm
      change circuitApply (parallelCombine cs ds hd')
        (gateListApply (L.gates ++ M.gates) ψ) =
        circuitApply ds (gateListApply M.gates (circuitApply cs (gateListApply L.gates ψ)))
      rw [gateList_append]
      calc
        _ = circuitApply ds (circuitApply cs (gateListApply M.gates (gateListApply L.gates ψ))) := ih ds hd' _
        _ = _ := congrArg (circuitApply ds) (gateList_circuit_commute M.gates cs hM _).symm

theorem embedCircuit_disjoint {N n m q : ℕ} (a : LocalTerm N n) (b : LocalTerm N m)
    (hd : Disjoint (Set.range a.support) (Set.range b.support))
    (cs : LayeredCircuit n q) (ds : LayeredCircuit m q) :
    CircuitDisjoint (embedCircuit a cs) (embedCircuit b ds) := by
  intro L hL M hM g hg h hh
  obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hL
  obtain ⟨M,hM,rfl⟩ := List.mem_map.mp hM
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hg
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hh
  unfold GateDisjoint
  rw [Set.disjoint_left] at hd ⊢
  rintro t ⟨i,hi⟩ ⟨j,hj⟩
  exact hd ⟨g.support i,hi⟩ ⟨h.support j,hj⟩

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

/-- A complete binary tree of depth h, with actual shallow pure branch
circuits at its leaves and independent real selector probabilities at nodes. -/
inductive SelectorTree (n q d : ℕ) : ℕ → Type
  | leaf (ψ : QState n → ℝ) (hψ : DepthPrepared q d ψ) : SelectorTree n q d 0
  | branch {h : ℕ} (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1)
      (L R : SelectorTree n q d h) : SelectorTree n q d (h+1)

noncomputable def SelectorTree.density {n q d h : ℕ} :
    SelectorTree n q d h → Matrix (QState n) (QState n) ℝ
  | .leaf ψ _ => pureDensity ψ
  | .branch p _ _ L R => p • L.density + (1-p) • R.density

theorem selectorTree_density_valid {n q d h : ℕ} (T : SelectorTree n q d h) :
    RealDensity T.density := by
  induction T with
  | leaf ψ hψ => exact pureDensity_realDensity ψ (depth_prepared_norm ψ hψ)
  | branch p hp h1 L R ihL ihR =>
    exact realDensity_convex ihL ihR hp (sub_nonneg.mpr h1) (by ring)

theorem selector_sum_bits {R : Type*} [AddCommMonoid R] (h : ℕ)
    (f : QState (h+1) → R) :
    ∑ x, f x = ∑ b : Fin 2, ∑ z : QState h, f (Fin.cons b z) := by
  let e : QState (h+1) ≃ Fin 2 × QState h :=
    { toFun := fun x => (x 0,Fin.tail x)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := Fin.cons_self_tail
      right_inv := by rintro ⟨b,z⟩; simp }
  calc
    _ = ∑ p : Fin 2 × QState h, f (e.symm p) :=
      Fintype.sum_equiv e _ _ (fun x => by rw [e.symm_apply_apply])
    _ = _ := Fintype.sum_prod_type _

theorem selectorTree_of_weighted_bits {n q d : ℕ} (h : ℕ)
    (w : QState h → ℝ) (ψ : QState h → QState n → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1)
    (hp : ∀ z, DepthPrepared q d (ψ z)) :
    ∃ T : SelectorTree n q d h, T.density = ∑ z, w z • pureDensity (ψ z) := by
  classical
  induction h with
  | zero =>
    let z : QState 0 := default
    have hsingle : (∑ x, w x) = w z := by
      rw [Fintype.sum_unique]
      congr 1
      exact Subsingleton.elim _ _
    have hwz : w z=1 := hsingle.symm.trans hs
    refine ⟨.leaf (ψ z) (hp z),?_⟩
    change pureDensity (ψ z) = ∑ x, w x • pureDensity (ψ x)
    have hsingle' : (∑ x, w x • pureDensity (ψ x)) = w z • pureDensity (ψ z) := by
      rw [Fintype.sum_unique]
      exact congrArg (fun x => w x • pureDensity (ψ x)) (Subsingleton.elim _ _)
    rw [hsingle',hwz,one_smul]
  | succ h ih =>
    let wL : QState h → ℝ := fun z => w (Fin.cons 0 z)
    let wR : QState h → ℝ := fun z => w (Fin.cons 1 z)
    let ψL : QState h → QState n → ℝ := fun z => ψ (Fin.cons 0 z)
    let ψR : QState h → QState n → ℝ := fun z => ψ (Fin.cons 1 z)
    let p := ∑ z, wL z
    let r := ∑ z, wR z
    have hpr : p+r=1 := by
      rw [selector_sum_bits h,Fin.sum_univ_two] at hs
      exact hs
    have hp0 : 0 ≤ p := Finset.sum_nonneg (fun z _ => hw (Fin.cons 0 z))
    have hr0 : 0 ≤ r := Finset.sum_nonneg (fun z _ => hw (Fin.cons 1 z))
    have hp1 : p ≤ 1 := by linarith
    have hrEq : 1-p=r := by linarith
    let z0 : QState h := 0
    let δ : QState h → ℝ := fun z => if z=z0 then 1 else 0
    let normL : QState h → ℝ := if p=0 then δ else fun z => wL z / p
    let normR : QState h → ℝ := if r=0 then δ else fun z => wR z / r
    have hδ : ∑ z, δ z = 1 := by simp [δ]
    have hδ0 (z : QState h) : 0 ≤ δ z := by unfold δ; split <;> norm_num
    have hnL (z : QState h) : 0 ≤ normL z := by
      unfold normL
      split
      · exact hδ0 z
      · exact div_nonneg (hw (Fin.cons 0 z)) hp0
    have hnR (z : QState h) : 0 ≤ normR z := by
      unfold normR
      split
      · exact hδ0 z
      · exact div_nonneg (hw (Fin.cons 1 z)) hr0
    have htL : ∑ z, normL z = 1 := by
      by_cases hz : p=0
      · simp [normL,hz,hδ]
      · simp only [normL,hz,ite_false,← Finset.sum_div]
        change p/p=1
        exact div_self hz
    have htR : ∑ z, normR z = 1 := by
      by_cases hz : r=0
      · simp [normR,hz,hδ]
      · simp only [normR,hz,ite_false,← Finset.sum_div]
        change r/r=1
        exact div_self hz
    have hmL (z : QState h) : p * normL z = wL z := by
      by_cases hz : p=0
      · have hle : wL z ≤ p :=
          Finset.single_le_sum (fun i _ => hw (Fin.cons 0 i)) (Finset.mem_univ z)
        have hzero : wL z=0 := le_antisymm (hz ▸ hle) (hw (Fin.cons 0 z))
        simp [hz,hzero]
      · simp [normL,hz]; field_simp
    have hmR (z : QState h) : r * normR z = wR z := by
      by_cases hz : r=0
      · have hle : wR z ≤ r :=
          Finset.single_le_sum (fun i _ => hw (Fin.cons 1 i)) (Finset.mem_univ z)
        have hzero : wR z=0 := le_antisymm (hz ▸ hle) (hw (Fin.cons 1 z))
        simp [hz,hzero]
      · simp [normR,hz]; field_simp
    obtain ⟨L,hL⟩ := ih normL ψL hnL htL (fun z => hp (Fin.cons 0 z))
    obtain ⟨R,hR⟩ := ih normR ψR hnR htR (fun z => hp (Fin.cons 1 z))
    refine ⟨.branch p hp0 hp1 L R,?_⟩
    rw [SelectorTree.density,hL,hR,hrEq,Finset.smul_sum,Finset.smul_sum,
      selector_sum_bits h,Fin.sum_univ_two]
    simp_rw [smul_smul,hmL,hmR]
    rfl

/-- Resource recurrence for balanced binary selection with product ancillas.
Each stage uses three registers of the previous width and a fanout depth
parameter satisfying the exact doubling requirement. -/
def selectorWidth (n : ℕ) : ℕ → ℕ
  | 0 => n
  | h+1 => 3 * selectorWidth n h

theorem selectorWidth_eq (n h : ℕ) : selectorWidth n h = 3^h*n := by
  induction h with
  | zero => simp [selectorWidth]
  | succ h ih => rw [selectorWidth,ih,pow_succ]; ring

def selectorDepth (d r h : ℕ) : ℕ := d + h*(r+2) + h*(h-1)

theorem selectorWidth_succ (n h : ℕ) : selectorWidth n (h+1) = 3*selectorWidth n h := by
  rfl

theorem selectorWidth_doubling (n r h : ℕ) (hn : n ≤ 2^r) :
    selectorWidth n h ≤ 2^(r+2*h) := by
  rw [selectorWidth_eq]
  calc
    _ ≤ 4^h*2^r := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hn
    _ = _ := by rw [pow_add,pow_mul]; norm_num; ac_rfl

theorem selectorDepth_succ (d r h : ℕ) :
    selectorDepth d r (h+1) = selectorDepth d r h + (r+2*h+2) := by
  cases h with
  | zero => simp [selectorDepth]
  | succ h =>
    simp only [selectorDepth,Nat.succ_sub_one]
    ring

theorem selectorTree_of_ensemble {n q d : ℕ} (E : ShallowEnsemble n q d)
    (h : ℕ) (hb : E.count ≤ 2^h) :
    ∃ T : SelectorTree n q d h, T.density = E.density := by
  classical
  have hc : 0 < E.count := by
    by_contra hc
    have hz : E.count=0 := Nat.eq_zero_of_not_pos hc
    have H := E.total
    have : IsEmpty (Fin E.count) := by rw [hz]; infer_instance
    simp at H
  let j0 : Fin E.count := ⟨0,hc⟩
  have hC : E.count ≤ Fintype.card (QState h) := by simpa [QState] using hb
  let e : Fin E.count ↪ QState h := (Fin.castLEEmb hC).trans (Fintype.equivFin (QState h)).symm.toEmbedding
  let w : QState h → ℝ := fun z => if hz : z ∈ Set.range e then E.weights (Classical.choose hz) else 0
  let ψ : QState h → QState n → ℝ := fun z =>
    if hz : z ∈ Set.range e then E.state (Classical.choose hz) else E.state j0
  have hwe (i : Fin E.count) : w (e i) = E.weights i := by
    have hh : e i ∈ Set.range e := ⟨i,rfl⟩
    unfold w
    rw [dite_eq_left hh]
    exact congrArg E.weights (e.injective (Classical.choose_spec hh))
  have hψe (i : Fin E.count) : ψ (e i) = E.state i := by
    have hh : e i ∈ Set.range e := ⟨i,rfl⟩
    unfold ψ
    rw [dite_eq_left hh]
    exact congrArg E.state (e.injective (Classical.choose_spec hh))
  have hsum (f : QState h → ℝ) : ∑ z, w z * f z = ∑ i, E.weights i * f (e i) := by
    calc
      _ = ∑ z ∈ Finset.univ.map e, w z * f z := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro z _ hz
        have hn : z ∉ Set.range e := by
          rintro ⟨i,rfl⟩
          exact hz (Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩)
        unfold w
        rw [dite_eq_right hn,zero_mul]
      _ = _ := by rw [Finset.sum_map]; simp_rw [hwe]
  have hs : ∑ z, w z = 1 := by
    have h := hsum (fun _ => 1)
    simp only [mul_one] at h
    exact h.trans E.total
  have hw (z : QState h) : 0 ≤ w z := by
    unfold w
    split
    · exact E.nonneg _
    · exact le_rfl
  have hψ (z : QState h) : DepthPrepared q d (ψ z) := by
    unfold ψ
    split <;> exact E.shallow _
  obtain ⟨T,hT⟩ := selectorTree_of_weighted_bits h w ψ hw hs hψ
  refine ⟨T,hT.trans ?_⟩
  ext u v
  simp only [ShallowEnsemble.density,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,pureDensity]
  rw [hsum (fun z => ψ z u * ψ z v)]
  simp_rw [hψe]

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

/-- Matrix of a basis permutation, not a nonlinear or probabilistic gate. -/
noncomputable def selectorPermMatrix {ι : Type*} [Fintype ι]
    (e : Equiv.Perm ι) : Matrix ι ι ℝ := by
  classical
  exact fun u v => if u = e v then 1 else 0

theorem selectorPermMatrix_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) :
    (selectorPermMatrix e).transpose * selectorPermMatrix e = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  simp only [selectorPermMatrix, Matrix.transpose_apply]
  by_cases h : i = j
  · subst j
    simp
  · have hd : e i ≠ e j := fun hh => h (e.injective hh)
    rw [Matrix.one_apply_ne h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = e i
    · subst k
      simp [hd]
    · simp [hk]

theorem selectorPermMatrix_apply {ι : Type*} [Fintype ι]
    (e : Equiv.Perm ι) (ψ : ι → ℝ) (u : ι) :
    (selectorPermMatrix e).mulVec ψ u = ψ (e.symm u) := by
  classical
  unfold Matrix.mulVec dotProduct selectorPermMatrix
  have h (v : ι) : u = e v ↔ v = e.symm u := by
    constructor
    · intro h; rw [h]; simp
    · intro h; rw [h]; simp
  simp_rw [h,ite_mul,one_mul,zero_mul]
  simp

theorem bit_xor_twice (a b : Fin 2) : (a+b)+b = a := by
  fin_cases a <;> fin_cases b <;> decide

def cnotAction (x : QState 2) : QState 2 := ![x 0,x 1+x 0]

theorem cnotAction_involutive : Function.Involutive cnotAction := by
  intro x
  funext i
  fin_cases i
  · rfl
  · change (x 1+x 0)+x 0 = x 1
    exact bit_xor_twice _ _

def cnotPerm : Equiv.Perm (QState 2) :=
  cnotAction_involutive.toPerm

noncomputable def cnotGate : Matrix (QState 2) (QState 2) ℝ :=
  selectorPermMatrix cnotPerm

theorem cnotGate_orthogonal : cnotGate.transpose * cnotGate = 1 :=
  selectorPermMatrix_orthogonal cnotPerm

def fredkinAction (x : QState 3) : QState 3 :=
  if x 0 = 0 then x else ![x 0,x 2,x 1]

theorem fredkinAction_involutive : Function.Involutive fredkinAction := by
  intro x
  by_cases h : x 0 = 0
  · simp [fredkinAction,h]
  · funext i
    fin_cases i <;> simp [fredkinAction,h]

def fredkinPerm : Equiv.Perm (QState 3) :=
  fredkinAction_involutive.toPerm

noncomputable def fredkinGate : Matrix (QState 3) (QState 3) ℝ :=
  selectorPermMatrix fredkinPerm

theorem fredkinGate_orthogonal : fredkinGate.transpose * fredkinGate = 1 :=
  selectorPermMatrix_orthogonal fredkinPerm

/-- Fanout at round k, with disjoint source/target pairs j,j+2^k. -/
abbrev fanoutTarget {n : ℕ} (k : ℕ) (i : Fin n) : Prop :=
  2^k ≤ i.val ∧ i.val < 2^(k+1)

theorem fanout_pair_disjoint {n k : ℕ} {i j : Fin n}
    (hi : fanoutTarget k i) (hj : fanoutTarget k j) (hne : i ≠ j) :
    i.val - 2^k ≠ j.val - 2^k ∧
      i.val - 2^k ≠ j.val ∧ i.val ≠ j.val - 2^k := by
  unfold fanoutTarget at hi hj
  rw [pow_succ] at hi hj
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  omega

def fanoutSource {n : ℕ} (k : ℕ) (i : Fin n) : Fin n :=
  ⟨i.val - 2^k,lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

theorem fanoutSource_not_target {n k : ℕ} {i : Fin n}
    (hi : fanoutTarget k i) : ¬ fanoutTarget k (fanoutSource k i) := by
  unfold fanoutTarget fanoutSource at *
  rw [pow_succ] at hi
  simp only
  omega

def fanoutLayer {n : ℕ} (k : ℕ) (x : QState n) : QState n :=
  fun i => if fanoutTarget k i then x i + x (fanoutSource k i) else x i

theorem fanoutLayer_on_target {n k : ℕ} (x : QState n) (i : Fin n)
    (hi : fanoutTarget k i) :
    fanoutLayer k x i = x i + x (fanoutSource k i) := by
  simp [fanoutLayer,hi]

theorem fanoutLayer_outside_target {n k : ℕ} (x : QState n) (i : Fin n)
    (hi : ¬fanoutTarget k i) : fanoutLayer k x i = x i := by simp [fanoutLayer,hi]

theorem fanoutLayer_involutive {n : ℕ} (k : ℕ) :
    Function.Involutive (fanoutLayer (n:=n) k) := by
  intro x
  funext i
  by_cases hi : fanoutTarget k i
  · rw [fanoutLayer_on_target _ _ hi,fanoutLayer_on_target _ _ hi,
      fanoutLayer_outside_target _ _ (fanoutSource_not_target hi),bit_xor_twice]
  · rw [fanoutLayer_outside_target _ _ hi,fanoutLayer_outside_target _ _ hi]

def selectorPrefix {n : ℕ} (b : Fin 2) (k : ℕ) : QState n :=
  fun i => if i.val < 2^k then b else 0

theorem selectorPrefix_init {n : ℕ} (b : Fin 2) (i : Fin n) :
    selectorPrefix b 0 i = if i.val = 0 then b else 0 := by
  simp [selectorPrefix]

theorem fanoutLayer_prefix {n : ℕ} (k : ℕ) (b : Fin 2) :
    fanoutLayer k (selectorPrefix (n:=n) b k) = selectorPrefix b (k+1) := by
  funext i
  by_cases hi : fanoutTarget k i
  · have hbig : ¬i.val < 2^k := by exact Nat.not_lt.mpr hi.1
    have hsource : (fanoutSource k i).val < 2^k := by
      unfold fanoutTarget at hi
      rw [pow_succ] at hi
      change i.val - 2^k < 2^k
      omega
    simp [fanoutLayer,selectorPrefix,hi,hbig,hsource]
  · by_cases hs : i.val < 2^k
    · have hb : i.val < 2^(k+1) := by rw [pow_succ]; omega
      simp [fanoutLayer,selectorPrefix,hi,hs,hb]
    · have hb : ¬i.val < 2^(k+1) := fun hh => hi ⟨Nat.le_of_not_gt hs,hh⟩
      simp [fanoutLayer,selectorPrefix,hi,hs,hb]

def fanoutRounds {n : ℕ} (b : Fin 2) : ℕ → QState n
  | 0 => selectorPrefix b 0
  | k+1 => fanoutLayer k (fanoutRounds b k)

theorem fanoutRounds_prefix {n : ℕ} (b : Fin 2) (k : ℕ) :
    fanoutRounds (n:=n) b k = selectorPrefix b k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fanoutRounds,ih,fanoutLayer_prefix]

theorem fanoutRounds_constant {n : ℕ} (b : Fin 2) (k : ℕ) (hn : n ≤ 2^k) :
    fanoutRounds (n:=n) b k = fun _ => b := by
  rw [fanoutRounds_prefix]
  funext i
  simp [selectorPrefix,lt_of_lt_of_le i.isLt hn]

/-- All controlled swaps use disjoint triples: one selector and two
register entries at the respective common index. -/
def swapTriples {n : ℕ} (i : Fin n) : Fin 3 → Fin n × Fin 3 :=
  fun c => (i,c)

theorem swapTriples_injective {n : ℕ} (i : Fin n) :
    Function.Injective (swapTriples i) := fun _ _ h => congrArg Prod.snd h

theorem swapTriples_disjoint {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    Disjoint (Set.range (swapTriples i)) (Set.range (swapTriples j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
  exact h (congrArg Prod.fst hb).symm

def swapSelected {ι : Type*} (s : Fin 2) (u v : ι) : ι × ι :=
  if s = 0 then (u,v) else (v,u)

def controlledRegisterSwap {n : ℕ} (s u v : QState n) : QState n × QState n :=
  (fun i => (swapSelected (s i) (u i) (v i)).1,
   fun i => (swapSelected (s i) (u i) (v i)).2)

theorem controlledRegisterSwap_uniform {n : ℕ} (b : Fin 2) (u v : QState n) :
    controlledRegisterSwap (fun _ => b) u v = swapSelected b u v := by
  by_cases h : b = 0 <;> simp [controlledRegisterSwap,swapSelected,h]

theorem controlledRegisterSwap_fredkin {n : ℕ}
    (s u v : QState n) (i : Fin n) :
    fredkinAction ![s i,u i,v i] =
      ![s i,(controlledRegisterSwap s u v).1 i,(controlledRegisterSwap s u v).2 i] := by
  by_cases h : s i = 0
  · simp [fredkinAction,controlledRegisterSwap,swapSelected,h]
  · simp [fredkinAction,controlledRegisterSwap,swapSelected,h]

noncomputable def selectorAmplitude (p : ℝ) (s : Fin 2) : ℝ :=
  if s=0 then Real.sqrt p else Real.sqrt (1-p)

noncomputable def coherentSelectorInput {ι : Type*} (p : ℝ) (ψ φ : ι → ℝ)
    (s : Fin 2) (u v : ι) : ℝ :=
  selectorAmplitude p s * ψ u * φ v

noncomputable def coherentSelectorOutput {ι : Type*} (p : ℝ) (ψ φ : ι → ℝ)
    (s : Fin 2) (u v : ι) : ℝ :=
  coherentSelectorInput p ψ φ s (swapSelected s u v).1 (swapSelected s u v).2

noncomputable def coherentSelectorMarginal {ι : Type*} [Fintype ι]
    (p : ℝ) (ψ φ : ι → ℝ) : Matrix ι ι ℝ :=
  fun u u' => ∑ s : Fin 2, ∑ v,
    coherentSelectorOutput p ψ φ s u v * coherentSelectorOutput p ψ φ s u' v

theorem coherentSelectorMarginal_eq {ι : Type*} [Fintype ι]
    (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) (ψ φ : ι → ℝ)
    (hψ : normSq ψ = 1) (hφ : normSq φ = 1) :
    coherentSelectorMarginal p ψ φ = p • pureDensity ψ + (1-p) • pureDensity φ := by
  classical
  ext u w
  unfold coherentSelectorMarginal
  rw [Fin.sum_univ_two]
  simp [coherentSelectorOutput,coherentSelectorInput,selectorAmplitude,swapSelected,
    pureDensity]
  have ha : Real.sqrt p * Real.sqrt p = p := by rw [← pow_two,Real.sq_sqrt hp]
  have hb : Real.sqrt (1-p) * Real.sqrt (1-p) = 1-p := by
    rw [← pow_two,Real.sq_sqrt (sub_nonneg.mpr h1)]
  have hA (j : ι) :
      Real.sqrt p * ψ u * φ j * (Real.sqrt p * ψ w * φ j) =
        (Real.sqrt p * Real.sqrt p * (ψ u * ψ w)) * (φ j)^2 := by ring
  have hB (j : ι) :
      Real.sqrt (1-p) * ψ j * φ u * (Real.sqrt (1-p) * ψ j * φ w) =
        (Real.sqrt (1-p) * Real.sqrt (1-p) * (φ u * φ w)) * (ψ j)^2 := by ring
  simp_rw [hA,hB,ha,hb,← Finset.mul_sum]
  change p*(ψ u*ψ w)*normSq φ + (1-p)*(φ u*φ w)*normSq ψ = _
  rw [hφ,hψ]
  ring


def selectorBitEquiv : QState 1 ≃ Fin 2 where
  toFun x := x 0
  invFun b := fun _ => b
  left_inv x := by funext i; fin_cases i; rfl
  right_inv _ := rfl

noncomputable def selectorRotation (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt p,-Real.sqrt (1-p);Real.sqrt (1-p),Real.sqrt p]

theorem selectorRotation_orthogonal (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) :
    (selectorRotation p).transpose * selectorRotation p = 1 := by
  have hA := Real.sq_sqrt hp
  have hB := Real.sq_sqrt (sub_nonneg.mpr h1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [selectorRotation,Matrix.mul_apply,Fin.sum_univ_two] <;>
    nlinarith

noncomputable def selectorPrepGate (p : ℝ) : Matrix (QState 1) (QState 1) ℝ :=
  fun u v => selectorRotation p (selectorBitEquiv u) (selectorBitEquiv v)

theorem selectorPrepGate_orthogonal (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) :
    (selectorPrepGate p).transpose * selectorPrepGate p = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply,selectorPrepGate]
  calc
    _ = ∑ k : Fin 2, selectorRotation p k (selectorBitEquiv i) *
      selectorRotation p k (selectorBitEquiv j) := by
      apply Fintype.sum_equiv selectorBitEquiv
      intro x; rfl
    _ = ((selectorRotation p).transpose * selectorRotation p)
      (selectorBitEquiv i) (selectorBitEquiv j) := rfl
    _ = _ := by
      rw [selectorRotation_orthogonal p hp h1]
      simp [Matrix.one_apply]

noncomputable def selectorZeroState : QState 1 → ℝ :=
  fun u => if u = (fun _ => 0) then 1 else 0

theorem selectorPrepGate_apply (p : ℝ) (u : QState 1) :
    (selectorPrepGate p).mulVec selectorZeroState u = selectorAmplitude p (u 0) := by
  classical
  simp [Matrix.mulVec,dotProduct,selectorZeroState,selectorPrepGate]
  change selectorRotation p (u 0) 0 = selectorAmplitude p (u 0)
  generalize h : u 0 = b
  fin_cases b <;> simp [selectorRotation,selectorAmplitude]

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

/-- Three physical sites per index: selector, first register, second register. -/
def mixSite {n : ℕ} (i : Fin n) (j : Fin 3) : Fin (3*n) :=
  ⟨3*i.val+j.val,by omega⟩

theorem mixSite_injective_pair {n : ℕ} {i j : Fin n} {a b : Fin 3}
    (h : mixSite i a = mixSite j b) : i=j ∧ a=b := by
  have hv := congrArg Fin.val h
  change 3*i.val+a.val = 3*j.val+b.val at hv
  constructor <;> apply Fin.ext <;> omega

def mixSwapSupport {n : ℕ} (i : Fin n) : Fin 3 ↪ Fin (3*n) :=
  ⟨mixSite i,fun _ _ eq => (mixSite_injective_pair eq).2⟩

theorem mixSwapSupport_disjoint {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    Disjoint (Set.range (mixSwapSupport i)) (Set.range (mixSwapSupport j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
  exact h (mixSite_injective_pair hb).1.symm

noncomputable def mixSwapGate {n : ℕ} (i : Fin n) : LocalOrthGate (3*n) where
  arity := 3
  support := mixSwapSupport i
  gate := fredkinGate
  orthogonal := fredkinGate_orthogonal

noncomputable def mixSwapLayer (n : ℕ) : ParallelLayer (3*n) 3 where
  gates := List.ofFn (mixSwapGate (n:=n))
  arityBound := by
    intro g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    simp [mixSwapGate]
  disjoint := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact mixSwapSupport_disjoint (ne_of_lt hij)

def mixFanoutIndex (n k : ℕ) (i : Fin (min (2^k) (n-2^k))) : Fin n :=
  ⟨i.val+2^k,by
    have hi := i.isLt
    have hh := lt_of_lt_of_le hi (min_le_right _ _)
    omega⟩

theorem mixFanoutIndex_target (n k : ℕ) (i : Fin (min (2^k) (n-2^k))) :
    fanoutTarget k (mixFanoutIndex n k i) := by
  have hi := lt_of_lt_of_le i.isLt (min_le_left _ _)
  unfold fanoutTarget mixFanoutIndex
  rw [pow_succ]
  simp only
  omega

theorem mixFanoutIndex_injective (n k : ℕ) : Function.Injective (mixFanoutIndex n k) := by
  intro i j h
  have hv := congrArg Fin.val h
  change i.val+2^k = j.val+2^k at hv
  apply Fin.ext
  omega

def mixFanoutSupport {n : ℕ} (k : ℕ) (i : Fin n) (hi : fanoutTarget k i) :
    Fin 2 ↪ Fin (3*n) where
  toFun j := if j=0 then mixSite (fanoutSource k i) 0 else mixSite i 0
  inj' := by
    intro a b hab
    have hn : fanoutSource k i ≠ i := by
      intro h
      exact fanoutSource_not_target hi (h.symm ▸ hi)
    fin_cases a <;> fin_cases b
    · rfl
    · simp at hab
      exact False.elim (hn (mixSite_injective_pair hab).1)
    · simp at hab
      exact False.elim (hn (mixSite_injective_pair hab).1.symm)
    · rfl

theorem mixFanoutSupport_disjoint {n k : ℕ} {i j : Fin n}
    (hi : fanoutTarget k i) (hj : fanoutTarget k j) (h : i ≠ j) :
    Disjoint (Set.range (mixFanoutSupport k i hi)) (Set.range (mixFanoutSupport k j hj)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
  obtain ⟨hss,hst,hts⟩ := fanout_pair_disjoint hi hj h
  fin_cases a <;> fin_cases b
  · change mixSite (fanoutSource k j) 0 = mixSite (fanoutSource k i) 0 at hb
    exact hss (congrArg Fin.val (mixSite_injective_pair hb).1.symm)
  · change mixSite j 0 = mixSite (fanoutSource k i) 0 at hb
    exact hst (congrArg Fin.val (mixSite_injective_pair hb).1.symm)
  · change mixSite (fanoutSource k j) 0 = mixSite i 0 at hb
    exact hts (congrArg Fin.val (mixSite_injective_pair hb).1.symm)
  · change mixSite j 0 = mixSite i 0 at hb
    exact h (mixSite_injective_pair hb).1.symm

noncomputable def mixFanoutGate (n k : ℕ) (i : Fin (min (2^k) (n-2^k))) :
    LocalOrthGate (3*n) where
  arity := 2
  support := mixFanoutSupport k (mixFanoutIndex n k i) (mixFanoutIndex_target n k i)
  gate := cnotGate
  orthogonal := cnotGate_orthogonal

noncomputable def mixFanoutLayer (n k : ℕ) : ParallelLayer (3*n) 3 where
  gates := List.ofFn (mixFanoutGate n k)
  arityBound := by
    intro g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    simp [mixFanoutGate]
  disjoint := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact mixFanoutSupport_disjoint (mixFanoutIndex_target n k i)
      (mixFanoutIndex_target n k j) (fun h => (ne_of_lt hij) (mixFanoutIndex_injective n k h))

noncomputable def mixPrepGate (n : ℕ) (hn : 0 < n) (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) :
    LocalOrthGate (3*n) where
  arity := 1
  support := ⟨fun _ => mixSite ⟨0,hn⟩ 0,fun a b _ => Subsingleton.elim a b⟩
  gate := selectorPrepGate p
  orthogonal := selectorPrepGate_orthogonal p hp h1

noncomputable def selectorPhysicalCircuit (n r : ℕ) (hn : 0 < n)
    (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) : LayeredCircuit (3*n) 3 :=
  [singletonLayer (mixPrepGate n hn p hp h1) (by change 1 ≤ 3; decide)] ++
    List.ofFn (fun k : Fin r => mixFanoutLayer n k.val) ++ [mixSwapLayer n]

theorem selectorPhysicalCircuit_depth (n r : ℕ) (hn : 0 < n)
    (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) :
    (selectorPhysicalCircuit n r hn p hp h1).length = r+2 := by
  simp [selectorPhysicalCircuit]

/-- A physical local permutation acts by its inverse basis permutation
on amplitudes, with all outside tensor factors unchanged. -/
theorem localSelectorPermutation_apply {n k : ℕ} (a : LocalTerm n k)
    (e : Equiv.Perm (QState k)) (ψ : QState n → ℝ)
    (x : QState n) :
    localGateApply a (selectorPermMatrix e) ψ x =
      ψ (join a (stateEquiv a x).1 (e.symm (stateEquiv a x).2)) := by
  have hh := localGateApply_join a (selectorPermMatrix e) ψ
    (stateEquiv a x).1 (stateEquiv a x).2
  rw [show join a (stateEquiv a x).1 (stateEquiv a x).2 = x from
    (stateEquiv a).symm_apply_apply x] at hh
  rw [hh]
  exact selectorPermMatrix_apply e (fun v => ψ (join a (stateEquiv a x).1 v)) _

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

def mixIndex {n : ℕ} (j : Fin (3*n)) : Fin n :=
  ⟨j.val / 3,by omega⟩

def mixKind {n : ℕ} (j : Fin (3*n)) : Fin 3 :=
  ⟨j.val % 3,by omega⟩

theorem mixSite_index_kind {n : ℕ} (j : Fin (3*n)) :
    mixSite (mixIndex j) (mixKind j) = j := by
  apply Fin.ext
  unfold mixSite mixIndex mixKind
  simp only
  omega

theorem mixIndex_site {n : ℕ} (i : Fin n) (c : Fin 3) : mixIndex (mixSite i c) = i :=
  (mixSite_injective_pair (mixSite_index_kind (mixSite i c))).1

theorem mixKind_site {n : ℕ} (i : Fin n) (c : Fin 3) : mixKind (mixSite i c) = c :=
  (mixSite_injective_pair (mixSite_index_kind (mixSite i c))).2

def mixBasis {n : ℕ} (s u v : QState n) : QState (3*n) :=
  fun j => (![s (mixIndex j),u (mixIndex j),v (mixIndex j)] : QState 3) (mixKind j)

theorem mixBasis_site {n : ℕ} (s u v : QState n) (i : Fin n) (c : Fin 3) :
    mixBasis s u v (mixSite i c) = (![s i,u i,v i] : QState 3) c := by
  simp [mixBasis,mixIndex_site,mixKind_site]

theorem mixBasis_decompose {n : ℕ} (x : QState (3*n)) :
    mixBasis (fun i => x (mixSite i 0)) (fun i => x (mixSite i 1))
      (fun i => x (mixSite i 2)) = x := by
  funext j
  rw [← mixSite_index_kind j]
  rw [mixBasis_site]
  generalize hc : mixKind j = c
  fin_cases c <;> rfl

/-- Basis map of a local Fredkin at one index, with all other triples fixed. -/
def mixSwapAt {n : ℕ} (i : Fin n) (s u v : QState n) : QState (3*n) :=
  mixBasis s
    (fun j => if j=i then (swapSelected (s j) (u j) (v j)).1 else u j)
    (fun j => if j=i then (swapSelected (s j) (u j) (v j)).2 else v j)

theorem mixSwapGate_apply {n : ℕ} (i : Fin n) (s u v : QState n)
    (ψ : QState (3*n) → ℝ) :
    (mixSwapGate i).apply ψ (mixBasis s u v) = ψ (mixSwapAt i s u v) := by
  let a : LocalTerm (3*n) 3 := supportTerm (mixSwapSupport i)
  rw [LocalOrthGate.apply]
  change localGateApply a (selectorPermMatrix fredkinPerm) ψ (mixBasis s u v) = _
  rw [localSelectorPermutation_apply]
  apply congrArg ψ
  funext j
  rw [← mixSite_index_kind j]
  generalize hj : mixIndex j = l
  generalize hc : mixKind j = c
  by_cases h : l = i
  · rw [h]
    have hs : a.support c = mixSite i c := rfl
    rw [← hs,join_local,hs]
    have hr : (stateEquiv a (mixBasis s u v)).2 = ![s i,u i,v i] := by
      funext z
      rw [stateEquiv_apply]
      change mixBasis s u v (mixSite i z) = _
      rw [mixBasis_site]
    rw [hr]
    change fredkinAction ![s i,u i,v i] c = _
    rw [controlledRegisterSwap_fredkin]
    simp [mixSwapAt,mixBasis_site,controlledRegisterSwap]
  · have hx : mixSite l c ∉ Set.range a.support := by
      rintro ⟨b,hb⟩
      change mixSite i b = mixSite l c at hb
      exact h (mixSite_injective_pair hb).1.symm
    have hh := join_outside a
      (stateEquiv a (mixBasis s u v)).1
      (fredkinPerm.symm (stateEquiv a (mixBasis s u v)).2) ⟨mixSite l c,hx⟩
    rw [hh]
    simp [stateEquiv_apply,mixSwapAt,mixBasis_site,h]

/-- Arbitrary subset of Fredkin triples, used to replay one parallel layer
as an ordinary list of local-unitary applications. -/
def swapSubset {n : ℕ} (xs : List (Fin n)) (s u v : QState n) :
    QState n × QState n :=
  (fun i => if i ∈ xs then (swapSelected (s i) (u i) (v i)).1 else u i,
   fun i => if i ∈ xs then (swapSelected (s i) (u i) (v i)).2 else v i)

theorem mixSwapList_apply {n : ℕ} (xs : List (Fin n)) (hn : xs.Nodup)
    (ψ : QState (3*n) → ℝ) (s u v : QState n) :
    gateListApply (xs.map mixSwapGate) ψ (mixBasis s u v) =
      ψ (mixBasis s (swapSubset xs s u v).1 (swapSubset xs s u v).2) := by
  induction xs generalizing ψ with
  | nil => rfl
  | cons a as ih =>
    have hh := List.nodup_cons.mp hn
    change gateListApply (as.map mixSwapGate) ((mixSwapGate a).apply ψ) _ = _
    rw [ih hh.2,mixSwapGate_apply]
    apply congrArg ψ
    unfold mixSwapAt
    congr 1 <;> funext i <;> by_cases hi : i=a
    all_goals
      first
      | subst i; simp [swapSubset,hh.1]
      | simp [swapSubset,hi]

theorem mixSwapLayer_apply {n : ℕ} (ψ : QState (3*n) → ℝ) (s u v : QState n) :
    gateListApply (mixSwapLayer n).gates ψ (mixBasis s u v) =
      ψ (mixBasis s (controlledRegisterSwap s u v).1 (controlledRegisterSwap s u v).2) := by
  change gateListApply (List.ofFn mixSwapGate) ψ _ = _
  have hmap : (List.ofFn (id : Fin n → Fin n)).map mixSwapGate = List.ofFn mixSwapGate := by
    simp [List.map_ofFn]
  rw [← hmap]
  rw [mixSwapList_apply _ (List.nodup_ofFn.mpr Function.injective_id)]
  simp [swapSubset,controlledRegisterSwap,List.mem_ofFn]

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

def fanoutAt {n : ℕ} (k : ℕ) (i : Fin n) (s : QState n) : QState n :=
  fun j => if j=i then s j+s (fanoutSource k j) else s j

theorem mixFanoutGate_apply {n k : ℕ} (i : Fin (min (2^k) (n-2^k))) (s u v : QState n)
    (ψ : QState (3*n) → ℝ) :
    (mixFanoutGate n k i).apply ψ (mixBasis s u v) =
      ψ (mixBasis (fanoutAt k (mixFanoutIndex n k i) s) u v) := by
  let t := mixFanoutIndex n k i
  have ht := mixFanoutIndex_target n k i
  have hn : fanoutSource k t ≠ t := by
    intro h
    exact fanoutSource_not_target ht (h.symm ▸ ht)
  let a : LocalTerm (3*n) 2 := supportTerm (mixFanoutSupport k t ht)
  rw [LocalOrthGate.apply]
  change localGateApply a (selectorPermMatrix cnotPerm) ψ (mixBasis s u v) = _
  rw [localSelectorPermutation_apply]
  apply congrArg ψ
  have hr : (stateEquiv a (mixBasis s u v)).2 = ![s (fanoutSource k t),s t] := by
    funext z
    rw [stateEquiv_apply]
    fin_cases z
    · change mixBasis s u v (mixSite (fanoutSource k t) 0) = _
      simp [mixBasis_site]
    · change mixBasis s u v (mixSite t 0) = _
      simp [mixBasis_site]
  funext j
  by_cases hj : j ∈ Set.range a.support
  · obtain ⟨z,rfl⟩ := hj
    rw [join_local,hr]
    change cnotAction ![s (fanoutSource k t),s t] z = _
    fin_cases z
    · change s (fanoutSource k t) =
        mixBasis (fanoutAt k t s) u v (mixSite (fanoutSource k t) 0)
      simp [mixBasis_site,fanoutAt,hn]
    · change s t+s (fanoutSource k t) = mixBasis (fanoutAt k t s) u v (mixSite t 0)
      simp [mixBasis_site,fanoutAt]
  · have hh := join_outside a (stateEquiv a (mixBasis s u v)).1
      (cnotPerm.symm (stateEquiv a (mixBasis s u v)).2) ⟨j,hj⟩
    rw [hh]
    simp only [stateEquiv_apply]
    rw [← mixSite_index_kind j]
    rw [mixBasis_site,mixBasis_site]
    generalize he : mixKind j = c
    fin_cases c
    · change s (mixIndex j) = fanoutAt k t s (mixIndex j)
      have hn' : mixIndex j ≠ t := by
        intro h
        apply hj
        refine ⟨1,?_⟩
        change mixSite t 0 = j
        rw [← mixSite_index_kind j,h,he]
        rfl
      simp [fanoutAt,hn']
    · rfl
    · rfl

def fanoutSubset {n k : ℕ} (xs : List (Fin (min (2^k) (n-2^k)))) (s : QState n) :
    QState n :=
  fun i => if i ∈ xs.map (mixFanoutIndex n k) then s i+s (fanoutSource k i) else s i

theorem fanoutSubset_nonTarget {n k : ℕ}
    (xs : List (Fin (min (2^k) (n-2^k)))) (s : QState n) (i : Fin n)
    (hi : ¬fanoutTarget k i) : fanoutSubset xs s i = s i := by
  have hn : i ∉ xs.map (mixFanoutIndex n k) := by
    intro hm
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
    exact hi (mixFanoutIndex_target n k x)
  simp [fanoutSubset,hn]

theorem mixFanoutList_apply {n k : ℕ} (xs : List (Fin (min (2^k) (n-2^k))))
    (hn : xs.Nodup) (ψ : QState (3*n) → ℝ) (s u v : QState n) :
    gateListApply (xs.map (mixFanoutGate n k)) ψ (mixBasis s u v) =
      ψ (mixBasis (fanoutSubset xs s) u v) := by
  induction xs generalizing ψ with
  | nil =>
    change ψ (mixBasis s u v) = _
    apply congrArg ψ
    congr 1
  | cons a as ih =>
    have hh := List.nodup_cons.mp hn
    change gateListApply (as.map (mixFanoutGate n k)) ((mixFanoutGate n k a).apply ψ) _ = _
    rw [ih hh.2,mixFanoutGate_apply]
    apply congrArg ψ
    congr 1
    funext j
    by_cases hj : j = mixFanoutIndex n k a
    · subst j
      have hnot : mixFanoutIndex n k a ∉ as.map (mixFanoutIndex n k) := by
        intro h
        obtain ⟨w,hw,he⟩ := List.mem_map.mp h
        exact hh.1 (mixFanoutIndex_injective n k he ▸ hw)
      have hsrc := fanoutSubset_nonTarget as s _ (fanoutSource_not_target (mixFanoutIndex_target n k a))
      unfold fanoutSubset at hsrc
      simp only [fanoutAt,ite_true,fanoutSubset,List.map_cons,List.mem_cons,true_or,hnot,ite_false]
      rw [hsrc]
    · simp [fanoutAt,fanoutSubset,hj]

theorem mixFanoutIndex_cover {n k : ℕ} (i : Fin n) :
    fanoutTarget k i ↔ ∃ j : Fin (min (2^k) (n-2^k)), mixFanoutIndex n k j = i := by
  constructor
  · intro h
    have hi := i.isLt
    have hl := h.1
    have hu := h.2
    rw [pow_succ] at hu
    have hj : i.val-2^k < min (2^k) (n-2^k) := by omega
    refine ⟨⟨i.val-2^k,hj⟩,Fin.ext ?_⟩
    change i.val-2^k+2^k = i.val
    omega
  · rintro ⟨j,rfl⟩
    exact mixFanoutIndex_target n k j

theorem mixFanoutLayer_apply {n k : ℕ} (ψ : QState (3*n) → ℝ) (s u v : QState n) :
    gateListApply (mixFanoutLayer n k).gates ψ (mixBasis s u v) =
      ψ (mixBasis (fanoutLayer k s) u v) := by
  change gateListApply (List.ofFn (mixFanoutGate n k)) ψ _ = _
  have hmap : (List.ofFn (id : Fin (min (2^k) (n-2^k)) → _)).map (mixFanoutGate n k) =
      List.ofFn (mixFanoutGate n k) := by simp [List.map_ofFn]
  rw [← hmap,mixFanoutList_apply _ (List.nodup_ofFn.mpr Function.injective_id)]
  apply congrArg ψ
  congr 1
  funext i
  have he : i ∈ (List.ofFn (id : Fin (min (2^k) (n-2^k)) → _)).map (mixFanoutIndex n k) ↔
      fanoutTarget k i := by
    simp [List.mem_ofFn,mixFanoutIndex_cover]
  simp only [fanoutSubset,fanoutLayer,he]

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

def fanoutBack {n : ℕ} : ℕ → QState n → QState n
  | 0,s => s
  | r+1,s => fanoutBack r (fanoutLayer r s)

theorem fanoutBack_injective {n : ℕ} (r : ℕ) : Function.Injective (fanoutBack (n:=n) r) := by
  induction r with
  | zero => exact Function.injective_id
  | succ r ih =>
    intro a b h
    exact (fanoutLayer_involutive r).injective (ih h)

theorem fanoutBack_rounds {n : ℕ} (r : ℕ) (b : Fin 2) :
    fanoutBack r (fanoutRounds (n:=n) b r) = selectorPrefix b 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change fanoutBack r (fanoutLayer r (fanoutLayer r (fanoutRounds b r))) = _
    rw [fanoutLayer_involutive r (fanoutRounds b r)]
    exact ih

theorem fanoutBack_uniform {n r : ℕ} (hn : n ≤ 2^r) (b : Fin 2) :
    fanoutBack r (fun _ : Fin n => b) = selectorPrefix b 0 := by
  rw [← fanoutRounds_constant b r hn,fanoutBack_rounds]

theorem fanoutBack_sparse_iff {n r : ℕ} (hn : n ≤ 2^r) (s : QState n) (b : Fin 2) :
    fanoutBack r s = selectorPrefix b 0 ↔ s = fun _ => b := by
  rw [← fanoutBack_uniform hn b]
  exact (fanoutBack_injective r).eq_iff

theorem mixFanoutCircuit_apply {n : ℕ} (r : ℕ) (ψ : QState (3*n) → ℝ)
    (s u v : QState n) :
    circuitApply (List.ofFn (fun k : Fin r => mixFanoutLayer n k.val)) ψ (mixBasis s u v) =
      ψ (mixBasis (fanoutBack r s) u v) := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    rw [List.ofFn_succ_last]
    change circuitApply
      (List.ofFn (fun k : Fin r => mixFanoutLayer n k.val) ++ [mixFanoutLayer n r])
      ψ (mixBasis s u v) = _
    rw [circuit_append]
    change gateListApply (mixFanoutLayer n r).gates
      (circuitApply (List.ofFn (fun k : Fin r => mixFanoutLayer n k.val)) ψ)
      (mixBasis s u v) = _
    rw [mixFanoutLayer_apply,ih]
    rfl

noncomputable def mixZeroInput {n : ℕ} (ψ φ : QState n → ℝ) :
    QState (3*n) → ℝ :=
  fun x => (if (fun i => x (mixSite i 0)) = (fun _ => 0) then 1 else 0) *
    ψ (fun i => x (mixSite i 1)) * φ (fun i => x (mixSite i 2))

theorem mixZeroInput_basis {n : ℕ} (ψ φ : QState n → ℝ) (s u v : QState n) :
    mixZeroInput ψ φ (mixBasis s u v) = (if s = (fun _ => 0) then 1 else 0) * ψ u * φ v := by
  classical
  have hs : (fun i => mixBasis s u v (mixSite i 0)) = s := by funext i; rw [mixBasis_site]; rfl
  have hu : (fun i => mixBasis s u v (mixSite i 1)) = u := by funext i; rw [mixBasis_site]; rfl
  have hv : (fun i => mixBasis s u v (mixSite i 2)) = v := by funext i; rw [mixBasis_site]; rfl
  simp [mixZeroInput,hs,hu,hv]

abbrev sparseSelectorOK {n : ℕ} (s : QState n) (hn : 0 < n) : Prop :=
  s = selectorPrefix (s ⟨0,hn⟩) 0

theorem selectorPrefix_zero_eval {n : ℕ} (hn : 0<n) (b : Fin 2) :
    selectorPrefix (n:=n) b 0 ⟨0,hn⟩ = b := by simp [selectorPrefix]

theorem sparseSelectorOK_iff {n : ℕ} (s : QState n) (hn : 0 < n) :
    sparseSelectorOK s hn ↔ ∀ i : Fin n, i ≠ ⟨0,hn⟩ → s i = 0 := by
  constructor
  · intro h i hi
    have he : i.val ≠ 0 := fun e => hi (Fin.ext e)
    have hf := congrFun h i
    simpa [selectorPrefix_init,he] using hf
  · intro h
    funext i
    by_cases hi : i=⟨0,hn⟩
    · subst i; simp [selectorPrefix]
    · have he : i.val ≠ 0 := fun e => hi (Fin.ext e)
      simp [selectorPrefix_init,he,h i hi]

theorem mixPrepGate_patch {n : ℕ} (hn : 0 < n) (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1)
    (s u v : QState n) (b : QState 1) :
    join (mixPrepGate n hn p hp h1).term
      (stateEquiv (mixPrepGate n hn p hp h1).term (mixBasis s u v)).1 b =
      mixBasis (Function.update s ⟨0,hn⟩ (b 0)) u v := by
  let a : LocalTerm (3*n) 1 := supportTerm ((mixPrepGate n hn p hp h1).support)
  change join a (stateEquiv a (mixBasis s u v)).1 b = _
  funext j
  by_cases hj : j ∈ Set.range a.support
  · obtain ⟨z,rfl⟩ := hj
    rw [join_local]
    have hz : z = 0 := Subsingleton.elim _ _
    subst z
    change b 0 = mixBasis (Function.update s ⟨0,hn⟩ (b 0)) u v (mixSite ⟨0,hn⟩ 0)
    simp [mixBasis_site]
  · have hh := join_outside a (stateEquiv a (mixBasis s u v)).1 b ⟨j,hj⟩
    rw [hh]
    simp only [stateEquiv_apply]
    rw [← mixSite_index_kind j,mixBasis_site,mixBasis_site]
    generalize he : mixKind j = c
    fin_cases c
    · have ht : mixIndex j ≠ ⟨0,hn⟩ := by
        intro h
        apply hj
        refine ⟨0,?_⟩
        change mixSite ⟨0,hn⟩ 0 = j
        rw [← mixSite_index_kind j,h,he]
        rfl
      simp [Function.update_of_ne ht]
    · rfl
    · rfl

theorem mixPrepGate_apply {n : ℕ} (hn : 0 < n) (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1)
    (ψ φ : QState n → ℝ) (s u v : QState n) :
    (mixPrepGate n hn p hp h1).apply (mixZeroInput ψ φ) (mixBasis s u v) =
      if sparseSelectorOK s hn then selectorAmplitude p (s ⟨0,hn⟩)*ψ u*φ v else 0 := by
  classical
  let a : LocalTerm (3*n) 1 := supportTerm ((mixPrepGate n hn p hp h1).support)
  change localGateApply a (selectorPrepGate p) (mixZeroInput ψ φ) (mixBasis s u v) = _
  have hh := localGateApply_join a (selectorPrepGate p) (mixZeroInput ψ φ)
    (stateEquiv a (mixBasis s u v)).1 (stateEquiv a (mixBasis s u v)).2
  rw [show join a (stateEquiv a (mixBasis s u v)).1 (stateEquiv a (mixBasis s u v)).2 =
    mixBasis s u v by simp [join]] at hh
  rw [hh]
  have hr : (stateEquiv a (mixBasis s u v)).2 = fun _ => s ⟨0,hn⟩ := by
    funext j
    rw [stateEquiv_apply]
    change mixBasis s u v (mixSite ⟨0,hn⟩ 0) = _
    simp [mixBasis_site]
  rw [hr]
  have hpatch (b : QState 1) :
      join a (stateEquiv a (mixBasis s u v)).1 b =
        mixBasis (Function.update s ⟨0,hn⟩ (b 0)) u v := mixPrepGate_patch hn p hp h1 s u v b
  simp_rw [hpatch,mixZeroInput_basis]
  have hz (b : QState 1) : Function.update s ⟨0,hn⟩ (b 0) = (fun _ => 0) ↔
      sparseSelectorOK s hn ∧ b = (fun _ => 0) := by
    constructor
    · intro h
      constructor
      · apply (sparseSelectorOK_iff s hn).2
        intro i hi
        have he := congrFun h i
        simpa [Function.update_of_ne hi] using he
      · funext j
        have he := congrFun h (⟨0,hn⟩ : Fin n)
        rw [Function.update_self] at he
        have hj : j=0 := Subsingleton.elim _ _
        simpa [hj] using he
    · rintro ⟨hs,hb⟩
      funext i
      by_cases hi : i=⟨0,hn⟩
      · subst i; simp [hb]
      · simp [Function.update_of_ne hi,(sparseSelectorOK_iff s hn).1 hs i hi]
  simp_rw [hz]
  by_cases hs : sparseSelectorOK s hn
  · rw [ite_eq_left hs]
    have hand (b : QState 1) : (sparseSelectorOK s hn ∧ b = (fun _ => 0)) ↔
        b = (fun _ => 0) := and_iff_right hs
    simp_rw [hand]
    have hmul (b : QState 1) :
        selectorPrepGate p (fun _ => s ⟨0,hn⟩) b *
          ((if b=(fun _=>0) then (1:ℝ) else 0)*ψ u*φ v) =
        (selectorPrepGate p (fun _=>s ⟨0,hn⟩) b * selectorZeroState b) *ψ u*φ v := by
      unfold selectorZeroState
      ring
    simp_rw [hmul,← Finset.sum_mul]
    change (selectorPrepGate p).mulVec selectorZeroState (fun _ => s ⟨0,hn⟩) * ψ u*φ v = _
    rw [selectorPrepGate_apply]
  · rw [ite_eq_right hs]
    have hand (b : QState 1) : ¬ (sparseSelectorOK s hn ∧ b = (fun _ => 0)) :=
      fun h => hs h.1
    simp only [hand,ite_false,zero_mul,mul_zero,Finset.sum_const_zero]

theorem selectorPhysicalCircuit_basis {n r : ℕ} (hn : 0 < n) (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1)
    (ψ φ : QState n → ℝ) (s u v : QState n) :
    circuitApply (selectorPhysicalCircuit n r hn p hp h1) (mixZeroInput ψ φ) (mixBasis s u v) =
      if sparseSelectorOK (fanoutBack r s) hn then
        selectorAmplitude p (fanoutBack r s ⟨0,hn⟩) *
          ψ (controlledRegisterSwap s u v).1 * φ (controlledRegisterSwap s u v).2
      else 0 := by
  unfold selectorPhysicalCircuit
  rw [circuit_append,circuit_append]
  change gateListApply (mixSwapLayer n).gates
    (circuitApply (List.ofFn (fun k : Fin r => mixFanoutLayer n k.val))
      ((mixPrepGate n hn p hp h1).apply (mixZeroInput ψ φ))) (mixBasis s u v) = _
  rw [mixSwapLayer_apply,mixFanoutCircuit_apply,mixPrepGate_apply]

theorem selectorPhysicalCircuit_uniform {n r : ℕ} (hn : 0 < n) (hr : n ≤ 2^r)
    (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) (ψ φ : QState n → ℝ)
    (b : Fin 2) (u v : QState n) :
    circuitApply (selectorPhysicalCircuit n r hn p hp h1) (mixZeroInput ψ φ)
      (mixBasis (fun _ => b) u v) = coherentSelectorOutput p ψ φ b u v := by
  rw [selectorPhysicalCircuit_basis,fanoutBack_uniform hr b]
  have hs : sparseSelectorOK (selectorPrefix (n:=n) b 0) hn := by
    unfold sparseSelectorOK
    rw [selectorPrefix_zero_eval]
  rw [ite_eq_left hs,selectorPrefix_zero_eval hn b,controlledRegisterSwap_uniform]
  rfl

theorem selectorPhysicalCircuit_nonuniform {n r : ℕ} (hn : 0 < n) (hr : n ≤ 2^r)
    (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) (ψ φ : QState n → ℝ)
    (s u v : QState n) (hs : ¬ ∃ b : Fin 2, s = fun _ => b) :
    circuitApply (selectorPhysicalCircuit n r hn p hp h1) (mixZeroInput ψ φ)
      (mixBasis s u v) = 0 := by
  rw [selectorPhysicalCircuit_basis,ite_eq_right]
  intro h
  exact hs ⟨_,(fanoutBack_sparse_iff hr s _).mp h⟩

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

def mixRegisterSupport (n : ℕ) (c : Fin 3) : Fin n ↪ Fin (3*n) :=
  ⟨fun i => mixSite i c,fun _ _ h => (mixSite_injective_pair h).1⟩

def mixRegisterTerm (n : ℕ) (c : Fin 3) : LocalTerm (3*n) n :=
  supportTerm (mixRegisterSupport n c)

theorem mixRegister_disjoint {n : ℕ} {c c' : Fin 3} (h : c ≠ c') :
    Disjoint (Set.range (mixRegisterSupport n c)) (Set.range (mixRegisterSupport n c')) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  exact h (mixSite_injective_pair hj).2.symm

noncomputable def mixTensor3 {n : ℕ} (α ψ φ : QState n → ℝ) : QState (3*n) → ℝ :=
  fun x => α (fun i => x (mixSite i 0)) * ψ (fun i => x (mixSite i 1)) *
    φ (fun i => x (mixSite i 2))

def mixSiteEquiv (n : ℕ) : Fin n × Fin 3 ≃ Fin (3*n) where
  toFun p := mixSite p.1 p.2
  invFun j := (mixIndex j,mixKind j)
  left_inv := by rintro ⟨i,c⟩; simp [mixIndex_site,mixKind_site]
  right_inv := mixSite_index_kind

theorem mixTensor3_product {n : ℕ} (α ψ φ : QState n → ℝ)
    (ha : ProductInput α) (hb : ProductInput ψ) (hc : ProductInput φ) :
    ProductInput (mixTensor3 α ψ φ) := by
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  obtain ⟨c,hc,rfl⟩ := hc
  let f : Fin (3*n) → Fin 2 → ℝ := fun j u =>
    (![a (mixIndex j) u,b (mixIndex j) u,c (mixIndex j) u] : Fin 3 → ℝ) (mixKind j)
  have hf (i : Fin n) (k : Fin 3) (u : Fin 2) :
      f (mixSite i k) u = (![a i u,b i u,c i u] : Fin 3 → ℝ) k := by
    simp [f,mixIndex_site,mixKind_site]
  refine ⟨f,?_ ,?_⟩
  · intro j
    change normSq (fun u => (![a (mixIndex j) u,b (mixIndex j) u,c (mixIndex j) u] : Fin 3 → ℝ) (mixKind j)) = 1
    generalize mixKind j = k
    fin_cases k
    · exact ha _
    · exact hb _
    · exact hc _
  · funext x
    unfold mixTensor3 productVector
    symm
    calc
      _ = ∏ p : Fin n × Fin 3, f (mixSite p.1 p.2) (x (mixSite p.1 p.2)) :=
        Fintype.prod_equiv (mixSiteEquiv n).symm _ _ (by intro j; simp [mixSite_index_kind,mixSiteEquiv])
      _ = _ := by
        rw [Fintype.prod_prod_type]
        simp [hf,Fin.prod_univ_three,Finset.prod_mul_distrib]

theorem zeroBasis_product (n : ℕ) : ProductInput (zeroBasisState n) := by
  classical
  refine ⟨fun _ b => if b=0 then 1 else 0, ?_,?_⟩
  · intro i
    simp [normSq]
  · funext x
    by_cases h : x=0
    · subst x
      simp [zeroBasisState,productVector]
    · have hn : ∃ i, x i ≠ 0 := by
        by_contra hn
        push Not at hn
        exact h (funext hn)
      obtain ⟨i,hi⟩ := hn
      have hp : (∏ j : Fin n, if x j=0 then (1:ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simpa [zeroBasisState,productVector,h] using hp.symm

def mixOutsideVector {n : ℕ} (c c' : Fin 3) (h : c' ≠ c)
    (z : Outside (mixRegisterTerm n c) → Fin 2) : QState n :=
  fun i => z ⟨mixSite i c',by
    rintro ⟨j,hj⟩
    exact h (mixSite_injective_pair hj).2.symm⟩

theorem mixTensor3_left {n : ℕ} (α ψ φ : QState n → ℝ) :
    mixTensor3 α ψ φ =
      registerTensor (mixRegisterTerm n 1)
        (fun z => α (mixOutsideVector 1 0 (by decide) z) * φ (mixOutsideVector 1 2 (by decide) z))
        ψ := by
  funext x
  unfold mixTensor3 registerTensor
  rw [stateEquiv_apply]
  change _ = (α (fun i => x (mixSite i 0)) * φ (fun i => x (mixSite i 2))) * ψ (fun i => x (mixSite i 1))
  ring

theorem mixTensor3_right {n : ℕ} (α ψ φ : QState n → ℝ) :
    mixTensor3 α ψ φ =
      registerTensor (mixRegisterTerm n 2)
        (fun z => α (mixOutsideVector 2 0 (by decide) z) * ψ (mixOutsideVector 2 1 (by decide) z))
        φ := by
  funext x
  unfold mixTensor3 registerTensor
  rw [stateEquiv_apply]
  rfl

theorem mixCircuit_left {n q : ℕ} (cs : LayeredCircuit n q) (α ψ φ : QState n → ℝ) :
    circuitApply (embedCircuit (mixRegisterTerm n 1) cs) (mixTensor3 α ψ φ) =
      mixTensor3 α (circuitApply cs ψ) φ := by
  rw [mixTensor3_left α ψ φ,embedCircuit_tensor,← mixTensor3_left]

theorem mixCircuit_right {n q : ℕ} (cs : LayeredCircuit n q) (α ψ φ : QState n → ℝ) :
    circuitApply (embedCircuit (mixRegisterTerm n 2) cs) (mixTensor3 α ψ φ) =
      mixTensor3 α ψ (circuitApply cs φ) := by
  rw [mixTensor3_right α ψ φ,embedCircuit_tensor,← mixTensor3_right]

theorem mix_parallel_prep {n q d : ℕ} (ψ φ : QState n → ℝ)
    (hψ : DepthPrepared q d ψ) (hφ : DepthPrepared q d φ) :
    DepthPrepared q d (mixTensor3 (zeroBasisState n) ψ φ) := by
  obtain ⟨cs,hcs,u,hu,rfl⟩ := hψ
  obtain ⟨ds,hds,v,hv,rfl⟩ := hφ
  let cs' := embedCircuit (mixRegisterTerm n 1) cs
  let ds' := embedCircuit (mixRegisterTerm n 2) ds
  have hd : CircuitDisjoint cs' ds' :=
    embedCircuit_disjoint _ _ (mixRegister_disjoint (by decide)) cs ds
  refine ⟨parallelCombine cs' ds' hd,?_,mixTensor3 (zeroBasisState n) u v,
    mixTensor3_product _ _ _ (zeroBasis_product n) hu hv,?_⟩
  · rw [parallelCombine_length]
    change max (embedCircuit _ cs).length (embedCircuit _ ds).length ≤ d
    rw [embedCircuit_length,embedCircuit_length]
    exact max_le hcs hds
  · rw [parallelCombine_apply]
    change _ = circuitApply (embedCircuit _ ds) (circuitApply (embedCircuit _ cs) _)
    rw [mixCircuit_left,mixCircuit_right]

def raiseLayer {n q r : ℕ} (h : q ≤ r) (L : ParallelLayer n q) : ParallelLayer n r :=
  ⟨L.gates,fun g hg => (L.arityBound g hg).trans h,L.disjoint⟩

def raiseCircuit {n q r : ℕ} (h : q ≤ r) (cs : LayeredCircuit n q) : LayeredCircuit n r :=
  cs.map (raiseLayer h)

theorem raiseCircuit_length {n q r : ℕ} (h : q ≤ r) (cs : LayeredCircuit n q) :
    (raiseCircuit h cs).length = cs.length := by simp [raiseCircuit]

theorem raiseCircuit_apply {n q r : ℕ} (h : q ≤ r) (cs : LayeredCircuit n q)
    (ψ : QState n → ℝ) : circuitApply (raiseCircuit h cs) ψ = circuitApply cs ψ := by
  induction cs generalizing ψ with
  | nil => rfl
  | cons L cs ih => exact ih (gateListApply L.gates ψ)

theorem depthPrepared_append {n q d : ℕ} (ψ : QState n → ℝ) (h : DepthPrepared q d ψ)
    (cs : LayeredCircuit n q) : DepthPrepared q (d+cs.length) (circuitApply cs ψ) := by
  obtain ⟨ds,hds,v,hv,rfl⟩ := h
  exact ⟨ds++cs,by simp [hds],v,hv,(circuit_append ds cs v).symm⟩

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

def mixOutsidePair (n : ℕ) :
    (Outside (mixRegisterTerm n 1) → Fin 2) ≃ QState n × QState n where
  toFun z := (mixOutsideVector 1 0 (by decide) z,mixOutsideVector 1 2 (by decide) z)
  invFun p := fun j => if mixKind j.val = 0 then p.1 (mixIndex j.val) else p.2 (mixIndex j.val)
  left_inv := by
    intro z
    funext j
    have hj := mixSite_index_kind j.val
    have hn : mixKind j.val ≠ 1 := by
      intro he
      apply j.property
      refine ⟨mixIndex j.val,?_⟩
      change mixSite (mixIndex j.val) 1 = j.val
      exact (congrArg (mixSite (mixIndex j.val)) he.symm).trans hj
    unfold mixOutsideVector
    by_cases he : mixKind j.val = 0
    · simp only [he,ite_true]
      congr 1
      apply Subtype.ext
      simpa [he] using hj
    · have htwo : mixKind j.val = 2 := by
        have h := (mixKind j.val).isLt
        apply Fin.ext
        have h0 : (mixKind j.val).val ≠ 0 := fun h => he (Fin.ext h)
        have h1 : (mixKind j.val).val ≠ 1 := fun h => hn (Fin.ext h)
        omega
      simp only [he,ite_false]
      congr 1
      apply Subtype.ext
      simpa [htwo] using hj
  right_inv := by
    rintro ⟨s,v⟩
    ext i <;> simp [mixOutsideVector,mixIndex_site,mixKind_site]

theorem mixJoin_pair {n : ℕ} (s u v : QState n) :
    join (mixRegisterTerm n 1) ((mixOutsidePair n).symm (s,v)) u = mixBasis s u v := by
  funext j
  rw [← mixSite_index_kind j,mixBasis_site]
  generalize hi : mixIndex j = i
  generalize hk : mixKind j = c
  fin_cases c
  · have h : mixSite i 0 ∉ Set.range (mixRegisterTerm n 1).support := by
      rintro ⟨k,hk⟩
      have hh := (mixSite_injective_pair hk).2
      contradiction
    change join (mixRegisterTerm n 1) ((mixOutsidePair n).symm (s,v)) u (mixSite i 0) = s i
    rw [join_outside _ _ _ ⟨mixSite i 0,h⟩]
    simp [mixOutsidePair,mixIndex_site,mixKind_site]
  · exact join_local (mixRegisterTerm n 1) _ u i
  · have h : mixSite i 2 ∉ Set.range (mixRegisterTerm n 1).support := by
      rintro ⟨k,hk⟩
      have hh := (mixSite_injective_pair hk).2
      contradiction
    change join (mixRegisterTerm n 1) ((mixOutsidePair n).symm (s,v)) u (mixSite i 2) = v i
    rw [join_outside _ _ _ ⟨mixSite i 2,h⟩]
    simp [mixOutsidePair,mixIndex_site,mixKind_site]

theorem mixTrace_pair {n : ℕ} (Ψ : QState (3*n) → ℝ) (u u' : QState n) :
    partialTrace (mixRegisterTerm n 1) (pureDensity Ψ) u u' =
      ∑ s : QState n, ∑ v : QState n, Ψ (mixBasis s u v) * Ψ (mixBasis s u' v) := by
  classical
  unfold partialTrace pureDensity
  calc
    _ = ∑ p : QState n × QState n,
      Ψ (join (mixRegisterTerm n 1) ((mixOutsidePair n).symm p) u) *
      Ψ (join (mixRegisterTerm n 1) ((mixOutsidePair n).symm p) u') := by
        apply Fintype.sum_equiv (mixOutsidePair n)
        intro z
        simp
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [mixJoin_pair]

theorem mixTrace_selector {n : ℕ} (hn : 0 < n) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ψ φ : QState n → ℝ) (hψ : normSq ψ = 1) (hφ : normSq φ = 1)
    (Ψ : QState (3*n) → ℝ)
    (h : ∀ s u v : QState n, Ψ (mixBasis s u v) =
      if s = (fun _ => 0) then coherentSelectorOutput p ψ φ 0 u v
      else if s = (fun _ => 1) then coherentSelectorOutput p ψ φ 1 u v
      else 0) :
    partialTrace (mixRegisterTerm n 1) (pureDensity Ψ) =
      p • pureDensity ψ + (1-p) • pureDensity φ := by
  classical
  rw [← coherentSelectorMarginal_eq p hp hp1 ψ φ hψ hφ]
  ext u w
  rw [mixTrace_pair]
  unfold coherentSelectorMarginal
  rw [Fin.sum_univ_two]
  have hne : (fun _ : Fin n => (0:Fin 2)) ≠ fun _ => 1 := by
    intro hh
    have he := congrFun hh ⟨0,hn⟩
    norm_num at he
  have hterm (s v : QState n) :
      Ψ (mixBasis s u v) * Ψ (mixBasis s w v) =
      (if s = (fun _ => 0) then
        coherentSelectorOutput p ψ φ 0 u v * coherentSelectorOutput p ψ φ 0 w v else 0) +
      (if s = (fun _ => 1) then
        coherentSelectorOutput p ψ φ 1 u v * coherentSelectorOutput p ψ φ 1 w v else 0) := by
    rw [h,h]
    by_cases ha : s=(fun _=>0)
    · simp [ha,hne]
    · by_cases hb : s=(fun _=>1)
      · simp [hb,hne.symm]
      · simp [ha,hb]
  simp_rw [hterm,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ),
    Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  simp

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

theorem mixZeroInput_tensor {n : ℕ} (ψ φ : QState n → ℝ) :
    mixZeroInput ψ φ = mixTensor3 (zeroBasisState n) ψ φ := by
  funext x
  rfl

theorem selector_native_marginal {n r : ℕ} (hn : 0 < n) (hr : n ≤ 2^r)
    (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1) (ψ φ : QState n → ℝ)
    (hψ : normSq ψ = 1) (hφ : normSq φ = 1) :
    partialTrace (mixRegisterTerm n 1)
      (pureDensity (circuitApply (selectorPhysicalCircuit n r hn p hp h1)
        (mixTensor3 (zeroBasisState n) ψ φ))) =
      p • pureDensity ψ + (1-p) • pureDensity φ := by
  apply mixTrace_selector hn p hp h1 ψ φ hψ hφ
  intro s u v
  rw [← mixZeroInput_tensor]
  by_cases hz : s=(fun _=>0)
  · subst s
    simp only [ite_true]
    exact selectorPhysicalCircuit_uniform hn hr p hp h1 ψ φ 0 u v
  · by_cases ho : s=(fun _=>1)
    · rw [ite_eq_right hz,ite_eq_left ho,ho]
      exact selectorPhysicalCircuit_uniform hn hr p hp h1 ψ φ 1 u v
    · rw [ite_eq_right hz,ite_eq_right ho]
      apply selectorPhysicalCircuit_nonuniform hn hr p hp h1 ψ φ
      rintro ⟨b,hb⟩
      fin_cases b
      · exact hz hb
      · exact ho hb

/-- Genuine coherent binary mixture of two depth-d pure branches. All
selectors start as product basis ancillas and are discarded unconditionally. -/
theorem binary_selector_prepared {n q d r : ℕ} (hn : 0 < n) (hr : n ≤ 2^r)
    (hq : 3 ≤ q) (p : ℝ) (hp : 0 ≤ p) (h1 : p ≤ 1)
    (ψ φ : QState n → ℝ)
    (hψ : DepthPrepared q d ψ) (hφ : DepthPrepared q d φ) :
    ∃ Ψ : QState (3*n) → ℝ, DepthPrepared q (d+r+2) Ψ ∧
      partialTrace (mixRegisterTerm n 1) (pureDensity Ψ) =
        p • pureDensity ψ + (1-p) • pureDensity φ := by
  let cs := raiseCircuit hq (selectorPhysicalCircuit n r hn p hp h1)
  let v := mixTensor3 (zeroBasisState n) ψ φ
  refine ⟨circuitApply cs v,?_ ,?_⟩
  · have h := depthPrepared_append v (mix_parallel_prep ψ φ hψ hφ) cs
    have he : cs.length = r+2 := by
      unfold cs
      rw [raiseCircuit_length,selectorPhysicalCircuit_depth]
    rw [he] at h
    simpa [Nat.add_assoc] using h
  · unfold cs v
    rw [raiseCircuit_apply]
    exact selector_native_marginal hn hr p hp h1 ψ φ
      (depth_prepared_norm ψ hψ) (depth_prepared_norm φ hφ)

end NextRiemannChallenge.CampaignXXV

namespace NextRiemannChallenge.CampaignXXV
open QuantumPCP CampaignXXIV
open scoped BigOperators Matrix

/-- Output support of the recursively retained left register. -/
def selectorKeep (n : ℕ) : (h : ℕ) → Fin n ↪ Fin (selectorWidth n h)
  | 0 => Function.Embedding.refl _
  | h+1 => (selectorKeep n h).trans (mixRegisterSupport (selectorWidth n h) 1)

theorem selectorWidth_pos (n h : ℕ) (hn : 0 < n) : 0 < selectorWidth n h := by
  rw [selectorWidth_eq]
  positivity

theorem trace_full_refl {n : ℕ} (ρ : Matrix (QState n) (QState n) ℝ) :
    partialTrace (supportTerm (Function.Embedding.refl (Fin n))) ρ = ρ := by
  classical
  let a := supportTerm (Function.Embedding.refl (Fin n))
  have : IsEmpty (Outside a) := ⟨fun i => i.property ⟨i.val,rfl⟩⟩
  have hjoin (z : Outside a → Fin 2) (u : QState n) : join a z u = u := by
    funext i
    exact join_local a z u i
  ext u v
  change partialTrace a ρ u v = ρ u v
  unfold partialTrace
  simp_rw [hjoin]
  simp

/-- Balanced coherent compiler: each internal node is a physical selector
on two equally wide pure register purifications, whose garbage is kept
until the final trace. No intermediate measurement or global feed-forward. -/
theorem selectorTree_native {n q d h : ℕ} (T : SelectorTree n q d h)
    (hn : 0 < n) (r : ℕ) (hr : n ≤ 2^r) (hq : 3 ≤ q) :
    ∃ Ψ : QState (selectorWidth n h) → ℝ,
      DepthPrepared q (selectorDepth d r h) Ψ ∧
      partialTrace (supportTerm (selectorKeep n h)) (pureDensity Ψ) = T.density := by
  induction T with
  | leaf ψ hψ =>
    refine ⟨ψ,?_,?_⟩
    · simpa [selectorDepth,selectorWidth] using hψ
    · exact trace_full_refl _
  | @branch h p hp h1 L R ihL ihR =>
    obtain ⟨ψ,hψ,hL⟩ := ihL
    obtain ⟨φ,hφ,hR⟩ := ihR
    obtain ⟨Ξ,hΞ,hMix⟩ := binary_selector_prepared (selectorWidth_pos n h hn)
      (selectorWidth_doubling n r h hr) hq p hp h1 ψ φ hψ hφ
    refine ⟨Ξ,?_,?_⟩
    · have he : selectorDepth d r (h+1) = selectorDepth d r h + (r+2*h)+2 := by
        rw [selectorDepth_succ]
        omega
      rw [he]
      exact hΞ
    · change partialTrace (supportTerm ((selectorKeep n h).trans
        (mixRegisterSupport (selectorWidth n h) 1))) (pureDensity Ξ) = _
      rw [← partialTrace_nested]
      change partialTrace (supportTerm (selectorKeep n h))
        (partialTrace (mixRegisterTerm (selectorWidth n h) 1) (pureDensity Ξ)) = _
      rw [hMix,partialTrace_add,partialTrace_smul,partialTrace_smul,hL,hR]
      rfl

theorem ensemble_native_selector {n q d : ℕ} (E : ShallowEnsemble n q d)
    (hn : 0 < n) (hq : 3 ≤ q) (r h : ℕ) (hr : n ≤ 2^r) (hb : E.count ≤ 2^h) :
    ∃ Ψ : QState (selectorWidth n h) → ℝ,
      DepthPrepared q (selectorDepth d r h) Ψ ∧
      partialTrace (supportTerm (selectorKeep n h)) (pureDensity Ψ) = E.density := by
  obtain ⟨T,hT⟩ := selectorTree_of_ensemble E h hb
  obtain ⟨Ψ,hΨ,hρ⟩ := selectorTree_native T hn r hr hq
  exact ⟨Ψ,hΨ,hρ.trans hT⟩

/-- The one proposed structural law in its natural operational meaning:
all objective-wise shallow guarantees imply a common physically realizable
mixed output, allowing only counted product ancillas and discarded sites.
The finite-dimensional bound depends on number of tested coordinates, not
on the Hilbert-space dimension of their global common extension. -/
theorem coherent_shallow_rounding_bound {n k m q d : ℕ}
    (as : Fin m → LocalTerm n k) (x : MarginalCoordinates m k → ℝ)
    (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 < η) (hn : 0 < n) (hq : 3 ≤ q)
    (h : ShallowObjectiveWise as q d x ε) :
    let r := Nat.clog 2 n
    let b := Nat.clog 2 (Fintype.card (MarginalCoordinates m k)+1)
    ∃ Ψ : QState (selectorWidth n b) → ℝ,
      DepthPrepared q (selectorDepth d r b) Ψ ∧
      ‖marginalVector as (partialTrace (supportTerm (selectorKeep n b))
        (pureDensity Ψ)) - x‖ ≤ ε+η := by
  dsimp
  obtain ⟨E,hE,herr⟩ := shallow_objectives_bounded_ensemble as x ε η hε hη h
  obtain ⟨Ψ,hΨ,hρ⟩ := ensemble_native_selector E hn hq (Nat.clog 2 n)
    (Nat.clog 2 (Fintype.card (MarginalCoordinates m k)+1))
    (Nat.le_pow_clog (by decide) n)
    (hE.trans (Nat.le_pow_clog (by decide) _))
  exact ⟨Ψ,hΨ,by rw [hρ]; exact herr⟩

theorem coherent_shallow_rounding_channel {n k m q d : ℕ}
    (as : Fin m → LocalTerm n k) (x : MarginalCoordinates m k → ℝ)
    (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 < η) (hn : 0 < n) (hq : 3 ≤ q)
    (h : ShallowObjectiveWise as q d x ε) :
    ∃ ρ : Matrix (QState n) (QState n) ℝ,
      ChannelPrepared q (selectorDepth d (Nat.clog 2 n)
        (Nat.clog 2 (Fintype.card (MarginalCoordinates m k)+1))) ρ ∧
      ‖marginalVector as ρ - x‖ ≤ ε+η := by
  obtain ⟨Ψ,hΨ,herr⟩ := coherent_shallow_rounding_bound as x ε η hε hη hn hq h
  exact ⟨_,⟨_,_,Ψ,hΨ,depth_prepared_norm _ hΨ,rfl⟩,herr⟩

theorem marginalCoordinate_count (m k : ℕ) :
    Fintype.card (MarginalCoordinates m k) = m * (2^k)^2 := by
  simp [MarginalCoordinates,QState,pow_two]

theorem coherent_shallow_rounding_energy {n k m q d : ℕ}
    (as : Fin m → LocalTerm n k) (x : MarginalCoordinates m k → ℝ)
    (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 < η) (hn : 0 < n) (hq : 3 ≤ q)
    (h : ShallowObjectiveWise as q d x ε) :
    ∃ ρ : Matrix (QState n) (QState n) ℝ,
      ChannelPrepared q (selectorDepth d (Nat.clog 2 n)
        (Nat.clog 2 (Fintype.card (MarginalCoordinates m k)+1))) ρ ∧
      ‖marginalVector as ρ - x‖ ≤ ε+η ∧
      densityHamEnergy (List.ofFn as) ρ ≤ coordinateEnergy (hamiltonianWeights as) x +
        (ε+η) * ∑ i, |hamiltonianWeights as i| := by
  obtain ⟨ρ,hρ,herr⟩ := coherent_shallow_rounding_channel as x ε η hε hη hn hq h
  refine ⟨ρ,hρ,herr,?_⟩
  rw [← hamiltonianWeights_energy]
  exact coordinateEnergy_perturbation _ _ _ _ (add_nonneg hε hη.le) herr

noncomputable def zzProductState (i : Fin 2) : QState 2 → ℝ :=
  productVector (fun _ b => if b=i then 1 else 0)

theorem zzProductState_depth_zero (i : Fin 2) :
    DepthPrepared 3 0 (zzProductState i) := by
  rw [depth_zero_iff_product]
  refine ⟨_,?_ ,rfl⟩
  intro j
  fin_cases i <;> norm_num [normSq,Fin.sum_univ_two]

theorem zzProductState_density (i : Fin 2) :
    pureDensity (zzProductState i) = zzDensity i := by
  ext u v
  unfold zzProductState productVector zzDensity twoQubitProductMatrix classicalBitDensity pureDensity
  simp only [Fin.prod_univ_two]
  ring

theorem correlated_midpoint_channel_depth_three : ChannelPrepared 3 3 zzMidpoint := by
  obtain ⟨Ψ,hΨ,hρ⟩ := binary_selector_prepared (n:=2) (r:=1)
    (by decide) (by decide) (by decide) (1/2) (by norm_num) (by norm_num)
    (zzProductState 0) (zzProductState 1) (zzProductState_depth_zero 0) (zzProductState_depth_zero 1)
  refine ⟨6,mixRegisterSupport 2 1,Ψ,hΨ,depth_prepared_norm _ hΨ,?_⟩
  change zzMidpoint = partialTrace (mixRegisterTerm 2 1) (pureDensity Ψ)
  rw [hρ,zzProductState_density,zzProductState_density,zzMidpoint,smul_add]
  norm_num

end NextRiemannChallenge.CampaignXXV
