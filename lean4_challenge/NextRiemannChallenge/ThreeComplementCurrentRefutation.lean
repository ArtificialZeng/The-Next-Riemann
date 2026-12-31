module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.ThreeComplementCurrent
public import NextRiemannChallenge.ThreeComplementCurrentSanity
public import NextRiemannChallenge.CampaignXXVIIIPhaseOne
public import Mathlib.Tactic.IntervalCases

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.ThreeComplementCurrentRefutation
open ThreeComplementCurrent
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def g22 : CubicMultiGraph (Fin 22) (Fin 33) where
  src := ![0, 0, 0, 10, 11, 2, 2, 12, 13, 15, 16, 17, 18, 19, 21, 10, 11, 1, 12, 13, 3, 14, 15, 4, 16, 17, 5, 18, 19, 6, 20, 21, 7]
  tgt := ![1, 4, 5, 2, 6, 3, 7, 14, 8, 9, 20, 8, 8, 9, 9, 11, 1, 10, 13, 3, 12, 15, 4, 14, 17, 5, 16, 19, 6, 18, 21, 7, 20]
  loopless := by decide
  degree := by decide

def g22Cover : Fin 6 → Finset (Fin 33) := ![{0, 5, 9, 10, 12, 15, 18, 23, 25, 28, 31},
  {0, 6, 7, 11, 13, 15, 19, 22, 26, 29, 30},
  {1, 3, 8, 10, 13, 16, 20, 21, 25, 29, 31},
  {32, 1, 4, 5, 11, 14, 17, 18, 21, 26, 27},
  {32, 2, 3, 7, 12, 14, 16, 19, 22, 24, 28},
  {2, 4, 6, 8, 9, 17, 20, 23, 24, 27, 30}]

def tP10 : CubicMultiGraph (Fin 30) (Fin 45) where
  src := ![0, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 10, 11, 0, 12, 13, 1, 14, 15, 2, 16, 17, 3, 18, 19, 4, 20, 21, 5, 22, 23, 6, 24, 25, 7, 26, 27, 8, 28, 29, 9]
  tgt := ![1, 4, 5, 2, 6, 3, 7, 18, 8, 9, 24, 26, 27, 28, 29, 11, 0, 10, 13, 1, 12, 15, 2, 14, 17, 3, 16, 19, 4, 18, 21, 5, 20, 23, 6, 22, 25, 7, 24, 27, 8, 26, 29, 9, 28]
  loopless := by decide
  degree := by decide

def tP10Cover : Fin 6 → Finset (Fin 45) := ![{0, 34, 5, 37, 9, 10, 41, 12, 42, 15, 18, 22, 24, 29, 31},
  {0, 32, 35, 36, 6, 7, 40, 11, 43, 13, 15, 18, 23, 25, 28},
  {1, 3, 35, 37, 39, 8, 10, 43, 13, 16, 19, 21, 26, 27, 31},
  {32, 1, 33, 4, 5, 38, 40, 11, 44, 14, 16, 20, 22, 24, 27},
  {2, 3, 34, 38, 7, 41, 12, 44, 14, 17, 19, 21, 25, 28, 30},
  {33, 2, 4, 36, 6, 39, 8, 9, 42, 17, 20, 23, 26, 29, 30}]



open scoped BigOperators

/-- Distinct edge occurrences cannot share their unordered pair of endpoints. -/
def SimpleReference {V E : Type} [Fintype E] [DecidableEq V]
    (G : CubicMultiGraph V E) : Prop :=
  ∀ e f : E, ((G.src e = G.src f ∧ G.tgt e = G.tgt f) ∨
    (G.src e = G.tgt f ∧ G.tgt e = G.src f)) → e = f

theorem positiveStep {V E : Type} [Fintype E] [DecidableEq V]
    (G : CubicMultiGraph V E) (v w : V) (e : E)
    (h : (G.src e = v ∧ G.tgt e = w) ∨ (G.tgt e = v ∧ G.src e = w)) :
    Relation.ReflTransGen (adjacency G) v w :=
  Relation.ReflTransGen.single ⟨e,h⟩

theorem g22_simple : SimpleReference g22 := by unfold SimpleReference; decide

theorem g22_cover_bf : BFCover g22 g22Cover := by unfold BFCover IsPerfectMatching; decide

theorem g22_bridgeless : Bridgeless g22 :=
  (standalone_bridgeless_iff_frozen g22).mpr
    (CampaignXXVIII.bfCover_bridgeless (toFrozenGraph g22) g22Cover
      ((standalone_bfCover_iff_frozen g22 g22Cover).mp g22_cover_bf))

theorem g22_reach_zero (v : Fin 22) :
    Relation.ReflTransGen (adjacency g22) 0 v := by
  fin_cases v
  · exact .refl
  · exact (positiveStep g22 0 1 0 (by decide))
  · exact (positiveStep g22 0 1 0 (by decide)).trans ((positiveStep g22 1 10 17 (by decide)).trans ((positiveStep g22 10 2 3 (by decide))))
  · exact (positiveStep g22 0 1 0 (by decide)).trans ((positiveStep g22 1 10 17 (by decide)).trans ((positiveStep g22 10 2 3 (by decide)).trans ((positiveStep g22 2 3 5 (by decide)))))
  · exact (positiveStep g22 0 4 1 (by decide))
  · exact (positiveStep g22 0 5 2 (by decide))
  · exact (positiveStep g22 0 1 0 (by decide)).trans ((positiveStep g22 1 11 16 (by decide)).trans ((positiveStep g22 11 6 4 (by decide))))
  · exact (positiveStep g22 0 1 0 (by decide)).trans ((positiveStep g22 1 10 17 (by decide)).trans ((positiveStep g22 10 2 3 (by decide)).trans ((positiveStep g22 2 7 6 (by decide)))))
  · exact (positiveStep g22 0 5 2 (by decide)).trans ((positiveStep g22 5 17 25 (by decide)).trans ((positiveStep g22 17 8 11 (by decide))))
  · exact (positiveStep g22 0 4 1 (by decide)).trans ((positiveStep g22 4 15 22 (by decide)).trans ((positiveStep g22 15 9 9 (by decide))))
  · exact (positiveStep g22 0 1 0 (by decide)).trans ((positiveStep g22 1 10 17 (by decide)))
  · exact (positiveStep g22 0 1 0 (by decide)).trans ((positiveStep g22 1 11 16 (by decide)))
  · exact (positiveStep g22 0 4 1 (by decide)).trans ((positiveStep g22 4 14 23 (by decide)).trans ((positiveStep g22 14 12 7 (by decide))))
  · exact (positiveStep g22 0 4 1 (by decide)).trans ((positiveStep g22 4 14 23 (by decide)).trans ((positiveStep g22 14 12 7 (by decide)).trans ((positiveStep g22 12 13 18 (by decide)))))
  · exact (positiveStep g22 0 4 1 (by decide)).trans ((positiveStep g22 4 14 23 (by decide)))
  · exact (positiveStep g22 0 4 1 (by decide)).trans ((positiveStep g22 4 15 22 (by decide)))
  · exact (positiveStep g22 0 5 2 (by decide)).trans ((positiveStep g22 5 16 26 (by decide)))
  · exact (positiveStep g22 0 5 2 (by decide)).trans ((positiveStep g22 5 17 25 (by decide)))
  · exact (positiveStep g22 0 1 0 (by decide)).trans ((positiveStep g22 1 11 16 (by decide)).trans ((positiveStep g22 11 6 4 (by decide)).trans ((positiveStep g22 6 18 29 (by decide)))))
  · exact (positiveStep g22 0 1 0 (by decide)).trans ((positiveStep g22 1 11 16 (by decide)).trans ((positiveStep g22 11 6 4 (by decide)).trans ((positiveStep g22 6 19 28 (by decide)))))
  · exact (positiveStep g22 0 5 2 (by decide)).trans ((positiveStep g22 5 16 26 (by decide)).trans ((positiveStep g22 16 20 10 (by decide))))
  · exact (positiveStep g22 0 4 1 (by decide)).trans ((positiveStep g22 4 15 22 (by decide)).trans ((positiveStep g22 15 9 9 (by decide)).trans ((positiveStep g22 9 21 14 (by decide)))))

theorem g22_connected : Connected g22 := by
  refine ⟨⟨0⟩,fun x y => ?_⟩
  exact (reach_symm g22 (g22_reach_zero x)).trans (g22_reach_zero y)

theorem tP10_simple : SimpleReference tP10 := by unfold SimpleReference; decide

theorem tP10_cover_bf : BFCover tP10 tP10Cover := by unfold BFCover IsPerfectMatching; decide

theorem tP10_bridgeless : Bridgeless tP10 :=
  (standalone_bridgeless_iff_frozen tP10).mpr
    (CampaignXXVIII.bfCover_bridgeless (toFrozenGraph tP10) tP10Cover
      ((standalone_bfCover_iff_frozen tP10 tP10Cover).mp tP10_cover_bf))

theorem tP10_reach_zero (v : Fin 30) :
    Relation.ReflTransGen (adjacency tP10) 0 v := by
  fin_cases v
  · exact .refl
  · exact (positiveStep tP10 0 1 0 (by decide))
  · exact (positiveStep tP10 0 1 0 (by decide)).trans ((positiveStep tP10 1 12 20 (by decide)).trans ((positiveStep tP10 12 2 3 (by decide))))
  · exact (positiveStep tP10 0 1 0 (by decide)).trans ((positiveStep tP10 1 12 20 (by decide)).trans ((positiveStep tP10 12 2 3 (by decide)).trans ((positiveStep tP10 2 14 23 (by decide)).trans ((positiveStep tP10 14 3 5 (by decide))))))
  · exact (positiveStep tP10 0 10 17 (by decide)).trans ((positiveStep tP10 10 4 1 (by decide)))
  · exact (positiveStep tP10 0 11 16 (by decide)).trans ((positiveStep tP10 11 5 2 (by decide)))
  · exact (positiveStep tP10 0 1 0 (by decide)).trans ((positiveStep tP10 1 13 19 (by decide)).trans ((positiveStep tP10 13 6 4 (by decide))))
  · exact (positiveStep tP10 0 1 0 (by decide)).trans ((positiveStep tP10 1 12 20 (by decide)).trans ((positiveStep tP10 12 2 3 (by decide)).trans ((positiveStep tP10 2 15 22 (by decide)).trans ((positiveStep tP10 15 7 6 (by decide))))))
  · exact (positiveStep tP10 0 11 16 (by decide)).trans ((positiveStep tP10 11 5 2 (by decide)).trans ((positiveStep tP10 5 21 31 (by decide)).trans ((positiveStep tP10 21 26 11 (by decide)).trans ((positiveStep tP10 26 8 41 (by decide))))))
  · exact (positiveStep tP10 0 10 17 (by decide)).trans ((positiveStep tP10 10 4 1 (by decide)).trans ((positiveStep tP10 4 19 28 (by decide)).trans ((positiveStep tP10 19 9 9 (by decide)))))
  · exact (positiveStep tP10 0 10 17 (by decide))
  · exact (positiveStep tP10 0 11 16 (by decide))
  · exact (positiveStep tP10 0 1 0 (by decide)).trans ((positiveStep tP10 1 12 20 (by decide)))
  · exact (positiveStep tP10 0 1 0 (by decide)).trans ((positiveStep tP10 1 13 19 (by decide)))
  · exact (positiveStep tP10 0 1 0 (by decide)).trans ((positiveStep tP10 1 12 20 (by decide)).trans ((positiveStep tP10 12 2 3 (by decide)).trans ((positiveStep tP10 2 14 23 (by decide)))))
  · exact (positiveStep tP10 0 1 0 (by decide)).trans ((positiveStep tP10 1 12 20 (by decide)).trans ((positiveStep tP10 12 2 3 (by decide)).trans ((positiveStep tP10 2 15 22 (by decide)))))
  · exact (positiveStep tP10 0 10 17 (by decide)).trans ((positiveStep tP10 10 4 1 (by decide)).trans ((positiveStep tP10 4 18 29 (by decide)).trans ((positiveStep tP10 18 16 7 (by decide)))))
  · exact (positiveStep tP10 0 10 17 (by decide)).trans ((positiveStep tP10 10 4 1 (by decide)).trans ((positiveStep tP10 4 18 29 (by decide)).trans ((positiveStep tP10 18 16 7 (by decide)).trans ((positiveStep tP10 16 17 24 (by decide))))))
  · exact (positiveStep tP10 0 10 17 (by decide)).trans ((positiveStep tP10 10 4 1 (by decide)).trans ((positiveStep tP10 4 18 29 (by decide))))
  · exact (positiveStep tP10 0 10 17 (by decide)).trans ((positiveStep tP10 10 4 1 (by decide)).trans ((positiveStep tP10 4 19 28 (by decide))))
  · exact (positiveStep tP10 0 11 16 (by decide)).trans ((positiveStep tP10 11 5 2 (by decide)).trans ((positiveStep tP10 5 20 32 (by decide))))
  · exact (positiveStep tP10 0 11 16 (by decide)).trans ((positiveStep tP10 11 5 2 (by decide)).trans ((positiveStep tP10 5 21 31 (by decide))))
  · exact (positiveStep tP10 0 1 0 (by decide)).trans ((positiveStep tP10 1 13 19 (by decide)).trans ((positiveStep tP10 13 6 4 (by decide)).trans ((positiveStep tP10 6 22 35 (by decide)))))
  · exact (positiveStep tP10 0 1 0 (by decide)).trans ((positiveStep tP10 1 13 19 (by decide)).trans ((positiveStep tP10 13 6 4 (by decide)).trans ((positiveStep tP10 6 23 34 (by decide)))))
  · exact (positiveStep tP10 0 11 16 (by decide)).trans ((positiveStep tP10 11 5 2 (by decide)).trans ((positiveStep tP10 5 20 32 (by decide)).trans ((positiveStep tP10 20 24 10 (by decide)))))
  · exact (positiveStep tP10 0 11 16 (by decide)).trans ((positiveStep tP10 11 5 2 (by decide)).trans ((positiveStep tP10 5 20 32 (by decide)).trans ((positiveStep tP10 20 24 10 (by decide)).trans ((positiveStep tP10 24 25 36 (by decide))))))
  · exact (positiveStep tP10 0 11 16 (by decide)).trans ((positiveStep tP10 11 5 2 (by decide)).trans ((positiveStep tP10 5 21 31 (by decide)).trans ((positiveStep tP10 21 26 11 (by decide)))))
  · exact (positiveStep tP10 0 1 0 (by decide)).trans ((positiveStep tP10 1 13 19 (by decide)).trans ((positiveStep tP10 13 6 4 (by decide)).trans ((positiveStep tP10 6 22 35 (by decide)).trans ((positiveStep tP10 22 27 12 (by decide))))))
  · exact (positiveStep tP10 0 1 0 (by decide)).trans ((positiveStep tP10 1 13 19 (by decide)).trans ((positiveStep tP10 13 6 4 (by decide)).trans ((positiveStep tP10 6 23 34 (by decide)).trans ((positiveStep tP10 23 28 13 (by decide))))))
  · exact (positiveStep tP10 0 10 17 (by decide)).trans ((positiveStep tP10 10 4 1 (by decide)).trans ((positiveStep tP10 4 19 28 (by decide)).trans ((positiveStep tP10 19 9 9 (by decide)).trans ((positiveStep tP10 9 29 43 (by decide))))))

theorem tP10_connected : Connected tP10 := by
  refine ⟨⟨0⟩,fun x y => ?_⟩
  exact (reach_symm tP10 (tP10_reach_zero x)).trans (tP10_reach_zero y)

/-- A four-active witness, on the same lifted cover used in the negative screen. -/
def g22Currents : Fin 6 → Fin 33 → ZMod 5 := ![![0, 1, 4, 3, 2, 0, 3, 4, 1, 0, 0, 4, 0, 2, 3, 0, 3, 3, 0, 4, 4, 4, 4, 0, 4, 0, 4, 2, 0, 2, 3, 0, 3],
  ![0, 2, 3, 3, 2, 3, 0, 0, 3, 2, 3, 0, 2, 0, 3, 0, 3, 3, 3, 0, 3, 2, 0, 2, 2, 2, 0, 3, 3, 0, 0, 2, 2],
  ![3, 0, 2, 0, 3, 4, 1, 4, 0, 4, 0, 2, 3, 0, 1, 3, 0, 3, 1, 1, 0, 0, 1, 1, 2, 0, 2, 2, 2, 0, 1, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 1, 4, 1, 0, 0, 1, 4, 0, 0, 0, 0, 0, 1, 1, 0, 4, 4, 0, 0, 0, 0, 1, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem g22_currents_supported :
    ∀ i, ComplementSupported g22 (g22Cover i) (g22Currents i) := by unfold ComplementSupported Flow; decide

theorem g22_currents_active_exact :
    (Finset.univ.filter (fun i => g22Currents i ≠ 0)).card = 4 := by decide

theorem g22_currents_sum_nz :
    NowhereZeroFlow g22 (fun e => ∑ i, g22Currents i e) := by unfold NowhereZeroFlow Flow; decide

theorem g22_activeFour : ActiveComplementWitness g22 4 :=
  ⟨g22Cover,g22Currents,g22_cover_bf,g22_currents_supported,
    g22_currents_active_exact.le,g22_currents_sum_nz⟩

/-- Independent ZMod 5 flow on the fully triangle-expanded Petersen graph.
    This flow is not claimed to arise from its three complement currents. -/
def tP10NZ5 : Fin 45 → ZMod 5 :=
  ![1, 2, 2, 3, 3, 4, 4, 1, 3, 3, 4, 3, 4, 4, 3,
    1, 4, 3, 1, 3, 4, 2, 3, 1, 1, 3, 2, 2, 4, 1,
    2, 4, 1, 2, 3, 1, 1, 3, 2, 2, 1, 4, 1, 4, 2]

theorem tP10_nz5 : NowhereZeroFlow tP10 tP10NZ5 := by unfold NowhereZeroFlow Flow; decide

theorem tP10_has_bfCover_and_nz5Flow :
    (∃ Ms, BFCover tP10 Ms) ∧ (∃ f, NowhereZeroFlow tP10 f) :=
  ⟨⟨tP10Cover,tP10_cover_bf⟩,⟨tP10NZ5,tP10_nz5⟩⟩

/-- A separate modulus-seven calibration. The frozen target remains over ZMod 5. -/
def FlowMod7 {V E : Type} [Fintype E] [DecidableEq V]
    (G : CubicMultiGraph V E) (f : E → ZMod 7) : Prop :=
  ∀ v, ∑ e, ((if G.src e = v then f e else 0) - (if G.tgt e = v then f e else 0)) = 0

def NowhereZeroFlowMod7 {V E : Type} [Fintype E] [DecidableEq V]
    (G : CubicMultiGraph V E) (f : E → ZMod 7) : Prop :=
  FlowMod7 G f ∧ ∀ e, f e ≠ 0

def ComplementSupportedMod7 {V E : Type} [Fintype E] [DecidableEq V]
    (G : CubicMultiGraph V E) (M : Finset E) (f : E → ZMod 7) : Prop :=
  FlowMod7 G f ∧ ∀ e ∈ M, f e = 0

def ActiveComplementWitnessMod7 {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E) (k : ℕ) : Prop :=
  ∃ (Ms : Fin 6 → Finset E) (fs : Fin 6 → E → ZMod 7),
    BFCover G Ms ∧ (∀ i, ComplementSupportedMod7 G (Ms i) (fs i)) ∧
      ((Finset.univ.filter fun i => fs i ≠ 0).card ≤ k) ∧
      NowhereZeroFlowMod7 G (fun e => ∑ i, fs i e)


def tP10Currents7 : Fin 6 → Fin 45 → ZMod 7 := ![![0, 5, 2, 5, 2, 0, 5, 2, 5, 0, 0, 2, 0, 2, 5, 0, 5, 5, 0, 5, 5, 5, 0, 5, 0, 2, 2, 2, 2, 0, 2, 0, 2, 2, 0, 2, 5, 0, 5, 2, 2, 0, 0, 5, 5],
  ![0, 4, 3, 1, 6, 1, 0, 0, 1, 4, 3, 0, 6, 0, 3, 0, 4, 4, 0, 1, 1, 6, 6, 0, 1, 0, 1, 4, 0, 4, 4, 4, 0, 1, 1, 0, 0, 4, 4, 1, 0, 1, 4, 0, 4],
  ![4, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 3, 4, 0, 0, 3, 0, 3, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 3, 3, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem tP10_currents7_supported : ∀ i,
    ComplementSupportedMod7 tP10 (tP10Cover i) (tP10Currents7 i) := by unfold ComplementSupportedMod7 FlowMod7; decide

theorem tP10_currents7_active_exact :
    (Finset.univ.filter (fun i => tP10Currents7 i ≠ 0)).card = 3 := by decide

theorem tP10_currents7_sum_nz :
    NowhereZeroFlowMod7 tP10 (fun e => ∑ i, tP10Currents7 i e) := by unfold NowhereZeroFlowMod7 FlowMod7; decide

theorem tP10_mod7_activeThree : ActiveComplementWitnessMod7 tP10 3 :=
  ⟨tP10Cover,tP10Currents7,tP10_cover_bf,tP10_currents7_supported,
    tP10_currents7_active_exact.le,tP10_currents7_sum_nz⟩


open scoped BigOperators

/-- Exact edge-pair signature of the six Petersen perfect matchings. -/
theorem petersen_pair_signature86 :
    ∀ i j:Fin 6, i≠j → ∃ e:Fin 15,
      (Finset.univ.filter fun k=>e∈CampaignXXVIII.petersenMatchings k)={i,j} := by decide

/-- Any cover of the actual Petersen graph is the canonical cover up to
permutation. Pair intersections force all six row multiplicities to one. -/
theorem petersen_cover_unique86 (M:Fin 6→Finset (Fin 15))
    (h:CampaignXXVIII.BFCover CampaignXXVIII.petersenGraph M) :
    ∃ π:Equiv.Perm (Fin 6), M=CampaignXXVIII.petersenMatchings∘π := by
  classical
  choose p hp using fun i=>CampaignXXVIII.petersenMatchingExhaustive (M i) (h.1 i)
  let C (i:Fin 6) := Finset.univ.filter fun k=>p k=i
  have hpair (i j:Fin 6) (hij:i≠j) : (C i).card+(C j).card=2 := by
    obtain ⟨e,he⟩ := petersen_pair_signature86 i j hij
    have heq : (Finset.univ.filter fun k=>e∈M k)=C i∪C j := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,C]
      rw [hp k]
      have hh := congrArg (fun A:Finset (Fin 6)=>p k∈A) he
      simpa using hh.to_iff
    have hd : Disjoint (C i) (C j) := by
      apply Finset.disjoint_left.mpr
      intro t ht ht'
      have hi := (Finset.mem_filter.mp ht).2
      have hj := (Finset.mem_filter.mp ht').2
      exact hij (hi.symm.trans hj)
    have hh := h.2 e
    rwa [heq,Finset.card_union_of_disjoint hd] at hh
  have h01:=hpair 0 1 (by decide)
  have h02:=hpair 0 2 (by decide)
  have h12:=hpair 1 2 (by decide)
  have h0 : (C 0).card=1 := by omega
  have hall (i:Fin 6) : (C i).card=1 := by
    by_cases hi:i=0
    · simpa [hi] using h0
    · have h := hpair 0 i (Ne.symm hi)
      omega
  have hsurj : Function.Surjective p := by
    intro i
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (by rw [hall i]; decide : 0<(C i).card)
    exact ⟨j,(Finset.mem_filter.mp hj).2⟩
  let π : Equiv.Perm (Fin 6) := Equiv.ofBijective p ⟨Finite.injective_iff_surjective.mpr hsurj,hsurj⟩
  exact ⟨π,funext hp⟩

def oldLift86 {m:ℕ} (hm:15≤m) : Fin 15↪Fin m :=
  ⟨fun e=>⟨e.val,lt_of_lt_of_le e.isLt hm⟩,
    fun _ _ h=>Fin.ext (congrArg (fun x:Fin m=>x.val) h)⟩

def contractRow86 {m:ℕ} (hm:15≤m) (M:Finset (Fin m)) : Finset (Fin 15) :=
  Finset.univ.filter fun e=>oldLift86 hm e∈M

def ownerShore86 {n:ℕ} (owner:Fin n→Fin 10) (v:Fin 10) : Finset (Fin n) :=
  Finset.univ.filter fun x=>owner x=v

/-- A graph whose old-vertex shores each have the exact old three-port
edge cut contracts any BF cover into a BF cover of Petersen. -/
theorem contractCover86 {n m:ℕ} (G:CubicMultiGraph (Fin n) (Fin m)) (hm:15≤m)
    (owner:Fin n→Fin 10)
    (hc:∀ v, CampaignXXVIIIPhaseTwo.cutEdges (toFrozenGraph G) (ownerShore86 owner v)=
      (Finset.univ.filter (fun e=>CampaignXXVIII.Incident CampaignXXVIII.petersenGraph e v)).map (oldLift86 hm))
    (M:Fin 6→Finset (Fin m)) (hM:BFCover G M) :
    CampaignXXVIII.BFCover CampaignXXVIII.petersenGraph (fun i=>contractRow86 hm (M i)) := by
  classical
  have hf : CampaignXXVIII.BFCover (toFrozenGraph G) M := hM
  constructor
  · intro i v
    have hcut : (CampaignXXVIIIPhaseTwo.cutEdges (toFrozenGraph G) (ownerShore86 owner v)).card=3 := by
      rw [hc v,Finset.card_map]
      exact CampaignXXVIII.petersenGraph.degree v
    have h := CampaignXXVIIIPhaseTwo.bfCover_threeCut_one_port (toFrozenGraph G)
      (ownerShore86 owner v) M hf hcut i
    have he : ((contractRow86 hm (M i)).filter
        (fun e=>CampaignXXVIII.Incident CampaignXXVIII.petersenGraph e v)).map (oldLift86 hm)
        = M i ∩ CampaignXXVIIIPhaseTwo.cutEdges (toFrozenGraph G) (ownerShore86 owner v) := by
      rw [hc v]
      ext e
      simp only [Finset.mem_map,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,contractRow86]
      constructor
      · rintro ⟨a,⟨ha,hv⟩,rfl⟩
        exact ⟨ha,⟨a,hv,rfl⟩⟩
      · rintro ⟨he,⟨a,hv,rfl⟩⟩
        exact ⟨a,⟨he,hv⟩,rfl⟩
    rw [←he,Finset.card_map] at h
    exact h
  · intro e
    simpa [contractRow86] using hM.2 (oldLift86 hm e)

def g22Owner : Fin 22→Fin 10 :=
  ![0,1,2,3,4,5,6,7,8,9,1,1,3,3,4,4,5,5,6,6,7,7]

def tP10Owner : Fin 30→Fin 10 :=
  ![0,1,2,3,4,5,6,7,8,9,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9]

theorem g22_owner_cut86 : ∀ v:Fin 10,
    CampaignXXVIIIPhaseTwo.cutEdges (toFrozenGraph g22) (ownerShore86 g22Owner v)=
      (Finset.univ.filter (fun e=>CampaignXXVIII.Incident CampaignXXVIII.petersenGraph e v)).map
        (oldLift86 (by decide : 15≤33)) := by decide

theorem tP10_owner_cut86 : ∀ v:Fin 10,
    CampaignXXVIIIPhaseTwo.cutEdges (toFrozenGraph tP10) (ownerShore86 tP10Owner v)=
      (Finset.univ.filter (fun e=>CampaignXXVIII.Incident CampaignXXVIII.petersenGraph e v)).map
        (oldLift86 (by decide : 15≤45)) := by decide

theorem g22_contract_canonical86 : ∀ i,
    contractRow86 (by decide : 15≤33) (g22Cover i)=CampaignXXVIII.petersenMatchings i := by decide

theorem tP10_contract_canonical86 : ∀ i,
    contractRow86 (by decide : 15≤45) (tP10Cover i)=CampaignXXVIII.petersenMatchings i := by decide


/-- Indicator sum for three genuinely distinct edge occurrences. -/
theorem triple_match_count86 {E:Type*} [DecidableEq E] (M:Finset E)
    (a b c:E) (hab:a≠b) (hac:a≠c) (hbc:b≠c) :
    (M∩{a,b,c}).card=(if a∈M then 1 else 0)+(if b∈M then 1 else 0)+(if c∈M then 1 else 0) := by
  have he : M∩{a,b,c}=({a,b,c}:Finset E).filter (·∈M) := by ext e; simp [and_comm]
  rw [he,Finset.card_filter,Finset.sum_insert (by simp [hab,hac]),
    Finset.sum_insert (by simpa using hbc),Finset.sum_singleton]
  omega

/-- On one triangle, the unique outgoing matching port forces the
opposite internal edge, using three vertex degree equations. -/
theorem triangle_opposite_links86 {n m:ℕ} (G:CubicMultiGraph (Fin n) (Fin m))
    (M:Finset (Fin m)) (hM:IsPerfectMatching G M) (v:Fin 3→Fin n)
    (e:Fin 6→Fin m) (he:Function.Injective e)
    (h0:Finset.univ.filter (fun a=>Incident G a (v 0))={e 0,e 4,e 5})
    (h1:Finset.univ.filter (fun a=>Incident G a (v 1))={e 1,e 3,e 5})
    (h2:Finset.univ.filter (fun a=>Incident G a (v 2))={e 2,e 3,e 4})
    (hc:(M∩{e 0,e 1,e 2}).card=1) :
    (e 3∈M ↔ e 0∈M) ∧ (e 4∈M ↔ e 1∈M) ∧ (e 5∈M ↔ e 2∈M) := by
  let x (i:Fin 6) : ℕ := if e i∈M then 1 else 0
  have neq (i j:Fin 6) (h:i≠j) : e i≠e j := fun h'=>h (he h')
  have eqn (j:Fin 3) (a b c:Fin 6) (hab:a≠b) (hac:a≠c) (hbc:b≠c)
      (hV:Finset.univ.filter (fun a=>Incident G a (v j))={e a,e b,e c}) :
      x a+x b+x c=1 := by
    have heq : M.filter (fun a=>Incident G a (v j))=M∩{e a,e b,e c} := by
      rw [←hV]
      ext; simp
    have hh := hM (v j)
    rw [heq,triple_match_count86 M _ _ _ (neq a b hab) (neq a c hac) (neq b c hbc)] at hh
    exact hh
  have A := eqn 0 0 4 5 (by decide) (by decide) (by decide) h0
  have B := eqn 1 1 3 5 (by decide) (by decide) (by decide) h1
  have C := eqn 2 2 3 4 (by decide) (by decide) (by decide) h2
  rw [triple_match_count86 M _ _ _ (neq 0 1 (by decide)) (neq 0 2 (by decide))
    (neq 1 2 (by decide))] at hc
  change x 0+x 1+x 2=1 at hc
  have hA : x 3=x 0 := by omega
  have hB : x 4=x 1 := by omega
  have hC : x 5=x 2 := by omega
  have hlink (i j:Fin 6) (h:x i=x j) : e i∈M ↔ e j∈M := by
    by_cases hi:e i∈M <;> by_cases hj:e j∈M <;> simp [x,hi,hj] at h ⊢
  exact ⟨hlink 3 0 hA,hlink 4 1 hB,hlink 5 2 hC⟩

def g22TriVertex : Fin 6→Fin 3→Fin 22 :=
  ![![1,10,11],![3,12,13],![4,14,15],![5,16,17],![6,18,19],![7,20,21]]

def g22TriEdge : Fin 6→Fin 6→Fin 33 :=
  ![![0,3,4,15,16,17],![5,7,8,18,19,20],![1,7,9,21,22,23],![2,10,11,24,25,26],![4,12,13,27,28,29],![6,10,14,30,31,32]]

def g22TriOld : Fin 6→Fin 10 := ![1,3,4,5,6,7]

theorem g22_triangle_data86 : ∀ t:Fin 6,
    Function.Injective (g22TriEdge t) ∧
    (Finset.univ.filter (fun a=>Incident g22 a (g22TriVertex t 0)) =
      {g22TriEdge t 0,g22TriEdge t 4,g22TriEdge t 5}) ∧
    (Finset.univ.filter (fun a=>Incident g22 a (g22TriVertex t 1)) =
      {g22TriEdge t 1,g22TriEdge t 3,g22TriEdge t 5}) ∧
    (Finset.univ.filter (fun a=>Incident g22 a (g22TriVertex t 2)) =
      {g22TriEdge t 2,g22TriEdge t 3,g22TriEdge t 4}) ∧
    CampaignXXVIIIPhaseTwo.cutEdges (toFrozenGraph g22) (ownerShore86 g22Owner (g22TriOld t)) =
      {g22TriEdge t 0,g22TriEdge t 1,g22TriEdge t 2} := by decide

theorem g22_triangle_links86 (M:Fin 6→Finset (Fin 33)) (h:BFCover g22 M)
    (i:Fin 6) (t:Fin 6) :
    (g22TriEdge t 3∈M i ↔ g22TriEdge t 0∈M i) ∧
    (g22TriEdge t 4∈M i ↔ g22TriEdge t 1∈M i) ∧
    (g22TriEdge t 5∈M i ↔ g22TriEdge t 2∈M i) := by
  obtain ⟨he,h0,h1,h2,hc⟩ := g22_triangle_data86 t
  have hcard : (CampaignXXVIIIPhaseTwo.cutEdges (toFrozenGraph g22)
      (ownerShore86 g22Owner (g22TriOld t))).card=3 := by
    rw [hc]
    have hab : g22TriEdge t 0≠g22TriEdge t 1 := fun h=> (by decide : (0:Fin 6)≠1) (he h)
    have hac : g22TriEdge t 0≠g22TriEdge t 2 := fun h=> (by decide : (0:Fin 6)≠2) (he h)
    have hbc : g22TriEdge t 1≠g22TriEdge t 2 := fun h=> (by decide : (1:Fin 6)≠2) (he h)
    simp [hab,hac,hbc]
  have hh := CampaignXXVIIIPhaseTwo.bfCover_threeCut_one_port (toFrozenGraph g22)
    (ownerShore86 g22Owner (g22TriOld t)) M h hcard i
  rw [hc] at hh
  exact triangle_opposite_links86 g22 (M i) (h.1 i) (g22TriVertex t)
    (g22TriEdge t) he h0 h1 h2 hh

theorem g22_triangle_cover86 :
    ∀ a:Fin 33, 15≤a.val →
      ∃ t:Fin 6, a=g22TriEdge t 3∨a=g22TriEdge t 4∨a=g22TriEdge t 5 := by decide

theorem g22_triangle_external86 :
    ∀ t:Fin 6, (g22TriEdge t 0).val<15 ∧ (g22TriEdge t 1).val<15 ∧
      (g22TriEdge t 2).val<15 := by decide


theorem g22_unique (M:Fin 6→Finset (Fin 33)) (h:BFCover g22 M) :
    ∃ π:Equiv.Perm (Fin 6), M=g22Cover∘π := by
  obtain ⟨π,hπ⟩ := petersen_cover_unique86 _
    (contractCover86 g22 (by decide : 15≤33) g22Owner g22_owner_cut86 M h)
  refine ⟨π,?_⟩
  funext i
  change M i=g22Cover (π i)
  have hExt (e:Fin 33) (he:e.val<15) : e∈M i ↔ e∈g22Cover (π i) := by
    have hrow := congrFun hπ i
    change contractRow86 (by decide : 15≤33) (M i) =
      CampaignXXVIII.petersenMatchings (π i) at hrow
    rw [←g22_contract_canonical86 (π i)] at hrow
    have hh := congrArg (fun A:Finset (Fin 15)=>(⟨e.val,he⟩:Fin 15)∈A) hrow
    have heq : oldLift86 (by decide : 15≤33) (⟨e.val,he⟩:Fin 15)=e := Fin.ext rfl
    simpa [contractRow86,heq] using hh.to_iff
  ext e
  by_cases he:e.val<15
  · exact hExt e he
  · obtain ⟨t,ht⟩ := g22_triangle_cover86 e (by omega)
    have hL := g22_triangle_links86 M h i t
    have hR := g22_triangle_links86 g22Cover g22_cover_bf (π i) t
    have hE := g22_triangle_external86 t
    rcases ht with he|he|he
    · rw [he]
      exact hL.1.trans ((hExt _ hE.1).trans hR.1.symm)
    · rw [he]
      exact hL.2.1.trans ((hExt _ hE.2.1).trans hR.2.1.symm)
    · rw [he]
      exact hL.2.2.trans ((hExt _ hE.2.2).trans hR.2.2.symm)

def tP10TriVertex : Fin 10→Fin 3→Fin 30 :=
  ![![0,10,11],![1,12,13],![2,14,15],![3,16,17],![4,18,19],![5,20,21],![6,22,23],![7,24,25],![8,26,27],![9,28,29]]

def tP10TriEdge : Fin 10→Fin 6→Fin 45 :=
  ![![0,1,2,15,16,17],![0,3,4,18,19,20],![3,5,6,21,22,23],![5,7,8,24,25,26],![1,7,9,27,28,29],![2,10,11,30,31,32],![4,12,13,33,34,35],![6,10,14,36,37,38],![8,11,12,39,40,41],![9,13,14,42,43,44]]

def tP10TriOld : Fin 10→Fin 10 := ![0,1,2,3,4,5,6,7,8,9]

theorem tP10_triangle_data86 : ∀ t:Fin 10,
    Function.Injective (tP10TriEdge t) ∧
    (Finset.univ.filter (fun a=>Incident tP10 a (tP10TriVertex t 0)) =
      {tP10TriEdge t 0,tP10TriEdge t 4,tP10TriEdge t 5}) ∧
    (Finset.univ.filter (fun a=>Incident tP10 a (tP10TriVertex t 1)) =
      {tP10TriEdge t 1,tP10TriEdge t 3,tP10TriEdge t 5}) ∧
    (Finset.univ.filter (fun a=>Incident tP10 a (tP10TriVertex t 2)) =
      {tP10TriEdge t 2,tP10TriEdge t 3,tP10TriEdge t 4}) ∧
    CampaignXXVIIIPhaseTwo.cutEdges (toFrozenGraph tP10) (ownerShore86 tP10Owner (tP10TriOld t)) =
      {tP10TriEdge t 0,tP10TriEdge t 1,tP10TriEdge t 2} := by decide

theorem tP10_triangle_links86 (M:Fin 6→Finset (Fin 45)) (h:BFCover tP10 M)
    (i:Fin 6) (t:Fin 10) :
    (tP10TriEdge t 3∈M i ↔ tP10TriEdge t 0∈M i) ∧
    (tP10TriEdge t 4∈M i ↔ tP10TriEdge t 1∈M i) ∧
    (tP10TriEdge t 5∈M i ↔ tP10TriEdge t 2∈M i) := by
  obtain ⟨he,h0,h1,h2,hc⟩ := tP10_triangle_data86 t
  have hcard : (CampaignXXVIIIPhaseTwo.cutEdges (toFrozenGraph tP10)
      (ownerShore86 tP10Owner (tP10TriOld t))).card=3 := by
    rw [hc]
    have hab : tP10TriEdge t 0≠tP10TriEdge t 1 := fun h=> (by decide : (0:Fin 6)≠1) (he h)
    have hac : tP10TriEdge t 0≠tP10TriEdge t 2 := fun h=> (by decide : (0:Fin 6)≠2) (he h)
    have hbc : tP10TriEdge t 1≠tP10TriEdge t 2 := fun h=> (by decide : (1:Fin 6)≠2) (he h)
    simp [hab,hac,hbc]
  have hh := CampaignXXVIIIPhaseTwo.bfCover_threeCut_one_port (toFrozenGraph tP10)
    (ownerShore86 tP10Owner (tP10TriOld t)) M h hcard i
  rw [hc] at hh
  exact triangle_opposite_links86 tP10 (M i) (h.1 i) (tP10TriVertex t)
    (tP10TriEdge t) he h0 h1 h2 hh

theorem tP10_triangle_cover86 :
    ∀ a:Fin 45, 15≤a.val →
      ∃ t:Fin 10, a=tP10TriEdge t 3∨a=tP10TriEdge t 4∨a=tP10TriEdge t 5 := by decide

theorem tP10_triangle_external86 :
    ∀ t:Fin 10, (tP10TriEdge t 0).val<15 ∧ (tP10TriEdge t 1).val<15 ∧
      (tP10TriEdge t 2).val<15 := by decide


theorem tP10_unique (M:Fin 6→Finset (Fin 45)) (h:BFCover tP10 M) :
    ∃ π:Equiv.Perm (Fin 6), M=tP10Cover∘π := by
  obtain ⟨π,hπ⟩ := petersen_cover_unique86 _
    (contractCover86 tP10 (by decide : 15≤45) tP10Owner tP10_owner_cut86 M h)
  refine ⟨π,?_⟩
  funext i
  change M i=tP10Cover (π i)
  have hExt (e:Fin 45) (he:e.val<15) : e∈M i ↔ e∈tP10Cover (π i) := by
    have hrow := congrFun hπ i
    change contractRow86 (by decide : 15≤45) (M i) =
      CampaignXXVIII.petersenMatchings (π i) at hrow
    rw [←tP10_contract_canonical86 (π i)] at hrow
    have hh := congrArg (fun A:Finset (Fin 15)=>(⟨e.val,he⟩:Fin 15)∈A) hrow
    have heq : oldLift86 (by decide : 15≤45) (⟨e.val,he⟩:Fin 15)=e := Fin.ext rfl
    simpa [contractRow86,heq] using hh.to_iff
  ext e
  by_cases he:e.val<15
  · exact hExt e he
  · obtain ⟨t,ht⟩ := tP10_triangle_cover86 e (by omega)
    have hL := tP10_triangle_links86 M h i t
    have hR := tP10_triangle_links86 tP10Cover tP10_cover_bf (π i) t
    have hE := tP10_triangle_external86 t
    rcases ht with he|he|he
    · rw [he]
      exact hL.1.trans ((hExt _ hE.1).trans hR.1.symm)
    · rw [he]
      exact hL.2.1.trans ((hExt _ hE.2.1).trans hR.2.1.symm)
    · rw [he]
      exact hL.2.2.trans ((hExt _ hE.2.2).trans hR.2.2.symm)


def evalCode (a b : ZMod 5) (c : Fin 5) : ZMod 5 := ![0,a,b,-b,-a] c
def g22Code : Fin 6 → Fin 33 → Fin 5 := ![![0, 1, 4, 2, 3, 0, 2, 4, 1, 0, 0, 4, 0, 3, 2, 0, 2, 2, 0, 4, 4, 4, 4, 0, 4, 0, 4, 3, 0, 3, 2, 0, 2],
 ![0, 1, 4, 2, 3, 2, 0, 0, 2, 1, 4, 0, 3, 0, 4, 0, 2, 2, 2, 0, 2, 1, 0, 1, 1, 1, 0, 2, 2, 0, 0, 1, 1],
 ![1, 0, 4, 0, 1, 2, 3, 2, 0, 2, 0, 4, 1, 0, 3, 1, 0, 1, 3, 3, 0, 0, 3, 3, 4, 0, 4, 4, 4, 0, 3, 0, 3],
 ![1, 0, 4, 1, 0, 0, 1, 2, 3, 2, 4, 0, 2, 3, 0, 4, 4, 0, 0, 2, 2, 0, 3, 3, 1, 1, 0, 0, 2, 2, 4, 4, 0],
 ![1, 4, 0, 0, 1, 2, 3, 0, 2, 4, 2, 3, 0, 1, 0, 1, 0, 1, 2, 0, 2, 4, 0, 4, 0, 2, 2, 1, 0, 1, 2, 2, 0],
 ![1, 4, 0, 1, 0, 1, 0, 1, 0, 0, 2, 3, 2, 3, 2, 4, 4, 0, 4, 4, 0, 1, 1, 0, 0, 2, 2, 0, 2, 2, 0, 3, 3]]
def g22Eval (i : Fin 6) (a b : ZMod 5) (e : Fin 33) := evalCode a b (g22Code i e)
def tP10Code : Fin 6 → Fin 45 → Fin 5 := ![![0, 1, 4, 2, 3, 0, 2, 4, 1, 0, 0, 4, 0, 3, 2, 0, 1, 1, 0, 2, 2, 2, 0, 2, 0, 4, 4, 4, 4, 0, 4, 0, 4, 3, 0, 3, 2, 0, 2, 4, 4, 0, 0, 2, 2],
 ![0, 1, 4, 2, 3, 2, 0, 0, 2, 1, 4, 0, 3, 0, 4, 0, 1, 1, 0, 2, 2, 3, 3, 0, 2, 0, 2, 1, 0, 1, 1, 1, 0, 2, 2, 0, 0, 1, 1, 2, 0, 2, 1, 0, 1],
 ![1, 0, 4, 0, 1, 2, 3, 2, 0, 2, 0, 4, 1, 0, 3, 4, 0, 4, 1, 0, 1, 0, 2, 2, 3, 3, 0, 0, 3, 3, 4, 0, 4, 4, 4, 0, 3, 0, 3, 0, 1, 1, 2, 0, 2],
 ![1, 0, 4, 1, 0, 0, 1, 2, 3, 2, 4, 0, 2, 3, 0, 4, 0, 4, 4, 4, 0, 1, 0, 1, 0, 2, 2, 0, 3, 3, 1, 1, 0, 0, 2, 2, 4, 4, 0, 3, 0, 3, 3, 3, 0],
 ![1, 4, 0, 0, 1, 2, 3, 0, 2, 4, 2, 3, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 2, 2, 2, 0, 2, 4, 0, 4, 0, 2, 2, 1, 0, 1, 2, 2, 0, 3, 3, 0, 1, 1, 0],
 ![1, 4, 0, 1, 0, 1, 0, 1, 0, 0, 2, 3, 2, 3, 2, 1, 1, 0, 4, 4, 0, 4, 4, 0, 4, 4, 0, 1, 1, 0, 0, 2, 2, 0, 2, 2, 0, 3, 3, 0, 2, 2, 0, 2, 2]]
def tP10Eval (i : Fin 6) (a b : ZMod 5) (e : Fin 45) := evalCode a b (tP10Code i e)


/-- Negation of the five signed two-cycle codes: 0,a,b,-b,-a. -/
def negRowCode (c : Fin 5) : Fin 5 := ![0,4,3,2,1] c

theorem evalCode_negRowCode (a b : ZMod 5) (c : Fin 5) :
    evalCode a b (negRowCode c) = -evalCode a b c := by
  fin_cases c <;> simp [evalCode,negRowCode]

open scoped BigOperators
universe u v
section CycleRow
variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A local cycle continuation with a matched zero edge at the common star.
The signed code is preserved when the two edge orientations are opposite
at the vertex and negated when they agree. -/
def CycleRowLink (G : CubicMultiGraph V E) (M : Finset E)
    (p e z : E) (v : V) (c d : Fin 5) : Prop :=
  p ≠ e ∧ p ≠ z ∧ e ≠ z ∧ z ∈ M ∧
    Finset.univ.filter (fun q => Incident G q v) = {p,e,z} ∧
    ((((G.src p=v ∧ G.tgt e=v) ∨ (G.tgt p=v ∧ G.src e=v)) ∧ c=d) ∨
      (((G.src p=v ∧ G.src e=v) ∨ (G.tgt p=v ∧ G.tgt e=v)) ∧ c=negRowCode d))

instance (G : CubicMultiGraph V E) (M : Finset E) (p e z : E) (v : V) (c d : Fin 5) :
    Decidable (CycleRowLink G M p e z v c d) := by unfold CycleRowLink; infer_instance

theorem CycleRowLink_propagate (G : CubicMultiGraph V E) (M : Finset E)
    (f : E → ZMod 5) (hf : ComplementSupported G M f)
    (p e z : E) (v : V) (c d : Fin 5) (a b : ZMod 5)
    (h : CycleRowLink G M p e z v c d) (hp : f p = evalCode a b d) :
    f e = evalCode a b c := by
  rcases h with ⟨hne,hpz,hez,hzm,hstar,hdir⟩
  let q (x : E) := (if G.src x=v then f x else 0) - (if G.tgt x=v then f x else 0)
  have hsum : (∑ x ∈ ({p,e,z}:Finset E), q x) = ∑ x, q x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hn : ¬ Incident G x v := by
      intro h
      have he : x ∈ Finset.univ.filter (fun q => Incident G q v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [hstar] at he
      exact hx he
    simp [q,show G.src x≠v from fun h=>hn (Or.inl h),show G.tgt x≠v from fun h=>hn (Or.inr h)]
  have hv : (∑ x, q x)=0 := hf.1 v
  rw [← hsum] at hv
  rw [Finset.sum_insert (show p ∉ ({e,z}:Finset E) by simp [hne,hpz]),
    Finset.sum_insert (show e ∉ ({z}:Finset E) by simpa using hez),Finset.sum_singleton] at hv
  have hz : f z=0 := hf.2 z hzm
  have hn_src (x : E) (hx : G.tgt x=v) : G.src x≠v := fun h=>G.loopless x (h.trans hx.symm)
  have hn_tgt (x : E) (hx : G.src x=v) : G.tgt x≠v := fun h=>G.loopless x (hx.trans h.symm)
  rcases hdir with ⟨⟨hps,het⟩|⟨hpt,hes⟩,rfl⟩|⟨⟨hps,hes⟩|⟨hpt,het⟩,hc⟩
  · simp [q,hps,het,hn_tgt _ hps,hn_src _ het,hz] at hv
    rw [← hp]
    linear_combination -hv
  · simp [q,hpt,hes,hn_src _ hpt,hn_tgt _ hes,hz] at hv
    rw [← hp]
    linear_combination hv
  · simp [q,hps,hes,hn_tgt _ hps,hn_tgt _ hes,hz] at hv
    rw [hc,evalCode_negRowCode,← hp]
    linear_combination hv
  · simp [q,hpt,het,hn_src _ hpt,hn_src _ het,hz] at hv
    rw [hc,evalCode_negRowCode,← hp]
    linear_combination -hv

/-- Finite predecessor tables with strictly decreasing depth certify the
entire circulation row, with zero rows assigned exactly zero parameters. -/
theorem cycleRow_parametrize (G : CubicMultiGraph V E) (M : Finset E)
    (f : E → ZMod 5) (hf : ComplementSupported G M f)
    (code : E → Fin 5) (A B : E) (depth : E → ℕ)
    (prev zero : E → E) (star : E → V)
    (hA : code A=1) (hB : code B=2)
    (hcert : ∀ e, (e∈M ∧ code e=0) ∨ e=A ∨ e=B ∨
      (depth (prev e)<depth e ∧ CycleRowLink G M (prev e) e (zero e) (star e) (code e) (code (prev e)))) :
    ∃ a b : ZMod 5, (f=0 → a=0 ∧ b=0) ∧ ∀ e, f e=evalCode a b (code e) := by
  refine ⟨f A,f B,?_,?_⟩
  · intro h
    simp [h]
  · have hrec : ∀ n : ℕ, ∀ e, depth e=n → f e=evalCode (f A) (f B) (code e) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro e he
        rcases hcert e with h|rfl|rfl|⟨hd,hl⟩
        · rw [h.2,hf.2 _ h.1]
          rfl
        · rw [hA]
          rfl
        · rw [hB]
          rfl
        · have hprev := ih (depth (prev e)) (by omega) (prev e) rfl
          exact CycleRowLink_propagate G M f hf _ _ _ _ _ _ _ _ hl hprev
    intro e
    exact hrec (depth e) e rfl
end CycleRow

def g22RowAnchorA : Fin 6 → Fin 33 := ![1,1,0,0,0,0]
def g22RowAnchorB : Fin 6 → Fin 33 := ![3,3,5,7,5,10]
def g22RowDepth : Fin 6 → Fin 33 → ℕ := ![![0,0,10,0,8,0,1,3,6,0,0,7,0,5,4,0,9,10,0,5,4,2,1,0,8,0,9,6,0,7,3,0,2],![0,0,10,0,8,1,0,0,4,3,7,0,5,0,4,0,9,10,3,0,2,2,0,1,8,9,0,6,7,0,0,5,6],![0,0,10,0,3,0,10,3,0,6,0,7,6,0,7,2,0,1,2,1,0,0,5,4,8,0,9,5,4,0,8,0,9],![0,0,10,3,0,0,4,0,8,3,7,0,7,4,0,2,1,0,0,9,10,0,2,1,8,9,0,0,5,6,6,5,0],![0,10,0,0,3,0,10,0,3,7,7,4,0,6,0,2,0,1,2,0,1,8,0,9,0,5,6,5,0,4,8,9,0],![0,10,0,3,0,4,0,7,0,0,0,8,7,4,3,2,1,0,6,5,0,8,9,0,0,9,10,0,5,6,0,2,1]]
def g22RowPrev : Fin 6 → Fin 33 → Fin 33 := ![![0,0,26,0,29,0,3,21,19,0,0,8,0,14,30,0,4,16,0,20,7,22,1,0,11,0,24,13,0,27,32,0,6],![0,0,25,0,28,3,0,0,18,21,32,0,8,0,9,0,4,16,20,0,5,23,0,1,10,24,0,12,27,0,0,14,31],![0,0,26,0,15,0,32,18,0,22,0,12,27,0,9,17,0,0,19,5,0,0,23,7,11,0,24,28,4,0,14,0,30],![0,0,25,15,0,0,3,0,12,22,30,0,29,9,0,16,0,0,0,8,19,0,23,7,10,24,0,0,13,28,31,6,0],![0,23,0,0,15,0,31,0,18,13,26,8,0,27,0,17,0,0,20,0,5,9,0,21,0,11,25,29,0,4,10,30,0],![0,22,0,15,0,3,0,18,0,0,0,12,29,14,31,16,0,0,19,5,0,7,21,0,0,11,25,0,13,28,0,32,10]]
def g22RowZero : Fin 6 → Fin 33 → Fin 33 := ![![0,0,25,0,28,0,5,23,18,0,0,12,0,9,31,0,15,0,0,5,18,9,23,0,25,0,10,28,0,12,10,0,31],![0,0,26,0,29,6,0,0,19,22,30,0,11,0,13,0,15,0,7,0,19,7,0,22,26,11,0,29,13,0,0,30,6],![0,0,25,0,16,0,31,20,0,21,0,8,29,0,13,3,0,16,8,20,0,0,1,21,25,0,10,13,29,0,31,0,10],![0,0,26,17,0,0,5,0,11,21,32,0,27,14,0,4,17,0,0,18,5,0,1,21,26,11,0,0,27,4,14,32,0],![0,22,0,0,16,0,32,0,19,14,24,12,0,28,0,3,0,16,7,0,19,22,0,7,0,24,2,12,0,28,32,14,0],![0,23,0,17,0,6,0,20,0,0,0,8,27,9,30,4,17,0,8,20,0,23,9,0,0,24,2,0,27,4,0,6,30]]
def g22RowStar : Fin 6 → Fin 33 → Fin 22 := ![![0,0,5,0,6,0,2,14,13,0,0,8,0,9,21,0,11,1,0,3,12,15,4,0,17,0,16,19,0,18,20,0,7],![0,0,5,0,6,2,0,0,13,15,20,0,8,0,9,0,11,1,12,0,3,14,0,4,16,17,0,18,19,0,0,21,7],![0,0,5,0,11,0,7,12,0,15,0,8,18,0,9,10,0,1,13,3,0,0,4,14,17,0,16,19,6,0,21,0,20],![0,0,5,10,0,0,2,0,8,15,20,0,18,9,0,11,1,0,0,13,3,0,4,14,16,17,0,0,19,6,21,7,0],![0,4,0,0,11,0,7,0,13,9,16,8,0,19,0,10,0,1,12,0,3,15,0,14,0,17,5,18,0,6,20,21,0],![0,4,0,10,0,2,0,12,0,0,0,8,18,9,21,11,1,0,13,3,0,14,15,0,0,17,5,0,19,6,0,7,20]]

theorem g22RowAnchors : ∀ i : Fin 6,
    g22Code i (g22RowAnchorA i)=1 ∧ g22Code i (g22RowAnchorB i)=2 := by decide

theorem g22RowCertificate : ∀ (i : Fin 6) (e : Fin 33),
    (e∈g22Cover i ∧ g22Code i e=0) ∨
    e=g22RowAnchorA i ∨ e=g22RowAnchorB i ∨
      (g22RowDepth i (g22RowPrev i e)<g22RowDepth i e ∧
        CycleRowLink g22 (g22Cover i) (g22RowPrev i e) e (g22RowZero i e)
          (g22RowStar i e) (g22Code i e) (g22Code i (g22RowPrev i e))) := by decide

theorem g22_row (i : Fin 6) (f : Fin 33 → ZMod 5)
    (h : ComplementSupported g22 (g22Cover i) f) :
    ∃ a b : ZMod 5, (f=0 → a=0 ∧ b=0) ∧ ∀ e, f e=g22Eval i a b e :=
  cycleRow_parametrize g22 (g22Cover i) f h (g22Code i)
    (g22RowAnchorA i) (g22RowAnchorB i) (g22RowDepth i)
    (g22RowPrev i) (g22RowZero i) (g22RowStar i)
    (g22RowAnchors i).1 (g22RowAnchors i).2 (g22RowCertificate i)


def tP10RowAnchorA : Fin 6 → Fin 45 := ![1,1,0,0,0,0]
def tP10RowAnchorB : Fin 6 → Fin 45 := ![3,3,5,7,5,10]
def tP10RowDepth : Fin 6 → Fin 45 → ℕ := ![![0,0,12,0,12,0,3,3,6,0,0,9,0,9,6,0,13,14,0,13,14,2,0,1,0,5,4,2,1,0,10,0,11,10,0,11,5,0,4,8,7,0,0,7,8],![0,0,12,0,12,3,0,0,6,3,9,0,9,0,6,0,13,14,0,13,14,2,1,0,5,0,4,2,0,1,10,11,0,10,11,0,0,7,8,8,0,7,5,0,4],![0,0,12,0,3,0,12,3,0,6,0,9,6,0,9,13,0,14,2,0,1,0,13,14,2,1,0,0,5,4,10,0,11,5,4,0,10,0,11,0,7,8,8,0,7],![0,0,12,3,0,0,6,0,12,3,9,0,9,6,0,13,0,14,2,1,0,5,0,4,0,13,14,0,2,1,10,11,0,0,7,8,8,7,0,10,0,11,5,4,0],![0,12,0,0,3,0,12,0,3,9,9,6,0,6,0,13,14,0,2,0,1,0,13,14,2,0,1,10,0,11,0,7,8,5,0,4,10,11,0,5,4,0,7,8,0],![0,12,0,3,0,6,0,9,0,0,0,12,9,6,3,13,14,0,2,1,0,5,4,0,8,7,0,10,11,0,0,13,14,0,7,8,0,2,1,0,10,11,0,4,5]]
def tP10RowPrev : Fin 6 → Fin 45 → Fin 45 := ![![0,0,32,0,35,0,21,27,25,0,0,39,0,44,36,0,2,16,0,4,19,23,0,3,0,26,7,28,1,0,11,0,30,13,0,33,38,0,6,40,8,0,0,14,43],![0,0,31,0,34,21,0,0,24,27,38,0,39,0,42,0,2,16,0,4,19,22,3,0,26,0,5,29,0,1,10,30,0,12,33,0,0,14,37,41,0,8,44,0,9],![0,0,32,0,18,0,38,24,0,28,0,41,33,0,42,2,0,15,20,0,0,0,6,22,25,5,0,0,29,7,11,0,30,34,4,0,14,0,36,0,12,40,44,0,9],![0,0,31,18,0,0,21,0,41,28,36,0,35,42,0,2,0,15,19,0,0,23,0,3,0,8,25,0,29,7,10,30,0,0,13,34,37,6,0,12,0,39,43,9,0],![0,29,0,0,18,0,37,0,24,43,32,39,0,33,0,1,15,0,20,0,0,0,6,22,26,0,5,9,0,27,0,11,31,35,0,4,10,36,0,40,8,0,13,42,0],![0,28,0,18,0,21,0,24,0,0,0,41,35,44,37,1,15,0,19,0,0,22,3,0,25,5,0,7,27,0,0,11,31,0,13,34,0,38,10,0,12,40,0,14,43]]
def tP10RowZero : Fin 6 → Fin 45 → Fin 45 := ![![0,0,31,0,34,0,22,29,24,0,0,41,0,42,37,0,15,0,0,18,0,5,0,22,0,5,24,9,29,0,31,0,10,34,0,12,10,0,37,12,41,0,0,42,9],![0,0,32,0,35,23,0,0,25,28,36,0,40,0,43,0,15,0,0,18,0,6,23,0,7,0,25,7,0,28,32,11,0,35,13,0,0,36,6,11,0,40,13,0,43],![0,0,31,0,19,0,37,26,0,27,0,39,35,0,43,16,0,1,3,0,19,0,21,3,8,26,0,0,1,27,31,0,10,13,35,0,37,0,10,0,39,8,13,0,43],![0,0,32,20,0,0,22,0,40,27,38,0,33,44,0,16,0,1,4,20,0,5,0,22,0,24,5,0,1,27,32,11,0,0,33,4,14,38,0,40,0,11,14,44,0],![0,28,0,0,19,0,38,0,25,44,30,41,0,34,0,17,2,0,3,0,19,0,21,3,7,0,25,28,0,7,0,30,2,12,0,34,38,14,0,12,41,0,44,14,0],![0,29,0,20,0,23,0,26,0,0,0,39,33,42,36,17,2,0,4,20,0,6,23,0,8,26,0,29,9,0,0,30,2,0,33,4,0,6,36,0,39,8,0,42,9]]
def tP10RowStar : Fin 6 → Fin 45 → Fin 30 := ![![0,0,5,0,6,0,15,18,17,0,0,26,0,28,25,0,11,0,0,13,1,14,0,2,0,3,16,19,4,0,21,0,20,23,0,22,24,0,7,27,8,0,0,29,9],![0,0,5,0,6,14,0,0,17,19,24,0,27,0,29,0,11,0,0,13,1,15,2,0,16,0,3,18,0,4,20,21,0,22,23,0,0,25,7,26,0,8,28,0,9],![0,0,5,0,13,0,7,16,0,19,0,26,22,0,29,11,0,10,12,0,1,0,15,2,17,3,0,0,4,18,21,0,20,23,6,0,25,0,24,0,27,8,28,0,9],![0,0,5,12,0,0,15,0,8,19,24,0,22,28,0,11,0,10,13,1,0,14,0,2,0,17,3,0,4,18,20,21,0,0,23,6,25,7,0,27,0,26,29,9,0],![0,4,0,0,13,0,7,0,17,9,20,26,0,23,0,10,11,0,12,0,1,0,15,2,16,0,3,19,0,18,0,21,5,22,0,6,24,25,0,27,8,0,28,29,0],![0,4,0,12,0,14,0,16,0,0,0,26,22,28,25,10,11,0,13,1,0,15,2,0,17,3,0,18,19,0,0,21,5,0,23,6,0,7,24,0,27,8,0,29,9]]

theorem tP10RowAnchors : ∀ i : Fin 6,
    tP10Code i (tP10RowAnchorA i)=1 ∧ tP10Code i (tP10RowAnchorB i)=2 := by decide

theorem tP10RowCertificate : ∀ (i : Fin 6) (e : Fin 45),
    (e∈tP10Cover i ∧ tP10Code i e=0) ∨
    e=tP10RowAnchorA i ∨ e=tP10RowAnchorB i ∨
      (tP10RowDepth i (tP10RowPrev i e)<tP10RowDepth i e ∧
        CycleRowLink tP10 (tP10Cover i) (tP10RowPrev i e) e (tP10RowZero i e)
          (tP10RowStar i e) (tP10Code i e) (tP10Code i (tP10RowPrev i e))) := by decide

theorem tP10_row (i : Fin 6) (f : Fin 45 → ZMod 5)
    (h : ComplementSupported tP10 (tP10Cover i) f) :
    ∃ a b : ZMod 5, (f=0 → a=0 ∧ b=0) ∧ ∀ e, f e=tP10Eval i a b e :=
  cycleRow_parametrize tP10 (tP10Cover i) f h (tP10Code i)
    (tP10RowAnchorA i) (tP10RowAnchorB i) (tP10RowDepth i)
    (tP10RowPrev i) (tP10RowZero i) (tP10RowStar i)
    (tP10RowAnchors i).1 (tP10RowAnchors i).2 (tP10RowCertificate i)



/- Bit-sliced exhaustive elimination. Each bit is one assignment of the final
eight cycle variables. Only the completeness direction of the masks is needed:
over-approximating the survivors is sound when the final mask is empty. -/
abbrev R5 := ZMod 5
abbrev Planes := R5 → ℕ

def ones86 (d : ℕ) := (1 <<< d : ℕ) - 1

def tile86 (d x : ℕ) :=
  x ||| (x <<< d) ||| (x <<< (2*d)) ||| (x <<< (3*d)) ||| (x <<< (4*d))

def digit86 : ℕ → ℕ → Planes
  | 0, _, _ => 0
  | n+1, j, a =>
    if n = j then ones86 (5^n) <<< (a.val * 5^n)
    else tile86 (5^n) (digit86 n j a)

def solid86 (x : R5) : Planes := fun r => if r=x then ones86 (5^8) else 0

def tab86 (f : R5 → ℕ) (t : R5) :=
  match t.val with
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | 3 => f 3
  | _ => f 4

def add86 (p q : Planes) : Planes := fun r =>
  (p 0 &&& tab86 q r) ||| (p 1 &&& tab86 q (r-1)) ||| (p 2 &&& tab86 q (r-2)) |||
  (p 3 &&& tab86 q (r-3)) ||| (p 4 &&& tab86 q (r-4))

def signed86 (j : ℕ) (c : Fin 5) : Planes :=
  ![solid86 0, digit86 8 j, digit86 8 (j+1),
    fun r => digit86 8 (j+1) (-r), fun r => digit86 8 j (-r)] c

def suffix86 {m : ℕ} (C : Fin 6 → Fin m → Fin 5) (e : Fin m) : Planes :=
  add86 (add86 (signed86 0 (C 2 e)) (signed86 2 (C 3 e)))
    (add86 (signed86 4 (C 4 e)) (signed86 6 (C 5 e)))

def survive86 {m : ℕ} (C : Fin 6 → Fin m → Fin 5) (e : Fin m) (t : R5) :=
  suffix86 C e (1-t) ||| suffix86 C e (2-t) |||
  suffix86 C e (3-t) ||| suffix86 C e (4-t)

def screen86 {m : ℕ} (C : Fin 6 → Fin m → Fin 5) (a b c d : R5) :=
  (List.finRange m).foldr (fun e x => x &&& tab86 (survive86 C e)
    (evalCode a b (C 0 e) + evalCode c d (C 1 e))) (ones86 (5^8))

def silent86 (a b c d : R5) : Fin 6 → ℕ :=
  ![solid86 a 0 &&& solid86 b 0, solid86 c 0 &&& solid86 d 0,
    digit86 8 0 0 &&& digit86 8 1 0, digit86 8 2 0 &&& digit86 8 3 0,
    digit86 8 4 0 &&& digit86 8 5 0, digit86 8 6 0 &&& digit86 8 7 0]

def sparse86 (p : Fin 6 → ℕ) : ℕ :=
  (p 0 &&& p 1 &&& p 2) |||
  (p 0 &&& p 1 &&& p 3) |||
  (p 0 &&& p 1 &&& p 4) |||
  (p 0 &&& p 1 &&& p 5) |||
  (p 0 &&& p 2 &&& p 3) |||
  (p 0 &&& p 2 &&& p 4) |||
  (p 0 &&& p 2 &&& p 5) |||
  (p 0 &&& p 3 &&& p 4) |||
  (p 0 &&& p 3 &&& p 5) |||
  (p 0 &&& p 4 &&& p 5) |||
  (p 1 &&& p 2 &&& p 3) |||
  (p 1 &&& p 2 &&& p 4) |||
  (p 1 &&& p 2 &&& p 5) |||
  (p 1 &&& p 3 &&& p 4) |||
  (p 1 &&& p 3 &&& p 5) |||
  (p 1 &&& p 4 &&& p 5) |||
  (p 2 &&& p 3 &&& p 4) |||
  (p 2 &&& p 3 &&& p 5) |||
  (p 2 &&& p 4 &&& p 5) |||
  (p 3 &&& p 4 &&& p 5)

set_option Elab.async false in
set_option maxHeartbeats 16000000 in
theorem truncation_sieve : ∀ b c d : R5, screen86 tP10Code 0 b c d = 0 ∧ screen86 tP10Code 1 b c d = 0 := by
  decide +kernel

set_option Elab.async false in
set_option maxHeartbeats 16000000 in
theorem sparse_sieve : ∀ b c d : R5,
    screen86 g22Code 0 b c d &&& sparse86 (silent86 0 b c d) = 0 ∧
    screen86 g22Code 1 b c d &&& sparse86 (silent86 1 b c d) = 0 := by
  decide +kernel


theorem tab86_eq (f : R5 → ℕ) (x : R5) : tab86 f x = f x := by
  fin_cases x <;> rfl

theorem ones86_bit {i d : ℕ} (hi : i < d) : (ones86 d).testBit i = true := by
  simp [ones86, Nat.shiftLeft_eq, hi]

theorem shift86_bit (x i k : ℕ) (h : x.testBit i = true) :
    (x <<< k).testBit (i + k) = true := by
  simp [Nat.testBit_shiftLeft, h]

theorem digit86_exists (x : ℕ → R5) (n : ℕ) :
    ∃ i < 5^n, ∀ j < n, (digit86 n j (x j)).testBit i = true := by
  induction n with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨i, hi, ht⟩ := ih
    have hu : (x n).val < 5 := (x n).val_lt
    refine ⟨i + (x n).val * 5^n, ?_, ?_⟩
    · have h := Nat.mul_le_mul_right (5^n) (show (x n).val ≤ 4 by omega)
      rw [pow_succ]
      omega
    intro j hj
    rw [digit86]
    split
    · subst j
      exact shift86_bit _ _ _ (ones86_bit hi)
    · have hh := ht j (by omega)
      simp only [tile86, Nat.testBit_or, Bool.or_eq_true]
      interval_cases h : (x n).val
      · simp [hh]
      · left; left; left; right; simpa using shift86_bit _ _ (5^n) hh
      · left; left; right; exact shift86_bit _ _ _ hh
      · left; right; exact shift86_bit _ _ _ hh
      · right; exact shift86_bit _ _ _ hh

def Has86 (i : ℕ) (p : Planes) (x : R5) := (p x).testBit i = true

theorem add86_has {i : ℕ} {p q : Planes} {x y : R5} (hp : Has86 i p x) (hq : Has86 i q y) :
    Has86 i (add86 p q) (x+y) := by
  have h : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by clear hp; revert x; decide
  unfold Has86 at *
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    simp [add86, tab86_eq, hp, hq, Nat.testBit_or, Nat.testBit_and]

theorem signed86_has {i j : ℕ} (hi : i < 5^8) (a b : R5)
    (ha : Has86 i (digit86 8 j) a) (hb : Has86 i (digit86 8 (j+1)) b) (c : Fin 5) :
    Has86 i (signed86 j c) (evalCode a b c) := by
  unfold Has86 at *
  fin_cases c <;> simp [evalCode, signed86, solid86, ha, hb]
  exact ones86_bit hi

theorem survive86_bit {m i : ℕ} (C : Fin 6 → Fin m → Fin 5) (e : Fin m)
    {x t : R5} (hx : Has86 i (suffix86 C e) x) (hn : t+x ≠ 0) :
    (survive86 C e t).testBit i = true := by
  have hh : x = 1-t ∨ x = 2-t ∨ x = 3-t ∨ x = 4-t := by
    clear hx
    revert x t
    decide
  unfold Has86 at hx
  rcases hh with rfl|rfl|rfl|rfl <;> simp [survive86, Nat.testBit_or, hx]

theorem mask_intersection86 {m i : ℕ} (hi : i < 5^8) (p : Fin m → ℕ)
    (h : ∀ e, (p e).testBit i = true) (l : List (Fin m)) :
    (l.foldr (fun e x => x &&& p e) (ones86 (5^8))).testBit i = true := by
  induction l with
  | nil => exact ones86_bit hi
  | cons e l ih => simp only [List.foldr_cons, Nat.testBit_and, ih, h, Bool.and_self]

def digitsFor (a b : Fin 6 → R5) (j : ℕ) :=
  if j % 2 = 0 then a ⟨2+j/2%4,by omega⟩ else b ⟨2+j/2%4,by omega⟩

theorem screen86_bit {m i : ℕ} (C : Fin 6 → Fin m → Fin 5)
    (a b : Fin 6 → R5) (hi : i < 5^8)
    (hd : ∀ j < 8, Has86 i (digit86 8 j) (digitsFor a b j))
    (hn : ∀ e, (∑ j, evalCode (a j) (b j) (C j e)) ≠ 0) :
    (screen86 C (a 0) (b 0) (a 1) (b 1)).testBit i = true := by
  apply mask_intersection86 hi
  intro e
  rw [tab86_eq]
  apply survive86_bit C e (add86_has
    (add86_has (signed86_has hi (a 2) (b 2) (hd 0 (by decide)) (hd 1 (by decide)) _)
      (signed86_has hi (a 3) (b 3) (hd 2 (by decide)) (hd 3 (by decide)) _))
    (add86_has (signed86_has hi (a 4) (b 4) (hd 4 (by decide)) (hd 5 (by decide)) _)
      (signed86_has hi (a 5) (b 5) (hd 6 (by decide)) (hd 7 (by decide)) _)))
  simpa [Fin.sum_univ_succ, add_assoc] using hn e

theorem sparse86_bit (p : Fin 6 → ℕ) (i : ℕ)
    (h : (Finset.univ.filter fun j => (p j).testBit i ≠ true).card ≤ 3) :
    (sparse86 p).testBit i = true := by
  simp only [sparse86, Nat.testBit_or, Nat.testBit_and]
  have aux : ∀ a b c d e f : Bool,
      (Finset.univ.filter fun j : Fin 6 => ![a,b,c,d,e,f] j ≠ true).card ≤ 3 →
      ((a && b && c) ||
       (a && b && d) ||
       (a && b && e) ||
       (a && b && f) ||
       (a && c && d) ||
       (a && c && e) ||
       (a && c && f) ||
       (a && d && e) ||
       (a && d && f) ||
       (a && e && f) ||
       (b && c && d) ||
       (b && c && e) ||
       (b && c && f) ||
       (b && d && e) ||
       (b && d && f) ||
       (b && e && f) ||
       (c && d && e) ||
       (c && d && f) ||
       (c && e && f) ||
       (d && e && f)) = true := by decide
  apply aux
  have he : ![(p 0).testBit i, (p 1).testBit i, (p 2).testBit i, (p 3).testBit i, (p 4).testBit i, (p 5).testBit i] = fun j => (p j).testBit i := by funext j; fin_cases j <;> rfl
  rw [he]; exact h

theorem silent86_bit {i : ℕ} (a b : Fin 6 → R5) (hi : i < 5^8)
    (hd : ∀ j < 8, Has86 i (digit86 8 j) (digitsFor a b j)) (j : Fin 6)
    (ha : a j = 0) (hb : b j = 0) :
    (silent86 (a 0) (b 0) (a 1) (b 1) j).testBit i = true := by
  have hh (l : ℕ) (hl : l < 8) (h : digitsFor a b l = 0) :
      (digit86 8 l 0).testBit i = true := h ▸ hd l hl
  fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, silent86, Matrix.cons_val_zero,
    Matrix.cons_val_one, Nat.testBit_and, Bool.and_eq_true] at *
  · simp [solid86, ha, hb]; exact ones86_bit hi
  · simp [solid86, ha, hb]; exact ones86_bit hi
  · change (digit86 8 0 0 &&& digit86 8 1 0).testBit _ = true
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hh 0 (by decide) ha, hh 1 (by decide) hb⟩
  · change (digit86 8 2 0 &&& digit86 8 3 0).testBit _ = true
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hh 2 (by decide) ha, hh 3 (by decide) hb⟩
  · change (digit86 8 4 0 &&& digit86 8 5 0).testBit _ = true
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hh 4 (by decide) ha, hh 5 (by decide) hb⟩
  · change (digit86 8 6 0 &&& digit86 8 7 0).testBit _ = true
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hh 6 (by decide) ha, hh 7 (by decide) hb⟩

/-- The three internal edge values in cyclic order uniquely determine the
three pair variables (2 is a unit). The outgoing values are their differences. -/
theorem antipodal_triangle (p q r x y z : R5)
    (hp : p = x-y) (hq : q = y-z) (hr : r = z-x) :
    (p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0) ↔
    (∃ a b c : R5, x = a+b ∧ y = b+c ∧ z = c+a ∧
      a^2 ≠ b^2 ∧ b^2 ≠ c^2 ∧ c^2 ≠ a^2) := by
  subst p q r
  have law : ∀ a b c : R5, ((a+b)-(b+c) ≠ 0 ∧ (b+c)-(c+a) ≠ 0 ∧
      (c+a)-(a+b) ≠ 0 ∧ a+b ≠ 0 ∧ b+c ≠ 0 ∧ c+a ≠ 0) ↔
      (a^2 ≠ b^2 ∧ b^2 ≠ c^2 ∧ c^2 ≠ a^2) := by decide
  constructor
  · intro h
    have solve : ∀ x y z : R5, ∃ a b c : R5, x=a+b ∧ y=b+c ∧ z=c+a := by decide
    obtain ⟨a,b,c,rfl,rfl,rfl⟩ := solve x y z
    exact ⟨a,b,c,rfl,rfl,rfl,(law a b c).mp h⟩
  · rintro ⟨a,b,c,rfl,rfl,rfl,h⟩
    exact (law a b c).mpr h

theorem evalCode_scale (u a b : R5) (c : Fin 5) :
    evalCode (u*a) (u*b) c = u * evalCode a b c := by
  fin_cases c <;> simp [evalCode]

theorem normalize86 (a : R5) : ∃ u : R5, u ≠ 0 ∧ (u*a = 0 ∨ u*a = 1) := by
  revert a; decide


/-- Actual ports of the triangle replacing Petersen vertex v.  Internal
edge i is directed from port i+1 to port i+2 (indices modulo three). -/
def tP10PortVertex (v : Fin 10) (i : Fin 3) : Fin 30 :=
  if i=0 then ⟨v.val,by omega⟩ else ⟨9+2*v.val+i.val,by omega⟩

def tP10TriInternal (v : Fin 10) (i : Fin 3) : Fin 45 :=
  ⟨15+3*v.val+i.val,by omega⟩

def tP10TriExt (v : Fin 10) (i : Fin 3) : Fin 45 :=
  (![![0,1,2],![0,3,4],![3,5,6],![5,7,8],![1,7,9],
     ![2,10,11],![4,12,13],![6,10,14],![8,11,12],![9,13,14]] :
      Fin 10 → Fin 3 → Fin 45) v i

def tP10TriExtOut (f : Fin 45 → R5) (v : Fin 10) (i : Fin 3) : R5 :=
  if tP10.src (tP10TriExt v i)=tP10PortVertex v i then
    f (tP10TriExt v i) else -f (tP10TriExt v i)

theorem tP10TriCertificate : ∀ (v : Fin 10) (i : Fin 3),
    Incident tP10 (tP10TriExt v i) (tP10PortVertex v i) ∧
    tP10.tgt (tP10TriInternal v (i+1))=tP10PortVertex v i ∧
    tP10.src (tP10TriInternal v (i+2))=tP10PortVertex v i ∧
    tP10TriExt v i≠tP10TriInternal v (i+1) ∧
    tP10TriExt v i≠tP10TriInternal v (i+2) ∧
    tP10TriInternal v (i+1)≠tP10TriInternal v (i+2) ∧
    Finset.univ.filter (fun e => Incident tP10 e (tP10PortVertex v i)) =
      {tP10TriExt v i,tP10TriInternal v (i+1),tP10TriInternal v (i+2)} := by decide

theorem tP10TriExtOut_nz (f : Fin 45 → R5) (v : Fin 10) (i : Fin 3) :
    tP10TriExtOut f v i ≠ 0 ↔ f (tP10TriExt v i) ≠ 0 := by
  unfold tP10TriExtOut
  split <;> simp

/-- Native discrete divergence, checked on every actual tP10 triangle. -/
theorem tP10TriKirchhoff (f : Fin 45 → R5) (h : Flow tP10 f)
    (v : Fin 10) (i : Fin 3) :
    tP10TriExtOut f v i =
      f (tP10TriInternal v (i+1)) - f (tP10TriInternal v (i+2)) := by
  obtain ⟨he,hin,hout,h1,h2,h3,hstar⟩ := tP10TriCertificate v i
  let w := tP10PortVertex v i
  let e := tP10TriExt v i
  let a := tP10TriInternal v (i+1)
  let b := tP10TriInternal v (i+2)
  let q (e : Fin 45) := (if tP10.src e=w then f e else 0) - (if tP10.tgt e=w then f e else 0)
  have hsum : (∑ x ∈ ({e,a,b}:Finset (Fin 45)), q x) = ∑ x, q x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have hn : ¬ Incident tP10 x w := by
      intro hh
      have hm : x∈Finset.univ.filter (fun y=>Incident tP10 y w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩
      rw [show Finset.univ.filter (fun y=>Incident tP10 y w)={e,a,b} from hstar] at hm
      exact hx hm
    simp [q,show tP10.src x≠w from fun h=>hn (Or.inl h),
      show tP10.tgt x≠w from fun h=>hn (Or.inr h)]
  have hv : (∑ x,q x)=0 := h w
  rw [← hsum,Finset.sum_insert (show e∉({a,b}:Finset (Fin 45)) by simp [h1,h2,e,a,b]),
    Finset.sum_insert (show a∉({b}:Finset (Fin 45)) by simpa [a,b] using h3),
      Finset.sum_singleton] at hv
  have hqext : q e=tP10TriExtOut f v i := by
    rcases he with hs|ht
    · have hn : tP10.tgt e≠w := fun hh=>tP10.loopless e (hs.trans hh.symm)
      simp [q,tP10TriExtOut,e,w,hs,hn]
    · have hn : tP10.src e≠w := fun hh=>tP10.loopless e (hh.trans ht.symm)
      simp [q,tP10TriExtOut,e,w,ht,hn]
  have hqin : q a=-f a := by
    have hn : tP10.src a≠w := fun hh=>tP10.loopless a (hh.trans hin.symm)
    simp [q,show tP10.tgt a=w from hin,hn]
  have hqout : q b=f b := by
    have hn : tP10.tgt b≠w := fun hh=>tP10.loopless b (hout.trans hh.symm)
    simp [q,show tP10.src b=w from hout,hn]
  rw [hqext,hqin,hqout] at hv
  change tP10TriExtOut f v i=f a-f b
  linear_combination hv

/-- Actual six-edge nonvanishing iff the three internal pair variables
have pairwise distinct squares. No proxy or unverified orientation signs. -/
theorem tP10_triangle_antipodal (f : Fin 45 → R5) (h : Flow tP10 f) (v : Fin 10) :
    (∀ i : Fin 3, f (tP10TriExt v i)≠0 ∧ f (tP10TriInternal v i)≠0) ↔
    (∃ a b c : R5,
      f (tP10TriInternal v 1)=a+b ∧ f (tP10TriInternal v 2)=b+c ∧
      f (tP10TriInternal v 0)=c+a ∧
      a^2≠b^2 ∧ b^2≠c^2 ∧ c^2≠a^2) := by
  have hp := tP10TriKirchhoff f h v 0
  have hq := tP10TriKirchhoff f h v 1
  have hr := tP10TriKirchhoff f h v 2
  change tP10TriExtOut f v 0=f (tP10TriInternal v 1)-f (tP10TriInternal v 2) at hp
  change tP10TriExtOut f v 1=f (tP10TriInternal v 2)-f (tP10TriInternal v 0) at hq
  change tP10TriExtOut f v 2=f (tP10TriInternal v 0)-f (tP10TriInternal v 1) at hr
  rw [← antipodal_triangle _ _ _ _ _ _ hp hq hr]
  constructor
  · intro hh
    exact ⟨(tP10TriExtOut_nz f v 0).mpr (hh 0).1,
      (tP10TriExtOut_nz f v 1).mpr (hh 1).1,
      (tP10TriExtOut_nz f v 2).mpr (hh 2).1,(hh 1).2,(hh 2).2,(hh 0).2⟩
  · rintro ⟨hp,hq,hr,hx,hy,hz⟩ i
    fin_cases i
    · exact ⟨(tP10TriExtOut_nz f v 0).mp hp,hz⟩
    · exact ⟨(tP10TriExtOut_nz f v 1).mp hq,hx⟩
    · exact ⟨(tP10TriExtOut_nz f v 2).mp hr,hy⟩


/-- Canonical ordering of an arbitrary witness. The permutation acts on
both matching and current slots. No assumption about distinct input rows. -/
theorem canonical86 {n m : ℕ} (G : CubicMultiGraph (Fin n) (Fin m))
    (M : Fin 6 → Finset (Fin m)) (C : Fin 6 → Fin m → Fin 5)
    (hu : ∀ L, BFCover G L → ∃ π : Equiv.Perm (Fin 6), L = M ∘ π)
    (hr : ∀ i f, ComplementSupported G (M i) f →
      ∃ a b : R5, (f=0 → a=0 ∧ b=0) ∧ ∀ e, f e=evalCode a b (C i e))
    {k : ℕ} (h : ActiveComplementWitness G k) :
    ∃ a b : Fin 6 → R5, (a 0 = 0 ∨ a 0 = 1) ∧
      (Finset.univ.filter fun j => ¬ (a j = 0 ∧ b j = 0)).card ≤ k ∧
      ∀ e, (∑ j, evalCode (a j) (b j) (C j e)) ≠ 0 := by
  obtain ⟨L,f,hL,hf,hk,hn⟩ := h
  obtain ⟨π,rfl⟩ := hu L hL
  have hs (j : Fin 6) := hr j (f (π.symm j)) (by simpa using hf (π.symm j))
  choose a b hab using hs
  obtain ⟨u,hunit,hfirst⟩ := normalize86 (a 0)
  refine ⟨fun j => u*a j, fun j => u*b j, hfirst, ?_, ?_⟩
  · rw [← slots_count f π.symm] at hk
    apply le_trans (Finset.card_le_card _) hk
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, fun hz => hj.2 ?_⟩
    obtain ⟨ha,hb⟩ := (hab j).1 hz
    simp [ha,hb]
  · intro e
    have hn' := ((slots_nowhereZero_iff G f π.symm).mpr hn).2 e
    simp_rw [evalCode_scale, ← fun j => (hab j).2 e]
    rw [← Finset.mul_sum]
    exact (show ∀ a b : R5, a ≠ 0 → b ≠ 0 → a*b ≠ 0 by decide) _ _ hunit hn'

theorem g22_not_activeThree : ¬ ActiveComplementWitness g22 3 := by
  intro h
  obtain ⟨a,b,hfirst,hk,hn⟩ := canonical86 g22 g22Cover g22Code g22_unique g22_row h
  obtain ⟨i,hi,hd⟩ := digit86_exists (digitsFor a b) 8
  have he := screen86_bit g22Code a b hi hd hn
  have hm := sparse86_bit (silent86 (a 0) (b 0) (a 1) (b 1)) i (by
    apply le_trans (Finset.card_le_card _) hk
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, fun hz => hj.2 (silent86_bit a b hi hd j hz.1 hz.2)⟩)
  have hz : screen86 g22Code (a 0) (b 0) (a 1) (b 1) &&&
      sparse86 (silent86 (a 0) (b 0) (a 1) (b 1)) = 0 := by
    rcases hfirst with h0|h1
    · rw [h0]; exact (sparse_sieve _ _ _).1
    · rw [h1]; exact (sparse_sieve _ _ _).2
  have ht := congrArg (fun x : ℕ => x.testBit i) hz
  simp [Nat.testBit_and, he, hm] at ht

theorem tP10_no_activeComplementWitness (k : ℕ) :
    ¬ ActiveComplementWitness tP10 k := by
  intro h
  obtain ⟨a,b,hfirst,_,hn⟩ := canonical86 tP10 tP10Cover tP10Code tP10_unique tP10_row h
  obtain ⟨i,hi,hd⟩ := digit86_exists (digitsFor a b) 8
  have he := screen86_bit tP10Code a b hi hd hn
  have hz : screen86 tP10Code (a 0) (b 0) (a 1) (b 1) = 0 := by
    rcases hfirst with h0|h1
    · rw [h0]; exact (truncation_sieve _ _ _).1
    · rw [h1]; exact (truncation_sieve _ _ _).2
  rw [hz] at he
  simp at he

theorem threeComplementCurrentLaw_refuted :
    ¬ ThreeComplementCurrent.ThreeComplementCurrentLaw.{0,0} :=
  fun h => g22_not_activeThree (h _ _ g22 g22_bridgeless)

theorem allBudget_complementCurrentLaw_refuted (k : ℕ) :
    ¬ ThreeComplementCurrent.ComplementCurrentLaw.{0,0} k :=
  fun h => tP10_no_activeComplementWitness k (h _ _ tP10 tP10_bridgeless)

theorem campaign_complementCurrentLaw_refuted (k : ℕ) :
    ¬ CampaignXXVIII.ComplementCurrentLaw.{0,0} k :=
  mt (standalone_complementCurrentLaw_iff_frozen k).mpr (allBudget_complementCurrentLaw_refuted k)

theorem campaign_three_refuted : ¬ CampaignXXVIII.ComplementCurrentLaw.{0,0} 3 :=
  campaign_complementCurrentLaw_refuted 3

end NextRiemannChallenge.ThreeComplementCurrentRefutation
