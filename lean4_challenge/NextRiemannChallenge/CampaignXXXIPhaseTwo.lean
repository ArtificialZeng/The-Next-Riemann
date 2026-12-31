module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.CampaignXXXIPhaseOne
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.CampaignXXXIPhaseTwo
open NextRiemannChallenge.CampaignXXXI
universe u v w z

section Parity
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MultiGraph V E)

/-- Loops count twice. -/
def degree90 (x : V) : ℕ :=
  (Finset.univ.filter (fun i => G.src i = x)).card +
  (Finset.univ.filter (fun i => G.dst i = x)).card

def Eulerian90 : Prop := ∀ x, Even (degree90 G x)

omit [Fintype V] in
theorem eulerian_mod : Eulerian90 G ↔ ModularNZ G 2 (fun _ => 1) := by
  have aux (a : E → V) (v : V) :
      (∑ e : E, if a e = v then (1 : ZMod 2) else 0) =
      ((Finset.univ.filter fun e => a e = v).card : ZMod 2) := by
    rw [← Finset.sum_filter]
    simp
  have heaux (x : V) : Even (degree90 G x) ↔ divAt G (fun _ => (1 : ZMod 2)) x = 0 := by
    rw [← ZMod.natCast_eq_zero_iff_even, degree90, Nat.cast_add,
      divAt, aux, aux]
    generalize ((Finset.univ.filter fun i => G.src i = x).card : ZMod 2) = a
    generalize ((Finset.univ.filter fun i => G.dst i = x).card : ZMod 2) = b
    exact (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a - b = 0) a b
  exact ⟨fun h => ⟨fun x => (heaux x).mp (h x),fun _ => one_ne_zero⟩,
    fun h x => (heaux x).mpr (h.1 x)⟩

theorem eulerian_iff_nz2 : Eulerian90 G ↔ ∃ f, IsNZFlow G 2 f := by
  rw [eulerian_mod]
  constructor
  · intro h
    obtain ⟨f,hf,-⟩ := modular_lift G _ h
    exact ⟨f,hf⟩
  rintro ⟨f,hf⟩
  have h := reduceNZ hf
  have he : (fun i => (f i : ZMod 2)) = fun _ => 1 := by
    funext i
    exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (h.2 i)
  rw [he] at h
  exact h

theorem eulerian_localized (h : Eulerian90 G) :
    ∃ f, Localized G f ∧ ∀ e, |f e| = 1 := by
  obtain ⟨f,hf⟩ := (eulerian_iff_nz2 G).mp h
  exact ⟨f,⟨⟨hf.1,fun i => by have := hf.2 i; omega⟩,fun i _ => by have := hf.2 i; omega⟩,
    fun i => by have := hf.2 i; omega⟩

theorem eulerian_bridgeless (h : Eulerian90 G) : Bridgeless G := by
  obtain ⟨_,hf⟩ := (eulerian_iff_nz2 G).mp h
  exact nz_bridgeless hf
end Parity

section TwoCut
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MultiGraph V E) (e d : E)

omit [Fintype V] in
theorem cut_mem90 (S : Finset V) (a : E) :
    a ∈ cutEdges G S ↔ ¬ (G.src a ∈ S ↔ G.dst a ∈ S) :=
  ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

/-- Contract the edge to its target. Keep its index as a harmless loop.
    The vertex type actually shrinks. -/
def shrink (h : G.src e ≠ G.dst e) (x : V) : {v // v ≠ G.src e} :=
  if hx : x = G.src e then ⟨G.dst e,h.symm⟩ else ⟨x,hx⟩

def contract90 (h : G.src e ≠ G.dst e) : MultiGraph {v // v ≠ G.src e} E :=
  ⟨shrink G e h ∘ G.src, shrink G e h ∘ G.dst⟩

variable (h : G.src e ≠ G.dst e)

omit [Fintype V] [Fintype E] in
theorem contract_loop : (contract90 G e h).src e = (contract90 G e h).dst e := by
  simp [contract90,shrink,h.symm]

omit [Fintype E] in
theorem contract_smaller :
    Fintype.card {v // v ≠ G.src e} < Fintype.card V :=
  Fintype.card_subtype_lt (x := G.src e) (by simp)

def pullShore (A : Finset {v // v ≠ G.src e}) : Finset V :=
  Finset.univ.filter fun x => shrink G e h x ∈ A

theorem pull_cut (A : Finset {v // v ≠ G.src e}) :
    cutEdges G (pullShore G e h A) = cutEdges (contract90 G e h) A := by
  ext i
  simp only [cut_mem90, pullShore, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem contract_bridgeless (hb : Bridgeless G) : Bridgeless (contract90 G e h) := by
  intro A hn
  rw [← pull_cut] at hn ⊢
  exact hb _ hn

theorem contract_small_back (a : E) (ha : InSmallCut (contract90 G e h) a) :
    InSmallCut G a := by
  obtain ⟨A,ha,hc⟩ := ha
  exact ⟨pullShore G e h A, by rwa [pull_cut], by rwa [pull_cut]⟩

theorem push_cut (S : Finset V) (he : e ∉ cutEdges G S) :
    ∃ A, cutEdges (contract90 G e h) A = cutEdges G S := by
  have heq := not_not.mp (mt (cut_mem90 G S e).mpr he)
  let A := Finset.univ.filter (fun i : {v // v ≠ G.src e} => i.val ∈ S)
  refine ⟨A, ?_⟩
  rw [← pull_cut]
  suffices pullShore G e h A = S by rw [this]
  ext v
  by_cases hv : v = G.src e
  · subst v; simp [pullShore,A,shrink,heq]
  · simp [pullShore,A,shrink,hv]

variable [DecidableEq E]

/- Switch shores on the given bond. Other than the mate, a cut witness
    survives contraction without increasing its cardinality. -/
omit [Fintype V] in
theorem switch_bond (S T : Finset V) (hc : cutEdges G T = {e,d})
    (he : e ∈ cutEdges G S) :
    ∃ U, e ∉ cutEdges G U ∧ (cutEdges G U).card ≤ (cutEdges G S).card ∧
      ∀ a, a ≠ e → a ≠ d → (a ∈ cutEdges G U ↔ a ∈ cutEdges G S) := by
  let U := (S \ T) ∪ (T \ S)
  have hh (a : E) : a ∈ cutEdges G U ↔ ¬ (a ∈ cutEdges G S ↔ a ∈ cutEdges G T) := by
    simp only [cut_mem90,U,Finset.mem_union,Finset.mem_sdiff]
    tauto
  have hn : e ∉ cutEdges G U := by simp [hh,hc,he]
  have hsame (a : E) (ha : a ≠ e) (hd : a ≠ d) :
      a ∈ cutEdges G U ↔ a ∈ cutEdges G S := by simp [hh,hc,ha,hd]
  refine ⟨U,hn,?_,hsame⟩
  have sub : cutEdges G U ⊆ insert d ((cutEdges G S).erase e) := by
    intro a ha
    by_cases h1 : a = e
    · exact (hn (h1 ▸ ha)).elim
    by_cases h2 : a = d
    · exact Finset.mem_insert.mpr (.inl h2)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h1,(hsame a h1 h2).mp ha⟩)
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_insert_le d ((cutEdges G S).erase e)
  have h3 := Finset.card_erase_add_one he
  omega

theorem contract_small_iff (T : Finset V) (hc : cutEdges G T = {e,d})
    (a : E) (ha : a ≠ e) (hd : a ≠ d) :
    InSmallCut (contract90 G e h) a ↔ InSmallCut G a := by
  refine ⟨contract_small_back G e h a, ?_⟩
  rintro ⟨S,hs,hsz⟩
  by_cases he : e ∈ cutEdges G S
  · obtain ⟨U,hn,hu,hm⟩ := switch_bond G e d S T hc he
    obtain ⟨A,hA⟩ := push_cut G e h U hn
    exact ⟨A,by rw [hA]; exact (hm a ha hd).mpr hs,by rw [hA]; omega⟩
  · obtain ⟨A,hA⟩ := push_cut G e h S he
    exact ⟨A,by rwa [hA],by rwa [hA]⟩

omit [DecidableEq E] in
theorem contract_div (f : E → ℤ) (v : {x // x ≠ G.src e}) :
    divAt (contract90 G e h) f v = ∑ x ∈ pullShore G e h {v}, divAt G f x := by
  rw [flux_sum]
  simpa only [pullShore,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.sum_singleton,Finset.mem_singleton,fluxTerm,contract90,Function.comp_apply] using
    (flux_sum (contract90 G e h) f {v})

omit [DecidableEq E] in
theorem contract_push_flow (f : E → ℤ) (hf : IsKirchhoffFlow G f) :
    IsKirchhoffFlow (contract90 G e h) f := by
  intro v
  rw [contract_div]
  exact Finset.sum_eq_zero fun x _ => hf x

theorem contract_lift_flow (f : E → ℤ) (hf : IsKirchhoffFlow (contract90 G e h) f) :
    ∃ g, IsKirchhoffFlow G g ∧ ∀ i, i ≠ e → g i = f i := by
  let g := fun i => f i + if e = i then -divAt G f (G.src e) else 0
  have go (v : V) (hv : v ≠ G.dst e) : divAt G g v = 0 := by
    unfold g
    rw [div_bump]
    by_cases ha : v = G.src e
    · subst v; simp [h.symm]
    have hp : pullShore G e h {⟨v,ha⟩} = {v} := by
      ext x
      by_cases hx : x = G.src e
      · subst x; simp [pullShore,shrink,hv.symm,Ne.symm ha]
      · simp [pullShore,shrink,hx]
    have hz := hf ⟨v,ha⟩
    rw [contract_div, hp,Finset.sum_singleton] at hz
    simp [Ne.symm ha,hv.symm,hz]
  refine ⟨g,?_, fun i hi => by simp [g,hi.symm]⟩
  intro v
  by_cases hv : v = G.dst e
  · subst v
    rw [← div_zero_total G g]
    exact (Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) (fun i _ hi => go i hi)).symm
  exact go v hv

omit [Fintype V] in
theorem two_cut_magnitude (T : Finset V) (hc : cutEdges G T = {e,d}) (hne : e ≠ d)
    (g : E → ℤ) (hg : IsKirchhoffFlow G g) : |g e| = |g d| := by
  have hz := flux_sum G g T
  have hz0 : ∑ v ∈ T, divAt G g v = 0 := Finset.sum_eq_zero fun i _ => hg i
  have hz1 : (∑ i ∈ cutEdges G T, fluxTerm G T i (g i)) = 0 := by
    rw [←hz0,hz]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [cut_mem90,not_not] at hi
    simp [fluxTerm,hi]
  have aux (i : E) (hi : i ∈ cutEdges G T) : |fluxTerm G T i (g i)| = |g i| := by
    rw [cut_mem90] at hi
    unfold fluxTerm
    split_ifs <;> first | tauto | simp
  have a := aux e (by simp [hc])
  have b := aux d (by simp [hc])
  rw [hc,Finset.sum_pair hne] at hz1
  rw [←a,←b,eq_neg_of_add_eq_zero_left hz1,abs_neg]

/-- The contracted occurrence is a loop; the mate inherits its old cap. -/
def MateLocalized (H : MultiGraph V E) (mate loop : E) (f : E → ℤ) : Prop :=
  IsNZFlow H 5 f ∧ ∀ a, a ≠ loop → a ≠ mate → ¬ InSmallCut H a → |f a| ≤ 2

theorem two_cut_exact (T : Finset V) (hc : cutEdges G T = {e,d}) (hne : e ≠ d) :
    (∃ g, Localized G g) ↔ ∃ f, MateLocalized (contract90 G e h) d e f := by
  have he : InSmallCut G e := ⟨T,by simp [hc],by simp [hc,hne]⟩
  have hd : InSmallCut G d := ⟨T,by simp [hc],by simp [hc,hne]⟩
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g,⟨contract_push_flow G e h g hg.1.1,hg.1.2⟩,?_⟩
    intro a ha had hp
    exact hg.2 a (mt (contract_small_iff G e d h T hc a ha had).mpr hp)
  rintro ⟨f,hf⟩
  obtain ⟨g,hg,hi⟩ := contract_lift_flow G e h f hf.1.1
  have heq := two_cut_magnitude G e d T hc hne g hg
  refine ⟨g,⟨hg,?_⟩,?_⟩
  · intro a
    by_cases ha : a = e
    · rw [ha,heq,hi d hne.symm]
      exact hf.1.2 d
    rw [hi a ha]; exact hf.1.2 a
  intro a hp
  have ha : a ≠ e := by rintro rfl; contradiction
  have had : a ≠ d := by rintro rfl; contradiction
  rw [hi a ha]
  exact hf.2 a ha had (mt (contract_small_back G e h a) hp)

theorem two_cut_reduction (T : Finset V) (hc : cutEdges G T = {e,d}) (hne : e ≠ d)
    (hf : ∃ f, Localized (contract90 G e h) f) : ∃ g, Localized G g := by
  obtain ⟨f,hf⟩ := hf
  exact (two_cut_exact G e d h T hc hne).mpr ⟨f,hf.1,fun a _ _ => hf.2 a⟩


/-- If the only crossing index were e, switching the two-cut would leave d alone. -/
theorem two_cut_bridgeless_iff (T : Finset V) (hc : cutEdges G T = {e,d}) (hne : e ≠ d) :
    Bridgeless G ↔ Bridgeless (contract90 G e h) := by
  refine ⟨contract_bridgeless G e h,?_⟩
  intro hb S hs
  by_cases he : e ∈ cutEdges G S
  · by_contra! hl
    have lone : ∀ i : E, i ∈ cutEdges G S ↔ i = e := by
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show (cutEdges G S).card = 1 by
        have := Finset.card_pos.mpr hs; omega)
      simp [hx] at he
      simp [hx,he]
    let U := (S \ T) ∪ (T \ S)
    have hu : cutEdges G U = {d} := by
      ext i
      have eq : i ∈ cutEdges G U ↔ ¬ (i ∈ cutEdges G S ↔ i ∈ cutEdges G T) := by
        simp only [cut_mem90,U,Finset.mem_union,Finset.mem_sdiff]
        tauto
      rw [eq,lone,hc]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      grind
    obtain ⟨A,hA⟩ := push_cut G e h U (by simp [hu,hne])
    have := hb A ⟨d,by simp [hA,hu]⟩
    simp [hA,hu] at this
  obtain ⟨A,hA⟩ := push_cut G e h S he
  rw [←hA] at hs ⊢
  exact hb A hs
end TwoCut

/-- Empty cuts are ignored as in Phase 1. No global connectivity premise. -/
def ThreeCutTest : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph V E), CutBound G 3 → ∃ f, Localized G f

theorem reduction_to_three_cuts : CutLocalizedFiveFlow.{u,v} ↔ ThreeCutTest.{u,v} := by
  classical
  constructor
  · intro h V E _ _ _ G hg
    exact h V E G (fun S hn => le_trans (by decide : 2 ≤ 3) (hg S hn))
  intro h
  suffices hcard : ∀ n : ℕ, ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E]
      [DecidableEq V] (G : MultiGraph V E), Fintype.card V = n → Bridgeless G → ∃ f, Localized G f by
    intro V E _ _ _ G hb
    exact hcard _ V E G rfl hb
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V E _ _ _ G hn hb
    by_cases ht : CutBound G 3
    · exact h V E G ht
    unfold CutBound at ht
    push Not at ht
    obtain ⟨T,ht,hlt⟩ := ht
    have hc : (cutEdges G T).card = 2 := by have := hb T ht; omega
    obtain ⟨e,d,hne,he⟩ := Finset.card_eq_two.mp hc
    have he0 : e ∈ cutEdges G T := by simp [he]
    have hxy : G.src e ≠ G.dst e := by
      rw [cut_mem90] at he0
      intro hx
      exact he0 (by rw [hx])
    apply two_cut_reduction G e d hxy T he hne
    have hlt' := contract_smaller G e
    rw [hn] at hlt'
    exact ih _ hlt' _ E (contract90 G e hxy) rfl (contract_bridgeless G e hxy hb)

section Flip
/-- Subdivide a single occurrence of the five-edge dipole. -/
def flip90 : MultiGraph (Fin 3) (Fin 6) :=
  ⟨![0,0,2,2,2,2], ![1,2,1,1,1,1]⟩

theorem flip90_ne : flip90.src 0 ≠ flip90.dst 0 := by decide

def after90 := contract90 flip90 0 flip90_ne

theorem flip90_cut : cutEdges flip90 {0} = {0,1} := by decide

theorem flip90_high : Localized flip90 ![4,-4,-1,-1,-1,-1] := by
  constructor
  · constructor
    · intro v; fin_cases v <;> decide
    · intro i; fin_cases i <;> decide
  intro i hi
  have he : i ∉ cutEdges flip90 {0} := fun hm => hi ⟨{0},hm,by decide⟩
  fin_cases i <;> first | decide | exact (he (by decide)).elim

theorem flip90_four : FourEdgeConnected after90 := by
  intro S hs
  have hc : ∀ i : Fin 6, i ≠ 0 →
      ((after90.src i = after90.src 1 ∧ after90.dst i = after90.dst 1) ∨
       (after90.src i = after90.dst 1 ∧ after90.dst i = after90.src 1)) := by decide
  have hsame (i : Fin 6) (hi : i ≠ 0) :
      i ∈ cutEdges after90 S ↔ 1 ∈ cutEdges after90 S := by
    rw [cut_mem90,cut_mem90]
    rcases hc i hi with h|h <;> rw [h.1,h.2]; tauto
  obtain ⟨a,ha⟩ := hs
  have hn : a ≠ 0 := by
    rintro rfl
    rw [cut_mem90] at ha
    exact ha (by unfold after90; rw [contract_loop])
  have sub : (Finset.univ.erase (0 : Fin 6)) ⊆ cutEdges after90 S :=
    fun i hi => (hsame i (Finset.mem_erase.mp hi).1).mpr ((hsame a hn).mp ha)
  exact le_trans (by decide : 4 ≤ (Finset.univ.erase (0 : Fin 6)).card) (Finset.card_le_card sub)

theorem mate_flip_obstruction :
    Bridgeless flip90 ∧ InSmallCut flip90 1 ∧ ¬ InSmallCut after90 1 ∧
    (∃ f, Localized flip90 f ∧ ¬ ∃ g, Localized after90 g ∧ g 1 = f 1) ∧
    (∃ g, Localized after90 g) := by
  refine ⟨nz_bridgeless flip90_high.1,⟨{0},by decide,by decide⟩,
    four_iff_no_small.mp flip90_four 1,⟨_,flip90_high,?_⟩,?_⟩
  · rintro ⟨g,hg,hv⟩
    have := hg.2 1 (four_iff_no_small.mp flip90_four 1)
    rw [hv] at this
    exact (by decide : ¬ |(![4,-4,-1,-1,-1,-1] : Fin 6 → ℤ) 1| ≤ 2) this
  · refine ⟨![1,1,1,1,1,-2],(localized_iff_three flip90_four _).mpr ⟨?_,?_⟩⟩
    · intro x
      obtain ⟨x,hx⟩ := x
      fin_cases x
      · exact (hx rfl).elim
      · decide +revert
      · decide +revert
    · intro e; fin_cases e <;> decide
end Flip

section Interfaces
variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V]
variable (G : MultiGraph V E)

/-- Signed demand on the full vertex set. Zero padding makes the internal
    conservation constraints automatic at a successful join. -/
def Boundary90 (A : Finset E) (b : V → ℤ) : Prop :=
  ∃ f : E → ℤ, divAt G f = b ∧ (∀ e, e ∉ A → f e = 0) ∧
    ∀ e ∈ A, 1 ≤ |f e| ∧ |f e| ≤ edgeLimit G e

theorem div_add90 (f g : E → ℤ) :
    divAt G (f + g) = divAt G f + divAt G g := by
  funext v
  have aux (a : E → V) :
      (∑ e, if a e = v then (f+g) e else 0) =
      (∑ e, if a e = v then f e else 0) + ∑ e, if a e = v then g e else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by by_cases h : a i = v <;> simp [h]
  simp only [Pi.add_apply,divAt] at ⊢
  simp only [Pi.add_apply] at aux
  rw [aux,aux]
  ring

theorem edgewise90 (f : E → ℤ) :
    Localized G f ↔ IsKirchhoffFlow G f ∧ ∀ e, 1 ≤ |f e| ∧ |f e| ≤ edgeLimit G e := by
  constructor
  · intro h
    refine ⟨h.1.1,fun e => ⟨(h.1.2 e).1,?_⟩⟩
    unfold edgeLimit
    split
    · have := (h.1.2 e).2; omega
    · exact h.2 e (by assumption)
  rintro ⟨h,hf⟩
  refine ⟨⟨h,fun e => ⟨(hf e).1,?_⟩⟩, fun e he => ?_⟩
  · have := (hf e).2
    have := (limit_bounds G e).2
    omega
  simpa [edgeLimit,he] using (hf e).2

theorem signed_interface_iff [DecidableEq E] (A : Finset E) :
    (∃ f, Localized G f) ↔ ∃ b, Boundary90 G A b ∧ Boundary90 G Aᶜ (-b) := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨hk,he⟩ := (edgewise90 G f).mp hf
    let a := fun i => if i ∈ A then f i else 0
    let c := fun i => if i ∈ A then 0 else f i
    have hadd : a + c = f := by ext i; by_cases hi : i ∈ A <;> simp [a,c,hi]
    have hz : divAt G (a+c) = 0 := by rw [hadd]; exact funext hk
    rw [div_add90] at hz
    refine ⟨divAt G a,⟨a,rfl,fun i hi => by simp [a,hi],?_⟩,
      ⟨c,eq_neg_of_add_eq_zero_right hz,?_,?_⟩⟩
    · intro i hi; simpa [a,hi] using he i
    · intro i hi; simp at hi; simp [c,hi]
    · intro i hi; simp at hi; simpa [c,hi] using he i
  rintro ⟨b,⟨a,ha,h0,he⟩,⟨c,hc,h1,hf⟩⟩
  refine ⟨a+c,(edgewise90 G _).mpr ⟨?_,?_⟩⟩
  · intro v; rw [div_add90,ha,hc,add_neg_cancel]; rfl
  intro i
  by_cases hi : i ∈ A
  · simpa [h1 i (by simp [hi])] using he i hi
  · simpa [h0 i hi] using hf i (by simpa using hi)

open scoped Classical in
def Carry90 (q : E → ZMod 3) (t : E → ℤ) : Prop :=
  ∀ e, if residueRep q e = 0 then InSmallCut G e ∧ (t e = -1 ∨ t e = 1)
    else if InSmallCut G e then residueRep q e - 2 ≤ t e ∧ t e ≤ residueRep q e
    else 0 ≤ t e ∧ t e ≤ 1

theorem carry90_iff (q : E → ZMod 3) (t : E → ℤ) :
    Carry90 G q t ↔ ∀ e, 1 ≤ |correction q t e| ∧ |correction q t e| ≤ edgeLimit G e := by
  classical
  unfold Carry90
  apply forall_congr'
  intro e
  have h : 0 ≤ residueRep q e ∧ residueRep q e < 3 := by
    have := (q e).val_lt
    unfold residueRep; omega
  simp only [edgeLimit,correction,abs_eq_max_neg,Nat.cast_ofNat]
  by_cases he : InSmallCut G e <;> simp only [he,ite_true,ite_false,true_and,false_and] <;> split_ifs <;>
    first | omega | exact ⟨False.elim, fun hbad => by omega⟩

/-- With the residues fixed, the only noninterval choices are the signs
    of the flexible zero residues. -/
theorem mod_three_interface (q : E → ZMod 3) :
    (∃ f, Localized G f ∧ ∀ e, (f e : ZMod 3) = q e) ↔
    ∃ t, Carry90 G q t ∧ ∀ v, divAt G (residueRep q) v = 3 * divAt G t v := by
  constructor
  · rintro ⟨f,hf,hh⟩
    have hd (e : E) : (3 : ℤ) ∣ residueRep q e - f e := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      simp [residueRep,hh]
    choose t ht using hd
    have eq : correction q t = f := by
      funext i; have := ht i; unfold correction; omega
    rw [←eq,edgewise90] at hf
    refine ⟨t,(carry90_iff G q t).mpr hf.2,fun v => ?_⟩
    have hv := hf.1 v
    rw [correction_div] at hv
    omega
  rintro ⟨t,ht,hb⟩
  refine ⟨correction q t,(edgewise90 G _).mpr ⟨?_,(carry90_iff G q t).mp ht⟩,correction_cast q t⟩
  intro v
  rw [correction_div,hb]; norm_num

def star90 : MultiGraph (Fin 4) (Fin 8) :=
  ⟨![0,0,0,1,1,1,2,3],![1,2,3,2,2,2,3,1]⟩
def starResidue : Fin 8 → ZMod 3 := ![0,0,0,1,1,2,1,1]

theorem star90_positive : Localized star90 ![1,1,-2,1,1,-2,1,-1] := by
  constructor
  · constructor
    · intro v; fin_cases v <;> decide
    · intro i; fin_cases i <;> decide
  · intro i _; fin_cases i <;> decide

theorem star90_residue :
    (∀ x, divAt star90 starResidue x = 0) ∧
    (∀ i, starResidue i = 0 ↔ i ∈ cutEdges star90 {0}) ∧
    (∀ i, ¬ InSmallCut star90 i → starResidue i ≠ 0) := by
  have ht : ∀ i, starResidue i = 0 ↔ i ∈ cutEdges star90 {0} := by decide
  exact ⟨by intro x; fin_cases x <;> decide,ht,
    fun i hi hz => hi ⟨{0},(ht i).mp hz,by decide⟩⟩

theorem star90_no_lift : ¬ ∃ f, Localized star90 f ∧ ∀ i, (f i : ZMod 3) = starResidue i := by
  rintro ⟨f,hf,he⟩
  have aux (i : Fin 8) (hi : starResidue i = 0) : f i = 3 ∨ f i = -3 := by
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (f i) 3).mp ((he i).trans hi)
    have h1 := hf.1.2 i
    rw [abs_eq_max_neg] at h1
    norm_num at hd
    omega
  have h0 := aux 0 (by decide)
  have h1 := aux 1 (by decide)
  have h2 := aux 2 (by decide)
  have hv := hf.1.1 0
  norm_num [divAt,star90,Fin.sum_univ_succ] at hv
  omega
end Interfaces

section OddTerminals
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : MultiGraph V E)

/-- The signed unit orientation problem with prescribed divergence.
    Parity translates the symmetric unit box into an integral binary box. -/
theorem sign_orientation90 (b : V → ℤ) (hb : ∑ v, b v = 0)
    (hp : ∀ v, Even (b v + divAt G (fun _ => (1 : ℤ)) v))
    (hc : ∀ S : Finset V, ∑ v ∈ S, b v ≤ ((cutEdges G S).card : ℤ)) :
    ∃ g : E → ℤ, (∀ e, |g e| = 1) ∧ ∀ x, divAt G g x = b x := by
  classical
  let one : E → ℤ := fun _ => 1
  choose d hd using hp
  have hd' (S : Finset V) :
      ∑ v ∈ S, b v + ∑ v ∈ S, divAt G one v = 2 * ∑ v ∈ S, d v := by
    rw [← Finset.sum_add_distrib, two_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => hd v
  have hz : ∑ v, d v = 0 := by
    have ht := hd' Finset.univ
    rw [hb,div_zero_total] at ht
    omega
  have hu (S : Finset V) :
      2 * ∑ e, upperFlux G (fun _ => 0) one S e =
      ((cutEdges G S).card : ℤ) + ∑ v ∈ S, divAt G one v := by
    rw [flux_sum,Finset.mul_sum]
    have ht : ((cutEdges G S).card : ℤ) =
        ∑ e, if e ∈ cutEdges G S then (1 : ℤ) else 0 := by
      rw [← Finset.sum_filter]; simp
    rw [ht, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [upperFlux,fluxTerm,one,cut_mem90]
    split_ifs <;> first | omega | tauto
  have hdcut (S : Finset V) : ∑ v ∈ S, d v ≤ ∑ e, upperFlux G (fun _ => 0) one S e := by
    have := hu S
    have := hd' S
    have := hc S
    omega
  obtain ⟨g,hg,he⟩ := (integral_box_criterion G (fun _ => 0) one d hz
    (fun _ => by change (0 : ℤ) ≤ 1; decide)).mpr hdcut
  let u := fun e => g e + g e - one e
  refine ⟨u,?_,?_⟩
  · intro e
    have ht : 0 ≤ g e ∧ g e ≤ 1 := hg e
    change |g e + g e - 1| = 1
    rw [abs_eq_max_neg]
    omega
  intro x
  have hadd : u + one = g + g := by ext i; simp [u]
  have heq := congrArg (fun t : E → ℤ => divAt G t x) hadd
  simp only [div_add90,Pi.add_apply,he] at heq
  have hm : b x + divAt G one x = d x + d x := hd x
  omega

omit [Fintype V] in
theorem parity_at90 (v : V) :
    divAt G (fun _ => (1 : ℤ)) v % 2 = (degree90 G v : ℤ) % 2 := by
  have aux (a : E → V) :
      (∑ e : E, if a e = v then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun e => a e = v).card : ℤ) := by
    rw [← Finset.sum_filter]; simp
  rw [divAt,aux,aux,degree90,Nat.cast_add]
  omega

theorem two_odd_localized (s t : V) (hst : s ≠ t) (h : Bridgeless G)
    (ho : ∀ v, ¬ Even (degree90 G v) ↔ v = s ∨ v = t) :
    ∃ f, Localized G f ∧ IsNZFlow G 3 f := by
  classical
  let b := fun v => (if s = v then (3 : ℤ) else 0) - if t = v then 3 else 0
  have hz : ∑ v, b v = 0 := by simp [b, Finset.sum_sub_distrib]
  have hp (v : V) : Even (b v + divAt G (fun _ => (1 : ℤ)) v) := by
    rw [Int.even_iff]
    have := parity_at90 G v
    have hv := ho v
    rw [Nat.even_iff] at hv
    unfold b
    split_ifs <;> grind
  have hc (S : Finset V) : ∑ v ∈ S, b v ≤ ((cutEdges G S).card : ℤ) := by
    have hsum : ∑ v ∈ S, b v = (if s ∈ S then (3 : ℤ) else 0) - if t ∈ S then 3 else 0 := by
      simp [b,Finset.sum_sub_distrib]
    have evenSum : Even (∑ v ∈ S, (b v + divAt G (fun _ => (1 : ℤ)) v)) :=
      Finset.even_sum _ fun i _ => hp i
    rw [Finset.sum_add_distrib,flux_sum] at evenSum
    have parity : Even (((cutEdges G S).card : ℤ) -
        ∑ i, fluxTerm G S i 1) := by
      have ht : ((cutEdges G S).card : ℤ) =
          ∑ i, if i ∈ cutEdges G S then (1 : ℤ) else 0 := by
        rw [← Finset.sum_filter]; simp
      rw [ht, ← Finset.sum_sub_distrib]
      apply Finset.even_sum
      intro i _
      simp only [fluxTerm,cut_mem90,Int.even_iff]
      split_ifs <;> first | decide | tauto
    have hh := evenSum.add parity
    rw [Int.even_iff] at hh
    have hh2 : (cutEdges G S).card = 0 ∨ 2 ≤ (cutEdges G S).card :=
      or_iff_not_imp_left.mpr fun hn => h S (Finset.card_pos.mp (Nat.pos_of_ne_zero hn))
    split_ifs at hsum <;> omega
  obtain ⟨g,hg,he⟩ := sign_orientation90 G b hz hp hc
  have hm : ModularNZ G 3 (fun i => (g i : ZMod 3)) := by
    constructor
    · intro v
      have hzv : ((divAt G g v : ℤ) : ZMod 3) = 0 := by
        rw [he]; unfold b; split_ifs <;> decide
      simpa [divAt,Int.cast_sum] using hzv
    intro i
    have hi := hg i
    rw [abs_eq_max_neg] at hi
    have hcases : g i = 1 ∨ g i = -1 := by omega
    change (g i : ZMod 3) ≠ 0
    rcases hcases with h1|h1 <;> rw [h1] <;> decide
  obtain ⟨f,hf,-⟩ := modular_lift G _ hm
  exact ⟨f,⟨⟨hf.1,fun i => by have := hf.2 i; omega⟩,fun i _ => by have := hf.2 i; omega⟩,hf⟩
end OddTerminals

/- Fixed-residue drift on a strip of overlapping K4s. The two endpoints
   of an interface are distinct vertices; adjacent interfaces span a K4. -/
def Strip90 (m : ℕ) (p : ℕ → Bool → ℤ) : Prop :=
  (∀ i ≤ m, 1 ≤ |p i false - p i true| ∧ |p i false - p i true| ≤ 4) ∧
  ∀ i < m, ∀ a b, 1 ≤ |p i a - p (i+1) b| ∧ |p i a - p (i+1) b| ≤ 4

def stripLow (p : ℕ → Bool → ℤ) (i : ℕ) := min (p i false) (p i true)
def stripHigh (p : ℕ → Bool → ℤ) (i : ℕ) := max (p i false) (p i true)
def StripPins (m : ℕ) (p : ℕ → Bool → ℤ) : Prop :=
  ∀ i ≤ m, ∀ a, p i a % 3 = (i : ℤ) % 3

theorem strip_gap {m : ℕ} {p : ℕ → Bool → ℤ} (h : Strip90 m p) (hr : StripPins m p)
    (i : ℕ) (hi : i ≤ m) :
    stripHigh p i = stripLow p i + 3 ∧ stripLow p i % 3 = (i : ℤ) % 3 := by
  have ht := h.1 i hi
  rw [abs_eq_max_neg] at ht
  have := hr i hi false
  have := hr i hi true
  unfold stripHigh stripLow
  omega

theorem strip_drift {m : ℕ} {p : ℕ → Bool → ℤ} (h : Strip90 m p) (hr : StripPins m p)
    (i : ℕ) (hi : i ≤ m) : stripLow p i = stripLow p 0 + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    specialize ih (by omega)
    have ha := strip_gap h hr i (by omega)
    have hb := strip_gap h hr (i+1) hi
    have h0 := abs_le.mp (h.2 i hi false false).2
    have h1 := abs_le.mp (h.2 i hi false true).2
    have h2 := abs_le.mp (h.2 i hi true false).2
    have h3 := abs_le.mp (h.2 i hi true true).2
    have hbnd : stripHigh p i ≤ stripLow p (i+1) + 4 ∧
        stripHigh p (i+1) ≤ stripLow p i + 4 := by
      unfold stripHigh stripLow; omega
    omega

theorem strip_span {m : ℕ} {p : ℕ → Bool → ℤ} (h : Strip90 m p) (hr : StripPins m p) :
    stripHigh p m - stripLow p 0 = (m : ℤ) + 3 := by
  rw [(strip_gap h hr m le_rfl).1,strip_drift h hr m le_rfl]
  ring

def rising90 (i : ℕ) (a : Bool) : ℤ := if a then i + (3 : ℤ) else i
def alternating90 (i : ℕ) (a : Bool) : ℤ := 2 * ((i : ℤ) % 2) + if a then 1 else 0

theorem strip_attained (m : ℕ) : Strip90 m rising90 ∧ StripPins m rising90 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i _; simp [rising90]
  · intro i _ a b
    cases a <;> cases b <;> simp [rising90,abs_eq_max_neg]; omega
  intro i _ a
  cases a <;> simp [rising90]

theorem strip_unpinned (m : ℕ) :
    Strip90 m alternating90 ∧ ∀ i a, 0 ≤ alternating90 i a ∧ alternating90 i a ≤ 3 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i _; simp [alternating90,abs_eq_max_neg]
  · intro i _ a b
    cases a <;> cases b <;> simp [alternating90,abs_eq_max_neg] <;> omega
  intro i a
  cases a <;> simp [alternating90] <;> omega

section Thresholds
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]

/-- An edge lies in a nonempty cut of at most t edges. -/
def InCutAtMost (G : MultiGraph V E) (t : ℕ) (e : E) : Prop :=
  ∃ S : Finset V, e ∈ cutEdges G S ∧ (cutEdges G S).card ≤ t

/-- The cap c applies on the small-cut sector, the cap p elsewhere. -/
def ThresholdLocalized (G : MultiGraph V E) (t c p : ℕ) (f : E → ℤ) : Prop :=
  IsKirchhoffFlow G f ∧ ∀ e, 1 ≤ |f e| ∧
    (InCutAtMost G t e → |f e| ≤ (c : ℤ)) ∧
    (¬ InCutAtMost G t e → |f e| ≤ (p : ℤ))

def ThresholdLocalLaw (t c p : ℕ) : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph V E), Bridgeless G → ∃ f, ThresholdLocalized G t c p f

omit [Fintype V] in
theorem threshold_342_localized_iff (G : MultiGraph V E) (f : E → ℤ) :
    ThresholdLocalized G 3 4 2 f ↔ Localized G f := by
  constructor
  · rintro ⟨h, hf⟩
    refine ⟨⟨h,fun e => ⟨(hf e).1,?_⟩⟩,fun e he => (hf e).2.2 he⟩
    by_cases he : InCutAtMost G 3 e
    · have := (hf e).2.1 he
      omega
    · have := (hf e).2.2 he
      omega
  · rintro ⟨⟨h,hf⟩,hp⟩
    refine ⟨h, fun e => ⟨(hf e).1,fun _ => ?_,fun he => hp e he⟩⟩
    have := (hf e).2
    omega

theorem threshold_342_iff : ThresholdLocalLaw.{u,v} 3 4 2 ↔ CutLocalizedFiveFlow.{u,v} := by
  constructor <;> intro h A B _ _ _ G hg <;> obtain ⟨f,hf⟩ := h A B G hg
  · exact ⟨f, (threshold_342_localized_iff G f).mp hf⟩
  · exact ⟨f, (threshold_342_localized_iff G f).mpr hf⟩

omit [Fintype V] in
theorem threshold_all_small_iff_nz5 (G : MultiGraph V E) (f : E → ℤ)
    (hs : ∀ e, InCutAtMost G 3 e) :
    ThresholdLocalized G 3 4 2 f ↔ IsNZFlow G 5 f := by
  rw [threshold_342_localized_iff]
  constructor
  · exact And.left
  · exact fun h => ⟨h, fun e he => False.elim (he (hs e))⟩

end Thresholds

section ThresholdConcrete

def sharpK4 : MultiGraph (Fin 4) (Fin 6) where
  src := ![0,0,0,1,1,2]
  dst := ![1,2,3,2,3,3]

def sharpP10 : MultiGraph (Fin 10) (Fin 15) where
  src := ![0,1,2,3,4,5,6,7,8,9,0,1,2,3,4]
  dst := ![1,2,3,4,0,7,8,9,5,6,5,6,7,8,9]

def sharpMaskCut (pairs : List (ℕ × ℕ)) (mask : ℕ) : ℕ :=
  (pairs.filter fun e => mask.testBit e.1 != mask.testBit e.2).length

theorem sharp_cut_mask (n k : ℕ) (G : MultiGraph (Fin n) (Fin k))
    (S : Finset (Fin n)) :
    ∃ m : ℕ, m < 2^n ∧
      sharpMaskCut ((List.finRange k).map fun e => ((G.src e).val,(G.dst e).val)) m =
        (cutEdges G S).card := by
  obtain ⟨m,hm,hb⟩ := bitVector_mask n (fun x => decide (x ∈ S))
  refine ⟨m,hm,?_⟩
  unfold sharpMaskCut cutEdges
  rw [List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
  congr 1
  ext e
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
    Finset.mem_filter, Finset.mem_univ, Function.comp_apply]
  rw [hb (G.src e), hb (G.dst e)]
  by_cases h1 : G.src e ∈ S <;> by_cases h2 : G.dst e ∈ S <;> simp [h1,h2]

def sharpK4Pairs : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def sharpP10Pairs : List (ℕ × ℕ) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),(5,7),(6,8),(7,9),(8,5),(9,6),(0,5),(1,6),(2,7),(3,8),(4,9)]

theorem sharpK4Pairs_exact :
    (List.finRange 6).map (fun e => ((sharpK4.src e).val,(sharpK4.dst e).val)) = sharpK4Pairs := by decide
theorem sharpP10Pairs_exact :
    (List.finRange 15).map (fun e => ((sharpP10.src e).val,(sharpP10.dst e).val)) = sharpP10Pairs := by decide

theorem sharpK4_cut_table :
    (List.range 16).all (fun m => decide (sharpMaskCut sharpK4Pairs m = 0 ∨
      3 ≤ sharpMaskCut sharpK4Pairs m)) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem sharpP10_cut_table :
    (List.range 1024).all (fun m => decide (sharpMaskCut sharpP10Pairs m = 0 ∨
      3 ≤ sharpMaskCut sharpP10Pairs m)) = true := by decide +kernel

theorem sharpK4_cutBound : CutBound sharpK4 3 := by
  intro S hS
  obtain ⟨m,hm,heq⟩ := sharp_cut_mask 4 6 sharpK4 S
  rw [sharpK4Pairs_exact] at heq
  have h := of_decide_eq_true (List.all_eq_true.mp sharpK4_cut_table m (List.mem_range.mpr hm))
  rw [heq] at h
  exact h.resolve_left (Finset.card_ne_zero.mpr hS)

theorem sharpP10_cutBound : CutBound sharpP10 3 := by
  intro S hS
  obtain ⟨m,hm,heq⟩ := sharp_cut_mask 10 15 sharpP10 S
  rw [sharpP10Pairs_exact] at heq
  have h := of_decide_eq_true (List.all_eq_true.mp sharpP10_cut_table m (List.mem_range.mpr hm))
  rw [heq] at h
  exact h.resolve_left (Finset.card_ne_zero.mpr hS)

theorem sharpK4_bridgeless : Bridgeless sharpK4 :=
  fun S hS => le_trans (by decide : 2 ≤ 3) (sharpK4_cutBound S hS)
theorem sharpP10_bridgeless : Bridgeless sharpP10 :=
  fun S hS => le_trans (by decide : 2 ≤ 3) (sharpP10_cutBound S hS)

theorem sharpK4_no_small_two (e : Fin 6) : ¬ InCutAtMost sharpK4 2 e := by
  rintro ⟨S,h,hs⟩
  have := sharpK4_cutBound S ⟨e,h⟩
  omega

theorem sharpP10_all_small_three (e : Fin 15) : InCutAtMost sharpP10 3 e := by
  fin_cases e <;> first
  | exact ⟨{0},by decide,by decide⟩
  | exact ⟨{1},by decide,by decide⟩
  | exact ⟨{2},by decide,by decide⟩
  | exact ⟨{3},by decide,by decide⟩
  | exact ⟨{4},by decide,by decide⟩
  | exact ⟨{5},by decide,by decide⟩
  | exact ⟨{6},by decide,by decide⟩
  | exact ⟨{7},by decide,by decide⟩

/-- Nonzero modular 3-flows on K4 are impossible already on its first triangle. -/
theorem sharpK4_no_mod3 : ¬ ∃ f : Fin 6 → ZMod 3, ModularNZ sharpK4 3 f := by
  rintro ⟨f,hz,hn⟩
  have h0 : f 0 + f 1 + f 2 = 0 := by simpa [divAt, sharpK4, Fin.sum_univ_succ, add_assoc] using hz 0
  have h1 : f 3 + f 4 - f 0 = 0 := by simpa [divAt, sharpK4, Fin.sum_univ_succ, add_assoc] using hz 1
  have h2 : f 5 - (f 1 + f 3) = 0 := by simpa [divAt, sharpK4, Fin.sum_univ_succ, add_assoc] using hz 2
  have mem (a : ZMod 3) (ha : a ≠ 0) : a ∈ ([1,2] : List (ZMod 3)) := by
    fin_cases a <;> first
    | exact False.elim (ha rfl)
    | exact List.Mem.head _
    | exact List.Mem.tail _ (List.Mem.head _)
  let A : List (ZMod 3) := [1,2]
  let test (a b c d e g : ZMod 3) : Prop :=
    a+b+c=0 → d+e-a=0 → g-(b+d)=0 → False
  let inst (a b c d e g : ZMod 3) : Decidable (test a b c d e g) := by
    dsimp [test]; infer_instance
  have htab : (A.all fun a => A.all fun b => A.all fun c =>
      A.all fun d => A.all fun e => A.all fun g => @decide _ (inst a b c d e g)) = true := by
    decide +kernel
  have hA := List.all_eq_true.mp htab (f 0) (mem _ (hn 0))
  have hB := List.all_eq_true.mp hA (f 1) (mem _ (hn 1))
  have hC := List.all_eq_true.mp hB (f 2) (mem _ (hn 2))
  have hD := List.all_eq_true.mp hC (f 3) (mem _ (hn 3))
  have hE := List.all_eq_true.mp hD (f 4) (mem _ (hn 4))
  have hF := List.all_eq_true.mp hE (f 5) (mem _ (hn 5))
  have ht : test (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) :=
    @of_decide_eq_true _ (inst _ _ _ _ _ _) hF
  exact ht h0 h1 h2


theorem sharpK4_no_nz3 : ¬ ∃ f : Fin 6 → ℤ, IsNZFlow sharpK4 3 f := by
  rintro ⟨f,hf⟩
  exact sharpK4_no_mod3 ⟨_, reduceNZ hf⟩

/-- Solve spoke currents from the outer pentagon; each inner edge is determined by
    one inner current plus spoke currents. Only six nonzero residues are free. -/
theorem sharpP10_no_mod4 : ¬ ∃ f : Fin 15 → ZMod 4, ModularNZ sharpP10 4 f := by
  rintro ⟨f,hz,hn⟩
  have c0 : f 10 = f 4 - f 0 := by
    have h : f 0 + f 10 - f 4 = 0 := by simpa [divAt, sharpP10, Fin.sum_univ_succ, add_assoc] using hz 0
    linear_combination h
  have c1 : f 11 = f 0 - f 1 := by
    have h : f 1 + f 11 - f 0 = 0 := by simpa [divAt, sharpP10, Fin.sum_univ_succ, add_assoc] using hz 1
    linear_combination h
  have c2 : f 12 = f 1 - f 2 := by
    have h : f 2 + f 12 - f 1 = 0 := by simpa [divAt, sharpP10, Fin.sum_univ_succ, add_assoc] using hz 2
    linear_combination h
  have c3 : f 13 = f 2 - f 3 := by
    have h : f 3 + f 13 - f 2 = 0 := by simpa [divAt, sharpP10, Fin.sum_univ_succ, add_assoc] using hz 3
    linear_combination h
  have c4 : f 14 = f 3 - f 4 := by
    have h : f 4 + f 14 - f 3 = 0 := by simpa [divAt, sharpP10, Fin.sum_univ_succ, add_assoc] using hz 4
    linear_combination h
  have b2 : f 7 = f 5 + f 12 := by
    have h : f 7 - (f 5 + f 12) = 0 := by simpa [divAt, sharpP10, Fin.sum_univ_succ, add_assoc] using hz 7
    linear_combination h
  have b4 : f 9 = f 7 + f 14 := by
    have h : f 9 - (f 7 + f 14) = 0 := by simpa [divAt, sharpP10, Fin.sum_univ_succ, add_assoc] using hz 9
    linear_combination h
  have b1 : f 6 = f 9 + f 11 := by
    have h : f 6 - (f 9 + f 11) = 0 := by simpa [divAt, sharpP10, Fin.sum_univ_succ, add_assoc] using hz 6
    linear_combination h
  have b3 : f 8 = f 6 + f 13 := by
    have h : f 8 - (f 6 + f 13) = 0 := by simpa [divAt, sharpP10, Fin.sum_univ_succ, add_assoc] using hz 8
    linear_combination h
  have mem (a : ZMod 4) (ha : a ≠ 0) : a ∈ ([1,2,3] : List (ZMod 4)) := by
    fin_cases a <;> first
    | exact False.elim (ha rfl)
    | exact List.Mem.head _
    | exact List.Mem.tail _ (List.Mem.head _)
    | exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  let A : List (ZMod 4) := [1,2,3]
  let test (a b c d e g : ZMod 4) : Bool :=
    !(decide (e-a ≠ 0) && decide (a-b ≠ 0) && decide (b-c ≠ 0) &&
      decide (c-d ≠ 0) && decide (d-e ≠ 0) &&
      decide (g+(b-c) ≠ 0) && decide (g+(b-c)+(d-e) ≠ 0) &&
      decide (g+(b-c)+(d-e)+(a-b) ≠ 0) &&
      decide (g+(b-c)+(d-e)+(a-b)+(c-d) ≠ 0))
  have htab : (A.all fun a => A.all fun b => A.all fun c =>
      A.all fun d => A.all fun e => A.all fun g => test a b c d e g) = true := by
    decide +kernel
  have tab : ∀ a b c d e g : ZMod 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 → g ≠ 0 →
      e-a ≠ 0 → a-b ≠ 0 → b-c ≠ 0 → c-d ≠ 0 → d-e ≠ 0 →
      g+(b-c) ≠ 0 → g+(b-c)+(d-e) ≠ 0 →
      g+(b-c)+(d-e)+(a-b) ≠ 0 → g+(b-c)+(d-e)+(a-b)+(c-d) ≠ 0 → False := by
    intro a b c d e g ha hb hc hd he hg h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hA := List.all_eq_true.mp htab a (mem a ha)
    have hB := List.all_eq_true.mp hA b (mem b hb)
    have hC := List.all_eq_true.mp hB c (mem c hc)
    have hD := List.all_eq_true.mp hC d (mem d hd)
    have hE := List.all_eq_true.mp hD e (mem e he)
    have hF := List.all_eq_true.mp hE g (mem g hg)
    simp [test,h1,h2,h3,h4,h5,h6,h7,h8,h9] at hF
  exact tab (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
    (hn 0) (hn 1) (hn 2) (hn 3) (hn 4) (hn 5)
    (c0 ▸ hn 10) (c1 ▸ hn 11) (c2 ▸ hn 12) (c3 ▸ hn 13) (c4 ▸ hn 14)
    (by simpa only [b2,c2] using hn 7)
    (by simpa only [b4,b2,c2,c4] using hn 9)
    (by simpa only [b1,b4,b2,c2,c4,c1] using hn 6)
    (by simpa only [b3,b1,b4,b2,c2,c4,c1,c3] using hn 8)

theorem sharpP10_no_nz4 : ¬ ∃ f : Fin 15 → ℤ, IsNZFlow sharpP10 4 f := by
  rintro ⟨f,hf⟩
  exact sharpP10_no_mod4 ⟨_, reduceNZ hf⟩

theorem sharpDipole_no_nz2 : ¬ ∃ f : Fin 5 → ℤ, IsNZFlow dipole 2 f := by
  rintro ⟨f,hf⟩
  have h (e : Fin 5) : f e = 1 ∨ f e = -1 := by
    have hh := hf.2 e
    by_cases he : 0 ≤ f e
    · rw [abs_of_nonneg he] at hh
      omega
    · rw [abs_of_nonpos (by omega : f e ≤ 0)] at hh
      omega
  have hz : f 0 + f 1 + f 2 + f 3 + f 4 = 0 := by
    simpa [divAt,dipole,Fin.sum_univ_succ,add_assoc] using hf.1 false
  rcases h 0 with h0|h0 <;> rcases h 1 with h1|h1 <;> rcases h 2 with h2|h2
    <;> rcases h 3 with h3|h3 <;> rcases h 4 with h4|h4 <;> omega

theorem threshold_242_refuted : ¬ ThresholdLocalLaw.{0,0} 2 4 2 := by
  intro h
  obtain ⟨f,hf⟩ := h _ _ sharpK4 sharpK4_bridgeless
  apply sharpK4_no_nz3
  refine ⟨f,hf.1,fun e => ⟨(hf.2 e).1,?_⟩⟩
  have := (hf.2 e).2.2 (sharpK4_no_small_two e)
  omega

theorem threshold_332_refuted : ¬ ThresholdLocalLaw.{0,0} 3 3 2 := by
  intro h
  obtain ⟨f,hf⟩ := h _ _ sharpP10 sharpP10_bridgeless
  apply sharpP10_no_nz4
  refine ⟨f,hf.1,fun e => ⟨(hf.2 e).1,?_⟩⟩
  have := (hf.2 e).2.1 (sharpP10_all_small_three e)
  omega

theorem threshold_341_refuted : ¬ ThresholdLocalLaw.{0,0} 3 4 1 := by
  intro h
  obtain ⟨f,hf⟩ := h _ _ dipole (four_bridgeless dipole_four)
  apply sharpDipole_no_nz2
  refine ⟨f,hf.1,fun e => ⟨(hf.2 e).1,?_⟩⟩
  have := (hf.2 e).2.2 (four_iff_no_small.mp dipole_four e)
  omega

end ThresholdConcrete

/-- Within the coordinatewise lower orthant, every strict tightening of (3,4,2)
    is refuted by one of the three explicit graphs. -/
theorem threshold_strict_lower_refuted (t c p : ℕ)
    (ht : t ≤ 3) (hc : c ≤ 4) (hp : p ≤ 2)
    (hstrict : t < 3 ∨ c < 4 ∨ p < 2) :
    ¬ ThresholdLocalLaw.{0,0} t c p := by
  intro h
  rcases hstrict with hT | hC | hP
  · obtain ⟨f,hf⟩ := h _ _ sharpK4 sharpK4_bridgeless
    apply sharpK4_no_nz3
    refine ⟨f,hf.1, fun e => ⟨(hf.2 e).1, ?_⟩⟩
    have hno : ¬ InCutAtMost sharpK4 t e := by
      rintro ⟨S,he,hs⟩
      exact sharpK4_no_small_two e ⟨S,he,by omega⟩
    have := (hf.2 e).2.2 hno
    omega
  · obtain ⟨f,hf⟩ := h _ _ sharpP10 sharpP10_bridgeless
    apply sharpP10_no_nz4
    refine ⟨f,hf.1,fun e => ⟨(hf.2 e).1,?_⟩⟩
    by_cases he : InCutAtMost sharpP10 t e
    · have := (hf.2 e).2.1 he
      omega
    · have := (hf.2 e).2.2 he
      omega
  · obtain ⟨f,hf⟩ := h _ _ dipole (four_bridgeless dipole_four)
    apply sharpDipole_no_nz2
    refine ⟨f,hf.1,fun e => ⟨(hf.2 e).1,?_⟩⟩
    have hno : ¬ InCutAtMost dipole t e := by
      rintro ⟨S,he,hs⟩
      exact four_iff_no_small.mp dipole_four e ⟨S,he,by omega⟩
    have := (hf.2 e).2.2 hno
    omega

/-- Genuine integral witnesses at the original caps; these are not just residue lifts. -/
def sharpK4Flow4 : Fin 6 → ℤ := ![-3,1,2,-2,-1,-1]
def sharpP10Flow5 : Fin 15 → ℤ := ![-4,-3,-4,-3,-2,-2,-3,-1,-4,-2,2,-1,1,-1,-1]

theorem sharpK4_all_small_three (e : Fin 6) : InCutAtMost sharpK4 3 e := by
  fin_cases e <;> first
  | exact ⟨{0},by decide,by decide⟩
  | exact ⟨{1},by decide,by decide⟩
  | exact ⟨{2},by decide,by decide⟩

theorem sharpK4_positive : ThresholdLocalized sharpK4 3 4 2 sharpK4Flow4 := by
  rw [threshold_all_small_iff_nz5 sharpK4 _ sharpK4_all_small_three]
  constructor
  · intro x
    fin_cases x <;> decide
  · intro e
    fin_cases e <;> decide

theorem sharpP10_positive : ThresholdLocalized sharpP10 3 4 2 sharpP10Flow5 := by
  rw [threshold_all_small_iff_nz5 sharpP10 _ sharpP10_all_small_three]
  constructor
  · intro x
    fin_cases x <;> decide
  · intro e
    fin_cases e <;> decide

theorem sharpDipole_positive : ThresholdLocalized dipole 3 4 2 ![1,1,1,-1,-2] :=
  (threshold_342_localized_iff _ _).mpr dipole_positive

section BlockFactorization
open scoped BigOperators
open Finset
universe q

variable {A : Type u} {B : Type v} {D : Type w} {F : Type z} {X : Type q}

/-- The edge occurrences stay disjoint, while two injectively embedded
    vertex sets may share a single articulation point. -/
def blockGlueGraph (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) : MultiGraph X (D ⊕ F) where
  src := Sum.elim (fun e => i (G.src e)) (fun e => j (H.src e))
  dst := Sum.elim (fun e => i (G.dst e)) (fun e => j (H.dst e))

def BlockMeetLEOne (i : A ↪ X) (j : B ↪ X) : Prop :=
  ∀ a a' b b', i a = j b → i a' = j b' → a = a'

theorem block_meet_symm {i : A ↪ X} {j : B ↪ X}
    (h : BlockMeetLEOne i j) : BlockMeetLEOne j i := by
  intro b b' a a' hb hb'
  apply j.injective
  have ha := h a a' b b' hb.symm hb'.symm
  rw [hb,hb',ha]

variable [Fintype A] [Fintype B] [Fintype D] [Fintype F] [Fintype X]
  [DecidableEq A] [DecidableEq B] [DecidableEq X]

def blockRestrict (i : A ↪ X) (S : Finset X) : Finset A :=
  univ.filter fun a => i a ∈ S

omit [Fintype X] [DecidableEq A] in
theorem block_mem_restrict (i : A ↪ X) (S : Finset X) (a : A) :
    a ∈ blockRestrict i S ↔ i a ∈ S := by simp [blockRestrict]

omit [Fintype B] [Fintype X] [DecidableEq B] in
theorem block_cut_left_mem (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (S : Finset X) (e : D) :
    Sum.inl e ∈ cutEdges (blockGlueGraph G H i j) S ↔
      e ∈ cutEdges G (blockRestrict i S) := by
  simp only [cutEdges,Finset.mem_filter,Finset.mem_univ,true_and,block_mem_restrict]
  rfl

omit [Fintype A] [Fintype X] [DecidableEq A] in
theorem block_cut_right_mem (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (S : Finset X) (e : F) :
    Sum.inr e ∈ cutEdges (blockGlueGraph G H i j) S ↔
      e ∈ cutEdges H (blockRestrict j S) := by
  simp only [cutEdges,Finset.mem_filter,Finset.mem_univ,true_and,block_mem_restrict]
  rfl

omit [Fintype X] in
/-- Exact cut disjoint sum: no edge counts or incidences are lost. -/
theorem block_cut_edges (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (S : Finset X) :
    cutEdges (blockGlueGraph G H i j) S =
      (cutEdges G (blockRestrict i S)).disjSum (cutEdges H (blockRestrict j S)) := by
  ext e
  cases e with
  | inl e =>
    rw [Finset.inl_mem_disjSum]
    exact block_cut_left_mem G H i j S e
  | inr e =>
    rw [Finset.inr_mem_disjSum]
    exact block_cut_right_mem G H i j S e

omit [Fintype X] in
theorem block_cut_card (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (S : Finset X) :
    (cutEdges (blockGlueGraph G H i j) S).card =
      (cutEdges G (blockRestrict i S)).card + (cutEdges H (blockRestrict j S)).card := by
  rw [block_cut_edges,Finset.card_disjSum]

/-- Extend a chosen left-side cut. If its shared vertex is selected, place
    every right-side vertex on that same side; otherwise place none there. -/
noncomputable def blockLiftLeft (i : A ↪ X) (j : B ↪ X) (S : Finset A) : Finset X := by
  classical
  exact if ∃ a ∈ S, ∃ b : B, i a = j b then S.map i ∪ univ.map j else S.map i

omit [Fintype X] [DecidableEq A] [DecidableEq B] in
theorem block_restrict_lift_self (i : A ↪ X) (j : B ↪ X)
    (hmeet : BlockMeetLEOne i j) (S : Finset A) :
    blockRestrict i (blockLiftLeft i j S) = S := by
  classical
  ext a
  rw [block_mem_restrict]
  unfold blockLiftLeft
  split_ifs with h
  · constructor
    · intro ha
      rcases Finset.mem_union.mp ha with ha|ha
      · exact (Finset.mem_map.mp ha).elim
          (fun a' ha' => (i.injective ha'.2) ▸ ha'.1)
      · obtain ⟨b,_,hb⟩ := Finset.mem_map.mp ha
        obtain ⟨a',ha',b',hb'⟩ := h
        have heq : a = a' := hmeet a a' b b' hb.symm hb'
        exact heq.symm ▸ ha'
    · intro ha
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr ⟨a,ha,rfl⟩))
  · simp

omit [Fintype A] [Fintype X] [DecidableEq A] [DecidableEq B] in
theorem block_restrict_lift_other (i : A ↪ X) (j : B ↪ X) (S : Finset A) :
    blockRestrict j (blockLiftLeft i j S) = univ ∨
      blockRestrict j (blockLiftLeft i j S) = ∅ := by
  classical
  unfold blockLiftLeft
  split_ifs with h
  · left
    ext b
    rw [block_mem_restrict]
    exact ⟨fun _ => Finset.mem_univ _,fun _ =>
      Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨b,Finset.mem_univ _,rfl⟩))⟩
  · right
    ext b
    rw [block_mem_restrict]
    constructor
    · intro hb
      obtain ⟨a,ha,hab⟩ := Finset.mem_map.mp hb
      exact False.elim (h ⟨a,ha,b,hab⟩)
    · intro hb
      simp at hb

theorem block_cut_univ (G : MultiGraph A D) : cutEdges G univ = ∅ := by
  ext e
  simp [cutEdges]

omit [Fintype A] in
theorem block_cut_empty (G : MultiGraph A D) : cutEdges G ∅ = ∅ := by
  ext e
  simp [cutEdges]

omit [Fintype X] in
theorem block_lift_left_card (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (hmeet : BlockMeetLEOne i j) (S : Finset A) :
    (cutEdges (blockGlueGraph G H i j) (blockLiftLeft i j S)).card =
      (cutEdges G S).card := by
  rw [block_cut_card,block_restrict_lift_self i j hmeet]
  rcases block_restrict_lift_other i j S with h|h
  · rw [h,block_cut_univ]
    simp
  · rw [h,block_cut_empty]
    simp

omit [Fintype X] in
theorem block_lift_right_card (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (hmeet : BlockMeetLEOne i j) (S : Finset B) :
    (cutEdges (blockGlueGraph G H i j) (blockLiftLeft j i S)).card =
      (cutEdges H S).card := by
  rw [block_cut_card,block_restrict_lift_self j i (block_meet_symm hmeet)]
  rcases block_restrict_lift_other j i S with h|h
  · rw [h,block_cut_univ]
    simp
  · rw [h,block_cut_empty]
    simp

omit [Fintype X] in
theorem block_cutBound_iff (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (hmeet : BlockMeetLEOne i j) (k : ℕ) :
    CutBound (blockGlueGraph G H i j) k ↔ CutBound G k ∧ CutBound H k := by
  constructor
  · intro h
    constructor
    · intro S hs
      have hc := block_lift_left_card G H i j hmeet S
      have hnon : (cutEdges (blockGlueGraph G H i j) (blockLiftLeft i j S)).Nonempty :=
        Finset.card_pos.mp (hc ▸ Finset.card_pos.mpr hs)
      have hh := h (blockLiftLeft i j S) hnon
      rwa [hc] at hh
    · intro S hs
      have hc := block_lift_right_card G H i j hmeet S
      have hnon : (cutEdges (blockGlueGraph G H i j) (blockLiftLeft j i S)).Nonempty :=
        Finset.card_pos.mp (hc ▸ Finset.card_pos.mpr hs)
      have hh := h (blockLiftLeft j i S) hnon
      rwa [hc] at hh
  · rintro ⟨hG,hH⟩ S hn
    have hp := Finset.card_pos.mpr hn
    rw [block_cut_card] at hp ⊢
    by_cases hl : 0 < (cutEdges G (blockRestrict i S)).card
    · have hk := hG (blockRestrict i S) (Finset.card_pos.mp hl)
      omega
    · have hr : 0 < (cutEdges H (blockRestrict j S)).card := by omega
      have hk := hH (blockRestrict j S) (Finset.card_pos.mp hr)
      omega

omit [Fintype X] in
theorem block_bridgeless_iff (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (hmeet : BlockMeetLEOne i j) :
    Bridgeless (blockGlueGraph G H i j) ↔ Bridgeless G ∧ Bridgeless H :=
  block_cutBound_iff G H i j hmeet 2

omit [Fintype X] in
/-- The global protection status of an edge is exactly its own block's
    status, since every local cut extends without adding crossings. -/
theorem block_smallCut_left_iff (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (hmeet : BlockMeetLEOne i j) (e : D) :
    InSmallCut (blockGlueGraph G H i j) (.inl e) ↔ InSmallCut G e := by
  constructor
  · rintro ⟨S,he,hc⟩
    refine ⟨blockRestrict i S,(block_cut_left_mem G H i j S e).mp he,?_⟩
    rw [block_cut_card] at hc
    omega
  · rintro ⟨S,he,hc⟩
    refine ⟨blockLiftLeft i j S,?_,?_⟩
    · apply (block_cut_left_mem G H i j _ e).mpr
      rwa [block_restrict_lift_self i j hmeet]
    · rwa [block_lift_left_card G H i j hmeet]

omit [Fintype X] in
theorem block_smallCut_right_iff (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (hmeet : BlockMeetLEOne i j) (e : F) :
    InSmallCut (blockGlueGraph G H i j) (.inr e) ↔ InSmallCut H e := by
  constructor
  · rintro ⟨S,he,hc⟩
    refine ⟨blockRestrict j S,(block_cut_right_mem G H i j S e).mp he,?_⟩
    rw [block_cut_card] at hc
    omega
  · rintro ⟨S,he,hc⟩
    refine ⟨blockLiftLeft j i S,?_,?_⟩
    · apply (block_cut_right_mem G H i j _ e).mpr
      rwa [block_restrict_lift_self j i (block_meet_symm hmeet)]
    · rwa [block_lift_right_card G H i j hmeet]

/-- The divergence of a piece at an ambient vertex; zero off its image. -/
def blockEmbeddedDiv (G : MultiGraph A D) (i : A ↪ X) (p : D → ℤ) (x : X) : ℤ :=
  (∑ e : D, if i (G.src e) = x then p e else 0) -
    ∑ e : D, if i (G.dst e) = x then p e else 0

omit [Fintype A] [Fintype X] in
theorem block_embedded_div_at (G : MultiGraph A D) (i : A ↪ X) (p : D → ℤ) (a : A) :
    blockEmbeddedDiv G i p (i a) = divAt G p a := by
  simp [blockEmbeddedDiv,divAt,i.injective.eq_iff]

omit [Fintype A] [Fintype X] [DecidableEq A] in
theorem block_embedded_div_off (G : MultiGraph A D) (i : A ↪ X) (p : D → ℤ) (x : X)
    (h : ¬∃ a, i a = x) : blockEmbeddedDiv G i p x = 0 := by
  have hn (a : A) : i a ≠ x := fun ha => h ⟨a,ha⟩
  simp [blockEmbeddedDiv,hn]

omit [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] in
theorem block_div_split (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (p : D ⊕ F → ℤ) (x : X) :
    divAt (blockGlueGraph G H i j) p x =
      blockEmbeddedDiv G i (fun e => p (.inl e)) x +
        blockEmbeddedDiv H j (fun e => p (.inr e)) x := by
  unfold divAt blockEmbeddedDiv
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change ((∑ e : D, if i (G.src e) = x then p (.inl e) else 0) +
    (∑ e : F, if j (H.src e) = x then p (.inr e) else 0)) -
    ((∑ e : D, if i (G.dst e) = x then p (.inl e) else 0) +
      (∑ e : F, if j (H.dst e) = x then p (.inr e) else 0)) =
    ((∑ e : D, if i (G.src e) = x then p (.inl e) else 0) -
      (∑ e : D, if i (G.dst e) = x then p (.inl e) else 0)) +
    ((∑ e : F, if j (H.src e) = x then p (.inr e) else 0) -
      (∑ e : F, if j (H.dst e) = x then p (.inr e) else 0))
  ring

theorem block_total_div_zero (G : MultiGraph A D) (p : D → ℤ) :
    (∑ a : A, divAt G p a) = 0 := by
  unfold divAt
  rw [Finset.sum_sub_distrib]
  have hs : (∑ a : A,∑ e : D, if G.src e = a then p e else 0) = ∑ e, p e := by
    rw [Finset.sum_comm]
    simp
  have hd : (∑ a : A,∑ e : D, if G.dst e = a then p e else 0) = ∑ e, p e := by
    rw [Finset.sum_comm]
    simp
  rw [hs,hd,sub_self]

omit [Fintype B] [Fintype X] [DecidableEq B] [DecidableEq X] in
/-- If every nonshared vertex balances, the unique possible shared
    vertex also balances, by the total divergence identity. -/
theorem block_piece_kirchhoff (G : MultiGraph A D) (i : A ↪ X) (j : B ↪ X)
    (hmeet : BlockMeetLEOne i j) (p : D → ℤ)
    (hloc : ∀ a, (¬∃ b, j b = i a) → divAt G p a = 0) : IsKirchhoffFlow G p := by
  classical
  intro a
  by_cases ha : ∃ b, j b = i a
  · obtain ⟨b,hb⟩ := ha
    have hs := block_total_div_zero G p
    rw [Finset.sum_eq_single a] at hs
    · exact hs
    · intro a' _ hne
      apply hloc
      rintro ⟨b',hb'⟩
      exact hne (hmeet a' a b' b hb'.symm hb.symm)
    · simp
  · exact hloc a ha

omit [Fintype A] [Fintype X] in
theorem block_embedded_div_zero (G : MultiGraph A D) (i : A ↪ X) (p : D → ℤ)
    (h : IsKirchhoffFlow G p) (x : X) : blockEmbeddedDiv G i p x = 0 := by
  classical
  by_cases hx : ∃ a, i a = x
  · obtain ⟨a,rfl⟩ := hx
    rw [block_embedded_div_at]
    exact h a
  · exact block_embedded_div_off G i p x hx

omit [Fintype X] in
theorem block_kirchhoff_iff (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (hmeet : BlockMeetLEOne i j) (p : D ⊕ F → ℤ) :
    IsKirchhoffFlow (blockGlueGraph G H i j) p ↔
      IsKirchhoffFlow G (fun e => p (.inl e)) ∧ IsKirchhoffFlow H (fun e => p (.inr e)) := by
  constructor
  · intro h
    constructor
    · apply block_piece_kirchhoff G i j hmeet
      intro a ha
      have hh := h (i a)
      rw [block_div_split,block_embedded_div_at,
        block_embedded_div_off H j _ _ ha,add_zero] at hh
      exact hh
    · apply block_piece_kirchhoff H j i (block_meet_symm hmeet)
      intro b hb
      have hh := h (j b)
      rw [block_div_split,block_embedded_div_off G i _ _ hb,
        block_embedded_div_at,zero_add] at hh
      exact hh
  · rintro ⟨hG,hH⟩ x
    rw [block_div_split,block_embedded_div_zero G i _ hG,
      block_embedded_div_zero H j _ hH,add_zero]

omit [Fintype X] in
/-- The actual same current values restrict and glue, with both Kirchhoff
    balance and the edge-local magnitude budget preserved exactly. -/
theorem block_localized_iff (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (hmeet : BlockMeetLEOne i j) (p : D ⊕ F → ℤ) :
    Localized (blockGlueGraph G H i j) p ↔
      Localized G (fun e => p (.inl e)) ∧ Localized H (fun e => p (.inr e)) := by
  constructor
  · intro h
    have hk := (block_kirchhoff_iff G H i j hmeet p).mp h.1.1
    refine ⟨⟨⟨hk.1,fun e => h.1.2 (.inl e)⟩,fun e he =>
      h.2 (.inl e) (mt (block_smallCut_left_iff G H i j hmeet e).mp he)⟩,
      ⟨⟨hk.2,fun e => h.1.2 (.inr e)⟩,fun e he =>
      h.2 (.inr e) (mt (block_smallCut_right_iff G H i j hmeet e).mp he)⟩⟩
  · rintro ⟨hG,hH⟩
    refine ⟨⟨(block_kirchhoff_iff G H i j hmeet p).mpr ⟨hG.1.1,hH.1.1⟩,?_⟩,?_⟩
    · intro e
      cases e with
      | inl e => exact hG.1.2 e
      | inr e => exact hH.1.2 e
    · intro e he
      cases e with
      | inl e => exact hG.2 e (mt (block_smallCut_left_iff G H i j hmeet e).mpr he)
      | inr e => exact hH.2 e (mt (block_smallCut_right_iff G H i j hmeet e).mpr he)

omit [Fintype X] in
theorem block_exists_localized_iff (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (hmeet : BlockMeetLEOne i j) :
    (∃ p, Localized (blockGlueGraph G H i j) p) ↔
      (∃ p, Localized G p) ∧ (∃ p, Localized H p) := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨hG,hH⟩ := (block_localized_iff G H i j hmeet p).mp hp
    exact ⟨⟨_,hG⟩,⟨_,hH⟩⟩
  · rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
    exact ⟨Sum.elim p q,(block_localized_iff G H i j hmeet _).mpr ⟨hp,hq⟩⟩

omit [Fintype X] in
/-- A genuine edge-minimal counterexample cannot have a disjoint or
    one-point decomposition with both edge parts nonempty. -/
theorem block_bad_strict_piece (G : MultiGraph A D) (H : MultiGraph B F)
    (i : A ↪ X) (j : B ↪ X) (hmeet : BlockMeetLEOne i j)
    (hD : 0 < Fintype.card D) (hF : 0 < Fintype.card F)
    (hB : Bridgeless (blockGlueGraph G H i j))
    (hbad : ¬ ∃ p, Localized (blockGlueGraph G H i j) p) :
    (Fintype.card D < Fintype.card (D ⊕ F) ∧ Bridgeless G ∧ ¬ ∃ p, Localized G p) ∨
      (Fintype.card F < Fintype.card (D ⊕ F) ∧ Bridgeless H ∧ ¬ ∃ p, Localized H p) := by
  obtain ⟨hG,hH⟩ := (block_bridgeless_iff G H i j hmeet).mp hB
  by_cases h : ∃ p, Localized G p
  · right
    refine ⟨by rw [Fintype.card_sum]; omega,hH,?_⟩
    intro h'
    exact hbad ((block_exists_localized_iff G H i j hmeet).mpr ⟨h,h'⟩)
  · left
    exact ⟨by rw [Fintype.card_sum]; omega,hG,h⟩

end BlockFactorization

section BlockModels
variable {A : Type u} {B : Type v} {D : Type w} {F : Type z}

/-- Ordinary disjoint union, including all parallel edge occurrences. -/
def blockDisjointUnion (G : MultiGraph A D) (H : MultiGraph B F) :
    MultiGraph (A ⊕ B) (D ⊕ F) :=
  blockGlueGraph G H Function.Embedding.inl Function.Embedding.inr

theorem block_disjoint_meet (A : Type u) (B : Type v) :
    BlockMeetLEOne (Function.Embedding.inl : A ↪ A ⊕ B)
      (Function.Embedding.inr : B ↪ A ⊕ B) := by
  intro a _ b _ h _
  change Sum.inl a = Sum.inr b at h
  cases h

/-- A one-vertex sum of two pieces, each with its chosen vertex represented
    by none. All other vertices retain their side and identity. -/
def blockWedge (G : MultiGraph (Option A) D) (H : MultiGraph (Option B) F) :
    MultiGraph (Option (A ⊕ B)) (D ⊕ F) :=
  blockGlueGraph G H (Function.Embedding.inl.optionMap) (Function.Embedding.inr.optionMap)

theorem block_wedge_shared_none (a : Option A) (b : Option B)
    (h : (Function.Embedding.inl.optionMap : Option A ↪ Option (A ⊕ B)) a =
      (Function.Embedding.inr.optionMap : Option B ↪ Option (A ⊕ B)) b) : a = none := by
  cases a with
  | none => rfl
  | some a => cases b <;> cases h

theorem block_wedge_meet (A : Type u) (B : Type v) :
    BlockMeetLEOne (Function.Embedding.inl.optionMap : Option A ↪ Option (A ⊕ B))
      (Function.Embedding.inr.optionMap : Option B ↪ Option (A ⊕ B)) := by
  intro a a' b b' h h'
  exact (block_wedge_shared_none a b h).trans (block_wedge_shared_none a' b' h').symm

variable [Fintype A] [Fintype B] [Fintype D] [Fintype F] [DecidableEq A] [DecidableEq B]

theorem block_disjoint_cutBound_iff (G : MultiGraph A D) (H : MultiGraph B F) (k : ℕ) :
    CutBound (blockDisjointUnion G H) k ↔ CutBound G k ∧ CutBound H k :=
  block_cutBound_iff G H _ _ (block_disjoint_meet A B) k

theorem block_disjoint_bridgeless_iff (G : MultiGraph A D) (H : MultiGraph B F) :
    Bridgeless (blockDisjointUnion G H) ↔ Bridgeless G ∧ Bridgeless H :=
  block_disjoint_cutBound_iff G H 2

theorem block_disjoint_localized_iff (G : MultiGraph A D) (H : MultiGraph B F) (p : D ⊕ F → ℤ) :
    Localized (blockDisjointUnion G H) p ↔
      Localized G (fun e => p (.inl e)) ∧ Localized H (fun e => p (.inr e)) :=
  block_localized_iff G H _ _ (block_disjoint_meet A B) p

theorem block_disjoint_exists_localized_iff (G : MultiGraph A D) (H : MultiGraph B F) :
    (∃ p, Localized (blockDisjointUnion G H) p) ↔
      (∃ p, Localized G p) ∧ (∃ p, Localized H p) :=
  block_exists_localized_iff G H _ _ (block_disjoint_meet A B)

theorem block_wedge_cutBound_iff (G : MultiGraph (Option A) D) (H : MultiGraph (Option B) F)
    (k : ℕ) : CutBound (blockWedge G H) k ↔ CutBound G k ∧ CutBound H k :=
  block_cutBound_iff G H _ _ (block_wedge_meet A B) k

theorem block_wedge_bridgeless_iff (G : MultiGraph (Option A) D) (H : MultiGraph (Option B) F) :
    Bridgeless (blockWedge G H) ↔ Bridgeless G ∧ Bridgeless H :=
  block_wedge_cutBound_iff G H 2

theorem block_wedge_localized_iff (G : MultiGraph (Option A) D) (H : MultiGraph (Option B) F)
    (p : D ⊕ F → ℤ) : Localized (blockWedge G H) p ↔
      Localized G (fun e => p (.inl e)) ∧ Localized H (fun e => p (.inr e)) :=
  block_localized_iff G H _ _ (block_wedge_meet A B) p

theorem block_wedge_exists_localized_iff (G : MultiGraph (Option A) D) (H : MultiGraph (Option B) F) :
    (∃ p, Localized (blockWedge G H) p) ↔
      (∃ p, Localized G p) ∧ (∃ p, Localized H p) :=
  block_exists_localized_iff G H _ _ (block_wedge_meet A B)

end BlockModels

section SmallGraphMoves

variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq E] [DecidableEq V]

/-- Replace one edge p by two serial directed edges through a fresh vertex. -/
def subdivideEdge (G : MultiGraph V E) (p : E) : MultiGraph (V ⊕ Unit) (E ⊕ Unit) where
  src := Sum.elim (fun e => Sum.inl (G.src e)) (fun _ => Sum.inr ())
  dst := Sum.elim (fun e => if e = p then Sum.inr () else Sum.inl (G.dst e))
    (fun _ => Sum.inl (G.dst p))

def subdivideLiftCut (G : MultiGraph V E) (p : E) (S : Finset V) : Finset (V ⊕ Unit) :=
  S.disjSum (if G.dst p ∈ S then {()} else ∅)

theorem subdivide_lift_cut (G : MultiGraph V E) (p : E) (S : Finset V) :
    cutEdges (subdivideEdge G p) (subdivideLiftCut G p S) =
      (cutEdges G S).map Function.Embedding.inl := by
  ext e
  cases e with
  | inl e =>
    simp only [cutEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases he : e = p
    · subst e
      by_cases ht : G.dst p ∈ S <;> simp [subdivideEdge,subdivideLiftCut,ht]
    · simp [subdivideEdge,subdivideLiftCut,he]
  | inr t =>
    cases t
    simp only [cutEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases ht : G.dst p ∈ S <;> simp [subdivideEdge,subdivideLiftCut,ht]

theorem subdivide_cut_other_mem (G : MultiGraph V E) (p q : E) (hq : q ≠ p)
    (S : Finset (V ⊕ Unit)) :
    Sum.inl q ∈ cutEdges (subdivideEdge G p) S ↔ q ∈ cutEdges G S.toLeft := by
  simp only [cutEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  simp [subdivideEdge,hq]

theorem subdivide_cut_card (G : MultiGraph V E) (p : E) (S : Finset (V ⊕ Unit)) :
    (cutEdges (subdivideEdge G p) S).card =
      ((cutEdges G S.toLeft).erase p).card +
      (if ¬ (Sum.inl (G.src p) ∈ S ↔ Sum.inr () ∈ S) then 1 else 0) +
      (if ¬ (Sum.inr () ∈ S ↔ Sum.inl (G.dst p) ∈ S) then 1 else 0) := by
  let A := (cutEdges G S.toLeft).erase p
  let C := cutEdges (subdivideEdge G p) S
  have hleft : C.toLeft =
      if ¬ (Sum.inl (G.src p) ∈ S ↔ Sum.inr () ∈ S) then insert p A else A := by
    ext q
    simp only [C,Finset.mem_toLeft,cutEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hq : q = p
    · subst q
      by_cases hx : ¬ (Sum.inl (G.src p) ∈ S ↔ Sum.inr () ∈ S) <;>
        simp [A,subdivideEdge,hx]
    · by_cases hx : ¬ (Sum.inl (G.src p) ∈ S ↔ Sum.inr () ∈ S) <;>
        simp [A,cutEdges,subdivideEdge,hq,hx]
  have hright : C.toRight =
      if ¬ (Sum.inr () ∈ S ↔ Sum.inl (G.dst p) ∈ S) then {()} else ∅ := by
    ext t
    cases t
    simp only [C,Finset.mem_toRight,cutEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hx : ¬ (Sum.inr () ∈ S ↔ Sum.inl (G.dst p) ∈ S) <;>
      simp [subdivideEdge,hx]
  change C.card = A.card + _ + _
  rw [← Finset.card_toLeft_add_card_toRight,hleft,hright]
  have hins : (insert p A).card = A.card+1 := Finset.card_insert_of_notMem (by simp [A])
  by_cases h1 : ¬ (Sum.inl (G.src p) ∈ S ↔ Sum.inr () ∈ S) <;>
    by_cases h2 : ¬ (Sum.inr () ∈ S ↔ Sum.inl (G.dst p) ∈ S) <;>
    simp [h1,h2,hins,add_assoc]

theorem subdivide_restrict_cut_card (G : MultiGraph V E) (p : E)
    (S : Finset (V ⊕ Unit)) :
    (cutEdges G S.toLeft).card =
      ((cutEdges G S.toLeft).erase p).card +
      (if ¬ (Sum.inl (G.src p) ∈ S ↔ Sum.inl (G.dst p) ∈ S) then 1 else 0) := by
  have he : p ∈ cutEdges G S.toLeft ↔
      ¬ (Sum.inl (G.src p) ∈ S ↔ Sum.inl (G.dst p) ∈ S) := by simp [cutEdges]
  by_cases hp : p ∈ cutEdges G S.toLeft
  · have hc := Finset.card_erase_add_one hp
    simpa [he.mp hp] using hc.symm
  · simp [Finset.erase_eq_of_notMem hp,show ¬¬ (Sum.inl (G.src p) ∈ S ↔
      Sum.inl (G.dst p) ∈ S) from fun h => hp (he.mpr h)]

/-- Restricting an arbitrary cut never increases its size and the size
difference is either zero or two, even when p was originally a loop. -/
theorem subdivide_cut_card_delta (G : MultiGraph V E) (p : E)
    (S : Finset (V ⊕ Unit)) :
    (cutEdges (subdivideEdge G p) S).card = (cutEdges G S.toLeft).card ∨
    (cutEdges (subdivideEdge G p) S).card = (cutEdges G S.toLeft).card + 2 := by
  rw [subdivide_cut_card G p S,subdivide_restrict_cut_card G p S]
  by_cases h1 : Sum.inl (G.src p) ∈ S <;>
    by_cases h2 : Sum.inl (G.dst p) ∈ S <;>
    by_cases h3 : Sum.inr () ∈ S <;> simp [h1,h2,h3,add_assoc]

theorem subdivide_card_restrict_le (G : MultiGraph V E) (p : E)
    (S : Finset (V ⊕ Unit)) :
    (cutEdges G S.toLeft).card ≤ (cutEdges (subdivideEdge G p) S).card := by
  rcases subdivide_cut_card_delta G p S with h | h <;> omega

theorem subdivide_bridgeless_iff (G : MultiGraph V E) (p : E) :
    Bridgeless (subdivideEdge G p) ↔ Bridgeless G := by
  constructor
  · intro h S hs
    have hc : (cutEdges (subdivideEdge G p) (subdivideLiftCut G p S)).Nonempty := by
      rw [subdivide_lift_cut]
      exact hs.map
    have ht := h _ hc
    simpa [subdivide_lift_cut] using ht
  · intro h S hs
    have hpos := Finset.card_pos.mpr hs
    rcases subdivide_cut_card_delta G p S with he | he
    · have hp : 0 < (cutEdges G S.toLeft).card := by omega
      have hb := h _ (Finset.card_pos.mp hp)
      omega
    · omega

theorem subdivide_other_small_iff (G : MultiGraph V E) (p q : E) (hq : q ≠ p) :
    InSmallCut (subdivideEdge G p) (.inl q) ↔ InSmallCut G q := by
  constructor
  · rintro ⟨S,he,hc⟩
    exact ⟨S.toLeft,(subdivide_cut_other_mem G p q hq S).mp he,
      (subdivide_card_restrict_le G p S).trans hc⟩
  · rintro ⟨S,he,hc⟩
    refine ⟨subdivideLiftCut G p S,?_,?_⟩
    · rw [subdivide_lift_cut]
      simpa using he
    · simpa [subdivide_lift_cut] using hc

theorem subdivide_middle_cut (G : MultiGraph V E) (p : E) :
    cutEdges (subdivideEdge G p) {Sum.inr ()} =
      ({Sum.inl p, Sum.inr ()} : Finset (E ⊕ Unit)) := by
  ext e
  cases e with
  | inl e => by_cases h : e = p <;> simp [cutEdges,subdivideEdge,h]
  | inr t => cases t; simp [cutEdges,subdivideEdge]

theorem subdivide_serial_small (G : MultiGraph V E) (p : E) :
    InSmallCut (subdivideEdge G p) (.inl p) ∧ InSmallCut (subdivideEdge G p) (.inr ()) := by
  constructor <;> refine ⟨{Sum.inr ()},?_,?_⟩ <;>
    rw [subdivide_middle_cut] <;> simp

/-- Subdivision retains the old cut lower-bound condition but imposes
an additional universal upper bound of two on the admissible threshold. -/
theorem subdivide_cutBound_iff (G : MultiGraph V E) (p : E) (k : ℕ) :
    CutBound (subdivideEdge G p) k ↔ CutBound G k ∧ k ≤ 2 := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro S hs
      have hc : (cutEdges (subdivideEdge G p) (subdivideLiftCut G p S)).Nonempty := by
        rw [subdivide_lift_cut]
        exact hs.map
      simpa [subdivide_lift_cut] using h _ hc
    · have hc : (cutEdges (subdivideEdge G p) {Sum.inr ()}).Nonempty := by
        rw [subdivide_middle_cut]
        simp
      simpa [subdivide_middle_cut] using h _ hc
  · rintro ⟨h,hk⟩ S hs
    have hpos := Finset.card_pos.mpr hs
    rcases subdivide_cut_card_delta G p S with he | he
    · have hp : 0 < (cutEdges G S.toLeft).card := by omega
      have hb := h _ (Finset.card_pos.mp hp)
      omega
    · omega

/-- The new junction enforces equal serial currents. -/
theorem subdivide_mid_div (G : MultiGraph V E) (p : E) (f : E ⊕ Unit → ℤ) :
    divAt (subdivideEdge G p) f (.inr ()) = f (.inr ()) - f (.inl p) := by
  simp [divAt,subdivideEdge,Fintype.sum_sum_type]

def subdivideLiftCurrent (p : E) (f : E → ℤ) : E ⊕ Unit → ℤ :=
  Sum.elim f (fun _ => f p)

theorem subdivide_old_div (G : MultiGraph V E) (p : E) (f : E ⊕ Unit → ℤ)
    (x : V) :
    divAt (subdivideEdge G p) f (.inl x) =
      divAt G (fun e => f (.inl e)) x +
      (if G.dst p = x then f (.inl p) - f (.inr ()) else 0) := by
  classical
  have he : ∀ e : E,
      (if (subdivideEdge G p).dst (.inl e) = Sum.inl x then f (.inl e) else 0) =
      (if G.dst e = x then f (.inl e) else 0) -
        (if e = p then (if G.dst p = x then f (.inl p) else 0) else 0) := by
    intro e
    by_cases hp : e = p
    · subst e
      simp [subdivideEdge]
    · simp [subdivideEdge,hp]
  unfold divAt
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp only [subdivideEdge,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr_ne_inl,
    ite_false,Finset.sum_const_zero,add_zero,Fintype.sum_unique,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  split <;> ring

theorem subdivide_kirchhoff_iff (G : MultiGraph V E) (p : E) (f : E ⊕ Unit → ℤ) :
    IsKirchhoffFlow (subdivideEdge G p) f ↔
      IsKirchhoffFlow G (fun e => f (.inl e)) ∧ f (.inr ()) = f (.inl p) := by
  constructor
  · intro h
    have hs := h (.inr ())
    rw [subdivide_mid_div,sub_eq_zero] at hs
    refine ⟨?_,hs⟩
    intro x
    have hx := h (.inl x)
    simpa [subdivide_old_div,hs] using hx
  · rintro ⟨h,hs⟩ x
    cases x with
    | inl x => simp [subdivide_old_div,hs,h x]
    | inr t => cases t; simp [subdivide_mid_div,hs]

theorem subdivide_nz_iff (G : MultiGraph V E) (p : E) (k : ℕ) (f : E ⊕ Unit → ℤ) :
    IsNZFlow (subdivideEdge G p) k f ↔
      IsNZFlow G k (fun e => f (.inl e)) ∧ f (.inr ()) = f (.inl p) := by
  constructor
  · intro h
    obtain ⟨hf,hs⟩ := (subdivide_kirchhoff_iff G p f).mp h.1
    exact ⟨⟨hf,fun e => h.2 (.inl e)⟩,hs⟩
  · rintro ⟨h,hs⟩
    refine ⟨(subdivide_kirchhoff_iff G p f).mpr ⟨h.1,hs⟩,?_⟩
    intro e
    cases e with
    | inl e => exact h.2 e
    | inr t => cases t; simpa [hs] using h.2 p

/-- Exact reduction: subdivision drops precisely the localization bound on
the selected original edge, since both serial edges lie in a two-edge cut. -/
theorem subdivide_localized_iff (G : MultiGraph V E) (p : E) (f : E ⊕ Unit → ℤ) :
    Localized (subdivideEdge G p) f ↔
      (IsNZFlow G 5 (fun e => f (.inl e)) ∧ f (.inr ()) = f (.inl p)) ∧
      ∀ q : E, q ≠ p → ¬ InSmallCut G q → |f (.inl q)| ≤ 2 := by
  constructor
  · intro h
    refine ⟨(subdivide_nz_iff G p 5 f).mp h.1,?_⟩
    intro q hq hn
    exact h.2 (.inl q) (fun hp => hn ((subdivide_other_small_iff G p q hq).mp hp))
  · rintro ⟨h,hb⟩
    refine ⟨(subdivide_nz_iff G p 5 f).mpr h,?_⟩
    intro e he
    cases e with
    | inl q =>
      by_cases hq : q = p
      · subst q; exact False.elim (he (subdivide_serial_small G p).1)
      · exact hb q hq (fun hh => he ((subdivide_other_small_iff G p q hq).mpr hh))
    | inr t =>
      cases t
      exact False.elim (he (subdivide_serial_small G p).2)

theorem subdivide_localized_lift (G : MultiGraph V E) (p : E) (f : E → ℤ)
    (hf : Localized G f) :
    Localized (subdivideEdge G p) (subdivideLiftCurrent p f) := by
  apply (subdivide_localized_iff G p _).mpr
  exact ⟨⟨hf.1,rfl⟩,fun q _ hq => hf.2 q hq⟩

theorem subdivide_localized_contract (G : MultiGraph V E) (p : E)
    (f : E ⊕ Unit → ℤ) (hf : Localized (subdivideEdge G p) f)
    (hp : InSmallCut G p ∨ |f (.inl p)| ≤ 2) :
    Localized G (fun e => f (.inl e)) := by
  obtain ⟨⟨hn,_⟩,hb⟩ := (subdivide_localized_iff G p f).mp hf
  refine ⟨hn,?_⟩
  intro q hq
  by_cases he : q = p
  · subst q
    exact hp.resolve_left hq
  · exact hb q he hq

theorem subdivide_exists_relaxed_iff (G : MultiGraph V E) (p : E) :
    (∃ f, Localized (subdivideEdge G p) f) ↔
      ∃ f : E → ℤ, IsNZFlow G 5 f ∧
        ∀ q : E, q ≠ p → ¬ InSmallCut G q → |f q| ≤ 2 := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨⟨hn,_⟩,hb⟩ := (subdivide_localized_iff G p f).mp hf
    exact ⟨_,hn,hb⟩
  · rintro ⟨f,hn,hb⟩
    refine ⟨subdivideLiftCurrent p f,?_⟩
    exact (subdivide_localized_iff G p _).mpr ⟨⟨hn,rfl⟩,hb⟩

theorem subdivide_exists_localized_iff_of_small (G : MultiGraph V E) (p : E)
    (hp : InSmallCut G p) :
    (∃ f, Localized (subdivideEdge G p) f) ↔ ∃ f, Localized G f := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨_,subdivide_localized_contract G p f hf (Or.inl hp)⟩
  · rintro ⟨f,hf⟩
    exact ⟨_,subdivide_localized_lift G p f hf⟩

/-- Adding a single loop has no effect on any cut or divergence. -/
def addLoop (G : MultiGraph V E) (x : V) : MultiGraph V (E ⊕ Unit) where
  src := Sum.elim G.src (fun _ => x)
  dst := Sum.elim G.dst (fun _ => x)

omit [DecidableEq E] in
theorem addLoop_cut (G : MultiGraph V E) (x : V) (S : Finset V) :
    cutEdges (addLoop G x) S = (cutEdges G S).map Function.Embedding.inl := by
  ext e
  cases e with
  | inl q =>
    simp only [cutEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    simp [addLoop]
  | inr t =>
    cases t
    simp only [cutEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    simp [addLoop]

omit [DecidableEq E] in
theorem addLoop_cutBound_iff (G : MultiGraph V E) (x : V) (k : ℕ) :
    CutBound (addLoop G x) k ↔ CutBound G k := by
  constructor
  · intro h S hs
    have hc : (cutEdges (addLoop G x) S).Nonempty := by rw [addLoop_cut]; exact hs.map
    simpa [addLoop_cut] using h S hc
  · intro h S hs
    have hc : (cutEdges G S).Nonempty := by simpa [addLoop_cut] using hs
    simpa [addLoop_cut] using h S hc

omit [DecidableEq E] in
theorem addLoop_small_iff (G : MultiGraph V E) (x : V) (q : E) :
    InSmallCut (addLoop G x) (.inl q) ↔ InSmallCut G q := by
  constructor
  · rintro ⟨S,he,hc⟩
    exact ⟨S,by simpa [addLoop_cut] using he,by simpa [addLoop_cut] using hc⟩
  · rintro ⟨S,he,hc⟩
    exact ⟨S,by simpa [addLoop_cut] using he,by simpa [addLoop_cut] using hc⟩

omit [DecidableEq E] in
theorem addLoop_new_protected (G : MultiGraph V E) (x : V) :
    ¬ InSmallCut (addLoop G x) (.inr ()) := by
  rintro ⟨S,he,_⟩
  simp [addLoop_cut] at he

omit [DecidableEq E] in
theorem addLoop_div (G : MultiGraph V E) (x y : V) (f : E ⊕ Unit → ℤ) :
    divAt (addLoop G x) f y = divAt G (fun e => f (.inl e)) y := by
  simp [divAt,addLoop,Fintype.sum_sum_type]
  exact add_sub_add_right_eq_sub _ _ _

omit [DecidableEq E] in
theorem addLoop_localized_iff (G : MultiGraph V E) (x : V) (f : E ⊕ Unit → ℤ) :
    Localized (addLoop G x) f ↔
      Localized G (fun e => f (.inl e)) ∧ 1 ≤ |f (.inr ())| ∧ |f (.inr ())| ≤ 2 := by
  constructor
  · intro h
    refine ⟨⟨⟨fun y => ?_,fun q => h.1.2 (.inl q)⟩,?_⟩,
      (h.1.2 (.inr ())).1,h.2 (.inr ()) (addLoop_new_protected G x)⟩
    · simpa [←addLoop_div G x y f] using h.1.1 y
    · intro q hn
      exact h.2 (.inl q) (fun hs => hn ((addLoop_small_iff G x q).mp hs))
  · rintro ⟨h,hl,hu⟩
    refine ⟨⟨fun y => ?_,?_⟩,?_⟩
    · rw [addLoop_div]; exact h.1.1 y
    · intro e
      cases e with
      | inl q => exact h.1.2 q
      | inr t =>
      cases t
      change 1 ≤ |f (.inr ())| ∧ |f (.inr ())| < 5
      exact ⟨hl,by omega⟩
    · intro e he
      cases e with
      | inl q => exact h.2 q (fun hh => he ((addLoop_small_iff G x q).mpr hh))
      | inr t => cases t; exact hu

omit [DecidableEq E] in
theorem addLoop_exists_localized_iff (G : MultiGraph V E) (x : V) :
    (∃ f, Localized (addLoop G x) f) ↔ ∃ f, Localized G f := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,((addLoop_localized_iff G x f).mp h).1⟩
  · rintro ⟨f,h⟩
    refine ⟨Sum.elim f (fun _ => 1), (addLoop_localized_iff G x _).mpr ?_⟩
    exact ⟨h,by norm_num,by norm_num⟩

end SmallGraphMoves

/-- A flowwise counterexample to reverse localization under subdivision. -/
def sub90ExampleGraph : MultiGraph Bool (Fin 4) :=
  ⟨fun _ => false, fun _ => true⟩

def sub90ExampleFlow (e : Fin 4) : ℤ :=
  if e = 0 then 3 else if e = 1 then 1 else -2

theorem sub90Example_protected (e : Fin 4) : ¬ InSmallCut sub90ExampleGraph e := by
  rintro ⟨S,he,hc⟩
  have hs : ¬(false ∈ S ↔ true ∈ S) := (Finset.mem_filter.mp he).2
  have hcut : cutEdges sub90ExampleGraph S = Finset.univ := by
    ext q
    simp [cutEdges,sub90ExampleGraph,hs]
  rw [hcut] at hc
  norm_num at hc

theorem sub90Example_NZ : IsNZFlow sub90ExampleGraph 5 sub90ExampleFlow := by
  constructor
  · intro x
    cases x <;> decide +kernel
  · intro e
    fin_cases e <;> decide +kernel

theorem sub90Example_not_localized : ¬ Localized sub90ExampleGraph sub90ExampleFlow := by
  intro h
  have hm := h.2 0 (sub90Example_protected 0)
  norm_num [sub90ExampleFlow] at hm

theorem sub90Example_subdivision_localized :
    Localized (subdivideEdge sub90ExampleGraph 0) (subdivideLiftCurrent 0 sub90ExampleFlow) := by
  apply (subdivide_localized_iff sub90ExampleGraph 0 _).mpr
  refine ⟨⟨sub90Example_NZ,rfl⟩,?_⟩
  intro q hq _
  change |sub90ExampleFlow q| ≤ 2
  fin_cases q
  · exact False.elim (hq rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel

end NextRiemannChallenge.CampaignXXXIPhaseTwo
