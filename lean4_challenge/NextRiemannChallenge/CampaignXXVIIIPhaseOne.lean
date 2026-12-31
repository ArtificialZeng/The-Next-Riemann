module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Pi

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge.CampaignXXVIII
open scoped BigOperators
universe u v

structure CubicMultiGraph (V : Type u) (E : Type v) [Fintype E] [DecidableEq V] where
  src : E → V
  tgt : E → V
  loopless : ∀ e, src e ≠ tgt e
  degree : ∀ v, (Finset.univ.filter fun e => src e=v ∨ tgt e=v).card=3

variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] [DecidableEq E]

def Incident (G : CubicMultiGraph V E) (e : E) (v : V) : Prop :=
  G.src e=v ∨ G.tgt e=v

instance (G : CubicMultiGraph V E) (e : E) (v : V) : Decidable (Incident G e v) := by
  unfold Incident; infer_instance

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

theorem complementCurrentLaw_implies_tutteFiveFlow {k : ℕ} (h : ComplementCurrentLaw.{u,v} k) :
    TutteFiveFlow.{u,v} := by
  intro V E _ _ _ _ G hb
  obtain ⟨Ms, fs, _, _, _, hz⟩ := h V E G hb
  exact ⟨fun e => ∑ i, fs i e, hz⟩

theorem complementCurrentLaw_implies_bergeFulkerson {k : ℕ} (h : ComplementCurrentLaw.{u,v} k) :
    BergeFulkerson.{u,v} := by
  intro V E _ _ _ _ G hb
  obtain ⟨Ms, _, hcover, _, _, _⟩ := h V E G hb
  exact ⟨Ms,hcover⟩

theorem activeComplementWitness_mono (G : CubicMultiGraph V E) {k l : ℕ}
    (hk : k ≤ l) (h : ActiveComplementWitness G k) : ActiveComplementWitness G l := by
  obtain ⟨Ms, fs, hm, hf, hc, hz⟩ := h
  exact ⟨Ms,fs,hm,hf,hc.trans hk,hz⟩

omit [DecidableEq E] in
theorem flow_add (G : CubicMultiGraph V E) {f g : E → ZMod 5}
    (hf : Flow G f) (hg : Flow G g) : Flow G (f+g) := by
  intro v
  change ∑ e, ((if G.src e=v then f e+g e else 0) - (if G.tgt e=v then f e+g e else 0))=0
  calc
    _ = (∑ e, ((if G.src e=v then f e else 0) - (if G.tgt e=v then f e else 0))) +
        (∑ e, ((if G.src e=v then g e else 0) - (if G.tgt e=v then g e else 0))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring
    _ = 0 := by rw [hf v, hg v, add_zero]

omit [DecidableEq E] in
theorem flow_scale (G : CubicMultiGraph V E) (f : E → ZMod 5)
    (h : Flow G f) (a : ZMod 5) : Flow G (fun e=>a*f e) := by
  intro v
  unfold Flow at h
  calc
    _ = ∑ e, a*((if G.src e=v then f e else 0)-(if G.tgt e=v then f e else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring
    _ = 0 := by rw [←Finset.mul_sum,h v,mul_zero]

theorem activeComplementWitness_two_classOne (G : CubicMultiGraph V E) [Nonempty V]
    (h : ActiveComplementWitness G 2) : ClassOne G := by
  classical
  obtain ⟨Ms,fs,hcover,hfs,hcard,hz⟩ := h
  let A : Finset (Fin 6) := Finset.univ.filter fun i => fs i≠0
  have hnon (e : E) : ∃ i ∈ A, e ∉ Ms i := by
    by_contra! hn
    apply hz.2 e
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i∈A
    · exact (hfs i).2 e (hn i hi)
    · have he : fs i=0 := by simpa [A] using hi
      simp [he]
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := (hcover.1 0) v
  obtain ⟨e,he⟩ : ((Ms 0).filter (fun e=>Incident G e v)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨i,hi,_⟩ := hnon e
  have hmi := (hcover.1 i) v
  obtain ⟨f,hf⟩ : ((Ms i).filter (fun e=>Incident G e v)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨j,hj,hjout⟩ := hnon f
  have hij : i≠j := fun heq => hjout (heq ▸ (Finset.mem_filter.mp hf).1)
  have hsub : {i,j} ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hi
    · exact hj
  have hA : A={i,j} := (Finset.eq_of_subset_of_card_le hsub (by
    change A.card≤2 at hcard
    simpa [hij] using hcard)).symm
  refine ⟨Ms i,Ms j,hcover.1 i,hcover.1 j,Finset.disjoint_left.mpr ?_⟩
  intro e hei hej
  obtain ⟨l,hl,hout⟩ := hnon e
  rw [hA] at hl
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl
  · exact hout hei
  · exact hout hej

end NextRiemannChallenge.CampaignXXVIII

namespace NextRiemannChallenge.CampaignXXVIII
open scoped BigOperators
universe u v
variable {V : Type u} {E : Type v} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
theorem incidence_double_count (G : CubicMultiGraph V E) (S : Finset V) (C : Finset E) :
    (∑ v ∈ S, (C.filter fun e => Incident G e v).card) =
    ∑ e ∈ C, (S.filter fun v => Incident G e v).card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

omit [DecidableEq E] in
theorem incident_endpoints (G : CubicMultiGraph V E) (e : E) :
    (Finset.univ.filter fun v => Incident G e v) = {G.src e,G.tgt e} := by
  ext v
  simp [Incident, eq_comm]

omit [DecidableEq E] in
theorem incidence_edge_le_two (G : CubicMultiGraph V E) (S : Finset V) (e : E) :
    (S.filter fun v => Incident G e v).card ≤ 2 := by
  have hsub : S.filter (fun v => Incident G e v) ⊆ Finset.univ.filter (fun v => Incident G e v) := by
    intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩
  exact (Finset.card_le_card hsub).trans (by rw [incident_endpoints]; simp [G.loopless e])

omit [Fintype V] in
theorem complement_degree_two (G : CubicMultiGraph V E) (M : Finset E)
    (hm : IsPerfectMatching G M) (v : V) :
    ((Finset.univ \ M).filter fun e => Incident G e v).card = 2 := by
  have hd : (Finset.univ.filter fun e=>Incident G e v).card=3 := G.degree v
  have hM := hm v
  have hs := Finset.card_filter_add_card_filter_not (s:=Finset.univ.filter fun e=>Incident G e v)
    (p:=fun e=>e∈M)
  have he1 : (Finset.univ.filter (fun e=>Incident G e v)).filter (fun e=>e∈M)
      = M.filter (fun e=>Incident G e v) := by ext; simp [and_comm]
  have he2 : (Finset.univ.filter (fun e=>Incident G e v)).filter (fun e=>e∉M)
      = (Finset.univ \ M).filter (fun e=>Incident G e v) := by ext; simp [and_comm]
  rw [he1,he2,hd,hM] at hs
  omega

/-- Hall's theorem applied to the vertex-edge incidence graph of a 2-factor
gives a bijective choice of one outgoing edge per vertex. Parallel edges
remain distinct occurrences throughout. -/
theorem twoRegular_choice (G : CubicMultiGraph V E) (C : Finset E)
    (hd : ∀ v, (C.filter fun e=>Incident G e v).card=2) :
    ∃ g : V→E, Function.Injective g ∧
      (∀ v, g v∈C ∧ Incident G (g v) v) ∧ ∀ e∈C, ∃ v, g v=e := by
  classical
  let t (v:V) := C.filter fun e => Incident G e v
  have hHall (S : Finset V) : S.card ≤ (S.biUnion t).card := by
    let U := S.biUnion t
    have he (v:V) (hv:v∈S) : U.filter (fun e=>Incident G e v) = t v := by
      ext e
      constructor
      · intro hm
        obtain ⟨hmem,hinc⟩ := Finset.mem_filter.mp hm
        obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp hmem
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,hinc⟩
      · intro hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v,hv,hm⟩,(Finset.mem_filter.mp hm).2⟩
    have h1 : (∑ v∈S,(U.filter fun e=>Incident G e v).card) = 2*S.card := by
      calc
        _ = ∑ _v∈S, (2:ℕ) := Finset.sum_congr rfl (fun v hv => by rw [he v hv]; exact hd v)
        _ = _ := by simp [Nat.mul_comm]
    have h2 : (∑ e∈U,(S.filter fun v=>Incident G e v).card) ≤ 2*U.card := by
      calc
        _ ≤ ∑ _e∈U, (2:ℕ) := Finset.sum_le_sum (fun e _ => incidence_edge_le_two G S e)
        _ = _ := by simp [Nat.mul_comm]
    rw [incidence_double_count] at h1
    change S.card ≤ U.card; omega
  obtain ⟨g,hgi,hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hcardC : C.card=Fintype.card V := by
    have h1 : (∑ v : V,(C.filter fun e=>Incident G e v).card)=2*Fintype.card V := by simp [hd,Nat.mul_comm]
    rw [incidence_double_count] at h1
    have h2 : (∑ e∈C,(Finset.univ.filter fun v=>Incident G e v).card)=2*C.card := by
      simp [incident_endpoints,G.loopless,Nat.mul_comm]
    omega
  have hImg : Finset.univ.image g = C := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp (hg w)).1
    · rw [Finset.card_image_of_injective _ hgi, Finset.card_univ, hcardC]
  refine ⟨g,hgi,fun v=>Finset.mem_filter.mp (hg v),?_⟩
  intro e he
  obtain ⟨w,_,hw⟩ := Finset.mem_image.mp (hImg.symm ▸ he)
  exact ⟨w,hw⟩

theorem twoRegular_signed_flow (G : CubicMultiGraph V E) (C : Finset E)
    (hd : ∀ v, (C.filter fun e=>Incident G e v).card=2) :
    ∃ f : E → ZMod 5, Flow G f ∧
      (∀ e∈C, f e=1 ∨ f e = -1) ∧ (∀ e∉C, f e=0) := by
  classical
  obtain ⟨g,hgi,hg,hgc⟩ := twoRegular_choice G C hd
  let f : E → ZMod 5 := fun e=>if e∈C then if g (G.src e)=e then 1 else -1 else 0
  have hchoose (e:E) (he:e∈C) : g (G.src e)=e ∨ g (G.tgt e)=e := by
    obtain ⟨w,hw⟩ := hgc e he
    rcases (hg w).2 with hs|ht
    · left; rw [←hw,hs]
    · right; rw [←hw,ht]
  have hexcl (e:E) (hs:g (G.src e)=e) : g (G.tgt e)≠e :=
    fun ht => G.loopless e (hgi (hs.trans ht.symm))
  refine ⟨f, ?_, fun e he=>by simp only [f,ite_eq_left he]; split_ifs <;> simp,
    fun e he=>by simp [f,he]⟩
  intro v
  have hterm (e:E) :
      ((if G.src e=v then f e else 0)-(if G.tgt e=v then f e else 0)) =
      if e∈C ∧ Incident G e v then (if g v=e then 1 else -1) else 0 := by
    by_cases he:e∈C
    · by_cases hs:G.src e=v
      · have ht:G.tgt e≠v := fun ht=>G.loopless e (hs.trans ht.symm)
        simp [f,he,hs,ht,Incident]
      · by_cases ht:G.tgt e=v
        · rcases hchoose e he with hc|hc
          · have hnv : g v≠e := by rw [←ht]; exact hexcl e hc
            simp [f,he,hs,ht,Incident,hc,hnv]
          · have hn : g (G.src e)≠e := fun h=>hexcl e h hc
            have hv : g v=e := by rw [←ht]; exact hc
            simp [f,he,hs,ht,Incident,hn,hv]
        · simp [hs,ht,Incident]
    · simp [f,he]
  simp_rw [hterm]
  rw [←Finset.sum_filter]
  have heq : Finset.univ.filter (fun e=>e∈C ∧ Incident G e v) =
      C.filter (fun e=>Incident G e v) := by ext; simp
  rw [heq]
  let A := C.filter (fun e=>Incident G e v)
  have hmem : g v ∈ A := Finset.mem_filter.mpr (hg v)
  have hsize : A.card=2 := hd v
  have hErase : (A.erase (g v)).card=1 := by rw [Finset.card_erase_of_mem hmem,hsize]
  have hsum : (∑ e ∈ A.erase (g v), (if g v=e then (1:ZMod 5) else -1)) = -1 := by
    calc
      _ = ∑ _e ∈ A.erase (g v), (-1:ZMod 5) := by
        apply Finset.sum_congr rfl
        intro e he
        have hn := (Finset.mem_erase.mp he).1
        simp [Ne.symm hn]
      _ = _ := by simp [hErase]
  change (∑ e∈A, (if g v=e then (1:ZMod 5) else -1))=0
  rw [← Finset.sum_erase_add _ _ hmem,hsum,ite_eq_left rfl]
  simp

theorem perfectMatching_complement_signedFlow (G : CubicMultiGraph V E) (M : Finset E)
    (hm : IsPerfectMatching G M) :
    ∃ f : E→ZMod 5, ComplementSupported G M f ∧
      ∀ e∉M, f e=1 ∨ f e = -1 := by
  obtain ⟨f,hf,h1,h0⟩ := twoRegular_signed_flow G (Finset.univ \ M) (complement_degree_two G M hm)
  refine ⟨f,⟨hf,fun e he=>h0 e (by simp [he])⟩,fun e he=>h1 e (by simp [he])⟩

end NextRiemannChallenge.CampaignXXVIII

namespace NextRiemannChallenge.CampaignXXVIII
open scoped BigOperators
universe u v
variable {V : Type u} {E : Type v} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]

omit [Fintype V] in
theorem disjointMatching_complement (G : CubicMultiGraph V E) (A B : Finset E)
    (hA : IsPerfectMatching G A) (hB : IsPerfectMatching G B) (hAB : Disjoint A B) :
    IsPerfectMatching G (Finset.univ \ (A∪B)) := by
  have hU(v:V) : ((A∪B).filter fun e=>Incident G e v).card = 2 := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    · rw [hA v,hB v]
    · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hAB
  intro v
  have hd : (Finset.univ.filter fun e=>Incident G e v).card=3 := G.degree v
  have hs := Finset.card_filter_add_card_filter_not
    (s:=Finset.univ.filter fun e=>Incident G e v) (p:=fun e=>e∈A∪B)
  have he1 : (Finset.univ.filter (fun e=>Incident G e v)).filter (fun e=>e∈A∪B)
      =(A∪B).filter (fun e=>Incident G e v) := by ext; simp [and_comm]
  have he2 : (Finset.univ.filter (fun e=>Incident G e v)).filter (fun e=>e∉A∪B)
      =(Finset.univ \ (A∪B)).filter (fun e=>Incident G e v) := by ext; simp [and_comm]
  rw [he1,he2,hd,hU v] at hs
  omega

omit [Fintype V] in
theorem classOne_bfCover (G : CubicMultiGraph V E)
    (A B : Finset E) (hA : IsPerfectMatching G A) (hB : IsPerfectMatching G B)
    (hAB : Disjoint A B) :
    BFCover G ![A,B,Finset.univ \ (A∪B),A,B,Finset.univ \ (A∪B)] := by
  classical
  let C : Finset E := Finset.univ \ (A∪B)
  change BFCover G ![A,B,C,A,B,C]
  have hC := disjointMatching_complement G A B hA hB hAB
  refine ⟨?_,?_⟩
  · intro i; fin_cases i <;> first | exact hA | exact hB | exact hC
  · intro e
    by_cases heA : e∈A
    · have heB : e∉B := fun heB=>Finset.disjoint_left.mp hAB heA heB
      have heC : e∉C := by simp [C,heA]
      have hs : (Finset.univ.filter fun i : Fin 6=>e∈(![A,B,C,A,B,C] : Fin 6→Finset E) i)={0,3} := by
        ext i; fin_cases i <;> simp [heA,heB,heC]
      rw [hs]; decide
    · by_cases heB : e∈B
      · have heC : e∉C := by simp [C,heB]
        have hs : (Finset.univ.filter fun i : Fin 6=>e∈(![A,B,C,A,B,C] : Fin 6→Finset E) i)={1,4} := by
          ext i; fin_cases i <;> simp [heA,heB,heC]
        rw [hs]; decide
      · have heC : e∈C := by simp [C,heA,heB]
        have hs : (Finset.univ.filter fun i : Fin 6=>e∈(![A,B,C,A,B,C] : Fin 6→Finset E) i)={2,5} := by
          ext i; fin_cases i <;> simp [heA,heB,heC]
        rw [hs]; decide

theorem classOne_activeComplementWitness_two (G : CubicMultiGraph V E)
    (h : ClassOne G) : ActiveComplementWitness G 2 := by
  classical
  obtain ⟨A,B,hA,hB,hAB⟩ := h
  obtain ⟨f,hf,hfSign⟩ := perfectMatching_complement_signedFlow G A hA
  obtain ⟨g,hg,hgSign⟩ := perfectMatching_complement_signedFlow G B hB
  let C : Finset E := Finset.univ \ (A∪B)
  let Ms : Fin 6→Finset E := ![A,B,C,A,B,C]
  let g2 : E→ZMod 5 := fun e=>2*g e
  let fs : Fin 6→E→ZMod 5 := ![f,g2,0,0,0,0]
  have hz0 (M:Finset E) : ComplementSupported G M 0 := by
    constructor
    · intro v; simp
    · intro e _; rfl
  have hg2 : ComplementSupported G B g2 :=
    ⟨flow_scale G g hg.1 2,fun e he=>by simp [g2,hg.2 e he]⟩
  have hsum : (fun e=>∑ i, fs i e) = f+g2 := by
    funext e
    simp [fs, Fin.sum_univ_succ]
  refine ⟨Ms,fs,classOne_bfCover G A B hA hB hAB,?_,?_,?_⟩
  · intro i; fin_cases i
    · exact hf
    · exact hg2
    all_goals exact hz0 _
  · have he : (Finset.univ.filter fun i : Fin 6 => fs i ≠ 0) ⊆ {0,1} := by
      intro i hi
      have hn := (Finset.mem_filter.mp hi).2
      fin_cases i <;> simp [fs] at hn ⊢
    exact (Finset.card_le_card he).trans (by decide)
  · rw [hsum]
    refine ⟨flow_add G hf.1 hg2.1,?_⟩
    intro e
    change f e+2*g e≠0
    by_cases heA : e∈A
    · have heB : e∉B := fun heB=>Finset.disjoint_left.mp hAB heA heB
      rw [hf.2 e heA]
      rcases hgSign e heB with hg'|hg' <;> rw [hg'] <;> decide
    · by_cases heB : e∈B
      · rw [hg.2 e heB]
        rcases hfSign e heA with hf'|hf' <;> rw [hf'] <;> decide
      · rcases hfSign e heA with hf'|hf' <;> rcases hgSign e heB with hg'|hg' <;> rw [hf',hg'] <;> decide

theorem activeComplementWitness_two_iff_classOne (G : CubicMultiGraph V E) :
    ActiveComplementWitness G 2 ↔ ClassOne G := by
  constructor
  · intro h
    cases isEmpty_or_nonempty V with
    | inl hV =>
      let : IsEmpty V := hV
      exact ⟨∅,∅,isEmptyElim,isEmptyElim,Finset.disjoint_empty_left _⟩
    | inr hV =>
      let : Nonempty V := hV
      exact activeComplementWitness_two_classOne G h
  · exact classOne_activeComplementWitness_two G

end NextRiemannChallenge.CampaignXXVIII
namespace NextRiemannChallenge.CampaignXXVIII
open scoped BigOperators
open Finset

def bipartite33 : CubicMultiGraph (Fin 6) (Fin 9) where
  src := ![0,0,0,1,1,1,2,2,2]
  tgt := ![3,4,5,3,4,5,3,4,5]
  loopless := by decide
  degree := by decide

def bipartite33Cover : Fin 6 → Finset (Fin 9) :=
  ![{0,4,8},{1,5,6},{2,3,7},{0,4,8},{1,5,6},{2,3,7}]

def bipartite33Flow : Fin 9 → ZMod 5 :=
  ![1,1,3,1,3,1,3,1,1]

theorem bipartite33_cover : BFCover bipartite33 bipartite33Cover := by
  unfold BFCover IsPerfectMatching Incident
  decide

theorem bipartite33_flow : NowhereZeroFlow bipartite33 bipartite33Flow := by
  unfold NowhereZeroFlow Flow
  decide

theorem bipartite33_flow_rows_cols (f : Fin 9 → ZMod 5) (h : Flow bipartite33 f) :
    f 0+f 1+f 2=0 ∧ f 3+f 4+f 5=0 ∧ f 6+f 7+f 8=0 ∧
    f 0+f 3+f 6=0 ∧ f 1+f 4+f 7=0 ∧ f 2+f 5+f 8=0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp [bipartite33, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
  exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination h2,
    by linear_combination -h3, by linear_combination -h4, by linear_combination -h5⟩

theorem bipartite33_complement_diagonal (i : Fin 6) (f : Fin 9 → ZMod 5)
    (hf : ComplementSupported bipartite33 (bipartite33Cover i) f) : f 0=f 4 := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := bipartite33_flow_rows_cols f hf.1
  fin_cases i
  · have z0 := hf.2 0 (by decide)
    have z4 := hf.2 4 (by decide)
    exact z0.trans z4.symm
  · have z5 := hf.2 5 (by decide)
    have z6 := hf.2 6 (by decide)
    linear_combination h0 - h5 + h2 - h4 + z5 - z6
  · have z2 := hf.2 2 (by decide)
    have z7 := hf.2 7 (by decide)
    linear_combination h0 - h4 - z2 + z7
  · have z0 := hf.2 0 (by decide)
    have z4 := hf.2 4 (by decide)
    exact z0.trans z4.symm
  · have z5 := hf.2 5 (by decide)
    have z6 := hf.2 6 (by decide)
    linear_combination h0 - h5 + h2 - h4 + z5 - z6
  · have z2 := hf.2 2 (by decide)
    have z7 := hf.2 7 (by decide)
    linear_combination h0 - h4 - z2 + z7

theorem fixedCover_not_arbitrary_pair :
    BFCover bipartite33 bipartite33Cover ∧ NowhereZeroFlow bipartite33 bipartite33Flow ∧
      ¬ ∃ fs : Fin 6 → Fin 9 → ZMod 5,
        (∀ i, ComplementSupported bipartite33 (bipartite33Cover i) (fs i)) ∧
        (∀ e, bipartite33Flow e = ∑ i, fs i e) := by
  refine ⟨bipartite33_cover, bipartite33_flow, ?_⟩
  rintro ⟨fs,hfs,hs⟩
  have h : bipartite33Flow 0 = bipartite33Flow 4 := calc
    _ = ∑ i, fs i 0 := hs 0
    _ = ∑ i, fs i 4 := Finset.sum_congr rfl (fun i _ => bipartite33_complement_diagonal i (fs i) (hfs i))
    _ = _ := (hs 4).symm
  exact (by decide : bipartite33Flow 0 ≠ bipartite33Flow 4) h

end NextRiemannChallenge.CampaignXXVIII
namespace NextRiemannChallenge.CampaignXXVIII

def tripleParallel : CubicMultiGraph (Fin 2) (Fin 3) where
  src := fun _ => 0
  tgt := fun _ => 1
  loopless := by decide
  degree := by decide

theorem tripleParallel_classOne : ClassOne tripleParallel := by
  refine ⟨{0}, {1}, ?_, ?_, by decide⟩ <;>
    unfold IsPerfectMatching Incident <;> decide

theorem tripleParallel_bridgeless : Bridgeless tripleParallel := by
  intro e
  fin_cases e
  · exact Relation.ReflTransGen.single ⟨1, by decide⟩
  · exact Relation.ReflTransGen.single ⟨0, by decide⟩
  · exact Relation.ReflTransGen.single ⟨0, by decide⟩

theorem tripleParallel_activeTwo : ActiveComplementWitness tripleParallel 2 :=
  classOne_activeComplementWitness_two tripleParallel tripleParallel_classOne

end NextRiemannChallenge.CampaignXXVIII

namespace NextRiemannChallenge.CampaignXXVIII

universe u v

def ThreeComplementCurrentLaw : Prop := ComplementCurrentLaw.{u,v} 3

theorem threeComplementCurrentLaw_implies_tutteFiveFlow (h : ThreeComplementCurrentLaw.{u,v}) :
    TutteFiveFlow.{u,v} :=
  complementCurrentLaw_implies_tutteFiveFlow h

theorem threeComplementCurrentLaw_implies_bergeFulkerson (h : ThreeComplementCurrentLaw.{u,v}) :
    BergeFulkerson.{u,v} :=
  complementCurrentLaw_implies_bergeFulkerson h

theorem classOne_activeThree {V : Type u} {E : Type v} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : CubicMultiGraph V E) (h : ClassOne G) :
    ActiveComplementWitness G 3 :=
  activeComplementWitness_mono G (by decide : 2 ≤ 3) (classOne_activeComplementWitness_two G h)

end NextRiemannChallenge.CampaignXXVIII
namespace NextRiemannChallenge.CampaignXXVIII
open scoped BigOperators

def petersenGraph : CubicMultiGraph (Fin 10) (Fin 15) where
  src := ![0,0,0,1,1,2,2,3,3,4,5,5,6,6,7]
  tgt := ![1,4,5,2,6,3,7,4,8,9,7,8,8,9,9]
  loopless := by decide
  degree := by decide

def petersenMatchings : Fin 6 → Finset (Fin 15) := ![{0,5,9,10,12},{0,6,7,11,13},{1,3,8,10,13},{1,4,5,11,14},{2,3,7,12,14},{2,4,6,8,9}]

theorem petersenBF : BFCover petersenGraph petersenMatchings := by
  unfold BFCover IsPerfectMatching Incident
  decide

theorem petersenStep (e f : Fin 15) (x y : Fin 10)
    (h : f ≠ e ∧ ((petersenGraph.src f = x ∧ petersenGraph.tgt f = y) ∨
      (petersenGraph.tgt f = x ∧ petersenGraph.src f = y))) :
    Relation.ReflTransGen
      (fun v w => ∃ f, f ≠ e ∧ ((petersenGraph.src f=v ∧ petersenGraph.tgt f=w) ∨
         (petersenGraph.tgt f=v ∧ petersenGraph.src f=w))) x y :=
  Relation.ReflTransGen.single ⟨f,h⟩

theorem petersenBridgeless : Bridgeless petersenGraph := by
  intro e
  fin_cases e
  · exact (petersenStep 0 1 0 4 (by decide)).trans ((petersenStep 0 7 4 3 (by decide)).trans ((petersenStep 0 5 3 2 (by decide)).trans (petersenStep 0 3 2 1 (by decide))))
  · exact (petersenStep 1 0 0 1 (by decide)).trans ((petersenStep 1 3 1 2 (by decide)).trans ((petersenStep 1 5 2 3 (by decide)).trans (petersenStep 1 7 3 4 (by decide))))
  · exact (petersenStep 2 0 0 1 (by decide)).trans ((petersenStep 2 3 1 2 (by decide)).trans ((petersenStep 2 6 2 7 (by decide)).trans (petersenStep 2 10 7 5 (by decide))))
  · exact (petersenStep 3 0 1 0 (by decide)).trans ((petersenStep 3 1 0 4 (by decide)).trans ((petersenStep 3 7 4 3 (by decide)).trans (petersenStep 3 5 3 2 (by decide))))
  · exact (petersenStep 4 0 1 0 (by decide)).trans ((petersenStep 4 1 0 4 (by decide)).trans ((petersenStep 4 9 4 9 (by decide)).trans (petersenStep 4 13 9 6 (by decide))))
  · exact (petersenStep 5 3 2 1 (by decide)).trans ((petersenStep 5 0 1 0 (by decide)).trans ((petersenStep 5 1 0 4 (by decide)).trans (petersenStep 5 7 4 3 (by decide))))
  · exact (petersenStep 6 3 2 1 (by decide)).trans ((petersenStep 6 0 1 0 (by decide)).trans ((petersenStep 6 2 0 5 (by decide)).trans (petersenStep 6 10 5 7 (by decide))))
  · exact (petersenStep 7 5 3 2 (by decide)).trans ((petersenStep 7 3 2 1 (by decide)).trans ((petersenStep 7 0 1 0 (by decide)).trans (petersenStep 7 1 0 4 (by decide))))
  · exact (petersenStep 8 5 3 2 (by decide)).trans ((petersenStep 8 3 2 1 (by decide)).trans ((petersenStep 8 4 1 6 (by decide)).trans (petersenStep 8 12 6 8 (by decide))))
  · exact (petersenStep 9 1 4 0 (by decide)).trans ((petersenStep 9 0 0 1 (by decide)).trans ((petersenStep 9 4 1 6 (by decide)).trans (petersenStep 9 13 6 9 (by decide))))
  · exact (petersenStep 10 2 5 0 (by decide)).trans ((petersenStep 10 0 0 1 (by decide)).trans ((petersenStep 10 3 1 2 (by decide)).trans (petersenStep 10 6 2 7 (by decide))))
  · exact (petersenStep 11 2 5 0 (by decide)).trans ((petersenStep 11 0 0 1 (by decide)).trans ((petersenStep 11 4 1 6 (by decide)).trans (petersenStep 11 12 6 8 (by decide))))
  · exact (petersenStep 12 4 6 1 (by decide)).trans ((petersenStep 12 0 1 0 (by decide)).trans ((petersenStep 12 2 0 5 (by decide)).trans (petersenStep 12 11 5 8 (by decide))))
  · exact (petersenStep 13 4 6 1 (by decide)).trans ((petersenStep 13 0 1 0 (by decide)).trans ((petersenStep 13 1 0 4 (by decide)).trans (petersenStep 13 9 4 9 (by decide))))
  · exact (petersenStep 14 6 7 2 (by decide)).trans ((petersenStep 14 3 2 1 (by decide)).trans ((petersenStep 14 4 1 6 (by decide)).trans (petersenStep 14 13 6 9 (by decide))))

def petersenCirculations : Fin 6 → Fin 15 → ZMod 5 := ![![0,1,4,1,4,0,1,4,1,0,0,4,0,4,1],![0,1,4,2,3,2,0,0,2,1,4,0,3,0,4],![1,0,4,0,1,2,3,2,0,2,0,4,1,0,3],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

theorem petersenActiveThree : ActiveComplementWitness petersenGraph 3 := by
  refine ⟨petersenMatchings,petersenCirculations,petersenBF,?_,?_,?_⟩
  · unfold ComplementSupported Flow
    decide
  · decide
  · unfold NowhereZeroFlow Flow
    decide

end NextRiemannChallenge.CampaignXXVIII

namespace NextRiemannChallenge.CampaignXXVIII
open scoped BigOperators

/-- Perfect matching membership indicators have exactly one 1 at each
vertex. The small proof below enumerates only the six possible
branches, not arbitrary purported matchings. -/
theorem petersenMatchingIndicators (M : Finset (Fin 15))
    (hM : IsPerfectMatching petersenGraph M) (v : Fin 10) :
    (∑ e ∈ (Finset.univ.filter (fun e => Incident petersenGraph e v)),
      if e ∈ M then (1:ℕ) else 0) = 1 := by
  rw [Finset.sum_boole]
  have hh : ((Finset.univ.filter fun e => Incident petersenGraph e v).filter
      fun e => e ∈ M) = M.filter fun e => Incident petersenGraph e v := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact and_comm
  rw [hh]
  exact hM v

theorem petersenSumThree (x : Fin 15 → ℕ) (a b c : Fin 15)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ e ∈ ({a,b,c} : Finset (Fin 15)), x e) = x a + x b + x c := by
  rw [Finset.sum_insert (show a ∉ ({b,c} : Finset (Fin 15)) by simp [hab,hac]),
    Finset.sum_insert (show b ∉ ({c} : Finset (Fin 15)) by simpa using hbc),
    Finset.sum_singleton]
  omega

set_option maxHeartbeats 4000000 in
theorem petersenMatchingExhaustive (M : Finset (Fin 15))
    (hM : IsPerfectMatching petersenGraph M) :
    ∃ i : Fin 6, M = petersenMatchings i := by
  let x : Fin 15 → ℕ := fun e => if e ∈ M then 1 else 0
  have h01 (e : Fin 15) : x e ≤ 1 := by
    by_cases h : e∈M <;> simp [x,h]
  have h0 := h01 0
  have h1 := h01 1
  have h2 := h01 2
  have h3 := h01 3
  have h4 := h01 4
  have h5 := h01 5
  have h6 := h01 6
  have h7 := h01 7
  have h8 := h01 8
  have h9 := h01 9
  have h10 := h01 10
  have h11 := h01 11
  have h12 := h01 12
  have h13 := h01 13
  have h14 := h01 14
  have hs0 : (Finset.univ.filter (fun e => Incident petersenGraph e (0:Fin 10))) = {0,1,2} := by decide
  have hv0 : x 0 + x 1 + x 2 = 1 := by
    have hh := petersenMatchingIndicators M hM 0
    change (∑ e ∈ (Finset.univ.filter (fun e => Incident petersenGraph e (0:Fin 10))), x e) = 1 at hh
    rw [hs0, petersenSumThree x _ _ _ (by decide) (by decide) (by decide)] at hh
    exact hh
  have hs1 : (Finset.univ.filter (fun e => Incident petersenGraph e (1:Fin 10))) = {0,3,4} := by decide
  have hv1 : x 0 + x 3 + x 4 = 1 := by
    have hh := petersenMatchingIndicators M hM 1
    change (∑ e ∈ (Finset.univ.filter (fun e => Incident petersenGraph e (1:Fin 10))), x e) = 1 at hh
    rw [hs1, petersenSumThree x _ _ _ (by decide) (by decide) (by decide)] at hh
    exact hh
  have hs2 : (Finset.univ.filter (fun e => Incident petersenGraph e (2:Fin 10))) = {3,5,6} := by decide
  have hv2 : x 3 + x 5 + x 6 = 1 := by
    have hh := petersenMatchingIndicators M hM 2
    change (∑ e ∈ (Finset.univ.filter (fun e => Incident petersenGraph e (2:Fin 10))), x e) = 1 at hh
    rw [hs2, petersenSumThree x _ _ _ (by decide) (by decide) (by decide)] at hh
    exact hh
  have hs3 : (Finset.univ.filter (fun e => Incident petersenGraph e (3:Fin 10))) = {5,7,8} := by decide
  have hv3 : x 5 + x 7 + x 8 = 1 := by
    have hh := petersenMatchingIndicators M hM 3
    change (∑ e ∈ (Finset.univ.filter (fun e => Incident petersenGraph e (3:Fin 10))), x e) = 1 at hh
    rw [hs3, petersenSumThree x _ _ _ (by decide) (by decide) (by decide)] at hh
    exact hh
  have hs4 : (Finset.univ.filter (fun e => Incident petersenGraph e (4:Fin 10))) = {1,7,9} := by decide
  have hv4 : x 1 + x 7 + x 9 = 1 := by
    have hh := petersenMatchingIndicators M hM 4
    change (∑ e ∈ (Finset.univ.filter (fun e => Incident petersenGraph e (4:Fin 10))), x e) = 1 at hh
    rw [hs4, petersenSumThree x _ _ _ (by decide) (by decide) (by decide)] at hh
    exact hh
  have hs5 : (Finset.univ.filter (fun e => Incident petersenGraph e (5:Fin 10))) = {2,10,11} := by decide
  have hv5 : x 2 + x 10 + x 11 = 1 := by
    have hh := petersenMatchingIndicators M hM 5
    change (∑ e ∈ (Finset.univ.filter (fun e => Incident petersenGraph e (5:Fin 10))), x e) = 1 at hh
    rw [hs5, petersenSumThree x _ _ _ (by decide) (by decide) (by decide)] at hh
    exact hh
  have hs6 : (Finset.univ.filter (fun e => Incident petersenGraph e (6:Fin 10))) = {4,12,13} := by decide
  have hv6 : x 4 + x 12 + x 13 = 1 := by
    have hh := petersenMatchingIndicators M hM 6
    change (∑ e ∈ (Finset.univ.filter (fun e => Incident petersenGraph e (6:Fin 10))), x e) = 1 at hh
    rw [hs6, petersenSumThree x _ _ _ (by decide) (by decide) (by decide)] at hh
    exact hh
  have hs7 : (Finset.univ.filter (fun e => Incident petersenGraph e (7:Fin 10))) = {6,10,14} := by decide
  have hv7 : x 6 + x 10 + x 14 = 1 := by
    have hh := petersenMatchingIndicators M hM 7
    change (∑ e ∈ (Finset.univ.filter (fun e => Incident petersenGraph e (7:Fin 10))), x e) = 1 at hh
    rw [hs7, petersenSumThree x _ _ _ (by decide) (by decide) (by decide)] at hh
    exact hh
  have hs8 : (Finset.univ.filter (fun e => Incident petersenGraph e (8:Fin 10))) = {8,11,12} := by decide
  have hv8 : x 8 + x 11 + x 12 = 1 := by
    have hh := petersenMatchingIndicators M hM 8
    change (∑ e ∈ (Finset.univ.filter (fun e => Incident petersenGraph e (8:Fin 10))), x e) = 1 at hh
    rw [hs8, petersenSumThree x _ _ _ (by decide) (by decide) (by decide)] at hh
    exact hh
  have hs9 : (Finset.univ.filter (fun e => Incident petersenGraph e (9:Fin 10))) = {9,13,14} := by decide
  have hv9 : x 9 + x 13 + x 14 = 1 := by
    have hh := petersenMatchingIndicators M hM 9
    change (∑ e ∈ (Finset.univ.filter (fun e => Incident petersenGraph e (9:Fin 10))), x e) = 1 at hh
    rw [hs9, petersenSumThree x _ _ _ (by decide) (by decide) (by decide)] at hh
    exact hh
  by_cases ha : x 0 = 1
  · by_cases hb : x 5 = 1
    · refine ⟨0, ?_⟩
      ext e
      fin_cases e
      · have hh : x 0 = 1 := by omega
        have hh' : (0:Fin 15)∈M := by by_contra h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 1 = 0 := by omega
        have hh' : (1:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 2 = 0 := by omega
        have hh' : (2:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 3 = 0 := by omega
        have hh' : (3:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 4 = 0 := by omega
        have hh' : (4:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 5 = 1 := by omega
        have hh' : (5:Fin 15)∈M := by by_contra h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 6 = 0 := by omega
        have hh' : (6:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 7 = 0 := by omega
        have hh' : (7:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 8 = 0 := by omega
        have hh' : (8:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 9 = 1 := by omega
        have hh' : (9:Fin 15)∈M := by by_contra h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 10 = 1 := by omega
        have hh' : (10:Fin 15)∈M := by by_contra h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 11 = 0 := by omega
        have hh' : (11:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 12 = 1 := by omega
        have hh' : (12:Fin 15)∈M := by by_contra h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 13 = 0 := by omega
        have hh' : (13:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 14 = 0 := by omega
        have hh' : (14:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
    · refine ⟨1, ?_⟩
      ext e
      fin_cases e
      · have hh : x 0 = 1 := by omega
        have hh' : (0:Fin 15)∈M := by by_contra h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 1 = 0 := by omega
        have hh' : (1:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 2 = 0 := by omega
        have hh' : (2:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 3 = 0 := by omega
        have hh' : (3:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 4 = 0 := by omega
        have hh' : (4:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 5 = 0 := by omega
        have hh' : (5:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 6 = 1 := by omega
        have hh' : (6:Fin 15)∈M := by by_contra h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 7 = 1 := by omega
        have hh' : (7:Fin 15)∈M := by by_contra h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 8 = 0 := by omega
        have hh' : (8:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 9 = 0 := by omega
        have hh' : (9:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 10 = 0 := by omega
        have hh' : (10:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 11 = 1 := by omega
        have hh' : (11:Fin 15)∈M := by by_contra h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 12 = 0 := by omega
        have hh' : (12:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 13 = 1 := by omega
        have hh' : (13:Fin 15)∈M := by by_contra h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
      · have hh : x 14 = 0 := by omega
        have hh' : (14:Fin 15)∉M := by intro h; simp [x,h] at hh
        simpa [petersenMatchings] using hh'
  · by_cases hc : x 1 = 1
    · by_cases hd : x 3 = 1
      · refine ⟨2, ?_⟩
        ext e
        fin_cases e
        · have hh : x 0 = 0 := by omega
          have hh' : (0:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 1 = 1 := by omega
          have hh' : (1:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 2 = 0 := by omega
          have hh' : (2:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 3 = 1 := by omega
          have hh' : (3:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 4 = 0 := by omega
          have hh' : (4:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 5 = 0 := by omega
          have hh' : (5:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 6 = 0 := by omega
          have hh' : (6:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 7 = 0 := by omega
          have hh' : (7:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 8 = 1 := by omega
          have hh' : (8:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 9 = 0 := by omega
          have hh' : (9:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 10 = 1 := by omega
          have hh' : (10:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 11 = 0 := by omega
          have hh' : (11:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 12 = 0 := by omega
          have hh' : (12:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 13 = 1 := by omega
          have hh' : (13:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 14 = 0 := by omega
          have hh' : (14:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
      · refine ⟨3, ?_⟩
        ext e
        fin_cases e
        · have hh : x 0 = 0 := by omega
          have hh' : (0:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 1 = 1 := by omega
          have hh' : (1:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 2 = 0 := by omega
          have hh' : (2:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 3 = 0 := by omega
          have hh' : (3:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 4 = 1 := by omega
          have hh' : (4:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 5 = 1 := by omega
          have hh' : (5:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 6 = 0 := by omega
          have hh' : (6:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 7 = 0 := by omega
          have hh' : (7:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 8 = 0 := by omega
          have hh' : (8:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 9 = 0 := by omega
          have hh' : (9:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 10 = 0 := by omega
          have hh' : (10:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 11 = 1 := by omega
          have hh' : (11:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 12 = 0 := by omega
          have hh' : (12:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 13 = 0 := by omega
          have hh' : (13:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 14 = 1 := by omega
          have hh' : (14:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
    · by_cases he : x 3 = 1
      · refine ⟨4, ?_⟩
        ext e
        fin_cases e
        · have hh : x 0 = 0 := by omega
          have hh' : (0:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 1 = 0 := by omega
          have hh' : (1:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 2 = 1 := by omega
          have hh' : (2:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 3 = 1 := by omega
          have hh' : (3:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 4 = 0 := by omega
          have hh' : (4:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 5 = 0 := by omega
          have hh' : (5:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 6 = 0 := by omega
          have hh' : (6:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 7 = 1 := by omega
          have hh' : (7:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 8 = 0 := by omega
          have hh' : (8:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 9 = 0 := by omega
          have hh' : (9:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 10 = 0 := by omega
          have hh' : (10:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 11 = 0 := by omega
          have hh' : (11:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 12 = 1 := by omega
          have hh' : (12:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 13 = 0 := by omega
          have hh' : (13:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 14 = 1 := by omega
          have hh' : (14:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
      · refine ⟨5, ?_⟩
        ext e
        fin_cases e
        · have hh : x 0 = 0 := by omega
          have hh' : (0:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 1 = 0 := by omega
          have hh' : (1:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 2 = 1 := by omega
          have hh' : (2:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 3 = 0 := by omega
          have hh' : (3:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 4 = 1 := by omega
          have hh' : (4:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 5 = 0 := by omega
          have hh' : (5:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 6 = 1 := by omega
          have hh' : (6:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 7 = 0 := by omega
          have hh' : (7:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 8 = 1 := by omega
          have hh' : (8:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 9 = 1 := by omega
          have hh' : (9:Fin 15)∈M := by by_contra h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 10 = 0 := by omega
          have hh' : (10:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 11 = 0 := by omega
          have hh' : (11:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 12 = 0 := by omega
          have hh' : (12:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 13 = 0 := by omega
          have hh' : (13:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'
        · have hh : x 14 = 0 := by omega
          have hh' : (14:Fin 15)∉M := by intro h; simp [x,h] at hh
          simpa [petersenMatchings] using hh'

theorem petersenNoDisjointMatchings : ¬ ClassOne petersenGraph := by
  rintro ⟨A,B,hA,hB,hdis⟩
  obtain ⟨i,rfl⟩ := petersenMatchingExhaustive A hA
  obtain ⟨j,rfl⟩ := petersenMatchingExhaustive B hB
  have hnd : ∀ i j : Fin 6, ¬ Disjoint (petersenMatchings i) (petersenMatchings j) := by decide
  exact hnd i j hdis

end NextRiemannChallenge.CampaignXXVIII

namespace NextRiemannChallenge.CampaignXXVIII
open scoped BigOperators

theorem petersenActiveExactlyThree :
    (Finset.univ.filter (fun i : Fin 6 => petersenCirculations i ≠ 0)).card = 3 := by decide

theorem petersenActiveFullSupport :
    ∀ i : Fin 6, i.val < 3 → ∀ e : Fin 15,
      petersenCirculations i e ≠ 0 ↔ e ∉ petersenMatchings i := by decide

theorem petersenMatchings_distinct_intersect_once :
    ∀ i j : Fin 6, i ≠ j → (petersenMatchings i ∩ petersenMatchings j).card = 1 := by decide

theorem petersenThreeSharp :
    Bridgeless petersenGraph ∧ ActiveComplementWitness petersenGraph 3 ∧
      ¬ ActiveComplementWitness petersenGraph 2 :=
  ⟨petersenBridgeless,petersenActiveThree,
    fun h => petersenNoDisjointMatchings (activeComplementWitness_two_classOne petersenGraph h)⟩


/-- Two active complement currents cannot suffice universally, even on
finite simple cubic graphs as witnessed by the genuine Petersen graph. -/
theorem twoComplementCurrentLaw_refuted : ¬ ComplementCurrentLaw.{0,0} 2 := by
  intro h
  exact petersenThreeSharp.2.2 (h (Fin 10) (Fin 15) petersenGraph petersenBridgeless)

end NextRiemannChallenge.CampaignXXVIII
namespace NextRiemannChallenge.CampaignXXVIII
open scoped BigOperators
universe u v
variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] [DecidableEq E]

def reorient (G : CubicMultiGraph V E) (b : E → Bool) : CubicMultiGraph V E where
  src e := if b e then G.tgt e else G.src e
  tgt e := if b e then G.src e else G.tgt e
  loopless e := by
    cases b e <;> simp [G.loopless e, Ne.symm (G.loopless e)]
  degree v := by
    have heq : (Finset.univ.filter fun e =>
        (if b e then G.tgt e else G.src e)=v ∨ (if b e then G.src e else G.tgt e)=v) =
        Finset.univ.filter (fun e => G.src e=v ∨ G.tgt e=v) := by
      ext e
      cases h : b e <;> simp [h, or_comm]
    rw [heq]
    exact G.degree v

def reorientCurrent (b : E → Bool) (f : E → ZMod 5) : E → ZMod 5 :=
  fun e => if b e then -f e else f e

omit [DecidableEq E] in
theorem reorient_incident (G : CubicMultiGraph V E) (b : E → Bool) (e : E) (v : V) :
    Incident (reorient G b) e v ↔ Incident G e v := by
  cases h : b e <;> simp [Incident, reorient, h, or_comm]

omit [DecidableEq E] in
theorem reorient_flow_iff (G : CubicMultiGraph V E) (b : E → Bool) (f : E → ZMod 5) :
    Flow (reorient G b) (reorientCurrent b f) ↔ Flow G f := by
  unfold Flow
  have h (e : E) (v : V) :
      ((if (reorient G b).src e=v then reorientCurrent b f e else 0) -
      (if (reorient G b).tgt e=v then reorientCurrent b f e else 0)) =
      ((if G.src e=v then f e else 0)-(if G.tgt e=v then f e else 0)) := by
    cases hb : b e
    · simp [reorient,reorientCurrent,hb]
    · simp only [reorient,reorientCurrent,hb, ↓reduceIte]
      split_ifs <;> ring
  simp_rw [h]

omit [Fintype E] [DecidableEq E] in
theorem reorient_current_zero_iff (b : E → Bool) (f : E → ZMod 5) (e : E) :
    reorientCurrent b f e=0 ↔ f e=0 := by
  cases h : b e <;> simp [reorientCurrent,h]

omit [DecidableEq E] in
theorem reorient_matching_iff (G : CubicMultiGraph V E) (b : E → Bool) (M : Finset E) :
    IsPerfectMatching (reorient G b) M ↔ IsPerfectMatching G M := by
  unfold IsPerfectMatching
  simp_rw [reorient_incident]

theorem reorient_cover_iff (G : CubicMultiGraph V E) (b : E → Bool) (Ms : Fin 6 → Finset E) :
    BFCover (reorient G b) Ms ↔ BFCover G Ms := by
  unfold BFCover
  simp_rw [reorient_matching_iff]

omit [DecidableEq E] in
theorem reorient_complement_iff (G : CubicMultiGraph V E) (b : E → Bool)
    (M : Finset E) (f : E → ZMod 5) :
    ComplementSupported (reorient G b) M (reorientCurrent b f) ↔ ComplementSupported G M f := by
  unfold ComplementSupported
  simp_rw [reorient_flow_iff, reorient_current_zero_iff]

theorem reorient_active_forward (G : CubicMultiGraph V E) (b : E → Bool) {k : ℕ}
    (h : ActiveComplementWitness G k) : ActiveComplementWitness (reorient G b) k := by
  obtain ⟨Ms,fs,hcover,hfs,hcard,hz⟩ := h
  let gs := fun i => reorientCurrent b (fs i)
  have hzero (i : Fin 6) : gs i = 0 ↔ fs i = 0 := by
    constructor <;> intro h <;> ext e
    · exact (reorient_current_zero_iff b (fs i) e).mp (congrFun h e)
    · exact (reorient_current_zero_iff b (fs i) e).mpr (congrFun h e)
  have hsum (e : E) : (∑ i, gs i e) = reorientCurrent b (fun e => ∑ i, fs i e) e := by
    cases hb : b e <;> simp [gs,reorientCurrent,hb,Finset.sum_neg_distrib]
  refine ⟨Ms,gs,(reorient_cover_iff G b Ms).mpr hcover,
    fun i => (reorient_complement_iff G b (Ms i) (fs i)).mpr (hfs i),?_,?_⟩
  · have heq : (Finset.univ.filter fun i => gs i≠0) =
        (Finset.univ.filter fun i => fs i≠0) := by ext i; simp [hzero]
    rw [heq]
    exact hcard
  · have heq : (fun e => ∑ i, gs i e) = reorientCurrent b (fun e => ∑ i, fs i e) :=
      funext hsum
    rw [heq]
    exact ⟨(reorient_flow_iff G b _).mpr hz.1,
      fun e hn => hz.2 e ((reorient_current_zero_iff b _ e).mp hn)⟩

omit [DecidableEq E] in
theorem reorient_twice (G : CubicMultiGraph V E) (b : E → Bool) :
    reorient (reorient G b) b = G := by
  cases G with
  | mk src tgt h1 h2 =>
    unfold reorient
    congr <;> funext e <;> cases hb : b e <;> simp [hb]

theorem reorient_active_iff (G : CubicMultiGraph V E) (b : E → Bool) (k : ℕ) :
    ActiveComplementWitness (reorient G b) k ↔ ActiveComplementWitness G k := by
  constructor
  · intro h
    have hp := reorient_active_forward (reorient G b) b h
    rwa [reorient_twice] at hp
  · exact reorient_active_forward G b

end NextRiemannChallenge.CampaignXXVIII

namespace NextRiemannChallenge.CampaignXXVIII
open scoped BigOperators

def flowerJ5 : CubicMultiGraph (Fin 20) (Fin 30) where
  src := ![0,0,0,1,1,2,2,3,3,4,4,4,5,6,7,8,8,8,9,10,11,12,12,12,13,14,15,16,16,16]
  tgt := ![1,2,3,5,17,6,19,7,18,5,6,7,9,10,11,9,10,11,13,14,15,13,14,15,17,18,19,17,18,19]
  loopless := by decide
  degree := by decide

def flowerJ5Matchings : Fin 6 → Finset (Fin 30) := ![{0,5,8,11,12,17,19,23,24,29},{0,6,7,9,13,15,20,21,25,27},{1,4,7,9,13,17,18,22,26,28},{1,3,8,10,14,16,18,22,26,27},{2,3,6,10,14,15,19,23,24,28},{2,4,5,11,12,16,20,21,25,29}]

theorem flowerJ5BF : BFCover flowerJ5 flowerJ5Matchings := by
  unfold BFCover IsPerfectMatching Incident
  decide

theorem flower_magnitude_impossible : ∀ x y z : ZMod 5,
  x ≠ 0 → y ≠ 0 → z ≠ 0 → x-y ≠ 0 → -x-y ≠ 0 →
  -x-z ≠ 0 → -x+z ≠ 0 → -y-z ≠ 0 → -y+z ≠ 0 → False := by decide

set_option maxHeartbeats 8000000 in
theorem flowerJ5_fixedTripleObstruction (f g h : Fin 30 → ZMod 5)
    (hf : ComplementSupported flowerJ5 (flowerJ5Matchings 0) f)
    (hg : ComplementSupported flowerJ5 (flowerJ5Matchings 2) g)
    (hh : ComplementSupported flowerJ5 (flowerJ5Matchings 3) h) :
    ¬ (∀ e, f e + g e + h e ≠ 0) := by
  intro hnz
  have fz0 := hf.2 (0 : Fin 30) (by decide)
  have fz5 := hf.2 (5 : Fin 30) (by decide)
  have fz8 := hf.2 (8 : Fin 30) (by decide)
  have fz11 := hf.2 (11 : Fin 30) (by decide)
  have fz12 := hf.2 (12 : Fin 30) (by decide)
  have fz17 := hf.2 (17 : Fin 30) (by decide)
  have fz19 := hf.2 (19 : Fin 30) (by decide)
  have fz23 := hf.2 (23 : Fin 30) (by decide)
  have fz24 := hf.2 (24 : Fin 30) (by decide)
  have fz29 := hf.2 (29 : Fin 30) (by decide)
  have fv1 := hf.1 (1 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, fz0] at fv1
  have fv4 := hf.1 (4 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, fz11] at fv4
  have fv5 := hf.1 (5 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, fz12] at fv5
  have fv6 := hf.1 (6 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, fz5] at fv6
  have fv10 := hf.1 (10 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, fz19] at fv10
  have fv14 := hf.1 (14 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, fz19] at fv14
  have fv16 := hf.1 (16 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, fz29] at fv16
  have fv17 := hf.1 (17 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, fz24] at fv17
  have fv18 := hf.1 (18 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, fz8] at fv18
  have fe3 : f 3 = f 22 := by
    linear_combination (fv14 + fv18 + fv16 + fv17 + fv1)
  have fe16 : f 16 = -f 22 := by
    linear_combination - (fv14 + fv18 + fv16 + fv17 + fv1 + fv5 + fv4 + fv6 + fv10)
  have fe4 : f 4 = -f 22 := by
    linear_combination - (fv14 + fv18 + fv16 + fv17)
  have fe9 : f 9 = -f 22 := by
    linear_combination - (fv14 + fv18 + fv16 + fv17 + fv1 + fv5)
  have gz1 := hg.2 (1 : Fin 30) (by decide)
  have gz4 := hg.2 (4 : Fin 30) (by decide)
  have gz7 := hg.2 (7 : Fin 30) (by decide)
  have gz9 := hg.2 (9 : Fin 30) (by decide)
  have gz13 := hg.2 (13 : Fin 30) (by decide)
  have gz17 := hg.2 (17 : Fin 30) (by decide)
  have gz18 := hg.2 (18 : Fin 30) (by decide)
  have gz22 := hg.2 (22 : Fin 30) (by decide)
  have gz26 := hg.2 (26 : Fin 30) (by decide)
  have gz28 := hg.2 (28 : Fin 30) (by decide)
  have gv0 := hg.1 (0 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, gz1] at gv0
  have gv1 := hg.1 (1 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, gz4] at gv1
  have gv3 := hg.1 (3 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, gz7] at gv3
  have gv5 := hg.1 (5 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, gz9] at gv5
  have gv8 := hg.1 (8 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, gz17] at gv8
  have gv9 := hg.1 (9 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, gz18] at gv9
  have ge3 : g 3 = -g 8 := by
    linear_combination (gv3 + gv0 + gv1)
  have ge16 : g 16 = -g 8 := by
    linear_combination (gv3 + gv0 + gv1 + gv5 + gv9 + gv8)
  have ge0 : g 0 = -g 8 := by
    linear_combination (gv3 + gv0)
  have ge12 : g 12 = -g 8 := by
    linear_combination (gv3 + gv0 + gv1 + gv5)
  have hz1 := hh.2 (1 : Fin 30) (by decide)
  have hz3 := hh.2 (3 : Fin 30) (by decide)
  have hz8 := hh.2 (8 : Fin 30) (by decide)
  have hz10 := hh.2 (10 : Fin 30) (by decide)
  have hz14 := hh.2 (14 : Fin 30) (by decide)
  have hz16 := hh.2 (16 : Fin 30) (by decide)
  have hz18 := hh.2 (18 : Fin 30) (by decide)
  have hz22 := hh.2 (22 : Fin 30) (by decide)
  have hz26 := hh.2 (26 : Fin 30) (by decide)
  have hz27 := hh.2 (27 : Fin 30) (by decide)
  have hv0 := hh.1 (0 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, hz1] at hv0
  have hv1 := hh.1 (1 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, hz3] at hv1
  have hv3 := hh.1 (3 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, hz8] at hv3
  have hv4 := hh.1 (4 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, hz10] at hv4
  have hv5 := hh.1 (5 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, hz3] at hv5
  have hv7 := hh.1 (7 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, hz14] at hv7
  have hv8 := hh.1 (8 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, hz16] at hv8
  have hv9 := hh.1 (9 : Fin 20)
  simp [flowerJ5, Fin.sum_univ_succ, hz18] at hv9
  have he4 : h 4 = -h 17 := by
    linear_combination (hv8 + hv9 + hv5 + hv4 + hv7 + hv3 + hv0 + hv1)
  have he9 : h 9 = h 17 := by
    linear_combination - (hv8 + hv9 + hv5)
  have he0 : h 0 = -h 17 := by
    linear_combination (hv8 + hv9 + hv5 + hv4 + hv7 + hv3 + hv0)
  have he12 : h 12 = h 17 := by
    linear_combination - (hv8 + hv9)
  apply flower_magnitude_impossible (f 22) (g 8) (h 17)
  · simpa [gz22, hz22, sub_eq_add_neg] using hnz (22 : Fin 30)
  · simpa [fz8, hz8, sub_eq_add_neg] using hnz (8 : Fin 30)
  · simpa [fz17, gz17, sub_eq_add_neg] using hnz (17 : Fin 30)
  · simpa [fe3, ge3, hz3, sub_eq_add_neg] using hnz (3 : Fin 30)
  · simpa [fe16, ge16, hz16, sub_eq_add_neg] using hnz (16 : Fin 30)
  · simpa [fe4, gz4, he4, sub_eq_add_neg] using hnz (4 : Fin 30)
  · simpa [fe9, gz9, he9, sub_eq_add_neg] using hnz (9 : Fin 30)
  · simpa [fz0, ge0, he0, sub_eq_add_neg] using hnz (0 : Fin 30)
  · simpa [fz12, ge12, he12, sub_eq_add_neg] using hnz (12 : Fin 30)

theorem flowerJ5Step (e f : Fin 30) (x y : Fin 20)
    (h : f ≠ e ∧ ((flowerJ5.src f = x ∧ flowerJ5.tgt f = y) ∨
      (flowerJ5.tgt f = x ∧ flowerJ5.src f = y))) :
    Relation.ReflTransGen
      (fun v w => ∃ f, f ≠ e ∧ ((flowerJ5.src f=v ∧ flowerJ5.tgt f=w) ∨
         (flowerJ5.tgt f=v ∧ flowerJ5.src f=w))) x y :=
  Relation.ReflTransGen.single ⟨f,h⟩

theorem flowerJ5Bridgeless : Bridgeless flowerJ5 := by
  intro e
  fin_cases e
  · exact (flowerJ5Step 0 1 0 2 (by decide)).trans ((flowerJ5Step 0 5 2 6 (by decide)).trans ((flowerJ5Step 0 10 6 4 (by decide)).trans ((flowerJ5Step 0 9 4 5 (by decide)).trans (flowerJ5Step 0 3 5 1 (by decide)))))
  · exact (flowerJ5Step 1 0 0 1 (by decide)).trans ((flowerJ5Step 1 3 1 5 (by decide)).trans ((flowerJ5Step 1 9 5 4 (by decide)).trans ((flowerJ5Step 1 10 4 6 (by decide)).trans (flowerJ5Step 1 5 6 2 (by decide)))))
  · exact (flowerJ5Step 2 0 0 1 (by decide)).trans ((flowerJ5Step 2 3 1 5 (by decide)).trans ((flowerJ5Step 2 9 5 4 (by decide)).trans ((flowerJ5Step 2 11 4 7 (by decide)).trans (flowerJ5Step 2 7 7 3 (by decide)))))
  · exact (flowerJ5Step 3 4 1 17 (by decide)).trans ((flowerJ5Step 3 24 17 13 (by decide)).trans ((flowerJ5Step 3 18 13 9 (by decide)).trans (flowerJ5Step 3 12 9 5 (by decide))))
  · exact (flowerJ5Step 4 3 1 5 (by decide)).trans ((flowerJ5Step 4 12 5 9 (by decide)).trans ((flowerJ5Step 4 18 9 13 (by decide)).trans (flowerJ5Step 4 24 13 17 (by decide))))
  · exact (flowerJ5Step 5 1 2 0 (by decide)).trans ((flowerJ5Step 5 0 0 1 (by decide)).trans ((flowerJ5Step 5 3 1 5 (by decide)).trans ((flowerJ5Step 5 9 5 4 (by decide)).trans (flowerJ5Step 5 10 4 6 (by decide)))))
  · exact (flowerJ5Step 6 1 2 0 (by decide)).trans ((flowerJ5Step 6 0 0 1 (by decide)).trans ((flowerJ5Step 6 4 1 17 (by decide)).trans ((flowerJ5Step 6 27 17 16 (by decide)).trans (flowerJ5Step 6 29 16 19 (by decide)))))
  · exact (flowerJ5Step 7 2 3 0 (by decide)).trans ((flowerJ5Step 7 0 0 1 (by decide)).trans ((flowerJ5Step 7 3 1 5 (by decide)).trans ((flowerJ5Step 7 9 5 4 (by decide)).trans (flowerJ5Step 7 11 4 7 (by decide)))))
  · exact (flowerJ5Step 8 2 3 0 (by decide)).trans ((flowerJ5Step 8 0 0 1 (by decide)).trans ((flowerJ5Step 8 4 1 17 (by decide)).trans ((flowerJ5Step 8 27 17 16 (by decide)).trans (flowerJ5Step 8 28 16 18 (by decide)))))
  · exact (flowerJ5Step 9 10 4 6 (by decide)).trans ((flowerJ5Step 9 5 6 2 (by decide)).trans ((flowerJ5Step 9 1 2 0 (by decide)).trans ((flowerJ5Step 9 0 0 1 (by decide)).trans (flowerJ5Step 9 3 1 5 (by decide)))))
  · exact (flowerJ5Step 10 9 4 5 (by decide)).trans ((flowerJ5Step 10 3 5 1 (by decide)).trans ((flowerJ5Step 10 0 1 0 (by decide)).trans ((flowerJ5Step 10 1 0 2 (by decide)).trans (flowerJ5Step 10 5 2 6 (by decide)))))
  · exact (flowerJ5Step 11 9 4 5 (by decide)).trans ((flowerJ5Step 11 3 5 1 (by decide)).trans ((flowerJ5Step 11 0 1 0 (by decide)).trans ((flowerJ5Step 11 2 0 3 (by decide)).trans (flowerJ5Step 11 7 3 7 (by decide)))))
  · exact (flowerJ5Step 12 3 5 1 (by decide)).trans ((flowerJ5Step 12 4 1 17 (by decide)).trans ((flowerJ5Step 12 24 17 13 (by decide)).trans (flowerJ5Step 12 18 13 9 (by decide))))
  · exact (flowerJ5Step 13 10 6 4 (by decide)).trans ((flowerJ5Step 13 9 4 5 (by decide)).trans ((flowerJ5Step 13 12 5 9 (by decide)).trans ((flowerJ5Step 13 15 9 8 (by decide)).trans (flowerJ5Step 13 16 8 10 (by decide)))))
  · exact (flowerJ5Step 14 11 7 4 (by decide)).trans ((flowerJ5Step 14 9 4 5 (by decide)).trans ((flowerJ5Step 14 12 5 9 (by decide)).trans ((flowerJ5Step 14 15 9 8 (by decide)).trans (flowerJ5Step 14 17 8 11 (by decide)))))
  · exact (flowerJ5Step 15 16 8 10 (by decide)).trans ((flowerJ5Step 15 13 10 6 (by decide)).trans ((flowerJ5Step 15 10 6 4 (by decide)).trans ((flowerJ5Step 15 9 4 5 (by decide)).trans (flowerJ5Step 15 12 5 9 (by decide)))))
  · exact (flowerJ5Step 16 15 8 9 (by decide)).trans ((flowerJ5Step 16 12 9 5 (by decide)).trans ((flowerJ5Step 16 9 5 4 (by decide)).trans ((flowerJ5Step 16 10 4 6 (by decide)).trans (flowerJ5Step 16 13 6 10 (by decide)))))
  · exact (flowerJ5Step 17 15 8 9 (by decide)).trans ((flowerJ5Step 17 12 9 5 (by decide)).trans ((flowerJ5Step 17 9 5 4 (by decide)).trans ((flowerJ5Step 17 11 4 7 (by decide)).trans (flowerJ5Step 17 14 7 11 (by decide)))))
  · exact (flowerJ5Step 18 12 9 5 (by decide)).trans ((flowerJ5Step 18 3 5 1 (by decide)).trans ((flowerJ5Step 18 4 1 17 (by decide)).trans (flowerJ5Step 18 24 17 13 (by decide))))
  · exact (flowerJ5Step 19 16 10 8 (by decide)).trans ((flowerJ5Step 19 15 8 9 (by decide)).trans ((flowerJ5Step 19 18 9 13 (by decide)).trans ((flowerJ5Step 19 21 13 12 (by decide)).trans (flowerJ5Step 19 22 12 14 (by decide)))))
  · exact (flowerJ5Step 20 17 11 8 (by decide)).trans ((flowerJ5Step 20 15 8 9 (by decide)).trans ((flowerJ5Step 20 18 9 13 (by decide)).trans ((flowerJ5Step 20 21 13 12 (by decide)).trans (flowerJ5Step 20 23 12 15 (by decide)))))
  · exact (flowerJ5Step 21 22 12 14 (by decide)).trans ((flowerJ5Step 21 19 14 10 (by decide)).trans ((flowerJ5Step 21 16 10 8 (by decide)).trans ((flowerJ5Step 21 15 8 9 (by decide)).trans (flowerJ5Step 21 18 9 13 (by decide)))))
  · exact (flowerJ5Step 22 21 12 13 (by decide)).trans ((flowerJ5Step 22 18 13 9 (by decide)).trans ((flowerJ5Step 22 15 9 8 (by decide)).trans ((flowerJ5Step 22 16 8 10 (by decide)).trans (flowerJ5Step 22 19 10 14 (by decide)))))
  · exact (flowerJ5Step 23 21 12 13 (by decide)).trans ((flowerJ5Step 23 18 13 9 (by decide)).trans ((flowerJ5Step 23 15 9 8 (by decide)).trans ((flowerJ5Step 23 17 8 11 (by decide)).trans (flowerJ5Step 23 20 11 15 (by decide)))))
  · exact (flowerJ5Step 24 18 13 9 (by decide)).trans ((flowerJ5Step 24 12 9 5 (by decide)).trans ((flowerJ5Step 24 3 5 1 (by decide)).trans (flowerJ5Step 24 4 1 17 (by decide))))
  · exact (flowerJ5Step 25 22 14 12 (by decide)).trans ((flowerJ5Step 25 21 12 13 (by decide)).trans ((flowerJ5Step 25 24 13 17 (by decide)).trans ((flowerJ5Step 25 27 17 16 (by decide)).trans (flowerJ5Step 25 28 16 18 (by decide)))))
  · exact (flowerJ5Step 26 23 15 12 (by decide)).trans ((flowerJ5Step 26 21 12 13 (by decide)).trans ((flowerJ5Step 26 24 13 17 (by decide)).trans ((flowerJ5Step 26 27 17 16 (by decide)).trans (flowerJ5Step 26 29 16 19 (by decide)))))
  · exact (flowerJ5Step 27 28 16 18 (by decide)).trans ((flowerJ5Step 27 8 18 3 (by decide)).trans ((flowerJ5Step 27 2 3 0 (by decide)).trans ((flowerJ5Step 27 0 0 1 (by decide)).trans (flowerJ5Step 27 4 1 17 (by decide)))))
  · exact (flowerJ5Step 28 27 16 17 (by decide)).trans ((flowerJ5Step 28 4 17 1 (by decide)).trans ((flowerJ5Step 28 0 1 0 (by decide)).trans ((flowerJ5Step 28 2 0 3 (by decide)).trans (flowerJ5Step 28 8 3 18 (by decide)))))
  · exact (flowerJ5Step 29 27 16 17 (by decide)).trans ((flowerJ5Step 29 4 17 1 (by decide)).trans ((flowerJ5Step 29 0 1 0 (by decide)).trans ((flowerJ5Step 29 1 0 2 (by decide)).trans (flowerJ5Step 29 6 2 19 (by decide)))))

def flowerJ5Circulations : Fin 6 → Fin 30 → ZMod 5 :=
  ![![0,3,2,2,3,0,3,2,0,3,2,0,0,2,2,2,3,0,2,0,2,3,2,0,0,2,2,2,3,0],![0,4,1,2,3,4,0,0,1,0,1,4,2,0,4,0,4,1,2,4,0,0,1,4,2,0,4,0,4,1],![4,0,1,4,0,0,0,0,1,0,0,0,4,0,0,1,4,0,0,4,0,0,0,0,0,4,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
theorem flowerJ5ActiveThree : ActiveComplementWitness flowerJ5 3 := by
  refine ⟨flowerJ5Matchings,flowerJ5Circulations,flowerJ5BF,?_,?_,?_⟩
  · unfold ComplementSupported Flow
    decide
  · decide
  · unfold NowhereZeroFlow Flow
    decide

end NextRiemannChallenge.CampaignXXVIII
namespace NextRiemannChallenge.CampaignXXVIII
open scoped BigOperators
universe u v w
variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V]

theorem flow_finset_sum {I : Type w} (G : CubicMultiGraph V E)
    (s : Finset I) (fs : I → E → ZMod 5) (h : ∀ i ∈ s, Flow G (fs i)) :
    Flow G (fun e => ∑ i ∈ s, fs i e) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro v; simp
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have heq : (fun e => ∑ i ∈ insert a s, fs i e) =
        fs a + (fun e => ∑ i ∈ s, fs i e) := by
      ext e
      simp [Finset.sum_insert ha]
    rw [heq]
    exact flow_add G h1 h2

theorem activeComplementWitness_iff_nonvanishing {V : Type u} {E : Type v}
    [Fintype E] [DecidableEq V] [DecidableEq E] (G : CubicMultiGraph V E) (k : ℕ) :
    ActiveComplementWitness G k ↔
      ∃ (Ms : Fin 6 → Finset E) (fs : Fin 6 → E → ZMod 5),
        BFCover G Ms ∧ (∀ i, ComplementSupported G (Ms i) (fs i)) ∧
          ((Finset.univ.filter fun i => fs i ≠ 0).card ≤ k) ∧
          (∀ e, (∑ i, fs i e) ≠ 0) := by
  constructor
  · rintro ⟨Ms,fs,hm,hf,hcard,hz⟩
    exact ⟨Ms,fs,hm,hf,hcard,hz.2⟩
  · rintro ⟨Ms,fs,hm,hf,hcard,hz⟩
    exact ⟨Ms,fs,hm,hf,hcard,flow_finset_sum G Finset.univ fs (fun i _ => (hf i).1),hz⟩

end NextRiemannChallenge.CampaignXXVIII
namespace NextRiemannChallenge.CampaignXXVIII
open scoped BigOperators
universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype V] [DecidableEq E] in
theorem flow_cut_balance (G : CubicMultiGraph V E) (f : E → ZMod 5)
    (hf : Flow G f) (S : Finset V) :
    ∑ e, ((if G.src e∈S then f e else 0) - (if G.tgt e∈S then f e else 0)) = 0 := by
  classical
  calc
    _ = ∑ e, ∑ v∈S, ((if G.src e=v then f e else 0) - (if G.tgt e=v then f e else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_sub_distrib]
      simp
    _ = ∑ v∈S, ∑ e, ((if G.src e=v then f e else 0) - (if G.tgt e=v then f e else 0)) := Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero (fun v _ => hf v)

omit [DecidableEq E] in
theorem flow_zero_of_bridge (G : CubicMultiGraph V E) (f : E → ZMod 5)
    (hf : Flow G f) (e : E)
    (hb : ¬ Relation.ReflTransGen
      (fun v w => ∃ g, g≠e ∧ ((G.src g=v ∧ G.tgt g=w) ∨ (G.tgt g=v ∧ G.src g=w)))
      (G.src e) (G.tgt e)) : f e = 0 := by
  classical
  let R := fun (v w : V) => ∃ g, g≠e ∧ ((G.src g=v ∧ G.tgt g=w) ∨ (G.tgt g=v ∧ G.src g=w))
  let S : Finset V := Finset.univ.filter (fun v => Relation.ReflTransGen R (G.src e) v)
  have hs : G.src e∈S := by simp [S, Relation.ReflTransGen.refl]
  have ht : G.tgt e∉S := by simpa [S,R] using hb
  have hf' (g : E) (hg : g≠e) : G.src g∈S ↔ G.tgt g∈S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact h.tail ⟨g,hg,Or.inl ⟨rfl,rfl⟩⟩
    · intro h
      exact h.tail ⟨g,hg,Or.inr ⟨rfl,rfl⟩⟩
  have hcut := flow_cut_balance G f hf S
  rw [Finset.sum_eq_single e] at hcut
  · simpa [hs,ht] using hcut
  · intro g _ hg
    by_cases h : G.src g∈S
    · have hh := (hf' g hg).mp h
      simp [h,hh]
    · have hh : G.tgt g∉S := fun h' => h ((hf' g hg).mpr h')
      simp [h,hh]
  · intro he
    exact (he (Finset.mem_univ _)).elim

omit [DecidableEq E] in
theorem nowhereZeroFlow_bridgeless (G : CubicMultiGraph V E) (f : E → ZMod 5)
    (hf : NowhereZeroFlow G f) : Bridgeless G := by
  intro e
  by_contra h
  exact hf.2 e (flow_zero_of_bridge G f hf.1 e h)

theorem bfCover_bridgeless (G : CubicMultiGraph V E) (Ms : Fin 6 → Finset E)
    (h : BFCover G Ms) : Bridgeless G := by
  intro e
  by_contra hb
  have hi : ∃ i : Fin 6, e∉Ms i := by
    by_contra! hn
    have he := h.2 e
    have hEq : (Finset.univ.filter fun i => e∈Ms i) = Finset.univ := by
      ext i
      simp [hn i]
    rw [hEq] at he
    norm_num at he
  obtain ⟨i,hi⟩ := hi
  obtain ⟨f,hf,hn⟩ := perfectMatching_complement_signedFlow G (Ms i) (h.1 i)
  have hz := flow_zero_of_bridge G f hf.1 e hb
  rcases hn e hi with h1|h1
  · rw [hz] at h1
    exact (by decide : (0:ZMod 5) ≠ 1) h1
  · rw [hz] at h1
    exact (by decide : (0:ZMod 5) ≠ -1) h1

end NextRiemannChallenge.CampaignXXVIII
namespace NextRiemannChallenge.CampaignXXVIII
open scoped BigOperators
section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def g52aSrc (e : Fin 78) : Fin 52 := ([0,0,0,1,1,2,2,3,3,4,4,5,5,6,8,8,9,9,10,10,11,11,12,12,13,13,14,16,17,17,18,18,19,19,20,20,21,21,22,22,23,25,25,26,26,27,27,28,28,29,29,30,30,33,34,34,35,35,36,36,37,37,38,38,39,40,42,42,43,43,44,44,45,46,46,47,47,50] : List (Fin 52)).getD e.val 0
def g52aTgt (e : Fin 78) : Fin 52 := ([1,4,39,2,5,3,6,7,16,6,7,7,17,8,9,12,10,13,11,14,15,31,14,15,15,16,45,51,18,21,19,22,20,23,24,33,23,24,24,34,25,26,29,27,30,28,31,32,48,31,32,32,33,51,35,38,36,39,37,40,41,50,40,41,41,42,43,46,44,47,45,48,49,48,49,49,50,51] : List (Fin 52)).getD e.val 0
def g52aGraph : CubicMultiGraph (Fin 52) (Fin 78) where
  src := g52aSrc
  tgt := g52aTgt
  loopless := by intro e; fin_cases e <;> decide
  degree := by intro v; fin_cases v <;> decide

def g52aMatchings (i : Fin 6) : Finset (Fin 78) :=
  (([[0,5,9,11,14,18,22,24,27,28,32,36,38,41,46,48,50,52,54,58,62,64,67,68,72,76],[0,5,9,11,14,19,21,23,25,29,31,33,34,42,43,47,52,55,57,59,60,66,70,73,75,77],[1,3,7,12,13,16,20,22,25,31,33,35,37,42,44,46,47,54,58,62,64,67,69,71,72,77],[1,3,7,12,13,17,18,23,26,27,30,35,36,38,41,45,49,51,55,57,59,60,66,71,74,76],[2,4,6,8,10,15,17,19,20,29,30,34,39,40,43,48,49,51,53,56,61,63,65,69,70,74],[2,4,6,8,10,15,16,21,24,26,28,32,37,39,40,44,45,50,53,56,61,63,65,68,73,75]] : List (List (Fin 78))).getD i.val []).toFinset

def g52aCirculations (i : Fin 6) : Fin 78 → ZMod 5 :=
  if i.val < 3 then fun e =>
    (([[0,3,2,1,4,0,1,2,3,0,3,0,4,1,0,1,3,2,0,3,4,1,0,1,0,2,3,0,0,4,4,1,0,4,1,4,0,4,0,1,4,0,4,3,2,3,0,3,0,4,0,2,0,4,0,1,2,3,0,2,4,1,0,1,0,2,2,0,0,2,2,3,0,2,3,2,0,1],[0,3,2,3,2,0,3,2,3,0,3,0,2,3,0,3,0,0,0,0,0,0,3,0,0,0,3,3,2,0,2,0,2,0,0,2,1,4,1,4,1,1,0,0,1,1,4,0,1,1,4,1,0,2,4,0,4,0,4,0,0,4,2,3,2,2,0,2,4,1,0,4,3,0,2,0,1,0],[3,0,2,0,3,3,2,0,3,3,2,3,0,0,2,3,0,2,2,3,0,2,0,3,2,0,3,3,2,3,2,0,2,0,2,0,3,0,3,2,3,3,0,3,0,3,0,0,3,3,2,3,2,2,0,2,2,3,0,2,3,2,0,2,0,2,2,0,2,0,2,0,0,2,3,2,3,0]] : List (List (ZMod 5))).getD i.val []).getD e.val 0
  else 0

def g52aIncidence (v : Fin 52) : Finset (Fin 78) :=
  (([[0,1,2],[0,3,4],[3,5,6],[5,7,8],[1,9,10],[4,11,12],[6,9,13],[7,10,11],[13,14,15],[14,16,17],[16,18,19],[18,20,21],[15,22,23],[17,24,25],[19,22,26],[20,23,24],[8,25,27],[12,28,29],[28,30,31],[30,32,33],[32,34,35],[29,36,37],[31,38,39],[33,36,40],[34,37,38],[40,41,42],[41,43,44],[43,45,46],[45,47,48],[42,49,50],[44,51,52],[21,46,49],[47,50,51],[35,52,53],[39,54,55],[54,56,57],[56,58,59],[58,60,61],[55,62,63],[2,57,64],[59,62,65],[60,63,64],[65,66,67],[66,68,69],[68,70,71],[26,70,72],[67,73,74],[69,75,76],[48,71,73],[72,74,75],[61,76,77],[27,53,77]] : List (List (Fin 78))).getD v.val []).toFinset

theorem g52aIncidence_eq (v : Fin 52) :
    Finset.univ.filter (fun e => Incident g52aGraph e v) = g52aIncidence v := by
  fin_cases v <;> decide

theorem g52aBF : BFCover g52aGraph g52aMatchings := by
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;> decide
  · intro e
    fin_cases e <;> decide

theorem g52aFlow_local (f : Fin 78 → ZMod 5)
    (h : ∀ v, ∑ e ∈ g52aIncidence v,
      ((if g52aGraph.src e = v then f e else 0) -
        (if g52aGraph.tgt e = v then f e else 0)) = 0) : Flow g52aGraph f := by
  intro v
  have hsum : (∑ e ∈ g52aIncidence v,
      ((if g52aGraph.src e = v then f e else 0) -
        (if g52aGraph.tgt e = v then f e else 0))) =
      ∑ e : Fin 78, ((if g52aGraph.src e = v then f e else 0) -
        (if g52aGraph.tgt e = v then f e else 0)) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro e _ he
    rw [← g52aIncidence_eq] at he
    have hn : ¬ Incident g52aGraph e v := fun h =>
      he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hsrc : g52aGraph.src e ≠ v := fun h => hn (Or.inl h)
    have htgt : g52aGraph.tgt e ≠ v := fun h => hn (Or.inr h)
    simp [hsrc,htgt]
  rw [← hsum]
  exact h v

theorem g52aSupport (i : Fin 6) :
    ComplementSupported g52aGraph (g52aMatchings i) (g52aCirculations i) := by
  constructor
  · apply g52aFlow_local
    intro v
    fin_cases i <;> fin_cases v <;> decide
  · fin_cases i <;> decide

theorem g52aActiveThree : ActiveComplementWitness g52aGraph 3 := by
  refine ⟨g52aMatchings,g52aCirculations,g52aBF,g52aSupport,?_,?_⟩
  · have hs : Finset.univ.filter (fun i => g52aCirculations i ≠ 0) ⊆
        ({0,1,2} : Finset (Fin 6)) := by
      intro i hi
      fin_cases i <;> simp_all [g52aCirculations]
    exact (Finset.card_le_card hs).trans (by decide)
  · constructor
    · apply g52aFlow_local
      intro v
      fin_cases v <;> decide
    · intro e
      fin_cases e <;> decide
theorem g52aStep (e f : Fin 78) (x y : Fin 52)
    (h : f ≠ e ∧ ((g52aGraph.src f=x ∧ g52aGraph.tgt f=y) ∨
      (g52aGraph.tgt f=x ∧ g52aGraph.src f=y))) :
    Relation.ReflTransGen
      (fun v w => ∃ f, f ≠ e ∧ ((g52aGraph.src f=v ∧ g52aGraph.tgt f=w) ∨
         (g52aGraph.tgt f=v ∧ g52aGraph.src f=w))) x y :=
  Relation.ReflTransGen.single ⟨f,h⟩

theorem g52aBridgeless : Bridgeless g52aGraph := by
  intro e
  fin_cases e
  · exact (g52aStep 0 1 0 4 (by decide)).trans ((g52aStep 0 9 4 6 (by decide)).trans ((g52aStep 0 6 6 2 (by decide)).trans (g52aStep 0 3 2 1 (by decide))))
  · exact (g52aStep 1 0 0 1 (by decide)).trans ((g52aStep 1 3 1 2 (by decide)).trans ((g52aStep 1 6 2 6 (by decide)).trans (g52aStep 1 9 6 4 (by decide))))
  · exact (g52aStep 2 0 0 1 (by decide)).trans ((g52aStep 2 4 1 5 (by decide)).trans ((g52aStep 2 12 5 17 (by decide)).trans ((g52aStep 2 28 17 18 (by decide)).trans ((g52aStep 2 31 18 22 (by decide)).trans ((g52aStep 2 39 22 34 (by decide)).trans ((g52aStep 2 54 34 35 (by decide)).trans (g52aStep 2 57 35 39 (by decide))))))))
  · exact (g52aStep 3 0 1 0 (by decide)).trans ((g52aStep 3 1 0 4 (by decide)).trans ((g52aStep 3 9 4 6 (by decide)).trans (g52aStep 3 6 6 2 (by decide))))
  · exact (g52aStep 4 0 1 0 (by decide)).trans ((g52aStep 4 1 0 4 (by decide)).trans ((g52aStep 4 10 4 7 (by decide)).trans (g52aStep 4 11 7 5 (by decide))))
  · exact (g52aStep 5 3 2 1 (by decide)).trans ((g52aStep 5 4 1 5 (by decide)).trans ((g52aStep 5 11 5 7 (by decide)).trans (g52aStep 5 7 7 3 (by decide))))
  · exact (g52aStep 6 3 2 1 (by decide)).trans ((g52aStep 6 0 1 0 (by decide)).trans ((g52aStep 6 1 0 4 (by decide)).trans (g52aStep 6 9 4 6 (by decide))))
  · exact (g52aStep 7 5 3 2 (by decide)).trans ((g52aStep 7 3 2 1 (by decide)).trans ((g52aStep 7 4 1 5 (by decide)).trans (g52aStep 7 11 5 7 (by decide))))
  · exact (g52aStep 8 5 3 2 (by decide)).trans ((g52aStep 8 6 2 6 (by decide)).trans ((g52aStep 8 13 6 8 (by decide)).trans ((g52aStep 8 14 8 9 (by decide)).trans ((g52aStep 8 17 9 13 (by decide)).trans (g52aStep 8 25 13 16 (by decide))))))
  · exact (g52aStep 9 1 4 0 (by decide)).trans ((g52aStep 9 0 0 1 (by decide)).trans ((g52aStep 9 3 1 2 (by decide)).trans (g52aStep 9 6 2 6 (by decide))))
  · exact (g52aStep 10 1 4 0 (by decide)).trans ((g52aStep 10 0 0 1 (by decide)).trans ((g52aStep 10 4 1 5 (by decide)).trans (g52aStep 10 11 5 7 (by decide))))
  · exact (g52aStep 11 4 5 1 (by decide)).trans ((g52aStep 11 0 1 0 (by decide)).trans ((g52aStep 11 1 0 4 (by decide)).trans (g52aStep 11 10 4 7 (by decide))))
  · exact (g52aStep 12 4 5 1 (by decide)).trans ((g52aStep 12 0 1 0 (by decide)).trans ((g52aStep 12 2 0 39 (by decide)).trans ((g52aStep 12 57 39 35 (by decide)).trans ((g52aStep 12 54 35 34 (by decide)).trans ((g52aStep 12 39 34 22 (by decide)).trans ((g52aStep 12 31 22 18 (by decide)).trans (g52aStep 12 28 18 17 (by decide))))))))
  · exact (g52aStep 13 6 6 2 (by decide)).trans ((g52aStep 13 5 2 3 (by decide)).trans ((g52aStep 13 8 3 16 (by decide)).trans ((g52aStep 13 25 16 13 (by decide)).trans ((g52aStep 13 17 13 9 (by decide)).trans (g52aStep 13 14 9 8 (by decide))))))
  · exact (g52aStep 14 15 8 12 (by decide)).trans ((g52aStep 14 22 12 14 (by decide)).trans ((g52aStep 14 19 14 10 (by decide)).trans (g52aStep 14 16 10 9 (by decide))))
  · exact (g52aStep 15 14 8 9 (by decide)).trans ((g52aStep 15 16 9 10 (by decide)).trans ((g52aStep 15 19 10 14 (by decide)).trans (g52aStep 15 22 14 12 (by decide))))
  · exact (g52aStep 16 14 9 8 (by decide)).trans ((g52aStep 16 15 8 12 (by decide)).trans ((g52aStep 16 22 12 14 (by decide)).trans (g52aStep 16 19 14 10 (by decide))))
  · exact (g52aStep 17 14 9 8 (by decide)).trans ((g52aStep 17 15 8 12 (by decide)).trans ((g52aStep 17 23 12 15 (by decide)).trans (g52aStep 17 24 15 13 (by decide))))
  · exact (g52aStep 18 16 10 9 (by decide)).trans ((g52aStep 18 17 9 13 (by decide)).trans ((g52aStep 18 24 13 15 (by decide)).trans (g52aStep 18 20 15 11 (by decide))))
  · exact (g52aStep 19 16 10 9 (by decide)).trans ((g52aStep 19 14 9 8 (by decide)).trans ((g52aStep 19 15 8 12 (by decide)).trans (g52aStep 19 22 12 14 (by decide))))
  · exact (g52aStep 20 18 11 10 (by decide)).trans ((g52aStep 20 16 10 9 (by decide)).trans ((g52aStep 20 17 9 13 (by decide)).trans (g52aStep 20 24 13 15 (by decide))))
  · exact (g52aStep 21 18 11 10 (by decide)).trans ((g52aStep 21 19 10 14 (by decide)).trans ((g52aStep 21 26 14 45 (by decide)).trans ((g52aStep 21 70 45 44 (by decide)).trans ((g52aStep 21 71 44 48 (by decide)).trans ((g52aStep 21 48 48 28 (by decide)).trans ((g52aStep 21 45 28 27 (by decide)).trans (g52aStep 21 46 27 31 (by decide))))))))
  · exact (g52aStep 22 15 12 8 (by decide)).trans ((g52aStep 22 14 8 9 (by decide)).trans ((g52aStep 22 16 9 10 (by decide)).trans (g52aStep 22 19 10 14 (by decide))))
  · exact (g52aStep 23 15 12 8 (by decide)).trans ((g52aStep 23 14 8 9 (by decide)).trans ((g52aStep 23 17 9 13 (by decide)).trans (g52aStep 23 24 13 15 (by decide))))
  · exact (g52aStep 24 17 13 9 (by decide)).trans ((g52aStep 24 14 9 8 (by decide)).trans ((g52aStep 24 15 8 12 (by decide)).trans (g52aStep 24 23 12 15 (by decide))))
  · exact (g52aStep 25 17 13 9 (by decide)).trans ((g52aStep 25 14 9 8 (by decide)).trans ((g52aStep 25 13 8 6 (by decide)).trans ((g52aStep 25 6 6 2 (by decide)).trans ((g52aStep 25 5 2 3 (by decide)).trans (g52aStep 25 8 3 16 (by decide))))))
  · exact (g52aStep 26 19 14 10 (by decide)).trans ((g52aStep 26 18 10 11 (by decide)).trans ((g52aStep 26 21 11 31 (by decide)).trans ((g52aStep 26 46 31 27 (by decide)).trans ((g52aStep 26 45 27 28 (by decide)).trans ((g52aStep 26 48 28 48 (by decide)).trans ((g52aStep 26 71 48 44 (by decide)).trans (g52aStep 26 70 44 45 (by decide))))))))
  · exact (g52aStep 27 8 16 3 (by decide)).trans ((g52aStep 27 5 3 2 (by decide)).trans ((g52aStep 27 3 2 1 (by decide)).trans ((g52aStep 27 0 1 0 (by decide)).trans ((g52aStep 27 2 0 39 (by decide)).trans ((g52aStep 27 64 39 41 (by decide)).trans ((g52aStep 27 60 41 37 (by decide)).trans ((g52aStep 27 61 37 50 (by decide)).trans (g52aStep 27 77 50 51 (by decide)))))))))
  · exact (g52aStep 28 29 17 21 (by decide)).trans ((g52aStep 28 36 21 23 (by decide)).trans ((g52aStep 28 33 23 19 (by decide)).trans (g52aStep 28 30 19 18 (by decide))))
  · exact (g52aStep 29 28 17 18 (by decide)).trans ((g52aStep 29 30 18 19 (by decide)).trans ((g52aStep 29 33 19 23 (by decide)).trans (g52aStep 29 36 23 21 (by decide))))
  · exact (g52aStep 30 28 18 17 (by decide)).trans ((g52aStep 30 29 17 21 (by decide)).trans ((g52aStep 30 36 21 23 (by decide)).trans (g52aStep 30 33 23 19 (by decide))))
  · exact (g52aStep 31 28 18 17 (by decide)).trans ((g52aStep 31 29 17 21 (by decide)).trans ((g52aStep 31 37 21 24 (by decide)).trans (g52aStep 31 38 24 22 (by decide))))
  · exact (g52aStep 32 30 19 18 (by decide)).trans ((g52aStep 32 31 18 22 (by decide)).trans ((g52aStep 32 38 22 24 (by decide)).trans (g52aStep 32 34 24 20 (by decide))))
  · exact (g52aStep 33 30 19 18 (by decide)).trans ((g52aStep 33 28 18 17 (by decide)).trans ((g52aStep 33 29 17 21 (by decide)).trans (g52aStep 33 36 21 23 (by decide))))
  · exact (g52aStep 34 32 20 19 (by decide)).trans ((g52aStep 34 30 19 18 (by decide)).trans ((g52aStep 34 31 18 22 (by decide)).trans (g52aStep 34 38 22 24 (by decide))))
  · exact (g52aStep 35 32 20 19 (by decide)).trans ((g52aStep 35 33 19 23 (by decide)).trans ((g52aStep 35 40 23 25 (by decide)).trans ((g52aStep 35 41 25 26 (by decide)).trans ((g52aStep 35 44 26 30 (by decide)).trans (g52aStep 35 52 30 33 (by decide))))))
  · exact (g52aStep 36 29 21 17 (by decide)).trans ((g52aStep 36 28 17 18 (by decide)).trans ((g52aStep 36 30 18 19 (by decide)).trans (g52aStep 36 33 19 23 (by decide))))
  · exact (g52aStep 37 29 21 17 (by decide)).trans ((g52aStep 37 28 17 18 (by decide)).trans ((g52aStep 37 31 18 22 (by decide)).trans (g52aStep 37 38 22 24 (by decide))))
  · exact (g52aStep 38 31 22 18 (by decide)).trans ((g52aStep 38 28 18 17 (by decide)).trans ((g52aStep 38 29 17 21 (by decide)).trans (g52aStep 38 37 21 24 (by decide))))
  · exact (g52aStep 39 31 22 18 (by decide)).trans ((g52aStep 39 28 18 17 (by decide)).trans ((g52aStep 39 12 17 5 (by decide)).trans ((g52aStep 39 4 5 1 (by decide)).trans ((g52aStep 39 0 1 0 (by decide)).trans ((g52aStep 39 2 0 39 (by decide)).trans ((g52aStep 39 57 39 35 (by decide)).trans (g52aStep 39 54 35 34 (by decide))))))))
  · exact (g52aStep 40 33 23 19 (by decide)).trans ((g52aStep 40 32 19 20 (by decide)).trans ((g52aStep 40 35 20 33 (by decide)).trans ((g52aStep 40 52 33 30 (by decide)).trans ((g52aStep 40 44 30 26 (by decide)).trans (g52aStep 40 41 26 25 (by decide))))))
  · exact (g52aStep 41 42 25 29 (by decide)).trans ((g52aStep 41 49 29 31 (by decide)).trans ((g52aStep 41 46 31 27 (by decide)).trans (g52aStep 41 43 27 26 (by decide))))
  · exact (g52aStep 42 41 25 26 (by decide)).trans ((g52aStep 42 43 26 27 (by decide)).trans ((g52aStep 42 46 27 31 (by decide)).trans (g52aStep 42 49 31 29 (by decide))))
  · exact (g52aStep 43 41 26 25 (by decide)).trans ((g52aStep 43 42 25 29 (by decide)).trans ((g52aStep 43 49 29 31 (by decide)).trans (g52aStep 43 46 31 27 (by decide))))
  · exact (g52aStep 44 41 26 25 (by decide)).trans ((g52aStep 44 42 25 29 (by decide)).trans ((g52aStep 44 50 29 32 (by decide)).trans (g52aStep 44 51 32 30 (by decide))))
  · exact (g52aStep 45 43 27 26 (by decide)).trans ((g52aStep 45 44 26 30 (by decide)).trans ((g52aStep 45 51 30 32 (by decide)).trans (g52aStep 45 47 32 28 (by decide))))
  · exact (g52aStep 46 43 27 26 (by decide)).trans ((g52aStep 46 41 26 25 (by decide)).trans ((g52aStep 46 42 25 29 (by decide)).trans (g52aStep 46 49 29 31 (by decide))))
  · exact (g52aStep 47 45 28 27 (by decide)).trans ((g52aStep 47 43 27 26 (by decide)).trans ((g52aStep 47 44 26 30 (by decide)).trans (g52aStep 47 51 30 32 (by decide))))
  · exact (g52aStep 48 45 28 27 (by decide)).trans ((g52aStep 48 46 27 31 (by decide)).trans ((g52aStep 48 21 31 11 (by decide)).trans ((g52aStep 48 18 11 10 (by decide)).trans ((g52aStep 48 19 10 14 (by decide)).trans ((g52aStep 48 26 14 45 (by decide)).trans ((g52aStep 48 70 45 44 (by decide)).trans (g52aStep 48 71 44 48 (by decide))))))))
  · exact (g52aStep 49 42 29 25 (by decide)).trans ((g52aStep 49 41 25 26 (by decide)).trans ((g52aStep 49 43 26 27 (by decide)).trans (g52aStep 49 46 27 31 (by decide))))
  · exact (g52aStep 50 42 29 25 (by decide)).trans ((g52aStep 50 41 25 26 (by decide)).trans ((g52aStep 50 44 26 30 (by decide)).trans (g52aStep 50 51 30 32 (by decide))))
  · exact (g52aStep 51 44 30 26 (by decide)).trans ((g52aStep 51 41 26 25 (by decide)).trans ((g52aStep 51 42 25 29 (by decide)).trans (g52aStep 51 50 29 32 (by decide))))
  · exact (g52aStep 52 44 30 26 (by decide)).trans ((g52aStep 52 41 26 25 (by decide)).trans ((g52aStep 52 40 25 23 (by decide)).trans ((g52aStep 52 33 23 19 (by decide)).trans ((g52aStep 52 32 19 20 (by decide)).trans (g52aStep 52 35 20 33 (by decide))))))
  · exact (g52aStep 53 35 33 20 (by decide)).trans ((g52aStep 53 32 20 19 (by decide)).trans ((g52aStep 53 30 19 18 (by decide)).trans ((g52aStep 53 28 18 17 (by decide)).trans ((g52aStep 53 12 17 5 (by decide)).trans ((g52aStep 53 11 5 7 (by decide)).trans ((g52aStep 53 7 7 3 (by decide)).trans ((g52aStep 53 8 3 16 (by decide)).trans (g52aStep 53 27 16 51 (by decide)))))))))
  · exact (g52aStep 54 55 34 38 (by decide)).trans ((g52aStep 54 62 38 40 (by decide)).trans ((g52aStep 54 59 40 36 (by decide)).trans (g52aStep 54 56 36 35 (by decide))))
  · exact (g52aStep 55 54 34 35 (by decide)).trans ((g52aStep 55 56 35 36 (by decide)).trans ((g52aStep 55 59 36 40 (by decide)).trans (g52aStep 55 62 40 38 (by decide))))
  · exact (g52aStep 56 54 35 34 (by decide)).trans ((g52aStep 56 55 34 38 (by decide)).trans ((g52aStep 56 62 38 40 (by decide)).trans (g52aStep 56 59 40 36 (by decide))))
  · exact (g52aStep 57 54 35 34 (by decide)).trans ((g52aStep 57 55 34 38 (by decide)).trans ((g52aStep 57 63 38 41 (by decide)).trans (g52aStep 57 64 41 39 (by decide))))
  · exact (g52aStep 58 56 36 35 (by decide)).trans ((g52aStep 58 57 35 39 (by decide)).trans ((g52aStep 58 64 39 41 (by decide)).trans (g52aStep 58 60 41 37 (by decide))))
  · exact (g52aStep 59 56 36 35 (by decide)).trans ((g52aStep 59 54 35 34 (by decide)).trans ((g52aStep 59 55 34 38 (by decide)).trans (g52aStep 59 62 38 40 (by decide))))
  · exact (g52aStep 60 58 37 36 (by decide)).trans ((g52aStep 60 56 36 35 (by decide)).trans ((g52aStep 60 57 35 39 (by decide)).trans (g52aStep 60 64 39 41 (by decide))))
  · exact (g52aStep 61 58 37 36 (by decide)).trans ((g52aStep 61 59 36 40 (by decide)).trans ((g52aStep 61 65 40 42 (by decide)).trans ((g52aStep 61 66 42 43 (by decide)).trans ((g52aStep 61 69 43 47 (by decide)).trans (g52aStep 61 76 47 50 (by decide))))))
  · exact (g52aStep 62 55 38 34 (by decide)).trans ((g52aStep 62 54 34 35 (by decide)).trans ((g52aStep 62 56 35 36 (by decide)).trans (g52aStep 62 59 36 40 (by decide))))
  · exact (g52aStep 63 55 38 34 (by decide)).trans ((g52aStep 63 54 34 35 (by decide)).trans ((g52aStep 63 57 35 39 (by decide)).trans (g52aStep 63 64 39 41 (by decide))))
  · exact (g52aStep 64 57 39 35 (by decide)).trans ((g52aStep 64 54 35 34 (by decide)).trans ((g52aStep 64 55 34 38 (by decide)).trans (g52aStep 64 63 38 41 (by decide))))
  · exact (g52aStep 65 59 40 36 (by decide)).trans ((g52aStep 65 58 36 37 (by decide)).trans ((g52aStep 65 61 37 50 (by decide)).trans ((g52aStep 65 76 50 47 (by decide)).trans ((g52aStep 65 69 47 43 (by decide)).trans (g52aStep 65 66 43 42 (by decide))))))
  · exact (g52aStep 66 67 42 46 (by decide)).trans ((g52aStep 66 73 46 48 (by decide)).trans ((g52aStep 66 71 48 44 (by decide)).trans (g52aStep 66 68 44 43 (by decide))))
  · exact (g52aStep 67 66 42 43 (by decide)).trans ((g52aStep 67 68 43 44 (by decide)).trans ((g52aStep 67 71 44 48 (by decide)).trans (g52aStep 67 73 48 46 (by decide))))
  · exact (g52aStep 68 66 43 42 (by decide)).trans ((g52aStep 68 67 42 46 (by decide)).trans ((g52aStep 68 73 46 48 (by decide)).trans (g52aStep 68 71 48 44 (by decide))))
  · exact (g52aStep 69 66 43 42 (by decide)).trans ((g52aStep 69 67 42 46 (by decide)).trans ((g52aStep 69 74 46 49 (by decide)).trans (g52aStep 69 75 49 47 (by decide))))
  · exact (g52aStep 70 68 44 43 (by decide)).trans ((g52aStep 70 69 43 47 (by decide)).trans ((g52aStep 70 75 47 49 (by decide)).trans (g52aStep 70 72 49 45 (by decide))))
  · exact (g52aStep 71 68 44 43 (by decide)).trans ((g52aStep 71 66 43 42 (by decide)).trans ((g52aStep 71 67 42 46 (by decide)).trans (g52aStep 71 73 46 48 (by decide))))
  · exact (g52aStep 72 70 45 44 (by decide)).trans ((g52aStep 72 68 44 43 (by decide)).trans ((g52aStep 72 69 43 47 (by decide)).trans (g52aStep 72 75 47 49 (by decide))))
  · exact (g52aStep 73 67 46 42 (by decide)).trans ((g52aStep 73 66 42 43 (by decide)).trans ((g52aStep 73 68 43 44 (by decide)).trans (g52aStep 73 71 44 48 (by decide))))
  · exact (g52aStep 74 67 46 42 (by decide)).trans ((g52aStep 74 66 42 43 (by decide)).trans ((g52aStep 74 69 43 47 (by decide)).trans (g52aStep 74 75 47 49 (by decide))))
  · exact (g52aStep 75 69 47 43 (by decide)).trans ((g52aStep 75 66 43 42 (by decide)).trans ((g52aStep 75 67 42 46 (by decide)).trans (g52aStep 75 74 46 49 (by decide))))
  · exact (g52aStep 76 69 47 43 (by decide)).trans ((g52aStep 76 66 43 42 (by decide)).trans ((g52aStep 76 65 42 40 (by decide)).trans ((g52aStep 76 59 40 36 (by decide)).trans ((g52aStep 76 58 36 37 (by decide)).trans (g52aStep 76 61 37 50 (by decide))))))
  · exact (g52aStep 77 61 50 37 (by decide)).trans ((g52aStep 77 58 37 36 (by decide)).trans ((g52aStep 77 56 36 35 (by decide)).trans ((g52aStep 77 54 35 34 (by decide)).trans ((g52aStep 77 39 34 22 (by decide)).trans ((g52aStep 77 38 22 24 (by decide)).trans ((g52aStep 77 34 24 20 (by decide)).trans ((g52aStep 77 35 20 33 (by decide)).trans (g52aStep 77 53 33 51 (by decide)))))))))


end
end NextRiemannChallenge.CampaignXXVIII
