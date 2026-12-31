module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.CampaignXXVIIIPhaseThree
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.CampaignXXXII
open NextRiemannChallenge.CampaignXXVIII
universe u v
variable {V : Type u} {E : Type v} [Fintype E] [DecidableEq V] [DecidableEq E]
def EvenSub (G : CubicMultiGraph V E) (A : Finset E) : Prop :=
  ∀ v, (A.filter fun e => Incident G e v).card % 2 = 0

def hits {n : ℕ} (A : Fin n → Finset E) (e : E) : ℕ :=
  (Finset.univ.filter fun i => e ∈ A i).card

def front (M : Fin 6 → Finset E) : Fin 3 → Finset E := fun j => M (Fin.castLE (by decide) j)

def rule (a b : ℕ) : Prop :=
  (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ (b = 1 ∨ b = 2))

def Extends (G : CubicMultiGraph V E) (M : Fin 6 → Finset E) (C : Fin 3 → Finset E) : Prop :=
  (∀ i, EvenSub G (C i)) ∧ ∀ e, rule (hits (front M) e) (hits C e)

def AlternatingSeamCover (G : CubicMultiGraph V E) : Prop :=
  ∃ M C, BFCover G M ∧ Extends G M C

def CDC (G : CubicMultiGraph V E) (A : Fin 5 → Finset E) : Prop :=
  (∀ i, EvenSub G (A i)) ∧ ∀ e, hits A e = 2

def TwoColor (G : CubicMultiGraph V E) (A : Finset E) : Prop :=
  ∃ c : E → Bool, ∀ v e f, e ∈ A → f ∈ A → Incident G e v → Incident G f v → e ≠ f → c e ≠ c f

section Seam
open NextRiemannChallenge.CampaignXXVIIIPhaseThree
open Finset

/- Count loops twice before passing to the loop-free carrier. -/
omit [DecidableEq E] in
theorem loopless_of_cubic_cuts (s t : E → V)
    (degree : ∀ v, (univ.filter fun e => s e = v).card +
      (univ.filter fun e => t e = v).card = 3)
    (cuts : ∀ S : Finset V, (univ.filter fun e => ¬ (s e ∈ S ↔ t e ∈ S)).card ≠ 1) :
    ∀ e, s e ≠ t e := by
  classical
  intro e he
  let A := univ.filter fun i => s i = s e
  let B := univ.filter fun i => t i = s e
  have h : A.card + B.card = 3 := degree _
  have i : 0 < (A ∩ B).card := card_pos.mpr ⟨e, by simp [A,B,he]⟩
  have a := card_le_card (show A ∩ B ⊆ A from inter_subset_left)
  have b := card_le_card (show A ∩ B ⊆ B from inter_subset_right)
  have eq : (univ.filter fun i => ¬ (s i ∈ ({s e} : Finset V) ↔ t i ∈ ({s e} : Finset V))) =
      (A ∪ B) \ (A ∩ B) := by
    ext j
    simp only [A,B,mem_filter,mem_univ,true_and,mem_singleton,mem_sdiff,mem_union,mem_inter]
    tauto
  apply cuts {s e}
  rw [eq, card_sdiff_of_subset (Subset.trans (show A ∩ B ⊆ A from inter_subset_left) (subset_union_left))]
  have := card_union_add_card_inter A B
  omega

def st93 (G : CubicMultiGraph V E) (v : V) := univ.filter fun e => Incident G e v

def flag93 (A : Finset E) (e : E) : ℕ := if e ∈ A then 1 else 0

omit [Fintype E] in
theorem hit3 (C : Fin 3 → Finset E) (e : E) :
    hits C e = flag93 (C 0) e + flag93 (C 1) e + flag93 (C 2) e := by
  rw [hits, card_filter]
  simp [-sum_boole, Fin.sum_univ_succ, flag93, add_assoc]

theorem flag_sum (G : CubicMultiGraph V E) (A : Finset E) (v : V) :
    ∑ e ∈ st93 G v, flag93 A e = (A.filter fun e => Incident G e v).card := by
  unfold flag93
  rw [← card_filter]
  congr 1
  ext
  simp [st93,and_comm]

omit [DecidableEq E] in
theorem star_three (G : CubicMultiGraph V E) (v : V) : (st93 G v).card = 3 := G.degree v

theorem front_total (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) (v : V) : ∑ e ∈ st93 G v, hits (front M) e = 3 := by
  simp_rw [hit3, sum_add_distrib, flag_sum]
  unfold front
  rw [h.1 _ _,h.1 _ _,h.1 _ _]

def seam (M : Fin 6 → Finset E) := univ.filter fun e => hits (front M) e ≠ 1
def lastRow (M : Fin 6 → Finset E) (C : Fin 3 → Finset E) :=
  univ.filter fun e => (hits C e + flag93 (seam M) e) % 2 = 1

def completeRows (M : Fin 6 → Finset E) (C : Fin 3 → Finset E) : Fin 5 → Finset E :=
  ![C 0,C 1,C 2,seam M,lastRow M C]

theorem front_bound (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) (e : E) : hits (front M) e ≤ 2 := by
  rw [← h.2 e]
  apply card_le_card_of_injOn (Fin.castLE (show 3 ≤ 6 by decide))
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro i _ j _ he
    exact Fin.ext (congrArg (fun j : Fin 6 => j.val) he)

theorem seam_profile (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) (v : V) :
    let n := fun j => ((st93 G v).filter fun e => hits (front M) e = j).card
    (n 0 = 0 ∧ n 1 = 3 ∧ n 2 = 0) ∨ (n 0 = 1 ∧ n 1 = 1 ∧ n 2 = 1) := by
  obtain ⟨x,y,z,hxy,hxz,hyz,hs⟩ := card_eq_three.mp (star_three G v)
  have ht := front_total G h v
  rw [hs] at ht
  simp only [sum_insert,mem_insert,mem_singleton,not_false_eq_true,hxy,hxz,hyz,
    or_self,sum_singleton] at ht
  dsimp only
  rw [hs]
  simp only [card_filter,sum_insert,mem_insert,mem_singleton,not_false_eq_true,hxy,hxz,hyz,
    or_self,sum_singleton]
  have := front_bound G h x
  have := front_bound G h y
  have := front_bound G h z
  split_ifs <;> omega

theorem seam_degree (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) : EvenSub G (seam M) := by
  intro v
  have he : ((seam M).filter fun e => Incident G e v) =
      st93 G v \ ((st93 G v).filter fun e => hits (front M) e = 1) := by
    ext e
    simp [seam,st93]
    tauto
  rw [he,card_sdiff_of_subset (filter_subset _ _), star_three]
  have hp := seam_profile G h v
  dsimp only at hp
  rcases hp with h1|h1 <;> rw [h1.2.1]

theorem seam_alternates (G : CubicMultiGraph V E) {M : Fin 6 → Finset E}
    (h : BFCover G M) : TwoColor G (seam M) := by
  refine ⟨fun e => decide (hits (front M) e = 2), ?_⟩
  intro v e f he hf ie jf d eq
  simp [seam] at he hf
  simp at eq
  have h0 := front_bound G h e
  have h1 := front_bound G h f
  have ef : hits (front M) e = hits (front M) f := by omega
  have sub : ({e,f} : Finset E) ⊆ (st93 G v).filter fun i => hits (front M) i = hits (front M) e := by
    simp [insert_subset_iff, st93, ie,jf,ef]
  have hc := card_le_card sub
  simp [d] at hc
  have hp := seam_profile G h v
  dsimp only at hp
  by_cases hx : hits (front M) e = 2
  · rw [hx] at hc
    rcases hp with hh|hh <;> have := hh.2.2 <;> omega
  · rw [show hits (front M) e = 0 by omega] at hc
    rcases hp with hh|hh <;> have := hh.1 <;> omega

theorem edge_completion {G : CubicMultiGraph V E} {M : Fin 6 → Finset E}
    {C : Fin 3 → Finset E} (h : Extends G M C) (e : E) :
    hits C e + flag93 (seam M) e + flag93 (lastRow M C) e = 2 ∧
    (e ∈ seam M ∩ lastRow M C ↔ hits (front M) e = 2) ∧
    (e ∈ seam M \ lastRow M C ↔ hits (front M) e = 0) := by
  have hr := h.2 e
  unfold rule at hr
  simp [flag93,lastRow,seam]
  split_ifs <;> omega

theorem seam_cdc {G : CubicMultiGraph V E} {M : Fin 6 → Finset E}
    {C : Fin 3 → Finset E} (h : BFCover G M) (q : Extends G M C) :
    CDC G (completeRows M C) := by
  constructor
  · intro i
    fin_cases i
    · exact q.1 0
    · exact q.1 1
    · exact q.1 2
    · exact seam_degree G h
    · change EvenSub G (lastRow M C)
      intro v
      have H := sum_congr (s₁ := st93 G v) rfl (fun e _ => (edge_completion q e).1)
      simp only [hit3,sum_add_distrib,flag_sum,sum_const,smul_eq_mul,star_three] at H
      have := q.1 0 v
      have := q.1 1 v
      have := q.1 2 v
      have := seam_degree G h v
      omega
  · intro e
    have he := (edge_completion q e).1
    rw [hit3] at he
    rw [hits,card_filter]
    simpa [-sum_boole,Fin.sum_univ_succ,completeRows,flag93,add_assoc] using! he

def FanRaspaud (G : CubicMultiGraph V E) : Prop :=
  ∃ A : Fin 3 → Finset E, (∀ i, IsPerfectMatching G (A i)) ∧ ∀ e, ¬ ∀ i, e ∈ A i

theorem asc_fan {G : CubicMultiGraph V E} (h : AlternatingSeamCover G) : FanRaspaud G := by
  obtain ⟨M,_,hm,_⟩ := h
  refine ⟨front M,fun i => hm.1 _,fun e ha => ?_⟩
  have := front_bound G hm e
  simp [hits,ha] at this

def SeamLaw : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E), Bridgeless G → AlternatingSeamCover G

def FiveCDC : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : CubicMultiGraph V E), Bridgeless G → ∃ A, CDC G A

theorem asc_berge (h : SeamLaw.{u,v}) : BergeFulkerson.{u,v} := by
  intro V E _ _ _ _ G hb
  obtain ⟨M,_,hm,_⟩ := h V E G hb
  exact ⟨M,hm⟩

theorem asc_five (h : SeamLaw.{u,v}) : FiveCDC.{u,v} := by
  intro V E _ _ _ _ G hb
  obtain ⟨M,C,hm,hc⟩ := h V E G hb
  exact ⟨_,seam_cdc hm hc⟩

end Seam
section BinaryFlow
open Finset

def parityPair (C : Fin 3 → Finset E) (e : E) : ZMod 2 × ZMod 2 :=
  (↑(flag93 (C 0) e + flag93 (C 1) e), ↑(flag93 (C 1) e + flag93 (C 2) e))

/-- Extend by zero across deleted edges. In characteristic two, signs coincide. -/
def ResidualFourFlow (G : CubicMultiGraph V E) (M : Fin 6 → Finset E)
    (f : E → ZMod 2 × ZMod 2) : Prop :=
  (∀ v, ∑ e ∈ st93 G v, f e = 0) ∧ ∀ e, f e = 0 ↔ hits (front M) e = 2

theorem parity_zero {G : CubicMultiGraph V E} {A : Finset E} (h : EvenSub G A) (v : V) :
    ∑ e ∈ st93 G v, (flag93 A e : ZMod 2) = 0 := by
  rw [← Nat.cast_sum, flag_sum, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero (h v)

theorem bit_flow_rule (a x y z : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (h : rule a (x+y+z)) :
    ((↑(x+y), ↑(y+z)) : ZMod 2 × ZMod 2) = 0 ↔ a = 2 := by
  unfold rule at h
  rw [Prod.mk_eq_zero, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  omega

theorem residual_four_flow {G : CubicMultiGraph V E} {M : Fin 6 → Finset E}
    {C : Fin 3 → Finset E} (q : Extends G M C) : ResidualFourFlow G M (parityPair C) := by
  constructor
  · intro v
    apply Prod.ext
    · change (AddMonoidHom.fst (ZMod 2) (ZMod 2)) (∑ e ∈ st93 G v, parityPair C e) = 0
      rw [map_sum]
      simp [parityPair,sum_add_distrib,parity_zero (q.1 0) v,parity_zero (q.1 1) v]
    · change (AddMonoidHom.snd (ZMod 2) (ZMod 2)) (∑ e ∈ st93 G v, parityPair C e) = 0
      rw [map_sum]
      simp [parityPair,sum_add_distrib,parity_zero (q.1 1) v,parity_zero (q.1 2) v]
  · intro e
    have h := q.2 e
    rw [hit3 C] at h
    have small (A : Finset E) : flag93 A e ≤ 1 := by unfold flag93; split <;> decide
    exact bit_flow_rule _ _ _ _ (small _) (small _) (small _) h

end BinaryFlow

section Transport
universe u' v'
variable {V' : Type u'} {E' : Type v'} [Fintype E'] [DecidableEq V'] [DecidableEq E']

/-- An isomorphism preserving incidences allows per-edge orientation reversal. -/
structure SeamIso (G : CubicMultiGraph V E) (H : CubicMultiGraph V' E') where
  vertex : V ≃ V'
  edge : E ≃ E'
  incident : ∀ e x, Incident G e x ↔ Incident H (edge e) (vertex x)

def SeamIso.symm {G : CubicMultiGraph V E} {H : CubicMultiGraph V' E'}
    (I : SeamIso G H) : SeamIso H G where
  vertex := I.vertex.symm
  edge := I.edge.symm
  incident e x := by
    simpa using (I.incident (I.edge.symm e) (I.vertex.symm x)).symm

omit [DecidableEq E] [DecidableEq E'] in
theorem seam_map_card {G : CubicMultiGraph V E} {H : CubicMultiGraph V' E'}
    (I : SeamIso G H) (A : Finset E) (x : V) :
    ((A.map I.edge.toEmbedding).filter fun e => Incident H e (I.vertex x)).card =
      (A.filter fun e => Incident G e x).card := by
  have h : (A.map I.edge.toEmbedding).filter (fun e => Incident H e (I.vertex x)) =
      (A.filter fun e => Incident G e x).map I.edge.toEmbedding := by
    ext y
    obtain ⟨e,rfl⟩ := I.edge.surjective y
    simp [I.incident]
  rw [h, Finset.card_map]

omit [Fintype E] [Fintype E'] in
theorem seam_hits_map {n : ℕ} (I : E ≃ E') (A : Fin n → Finset E) (e : E) :
    hits (fun j => (A j).map I.toEmbedding) (I e) = hits A e := by
  unfold hits
  congr 1
  ext i
  simp

theorem seam_iso_forward {G : CubicMultiGraph V E} {H : CubicMultiGraph V' E'}
    (I : SeamIso G H) (h : AlternatingSeamCover G) : AlternatingSeamCover H := by
  obtain ⟨M,C,⟨hm,hb⟩,hc,hr⟩ := h
  let M' := fun i => (M i).map I.edge.toEmbedding
  let C' := fun i => (C i).map I.edge.toEmbedding
  refine ⟨M',C',⟨?_,?_⟩,?_,?_⟩
  · intro i x
    obtain ⟨v,rfl⟩ := I.vertex.surjective x
    exact (seam_map_card I (M i) v).trans (hm i v)
  · intro e
    obtain ⟨f,rfl⟩ := I.edge.surjective e
    exact (seam_hits_map I.edge M f).trans (hb f)
  · intro i x
    obtain ⟨v,rfl⟩ := I.vertex.surjective x
    change ((C i).map I.edge.toEmbedding |>.filter fun e => Incident H e (I.vertex v)).card % 2 = 0
    rw [seam_map_card I (C i) v]
    exact hc i v
  · intro e
    obtain ⟨f,rfl⟩ := I.edge.surjective e
    change rule (hits (fun j => (front M j).map I.edge.toEmbedding) (I.edge f))
      (hits (fun j => (C j).map I.edge.toEmbedding) (I.edge f))
    rw [seam_hits_map, seam_hits_map]
    exact hr f

theorem alternating_seam_iso {G : CubicMultiGraph V E} {H : CubicMultiGraph V' E'}
    (I : SeamIso G H) : AlternatingSeamCover G ↔ AlternatingSeamCover H :=
  ⟨seam_iso_forward I, seam_iso_forward I.symm⟩

def sumSrc (G : CubicMultiGraph V E) (H : CubicMultiGraph V' E') : E ⊕ E' → V ⊕ V' :=
  Sum.map G.src H.src

def sumTgt (G : CubicMultiGraph V E) (H : CubicMultiGraph V' E') : E ⊕ E' → V ⊕ V' :=
  Sum.map G.tgt H.tgt

omit [DecidableEq E] [DecidableEq E'] in
theorem sum_filter_left (G : CubicMultiGraph V E) (H : CubicMultiGraph V' E')
    (A : Finset E) (B : Finset E') (x : V) :
    (A.disjSum B).filter (fun e => sumSrc G H e = Sum.inl x ∨ sumTgt G H e = Sum.inl x) =
      (A.filter fun e => Incident G e x).disjSum ∅ := by
  apply Finset.ext
  intro e
  rw [Finset.mem_filter]
  cases e <;> simp [sumSrc, sumTgt, Incident]; exact (Finset.mem_filter (p := fun f => Incident G f x)).symm

omit [DecidableEq E] [DecidableEq E'] in
theorem sum_filter_right (G : CubicMultiGraph V E) (H : CubicMultiGraph V' E')
    (A : Finset E) (B : Finset E') (x : V') :
    (A.disjSum B).filter (fun e => sumSrc G H e = Sum.inr x ∨ sumTgt G H e = Sum.inr x) =
      (∅ : Finset E).disjSum (B.filter fun e => Incident H e x) := by
  apply Finset.ext
  intro e
  rw [Finset.mem_filter]
  cases e <;> simp [sumSrc, sumTgt, Incident]; exact (Finset.mem_filter (p := fun f => Incident H f x)).symm

def seamSum (G : CubicMultiGraph V E) (H : CubicMultiGraph V' E') :
    CubicMultiGraph (V ⊕ V') (E ⊕ E') where
  src := sumSrc G H
  tgt := sumTgt G H
  loopless e := by
    cases e with
    | inl e => simpa [sumSrc, sumTgt] using G.loopless e
    | inr e => simpa [sumSrc, sumTgt] using H.loopless e
  degree x := by
    rw [← Finset.univ_disjSum_univ]
    cases x with
    | inl x =>
      rw [sum_filter_left, Finset.card_disjSum]
      simpa [Incident] using G.degree x
    | inr x =>
      rw [sum_filter_right, Finset.card_disjSum]
      simpa [Incident] using H.degree x

omit [DecidableEq E] [DecidableEq E'] in
theorem seamSum_card_left (G : CubicMultiGraph V E) (H : CubicMultiGraph V' E')
    (A : Finset (E ⊕ E')) (x : V) :
    (A.filter fun e => Incident (seamSum G H) e (Sum.inl x)).card =
      (A.toLeft.filter fun e => Incident G e x).card := by
  conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := A)]
  change ((A.toLeft.disjSum A.toRight).filter
    (fun e => sumSrc G H e = Sum.inl x ∨ sumTgt G H e = Sum.inl x)).card = _
  rw [sum_filter_left, Finset.card_disjSum]
  simp

omit [DecidableEq E] [DecidableEq E'] in
theorem seamSum_card_right (G : CubicMultiGraph V E) (H : CubicMultiGraph V' E')
    (A : Finset (E ⊕ E')) (x : V') :
    (A.filter fun e => Incident (seamSum G H) e (Sum.inr x)).card =
      (A.toRight.filter fun e => Incident H e x).card := by
  conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := A)]
  change ((A.toLeft.disjSum A.toRight).filter
    (fun e => sumSrc G H e = Sum.inr x ∨ sumTgt G H e = Sum.inr x)).card = _
  rw [sum_filter_right, Finset.card_disjSum]
  simp

omit [Fintype E] [Fintype E'] in
theorem seam_hits_left {n : ℕ} (A : Fin n → Finset (E ⊕ E')) (e : E) :
    hits (fun i => (A i).toLeft) e = hits A (Sum.inl e) := by simp [hits]
omit [Fintype E] [Fintype E'] in
theorem seam_hits_right {n : ℕ} (A : Fin n → Finset (E ⊕ E')) (e : E') :
    hits (fun i => (A i).toRight) e = hits A (Sum.inr e) := by simp [hits]

theorem alternating_seam_disjoint (G : CubicMultiGraph V E) (H : CubicMultiGraph V' E') :
    AlternatingSeamCover (seamSum G H) ↔ AlternatingSeamCover G ∧ AlternatingSeamCover H := by
  constructor
  · rintro ⟨M,C,⟨hm,hb⟩,hc,hr⟩
    constructor
    · refine ⟨fun i => (M i).toLeft,fun i => (C i).toLeft,⟨?_,?_⟩,?_,?_⟩
      · intro i x
        rw [← seamSum_card_left G H (M i) x]
        exact hm i (Sum.inl x)
      · intro e
        exact (seam_hits_left M e).trans (hb (Sum.inl e))
      · intro i x
        rw [← seamSum_card_left G H (C i) x]
        exact hc i (Sum.inl x)
      · intro e
        change rule (hits (fun i => (front M i).toLeft) e)
          (hits (fun i => (C i).toLeft) e)
        rw [seam_hits_left, seam_hits_left]
        exact hr (Sum.inl e)
    · refine ⟨fun i => (M i).toRight,fun i => (C i).toRight,⟨?_,?_⟩,?_,?_⟩
      · intro i x
        rw [← seamSum_card_right G H (M i) x]
        exact hm i (Sum.inr x)
      · intro e
        exact (seam_hits_right M e).trans (hb (Sum.inr e))
      · intro i x
        rw [← seamSum_card_right G H (C i) x]
        exact hc i (Sum.inr x)
      · intro e
        change rule (hits (fun i => (front M i).toRight) e)
          (hits (fun i => (C i).toRight) e)
        rw [seam_hits_right, seam_hits_right]
        exact hr (Sum.inr e)
  · rintro ⟨⟨M,C,⟨hm,hb⟩,hc,hr⟩,⟨N,D,⟨hn,hnb⟩,hd,hdr⟩⟩
    refine ⟨fun i => (M i).disjSum (N i),fun i => (C i).disjSum (D i),⟨?_,?_⟩,?_,?_⟩
    · intro i x
      cases x with
      | inl x =>
        rw [seamSum_card_left]
        simpa using hm i x
      | inr x =>
        rw [seamSum_card_right]
        simpa using hn i x
    · intro e
      cases e with
      | inl e =>
        simpa using hb e
      | inr e =>
        simpa using hnb e
    · intro i x
      cases x with
      | inl x =>
        rw [seamSum_card_left]
        simpa using hc i x
      | inr x =>
        rw [seamSum_card_right]
        simpa using hd i x
    · intro e
      cases e with
      | inl e =>
        change rule (hits (fun i => (front M i).disjSum (front N i)) (Sum.inl e))
          (hits (fun i => (C i).disjSum (D i)) (Sum.inl e))
        rw [← seam_hits_left, ← seam_hits_left]
        simpa only [Finset.toLeft_disjSum] using hr e
      | inr e =>
        change rule (hits (fun i => (front M i).disjSum (front N i)) (Sum.inr e))
          (hits (fun i => (C i).disjSum (D i)) (Sum.inr e))
        rw [← seam_hits_right, ← seam_hits_right]
        simpa only [Finset.toRight_disjSum] using hdr e
end Transport

section NonBipartiteCDC93

/-- Two disjoint tetrahedra. Their triangular double covers have different empty slots. -/
def cdcTwoK4Src : Fin 12 → Fin 8 := ![0,0,0,1,1,2,4,4,4,5,5,6]

def cdcTwoK4Tgt : Fin 12 → Fin 8 := ![1,2,3,2,3,3,5,6,7,6,7,7]

def cdcTwoK4Graph : CubicMultiGraph (Fin 8) (Fin 12) where
  src := cdcTwoK4Src
  tgt := cdcTwoK4Tgt
  loopless := by decide
  degree := by decide

def cdcTwoK4Matching : Fin 6 → Finset (Fin 12) :=
  ![{0,5,6,11},{1,4,7,10},{2,3,8,9},{0,5,6,11},{1,4,7,10},{2,3,8,9}]

theorem cdcTwoK4_bf : BFCover cdcTwoK4Graph cdcTwoK4Matching := by
  unfold BFCover IsPerfectMatching
  decide

theorem cdcTwoK4_bridgeless : Bridgeless cdcTwoK4Graph :=
  bfCover_bridgeless _ _ cdcTwoK4_bf

def cdcTwoK4Colors : Fin 5 → Finset (Fin 12) :=
  ![{3,4,5},{1,2,5,9,10,11},{0,2,4,7,8,11},{0,1,3,6,8,10},{6,7,9}]

theorem cdcTwoK4_degree_zero_two :
    ∀ i v, (cdcTwoK4Colors i |>.filter (fun e => Incident cdcTwoK4Graph e v)).card = 0 ∨
      (cdcTwoK4Colors i |>.filter (fun e => Incident cdcTwoK4Graph e v)).card = 2 := by
  decide

theorem cdcTwoK4_double_cover :
    ∀ e : Fin 12, (Finset.univ.filter fun i : Fin 5 => e ∈ cdcTwoK4Colors i).card = 2 := by
  decide

theorem cdcTwoK4_every_color_triangle :
    ∀ i : Fin 5, ∃ e f g : Fin 12,
      e ∈ cdcTwoK4Colors i ∧ f ∈ cdcTwoK4Colors i ∧ g ∈ cdcTwoK4Colors i ∧
      cdcTwoK4Graph.src e = cdcTwoK4Graph.src f ∧
      cdcTwoK4Graph.tgt e = cdcTwoK4Graph.src g ∧
      cdcTwoK4Graph.tgt f = cdcTwoK4Graph.tgt g := by
  intro i
  fin_cases i
  · exact ⟨3,4,5,by decide⟩
  · exact ⟨1,2,5,by decide⟩
  · exact ⟨0,2,4,by decide⟩
  · exact ⟨0,1,3,by decide⟩
  · exact ⟨6,7,9,by decide⟩

theorem cdcTwoK4_every_color_noTwoColor (i : Fin 5) :
    ¬ TwoColor cdcTwoK4Graph (cdcTwoK4Colors i) := by
  rintro ⟨b,hb⟩
  obtain ⟨e,f,g,he,hf,hg,hef,heg,hfg⟩ := cdcTwoK4_every_color_triangle i
  have hne : e ≠ f := by
    intro h
    subst f
    exact cdcTwoK4Graph.loopless g (heg.symm.trans hfg)
  have hne' : e ≠ g := by
    intro h
    subst g
    exact cdcTwoK4Graph.loopless e heg.symm
  have hne'' : f ≠ g := by
    intro h
    subst g
    exact cdcTwoK4Graph.loopless e (hef.trans heg.symm)
  have h1 := hb (cdcTwoK4Graph.src e) e f he hf (Or.inl rfl) (Or.inl hef.symm) hne
  have h2 := hb (cdcTwoK4Graph.tgt e) e g he hg (Or.inr rfl) (Or.inl heg.symm) hne'
  have h3 := hb (cdcTwoK4Graph.tgt f) f g hf hg (Or.inr rfl) (Or.inr hfg.symm) hne''
  cases hbe : b e <;> cases hbf : b f <;> cases hbg : b g <;> simp_all

theorem cdcTwoK4_cdc : CDC cdcTwoK4Graph cdcTwoK4Colors := by
  constructor
  · intro i v
    rcases cdcTwoK4_degree_zero_two i v with h|h <;> rw [h]
  · exact cdcTwoK4_double_cover

theorem cdcTwoK4_noTwoColor_reorder (σ : Fin 5 ≃ Fin 5) (i : Fin 5) :
    ¬ TwoColor cdcTwoK4Graph (cdcTwoK4Colors (σ i)) :=
  cdcTwoK4_every_color_noTwoColor _

theorem cdcTwoK4_counterexample :
    Bridgeless cdcTwoK4Graph ∧ CDC cdcTwoK4Graph cdcTwoK4Colors ∧
      ∀ i, ¬ TwoColor cdcTwoK4Graph (cdcTwoK4Colors i) :=
  ⟨cdcTwoK4_bridgeless, cdcTwoK4_cdc, cdcTwoK4_every_color_noTwoColor⟩

end NonBipartiteCDC93

section ClassOneSeam93

theorem complementMatching_even93 (G : CubicMultiGraph V E) (A : Finset E)
    (hA : IsPerfectMatching G A) : EvenSub G (Finset.univ \ A) := by
  intro v
  have hd : (Finset.univ.filter fun e => Incident G e v).card = 3 := G.degree v
  have h1 : (A.filter fun e => Incident G e v).card = 1 := hA v
  have he : ((Finset.univ.filter fun e => Incident G e v) \ (A.filter fun e => Incident G e v)) =
      ((Finset.univ \ A).filter fun e => Incident G e v) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv,hn⟩
      exact ⟨fun ha => hn ⟨ha,hv⟩,hv⟩
    · rintro ⟨ha,hv⟩
      exact ⟨hv,fun hn => ha hn.1⟩
  have hs : A.filter (fun e => Incident G e v) ⊆ Finset.univ.filter (fun e => Incident G e v) := by
    intro e h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  rw [← he, Finset.card_sdiff_of_subset hs, hd, h1]

theorem classOne_seam93 (G : CubicMultiGraph V E) (h : ClassOne G) :
    ∃ (M : Fin 6 → Finset E) (C : Fin 3 → Finset E),
      BFCover G M ∧ Extends G M C ∧ ∀ e, hits (front M) e = 1 ∧ hits C e = 2 := by
  classical
  obtain ⟨A,B,hA,hB,hd⟩ := h
  let D : Finset E := Finset.univ \ (A ∪ B)
  let M : Fin 6 → Finset E := ![A,B,D,A,B,D]
  let C : Fin 3 → Finset E := ![Finset.univ \ A,Finset.univ \ B,Finset.univ \ D]
  have hfront : front M = ![A,B,D] := by
    funext i
    fin_cases i <;> rfl
  have hcounts (e : E) : hits (front M) e = 1 ∧ hits C e = 2 := by
    unfold hits
    by_cases h1 : e ∈ A
    · have h2 : e ∉ B := fun hh => Finset.disjoint_left.mp hd h1 hh
      have h3 : e ∉ D := by simp [D,h1]
      have hm : (Finset.univ.filter fun i : Fin 3 => e ∈ front M i) = {0} := by
        ext i; fin_cases i <;> simp [hfront,h1,h2,h3]
      have hc : (Finset.univ.filter fun i : Fin 3 => e ∈ C i) = {1,2} := by
        ext i; fin_cases i <;> simp [C,h1,h2,h3]
      rw [hm,hc]; decide
    · by_cases h2 : e ∈ B
      · have h3 : e ∉ D := by simp [D,h2]
        have hm : (Finset.univ.filter fun i : Fin 3 => e ∈ front M i) = {1} := by
          ext i; fin_cases i <;> simp [hfront,h1,h2,h3]
        have hc : (Finset.univ.filter fun i : Fin 3 => e ∈ C i) = {0,2} := by
          ext i; fin_cases i <;> simp [C,h1,h2,h3]
        rw [hm,hc]; decide
      · have h3 : e ∈ D := by simp [D,h1,h2]
        have hm : (Finset.univ.filter fun i : Fin 3 => e ∈ front M i) = {2} := by
          ext i; fin_cases i <;> simp [hfront,h1,h2,h3]
        have hc : (Finset.univ.filter fun i : Fin 3 => e ∈ C i) = {0,1} := by
          ext i; fin_cases i <;> simp [C,h1,h2,h3]
        rw [hm,hc]; decide
  refine ⟨M,C,classOne_bfCover G _ _ hA hB hd,⟨?_,?_⟩,hcounts⟩
  · intro i
    fin_cases i
    · exact complementMatching_even93 G A hA
    · exact complementMatching_even93 G B hB
    · exact complementMatching_even93 G D (disjointMatching_complement G A B hA hB hd)
  · intro e
    exact Or.inr (Or.inr ⟨(hcounts e).1,Or.inr (hcounts e).2⟩)

theorem classOne_implies_asc93 (G : CubicMultiGraph V E) (h : ClassOne G) :
    AlternatingSeamCover G := by
  obtain ⟨M,C,hm,hc,_⟩ := classOne_seam93 G h
  exact ⟨M,C,hm,hc⟩

end ClassOneSeam93

section Lowerings93
open scoped BigOperators
open Finset

theorem star_hits93 {n : ℕ} (G : CubicMultiGraph V E)
    (A : Fin n → Finset E) (v : V) :
    (∑ e ∈ (univ.filter fun e => Incident G e v), hits A e) =
      ∑ i, (A i |>.filter fun e => Incident G e v).card := by
  classical
  let S := univ.filter fun e => Incident G e v
  change (∑ e ∈ S, hits A e) = _
  have h (i : Fin n) : S.filter (fun e => e ∈ A i) =
      (A i).filter (fun e => Incident G e v) := by
    ext e
    simp [S,and_comm]
  conv_lhs => simp only [hits,card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← card_filter,h i]

theorem local_completion93 (a b c x y z : ℕ)
    (ha : rule a x) (hb : rule b y) (hc : rule c z)
    (hs : a+b+c=3) (he : (x+y+z)%2=0) (hd : x+y+z≤4) :
    (if a=2 ∨ x=2 then 1 else 0) +
    (if b=2 ∨ y=2 then 1 else 0) +
    (if c=2 ∨ z=2 then 1 else 0) = 1 := by
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;>
    rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;>
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;> norm_num at *

theorem petersen_completion93 {n : ℕ} (M : Fin 6 → Finset (Fin 15))
    (C : Fin n → Finset (Fin 15)) (hM : BFCover petersenGraph M)
    (hr : ∀ e, rule (hits (front M) e) (hits C e))
    (hpar : ∀ v, (∑ i, ((C i).filter fun e => Incident petersenGraph e v).card)%2=0)
    (hcap : ∀ v, (∑ i, ((C i).filter fun e => Incident petersenGraph e v).card)≤4) :
    IsPerfectMatching petersenGraph
      (univ.filter fun e => hits (front M) e=2 ∨ hits C e=2) := by
  intro v
  let S := univ.filter fun e => Incident petersenGraph e v
  let Q := univ.filter fun e => hits (front M) e=2 ∨ hits C e=2
  obtain ⟨a,b,c,hab,hac,hbc,hS⟩ := Finset.card_eq_three.mp (petersenGraph.degree v)
  have hS' : S = {a,b,c} := hS
  have hfront : (∑ e ∈ S, hits (front M) e)=3 := by
    rw [star_hits93]
    have hh (i : Fin 3) : ((front M i).filter fun e => Incident petersenGraph e v).card=1 :=
      hM.1 _ v
    simp [hh]
  have hC : (∑ e ∈ S, hits C e)%2=0 := by rw [star_hits93]; exact hpar v
  have hD : (∑ e ∈ S, hits C e)≤4 := by rw [star_hits93]; exact hcap v
  rw [hS',petersenSumThree _ a b c hab hac hbc] at hfront hC hD
  have hq : (Q.filter fun e => Incident petersenGraph e v) =
      S.filter fun e => hits (front M) e=2 ∨ hits C e=2 := by
    ext e
    simp [Q,S,and_comm]
  change (Q.filter fun e => Incident petersenGraph e v).card=1
  rw [hq,Finset.card_eq_sum_ones,Finset.sum_filter,hS',
    petersenSumThree _ a b c hab hac hbc]
  exact local_completion93 _ _ _ _ _ _ (hr a) (hr b) (hr c) hfront hC hD

def pFrontCount93 (i j k : Fin 6) (e : Fin 15) : ℕ :=
  (if e∈petersenMatchings i then 1 else 0) +
  (if e∈petersenMatchings j then 1 else 0) +
  (if e∈petersenMatchings k then 1 else 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem petersen_completion_table93 :
    ∀ i j k l : Fin 6, ¬ (∀ e : Fin 15,
      pFrontCount93 i j k e ≤ 2 ∧
      (pFrontCount93 i j k e = 2 → e ∈ petersenMatchings l) ∧
      (pFrontCount93 i j k e = 0 → e ∉ petersenMatchings l)) := by
  decide +kernel

theorem petersen_no_completion93 (M : Fin 6 → Finset (Fin 15))
    (hM : BFCover petersenGraph M) (Q : Finset (Fin 15))
    (hq : IsPerfectMatching petersenGraph Q)
    (hh : ∀ e, hits (front M) e ≤ 2 ∧
        (hits (front M) e=2 → e∈Q) ∧ (hits (front M) e=0 → e∉Q)) : False := by
  obtain ⟨i,hi⟩ := petersenMatchingExhaustive (M 0) (hM.1 0)
  obtain ⟨j,hj⟩ := petersenMatchingExhaustive (M 1) (hM.1 1)
  obtain ⟨k,hk⟩ := petersenMatchingExhaustive (M 2) (hM.1 2)
  obtain ⟨l,hl⟩ := petersenMatchingExhaustive Q hq
  apply petersen_completion_table93 i j k l
  intro e
  have he : hits (front M) e = pFrontCount93 i j k e := by
    unfold hits pFrontCount93
    rw [card_filter]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (if e ∈ M 0 then 1 else 0) +
      ((if e ∈ M 1 then 1 else 0) + (if e ∈ M 2 then 1 else 0)) = _
    rw [hi,hj,hk,add_assoc]
  simpa only [he,hl] using hh e

theorem petersen_rule_cap_impossible93 {n : ℕ}
    (M : Fin 6 → Finset (Fin 15)) (C : Fin n → Finset (Fin 15))
    (hM : BFCover petersenGraph M)
    (hr : ∀ e, rule (hits (front M) e) (hits C e))
    (hpar : ∀ v, (∑ i, ((C i).filter fun e => Incident petersenGraph e v).card)%2=0)
    (hcap : ∀ v, (∑ i, ((C i).filter fun e => Incident petersenGraph e v).card)≤4) : False := by
  let Q := univ.filter fun e => hits (front M) e=2 ∨ hits C e=2
  apply petersen_no_completion93 M hM Q (petersen_completion93 M C hM hr hpar hcap)
  intro e
  rcases hr e with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb|hb⟩ <;>
    simp [Q,ha,hb]

theorem evenSub_degree_le_two93 (A : Finset (Fin 15))
    (hA : EvenSub petersenGraph A) (v : Fin 10) :
    ((A.filter fun e => Incident petersenGraph e v).card) ≤ 2 := by
  have hs : (A.filter fun e => Incident petersenGraph e v) ⊆
      (univ.filter fun e => Incident petersenGraph e v) := by
    intro e he
    simpa using (Finset.mem_filter.mp he).2
  have hb := Finset.card_le_card hs
  have hdeg : (univ.filter fun e => Incident petersenGraph e v).card = 3 := petersenGraph.degree v
  rw [hdeg] at hb
  have he := hA v
  omega

theorem petersen_two_rows_refuted93 :
    ¬ ∃ (M : Fin 6 → Finset (Fin 15)) (C : Fin 2 → Finset (Fin 15)),
      BFCover petersenGraph M ∧ (∀ i, EvenSub petersenGraph (C i)) ∧
      ∀ e, rule (hits (front M) e) (hits C e) := by
  rintro ⟨M,C,hM,hC,hr⟩
  apply petersen_rule_cap_impossible93 M C hM hr
  · intro v
    rw [Fin.sum_univ_two]
    have h0 := hC 0 v
    have h1 := hC 1 v
    omega
  · intro v
    rw [Fin.sum_univ_two]
    have h0 := evenSub_degree_le_two93 (C 0) (hC 0) v
    have h1 := evenSub_degree_le_two93 (C 1) (hC 1) v
    omega

theorem petersen_single_hits_refuted93 :
    ¬ ∃ (M : Fin 6 → Finset (Fin 15)) (C : Fin 3 → Finset (Fin 15)),
      BFCover petersenGraph M ∧ Extends petersenGraph M C ∧
      ∀ e, hits (front M) e=1 → hits C e=1 := by
  rintro ⟨M,C,hM,hC,hone⟩
  apply petersen_rule_cap_impossible93 M C hM hC.2
  · intro v
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
    change (((C 0).filter fun e => Incident petersenGraph e v).card +
      (((C 1).filter fun e => Incident petersenGraph e v).card +
      ((C 2).filter fun e => Incident petersenGraph e v).card)) % 2 = 0
    have h0 := hC.1 0 v
    have h1 := hC.1 1 v
    have h2 := hC.1 2 v
    omega
  · intro v
    rw [← star_hits93]
    have hbound (e : Fin 15) : hits C e ≤ 1 := by
      rcases hC.2 e with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
      · omega
      · omega
      · have := hone e ha
        omega
    calc
      _ ≤ ∑ _e ∈ (univ.filter fun e => Incident petersenGraph e v), (1:ℕ) :=
        Finset.sum_le_sum fun e _ => hbound e
      _ = 3 := by simpa using (show (univ.filter fun e => Incident petersenGraph e v).card = 3 from petersenGraph.degree v)
      _ ≤ 4 := by decide

end Lowerings93

section BadCover93
def maskOf93 {E : Type*} [DecidableEq E] (C : Fin 3 → Finset E) (e : E) : Fin 8 :=
  ⟨(if e ∈ C 0 then 1 else 0) + (if e ∈ C 1 then 2 else 0) +
    (if e ∈ C 2 then 4 else 0), by split_ifs <;> decide⟩

def bit93 (m : Fin 8) (i : Fin 3) : Bool := m.val.testBit i.val
def count93 (m : Fin 8) : ℕ := (Finset.univ.filter fun i : Fin 3 => bit93 m i).card
def xor93 (a b : Fin 8) : Fin 8 := ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by decide)⟩

theorem maskOf93_bit {E : Type*} [DecidableEq E] (C : Fin 3 → Finset E) (e : E) (i : Fin 3) :
    bit93 (maskOf93 C e) i = decide (e ∈ C i) := by
  fin_cases i
  · change bit93 (maskOf93 C e) 0 = decide (e ∈ C 0)
    by_cases h0 : e ∈ C 0 <;> by_cases h1 : e ∈ C 1 <;> by_cases h2 : e ∈ C 2 <;>
      simp [maskOf93,bit93,h0,h1,h2]
  · change bit93 (maskOf93 C e) 1 = decide (e ∈ C 1)
    by_cases h0 : e ∈ C 0 <;> by_cases h1 : e ∈ C 1 <;> by_cases h2 : e ∈ C 2 <;>
      simp [maskOf93,bit93,h0,h1,h2] <;> decide
  · change bit93 (maskOf93 C e) 2 = decide (e ∈ C 2)
    by_cases h0 : e ∈ C 0 <;> by_cases h1 : e ∈ C 1 <;> by_cases h2 : e ∈ C 2 <;>
      simp [maskOf93,bit93,h0,h1,h2] <;> decide

theorem maskOf93_count {E : Type*} [DecidableEq E] (C : Fin 3 → Finset E) (e : E) :
    count93 (maskOf93 C e) = hits C e := by
  unfold count93 hits
  simp_rw [maskOf93_bit]
  simp

theorem maskOf93_xor (a b c : Fin 8) :
    (∀ i : Fin 3, ((if bit93 a i then 1 else 0) + (if bit93 b i then 1 else 0) +
      (if bit93 c i then 1 else 0)) % 2 = 0) → c = xor93 a b := by
  revert a b c
  decide +kernel

theorem maskOf93_zero (a : Fin 8) : count93 a = 0 → a = 0 := by
  fin_cases a <;> decide

theorem rule_count93_zero (a : Fin 8) : rule 2 (count93 a) → a = 0 := by
  unfold rule
  intro h
  apply maskOf93_zero
  omega

def bad93Src : Fin 27 → Fin 18 := ![0,0,0,1,1,2,2,3,3,4,4,5,5,6,8,8,9,9,10,10,11,12,13,13,14,14,15]
def bad93Tgt : Fin 27 → Fin 18 := ![1,4,8,2,5,3,6,7,9,6,7,7,11,16,12,13,10,14,11,15,12,17,15,16,16,17,17]
def bad93Graph : CubicMultiGraph (Fin 18) (Fin 27) where
  src := bad93Src
  tgt := bad93Tgt
  loopless := by decide
  degree := by decide
def bad93Cover : Fin 6 → Finset (Fin 27) := ![{0,5,9,11,14,17,18,23,26},{0,5,9,11,15,16,20,24,26},{1,3,7,12,13,14,16,22,25},{1,3,7,12,13,15,17,19,21},{2,4,6,8,10,18,21,22,24},{2,4,6,8,10,19,20,23,25}]
theorem bad93BF : BFCover bad93Graph bad93Cover := by
  unfold BFCover IsPerfectMatching
  decide
theorem bad93Bridgeless : Bridgeless bad93Graph := bfCover_bridgeless _ _ bad93BF
def bad93Inc : Fin 18 → Fin 3 → Fin 27 := ![![0,1,2],![0,3,4],![3,5,6],![5,7,8],![1,9,10],![4,11,12],![6,9,13],![7,10,11],![2,14,15],![8,16,17],![16,18,19],![12,18,20],![14,20,21],![15,22,23],![17,24,25],![19,22,26],![13,23,24],![21,25,26]]
theorem bad93Inc_exact (v : Fin 18) :
    Finset.univ.filter (fun e => Incident bad93Graph e v) =
      {bad93Inc v 0,bad93Inc v 1,bad93Inc v 2} := by fin_cases v <;> decide
theorem bad93Inc_distinct : ∀ v : Fin 18,
    bad93Inc v 0 ≠ bad93Inc v 1 ∧ bad93Inc v 0 ≠ bad93Inc v 2 ∧ bad93Inc v 1 ≠ bad93Inc v 2 := by decide
def bad93Hits : Fin 27 → ℕ := ![2,1,0,1,0,2,0,1,0,2,0,2,1,1,2,1,2,1,1,0,1,0,1,1,1,1,2]
theorem bad93Hits_exact (e : Fin 27) : hits (front bad93Cover) e = bad93Hits e := by
  fin_cases e <;> decide
theorem bad93EvenBits (C : Fin 3 → Finset (Fin 27)) (h : ∀ i, EvenSub bad93Graph (C i))
    (v : Fin 18) (i : Fin 3) :
    ((if bit93 (maskOf93 C (bad93Inc v 0)) i then 1 else 0) +
      (if bit93 (maskOf93 C (bad93Inc v 1)) i then 1 else 0) +
      (if bit93 (maskOf93 C (bad93Inc v 2)) i then 1 else 0)) % 2 = 0 := by
  have hh := h i v
  have hset : (C i).filter (fun e => Incident bad93Graph e v) =
      ({bad93Inc v 0,bad93Inc v 1,bad93Inc v 2} : Finset (Fin 27)).filter (fun e => e ∈ C i) := by
    rw [← bad93Inc_exact]
    ext e
    simp [and_comm]
  rw [hset] at hh
  obtain ⟨h01,h02,h12⟩ := bad93Inc_distinct v
  simp only [maskOf93_bit]
  simp only [Finset.filter_insert, Finset.filter_singleton] at hh
  by_cases h0 : bad93Inc v 0 ∈ C i <;> by_cases h1 : bad93Inc v 1 ∈ C i <;>
    by_cases h2 : bad93Inc v 2 ∈ C i <;> simp_all
theorem xor93_rotate (a b c : Fin 8) : c = xor93 a b → b = xor93 a c ∧ a = xor93 b c := by
  revert a b c
  decide +kernel
theorem xor93_comm (a b : Fin 8) : xor93 a b = xor93 b a := by
  revert a b
  decide +kernel

theorem xor93_zero_left (a : Fin 8) : xor93 0 a = a := by fin_cases a <;> decide
theorem xor93_zero_right (a : Fin 8) : xor93 a 0 = a := by fin_cases a <;> decide

theorem bad93_noExtend : ¬ ∃ C, Extends bad93Graph bad93Cover C := by
  rintro ⟨C,hEven,hRule⟩
  let m := maskOf93 C
  have hR (e : Fin 27) : rule (bad93Hits e) (count93 (m e)) := by
    rw [← bad93Hits_exact, show m e = maskOf93 C e from rfl, maskOf93_count]
    exact hRule e
  have z0 : m 0 = 0 := rule_count93_zero _ (hR 0)
  have z5 : m 5 = 0 := rule_count93_zero _ (hR 5)
  have z9 : m 9 = 0 := rule_count93_zero _ (hR 9)
  have z11 : m 11 = 0 := rule_count93_zero _ (hR 11)
  have z14 : m 14 = 0 := rule_count93_zero _ (hR 14)
  have z16 : m 16 = 0 := rule_count93_zero _ (hR 16)
  have z26 : m 26 = 0 := rule_count93_zero _ (hR 26)
  have hv14 : m 25 = xor93 (m 17) (m 24) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 14)
  have s17 : m 17 = xor93 (m 24) (m 25) := (xor93_rotate _ _ _ hv14).2
  have hv9 : m 17 = xor93 (m 8) (m 16) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 9)
  have s8 : m 8 = xor93 (m 16) (m 17) := (xor93_rotate _ _ _ hv9).2
  have hv3 : m 8 = xor93 (m 5) (m 7) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 3)
  have s7 : m 7 = xor93 (m 5) (m 8) := (xor93_rotate _ _ _ hv3).1
  have hv7 : m 11 = xor93 (m 7) (m 10) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 7)
  have s10 : m 10 = xor93 (m 7) (m 11) := (xor93_rotate _ _ _ hv7).1
  have hv4 : m 10 = xor93 (m 1) (m 9) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 4)
  have s1 : m 1 = xor93 (m 9) (m 10) := (xor93_rotate _ _ _ hv4).2
  have hv0 : m 2 = xor93 (m 0) (m 1) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 0)
  have s2 : m 2 = xor93 (m 0) (m 1) := hv0
  have hv8 : m 15 = xor93 (m 2) (m 14) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 8)
  have s15 : m 15 = xor93 (m 2) (m 14) := hv8
  have hv13 : m 23 = xor93 (m 15) (m 22) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 13)
  have s22 : m 22 = xor93 (m 15) (m 23) := (xor93_rotate _ _ _ hv13).1
  have hv15 : m 26 = xor93 (m 19) (m 22) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 15)
  have s19 : m 19 = xor93 (m 22) (m 26) := (xor93_rotate _ _ _ hv15).2
  have hv10 : m 19 = xor93 (m 16) (m 18) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 10)
  have s18 : m 18 = xor93 (m 16) (m 19) := (xor93_rotate _ _ _ hv10).1
  have hv16 : m 24 = xor93 (m 13) (m 23) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 16)
  have s13 : m 13 = xor93 (m 23) (m 24) := (xor93_rotate _ _ _ hv16).2
  have hv6 : m 13 = xor93 (m 6) (m 9) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 6)
  have s6 : m 6 = xor93 (m 9) (m 13) := (xor93_rotate _ _ _ hv6).2
  have hv2 : m 6 = xor93 (m 3) (m 5) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 2)
  have s3 : m 3 = xor93 (m 5) (m 6) := (xor93_rotate _ _ _ hv2).2
  have hv1 : m 4 = xor93 (m 0) (m 3) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 1)
  have s4 : m 4 = xor93 (m 0) (m 3) := hv1
  have hv5 : m 12 = xor93 (m 4) (m 11) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 5)
  have s12 : m 12 = xor93 (m 4) (m 11) := hv5
  have hv11 : m 20 = xor93 (m 12) (m 18) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 11)
  have s20 : m 20 = xor93 (m 12) (m 18) := hv11
  have hv12 : m 21 = xor93 (m 14) (m 20) := maskOf93_xor _ _ _ (bad93EvenBits C hEven 12)
  have s21 : m 21 = xor93 (m 14) (m 20) := hv12
  have r2 : count93 (m 2) = 1 := by
    have h := hR 2
    change rule 0 (count93 (m 2)) at h
    unfold rule at h
    omega
  have r4 : count93 (m 4) = 1 := by
    have h := hR 4
    change rule 0 (count93 (m 4)) at h
    unfold rule at h
    omega
  have r19 : count93 (m 19) = 1 := by
    have h := hR 19
    change rule 0 (count93 (m 19)) at h
    unfold rule at h
    omega
  have r21 : count93 (m 21) = 1 := by
    have h := hR 21
    change rule 0 (count93 (m 21)) at h
    unfold rule at h
    omega
  have tab : ∀ a b c : Fin 8, count93 (xor93 b c) = 1 → count93 (xor93 a b) = 1 → count93 (xor93 (xor93 b c) a) = 1 → count93 (xor93 (xor93 a b) (xor93 (xor93 b c) a)) = 1 → False := by decide +kernel
  apply tab (m 23) (m 24) (m 25)
  · simpa only [z0,z5,z9,z11,z14,z16,z26,s17,s8,s7,s10,s1,s2,s15,s22,s19,s18,s13,s6,s3,s4,s12,s20,s21,xor93_zero_left,xor93_zero_right] using r2
  · simpa only [z0,z5,z9,z11,z14,z16,z26,s17,s8,s7,s10,s1,s2,s15,s22,s19,s18,s13,s6,s3,s4,s12,s20,s21,xor93_zero_left,xor93_zero_right] using r4
  · simpa only [z0,z5,z9,z11,z14,z16,z26,s17,s8,s7,s10,s1,s2,s15,s22,s19,s18,s13,s6,s3,s4,s12,s20,s21,xor93_zero_left,xor93_zero_right] using r19
  · simpa only [z0,z5,z9,z11,z14,z16,z26,s17,s8,s7,s10,s1,s2,s15,s22,s19,s18,s13,s6,s3,s4,s12,s20,s21,xor93_zero_left,xor93_zero_right] using r21
end BadCover93

section BadCopies93

def copyEdge93 (p : Fin 20) : Fin 27 ↪ (Fin 20 × Fin 27) :=
  ⟨fun e => (p,e), fun _ _ h => congrArg Prod.snd h⟩

theorem copyEdge93_mem (p q : Fin 20) (e : Fin 27) (S : Finset (Fin 27)) :
    (q,e) ∈ S.map (copyEdge93 p) ↔ q = p ∧ e ∈ S := by
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := Finset.mem_map.mp h
    change (p,a) = (q,e) at he
    obtain ⟨hp,he⟩ := Prod.mk.inj he
    exact ⟨hp.symm,he ▸ ha⟩
  · rintro ⟨rfl,he⟩
    exact Finset.mem_map.mpr ⟨e,he,rfl⟩

def copies93Src (e : Fin 20 × Fin 27) : Fin 20 × Fin 18 := (e.1,bad93Src e.2)
def copies93Tgt (e : Fin 20 × Fin 27) : Fin 20 × Fin 18 := (e.1,bad93Tgt e.2)

theorem copies93_inc_aux (v : Fin 20 × Fin 18) :
    (Finset.univ.filter fun e => copies93Src e = v ∨ copies93Tgt e = v) =
      (Finset.univ.filter fun e => Incident bad93Graph e v.2).map (copyEdge93 v.1) := by
  ext e
  rcases v with ⟨q,v⟩
  rcases e with ⟨p,e⟩
  rw [copyEdge93_mem]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change ((p,bad93Src e) = (q,v) ∨ (p,bad93Tgt e) = (q,v)) ↔
    p = q ∧ (bad93Src e = v ∨ bad93Tgt e = v)
  simp only [Prod.mk.injEq]
  tauto

def copies93Graph : CubicMultiGraph (Fin 20 × Fin 18) (Fin 20 × Fin 27) where
  src := copies93Src
  tgt := copies93Tgt
  loopless e h := bad93Graph.loopless e.2 (congrArg Prod.snd h)
  degree v := by
    rw [copies93_inc_aux,Finset.card_map]
    exact bad93Graph.degree v.2

theorem copies93_filter (A : Finset (Fin 20 × Fin 27)) (p : Fin 20) (v : Fin 18) :
    (A.filter fun e => Incident copies93Graph e (p,v)) =
      ((Finset.univ.filter fun e => (p,e) ∈ A).filter fun e => Incident bad93Graph e v).map
        (copyEdge93 p) := by
  ext e
  rcases e with ⟨q,e⟩
  rw [copyEdge93_mem]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change (q,e) ∈ A ∧ ((q,bad93Src e) = (p,v) ∨ (q,bad93Tgt e) = (p,v)) ↔
    q = p ∧ ((p,e) ∈ A ∧ (bad93Src e = v ∨ bad93Tgt e = v))
  simp only [Prod.mk.injEq]
  by_cases h : q = p
  · subst q
    simp
  · simp [h]

def copyPerm93 : Fin 20 → Fin 6 → Fin 6 := ![![0,1,2,3,4,5],![0,1,3,2,4,5],![0,1,3,4,2,5],![0,1,3,4,5,2],![0,3,1,2,4,5],![0,3,1,4,2,5],![0,3,1,4,5,2],![0,3,4,1,2,5],![0,3,4,1,5,2],![0,3,4,5,1,2],![3,0,1,2,4,5],![3,0,1,4,2,5],![3,0,1,4,5,2],![3,0,4,1,2,5],![3,0,4,1,5,2],![3,0,4,5,1,2],![3,4,0,1,2,5],![3,4,0,1,5,2],![3,4,0,5,1,2],![3,4,5,0,1,2]]
theorem copyPerm93_bijective (p : Fin 20) : Function.Bijective (copyPerm93 p) := by
  fin_cases p <;> constructor <;> decide

def copies93Cover (i : Fin 6) : Finset (Fin 20 × Fin 27) :=
  Finset.univ.filter fun e => e.2 ∈ bad93Cover (copyPerm93 e.1 i)

theorem copies93Cover_mem (i : Fin 6) (p : Fin 20) (e : Fin 27) :
    (p,e) ∈ copies93Cover i ↔ e ∈ bad93Cover (copyPerm93 p i) := by
  simp [copies93Cover]

theorem copies93BF : BFCover copies93Graph copies93Cover := by
  constructor
  · intro i v
    rw [copies93_filter,Finset.card_map]
    have he : (Finset.univ.filter fun e => (v.1,e) ∈ copies93Cover i) =
        bad93Cover (copyPerm93 v.1 i) := by ext e; simp [copies93Cover_mem]
    rw [he]
    exact bad93BF.1 _ v.2
  · rintro ⟨p,e⟩
    let P := Equiv.ofBijective (copyPerm93 p) (copyPerm93_bijective p)
    rw [← Finset.card_map P.toEmbedding]
    have he : (Finset.univ.filter fun i => (p,e) ∈ copies93Cover i).map P.toEmbedding =
        Finset.univ.filter fun i => e ∈ bad93Cover i := by
      ext j
      obtain ⟨i,rfl⟩ := P.surjective j
      simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply,Finset.mem_filter,Finset.mem_univ,true_and,copies93Cover_mem]
      rfl
    rw [he]
    exact bad93BF.2 e

theorem copies93Bridgeless : Bridgeless copies93Graph := bfCover_bridgeless _ _ copies93BF

set_option synthInstance.maxSize 2048 in
theorem copyPerm93_select : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → ∃ p : Fin 20,
    (copyPerm93 p a = 0 ∧ copyPerm93 p b = 1 ∧ copyPerm93 p c = 2) ∨
    (copyPerm93 p a = 0 ∧ copyPerm93 p b = 2 ∧ copyPerm93 p c = 1) ∨
    (copyPerm93 p a = 1 ∧ copyPerm93 p b = 0 ∧ copyPerm93 p c = 2) ∨
    (copyPerm93 p a = 1 ∧ copyPerm93 p b = 2 ∧ copyPerm93 p c = 0) ∨
    (copyPerm93 p a = 2 ∧ copyPerm93 p b = 0 ∧ copyPerm93 p c = 1) ∨
    (copyPerm93 p a = 2 ∧ copyPerm93 p b = 1 ∧ copyPerm93 p c = 0) := by decide +kernel

theorem hitThree93 {E : Type*} [DecidableEq E] (C : Fin 3 → Finset E) (e : E) :
    hits C e = (if e ∈ C 0 then 1 else 0) + (if e ∈ C 1 then 1 else 0) +
      (if e ∈ C 2 then 1 else 0) := by
  rw [hits,Finset.card_filter, Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  simp only [add_zero,add_assoc]
  rfl

theorem copies93_noExtend (pi : Equiv.Perm (Fin 6)) :
    ¬ ∃ C, Extends copies93Graph (copies93Cover ∘ pi) C := by
  rintro ⟨C,hEven,hRule⟩
  obtain ⟨p,hp⟩ := copyPerm93_select (pi 0) (pi 1) (pi 2)
    (fun h => (by decide : (0 : Fin 6) ≠ 1) (pi.injective h))
    (fun h => (by decide : (0 : Fin 6) ≠ 2) (pi.injective h))
    (fun h => (by decide : (1 : Fin 6) ≠ 2) (pi.injective h))
  let C' : Fin 3 → Finset (Fin 27) := fun i => Finset.univ.filter fun e => (p,e) ∈ C i
  apply bad93_noExtend
  refine ⟨C',?_,?_⟩
  · intro i v
    have h := hEven i (p,v)
    rw [copies93_filter,Finset.card_map] at h
    exact h
  · intro e
    have h := hRule (p,e)
    have hC : hits C (p,e) = hits C' e := by
      unfold hits C'
      simp
    rw [hC] at h
    have hM : hits (front (copies93Cover ∘ pi)) (p,e) =
        hits (front bad93Cover) e := by
      rw [hitThree93,hitThree93]
      simp only [front,Function.comp_apply,copies93Cover_mem]
      change ((if e ∈ bad93Cover (copyPerm93 p (pi 0)) then 1 else 0) +
              (if e ∈ bad93Cover (copyPerm93 p (pi 1)) then 1 else 0) +
              (if e ∈ bad93Cover (copyPerm93 p (pi 2)) then 1 else 0)) =
        ((if e ∈ bad93Cover 0 then 1 else 0) + (if e ∈ bad93Cover 1 then 1 else 0) +
          (if e ∈ bad93Cover 2 then 1 else 0))
      rcases hp with hp|hp|hp|hp|hp|hp <;>
        obtain ⟨ha,hb,hc⟩ := hp <;> rw [ha,hb,hc] <;> ac_rfl
    rwa [hM] at h

end BadCopies93
section Residual93
/-- Deletion reachability for every surviving edge of the graph with D2 removed. -/
theorem bad93_residual_bridgeless (e : Fin 27) (he : hits (front bad93Cover) e ≠ 2) :
    Relation.ReflTransGen
      (fun v w : Fin 18 => ∃ j : Fin 27, j ≠ e ∧ hits (front bad93Cover) j ≠ 2 ∧
        ((bad93Graph.src j = v ∧ bad93Graph.tgt j = w) ∨
        (bad93Graph.tgt j = v ∧ bad93Graph.src j = w)))
      (bad93Graph.src e) (bad93Graph.tgt e) := by
  fin_cases e
  · exact (he (by decide)).elim
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(2 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(15 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(24 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(17 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(8 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(7 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(10 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(1 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(10 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(7 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(8 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(17 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(24 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(15 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(4 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(12 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(18 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(19 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(22 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(13 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(6 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(3 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(6 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(13 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(22 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(19 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(18 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(12 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩)
  · exact (he (by decide)).elim
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(3 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(4 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(12 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(18 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(19 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(22 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(13 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(8 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(17 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(24 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(15 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(2 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(1 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(10 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(7 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(10 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(1 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(2 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(15 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(24 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(17 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩)
  · exact (he (by decide)).elim
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(1 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(2 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(15 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(24 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(17 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(8 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(7 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩)
  · exact (he (by decide)).elim
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(4 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(3 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(6 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(13 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(22 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(19 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(18 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(6 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(3 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(4 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(12 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(18 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(19 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(22 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩)
  · exact (he (by decide)).elim
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(2 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(1 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(10 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(7 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(8 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(17 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(24 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩)
  · exact (he (by decide)).elim
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(8 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(7 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(10 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(1 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(2 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(15 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(24 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(19 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(22 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(24 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(25 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(21 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(20 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(18 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(20 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(21 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(25 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(24 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(22 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(18 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(19 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(22 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(24 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(25 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(21 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(20 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(18 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(19 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(22 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(24 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(25 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(23 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(24 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(25 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(21 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(20 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(18 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(19 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(22 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(19 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(18 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(20 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(21 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(25 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(24 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(25 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(21 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(20 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(18 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(19 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(22 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩)
  · exact (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.refl) ⟨(24 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(23 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(22 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(19 : Fin 27), by decide, by decide, Or.inr ⟨rfl,rfl⟩⟩) ⟨(18 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(20 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩) ⟨(21 : Fin 27), by decide, by decide, Or.inl ⟨rfl,rfl⟩⟩)
  · exact (he (by decide)).elim
end Residual93
section PositiveCopies93
def good93Cover : Fin 6 → Finset (Fin 27) := ![{0,5,9,11,15,16,20,24,26},{0,6,8,10,12,14,19,23,25},{1,4,6,7,15,16,20,24,26},{1,3,8,11,13,14,18,22,25},{2,3,7,9,12,17,19,21,23},{2,4,5,10,13,17,18,21,22}]
def good93Cycles : Fin 3 → Finset (Fin 27) := ![{1,2,7,8,10,14,17,21,25},{3,4,5,7,11},{9,10,11,12,13,18,19,22,23}]
theorem good93BF : BFCover bad93Graph good93Cover := by
  unfold BFCover IsPerfectMatching
  decide
theorem good93Extends : Extends bad93Graph good93Cover good93Cycles := by
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;> decide
  · intro e
    fin_cases e <;> unfold rule <;> decide

def copyLift93 (A : Finset (Fin 27)) : Finset (Fin 20 × Fin 27) :=
  Finset.univ.filter fun e => e.2 ∈ A

theorem copyLift93_mem (A : Finset (Fin 27)) (e : Fin 20 × Fin 27) :
    e ∈ copyLift93 A ↔ e.2 ∈ A := by simp [copyLift93]

theorem copyLift93_filter_card (A : Finset (Fin 27)) (p : Fin 20) (v : Fin 18) :
    ((copyLift93 A).filter fun e => Incident copies93Graph e (p,v)).card =
      (A.filter fun e => Incident bad93Graph e v).card := by
  rw [copies93_filter,Finset.card_map]
  have he : (Finset.univ.filter fun e => (p,e) ∈ copyLift93 A) = A := by ext e; simp [copyLift93_mem]
  rw [he]

theorem copyLift93_hits {n : ℕ} (A : Fin n → Finset (Fin 27)) (e : Fin 20 × Fin 27) :
    hits (copyLift93 ∘ A) e = hits A e.2 := by
  unfold hits
  simp only [Function.comp_apply,copyLift93_mem]

theorem copies93_hasASC : AlternatingSeamCover copies93Graph := by
  refine ⟨copyLift93 ∘ good93Cover,copyLift93 ∘ good93Cycles,?_,?_⟩
  · constructor
    · rintro i ⟨p,v⟩
      rw [Function.comp_apply,copyLift93_filter_card]
      exact good93BF.1 i v
    · intro e
      exact (copyLift93_hits good93Cover e).trans (good93BF.2 e.2)
  · constructor
    · rintro i ⟨p,v⟩
      change ((copyLift93 (good93Cycles i)).filter fun e => Incident copies93Graph e (p,v)).card % 2 = 0
      rw [copyLift93_filter_card]
      exact good93Extends.1 i v
    · intro e
      have h := good93Extends.2 e.2
      change rule (hits (copyLift93 ∘ front good93Cover) e) (hits (copyLift93 ∘ good93Cycles) e)
      rwa [copyLift93_hits,copyLift93_hits]

end PositiveCopies93

open NextRiemannChallenge.CampaignXXVIIIPhaseThree
open scoped BigOperators

section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def petersenSeamCycles : Fin 3 → Finset (Fin 15) :=
  ![{1,2,7,8,11},{3,4,5,8,12},{5,6,7,9,14}]

theorem petersenSeam_extends : Extends petersenGraph petersenMatchings petersenSeamCycles := by
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;> decide
  · intro e
    unfold rule
    fin_cases e <;> decide

theorem petersenAlternatingSeam : AlternatingSeamCover petersenGraph :=
  ⟨petersenMatchings,petersenSeamCycles,petersenBF,petersenSeam_extends⟩

def g52SeamMatchings (i : Fin 6) : Finset (WChainE 0) :=
  wChainMatchings 0 ((![0,1,4,2,3,5] : Fin 6 → Fin 6) i)

def g52SeamCycles (i : Fin 3) : Finset (WChainE 0) :=
  Finset.univ.filter fun e => wChainBase e ∈
    (( ![{1,2,3,4,6,7,8,10,12,13,15,23,24,25,28,30,32,35,53,56,57,59,60,61,62,63,68,69,71,73,74,75,77},
      {20,21,22,23,26,30,31,33,39,40,41,44,49,50,51,54,57,58,59,60,64,65,67,72,74},
      {16,17,18,21,25,27,36,37,38,39,40,42,45,46,47,50,55,62,65,66,69,76,77}]
      : Fin 3 → Finset (Fin 78)) i)

theorem g52SeamBF : BFCover (g52Chain 0) g52SeamMatchings := by
  constructor
  · intro i
    exact (wChainCrossBF 0).1 _
  · intro e
    fin_cases e <;> decide

theorem g52Seam_extends : Extends (g52Chain 0) g52SeamMatchings g52SeamCycles := by
  constructor
  · intro i v
    fin_cases i <;> fin_cases v <;> decide
  · intro e
    unfold rule
    fin_cases e <;> decide

theorem g52AlternatingSeam : AlternatingSeamCover (g52Chain 0) :=
  ⟨g52SeamMatchings,g52SeamCycles,g52SeamBF,g52Seam_extends⟩

theorem g52Seam_notPetersenColorable : ¬ PetersenColorable (g52Chain 0) :=
  g52Chain_notPetersenColorable 0

theorem g52AlternatingSeam_nonPetersen :
    AlternatingSeamCover (g52Chain 0) ∧ ¬ PetersenColorable (g52Chain 0) :=
  ⟨g52AlternatingSeam,g52Chain_notPetersenColorable 0⟩

end
section Avoidance
open NextRiemannChallenge.CampaignXXVIIIPhaseThree Finset

def ExactC3Avoid (G : CubicMultiGraph V E) : Prop :=
  ∃ M C, BFCover G M ∧ Extends G M C ∧ ∀ i, Disjoint (front M i) (C i)

def pullRow (p : E → Fin 15) (A : Finset (Fin 15)) : Finset E :=
  univ.filter fun e => p e ∈ A

omit [DecidableEq E] in
theorem pull_count (G : CubicMultiGraph V E) (p : E → Fin 15)
    (v : V) (u : Fin 10) (h : (st93 G v).image p = st93 petersenGraph u)
    (A : Finset (Fin 15)) :
    ((pullRow p A).filter fun e => Incident G e v).card =
      (A.filter fun i => Incident petersenGraph i u).card := by
  have inj := card_image_iff.mp (show ((st93 G v).image p).card = (st93 G v).card by
    rw [h,star_three,star_three])
  have H : ((pullRow p A).filter fun e => Incident G e v) =
      (st93 G v).filter fun e => p e ∈ A := by ext; simp [pullRow,st93,and_comm]
  rw [H, ← card_image_of_injOn (f := p) (inj.mono (filter_subset _ _)), ← filter_image (p := fun i => i ∈ A), h]
  congr 1
  ext
  simp [st93,and_comm]

theorem avoid_of_petersen (G : CubicMultiGraph V E) (h : PetersenColorable G) :
    ExactC3Avoid G := by
  obtain ⟨p,hp⟩ := h
  refine ⟨fun i => pullRow p (petersenMatchings i),fun i => pullRow p (petersenSeamCycles i),
    ⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i v
    obtain ⟨u,hu⟩ := hp v
    rw [pull_count G p v u hu]
    exact petersenBF.1 i u
  · intro e
    simpa [pullRow] using petersenBF.2 (p e)
  · intro i v
    obtain ⟨u,hu⟩ := hp v
    rw [pull_count G p v u hu]
    exact petersenSeam_extends.1 i u
  · intro e
    simpa [hit3,flag93,front,pullRow] using! petersenSeam_extends.2 (p e)
  · have hd : ∀ i, Disjoint (front petersenMatchings i) (petersenSeamCycles i) := by
      intro i
      fin_cases i <;> decide
    intro i
    apply disjoint_left.mpr
    intro e he hf
    exact disjoint_left.mp (hd i) (mem_filter.mp he).2 (mem_filter.mp hf).2

def firstCode : Fin 15 → Fin 8 := ![3,4,0,4,0,1,2,2,4,1,5,2,1,6,0]
def otherCode : Fin 15 → Fin 8 := ![0,1,1,2,2,6,4,5,3,4,0,1,2,0,4]

set_option maxHeartbeats 6000000 in
theorem decode_pair (a b : Fin 8) (hr : rule (count93 a) (count93 b))
    (hd : ∀ i, bit93 a i = true → bit93 b i = false) :
    ∃ j, firstCode j = a ∧ otherCode j = b := by
  unfold rule at hr
  revert hr hd
  decide +revert +kernel

def bitNat (a : Fin 8) (i : Fin 3) : ℕ := if bit93 a i then 1 else 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem decode_star (a b c : Fin 15)
    (p : ∀ i, bitNat (firstCode a) i + bitNat (firstCode b) i + bitNat (firstCode c) i = 1)
    (q : ∀ i, (bitNat (otherCode a) i + bitNat (otherCode b) i + bitNat (otherCode c) i) % 2 = 0) :
    ∃ v : Fin 10, ({a,b,c} : Finset (Fin 15)) = st93 petersenGraph v := by
  revert p q
  decide +revert +kernel

theorem petersen_of_avoid (G : CubicMultiGraph V E) (h : ExactC3Avoid G) :
    PetersenColorable G := by
  obtain ⟨M,C,hm,hc,hd⟩ := h
  have codes : ∀ e : E, ∃ j, firstCode j = maskOf93 (front M) e ∧ otherCode j = maskOf93 C e := by
    intro e
    apply decode_pair
    · rw [maskOf93_count,maskOf93_count]
      exact hc.2 e
    · intro i
      simp only [maskOf93_bit,decide_eq_true_eq,decide_eq_false_iff_not]
      exact fun he => disjoint_left.mp (hd i) he
  choose p hp hq using codes
  refine ⟨p,fun v => ?_⟩
  obtain ⟨a,b,c,ab,ac,bc,hs⟩ := card_eq_three.mp (star_three G v)
  have sum3 (A : Finset E) :
      flag93 A a + flag93 A b + flag93 A c = (A.filter fun e => Incident G e v).card := by
    rw [← flag_sum,hs]
    simp [ab,ac,bc,add_assoc]
  change ∃ w, (st93 G v).image p = st93 petersenGraph w
  rw [hs,image_insert,image_insert,image_singleton]
  apply decode_star
  · intro i
    simp only [bitNat,hp,maskOf93_bit,decide_eq_true_eq]
    exact (sum3 (front M i)).trans (hm.1 _ v)
  · intro i
    simp only [bitNat,hq,maskOf93_bit,decide_eq_true_eq]
    change (flag93 (C i) a + flag93 (C i) b + flag93 (C i) c) % 2 = 0
    rw [sum3]
    exact hc.1 i v

theorem avoid_iff_petersen (G : CubicMultiGraph V E) : ExactC3Avoid G ↔ PetersenColorable G :=
  ⟨petersen_of_avoid G,avoid_of_petersen G⟩

theorem avoidance_strict : AlternatingSeamCover (g52Chain 0) ∧ ¬ ExactC3Avoid (g52Chain 0) :=
  ⟨g52AlternatingSeam,fun h => g52Seam_notPetersenColorable (petersen_of_avoid _ h)⟩

end Avoidance
section Consequences
open Finset

theorem classOne_empty_tail (G : CubicMultiGraph V E) (h : ClassOne G) :
    ∃ M C, BFCover G M ∧ Extends G M C ∧ seam M = ∅ ∧ lastRow M C = ∅ := by
  obtain ⟨M,C,hm,hc,hitsMC⟩ := classOne_seam93 G h
  have hs : seam M = ∅ := by
    ext e
    simp [seam,(hitsMC e).1]
  refine ⟨M,C,hm,hc,hs,?_⟩
  ext e
  simp [lastRow,(hitsMC e).2,hs,flag93]

theorem cdc_unpairable93 (π : Equiv.Perm (Fin 5)) :
    ¬ ∃ M C, BFCover cdcTwoK4Graph M ∧ Extends cdcTwoK4Graph M C ∧
      completeRows M C = cdcTwoK4Colors ∘ π := by
  rintro ⟨M,C,hm,_,eq⟩
  have h : seam M = cdcTwoK4Colors (π 3) := congrFun eq 3
  exact cdcTwoK4_every_color_noTwoColor _ (h ▸ seam_alternates _ hm : TwoColor cdcTwoK4Graph (cdcTwoK4Colors (π 3)))

/-- Even the projected four-flow exists on the obstructed fixed slice. -/
def badResidual93 : Fin 27 → ZMod 2 × ZMod 2 :=
  ![(0,0),(1,0),(1,0),(1,0),(1,0),(0,0),(1,0),(1,0),(1,0),
    (0,0),(1,0),(0,0),(1,0),(1,0),(0,0),(1,0),(0,0),(1,0),
    (0,1),(0,1),(1,1),(1,1),(0,1),(1,1),(0,1),(1,1),(0,0)]

theorem residual_insufficient93 :
    ResidualFourFlow bad93Graph bad93Cover badResidual93 ∧
      ¬ ∃ C, Extends bad93Graph bad93Cover C := by
  refine ⟨⟨?_,?_⟩,bad93_noExtend⟩
  · intro v
    fin_cases v <;> decide
  · intro e
    fin_cases e <;> decide

end Consequences
section Split
open Finset

/-- The independent scalar condition: an even row forced on D0 and forbidden on D2. -/
def ParityFill (G : CubicMultiGraph V E) (M : Fin 6 → Finset E) : Prop :=
  ∃ t : E → ZMod 2, (∀ v, ∑ e ∈ st93 G v, t e = 0) ∧
    ∀ e, (hits (front M) e = 0 → t e = 1) ∧ (hits (front M) e = 2 → t e = 0)

theorem parity_fill_of_extension {G : CubicMultiGraph V E} {M : Fin 6 → Finset E}
    {C : Fin 3 → Finset E} (q : Extends G M C) : ParityFill G M := by
  refine ⟨fun e => ↑(hits C e),?_,?_⟩
  · intro v
    simp [hit3,sum_add_distrib,parity_zero (q.1 0) v,parity_zero (q.1 1) v,parity_zero (q.1 2) v]
  · intro e
    rcases q.2 e with h|h|h <;> simp [h.1,h.2]

def bitRow (f : E → ZMod 2) := univ.filter fun e => f e ≠ 0

theorem even_bitRow {G : CubicMultiGraph V E} (f : E → ZMod 2)
    (hf : ∀ v, ∑ e ∈ st93 G v, f e = 0) : EvenSub G (bitRow f) := by
  intro v
  have eq (e : E) : (flag93 (bitRow f) e : ZMod 2) = f e := by
    simp only [flag93,bitRow,mem_filter,mem_univ,true_and]
    exact (show ∀ x : ZMod 2, ((if x ≠ 0 then 1 else 0 : ℕ) : ZMod 2) = x by decide) (f e)
  rw [← flag_sum]
  apply Nat.mod_eq_zero_of_dvd
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sum]
  simp_rw [eq]
  exact hf v

def liftCount (x y t : ZMod 2) : ℕ :=
  (if t+y ≠ 0 then 1 else 0) + (if t+x+y ≠ 0 then 1 else 0) + (if t+x ≠ 0 then 1 else 0)

theorem liftCount_rule (x y t : ZMod 2) (a : ℕ) (ha : a ≤ 2)
    (hz : ((x,y) : ZMod 2 × ZMod 2) = 0 ↔ a = 2)
    (ht : (a = 0 → t = 1) ∧ (a = 2 → t = 0)) : rule a (liftCount x y t) := by
  unfold rule
  have h : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases h with rfl|rfl|rfl <;> revert hz ht <;> decide +revert

/-- A change of basis over F₂ separates the four-flow and the parity obstruction.
    They must be solved on the same designated triple but need no mutual alignment. -/
theorem extension_iff_flow_and_fill {G : CubicMultiGraph V E} {M : Fin 6 → Finset E}
    (h : BFCover G M) :
    (∃ C, Extends G M C) ↔ (∃ f, ResidualFourFlow G M f) ∧ ParityFill G M := by
  constructor
  · rintro ⟨C,q⟩
    exact ⟨⟨_,residual_four_flow q⟩,parity_fill_of_extension q⟩
  rintro ⟨⟨f,hf,hz⟩,t,ht,hb⟩
  have hx (v : V) : ∑ e ∈ st93 G v, (f e).1 = 0 :=
    by simpa only [map_sum,AddMonoidHom.coe_fst,Prod.fst_zero] using
         congrArg (AddMonoidHom.fst (ZMod 2) (ZMod 2)) (hf v)
  have hy (v : V) : ∑ e ∈ st93 G v, (f e).2 = 0 :=
    by simpa only [map_sum,AddMonoidHom.coe_snd,Prod.snd_zero] using
         congrArg (AddMonoidHom.snd (ZMod 2) (ZMod 2)) (hf v)
  let C : Fin 3 → Finset E := ![bitRow (fun e => t e + (f e).2),
    bitRow (fun e => t e + (f e).1 + (f e).2),bitRow (fun e => t e + (f e).1)]
  refine ⟨C,?_,?_⟩
  · intro i
    fin_cases i <;> simp only [C] <;> apply even_bitRow <;> intro v <;> simp [sum_add_distrib,ht,hx,hy]
  · intro e
    rw [hit3 C]
    simpa [C,flag93,bitRow,liftCount] using!
      liftCount_rule (f e).1 (f e).2 (t e) _ (front_bound G h e) (hz e) (hb e)

theorem bad93_no_parity_fill : ¬ ParityFill bad93Graph bad93Cover :=
  fun h => bad93_noExtend ((extension_iff_flow_and_fill bad93BF).mpr
    ⟨⟨_,residual_insufficient93.1⟩,h⟩)
end Split

section Automatic
open Finset

/-- The other three matchings already supply the residual flow, without any seam extension. -/
def back93 (M : Fin 6 → Finset E) : Fin 3 → Finset E := ![M 3,M 4,M 5]

theorem automatic_four_flow {G : CubicMultiGraph V E} {M : Fin 6 → Finset E}
    (h : BFCover G M) : ResidualFourFlow G M (parityPair (back93 M)) := by
  have one (i : Fin 6) (v : V) : ∑ e ∈ st93 G v, (flag93 (M i) e : ZMod 2) = 1 := by
    rw [← Nat.cast_sum,flag_sum,h.1 i v,Nat.cast_one]
  constructor
  · intro v
    apply Prod.ext
    · change (AddMonoidHom.fst (ZMod 2) (ZMod 2)) (∑ e ∈ st93 G v, parityPair (back93 M) e) = 0
      rw [map_sum]
      simp [parityPair,back93,sum_add_distrib,one]; decide
    · change (AddMonoidHom.snd (ZMod 2) (ZMod 2)) (∑ e ∈ st93 G v, parityPair (back93 M) e) = 0
      rw [map_sum]
      simp [parityPair,back93,sum_add_distrib,one]; decide
  · intro e
    have ht : hits (front M) e + hits (back93 M) e = 2 := by
      have he := h.2 e
      rw [card_filter] at he
      rw [hit3,hit3]
      simpa [-sum_boole,Fin.sum_univ_succ,add_assoc,flag93,front,back93,Fin.castLE] using! he
    rw [hit3 (back93 M)] at ht
    have small (A : Finset E) : flag93 A e ≤ 1 := by unfold flag93; split <;> decide
    unfold parityPair
    rw [Prod.mk_eq_zero,ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]
    have := small (back93 M 0)
    have := small (back93 M 1)
    have := small (back93 M 2)
    omega

theorem extension_iff_parity_fill {G : CubicMultiGraph V E} {M : Fin 6 → Finset E}
    (h : BFCover G M) : (∃ C, Extends G M C) ↔ ParityFill G M := by
  rw [extension_iff_flow_and_fill h]
  exact and_iff_right ⟨_,automatic_four_flow h⟩

theorem alternating_seam_iff_parity (G : CubicMultiGraph V E) :
    AlternatingSeamCover G ↔ ∃ M, BFCover G M ∧ ParityFill G M := by
  constructor
  · rintro ⟨M,C,h,q⟩
    exact ⟨M,h,parity_fill_of_extension q⟩
  · rintro ⟨M,h,t⟩
    obtain ⟨C,q⟩ := (extension_iff_parity_fill h).mpr t
    exact ⟨M,C,h,q⟩

end Automatic
end NextRiemannChallenge.CampaignXXXII
