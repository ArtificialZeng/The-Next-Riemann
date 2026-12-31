module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.CampaignXXXIIPhaseTwo
public import Mathlib.GroupTheory.Perm.Fin
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.CampaignXXXIIPhaseThree
open NextRiemannChallenge.CampaignXXVIII NextRiemannChallenge.CampaignXXVIIIPhaseTwo
open NextRiemannChallenge.CampaignXXVIIIPhaseThree NextRiemannChallenge.CampaignXXXII
open NextRiemannChallenge.CampaignXXXIIPhaseTwo
universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

section WordAlgebra95

abbrev Word95 := Fin 7 → Bool

def decode95 (n : ℕ) : Word95 := fun i => n.testBit i.val

def bitNat95 (b : Bool) : ℕ := if b then 1 else 0

def frontCount95 (w : Word95) : ℕ := bitNat95 (w 0) + bitNat95 (w 1) + bitNat95 (w 2)
def backCount95 (w : Word95) : ℕ := bitNat95 (w 3) + bitNat95 (w 4) + bitNat95 (w 5)
def fill95 (w : Word95) : Bool := w 6

def valid95 (w : Word95) : Prop :=
  frontCount95 w + backCount95 w = 2 ∧
    (frontCount95 w = 0 → fill95 w = true) ∧ (frontCount95 w = 2 → fill95 w = false)

instance (w : Word95) : Decidable (valid95 w) := by unfold valid95; infer_instance

def star95 (a b c : Word95) : Prop :=
  valid95 a ∧ valid95 b ∧ valid95 c ∧
    (∀ i : Fin 6, bitNat95 (a i.castSucc) + bitNat95 (b i.castSucc) + bitNat95 (c i.castSucc) = 1) ∧
    (bitNat95 (fill95 a) + bitNat95 (fill95 b) + bitNat95 (fill95 c)) % 2 = 0

instance (a b c : Word95) : Decidable (star95 a b c) := by unfold star95; infer_instance

def swap01_95 (w : Word95) : Word95 := fun i => w (Equiv.swap 0 1 i)
def swap12_95 (w : Word95) : Word95 := fun i => w (Equiv.swap 1 2 i)
def swap34_95 (w : Word95) : Word95 := fun i => w (Equiv.swap 3 4 i)
def swap45_95 (w : Word95) : Word95 := fun i => w (Equiv.swap 4 5 i)
def halfSwitch95 (w : Word95) : Word95 :=
  fun i => if i = 6 then if frontCount95 w = 1 then w 6 else !(w 6)
    else w ⟨(i.val + 3) % 6, by omega⟩


theorem star95_swap_left (a b c : Word95) : star95 a b c ↔ star95 b a c := by
  unfold star95
  constructor <;> rintro ⟨ha,hb,hc,hx,ht⟩ <;>
    refine ⟨hb,ha,hc,fun i => ?_,?_⟩
  all_goals first | have hi := hx i; omega | omega

theorem star95_swap_right (a b c : Word95) : star95 a b c ↔ star95 a c b := by
  unfold star95
  constructor <;> rintro ⟨ha,hb,hc,hx,ht⟩ <;>
    refine ⟨ha,hc,hb,fun i => ?_,?_⟩
  all_goals first | have hi := hx i; omega | omega

theorem bitNat95_le_one (b : Bool) : bitNat95 b ≤ 1 := by cases b <;> decide

theorem star95_front_total {a b c : Word95} (h : star95 a b c) :
    frontCount95 a + frontCount95 b + frontCount95 c = 3 := by
  have h0 := h.2.2.2.1 0
  have h1 := h.2.2.2.1 1
  have h2 := h.2.2.2.1 2
  change bitNat95 (a 0) + bitNat95 (b 0) + bitNat95 (c 0) = 1 at h0
  change bitNat95 (a 1) + bitNat95 (b 1) + bitNat95 (c 1) = 1 at h1
  change bitNat95 (a 2) + bitNat95 (b 2) + bitNat95 (c 2) = 1 at h2
  unfold frontCount95
  omega

theorem valid95_front_le_two {a : Word95} (h : valid95 a) : frontCount95 a ≤ 2 := by
  have hh := h.1
  omega

theorem star95_front_profile {a b c : Word95} (h : star95 a b c) :
    (frontCount95 a = 1 ∧ frontCount95 b = 1 ∧ frontCount95 c = 1) ∨
      (frontCount95 a = 0 ∧ frontCount95 b = 1 ∧ frontCount95 c = 2) ∨
      (frontCount95 a = 0 ∧ frontCount95 b = 2 ∧ frontCount95 c = 1) ∨
      (frontCount95 a = 1 ∧ frontCount95 b = 0 ∧ frontCount95 c = 2) ∨
      (frontCount95 a = 1 ∧ frontCount95 b = 2 ∧ frontCount95 c = 0) ∨
      (frontCount95 a = 2 ∧ frontCount95 b = 0 ∧ frontCount95 c = 1) ∨
      (frontCount95 a = 2 ∧ frontCount95 b = 1 ∧ frontCount95 c = 0) := by
  have h1 := valid95_front_le_two h.1
  have h2 := valid95_front_le_two h.2.1
  have h3 := valid95_front_le_two h.2.2.1
  have ht := star95_front_total h
  omega

theorem star95_210_fill {a b c : Word95} (h : star95 a b c)
    (ha : frontCount95 a = 2) (_hb : frontCount95 b = 1) (hc : frontCount95 c = 0) :
    fill95 a = false ∧ fill95 b = true ∧ fill95 c = true := by
  have ha' := h.1.2.2 ha
  have hc' := h.2.2.1.2.1 hc
  have ht := h.2.2.2.2
  rw [ha',hc'] at ht
  refine ⟨ha',?_,hc'⟩
  cases hh : fill95 b <;> simp [hh,bitNat95] at ht ⊢

theorem star95_111_fill {a b c : Word95} (h : star95 a b c) :
    (fill95 a = false ∧ fill95 b = false ∧ fill95 c = false) ∨
    (fill95 a = false ∧ fill95 b = true ∧ fill95 c = true) ∨
    (fill95 a = true ∧ fill95 b = false ∧ fill95 c = true) ∨
    (fill95 a = true ∧ fill95 b = true ∧ fill95 c = false) := by
  have ht := h.2.2.2.2
  cases h1 : fill95 a <;> cases h2 : fill95 b <;> cases h3 : fill95 c <;>
    simp [h1,h2,h3,bitNat95] at ht ⊢

end WordAlgebra95

section WordGraph95
open Finset
open scoped BigOperators

def wordFrom95 (M : Fin 6 → Finset E) (t : E → ZMod 2) (e : E) : Word95 :=
  fun i => if i = 6 then decide (t e = 1) else decide (e ∈ M ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩)

omit [Fintype E] in
theorem wordFrom95_match (M : Fin 6 → Finset E) (t : E → ZMod 2) (e : E) (i : Fin 6) :
    bitNat95 (wordFrom95 M t e i.castSucc) = flag93 (M i) e := by
  have hn : i.castSucc ≠ (6 : Fin 7) := by
    intro h
    have hv := congrArg Fin.val h
    change i.val = 6 at hv
    omega
  have he : (⟨(i.castSucc.val) % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  unfold wordFrom95
  simp only [hn,ite_false,he]
  by_cases h : e ∈ M i <;> simp [h,bitNat95,flag93]

omit [Fintype E] in
theorem wordFrom95_fill (M : Fin 6 → Finset E) (t : E → ZMod 2) (e : E) :
    (bitNat95 (fill95 (wordFrom95 M t e)) : ZMod 2) = t e := by
  unfold fill95 wordFrom95
  simp only [ite_true]
  have ht : t e = 0 ∨ t e = 1 := by
    revert e
    intro e
    have hh : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact hh _
  rcases ht with h|h <;> simp [h,bitNat95]

omit [Fintype E] in
theorem wordFrom95_front (M : Fin 6 → Finset E) (t : E → ZMod 2) (e : E) :
    frontCount95 (wordFrom95 M t e) = hits (front M) e := by
  rw [hit3]
  unfold frontCount95
  change bitNat95 (wordFrom95 M t e (0 : Fin 6).castSucc) +
    bitNat95 (wordFrom95 M t e (1 : Fin 6).castSucc) +
    bitNat95 (wordFrom95 M t e (2 : Fin 6).castSucc) = _
  rw [wordFrom95_match,wordFrom95_match,wordFrom95_match]
  rfl

omit [Fintype E] in
theorem wordFrom95_total (M : Fin 6 → Finset E) (t : E → ZMod 2) (e : E) :
    frontCount95 (wordFrom95 M t e) + backCount95 (wordFrom95 M t e) = hits M e := by
  rw [hits,card_filter]
  simp [-sum_boole,Fin.sum_univ_succ,frontCount95,backCount95,wordFrom95,bitNat95,add_assoc]

omit [Fintype V] in
theorem word_star_set95 (G : CubicMultiGraph V E) (a b c : E) (v : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : Incident G a v)
    (hb : Incident G b v) (hc : Incident G c v) : st93 G v = {a,b,c} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
  · rw [star_three]
    simp [hab,hac,hbc]

omit [Fintype V] in
theorem word_star_sum95 {R : Type*} [AddCommMonoid R] (G : CubicMultiGraph V E) (v : V)
    (a b c : E) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs : st93 G v = {a,b,c}) (f : E → R) :
    (∑ e ∈ st93 G v, f e) = f a + f b + f c := by
  rw [hs]
  simp [hab,hac,hbc,add_assoc]

def GraphWords95 (G : CubicMultiGraph V E) : Prop :=
  ∃ f : E → Word95, ∀ x y z : E, ∀ v,
    x ≠ y → x ≠ z → y ≠ z → Incident G x v → Incident G y v → Incident G z v →
      star95 (f x) (f y) (f z)

omit [Fintype V] in
theorem asc_words95 (G : CubicMultiGraph V E) (h : AlternatingSeamCover G) : GraphWords95 G := by
  obtain ⟨M,hM,t,ht,hb⟩ := (alternating_seam_iff_parity G).mp h
  let f := wordFrom95 M t
  have hv (e : E) : valid95 (f e) := by
    unfold valid95 f
    rw [wordFrom95_total,wordFrom95_front]
    refine ⟨hM.2 e,?_,?_⟩
    · intro hh
      have he := (hb e).1 hh
      simp [fill95,wordFrom95,he]
    · intro hh
      have he := (hb e).2 hh
      simp [fill95,wordFrom95,he]
  refine ⟨f,fun a b c v hab hac hbc ha hbb hc => ?_⟩
  have hs := word_star_set95 G a b c v hab hac hbc ha hbb hc
  refine ⟨hv a,hv b,hv c,fun i => ?_,?_⟩
  · simp only [f,wordFrom95_match]
    rw [← word_star_sum95 G v a b c hab hac hbc hs (flag93 (M i)), flag_sum]
    exact hM.1 i v
  · have hh := ht v
    rw [word_star_sum95 G v a b c hab hac hbc hs] at hh
    exact (ZMod.natCast_eq_natCast_iff' _ 0 2).mp (by
      simpa only [Nat.cast_add,Nat.cast_zero,f,wordFrom95_fill] using hh)

def matchingFromWords95 (f : E → Word95) (i : Fin 6) : Finset E :=
  Finset.univ.filter fun e => f e i.castSucc = true

theorem matchingFromWords95_flag (f : E → Word95) (i : Fin 6) (e : E) :
    flag93 (matchingFromWords95 f i) e = bitNat95 (f e i.castSucc) := by
  cases hh : f e i.castSucc <;> simp [flag93,matchingFromWords95,hh,bitNat95]

theorem matchingFromWords95_hits (f : E → Word95) (e : E) :
    hits (matchingFromWords95 f) e = frontCount95 (f e) + backCount95 (f e) := by
  rw [hits,card_filter]
  simp [-sum_boole,Fin.sum_univ_succ,frontCount95,backCount95,matchingFromWords95,bitNat95,add_assoc]

theorem matchingFromWords95_front (f : E → Word95) (e : E) :
    hits (front (matchingFromWords95 f)) e = frontCount95 (f e) := by
  rw [hit3]
  simp only [front,matchingFromWords95_flag]
  rfl

omit [Fintype V] in
theorem words_asc95 (G : CubicMultiGraph V E) (h : GraphWords95 G) : AlternatingSeamCover G := by
  obtain ⟨f,hf⟩ := h
  let M := matchingFromWords95 f
  have hv (v : V) : ∃ a b c : E, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      st93 G v = {a,b,c} ∧ star95 (f a) (f b) (f c) := by
    obtain ⟨a,b,c,hab,hac,hbc,hs⟩ := Finset.card_eq_three.mp (star_three G v)
    have hmem (e : E) (he : e ∈ ({a,b,c} : Finset E)) : Incident G e v := by
      rw [← hs] at he
      exact (Finset.mem_filter.mp he).2
    refine ⟨a,b,c,hab,hac,hbc,hs,hf a b c v hab hac hbc (hmem a (by simp)) (hmem b (by simp)) (hmem c (by simp))⟩
  have hvalid (e : E) : valid95 (f e) := by
    obtain ⟨a,b,c,_,_,_,hs,ht⟩ := hv (G.src e)
    have he : e ∈ st93 G (G.src e) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩
    rw [hs] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2.1
  apply (alternating_seam_iff_parity G).mpr
  refine ⟨M,⟨?_,?_⟩,⟨fun e => (bitNat95 (fill95 (f e)) : ZMod 2),?_,?_⟩⟩
  · intro i v
    obtain ⟨a,b,c,hab,hac,hbc,hs,ht⟩ := hv v
    rw [← flag_sum,word_star_sum95 G v a b c hab hac hbc hs]
    simp only [M,matchingFromWords95_flag]
    exact ht.2.2.2.1 i
  · intro e
    change hits (matchingFromWords95 f) e = 2
    rw [matchingFromWords95_hits]
    exact (hvalid e).1
  · intro v
    obtain ⟨a,b,c,hab,hac,hbc,hs,ht⟩ := hv v
    rw [word_star_sum95 G v a b c hab hac hbc hs]
    simpa only [Nat.cast_add,Nat.cast_zero] using
      (ZMod.natCast_eq_natCast_iff' _ 0 2).mpr ht.2.2.2.2
  · intro e
    have h := hvalid e
    change (hits (front (matchingFromWords95 f)) e = 0 → (bitNat95 (fill95 (f e)) : ZMod 2) = 1) ∧
      (hits (front (matchingFromWords95 f)) e = 2 → (bitNat95 (fill95 (f e)) : ZMod 2) = 0)
    rw [matchingFromWords95_front]
    exact ⟨fun h0 => by simp [bitNat95,h.2.1 h0],fun h2 => by simp [bitNat95,h.2.2 h2]⟩

omit [Fintype V] in
theorem asc_iff_words95 (G : CubicMultiGraph V E) : AlternatingSeamCover G ↔ GraphWords95 G :=
  ⟨asc_words95 G,words_asc95 G⟩

end WordGraph95

section WordSymmetry95
open scoped BigOperators

def frontIdx95 (i : Fin 3) : Fin 7 := ⟨i.val,by omega⟩
def backIdx95 (i : Fin 3) : Fin 7 := ⟨i.val + 3,by omega⟩

def permuteHalf95 (p q : Equiv.Perm (Fin 3)) (w : Word95) : Word95 :=
  fun i => if hi : i.val < 3 then w (frontIdx95 (p ⟨i.val,hi⟩))
    else if hj : i.val < 6 then w (backIdx95 (q ⟨i.val - 3,by omega⟩)) else w 6

theorem permuteHalf95_frontBit (p q : Equiv.Perm (Fin 3)) (w : Word95) (i : Fin 3) :
    permuteHalf95 p q w (frontIdx95 i) = w (frontIdx95 (p i)) := by
  simp [permuteHalf95,frontIdx95,i.isLt]

theorem permuteHalf95_backBit (p q : Equiv.Perm (Fin 3)) (w : Word95) (i : Fin 3) :
    permuteHalf95 p q w (backIdx95 i) = w (backIdx95 (q i)) := by
  have h1 : ¬ i.val + 3 < 3 := by omega
  have h2 : i.val + 3 < 6 := by omega
  simp [permuteHalf95,backIdx95,h1,h2]

theorem permuteHalf95_fill (p q : Equiv.Perm (Fin 3)) (w : Word95) :
    fill95 (permuteHalf95 p q w) = fill95 w := by
  rfl

theorem frontCount95_sum (w : Word95) :
    frontCount95 w = ∑ i : Fin 3, bitNat95 (w (frontIdx95 i)) := by
  simp [frontCount95,Fin.sum_univ_succ,frontIdx95,add_assoc]

theorem backCount95_sum (w : Word95) :
    backCount95 w = ∑ i : Fin 3, bitNat95 (w (backIdx95 i)) := by
  simp [backCount95,Fin.sum_univ_succ,backIdx95,add_assoc]

theorem permuteHalf95_counts (p q : Equiv.Perm (Fin 3)) (w : Word95) :
    frontCount95 (permuteHalf95 p q w) = frontCount95 w ∧
    backCount95 (permuteHalf95 p q w) = backCount95 w := by
  constructor
  · simp only [frontCount95_sum,permuteHalf95_frontBit]
    exact Equiv.sum_comp p (fun i => bitNat95 (w (frontIdx95 i)))
  · simp only [backCount95_sum,permuteHalf95_backBit]
    exact Equiv.sum_comp q (fun i => bitNat95 (w (backIdx95 i)))

theorem permuteHalf95_valid (p q : Equiv.Perm (Fin 3)) (w : Word95) :
    valid95 (permuteHalf95 p q w) ↔ valid95 w := by
  unfold valid95
  rw [(permuteHalf95_counts p q w).1,(permuteHalf95_counts p q w).2,permuteHalf95_fill]

theorem star95_permuteHalf (p q : Equiv.Perm (Fin 3)) {a b c : Word95} (h : star95 a b c) :
    star95 (permuteHalf95 p q a) (permuteHalf95 p q b) (permuteHalf95 p q c) := by
  refine ⟨(permuteHalf95_valid p q a).mpr h.1,(permuteHalf95_valid p q b).mpr h.2.1,
    (permuteHalf95_valid p q c).mpr h.2.2.1,fun i => ?_,?_⟩
  · by_cases hi : i.val < 3
    · let j : Fin 3 := ⟨i.val,hi⟩
      have he : i.castSucc = frontIdx95 j := rfl
      rw [he,permuteHalf95_frontBit,permuteHalf95_frontBit,permuteHalf95_frontBit]
      exact h.2.2.2.1 ⟨(p j).val,by omega⟩
    · let j : Fin 3 := ⟨i.val-3,by omega⟩
      have he : i.castSucc = backIdx95 j := by apply Fin.ext; simp [backIdx95,j]; omega
      rw [he,permuteHalf95_backBit,permuteHalf95_backBit,permuteHalf95_backBit]
      exact h.2.2.2.1 ⟨(q j).val+3,by omega⟩
  · simpa only [permuteHalf95_fill] using h.2.2.2.2

theorem halfSwitch95_counts (w : Word95) :
    frontCount95 (halfSwitch95 w) = backCount95 w ∧
    backCount95 (halfSwitch95 w) = frontCount95 w := by
  constructor <;> rfl

theorem halfSwitch95_fill (w : Word95) :
    fill95 (halfSwitch95 w) = (if frontCount95 w = 1 then fill95 w else !(fill95 w)) := by rfl

theorem halfSwitch95_valid {w : Word95} (h : valid95 w) : valid95 (halfSwitch95 w) := by
  unfold valid95
  rw [(halfSwitch95_counts w).1,(halfSwitch95_counts w).2,halfSwitch95_fill]
  have hs := h.1
  refine ⟨by omega,?_,?_⟩
  · intro h0
    have hf : frontCount95 w = 2 := by omega
    simp [hf,h.2.2 hf]
  · intro h2
    have hf : frontCount95 w = 0 := by omega
    simp [hf,h.2.1 hf]

theorem star95_halfSwitch {a b c : Word95} (h : star95 a b c) :
    star95 (halfSwitch95 a) (halfSwitch95 b) (halfSwitch95 c) := by
  refine ⟨halfSwitch95_valid h.1,halfSwitch95_valid h.2.1,halfSwitch95_valid h.2.2.1,fun i => ?_,?_⟩
  · fin_cases i
    · exact h.2.2.2.1 3
    · exact h.2.2.2.1 4
    · exact h.2.2.2.1 5
    · exact h.2.2.2.1 0
    · exact h.2.2.2.1 1
    · exact h.2.2.2.1 2
  · rw [halfSwitch95_fill,halfSwitch95_fill,halfSwitch95_fill]
    have ht := h.2.2.2.2
    rcases star95_front_profile h with h0|h0|h0|h0|h0|h0|h0 <;>
      obtain ⟨ha,hb,hc⟩ := h0 <;>
      cases ea : fill95 a <;> cases eb : fill95 b <;> cases ec : fill95 c <;>
      simp [ha,hb,hc,ea,eb,ec,bitNat95] at ht ⊢

theorem swap01_95_eq (w : Word95) :
    swap01_95 w = permuteHalf95 (Equiv.swap 0 1) (Equiv.refl _) w := by
  funext i; fin_cases i <;> rfl

theorem swap12_95_eq (w : Word95) :
    swap12_95 w = permuteHalf95 (Equiv.swap 1 2) (Equiv.refl _) w := by
  funext i; fin_cases i <;> rfl

theorem swap34_95_eq (w : Word95) :
    swap34_95 w = permuteHalf95 (Equiv.refl _) (Equiv.swap 0 1) w := by
  funext i; fin_cases i <;> rfl

theorem swap45_95_eq (w : Word95) :
    swap45_95 w = permuteHalf95 (Equiv.refl _) (Equiv.swap 1 2) w := by
  funext i; fin_cases i <;> rfl

theorem star95_swap01 {a b c : Word95} (h : star95 a b c) :
    star95 (swap01_95 a) (swap01_95 b) (swap01_95 c) := by
  simp only [swap01_95_eq]
  exact star95_permuteHalf _ _ h

theorem star95_swap12 {a b c : Word95} (h : star95 a b c) :
    star95 (swap12_95 a) (swap12_95 b) (swap12_95 c) := by
  simp only [swap12_95_eq]
  exact star95_permuteHalf _ _ h

theorem star95_swap34 {a b c : Word95} (h : star95 a b c) :
    star95 (swap34_95 a) (swap34_95 b) (swap34_95 c) := by
  simp only [swap34_95_eq]
  exact star95_permuteHalf _ _ h

theorem star95_swap45 {a b c : Word95} (h : star95 a b c) :
    star95 (swap45_95 a) (swap45_95 b) (swap45_95 c) := by
  simp only [swap45_95_eq]
  exact star95_permuteHalf _ _ h

end WordSymmetry95

section Orbit95
open scoped BigOperators

def starAt95 (w : Fin 3 → Word95) : Prop := star95 (w 0) (w 1) (w 2)

theorem starAt95_slot (w : Fin 3 → Word95) (h : starAt95 w)
    (i : Fin 6) : ∑ j : Fin 3, bitNat95 (w j i.castSucc) = 1 := by
  simpa [Fin.sum_univ_succ,add_assoc] using h.2.2.2.1 i

def slotOwner95 (w : Fin 3 → Word95) (i : Fin 7) : Fin 3 :=
  if w 0 i then 0 else if w 1 i then 1 else 2

theorem slotOwner95_exact (w : Fin 3 → Word95) (h : starAt95 w)
    (i : Fin 6) (j : Fin 3) : slotOwner95 w i.castSucc = j ↔ w j i.castSucc = true := by
  have hx := h.2.2.2.1 i
  fin_cases j <;>
    cases ha : w 0 i.castSucc <;> cases hb : w 1 i.castSucc <;> cases hc : w 2 i.castSucc <;>
    simp [slotOwner95,ha,hb,hc,bitNat95] at hx ⊢

theorem slotOwner95_front_card (w : Fin 3 → Word95) (h : starAt95 w) (j : Fin 3) :
    (Finset.univ.filter fun i : Fin 3 => slotOwner95 w (frontIdx95 i) = j).card =
      frontCount95 (w j) := by
  rw [Finset.card_filter,frontCount95_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he := slotOwner95_exact w h (⟨i.val,by omega⟩ : Fin 6) j
  change (slotOwner95 w (frontIdx95 i) = j ↔ w j (frontIdx95 i) = true) at he
  simp [he,bitNat95]

theorem slotOwner95_back_card (w : Fin 3 → Word95) (h : starAt95 w) (j : Fin 3) :
    (Finset.univ.filter fun i : Fin 3 => slotOwner95 w (backIdx95 i) = j).card =
      backCount95 (w j) := by
  rw [Finset.card_filter,backCount95_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he := slotOwner95_exact w h (⟨i.val+3,by omega⟩ : Fin 6) j
  change (slotOwner95 w (backIdx95 i) = j ↔ w j (backIdx95 i) = true) at he
  simp [he,bitNat95]

theorem starAt95_valid (w : Fin 3 → Word95) (h : starAt95 w) (j : Fin 3) :
    valid95 (w j) := by
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

theorem starAt95_align (a b : Fin 3 → Word95) (ha : starAt95 a) (hb : starAt95 b)
    (hf : ∀ j, frontCount95 (a j) = frontCount95 (b j))
    (ht : ∀ j, fill95 (a j) = fill95 (b j)) :
    ∃ p q : Equiv.Perm (Fin 3), ∀ j, permuteHalf95 p q (a j) = b j := by
  have hg (j : Fin 3) : backCount95 (a j) = backCount95 (b j) := by
    have ha' := (starAt95_valid a ha j).1
    have hb' := (starAt95_valid b hb j).1
    have he := hf j
    omega
  obtain ⟨p,hp⟩ := equalFiberCounts_align
    (fun i : Fin 3 => slotOwner95 b (frontIdx95 i))
    (fun i : Fin 3 => slotOwner95 a (frontIdx95 i))
    (fun j => by rw [slotOwner95_front_card b hb,slotOwner95_front_card a ha,hf])
  obtain ⟨q,hq⟩ := equalFiberCounts_align
    (fun i : Fin 3 => slotOwner95 b (backIdx95 i))
    (fun i : Fin 3 => slotOwner95 a (backIdx95 i))
    (fun j => by rw [slotOwner95_back_card b hb,slotOwner95_back_card a ha,hg])
  refine ⟨p,q,fun j => ?_⟩
  funext i
  by_cases hi : i.val < 3
  · let k : Fin 3 := ⟨i.val,hi⟩
    have he : i = frontIdx95 k := rfl
    rw [he,permuteHalf95_frontBit]
    have h1 := slotOwner95_exact a ha ⟨(p k).val,by omega⟩ j
    have h2 := slotOwner95_exact b hb ⟨k.val,by omega⟩ j
    change slotOwner95 a (frontIdx95 (p k)) = j ↔ a j (frontIdx95 (p k)) = true at h1
    change slotOwner95 b (frontIdx95 k) = j ↔ b j (frontIdx95 k) = true at h2
    rw [hp k] at h1
    have hh := h1.symm.trans h2
    cases ea : a j (frontIdx95 (p k)) <;> cases eb : b j (frontIdx95 k) <;> simp_all
  · by_cases hj : i.val < 6
    · let k : Fin 3 := ⟨i.val-3,by omega⟩
      have he : i = backIdx95 k := by apply Fin.ext; simp [backIdx95,k]; omega
      rw [he,permuteHalf95_backBit]
      have h1 := slotOwner95_exact a ha ⟨(q k).val+3,by omega⟩ j
      have h2 := slotOwner95_exact b hb ⟨k.val+3,by omega⟩ j
      change slotOwner95 a (backIdx95 (q k)) = j ↔ a j (backIdx95 (q k)) = true at h1
      change slotOwner95 b (backIdx95 k) = j ↔ b j (backIdx95 k) = true at h2
      rw [hq k] at h1
      have hh := h1.symm.trans h2
      cases ea : a j (backIdx95 (q k)) <;> cases eb : b j (backIdx95 k) <;> simp_all
    · have he : i = 6 := by apply Fin.ext; change i.val = 6; omega
      rw [he]
      exact ht j

/-- Seven normalized ordered-port classes: the four even fill patterns
on profile 111, and the position of the middle port on profile 210. -/
def orbitKey95 (w : Fin 3 → Word95) : Fin 7 :=
  if frontCount95 (w 0) = 1 ∧ frontCount95 (w 1) = 1 ∧ frontCount95 (w 2) = 1 then
    if fill95 (w 0) then if fill95 (w 1) then 3 else 2
    else if fill95 (w 1) then 1 else 0
  else if frontCount95 (w 0) = 1 then 4
  else if frontCount95 (w 1) = 1 then 5 else 6

def switchAll95 (s : Bool) (w : Fin 3 → Word95) : Fin 3 → Word95 :=
  fun j => if s then halfSwitch95 (w j) else w j

theorem starAt95_switch (s : Bool) (w : Fin 3 → Word95) (h : starAt95 w) :
    starAt95 (switchAll95 s w) := by
  cases s
  · exact h
  · exact star95_halfSwitch h

theorem starAt95_permute (p q : Equiv.Perm (Fin 3)) (w : Fin 3 → Word95) (h : starAt95 w) :
    starAt95 (fun j => permuteHalf95 p q (w j)) :=
  star95_permuteHalf p q h

theorem orbitKey95_perm (p q : Equiv.Perm (Fin 3)) (w : Fin 3 → Word95) :
    orbitKey95 (fun j => permuteHalf95 p q (w j)) = orbitKey95 w := by
  simp only [orbitKey95,(permuteHalf95_counts _ _ _).1,permuteHalf95_fill]

theorem orbitKey95_switch (s : Bool) (w : Fin 3 → Word95) (h : starAt95 w) :
    orbitKey95 (switchAll95 s w) = orbitKey95 w := by
  cases s
  · rfl
  · have hs (j : Fin 3) : backCount95 (w j) = 1 ↔ frontCount95 (w j) = 1 := by
      have hh := (starAt95_valid w h j).1
      omega
    simp only [switchAll95,ite_true,orbitKey95,(halfSwitch95_counts _).1,
      hs,halfSwitch95_fill]
    by_cases h0 : frontCount95 (w 0) = 1 ∧ frontCount95 (w 1) = 1 ∧ frontCount95 (w 2) = 1
    · simp [h0]
    · simp [h0]

abbrev Shape95 := ℕ × ℕ × ℕ × Bool × Bool × Bool

def shapeOf95 (w : Fin 3 → Word95) : Shape95 :=
  (frontCount95 (w 0),frontCount95 (w 1),frontCount95 (w 2),
    fill95 (w 0),fill95 (w 1),fill95 (w 2))

def shapeTable95 : Fin 10 → Shape95 :=
  ![(1,1,1,false,false,false),(1,1,1,false,true,true),
    (1,1,1,true,false,true),(1,1,1,true,true,false),
    (0,1,2,true,true,false),(0,2,1,true,false,true),
    (1,0,2,true,true,false),(1,2,0,true,false,true),
    (2,0,1,false,true,true),(2,1,0,false,true,true)]

def shapeKey95 (s : Shape95) : Fin 7 :=
  match s with
  | (a,b,c,x,y,_) =>
      if a=1 ∧ b=1 ∧ c=1 then if x then if y then 3 else 2 else if y then 1 else 0
      else if a=1 then 4 else if b=1 then 5 else 6

def shapeSwitch95 (s : Bool) (w : Shape95) : Shape95 :=
  if s then match w with
    | (a,b,c,x,y,z) => (2-a,2-b,2-c,if a=1 then x else !x,if b=1 then y else !y,if c=1 then z else !z)
  else w

theorem shapeOf95_key (w : Fin 3 → Word95) : shapeKey95 (shapeOf95 w) = orbitKey95 w := rfl

theorem shapeOf95_switch (s : Bool) (w : Fin 3 → Word95) (h : starAt95 w) :
    shapeOf95 (switchAll95 s w) = shapeSwitch95 s (shapeOf95 w) := by
  cases s
  · rfl
  · have ha := (starAt95_valid w h 0).1
    have hb := (starAt95_valid w h 1).1
    have hc := (starAt95_valid w h 2).1
    have hx : backCount95 (w 0) = 2-frontCount95 (w 0) := by omega
    have hy : backCount95 (w 1) = 2-frontCount95 (w 1) := by omega
    have hz : backCount95 (w 2) = 2-frontCount95 (w 2) := by omega
    by_cases h0 : frontCount95 (w 0) = 1 <;> by_cases h1 : frontCount95 (w 1) = 1 <;>
      by_cases h2 : frontCount95 (w 2) = 1 <;>
      simp [shapeOf95,shapeSwitch95,switchAll95,(halfSwitch95_counts _).1,halfSwitch95_fill,hx,hy,hz,h0,h1,h2]

theorem shapeOf95_cases (w : Fin 3 → Word95) (h : starAt95 w) :
    ∃ i : Fin 10, shapeOf95 w = shapeTable95 i := by
  have hp := star95_front_profile h
  have hv := star95_111_fill h
  rcases hp with hp|hp|hp|hp|hp|hp|hp <;> obtain ⟨a,b,c⟩ := hp
  · rcases hv with hv|hv|hv|hv <;> obtain ⟨x,y,z⟩ := hv
    · exact ⟨0,by simp [shapeOf95,shapeTable95,a,b,c,x,y,z]⟩
    · exact ⟨1,by simp [shapeOf95,shapeTable95,a,b,c,x,y,z]⟩
    · exact ⟨2,by simp [shapeOf95,shapeTable95,a,b,c,x,y,z]⟩
    · exact ⟨3,by simp [shapeOf95,shapeTable95,a,b,c,x,y,z]⟩
  · have hx := h.1.2.1 a
    have hz := h.2.2.1.2.2 c
    have hy : fill95 (w 1) = true := by
      have ht := h.2.2.2.2
      cases hh : fill95 (w 1) <;> simp [hx,hz,hh,bitNat95] at ht ⊢
    exact ⟨4,by simp [shapeOf95,shapeTable95,a,b,c,hx,hy,hz]⟩
  · have hx := h.1.2.1 a
    have hy := h.2.1.2.2 b
    have hz : fill95 (w 2) = true := by
      have ht := h.2.2.2.2
      cases hh : fill95 (w 2) <;> simp [hx,hy,hh,bitNat95] at ht ⊢
    exact ⟨5,by simp [shapeOf95,shapeTable95,a,b,c,hx,hy,hz]⟩
  · have hy := h.2.1.2.1 b
    have hz := h.2.2.1.2.2 c
    have hx : fill95 (w 0) = true := by
      have ht := h.2.2.2.2
      cases hh : fill95 (w 0) <;> simp [hy,hz,hh,bitNat95] at ht ⊢
    exact ⟨6,by simp [shapeOf95,shapeTable95,a,b,c,hx,hy,hz]⟩
  · have hy := h.2.1.2.2 b
    have hz := h.2.2.1.2.1 c
    have hx : fill95 (w 0) = true := by
      have ht := h.2.2.2.2
      cases hh : fill95 (w 0) <;> simp [hy,hz,hh,bitNat95] at ht ⊢
    exact ⟨7,by simp [shapeOf95,shapeTable95,a,b,c,hx,hy,hz]⟩
  · have hx := h.1.2.2 a
    have hy := h.2.1.2.1 b
    have hz : fill95 (w 2) = true := by
      have ht := h.2.2.2.2
      cases hh : fill95 (w 2) <;> simp [hx,hy,hh,bitNat95] at ht ⊢
    exact ⟨8,by simp [shapeOf95,shapeTable95,a,b,c,hx,hy,hz]⟩
  · obtain ⟨hx,hy,hz⟩ := star95_210_fill h a b c
    exact ⟨9,by simp [shapeOf95,shapeTable95,a,b,c,hx,hy,hz]⟩

theorem shapeTable95_align :
    ∀ i j : Fin 10, shapeKey95 (shapeTable95 i) = shapeKey95 (shapeTable95 j) →
      ∃ s : Bool, shapeSwitch95 s (shapeTable95 i) = shapeTable95 j := by decide

theorem starAt95_key_align (a b : Fin 3 → Word95) (ha : starAt95 a) (hb : starAt95 b)
    (hk : orbitKey95 a = orbitKey95 b) :
    ∃ s : Bool, ∀ j, frontCount95 (switchAll95 s a j) = frontCount95 (b j) ∧
      fill95 (switchAll95 s a j) = fill95 (b j) := by
  obtain ⟨i,hi⟩ := shapeOf95_cases a ha
  obtain ⟨j,hj⟩ := shapeOf95_cases b hb
  have hh := hk
  rw [← shapeOf95_key,← shapeOf95_key,hi,hj] at hh
  obtain ⟨s,hs⟩ := shapeTable95_align i j hh
  rw [← hi,← hj,← shapeOf95_switch s a ha] at hs
  refine ⟨s,fun k => ?_⟩
  fin_cases k
  · exact ⟨congrArg Prod.fst hs,congrArg (fun v : Shape95 => v.2.2.2.1) hs⟩
  · exact ⟨congrArg (fun v : Shape95 => v.2.1) hs,congrArg (fun v : Shape95 => v.2.2.2.2.1) hs⟩
  · exact ⟨congrArg (fun v : Shape95 => v.2.2.1) hs,congrArg (fun v : Shape95 => v.2.2.2.2.2) hs⟩

theorem starAt95_orbit_iff (a b : Fin 3 → Word95) (ha : starAt95 a) (hb : starAt95 b) :
    orbitKey95 a = orbitKey95 b ↔
      ∃ s : Bool, ∃ p q : Equiv.Perm (Fin 3),
        ∀ j, permuteHalf95 p q (switchAll95 s a j) = b j := by
  constructor
  · intro hk
    obtain ⟨s,hs⟩ := starAt95_key_align a b ha hb hk
    obtain ⟨p,q,hpq⟩ := starAt95_align (switchAll95 s a) b (starAt95_switch s a ha) hb
      (fun j => (hs j).1) (fun j => (hs j).2)
    exact ⟨s,p,q,hpq⟩
  · rintro ⟨s,p,q,hpq⟩
    have hh : (fun j => permuteHalf95 p q (switchAll95 s a j)) = b := funext hpq
    rw [← hh,orbitKey95_perm,orbitKey95_switch s a ha]

end Orbit95

def orbitRep95 : Fin 7 → Fin 3 → Word95 :=
  ![![decode95 9,decode95 18,decode95 36],
    ![decode95 9,decode95 82,decode95 100],
    ![decode95 73,decode95 18,decode95 100],
    ![decode95 73,decode95 82,decode95 36],
    ![decode95 97,decode95 88,decode95 6],
    ![decode95 88,decode95 97,decode95 6],
    ![decode95 88,decode95 6,decode95 97]]

theorem orbitRep95_exact : ∀ i, starAt95 (orbitRep95 i) ∧ orbitKey95 (orbitRep95 i) = i := by
  unfold starAt95
  decide

theorem starAt95_seven_orbits (w : Fin 3 → Word95) (h : starAt95 w) :
    ∃ s : Bool, ∃ p q : Equiv.Perm (Fin 3),
      ∀ j, permuteHalf95 p q (switchAll95 s w j) = orbitRep95 (orbitKey95 w) j := by
  exact (starAt95_orbit_iff w _ h (orbitRep95_exact _).1).mp (orbitRep95_exact _).2.symm

section WordGluing95

def WordsAt95 (G : CubicMultiGraph V E) (f : E → Word95) : Prop :=
    ∀ x y z : E, ∀ v,
    x ≠ y → x ≠ z → y ≠ z → Incident G x v → Incident G y v → Incident G z v →
      star95 (f x) (f y) (f z)

def glueWords95 (G : CubicMultiGraph V E) (S : Finset V)
    (f : CapEdge G S → Word95) (g : CapEdge G (Finset.univ \ S) → Word95) :
    E → Word95 := fun e =>
      if hl : TouchesSide G S e then f ⟨e,hl⟩
      else if hr : TouchesSide G (Finset.univ \ S) e then g ⟨e,hr⟩ else decode95 0

def AgreeWords95 (G : CubicMultiGraph V E) (S : Finset V)
    (f : CapEdge G S → Word95) (g : CapEdge G (Finset.univ \ S) → Word95) : Prop :=
  ∀ e (h : Crosses G S e),
    f ⟨e,crosses_left_touch G S e h⟩ = g ⟨e,crosses_right_touch G S e h⟩

omit [DecidableEq E] in
theorem glueWords95_left (G : CubicMultiGraph V E) (S : Finset V)
    (f : CapEdge G S → Word95) (g : CapEdge G (Finset.univ \ S) → Word95) (e : CapEdge G S) :
    glueWords95 G S f g e.val = f e := by
  simp [glueWords95,e.property]

omit [DecidableEq E] in
theorem glueWords95_right (G : CubicMultiGraph V E) (S : Finset V)
    (f : CapEdge G S → Word95) (g : CapEdge G (Finset.univ \ S) → Word95)
    (h : AgreeWords95 G S f g) (e : CapEdge G (Finset.univ \ S)) :
    glueWords95 G S f g e.val = g e := by
  by_cases hl : TouchesSide G S e.val
  · have hx := seamTwoTouch_crosses G S e.val hl e.property
    simpa [glueWords95,hl] using h e.val hx
  · simp [glueWords95,hl,e.property]

omit [Fintype V] [DecidableEq E] in
theorem incident_touches95 (G : CubicMultiGraph V E) (S : Finset V)
    (e : E) (v : V) (hv : v ∈ S) (he : Incident G e v) : TouchesSide G S e := by
  rcases he with h|h
  · exact Or.inl (h.symm ▸ hv)
  · exact Or.inr (h.symm ▸ hv)

omit [DecidableEq E] in
theorem glueWords95_valid (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3)
    (f : CapEdge G S → Word95) (g : CapEdge G (Finset.univ \ S) → Word95)
    (hf : WordsAt95 (threeCutCap G S hc) f)
    (hg : WordsAt95 (threeCutCap G (Finset.univ \ S) (by rwa [cutEdges_complement])) g)
    (h : AgreeWords95 G S f g) : WordsAt95 G (glueWords95 G S f g) := by
  intro a b c v hab hac hbc ha hb hh
  have hc' : (cutEdges G (Finset.univ \ S)).card = 3 := by rwa [cutEdges_complement]
  by_cases hv : v ∈ S
  · let x : CapEdge G S := ⟨a,incident_touches95 G S a v hv ha⟩
    let y : CapEdge G S := ⟨b,incident_touches95 G S b v hv hb⟩
    let z : CapEdge G S := ⟨c,incident_touches95 G S c v hv hh⟩
    let w : {v : V // v ∈ S} := ⟨v,hv⟩
    have hs := hf x y z (some w)
      (fun eq => hab (congrArg Subtype.val eq)) (fun eq => hac (congrArg Subtype.val eq))
      (fun eq => hbc (congrArg Subtype.val eq))
      ((seamCap_incident_some G S hc x w).mpr ha) ((seamCap_incident_some G S hc y w).mpr hb)
      ((seamCap_incident_some G S hc z w).mpr hh)
    rw [← glueWords95_left G S f g x,← glueWords95_left G S f g y,← glueWords95_left G S f g z] at hs
    exact hs
  · have hv' : v ∈ Finset.univ \ S := by simp [hv]
    let x : CapEdge G (Finset.univ \ S) := ⟨a,incident_touches95 G _ a v hv' ha⟩
    let y : CapEdge G (Finset.univ \ S) := ⟨b,incident_touches95 G _ b v hv' hb⟩
    let z : CapEdge G (Finset.univ \ S) := ⟨c,incident_touches95 G _ c v hv' hh⟩
    let w : {v : V // v ∈ Finset.univ \ S} := ⟨v,hv'⟩
    have hs := hg x y z (some w)
      (fun eq => hab (congrArg Subtype.val eq)) (fun eq => hac (congrArg Subtype.val eq))
      (fun eq => hbc (congrArg Subtype.val eq))
      ((seamCap_incident_some G _ hc' x w).mpr ha) ((seamCap_incident_some G _ hc' y w).mpr hb)
      ((seamCap_incident_some G _ hc' z w).mpr hh)
    rw [← glueWords95_right G S f g h x,← glueWords95_right G S f g h y,
      ← glueWords95_right G S f g h z] at hs
    exact hs

theorem glueWords95_asc (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3)
    (f : CapEdge G S → Word95) (g : CapEdge G (Finset.univ \ S) → Word95)
    (hf : WordsAt95 (threeCutCap G S hc) f)
    (hg : WordsAt95 (threeCutCap G (Finset.univ \ S) (by rwa [cutEdges_complement])) g)
    (h : AgreeWords95 G S f g) : AlternatingSeamCover G :=
  words_asc95 G ⟨_,glueWords95_valid G S hc f g hf hg h⟩

end WordGluing95

section AlignedWordGluing95

def leftPort95 (G : CubicMultiGraph V E) (S : Finset V)
    (P : Fin 3 ≃ {e : E // e ∈ cutEdges G S}) (i : Fin 3) : CapEdge G S :=
  ⟨(P i).val,crosses_left_touch G S _ (Finset.mem_filter.mp (P i).property).2⟩

def rightPort95 (G : CubicMultiGraph V E) (S : Finset V)
    (P : Fin 3 ≃ {e : E // e ∈ cutEdges G S}) (i : Fin 3) : CapEdge G (Finset.univ \ S) :=
  ⟨(P i).val,crosses_right_touch G S _ (Finset.mem_filter.mp (P i).property).2⟩

omit [Fintype V] [DecidableEq E] in
theorem leftPort95_inj (G : CubicMultiGraph V E) (S : Finset V)
    (P : Fin 3 ≃ {e : E // e ∈ cutEdges G S}) :
    Function.Injective (leftPort95 G S P) := by
  intro i j he
  apply P.injective
  exact Subtype.ext (congrArg (fun e : CapEdge G S => e.val) he)

omit [DecidableEq E] in
theorem rightPort95_inj (G : CubicMultiGraph V E) (S : Finset V)
    (P : Fin 3 ≃ {e : E // e ∈ cutEdges G S}) :
    Function.Injective (rightPort95 G S P) := by
  intro i j he
  apply P.injective
  exact Subtype.ext (congrArg (fun e : CapEdge G (Finset.univ \ S) => e.val) he)

omit [Fintype V] [DecidableEq E] in
theorem leftPort95_star (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3)
    (P : Fin 3 ≃ {e : E // e ∈ cutEdges G S}) (f : CapEdge G S → Word95)
    (h : WordsAt95 (threeCutCap G S hc) f) : starAt95 (f ∘ leftPort95 G S P) := by
  have hi := leftPort95_inj G S P
  have hp (i : Fin 3) : Incident (threeCutCap G S hc) (leftPort95 G S P i) none :=
    (threeCutCap_port_incident G S hc _).mpr (P i).property
  exact h _ _ _ none (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)) (hp 0) (hp 1) (hp 2)

omit [DecidableEq E] in
theorem rightPort95_star (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3)
    (P : Fin 3 ≃ {e : E // e ∈ cutEdges G S}) (f : CapEdge G (Finset.univ \ S) → Word95)
    (h : WordsAt95 (threeCutCap G (Finset.univ \ S) (by rwa [cutEdges_complement])) f) :
    starAt95 (f ∘ rightPort95 G S P) := by
  have hi := rightPort95_inj G S P
  have hc' : (cutEdges G (Finset.univ \ S)).card = 3 := by rwa [cutEdges_complement]
  have hp (i : Fin 3) : Incident (threeCutCap G (Finset.univ \ S) hc') (rightPort95 G S P i) none := by
    apply (threeCutCap_port_incident G _ hc' _).mpr
    rw [cutEdges_complement]
    exact (P i).property
  exact h _ _ _ none (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)) (hp 0) (hp 1) (hp 2)

theorem glueWords95_orbit (G : CubicMultiGraph V E) (S : Finset V)
    (hc : (cutEdges G S).card = 3) (P : Fin 3 ≃ {e : E // e ∈ cutEdges G S})
    (f : CapEdge G S → Word95) (g : CapEdge G (Finset.univ \ S) → Word95)
    (hf : WordsAt95 (threeCutCap G S hc) f)
    (hg : WordsAt95 (threeCutCap G (Finset.univ \ S) (by rwa [cutEdges_complement])) g)
    (h : orbitKey95 (f ∘ leftPort95 G S P) = orbitKey95 (g ∘ rightPort95 G S P)) :
    AlternatingSeamCover G := by
  obtain ⟨s,p,q,hpq⟩ := (starAt95_orbit_iff _ _ (leftPort95_star G S hc P f hf)
    (rightPort95_star G S hc P g hg)).mp h
  let f' := fun e => permuteHalf95 p q (if s then halfSwitch95 (f e) else f e)
  have hf' : WordsAt95 (threeCutCap G S hc) f' := by
    intro a b c v hab hac hbc ha hb hh
    have hs := hf a b c v hab hac hbc ha hb hh
    cases s
    · exact star95_permuteHalf p q hs
    · exact star95_permuteHalf p q (star95_halfSwitch hs)
  apply glueWords95_asc G S hc f' g hf' hg
  intro e he
  obtain ⟨i,hi⟩ := P.surjective ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  have hl : leftPort95 G S P i = ⟨e,crosses_left_touch G S e he⟩ :=
    Subtype.ext (congrArg (fun e : {e : E // e ∈ cutEdges G S} => e.val) hi)
  have hr : rightPort95 G S P i = ⟨e,crosses_right_touch G S e he⟩ :=
    Subtype.ext (congrArg (fun e : {e : E // e ∈ cutEdges G S} => e.val) hi)
  rw [← hl,← hr]
  exact hpq i

end AlignedWordGluing95

section PortPermutation95
open scoped BigOperators

theorem starAt95_permutePorts (p : Equiv.Perm (Fin 3)) (w : Fin 3 → Word95)
    (h : starAt95 w) : starAt95 (w ∘ p) := by
  refine ⟨starAt95_valid w h (p 0),starAt95_valid w h (p 1),starAt95_valid w h (p 2),fun i => ?_,?_⟩
  · change bitNat95 (w (p 0) i.castSucc) + bitNat95 (w (p 1) i.castSucc) +
      bitNat95 (w (p 2) i.castSucc) = 1
    have hh := Equiv.sum_comp p (fun j => bitNat95 (w j i.castSucc))
    simpa [Fin.sum_univ_succ,add_assoc] using hh.trans (starAt95_slot w h i)
  · change (bitNat95 (fill95 (w (p 0))) + bitNat95 (fill95 (w (p 1))) +
      bitNat95 (fill95 (w (p 2)))) % 2 = 0
    have hh := Equiv.sum_comp p (fun j => bitNat95 (fill95 (w j)))
    have ht := h.2.2.2.2
    have he : bitNat95 (fill95 (w (p 0))) + bitNat95 (fill95 (w (p 1))) +
        bitNat95 (fill95 (w (p 2))) =
        bitNat95 (fill95 (w 0)) + bitNat95 (fill95 (w 1)) + bitNat95 (fill95 (w 2)) := by
      simpa [Fin.sum_univ_succ,add_assoc] using hh
    rw [he]
    exact ht

end PortPermutation95

theorem valid95_word_count :
    (Finset.univ.filter fun w : Word95 => valid95 w).card = 24 := by decide

set_option maxHeartbeats 1200000 in
/-- The six disjoint matching columns and the even seventh column
are precisely XOR 63. Weight two prevents a triple-hit column. -/
theorem star95_xor63_iff (a b c : Word95) :
    star95 a b c ↔ valid95 a ∧ valid95 b ∧ valid95 c ∧
      (fun i => ((a i ^^ b i) ^^ c i)) = decode95 63 := by
  have hbit : ∀ x y z : Bool, ((x ^^ y) ^^ z) = true ↔
      (bitNat95 x + bitNat95 y + bitNat95 z) % 2 = 1 := by decide
  have hlast : ∀ x y z : Bool, ((x ^^ y) ^^ z) = false ↔
      (bitNat95 x + bitNat95 y + bitNat95 z) % 2 = 0 := by decide
  have hmask : ∀ i : Fin 6, decode95 63 i.castSucc = true := by decide
  constructor
  · rintro ⟨ha,hb,hc,h,hf⟩
    refine ⟨ha,hb,hc,?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact (hlast _ _ _).mpr hf
    · exact ((hbit _ _ _).mpr (by rw [h])).trans (hmask j).symm
  · rintro ⟨ha,hb,hc,hm⟩
    refine ⟨ha,hb,hc,?_,(hlast _ _ _).mp (congrFun hm 6)⟩
    have pos (i : Fin 6) :
        1 ≤ bitNat95 (a i.castSucc) + bitNat95 (b i.castSucc) + bitNat95 (c i.castSucc) := by
      have h := (hbit (a i.castSucc) (b i.castSucc) (c i.castSucc)).mp
        ((congrFun hm i.castSucc).trans (hmask i))
      omega
    have p0 : 1 ≤ bitNat95 (a 0) + bitNat95 (b 0) + bitNat95 (c 0) := pos 0
    have p1 : 1 ≤ bitNat95 (a 1) + bitNat95 (b 1) + bitNat95 (c 1) := pos 1
    have p2 : 1 ≤ bitNat95 (a 2) + bitNat95 (b 2) + bitNat95 (c 2) := pos 2
    have p3 : 1 ≤ bitNat95 (a 3) + bitNat95 (b 3) + bitNat95 (c 3) := pos 3
    have p4 : 1 ≤ bitNat95 (a 4) + bitNat95 (b 4) + bitNat95 (c 4) := pos 4
    have p5 : 1 ≤ bitNat95 (a 5) + bitNat95 (b 5) + bitNat95 (c 5) := pos 5
    have h1 := ha.1
    have h2 := hb.1
    have h3 := hc.1
    simp only [frontCount95,backCount95] at h1 h2 h3
    intro i
    fin_cases i
    · change bitNat95 (a 0) + bitNat95 (b 0) + bitNat95 (c 0) = 1
      omega
    · change bitNat95 (a 1) + bitNat95 (b 1) + bitNat95 (c 1) = 1
      omega
    · change bitNat95 (a 2) + bitNat95 (b 2) + bitNat95 (c 2) = 1
      omega
    · change bitNat95 (a 3) + bitNat95 (b 3) + bitNat95 (c 3) = 1
      omega
    · change bitNat95 (a 4) + bitNat95 (b 4) + bitNat95 (c 4) = 1
      omega
    · change bitNat95 (a 5) + bitNat95 (b 5) + bitNat95 (c 5) = 1
      omega


section Poles95
open Finset

/-- Five loose edges with ordered endpoints, in addition to the internal edges. -/
structure Pole95 where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  [dv : DecidableEq V]
  [de : DecidableEq E]
  s : E → V
  t : E → V
  leg : Fin 5 → V
  diff : ∀ e, s e ≠ t e

attribute [instance] Pole95.fv Pole95.fe Pole95.dv Pole95.de

def mass95 (P : Pole95) (v : P.V) (f : P.E → ℕ) (w : Fin 5 → ℕ) : ℕ :=
  (∑ e, if P.s e = v ∨ P.t e = v then f e else 0) +
  ∑ i, if P.leg i = v then w i else 0

/-- Testing against all weights preserves multiplicities even for repeated labels. -/
def Decor95 (P : Pole95) (w : Fin 5 → Word95) : Prop :=
  ∃ d : P.E → Word95, ∀ v, ∃ a b c, star95 a b c ∧
    ∀ g : Word95 → ℕ, mass95 P v (g ∘ d) (g ∘ w) = g a + g b + g c

theorem decor_map95 {P : Pole95} {w : Fin 5 → Word95} (h : Decor95 P w)
    (r : Word95 → Word95) (hr : ∀ a b c, star95 a b c → star95 (r a) (r b) (r c)) :
    Decor95 P (r ∘ w) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨r ∘ d,fun v => ?_⟩
  obtain ⟨a,b,c,hs,he⟩ := hd v
  exact ⟨_,_,_,hr a b c hs,fun g => he (g ∘ r)⟩

abbrev sumPole95 (P Q : Pole95) : Pole95 where
  V := P.V ⊕ Q.V ⊕ Unit
  E := P.E ⊕ Q.E ⊕ Fin 4
  s := Sum.elim (Sum.inl ∘ P.s) (Sum.elim (Sum.inr ∘ Sum.inl ∘ Q.s)
    ![.inl (P.leg 4),.inl (P.leg 3),.inl (P.leg 2),.inr (.inl (Q.leg 2))])
  t := Sum.elim (Sum.inl ∘ P.t) (Sum.elim (Sum.inr ∘ Sum.inl ∘ Q.t)
    ![.inr (.inl (Q.leg 0)),.inr (.inl (Q.leg 1)),.inr (.inr ()),.inr (.inr ())])
  leg := ![.inl (P.leg 0),.inl (P.leg 1),.inr (.inr ()),.inr (.inl (Q.leg 3)),.inr (.inl (Q.leg 4))]
  diff := by
    rintro (e|e|i)
    · simp [P.diff]
    · simp [Q.diff]
    · fin_cases i <;> simp

variable {α : Type}

def sumLabel95 (P Q : Pole95) (d : P.E → α) (f : Q.E → α) (x : Fin 5 → α)
    (y : Fin 5 → α) : (sumPole95 P Q).E → α :=
  Sum.elim d (Sum.elim f ![x 4,x 3,x 2,y 2])

def sumWord95 (x y : Fin 5 → α) (m : α) : Fin 5 → α := ![x 0,x 1,m,y 3,y 4]

theorem sum_left95 (P Q : Pole95) (d : P.E → α) (f : Q.E → α) (x y : Fin 5 → α)
    (m : α) (v : P.V) (g : α → ℕ) :
    mass95 (sumPole95 P Q) (.inl v) (g ∘ sumLabel95 P Q d f x y) (g ∘ sumWord95 x y m) =
      mass95 P v (g ∘ d) (g ∘ x) := by
  rw [mass95,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [mass95,sumLabel95,sumWord95,sumPole95,Fin.sum_univ_succ]
  omega

theorem sum_right95 (P Q : Pole95) (d : P.E → α) (f : Q.E → α) (x y : Fin 5 → α)
    (m : α) (v : Q.V) (g : α → ℕ) (h₀ : x 4 = y 0) (h₁ : x 3 = y 1) :
    mass95 (sumPole95 P Q) (.inr (.inl v)) (g ∘ sumLabel95 P Q d f x y) (g ∘ sumWord95 x y m) =
      mass95 Q v (g ∘ f) (g ∘ y) := by
  rw [mass95,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [mass95,sumLabel95,sumWord95,sumPole95,Fin.sum_univ_succ,h₀,h₁]
  omega

theorem sum_center95 (P Q : Pole95) (d : P.E → α) (f : Q.E → α) (x y : Fin 5 → α)
    (m : α) (g : α → ℕ) :
    mass95 (sumPole95 P Q) (.inr (.inr ())) (g ∘ sumLabel95 P Q d f x y) (g ∘ sumWord95 x y m) =
      g (x 2) + g (y 2) + g m := by
  rw [mass95,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [sumLabel95,sumWord95,sumPole95,Fin.sum_univ_succ,add_assoc]

theorem decor_sum95 {P Q : Pole95} {x y : Fin 5 → Word95} {m : Word95}
    (hx : Decor95 P x) (hy : Decor95 Q y) (h₀ : x 4 = y 0) (h₁ : x 3 = y 1)
    (h : star95 (x 2) (y 2) m) : Decor95 (sumPole95 P Q) (sumWord95 x y m) := by
  obtain ⟨d,hd⟩ := hx
  obtain ⟨f,hf⟩ := hy
  refine ⟨sumLabel95 P Q d f x y,?_⟩
  rintro (v|v|⟨⟩)
  · obtain ⟨a,b,c,hs,he⟩ := hd v
    exact ⟨_,_,_,hs,fun g => (sum_left95 P Q d f x y m v g).trans (he g)⟩
  · obtain ⟨a,b,c,hs,he⟩ := hf v
    exact ⟨_,_,_,hs,fun g => (sum_right95 P Q d f x y m v g h₀ h₁).trans (he g)⟩
  · exact ⟨_,_,_,h,sum_center95 P Q d f x y m⟩

abbrev Ends95 (P Q : Pole95) := P.V ⊕ Q.V
abbrev Wires95 (P Q : Pole95) := P.E ⊕ Q.E ⊕ Fin 5
def start95 (P Q : Pole95) : Wires95 P Q → Ends95 P Q :=
  Sum.elim (Sum.inl ∘ P.s) (Sum.elim (Sum.inr ∘ Q.s) (Sum.inl ∘ P.leg))
def stop95 (P Q : Pole95) : Wires95 P Q → Ends95 P Q :=
  Sum.elim (Sum.inl ∘ P.t) (Sum.elim (Sum.inr ∘ Q.t) (Sum.inr ∘ Q.leg ∘ Fin.rev))

def traffic95 (P Q : Pole95) (v : Ends95 P Q) (d : Wires95 P Q → ℕ) :=
  ∑ e, if start95 P Q e = v ∨ stop95 P Q e = v then d e else 0

theorem traffic_left95 (P Q : Pole95) (v : P.V) (d : Wires95 P Q → ℕ) :
    traffic95 P Q (.inl v) d =
      mass95 P v (fun e => d (.inl e)) (fun i => d (.inr (.inr i))) := by
  simp [traffic95,mass95,start95,stop95,Fintype.sum_sum_type]

theorem traffic_right95 (P Q : Pole95) (v : Q.V) (d : Wires95 P Q → ℕ) :
    traffic95 P Q (.inr v) d =
      mass95 Q v (fun e => d (.inr (.inl e))) (fun i => d (.inr (.inr i.rev))) := by
  simp [traffic95,mass95,start95,stop95,Fintype.sum_sum_type]
  apply Fintype.sum_equiv Fin.revPerm
  intro i; simp

def OpenCubic95 (P : Pole95) : Prop := ∀ v, mass95 P v (fun _ => 1) (fun _ => 1) = 3

theorem decor_degree95 {P : Pole95} {x : Fin 5 → Word95} (h : Decor95 P x) :
    OpenCubic95 P := by
  obtain ⟨_,hd⟩ := h
  intro v
  obtain ⟨_,_,_,_,he⟩ := hd v
  exact he (fun _ => 1)

def fuse95 (P Q : Pole95) (hp : OpenCubic95 P) (hq : OpenCubic95 Q) :
    CubicMultiGraph (Ends95 P Q) (Wires95 P Q) where
  src := start95 P Q
  tgt := stop95 P Q
  loopless := by
    rintro (e|e|i) <;> simp [start95,stop95,P.diff,Q.diff]
  degree := by
    intro v
    rw [card_filter]
    change traffic95 P Q v (fun _ => 1) = 3
    rcases v with v|v
    · rw [traffic_left95]; exact hp v
    · rw [traffic_right95]; exact hq v

theorem star_weight95 (x y z a b c : Word95) (hs : star95 a b c)
    (h : ∀ g : Word95 → ℕ, g x + g y + g z = g a + g b + g c) : star95 x y z := by
  have hw := h (fun w => if valid95 w then 0 else 1)
  simp [hs.1,hs.2.1,hs.2.2.1] at hw
  have hx : valid95 x := by by_contra hn; simp [hn] at hw
  have hy : valid95 y := by by_contra hn; simp [hn] at hw
  have hz : valid95 z := by by_contra hn; simp [hn] at hw
  refine ⟨hx,hy,hz,fun i => ?_,?_⟩
  · exact (h (fun w => bitNat95 (w i.castSucc))).trans (hs.2.2.2.1 i)
  · rw [h (fun w => bitNat95 (fill95 w))]
    exact hs.2.2.2.2

/-- Soundness for any two five-poles and any ordered wiring, expressed
by presenting the second boundary in reverse order. -/
theorem fusion_sound95 {P Q : Pole95} (hp : OpenCubic95 P) (hq : OpenCubic95 Q)
    {x y : Fin 5 → Word95} (hx : Decor95 P x) (hy : Decor95 Q y)
    (h : ∀ i, x i.rev = y i) : AlternatingSeamCover (fuse95 P Q hp hq) := by
  obtain ⟨d,hd⟩ := hx
  obtain ⟨f,hf⟩ := hy
  let l : Wires95 P Q → Word95 := Sum.elim d (Sum.elim f x)
  apply words_asc95
  refine ⟨l,?_⟩
  intro a b c v ab ac bc ia ib ic
  have hw (g : Word95 → ℕ) :
      g (l a) + g (l b) + g (l c) = traffic95 P Q v (g ∘ l) := by
    have hs := word_star_set95 _ _ _ _ _ ab ac bc ia ib ic
    have he := word_star_sum95 _ _ a b c ab ac bc hs (g ∘ l)
    rw [st93,sum_filter] at he
    exact he.symm
  rcases v with v|v
  · obtain ⟨r,s,t,hs,he⟩ := hd v
    apply star_weight95 _ _ _ _ _ _ hs
    intro g
    rw [hw,traffic_left95]
    exact he g
  · obtain ⟨r,s,t,hs,he⟩ := hf v
    apply star_weight95 _ _ _ _ _ _ hs
    intro g
    rw [hw,traffic_right95]
    change mass95 Q v (g ∘ f) (fun i => g (x i.rev)) = _
    simp_rw [h]
    exact he g


abbrev fZero95 : Pole95 where
  V := Fin 11
  E := Fin 14
  s := ![1,1,2,2,3,4,4,5,5,6,0,9,0,10]
  t := ![2,6,3,7,8,6,7,7,8,8,9,1,10,5]
  leg := ![9,10,0,3,4]
  diff := by decide

def rows95 (f : Fin 14 → α) (w : Fin 5 → α) : Fin 11 → α × α × α :=
  ![(f 10,f 12,w 2),
    (f 0,f 1,f 11),
    (f 0,f 2,f 3),
    (f 2,f 4,w 3),
    (f 5,f 6,w 4),
    (f 7,f 8,f 13),
    (f 1,f 5,f 9),
    (f 3,f 6,f 7),
    (f 4,f 8,f 9),
    (f 10,f 11,w 0),
    (f 12,f 13,w 1)]

set_option maxHeartbeats 4000000 in
theorem fZero_mass95 (f : Fin 14 → α) (w : Fin 5 → α) (g : α → ℕ) (i : Fin 11) :
    mass95 fZero95 i (g ∘ f) (g ∘ w) =
      g (rows95 f w i).1 + g (rows95 f w i).2.1 + g (rows95 f w i).2.2 := by
  rw [mass95, Fin.sum_univ_succ]
  fin_cases i <;> simp [fZero95,rows95,Fin.sum_univ_succ,add_assoc]

def seeds95 : Fin 5 → Fin 5 → Word95 :=
  ![![decode95 3,decode95 76,decode95 5,decode95 5,decode95 112],
    ![decode95 3,decode95 76,decode95 5,decode95 112,decode95 5],
    ![decode95 3,decode95 76,decode95 73,decode95 81,decode95 104],
    ![decode95 3,decode95 88,decode95 3,decode95 97,decode95 6],
    ![decode95 3,decode95 88,decode95 88,decode95 76,decode95 112]]

def interiors95 : Fin 5 → Fin 14 → Word95 :=
  ![![decode95 3,decode95 104,decode95 88,decode95 100,decode95 98,decode95 6,decode95 73,decode95 18,decode95 12,decode95 81,decode95 104,decode95 84,decode95 82,decode95 33],
    ![decode95 88,decode95 3,decode95 6,decode95 97,decode95 73,decode95 104,decode95 82,decode95 12,decode95 34,decode95 84,decode95 88,decode95 100,decode95 98,decode95 17],
    ![decode95 5,decode95 98,decode95 74,decode95 112,decode95 36,decode95 84,decode95 3,decode95 76,decode95 18,decode95 9,decode95 100,decode95 88,decode95 18,decode95 97],
    ![decode95 17,decode95 74,decode95 12,decode95 34,decode95 82,decode95 112,decode95 73,decode95 84,decode95 104,decode95 5,decode95 88,decode95 100,decode95 100,decode95 3],
    ![decode95 6,decode95 97,decode95 81,decode95 104,decode95 34,decode95 74,decode95 5,decode95 82,decode95 9,decode95 20,decode95 100,decode95 88,decode95 3,decode95 100]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fZero_table95 : ∀ j : Fin 5, ∀ i : Fin 11,
    let r := rows95 (interiors95 j) (seeds95 j) i
    star95 r.1 r.2.1 r.2.2 := by
  decide +kernel

theorem fZero_decor95 (j : Fin 5) : Decor95 fZero95 (seeds95 j) := by
  refine ⟨interiors95 j,fun v => ?_⟩
  change Fin 11 at v
  exact ⟨_,_,_,fZero_table95 j v,fun g => fZero_mass95 _ _ g v⟩



def Rich95 (P : Pole95) : Prop := ∀ j, Decor95 P (seeds95 j)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem derive95_0 {P : Pole95} (h : Rich95 P) : Decor95 P ![decode95 3,decode95 76,decode95 74,decode95 98,decode95 88] := by
  have h' := decor_map95 (decor_map95 (h 2) swap01_95 (fun _ _ _ => star95_swap01)) swap45_95 (fun _ _ _ => star95_swap45)
  convert h' using 1
  funext a b
  revert a b
  decide +kernel

theorem derive95_1 {P : Pole95} (h : Rich95 P) : Decor95 P ![decode95 88,decode95 98,decode95 112,decode95 5,decode95 112] := by
  have h' := decor_map95 (decor_map95 (decor_map95 (h 1) swap01_95 (fun _ _ _ => star95_swap01)) swap34_95 (fun _ _ _ => star95_swap34)) halfSwitch95 (fun _ _ _ => star95_halfSwitch)
  convert h' using 1
  funext a b
  revert a b
  decide +kernel

theorem derive95_2 {P : Pole95} (h : Rich95 P) : Decor95 P ![decode95 88,decode95 98,decode95 112,decode95 112,decode95 5] := by
  have h' := decor_map95 (decor_map95 (decor_map95 (h 0) swap01_95 (fun _ _ _ => star95_swap01)) swap34_95 (fun _ _ _ => star95_swap34)) halfSwitch95 (fun _ _ _ => star95_halfSwitch)
  convert h' using 1
  funext a b
  revert a b
  decide +kernel

theorem derive95_3 {P : Pole95} (h : Rich95 P) : Decor95 P ![decode95 3,decode95 76,decode95 6,decode95 6,decode95 112] := by
  have h' := decor_map95 (h 0) swap01_95 (fun _ _ _ => star95_swap01)
  convert h' using 1
  funext a b
  revert a b
  decide +kernel

theorem derive95_4 {P : Pole95} (h : Rich95 P) : Decor95 P ![decode95 112,decode95 6,decode95 112,decode95 81,decode95 104] := by
  have h' := decor_map95 (decor_map95 (decor_map95 (decor_map95 (decor_map95 (h 3) swap12_95 (fun _ _ _ => star95_swap12)) swap01_95 (fun _ _ _ => star95_swap01)) swap45_95 (fun _ _ _ => star95_swap45)) swap34_95 (fun _ _ _ => star95_swap34)) halfSwitch95 (fun _ _ _ => star95_halfSwitch)
  convert h' using 1
  funext a b
  revert a b
  decide +kernel

theorem derive95_5 {P : Pole95} (h : Rich95 P) : Decor95 P ![decode95 3,decode95 88,decode95 88,decode95 84,decode95 104] := by
  have h' := decor_map95 (h 4) swap34_95 (fun _ _ _ => star95_swap34)
  convert h' using 1
  funext a b
  revert a b
  decide +kernel

theorem derive95_6 {P : Pole95} (h : Rich95 P) : Decor95 P ![decode95 104,decode95 84,decode95 100,decode95 97,decode95 6] := by
  have h' := decor_map95 (decor_map95 (decor_map95 (decor_map95 (decor_map95 (h 2) swap01_95 (fun _ _ _ => star95_swap01)) swap12_95 (fun _ _ _ => star95_swap12)) swap34_95 (fun _ _ _ => star95_swap34)) swap45_95 (fun _ _ _ => star95_swap45)) halfSwitch95 (fun _ _ _ => star95_halfSwitch)
  convert h' using 1
  funext a b
  revert a b
  decide +kernel

theorem derive95_7 {P : Pole95} (h : Rich95 P) : Decor95 P ![decode95 3,decode95 88,decode95 3,decode95 98,decode95 5] := by
  have h' := decor_map95 (h 3) swap01_95 (fun _ _ _ => star95_swap01)
  convert h' using 1
  funext a b
  revert a b
  decide +kernel

theorem derive95_8 {P : Pole95} (h : Rich95 P) : Decor95 P ![decode95 5,decode95 98,decode95 100,decode95 76,decode95 112] := by
  have h' := decor_map95 (decor_map95 (decor_map95 (decor_map95 (h 2) swap01_95 (fun _ _ _ => star95_swap01)) swap12_95 (fun _ _ _ => star95_swap12)) swap34_95 (fun _ _ _ => star95_swap34)) swap45_95 (fun _ _ _ => star95_swap45)
  convert h' using 1
  funext a b
  revert a b
  decide +kernel

theorem derive95_9 {P : Pole95} (h : Rich95 P) : Decor95 P ![decode95 112,decode95 5,decode95 5,decode95 76,decode95 3] := by
  have h' := decor_map95 (decor_map95 (decor_map95 (decor_map95 (decor_map95 (h 4) swap12_95 (fun _ _ _ => star95_swap12)) swap01_95 (fun _ _ _ => star95_swap01)) swap34_95 (fun _ _ _ => star95_swap34)) swap45_95 (fun _ _ _ => star95_swap45)) halfSwitch95 (fun _ _ _ => star95_halfSwitch)
  convert h' using 1
  funext a b
  revert a b
  decide +kernel

theorem rich_sum95 {P Q : Pole95} (hp : Rich95 P) (hq : Rich95 Q) :
    Rich95 (sumPole95 P Q) := by
  intro j
  fin_cases j
  · have hh := decor_sum95 (m := decode95 5) (derive95_0 hp) (derive95_1 hq)
      (by rfl) (by rfl) (by decide +kernel)
    exact hh
  · have hh := decor_sum95 (m := decode95 5) (derive95_0 hp) (derive95_2 hq)
      (by rfl) (by rfl) (by decide +kernel)
    exact hh
  · have hh := decor_sum95 (m := decode95 73) (derive95_3 hp) (derive95_4 hq)
      (by rfl) (by rfl) (by decide +kernel)
    exact hh
  · have hh := decor_sum95 (m := decode95 3) (derive95_5 hp) (derive95_6 hq)
      (by rfl) (by rfl) (by decide +kernel)
    exact hh
  · have hh := decor_sum95 (m := decode95 88) (derive95_7 hp) (derive95_8 hq)
      (by rfl) (by rfl) (by decide +kernel)
    exact hh

theorem rich_cubic95 {P : Pole95} (h : Rich95 P) : OpenCubic95 P := decor_degree95 (h 0)

theorem rich_fusion95 {P Q : Pole95} (hp : Rich95 P) (hq : Rich95 Q) :
    AlternatingSeamCover (fuse95 P Q (rich_cubic95 hp) (rich_cubic95 hq)) := by
  apply fusion_sound95 _ _ (hp 0) (derive95_9 hq)
  intro i
  fin_cases i <;> rfl

inductive Tree95
  | leaf
  | fork (l r : Tree95)

def fragment95 : Tree95 → Pole95
  | .leaf => fZero95
  | .fork l r => sumPole95 (fragment95 l) (fragment95 r)

theorem rich_tree95 (t : Tree95) : Rich95 (fragment95 t) := by
  induction t with
  | leaf => exact fZero_decor95
  | fork l r hl hr => exact rich_sum95 hl hr

def treelike95 (l r : Tree95) :=
  fuse95 (fragment95 l) (fragment95 r) (rich_cubic95 (rich_tree95 l)) (rich_cubic95 (rich_tree95 r))

theorem treelike_asc95 (l r : Tree95) : AlternatingSeamCover (treelike95 l r) :=
  rich_fusion95 (rich_tree95 l) (rich_tree95 r)


def TaitTrip95 (a b c : Fin 3) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c
theorem tsum95 (a b c : Fin 3) (h : TaitTrip95 a b c) :
    a.val + b.val + c.val = 3 := by
  unfold TaitTrip95 at h
  omega
def third95 (a b : Fin 3) : Fin 3 :=
  ⟨(3 - a.val - b.val) % 3, Nat.mod_lt _ (by decide)⟩
theorem third_eq95 (a b c : Fin 3) (h : TaitTrip95 a b c) :
    c = third95 a b := by
  have hs := tsum95 a b c h
  apply Fin.ext
  unfold third95
  dsimp
  omega
theorem third_swap95 (a b c : Fin 3) (h : TaitTrip95 a b c) :
    b = third95 a c := by
  apply third_eq95
  exact ⟨h.2.1,h.1,Ne.symm h.2.2⟩

set_option maxHeartbeats 5000000 in
theorem f0_tait_normtable95 : ∀ a0 a1 a2 a6 a10 a12 : Fin 3,
    let a8 : Fin 3 := 0
    let a9 : Fin 3 := 1
    let a16 := third95 a10 a12
    let a11 := third95 a0 a1
    let a3 := third95 a0 a2
    let a5 := third95 a1 a9
    let a7 := third95 a3 a6
    let a4 := third95 a8 a9
    let a14 := third95 a10 a11
    let a17 := third95 a2 a4
    let a18 := third95 a5 a6
    let a13 := third95 a7 a8
    let a15 := third95 a12 a13
    (TaitTrip95 a10 a12 a16 ∧ TaitTrip95 a0 a1 a11 ∧ TaitTrip95 a0 a2 a3 ∧ TaitTrip95 a2 a4 a17 ∧ TaitTrip95 a5 a6 a18 ∧ TaitTrip95 a7 a8 a13 ∧ TaitTrip95 a1 a5 a9 ∧ TaitTrip95 a3 a6 a7 ∧ TaitTrip95 a4 a8 a9 ∧ TaitTrip95 a10 a11 a14 ∧ TaitTrip95 a12 a13 a15) →
    a17 = a18 ∧ a14 ≠ a15 := by
  unfold TaitTrip95
  dsimp only
  intro a0 a1 a2 a6 a10 a12
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a6 <;> fin_cases a10 <;> fin_cases a12 <;> decide
set_option maxHeartbeats 5000000 in
theorem f0_tait_norm95 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : Fin 3)
    (ha8 : a8 = 0) (ha9 : a9 = 1)
    (h0 : TaitTrip95 a10 a12 a16)
    (h1 : TaitTrip95 a0 a1 a11)
    (h2 : TaitTrip95 a0 a2 a3)
    (h3 : TaitTrip95 a2 a4 a17)
    (h4 : TaitTrip95 a5 a6 a18)
    (h5 : TaitTrip95 a7 a8 a13)
    (h6 : TaitTrip95 a1 a5 a9)
    (h7 : TaitTrip95 a3 a6 a7)
    (h8 : TaitTrip95 a4 a8 a9)
    (h9 : TaitTrip95 a10 a11 a14)
    (h10 : TaitTrip95 a12 a13 a15) :
    a17 = a18 ∧ a14 ≠ a15 := by
  subst a8
  subst a9
  have e16 : a16 = third95 a10 a12 := third_eq95 _ _ _ ⟨h0.1,h0.2.1,h0.2.2⟩
  have e11 : a11 = third95 a0 a1 := third_eq95 _ _ _ ⟨h1.1,h1.2.1,h1.2.2⟩
  have e3 : a3 = third95 a0 a2 := third_eq95 _ _ _ ⟨h2.1,h2.2.1,h2.2.2⟩
  have e5 : a5 = third95 a1 1 := third_eq95 _ _ _ ⟨h6.2.1,h6.1,(Ne.symm h6.2.2)⟩
  have e7 : a7 = third95 a3 a6 := third_eq95 _ _ _ ⟨h7.1,h7.2.1,h7.2.2⟩
  have e4 : a4 = third95 0 1 := third_eq95 _ _ _ ⟨h8.2.2,(Ne.symm h8.1),(Ne.symm h8.2.1)⟩
  have e14 : a14 = third95 a10 a11 := third_eq95 _ _ _ ⟨h9.1,h9.2.1,h9.2.2⟩
  have e17 : a17 = third95 a2 a4 := third_eq95 _ _ _ ⟨h3.1,h3.2.1,h3.2.2⟩
  have e18 : a18 = third95 a5 a6 := third_eq95 _ _ _ ⟨h4.1,h4.2.1,h4.2.2⟩
  have e13 : a13 = third95 a7 0 := third_eq95 _ _ _ ⟨h5.1,h5.2.1,h5.2.2⟩
  have e15 : a15 = third95 a12 a13 := third_eq95 _ _ _ ⟨h10.1,h10.2.1,h10.2.2⟩
  have aux := f0_tait_normtable95 a0 a1 a2 a6 a10 a12
  dsimp only at aux
  rw [← e16] at aux
  rw [← e11] at aux
  rw [← e3] at aux
  rw [← e5] at aux
  rw [← e7] at aux
  rw [← e4] at aux
  rw [← e14] at aux
  rw [← e17] at aux
  rw [← e18] at aux
  rw [← e13] at aux
  rw [← e15] at aux
  exact aux ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩

def relabelTait95 (a b c : Fin 3) : Fin 3 :=
  if c=a then 0 else if c=b then 1 else 2
theorem relabelTait_inj95 (a b : Fin 3) (h : a ≠ b) :
    Function.Injective (relabelTait95 a b) := by
  revert a b
  unfold Function.Injective
  decide +kernel

theorem relabelTait_trip95 (a b : Fin 3) (h : a ≠ b) (x y z : Fin 3)
    (ht : TaitTrip95 x y z) :
    TaitTrip95 (relabelTait95 a b x) (relabelTait95 a b y) (relabelTait95 a b z) := by
  exact ⟨fun e => ht.1 (relabelTait_inj95 a b h e),
    fun e => ht.2.1 (relabelTait_inj95 a b h e),
    fun e => ht.2.2 (relabelTait_inj95 a b h e)⟩
set_option maxHeartbeats 5000000 in
theorem f0_tait95 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : Fin 3)
    (h0 : TaitTrip95 a10 a12 a16)
    (h1 : TaitTrip95 a0 a1 a11)
    (h2 : TaitTrip95 a0 a2 a3)
    (h3 : TaitTrip95 a2 a4 a17)
    (h4 : TaitTrip95 a5 a6 a18)
    (h5 : TaitTrip95 a7 a8 a13)
    (h6 : TaitTrip95 a1 a5 a9)
    (h7 : TaitTrip95 a3 a6 a7)
    (h8 : TaitTrip95 a4 a8 a9)
    (h9 : TaitTrip95 a10 a11 a14)
    (h10 : TaitTrip95 a12 a13 a15) :
    a17 = a18 ∧ a14 ≠ a15 := by
  let f := relabelTait95 a8 a9
  have hn : a8 ≠ a9 := h8.2.2
  have hzero : f a8 = 0 := by simp [f,relabelTait95]
  have hone : f a9 = 1 := by simp [f,relabelTait95,Ne.symm hn]
  have hz := f0_tait_norm95 (f a0) (f a1) (f a2) (f a3) (f a4) (f a5) (f a6) (f a7) (f a8) (f a9) (f a10) (f a11) (f a12) (f a13) (f a14) (f a15) (f a16) (f a17) (f a18) hzero hone
    (relabelTait_trip95 a8 a9 hn _ _ _ h0)
    (relabelTait_trip95 a8 a9 hn _ _ _ h1)
    (relabelTait_trip95 a8 a9 hn _ _ _ h2)
    (relabelTait_trip95 a8 a9 hn _ _ _ h3)
    (relabelTait_trip95 a8 a9 hn _ _ _ h4)
    (relabelTait_trip95 a8 a9 hn _ _ _ h5)
    (relabelTait_trip95 a8 a9 hn _ _ _ h6)
    (relabelTait_trip95 a8 a9 hn _ _ _ h7)
    (relabelTait_trip95 a8 a9 hn _ _ _ h8)
    (relabelTait_trip95 a8 a9 hn _ _ _ h9)
    (relabelTait_trip95 a8 a9 hn _ _ _ h10)
  exact ⟨relabelTait_inj95 a8 a9 hn hz.1,fun h => hz.2 (congrArg f h)⟩


def single95 (i j : Fin 3) : ℕ := if j = i then 1 else 0

def OpenTait95 (P : Pole95) (w : Fin 5 → Fin 3) : Prop :=
  ∃ d : P.E → Fin 3, ∀ v i, mass95 P v (single95 i ∘ d) (single95 i ∘ w) = 1

theorem counts_tait95 (a b c : Fin 3)
    (h : ∀ i, single95 i a + single95 i b + single95 i c = 1) : TaitTrip95 a b c := by
  unfold TaitTrip95
  revert h a b c
  decide

theorem fZero_ports95 (w : Fin 5 → Fin 3) (hw : OpenTait95 fZero95 w) :
    w 3 = w 4 ∧ w 0 ≠ w 1 := by
  obtain ⟨d,hd⟩ := hw
  change Fin 14 → Fin 3 at d
  have h (v : Fin 11) : TaitTrip95 (rows95 d w v).1 (rows95 d w v).2.1 (rows95 d w v).2.2 := by
    apply counts_tait95
    intro i
    exact (fZero_mass95 d w (single95 i) v).symm.trans (hd v i)
  exact f0_tait95 (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7) (d 8) (d 9)
    (d 10) (d 11) (d 12) (d 13) (w 0) (w 1) (w 2) (w 3) (w 4)
    (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10)

theorem split_tait95 (P Q : Pole95) (w : Fin 5 → Fin 3) (hw : OpenTait95 (sumPole95 P Q) w) :
    ∃ x y, OpenTait95 P x ∧ OpenTait95 Q y ∧ x 4 = y 0 ∧ x 3 = y 1 := by
  obtain ⟨f,hf⟩ := hw
  let a := fun e : P.E => f (.inl e)
  let b := fun e : Q.E => f (.inr (.inl e))
  let c := fun i : Fin 4 => f (.inr (.inr i))
  let x : Fin 5 → Fin 3 := ![w 0,w 1,c 2,c 1,c 0]
  let y : Fin 5 → Fin 3 := ![c 0,c 1,c 3,w 3,w 4]
  have he : sumLabel95 P Q a b x y = f := by
    funext e
    rcases e with e|e|i
    · rfl
    · rfl
    · fin_cases i <;> rfl
  have ht : sumWord95 x y (w 2) = w := by funext i; fin_cases i <;> rfl
  refine ⟨x,y,⟨a,fun v i => ?_⟩,⟨b,fun v i => ?_⟩,rfl,rfl⟩
  · rw [← sum_left95 P Q a b x y (w 2) v (single95 i),he,ht]
    exact hf _ _
  · rw [← sum_right95 P Q a b x y (w 2) v (single95 i) rfl rfl,he,ht]
    exact hf _ _

theorem tree_ports95 (l : Tree95) (w : Fin 5 → Fin 3) (h : OpenTait95 (fragment95 l) w) :
    w 3 = w 4 ∧ w 0 ≠ w 1 := by
  induction l generalizing w with
  | leaf => exact fZero_ports95 w h
  | fork l r hl hr =>
    obtain ⟨x,y,hx,hy,h0,h1⟩ := split_tait95 (fragment95 l) (fragment95 r) w h
    exact ((hr y hy).2 (h0.symm.trans ((hl x hx).1.symm.trans h1))).elim

theorem tree_nonTait95 (l r : Tree95) : ¬ ClassOne (treelike95 l r) := by
  intro hc
  obtain ⟨f,hf⟩ := classOne_taitColorable _ hc
  have h := seam_taitColoring_starTait94 _ f hf
  let P := fragment95 l
  let Q := fragment95 r
  let w : Fin 5 → Fin 3 := fun i => f (.inr (.inr i))
  have count (v : Ends95 P Q) (i : Fin 3) :
      traffic95 P Q v (single95 i ∘ f) = 1 := by
    have he := h v i
    rw [card_filter] at he
    unfold traffic95
    refine Eq.trans (sum_congr rfl ?_) he
    intro e _
    change (if Incident (treelike95 l r) e v then single95 i (f e) else 0) = _
    by_cases hh : Incident (treelike95 l r) e v <;> simp [hh,single95]
  have left : OpenTait95 P w := by
    refine ⟨fun e => f (.inl e),fun v i => ?_⟩
    exact (traffic_left95 P Q v (single95 i ∘ f)).symm.trans (count _ i)
  have right : OpenTait95 Q (w ∘ Fin.rev) := by
    refine ⟨fun e => f (.inr (.inl e)),fun v i => ?_⟩
    exact (traffic_right95 P Q v (single95 i ∘ f)).symm.trans (count _ i)
  exact (tree_ports95 r _ right).2 (tree_ports95 l _ left).1.symm


/-- A cut of an open fragment sees only its internal edges here. -/
def expense95 (P : Pole95) (f : P.V → Bool) :=
  ∑ e, if f (P.s e) = f (P.t e) then 0 else 1

def Strong95 (P : Pole95) : Prop :=
  ∀ f : P.V → Bool,
    (expense95 P f < 2 → ∀ u v, f u = f v) ∧
    (expense95 P f < 3 → ∀ b, (∀ i, f (P.leg i) = b) → ∀ v, f v = b)

def cost95 (b c : Bool) : ℕ := if b = c then 0 else 1

theorem zero_cost95 {b c : Bool} (h : cost95 b c = 0) : b = c := by
  unfold cost95 at h
  split at h <;> simp_all

theorem uniform_cost95 (a b c : Bool)
    (h : cost95 a b + (cost95 a b + (cost95 a c + cost95 b c)) < 2) :
    a = c ∧ b = c := by
  revert a b c
  decide

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
theorem fZero_strong95 : Strong95 fZero95 := by
  unfold Strong95
  change ∀ f : Fin 11 → Bool,
    (expense95 fZero95 f < 2 → ∀ u v : Fin 11, f u = f v) ∧
    (expense95 fZero95 f < 3 → ∀ b, (∀ i, f (fZero95.leg i) = b) → ∀ v : Fin 11, f v = b)
  decide +kernel

theorem strong_sum95 {P Q : Pole95} (hp : Strong95 P) (hq : Strong95 Q) :
    Strong95 (sumPole95 P Q) := by
  intro f
  let x : P.V → Bool := fun v => f (.inl v)
  let y : Q.V → Bool := fun v => f (.inr (.inl v))
  let c : Bool := f (.inr (.inr ()))
  have he : expense95 (sumPole95 P Q) f =
      expense95 P x + (expense95 Q y +
      (cost95 (x (P.leg 4)) (y (Q.leg 0)) +
      (cost95 (x (P.leg 3)) (y (Q.leg 1)) +
      (cost95 (x (P.leg 2)) c + cost95 (y (Q.leg 2)) c)))) := by
    rw [expense95,Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [expense95,cost95,Fin.sum_univ_succ,x,y,c]
    rfl
  have simple (hx : expense95 P x < 2) (hy : expense95 Q y < 2)
      (u : expense95 (sumPole95 P Q) f < 2) : ∀ i, f i = c := by
    have a := (hp x).1 hx
    have b := (hq y).1 hy
    have h := uniform_cost95 (x (P.leg 2)) (y (Q.leg 2)) c (by
      rw [a (P.leg 4) (P.leg 2),a (P.leg 3) (P.leg 2),b (Q.leg 0) (Q.leg 2),
        b (Q.leg 1) (Q.leg 2)] at he
      omega)
    rintro (v|v|⟨⟩)
    · exact (a v _).trans h.1
    · exact (b v _).trans h.2
    · rfl
  constructor
  · intro u i j
    have h := simple (by omega) (by omega) u
    exact (h i).trans (h j).symm
  · intro u b ports
    have h0 : x (P.leg 0) = b := ports 0
    have h1 : x (P.leg 1) = b := ports 1
    have h2 : c = b := ports 2
    have h3 : y (Q.leg 3) = b := ports 3
    have h4 : y (Q.leg 4) = b := ports 4
    have xx : ∀ v, x v = b := by
      by_cases h : expense95 P x < 2
      · exact fun v => ((hp x).1 h v _).trans h0
      have yy (v) := ((hq y).1 (by omega) v _).trans h3
      apply (hp x).2 (by omega)
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact (zero_cost95 (b := x (P.leg 2)) (c := c) (by omega)).trans h2
      · exact (zero_cost95 (b := x (P.leg 3)) (c := y (Q.leg 1)) (by omega)).trans (yy _)
      · exact (zero_cost95 (b := x (P.leg 4)) (c := y (Q.leg 0)) (by omega)).trans (yy _)
    have yy : ∀ v, y v = b := by
      by_cases h : expense95 Q y < 2
      · exact fun v => ((hq y).1 h v _).trans h3
      apply (hq y).2 (by omega)
      intro i
      fin_cases i
      · exact (zero_cost95 (b := x (P.leg 4)) (c := y (Q.leg 0)) (by omega)).symm.trans (xx _)
      · exact (zero_cost95 (b := x (P.leg 3)) (c := y (Q.leg 1)) (by omega)).symm.trans (xx _)
      · exact (zero_cost95 (b := y (Q.leg 2)) (c := c) (by omega)).trans h2
      · exact h3
      · exact h4
    rintro (v|v|⟨⟩)
    · exact xx v
    · exact yy v
    · exact h2

theorem strong_tree95 (t : Tree95) : Strong95 (fragment95 t) := by
  induction t with
  | leaf => exact fZero_strong95
  | fork l r hl hr => exact strong_sum95 hl hr

theorem fuse_constant95 (P Q : Pole95) (hp : Strong95 P) (hq : Strong95 Q)
    (x : P.V → Bool) (y : Q.V → Bool)
    (h : expense95 P x + (expense95 Q y +
        ∑ i : Fin 5, cost95 (x (P.leg i)) (y (Q.leg i.rev))) < 3) :
    ∃ b, (∀ v, x v = b) ∧ (∀ v, y v = b) := by
  let m := ∑ i : Fin 5, cost95 (x (P.leg i)) (y (Q.leg i.rev))
  have eq (hz : m = 0) (i : Fin 5) : x (P.leg i) = y (Q.leg i.rev) := by
    apply zero_cost95
    exact Nat.eq_zero_of_le_zero ((single_le_sum (f := fun j : Fin 5 =>
      cost95 (x (P.leg j)) (y (Q.leg j.rev))) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (le_of_eq hz))
  change expense95 P x + (expense95 Q y + m) < 3 at h
  by_cases hx : expense95 P x < 2
  · have xx (v) := (hp x).1 hx v (P.leg 0)
    by_cases hy : expense95 Q y < 2
    · have yy (v) := (hq y).1 hy v (Q.leg 0)
      have same : x (P.leg 0) = y (Q.leg 0) := by
        by_contra hn
        have hm : m = 5 := by
          have hh (i : Fin 5) : cost95 (x (P.leg i)) (y (Q.leg i.rev)) = 1 := by
            rw [xx,yy]; simp [cost95,hn]
          simp [m,hh]
        omega
      exact ⟨_,xx,fun v => (yy v).trans same.symm⟩
    refine ⟨_,xx,(hq y).2 (by omega) _ ?_⟩
    intro i
    simpa using (eq (by omega) i.rev).symm.trans (xx _)
  · have yy (v) := (hq y).1 (by omega) v (Q.leg 0)
    exact ⟨_,(hp x).2 (by omega) _ (fun i => (eq (by omega) i).trans (yy _)),yy⟩

theorem tree_shore95 (l r : Tree95) (S : Finset (Ends95 (fragment95 l) (fragment95 r)))
    (h : (cutEdges (treelike95 l r) S).card < 3) :
    ∀ v w, v ∈ S ↔ w ∈ S := by
  let P := fragment95 l
  let Q := fragment95 r
  let x : P.V → Bool := fun v => decide (Sum.inl v ∈ S)
  let y : Q.V → Bool := fun v => decide (Sum.inr v ∈ S)
  have he : (cutEdges (treelike95 l r) S).card =
      expense95 P x + (expense95 Q y + ∑ i : Fin 5, cost95 (x (P.leg i)) (y (Q.leg i.rev))) := by
    rw [cut_weight94,Fintype.sum_sum_type,Fintype.sum_sum_type]
    rfl
  rw [he] at h
  obtain ⟨b,hx,hy⟩ := fuse_constant95 _ _ (strong_tree95 l) (strong_tree95 r) x y h
  have hv (v : Ends95 P Q) : decide (v ∈ S) = b := by
    rcases v with v|v
    · exact hx v
    · exact hy v
  intro v w
  simpa using (hv v).trans (hv w).symm

theorem tree_minCut95 (l r : Tree95) (S : Finset (Ends95 (fragment95 l) (fragment95 r)))
    (h : 0 < (cutEdges (treelike95 l r) S).card) :
    3 ≤ (cutEdges (treelike95 l r) S).card := by
  by_contra! hn
  obtain ⟨e,he⟩ := card_pos.mp h
  have hh := tree_shore95 l r S hn ((treelike95 l r).src e) ((treelike95 l r).tgt e)
  rcases (mem_filter.mp he).2 with ⟨a,b⟩|⟨a,b⟩
  · exact b (hh.mp a)
  · exact b (hh.mpr a)

theorem tree_connected95 (l r : Tree95) : SeamConnected (treelike95 l r) := by
  classical
  intro v w
  let G := treelike95 l r
  let S := univ.filter fun x => SeamReach G v x
  have hs : cutEdges G S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e h
    have step : seamAdj G (G.src e) (G.tgt e) := ⟨e,Or.inl ⟨rfl,rfl⟩⟩
    rcases (mem_filter.mp h).2 with ⟨a,b⟩|⟨a,b⟩
    · exact b (mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.tail (mem_filter.mp a).2 step⟩)
    · exact b (mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.tail (mem_filter.mp a).2
        (seamAdj_symm G step)⟩)
  have hv : v ∈ S := mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩
  exact (mem_filter.mp ((tree_shore95 l r S (by rw [hs,card_empty]; exact Nat.zero_lt_succ _) v w).mp hv)).2

def leaves95 : Tree95 → ℕ
  | .leaf => 1
  | .fork l r => leaves95 l + leaves95 r

theorem fragment_order95 (t : Tree95) :
    Fintype.card (fragment95 t).V + 1 = 12 * leaves95 t ∧ 0 < leaves95 t := by
  induction t with
  | leaf => exact ⟨by change Fintype.card (Fin 11) + 1 = 12; simp,by decide⟩
  | fork l r hl hr =>
    change Fintype.card ((fragment95 l).V ⊕ (fragment95 r).V ⊕ Unit) + 1 =
      12 * (leaves95 l + leaves95 r) ∧ 0 < leaves95 l + leaves95 r
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_unit]
    omega

theorem tree_order95 (l r : Tree95) :
    Fintype.card (Ends95 (fragment95 l) (fragment95 r)) + 2 =
      12 * (leaves95 l + leaves95 r) := by
  rw [Fintype.card_sum]
  have := fragment_order95 l
  have := fragment_order95 r
  omega

theorem tree_simple95 (l r : Tree95) : SeamSimple (treelike95 l r) := by
  apply seamSimple_of_largeCuts _ (tree_connected95 l r) _ (tree_minCut95 l r)
  have := tree_order95 l r
  have := fragment_order95 l
  have := fragment_order95 r
  omega

def comb95 : ℕ → Tree95
  | 0 => .leaf
  | n+1 => .fork .leaf (comb95 n)

theorem comb_leaves95 (n : ℕ) : leaves95 (comb95 n) = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [comb95,leaves95,ih,Nat.add_comm]


theorem treelike_bridgeless95 (l r : Tree95) : Bridgeless (treelike95 l r) := by
  obtain ⟨M,C,hM,_⟩ := treelike_asc95 l r
  exact bfCover_bridgeless _ _ hM

theorem treelike_reduced95 (l r : Tree95) :
    SeamConnected (treelike95 l r) ∧ SeamSimple (treelike95 l r) ∧
    Bridgeless (treelike95 l r) ∧
    (∀ S, 0 < (cutEdges (treelike95 l r) S).card → 3 ≤ (cutEdges (treelike95 l r) S).card) ∧
    ¬ ClassOne (treelike95 l r) ∧ AlternatingSeamCover (treelike95 l r) :=
  ⟨tree_connected95 l r, tree_simple95 l r, treelike_bridgeless95 l r,
    tree_minCut95 l r, tree_nonTait95 l r, treelike_asc95 l r⟩

theorem treelike_comb_order95 (n : ℕ) :
    Fintype.card (Ends95 (fragment95 (comb95 n)) (fragment95 .leaf)) = 12*n+22 := by
  have h := tree_order95 (comb95 n) .leaf
  rw [comb_leaves95,show leaves95 .leaf=1 from rfl] at h
  omega

end Poles95

section GeneralReduction95
open Finset
open scoped BigOperators

/-- Finite multigraph with labelled occurrences, including unrestricted loops. -/
structure GeneralGraph95 (V : Type u) (E : Type v) where
  src : E → V
  tgt : E → V

def generalCut95 (G : GeneralGraph95 V E) (S : Finset V) : Finset E :=
  univ.filter fun e => ¬(G.src e∈S ↔ G.tgt e∈S)

def GeneralBridgeless95 (G : GeneralGraph95 V E) : Prop :=
  ∀ S : Finset V, (generalCut95 G S).card ≠ 1

/-- Both incidences of a loop are retained as separate darts. -/
def owner95 (G : GeneralGraph95 V E) (d : E × Bool) : V :=
  if d.2 then G.tgt d.1 else G.src d.1

def GeneralEven95 (G : GeneralGraph95 V E) (A : Finset E) : Prop :=
  ∀ v, (univ.filter fun d : E × Bool => d.1∈A ∧ owner95 G d=v).card % 2=0

def GeneralCDC95 (G : GeneralGraph95 V E) (A : Fin 5 → Finset E) : Prop :=
  (∀ i, GeneralEven95 G (A i)) ∧ ∀ e, hits A e=2

def GeneralBridgelessFiveCDC : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : GeneralGraph95 V E), GeneralBridgeless95 G → ∃ A, GeneralCDC95 G A

abbrev Dart95 (E : Type v) := E × Bool
abbrev Fiber95 (G : GeneralGraph95 V E) (v : V) :=
  {d : Dart95 E // owner95 G d=v}

omit [Fintype V] in
theorem fiber_card_ge_two95 (G : GeneralGraph95 V E) (hb : GeneralBridgeless95 G)
    (d : Dart95 E) : 2 ≤ Fintype.card (Fiber95 G (owner95 G d)) := by
  by_contra hn
  have hall (q : Dart95 E) (hq : owner95 G q=owner95 G d) : q=d := by
    by_contra hne
    have H : 1 < Fintype.card (Fiber95 G (owner95 G d)) :=
      Fintype.one_lt_card_iff.mpr ⟨⟨q,hq⟩,⟨d,rfl⟩,fun h => hne (congrArg Subtype.val h)⟩
    omega
  let S : Finset V := {owner95 G d}
  have hcross : d.1 ∈ generalCut95 G S := by
    rcases d with ⟨e,b⟩
    cases b
    · have hn' : G.tgt e ≠ G.src e := by
        intro he
        have hh := hall (e,true) (by simpa [owner95] using he)
        exact Bool.noConfusion (congrArg Prod.snd hh)
      simp [generalCut95,S,owner95,hn']
    · have hn' : G.src e ≠ G.tgt e := by
        intro he
        have hh := hall (e,false) (by simpa [owner95] using he)
        exact Bool.noConfusion (congrArg Prod.snd hh)
      simp [generalCut95,S,owner95,hn']
  have heq : generalCut95 G S = {d.1} := by
    ext e
    constructor
    · intro he
      have hr := (mem_filter.mp he).2
      have hcases : G.src e=owner95 G d ∨ G.tgt e=owner95 G d := by
        simp only [S,mem_singleton] at hr
        tauto
      rcases hcases with he'|he'
      · exact mem_singleton.mpr (congrArg Prod.fst (hall (e,false) (by simpa [owner95])))
      · exact mem_singleton.mpr (congrArg Prod.fst (hall (e,true) (by simpa [owner95])))
    · intro he
      rw [mem_singleton.mp he]
      exact hcross
  exact hb S (by rw [heq,card_singleton])

noncomputable def fiberPerm95 (G : GeneralGraph95 V E) (v : V) :
    Equiv.Perm (Fiber95 G v) :=
  let I := Fintype.equivFin (Fiber95 G v)
  I.trans ((finRotate _).trans I.symm)

noncomputable def dartPerm95 (G : GeneralGraph95 V E) : Equiv.Perm (Dart95 E) :=
  (Equiv.sigmaFiberEquiv (owner95 G)).symm.trans
    ((Equiv.sigmaCongrRight (fiberPerm95 G)).trans (Equiv.sigmaFiberEquiv (owner95 G)))

omit [Fintype V] [DecidableEq E] in
theorem dartPerm_apply95 (G : GeneralGraph95 V E) (d : Dart95 E) :
    dartPerm95 G d = (fiberPerm95 G (owner95 G d) ⟨d,rfl⟩).val := rfl

omit [Fintype V] [DecidableEq E] in
theorem dartPerm_owner95 (G : GeneralGraph95 V E) (d : Dart95 E) :
    owner95 G (dartPerm95 G d) = owner95 G d :=
  (fiberPerm95 G (owner95 G d) ⟨d,rfl⟩).property

omit [Fintype V] [DecidableEq E] in
theorem dartPerm_fiber_apply95 (G : GeneralGraph95 V E) (v : V) (d : Fiber95 G v) :
    dartPerm95 G d.val = (fiberPerm95 G v d).val := by
  obtain ⟨x,hx⟩ := d
  subst v
  rfl

omit [Fintype V] in
theorem dartPerm_ne95 (G : GeneralGraph95 V E) (hb : GeneralBridgeless95 G)
    (d : Dart95 E) : dartPerm95 G d ≠ d := by
  intro he
  let I := Fintype.equivFin (Fiber95 G (owner95 G d))
  have hh : fiberPerm95 G (owner95 G d) ⟨d,rfl⟩ = ⟨d,rfl⟩ := Subtype.ext he
  have hi : finRotate _ (I ⟨d,rfl⟩) = I ⟨d,rfl⟩ := by
    simpa [fiberPerm95,I] using congrArg I hh
  have hm : I ⟨d,rfl⟩ ∈ (finRotate (Fintype.card (Fiber95 G (owner95 G d)))).supportFinset := by
    rw [supportFinset_finRotate_of_le (fiber_card_ge_two95 G hb d)]
    exact mem_univ _
  exact (Equiv.Perm.mem_supportFinset_iff.mp hm) hi

theorem rotate_constant95 (n : ℕ) (P : Fin n → Prop)
    (h : ∀ i, P i ↔ P (finRotate n i)) (i j : Fin n) : P i ↔ P j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    have hz : ∀ m : ℕ, ∀ hm : m<k+1, P 0 ↔ P ⟨m,hm⟩ := by
      intro m
      induction m with
      | zero => intro hm; rfl
      | succ m ih =>
        intro hm
        have hlt : m<k := by omega
        have hh := h ⟨m,by omega⟩
        rw [finRotate_of_lt hlt] at hh
        exact (ih (by omega)).trans hh
    exact (hz i.val i.isLt).symm.trans (hz j.val j.isLt)

omit [Fintype V] [DecidableEq E] in
theorem dartPerm_closed_constant95 (G : GeneralGraph95 V E)
    (P : Dart95 E → Prop) (h : ∀ d, P d ↔ P (dartPerm95 G d))
    (a b : Dart95 E) (hab : owner95 G a=owner95 G b) : P a ↔ P b := by
  let I := Fintype.equivFin (Fiber95 G (owner95 G a))
  let Q : Fin (Fintype.card (Fiber95 G (owner95 G a))) → Prop := fun i => P (I.symm i).val
  have hh (i : Fin (Fintype.card (Fiber95 G (owner95 G a)))) : Q i ↔ Q (finRotate _ i) := by
    let d := I.symm i
    have hd := h d.val
    have he := dartPerm_fiber_apply95 G (owner95 G a) d
    rw [he] at hd
    simpa [Q,d,fiberPerm95,I] using hd
  have ht := rotate_constant95 _ Q hh (I ⟨a,rfl⟩) (I ⟨b,hab.symm⟩)
  simpa [Q] using ht

/-- One external edge per original occurrence, one internal edge per dart. -/
abbrev ExpansionEdge95 (E : Type v) := E ⊕ Dart95 E

def expandSrc95 (e : ExpansionEdge95 E) : Dart95 E :=
  Sum.elim (fun e => (e,false)) id e

noncomputable def expandTgt95 (G : GeneralGraph95 V E) (e : ExpansionEdge95 E) : Dart95 E :=
  Sum.elim (fun e => (e,true)) (dartPerm95 G) e

omit [Fintype V] in
theorem expansion_star95 (G : GeneralGraph95 V E) (d : Dart95 E) :
    (univ.filter fun e : ExpansionEdge95 E => expandSrc95 e=d ∨ expandTgt95 G e=d) =
      {Sum.inl d.1,Sum.inr d,Sum.inr ((dartPerm95 G).symm d)} := by
  ext e
  simp only [mem_filter,mem_univ,true_and]
  cases e with
  | inl e =>
    rcases d with ⟨f,b⟩
    cases b <;> simp [expandSrc95,expandTgt95]
  | inr q =>
    simp [expandSrc95,expandTgt95,Equiv.eq_symm_apply]

noncomputable def expandGraph95 (G : GeneralGraph95 V E) (hb : GeneralBridgeless95 G) :
    CubicMultiGraph (Dart95 E) (ExpansionEdge95 E) where
  src := expandSrc95
  tgt := expandTgt95 G
  loopless := by
    intro e
    cases e with
    | inl e => simp [expandSrc95,expandTgt95]
    | inr d => exact (dartPerm_ne95 G hb d).symm
  degree := by
    intro d
    rw [expansion_star95]
    have hn : (dartPerm95 G).symm d ≠ d := by
      intro he
      exact dartPerm_ne95 G hb d (by simpa using congrArg (dartPerm95 G) he.symm)
    simp [Ne.symm hn]

/-- The cut characterization of cubic bridgelessness: finite reachability
provides the separating shore whenever an edge lacks an alternative path. -/
theorem cubic_bridgeless_from_cuts95 (G : CubicMultiGraph V E)
    (h : ∀ S : Finset V, (univ.filter fun e => ¬(G.src e∈S ↔ G.tgt e∈S)).card ≠ 1) :
    Bridgeless G := by
  classical
  intro e
  let R (a b : V) := ∃ f : E, f≠e ∧ ((G.src f=a ∧ G.tgt f=b) ∨ (G.tgt f=a ∧ G.src f=b))
  by_contra hn
  let S := univ.filter fun v => Relation.ReflTransGen R (G.src e) v
  have hsrc : G.src e∈S := by simp [S,Relation.ReflTransGen.refl]
  have htgt : G.tgt e∉S := by simpa [S,R] using hn
  have heq : (univ.filter fun f => ¬(G.src f∈S ↔ G.tgt f∈S)) = {e} := by
    ext f
    by_cases hf : f=e
    · subst f; simp [hsrc,htgt]
    · have hh : G.src f∈S ↔ G.tgt f∈S := by
        constructor
        · intro ha
          exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.tail ⟨f,hf,Or.inl ⟨rfl,rfl⟩⟩⟩
        · intro ha
          exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.tail ⟨f,hf,Or.inr ⟨rfl,rfl⟩⟩⟩
      simp [hf,hh]
  exact h S (by rw [heq,card_singleton])

omit [Fintype V] in
theorem perm_cross_even95 (σ : Equiv.Perm (Dart95 E)) (S : Finset (Dart95 E)) :
    (univ.filter fun d => ¬(d∈S ↔ σ d∈S)).card % 2=0 := by
  apply (ZMod.natCast_eq_natCast_iff' _ 0 2).mp
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have he (d : Dart95 E) :
      (if ¬(d∈S ↔ σ d∈S) then (1:ZMod 2) else 0) =
      (if d∈S then 1 else 0)+(if σ d∈S then 1 else 0) := by
    by_cases hd : d∈S <;> by_cases hs : σ d∈S <;> simp [hd,hs]
    decide
  simp_rw [he,Finset.sum_add_distrib]
  rw [Equiv.sum_comp σ (fun d => if d∈S then (1:ZMod 2) else 0)]
  exact (show ∀ x : ZMod 2, x+x=0 by decide) _

theorem expansion_bridgeless95 (G : GeneralGraph95 V E) (hb : GeneralBridgeless95 G) :
    Bridgeless (expandGraph95 G hb) := by
  apply cubic_bridgeless_from_cuts95
  intro S
  let A := univ.filter fun e : ExpansionEdge95 E =>
    ¬(expandSrc95 e∈S ↔ expandTgt95 G e∈S)
  change A.card ≠ 1
  intro hc
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hc
  have hh (f : ExpansionEdge95 E) :
      ¬(expandSrc95 f∈S ↔ expandTgt95 G f∈S) ↔ f=e := by
    have h := congrArg (fun T : Finset (ExpansionEdge95 E) => f∈T) he
    simpa [A] using h.to_iff
  cases e with
  | inr d =>
    have hcut : (univ.filter fun q : Dart95 E => ¬(q∈S ↔ dartPerm95 G q∈S)) = {d} := by
      ext q
      simpa [expandSrc95,expandTgt95] using hh (.inr q)
    have hp := perm_cross_even95 (dartPerm95 G) S
    rw [hcut,card_singleton] at hp
    omega
  | inl e =>
    have hn : ∀ d : Dart95 E, d∈S ↔ dartPerm95 G d∈S := by
      intro d
      have h := hh (.inr d)
      simp [expandSrc95,expandTgt95] at h
      exact h
    let T := univ.filter fun v : V => ∃ d : Dart95 E, owner95 G d=v ∧ d∈S
    have hT (d : Dart95 E) : owner95 G d∈T ↔ d∈S := by
      constructor
      · intro hd
        obtain ⟨q,hq,hmem⟩ := (mem_filter.mp hd).2
        exact (dartPerm_closed_constant95 G (fun x => x∈S) hn q d hq).mp hmem
      · intro hd
        exact mem_filter.mpr ⟨mem_univ _,⟨d,rfl,hd⟩⟩
    have hcut : generalCut95 G T = {e} := by
      ext f
      have h := hh (.inl f)
      change ¬((f,false)∈S ↔ (f,true)∈S) ↔ Sum.inl f=Sum.inl e at h
      rw [← hT (f,false),← hT (f,true)] at h
      simpa [generalCut95,owner95] using h
    exact hb T (by rw [hcut,card_singleton])

def projectRows95 (C : Fin 5 → Finset (ExpansionEdge95 E)) : Fin 5 → Finset E :=
  fun i => univ.filter fun e => Sum.inl e ∈ C i

omit [Fintype V] in
theorem project_cdc95 (G : GeneralGraph95 V E) (hb : GeneralBridgeless95 G)
    (C : Fin 5 → Finset (ExpansionEdge95 E)) (hC : CDC (expandGraph95 G hb) C) :
    GeneralCDC95 G (projectRows95 C) := by
  constructor
  · intro i v
    let S : Finset (Dart95 E) := univ.filter fun d => owner95 G d=v
    let t : ExpansionEdge95 E → ZMod 2 := fun e => if e∈C i then 1 else 0
    have hz (d : Dart95 E) : ∑ e∈st93 (expandGraph95 G hb) d,t e=0 := by
      have hpar := hC.1 i d
      have he : (∑ e∈st93 (expandGraph95 G hb) d,t e) =
          (((C i).filter fun e => Incident (expandGraph95 G hb) e d).card : ZMod 2) := by
        rw [←flag_sum]
        simp [t,flag93]
      rw [he]
      exact (ZMod.natCast_eq_natCast_iff' _ 0 2).mpr hpar
    have hs := shore_sum94 (expandGraph95 G hb) S t
    simp only [hz,Finset.sum_const_zero] at hs
    apply (ZMod.natCast_eq_natCast_iff' _ 0 2).mp
    simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_sum_type] at hs
    have hin : (∑ d : Dart95 E, if ¬(expandSrc95 (.inr d)∈S ↔ expandTgt95 G (.inr d)∈S)
        then t (.inr d) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro d _
      simp [S,expandSrc95,expandTgt95,dartPerm_owner95]
    change 0 = (∑ e : E, if ¬(expandSrc95 (.inl e)∈S ↔ expandTgt95 G (.inl e)∈S)
      then t (.inl e) else 0) + (∑ d : Dart95 E,
      if ¬(expandSrc95 (.inr d)∈S ↔ expandTgt95 G (.inr d)∈S)
      then t (.inr d) else 0) at hs
    rw [hin,add_zero] at hs
    calc
      _ = ∑ e : E, if ¬(expandSrc95 (.inl e)∈S ↔ expandTgt95 G (.inl e)∈S)
          then t (.inl e) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        have hsrc : (e,false)∈S ↔ G.src e=v := by
          simp only [S,mem_filter,mem_univ,true_and]
          simp [owner95]
        have htgt : (e,true)∈S ↔ G.tgt e=v := by
          simp only [S,mem_filter,mem_univ,true_and]
          simp [owner95]
        change (∑ b : Bool, if e∈projectRows95 C i ∧ owner95 G (e,b)=v
          then (1:ZMod 2) else 0) =
          if ¬((e,false)∈S ↔ (e,true)∈S) then t (.inl e) else 0
        rw [Fintype.sum_bool]
        simp only [hsrc,htgt]
        by_cases hm : Sum.inl e∈C i <;> by_cases ha : G.src e=v <;> by_cases hb' : G.tgt e=v <;>
          simp [projectRows95,owner95,t,hm,ha,hb']
        decide
      _ = 0 := hs.symm
  · intro e
    unfold hits projectRows95
    simpa [hits] using hC.2 (Sum.inl e)

theorem fiveCDC_implies_general95 (h : FiveCDC.{v,v}) : GeneralBridgelessFiveCDC.{u,v} := by
  intro V E _ _ _ _ G hb
  obtain ⟨C,hC⟩ := h (Dart95 E) (ExpansionEdge95 E) (expandGraph95 G hb) (expansion_bridgeless95 G hb)
  exact ⟨projectRows95 C,project_cdc95 G hb C hC⟩

theorem seam_implies_general95 (h : SeamLaw.{v,v}) : GeneralBridgelessFiveCDC.{u,v} :=
  fiveCDC_implies_general95 (asc_five h)

end GeneralReduction95

open Finset
open scoped BigOperators

section
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def g95BaseCycles : Fin 3 → Finset (Fin 78) :=
  ![{1,2,3,4,6,7,8,10,12,13,15,23,24,25,28,30,32,35,53,56,57,59,60,61,62,63,68,69,71,73,74,75,77},
    {20,21,22,23,26,30,31,33,39,40,41,44,49,50,51,54,57,58,59,60,64,65,67,72,74},
    {16,17,18,21,25,27,36,37,38,39,40,42,45,46,47,50,55,62,65,66,69,76,77}]

def g95MatchingPerm : Fin 6 → Fin 6 := ![0,1,4,2,3,5]

def g95Matchings (k : ℕ) (i : Fin 6) : Finset (WChainE k) :=
  wChainMatchings k (g95MatchingPerm i)

def g95Cycles (k : ℕ) (i : Fin 3) : Finset (WChainE k) :=
  univ.filter fun e => wChainBase e ∈ g95BaseCycles i

theorem g95MatchingHits (k : ℕ) (e : WChainE k) :
    hits (g95Matchings k) e = 2 := by
  have h (t : Fin 78) : (univ.filter fun i : Fin 6 => t∈g52aMatchings (g95MatchingPerm i)).card=2 := by
    fin_cases t <;> decide
  simpa only [hits,g95Matchings,wChainMatchings,mem_filter,mem_univ,true_and] using h (wChainBase e)

theorem g95BF (k : ℕ) : BFCover (g52Chain k) (g95Matchings k) :=
  ⟨fun i=>(wChainCrossBF k).1 (g95MatchingPerm i),g95MatchingHits k⟩

theorem g95Even (k : ℕ) (i : Fin 3) : EvenSub (wChainGraph k) (g95Cycles k i) := by
  intro v
  let a : Fin 78 → ℕ := fun e => if e ∈ g95BaseCycles i then 1 else 0
  change ((univ.filter fun e => wChainBase e ∈ g95BaseCycles i).filter
    fun e => wChainSrc e=v ∨ wChainTgt e=v).card % 2 = 0
  rw [filter_filter,wChainIncidentSum]
  change wChainBalance k a a v % 2=0
  rcases v with v | ⟨j,v⟩
  · rw [wChainBalance_outer]; fin_cases i <;> fin_cases v <;> decide
  · have hl (t : Fin 2) : a (wChainLinkBase t)=a (wChainLinkInputBase t) := by
      fin_cases i <;> fin_cases t <;> decide
    rw [wChainBalance_inner k a a j v hl]
    fin_cases i <;> fin_cases v <;> decide

theorem g95CrossEven (k : ℕ) (i : Fin 3) : EvenSub (g52Chain k) (g95Cycles k i) := by
  intro v
  change ((g95Cycles k i).filter (fun e => Incident (wChainCrossGraph k) e v)).card % 2=0
  rw [← (wChainCrossMap k).apply_symm_apply v]
  simpa only [wChainCrossIncident] using g95Even k i ((wChainCrossMap k).symm v)

theorem g95Rule (t : Fin 78) : rule
    (hits (front (fun i => g52aMatchings (g95MatchingPerm i))) t)
    (hits g95BaseCycles t) := by
  unfold rule
  fin_cases t <;> decide

theorem g95AscendingSeam (k : ℕ) : AlternatingSeamCover (g52Chain k) := by
  refine ⟨g95Matchings k,g95Cycles k,g95BF k,g95CrossEven k,?_⟩
  intro e
  have hM : hits (front (g95Matchings k)) e =
      hits (front (fun i => g52aMatchings (g95MatchingPerm i))) (wChainBase e) := by
    unfold hits
    congr 1
    ext i
    change (i∈univ.filter (fun j => e∈wChainMatchings k (g95MatchingPerm (Fin.castLE (by decide) j)))) ↔
      (i∈univ.filter (fun j => wChainBase e∈g52aMatchings (g95MatchingPerm (Fin.castLE (by decide) j))))
    simp only [mem_filter,mem_univ,true_and,wChainMatchings]
  have hC : hits (g95Cycles k) e = hits g95BaseCycles (wChainBase e) := by
    unfold hits
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and,g95Cycles]
  rw [hM,hC]
  exact g95Rule (wChainBase e)

theorem g95NoAvoid (k : ℕ) : ¬ ExactC3Avoid (g52Chain k) :=
  fun h => g52Chain_notPetersenColorable k ((avoid_iff_petersen _).1 h)

-- Fixed local paths lift to arbitrary block.
theorem g95OuterStep (k : ℕ) (a b : Fin 44) (e : Fin 64)
    (h : (wChainOuterSrc e=a ∧ wChainOuterTgt e=b) ∨
      (wChainOuterTgt e=a ∧ wChainOuterSrc e=b)) :
    SeamReach (wChainGraph k) (.inl a) (.inl b) := by
  refine Relation.ReflTransGen.single ⟨.inl (.inl e),?_⟩
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact Or.inl ⟨congrArg Sum.inl ha,congrArg Sum.inl hb⟩
  · exact Or.inr ⟨congrArg Sum.inl ha,congrArg Sum.inl hb⟩

theorem g95InnerStep (k : ℕ) (j : Fin (k+1)) (a b : Fin 8) (e : Fin 10)
    (h : (wChainInnerSrc e=a ∧ wChainInnerTgt e=b) ∨
      (wChainInnerTgt e=a ∧ wChainInnerSrc e=b)) :
    SeamReach (wChainGraph k) (.inr (j,a)) (.inr (j,b)) := by
  refine Relation.ReflTransGen.single ⟨.inr (.inl (j,e)),?_⟩
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact Or.inl ⟨congrArg (fun t=>Sum.inr (j,t)) ha,congrArg (fun t=>Sum.inr (j,t)) hb⟩
  · exact Or.inr ⟨congrArg (fun t=>Sum.inr (j,t)) ha,congrArg (fun t=>Sum.inr (j,t)) hb⟩

theorem g95OuterReach (k : ℕ) (v : Fin 44) :
    SeamReach (wChainGraph k) (.inl 0) (.inl v) := by
  fin_cases v
  · exact .refl
  · exact (g95OuterStep k 0 1 0 (by decide))
  · exact ((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 2 2 (by decide))
  · exact (((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 2 2 (by decide))).trans (g95OuterStep k 2 3 4 (by decide))
  · exact (g95OuterStep k 0 4 1 (by decide))
  · exact ((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))
  · exact ((g95OuterStep k 0 4 1 (by decide))).trans (g95OuterStep k 4 6 8 (by decide))
  · exact ((g95OuterStep k 0 4 1 (by decide))).trans (g95OuterStep k 4 7 9 (by decide))
  · exact (((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))
  · exact (((((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 2 2 (by decide))).trans (g95OuterStep k 2 3 4 (by decide))).trans (g95OuterStep k 3 23 7 (by decide))).trans (g95OuterStep k 23 21 35 (by decide))).trans (g95OuterStep k 21 17 28 (by decide))).trans (g95OuterStep k 17 15 26 (by decide))).trans (g95OuterStep k 15 13 22 (by decide))).trans (g95OuterStep k 13 9 15 (by decide))
  · exact ((((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 25 39 (by decide))).trans (g95OuterStep k 25 12 21 (by decide))).trans (g95OuterStep k 12 11 18 (by decide))).trans (g95OuterStep k 11 10 16 (by decide))
  · exact (((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 25 39 (by decide))).trans (g95OuterStep k 25 12 21 (by decide))).trans (g95OuterStep k 12 11 18 (by decide))
  · exact ((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 25 39 (by decide))).trans (g95OuterStep k 25 12 21 (by decide))
  · exact ((((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 2 2 (by decide))).trans (g95OuterStep k 2 3 4 (by decide))).trans (g95OuterStep k 3 23 7 (by decide))).trans (g95OuterStep k 23 21 35 (by decide))).trans (g95OuterStep k 21 17 28 (by decide))).trans (g95OuterStep k 17 15 26 (by decide))).trans (g95OuterStep k 15 13 22 (by decide))
  · exact ((((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 25 39 (by decide))).trans (g95OuterStep k 25 12 21 (by decide))).trans (g95OuterStep k 12 16 20 (by decide))).trans (g95OuterStep k 16 14 24 (by decide))
  · exact (((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 2 2 (by decide))).trans (g95OuterStep k 2 3 4 (by decide))).trans (g95OuterStep k 3 23 7 (by decide))).trans (g95OuterStep k 23 21 35 (by decide))).trans (g95OuterStep k 21 17 28 (by decide))).trans (g95OuterStep k 17 15 26 (by decide))
  · exact (((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 25 39 (by decide))).trans (g95OuterStep k 25 12 21 (by decide))).trans (g95OuterStep k 12 16 20 (by decide))
  · exact ((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 2 2 (by decide))).trans (g95OuterStep k 2 3 4 (by decide))).trans (g95OuterStep k 3 23 7 (by decide))).trans (g95OuterStep k 23 21 35 (by decide))).trans (g95OuterStep k 21 17 28 (by decide))
  · exact ((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 2 2 (by decide))).trans (g95OuterStep k 2 3 4 (by decide))).trans (g95OuterStep k 3 23 7 (by decide))).trans (g95OuterStep k 23 19 32 (by decide))).trans (g95OuterStep k 19 18 29 (by decide))
  · exact (((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 2 2 (by decide))).trans (g95OuterStep k 2 3 4 (by decide))).trans (g95OuterStep k 3 23 7 (by decide))).trans (g95OuterStep k 23 19 32 (by decide))
  · exact ((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 2 2 (by decide))).trans (g95OuterStep k 2 3 4 (by decide))).trans (g95OuterStep k 3 23 7 (by decide))).trans (g95OuterStep k 23 19 32 (by decide))).trans (g95OuterStep k 19 20 31 (by decide))
  · exact (((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 2 2 (by decide))).trans (g95OuterStep k 2 3 4 (by decide))).trans (g95OuterStep k 3 23 7 (by decide))).trans (g95OuterStep k 23 21 35 (by decide))
  · exact ((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 25 39 (by decide))).trans (g95OuterStep k 25 22 38 (by decide))
  · exact ((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 2 2 (by decide))).trans (g95OuterStep k 2 3 4 (by decide))).trans (g95OuterStep k 3 23 7 (by decide))
  · exact ((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 2 2 (by decide))).trans (g95OuterStep k 2 3 4 (by decide))).trans (g95OuterStep k 3 23 7 (by decide))).trans (g95OuterStep k 23 21 35 (by decide))).trans (g95OuterStep k 21 24 36 (by decide))
  · exact (((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 25 39 (by decide))
  · exact (((((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 25 39 (by decide))).trans (g95OuterStep k 25 12 21 (by decide))).trans (g95OuterStep k 12 16 20 (by decide))).trans (g95OuterStep k 16 14 24 (by decide))).trans (g95OuterStep k 14 26 25 (by decide))
  · exact ((((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 42 63 (by decide))).trans (g95OuterStep k 42 29 47 (by decide))).trans (g95OuterStep k 29 28 44 (by decide))).trans (g95OuterStep k 28 27 42 (by decide))
  · exact (((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 42 63 (by decide))).trans (g95OuterStep k 42 29 47 (by decide))).trans (g95OuterStep k 29 28 44 (by decide))
  · exact ((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 42 63 (by decide))).trans (g95OuterStep k 42 29 47 (by decide))
  · exact ((((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 42 63 (by decide))).trans (g95OuterStep k 42 29 47 (by decide))).trans (g95OuterStep k 29 33 46 (by decide))).trans (g95OuterStep k 33 30 49 (by decide))
  · exact ((((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 42 63 (by decide))).trans (g95OuterStep k 42 29 47 (by decide))).trans (g95OuterStep k 29 33 46 (by decide))).trans (g95OuterStep k 33 31 50 (by decide))
  · exact (((((((g95OuterStep k 0 4 1 (by decide))).trans (g95OuterStep k 4 6 8 (by decide))).trans (g95OuterStep k 6 37 12 (by decide))).trans (g95OuterStep k 37 36 56 (by decide))).trans (g95OuterStep k 36 35 54 (by decide))).trans (g95OuterStep k 35 34 52 (by decide))).trans (g95OuterStep k 34 32 51 (by decide))
  · exact (((((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 42 63 (by decide))).trans (g95OuterStep k 42 29 47 (by decide))).trans (g95OuterStep k 29 33 46 (by decide))
  · exact ((((((g95OuterStep k 0 4 1 (by decide))).trans (g95OuterStep k 4 6 8 (by decide))).trans (g95OuterStep k 6 37 12 (by decide))).trans (g95OuterStep k 37 36 56 (by decide))).trans (g95OuterStep k 36 35 54 (by decide))).trans (g95OuterStep k 35 34 52 (by decide))
  · exact (((((g95OuterStep k 0 4 1 (by decide))).trans (g95OuterStep k 4 6 8 (by decide))).trans (g95OuterStep k 6 37 12 (by decide))).trans (g95OuterStep k 37 36 56 (by decide))).trans (g95OuterStep k 36 35 54 (by decide))
  · exact ((((g95OuterStep k 0 4 1 (by decide))).trans (g95OuterStep k 4 6 8 (by decide))).trans (g95OuterStep k 6 37 12 (by decide))).trans (g95OuterStep k 37 36 56 (by decide))
  · exact (((g95OuterStep k 0 4 1 (by decide))).trans (g95OuterStep k 4 6 8 (by decide))).trans (g95OuterStep k 6 37 12 (by decide))
  · exact (((((g95OuterStep k 0 4 1 (by decide))).trans (g95OuterStep k 4 6 8 (by decide))).trans (g95OuterStep k 6 37 12 (by decide))).trans (g95OuterStep k 37 41 58 (by decide))).trans (g95OuterStep k 41 38 60 (by decide))
  · exact (((((g95OuterStep k 0 4 1 (by decide))).trans (g95OuterStep k 4 6 8 (by decide))).trans (g95OuterStep k 6 37 12 (by decide))).trans (g95OuterStep k 37 41 58 (by decide))).trans (g95OuterStep k 41 39 61 (by decide))
  · exact (((((g95OuterStep k 0 4 1 (by decide))).trans (g95OuterStep k 4 6 8 (by decide))).trans (g95OuterStep k 6 37 12 (by decide))).trans (g95OuterStep k 37 36 56 (by decide))).trans (g95OuterStep k 36 40 57 (by decide))
  · exact ((((g95OuterStep k 0 4 1 (by decide))).trans (g95OuterStep k 4 6 8 (by decide))).trans (g95OuterStep k 6 37 12 (by decide))).trans (g95OuterStep k 37 41 58 (by decide))
  · exact (((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))).trans (g95OuterStep k 43 42 63 (by decide))
  · exact ((((g95OuterStep k 0 1 0 (by decide))).trans (g95OuterStep k 1 5 3 (by decide))).trans (g95OuterStep k 5 8 11 (by decide))).trans (g95OuterStep k 8 43 13 (by decide))
theorem g95InnerReach (k : ℕ) (j : Fin (k+1)) (v : Fin 8) :
    SeamReach (wChainGraph k) (.inr (j,0)) (.inr (j,v)) := by
  fin_cases v
  · exact .refl
  · exact (g95InnerStep k j 0 1 0 (by decide))
  · exact ((g95InnerStep k j 0 1 0 (by decide))).trans (g95InnerStep k j 1 2 2 (by decide))
  · exact (((g95InnerStep k j 0 1 0 (by decide))).trans (g95InnerStep k j 1 2 2 (by decide))).trans (g95InnerStep k j 2 3 4 (by decide))
  · exact (g95InnerStep k j 0 4 1 (by decide))
  · exact ((g95InnerStep k j 0 1 0 (by decide))).trans (g95InnerStep k j 1 5 3 (by decide))
  · exact ((g95InnerStep k j 0 4 1 (by decide))).trans (g95InnerStep k j 4 6 7 (by decide))
  · exact ((g95InnerStep k j 0 4 1 (by decide))).trans (g95InnerStep k j 4 7 8 (by decide))

theorem g95UncrossedRoot (k : ℕ) (v : WChainV k) :
    SeamReach (wChainGraph k) (.inl 0) v := by
  rcases v with v | ⟨j,v⟩
  · exact g95OuterReach k v
  · have h : ∀ n : ℕ, ∀ j : Fin (k+1), j.val=n →
        SeamReach (wChainGraph k) (.inl 0) (.inr (j,0)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro j hj
        by_cases h0 : n=0
        · have hj0 : j=0 := Fin.ext (by simp [hj,h0])
          subst j
          have step : SeamReach (wChainGraph k) (.inl 31) (.inr (0,0)) := by
            exact Relation.ReflTransGen.single ⟨.inl (.inr 0),Or.inr ⟨rfl,rfl⟩⟩
          exact (g95OuterReach k 31).trans step
        · let p : Fin k := ⟨n-1,by omega⟩
          have hp : p.succ=j := Fin.ext (by simp [p]; omega)
          have hlt : p.castSucc.val < n := by simp [p]; omega
          have pre := ih p.castSucc.val hlt p.castSucc rfl
          have step : SeamReach (wChainGraph k) (.inr (p.castSucc,3)) (.inr (p.succ,0)) :=
            Relation.ReflTransGen.single ⟨.inr (.inr (p,0)),Or.inl ⟨rfl,rfl⟩⟩
          rw [← hp]
          exact (pre.trans (g95InnerReach k p.castSucc 3)).trans step
    exact (h j.val j rfl).trans (g95InnerReach k j v)

theorem g95Uncrossed_connected (k : ℕ) : SeamConnected (wChainGraph k) := by
  intro v w
  exact (seamReach_symm _ (g95UncrossedRoot k v)).trans (g95UncrossedRoot k w)

theorem g95Connected (k : ℕ) : SeamConnected (g52Chain k) := by
  intro v w
  rw [← (wChainCrossMap k).apply_symm_apply v, ← (wChainCrossMap k).apply_symm_apply w]
  apply Relation.ReflTransGen.lift (r := seamAdj (wChainGraph k)) (p := seamAdj (g52Chain k))
    (wChainCrossMap k)
  · intro a b ⟨e,h⟩
    exact ⟨e,h.elim (fun ⟨ha,hb⟩ => Or.inl ⟨congrArg (wChainCrossMap k) ha,congrArg (wChainCrossMap k) hb⟩)
      (fun ⟨ha,hb⟩ => Or.inr ⟨congrArg (wChainCrossMap k) ha,congrArg (wChainCrossMap k) hb⟩)⟩
  · exact g95Uncrossed_connected k _ _


def g95OuterCode (e : Fin 64) : ℕ := 44*(wChainOuterSrc e).val+(wChainOuterTgt e).val

theorem g95OuterCodeMono : StrictMono g95OuterCode := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> decide

theorem g95OuterPairUnique (e f : Fin 64)
    (h : (wChainOuterSrc e=wChainOuterSrc f ∧ wChainOuterTgt e=wChainOuterTgt f) ∨
      (wChainOuterSrc e=wChainOuterTgt f ∧ wChainOuterTgt e=wChainOuterSrc f)) : e=f := by
  have hs (e : Fin 64) : wChainOuterSrc e < wChainOuterTgt e := by
    fin_cases e <;> decide
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · apply g95OuterCodeMono.injective
    unfold g95OuterCode
    rw [h1,h2]
  · exfalso
    have hh := hs e
    rw [h1,h2] at hh
    exact (not_lt_of_ge (hs f).le) hh

theorem g95InnerPairUnique (e f : Fin 10)
    (h : (wChainInnerSrc e=wChainInnerSrc f ∧ wChainInnerTgt e=wChainInnerTgt f) ∨
      (wChainInnerSrc e=wChainInnerTgt f ∧ wChainInnerTgt e=wChainInnerSrc f)) : e=f := by
  revert h
  fin_cases e <;> fin_cases f <;> decide

theorem g95PortOuterInjective : Function.Injective wChainPortOuter := by
  intro e f
  revert e f
  decide

theorem g95LinkSrcInjective : Function.Injective wChainLinkSrc := by
  intro e f
  revert e f
  decide

theorem g95Uncrossed_simple (k : ℕ) : SeamSimple (wChainGraph k) := by
  intro e f h
  rcases e with (e|e)|(⟨i,e⟩|⟨i,e⟩) <;> rcases f with (f|f)|(⟨j,f⟩|⟨j,f⟩) <;>
    simp only [wChainGraph,wChainSrc,wChainTgt,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq,false_and,and_false,or_false] at h ⊢
  · exact g95OuterPairUnique e f h
  · exact g95PortOuterInjective h.2
  · rcases h with ⟨⟨h1,hs⟩,⟨_,ht⟩⟩|⟨⟨h1,hs⟩,⟨_,ht⟩⟩
    · exact ⟨h1,g95InnerPairUnique e f (Or.inl ⟨hs,ht⟩)⟩
    · exact ⟨h1,g95InnerPairUnique e f (Or.inr ⟨hs,ht⟩)⟩
  · rcases h with ⟨⟨h1,_⟩,⟨h2,_⟩⟩|⟨⟨h1,_⟩,⟨h2,_⟩⟩ <;>
      have h1' := congrArg Fin.val h1 <;> have h2' := congrArg Fin.val h2 <;>
      simp only [Fin.val_castSucc,Fin.val_succ] at h1' h2' <;> omega
  · rcases h with ⟨⟨h1,_⟩,⟨h2,_⟩⟩|⟨⟨h1,_⟩,⟨h2,_⟩⟩ <;>
      have h1' := congrArg Fin.val h1 <;> have h2' := congrArg Fin.val h2 <;>
      simp only [Fin.val_castSucc,Fin.val_succ] at h1' h2' <;> omega
  · rcases h with ⟨⟨h1,hs⟩,⟨_,_⟩⟩|⟨⟨h1,_⟩,⟨h2,_⟩⟩
    · have hv : i.val=j.val := by
        simpa only [Fin.val_castSucc] using congrArg (fun t : Fin (k+1) => t.val) h1
      exact ⟨Fin.ext hv,g95LinkSrcInjective hs⟩
    · have h1' := congrArg Fin.val h1
      have h2' := congrArg Fin.val h2
      simp only [Fin.val_castSucc,Fin.val_succ] at h1' h2'
      omega

theorem g95Simple (k : ℕ) : SeamSimple (g52Chain k) := by
  intro e f h
  apply g95Uncrossed_simple k e f
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inl ⟨(wChainCrossMap k).injective h1,(wChainCrossMap k).injective h2⟩
  · exact Or.inr ⟨(wChainCrossMap k).injective h1,(wChainCrossMap k).injective h2⟩

theorem g95Loopless (k : ℕ) (e : WChainE k) : (g52Chain k).src e ≠ (g52Chain k).tgt e :=
  (g52Chain k).loopless e

theorem g95Cubic (k : ℕ) (v : WChainV k) :
    (univ.filter (fun e=>Incident (g52Chain k) e v)).card=3 :=
  (g52Chain k).degree v

theorem g95Family (k : ℕ) :
    Fintype.card (WChainV k) = 52+8*k ∧ Fintype.card (WChainE k) = 78+12*k ∧
      SeamConnected (g52Chain k) ∧ SeamSimple (g52Chain k) ∧ Bridgeless (g52Chain k) ∧
      ¬ ClassOne (g52Chain k) ∧ ¬ PetersenColorable (g52Chain k) ∧
      ¬ ExactC3Avoid (g52Chain k) ∧ AlternatingSeamCover (g52Chain k) :=
  ⟨wChainCardV k,wChainCardE k,g95Connected k,g95Simple k,g52ChainBridgeless k,
    g52Chain_notClassOne k,g52Chain_notPetersenColorable k,g95NoAvoid k,g95AscendingSeam k⟩

end
end NextRiemannChallenge.CampaignXXXIIPhaseThree
