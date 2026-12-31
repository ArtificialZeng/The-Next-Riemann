module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import Mathlib.Tactic
public import Mathlib.Order.Sum.Order
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.Extension.Linear
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Order
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace NextRiemannChallenge.CampaignXXX
open Finset
open scoped Classical
universe u

def LinExt (P : Type u) [Fintype P] [PartialOrder P] :=
  { L : P ≃ Fin (Fintype.card P) // ∀ a b, a ≤ b → L a ≤ L b }

variable {P : Type u} [Fintype P] [PartialOrder P]

instance linExtFintype : Fintype (LinExt P) := by unfold LinExt; infer_instance

def rankAt (L : LinExt P) (x : P) : ℕ := (L.val x).val

def before (x y : P) : ℕ := (univ.filter fun L : LinExt P => rankAt L x < rankAt L y).card

def Gap (x y z : P) (k l : ℕ) (L : LinExt P) : Prop :=
  rankAt L y = rankAt L x + k ∧ rankAt L z = rankAt L y + l

def gapCount (x y z : P) (k l : ℕ) : ℕ := (univ.filter (Gap x y z k l)).card

def Nonchain (P : Type u) [PartialOrder P] : Prop := ∃ a b : P, ¬ a ≤ b ∧ ¬ b ≤ a

def Balanced (a b : P) : Prop :=
  Fintype.card (LinExt P) ≤ 3 * before a b ∧ 3 * before a b ≤ 2 * Fintype.card (LinExt P)

def OneThirdTwoThirds : Prop := ∀ (P : Type u) [Fintype P] [PartialOrder P],
  Nonchain P → ∃ a b : P, Balanced a b

def CPCAt (P : Type u) [Fintype P] [PartialOrder P] : Prop :=
  ∀ x y z : P, x ≠ y → y ≠ z → x ≠ z → ∀ k l : ℕ, 0 < k → 0 < l →
    gapCount x y z k l * gapCount x y z (k+1) (l+1) ≤
      gapCount x y z (k+1) l * gapCount x y z k (l+1)

def CrossProductConjecture : Prop :=
  ∀ (P : Type u) [Fintype P] [PartialOrder P], CPCAt P

def joint (a b x y z : P) (k l : ℕ) : ℕ :=
  (univ.filter fun L : LinExt P => Gap x y z k l L ∧ rankAt L a < rankAt L b).card


/-- The native order-extension theorem provides a genuine rank bijection. -/
theorem linExt_nonempty (P : Type u) [Fintype P] [PartialOrder P] :
    Nonempty (LinExt P) := by
  let e : P ≃ LinearExtension P := Equiv.refl P
  let _ : Fintype (LinearExtension P) := Fintype.ofEquiv P e
  have hc : Fintype.card (LinearExtension P) = Fintype.card P :=
    Fintype.card_congr e.symm
  let r := (Fintype.orderIsoFinOfCardEq (LinearExtension P) hc).symm
  refine ⟨⟨e.trans r.toEquiv,?_⟩⟩
  intro a b hab
  change r (e a) ≤ r (e b)
  exact r.monotone ((toLinearExtension : P →o LinearExtension P).monotone hab)

theorem linExt_card_pos (P : Type u) [Fintype P] [PartialOrder P] :
    0 < Fintype.card (LinExt P) := Fintype.card_pos_iff.mpr (linExt_nonempty P)

theorem rankAt_lt_card (L : LinExt P) (x : P) : rankAt L x < Fintype.card P :=
  (L.val x).isLt

theorem rankAt_injective (L : LinExt P) : Function.Injective (rankAt L) := by
  intro x y h
  exact L.val.injective (Fin.ext h)

theorem before_le_card (x y : P) : before x y ≤ Fintype.card (LinExt P) := by
  unfold before
  simpa using (Finset.card_filter_le (univ : Finset (LinExt P))
    (fun L => rankAt L x < rankAt L y))

theorem gapCount_le_card (x y z : P) (k l : ℕ) :
    gapCount x y z k l ≤ Fintype.card (LinExt P) := by
  unfold gapCount
  simpa using (Finset.card_filter_le (univ : Finset (LinExt P)) (Gap x y z k l))

theorem gapCount_zero_of_large (x y z : P) (k l : ℕ)
    (h : Fintype.card P ≤ k+l) : gapCount x y z k l = 0 := by
  unfold gapCount
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro L _ hg
  have hz := rankAt_lt_card L z
  unfold Gap at hg
  omega

theorem gapCount_zero_of_zero_left (x y z : P) (hxy : x ≠ y) (l : ℕ) :
    gapCount x y z 0 l = 0 := by
  unfold gapCount
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro L _ hg
  exact hxy ((rankAt_injective L) (by simpa using hg.1.symm))

theorem gapCount_zero_of_zero_right (x y z : P) (hyz : y ≠ z) (k : ℕ) :
    gapCount x y z k 0 = 0 := by
  unfold gapCount
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro L _ hg
  exact hyz ((rankAt_injective L) (by simpa using hg.2.symm))

omit [Fintype P] in
theorem total_of_notNonchain (h : ¬ Nonchain P) (a b : P) : a ≤ b ∨ b ≤ a := by
  by_contra! hc
  exact h ⟨a,b,hc.1,hc.2⟩

theorem linExt_reflect_total (ht : ∀ a b : P, a ≤ b ∨ b ≤ a)
    (L : LinExt P) (a b : P) (h : L.val a ≤ L.val b) : a ≤ b := by
  rcases ht a b with hab|hba
  · exact hab
  · have heq : a = b := L.val.injective (le_antisymm h (L.property b a hba))
    simp [heq]

/-- Two rank bijections of a total finite order coincide. -/
theorem linExt_subsingleton_total (ht : ∀ a b : P, a ≤ b ∨ b ≤ a) :
    Subsingleton (LinExt P) := by
  constructor
  intro L M
  let e : Fin (Fintype.card P) ≃ Fin (Fintype.card P) := L.val.symm.trans M.val
  have hm : Monotone e := by
    intro i j hij
    change M.val (L.val.symm i) ≤ M.val (L.val.symm j)
    apply M.property
    apply linExt_reflect_total ht L
    simpa using hij
  have hs : StrictMono e := hm.strictMono_of_injective e.injective
  have hid : (e : Fin (Fintype.card P) → Fin (Fintype.card P)) = id := hs.eq_id
  apply Subtype.ext
  apply Equiv.ext
  intro a
  have hh := congrFun hid (L.val a)
  simpa [e] using hh.symm

theorem linExt_subsingleton_of_notNonchain (h : ¬Nonchain P) : Subsingleton (LinExt P) :=
  linExt_subsingleton_total (total_of_notNonchain h)

theorem chain_linExt_card (h : ¬Nonchain P) : Fintype.card (LinExt P) = 1 := by
  let _ : Subsingleton (LinExt P) := linExt_subsingleton_of_notNonchain h
  have ⟨L⟩ := linExt_nonempty P
  exact Fintype.card_eq_one_iff.mpr ⟨L,fun M => Subsingleton.elim _ _⟩

theorem chain_gapCount (h : ¬Nonchain P) (L : LinExt P) (x y z : P) (k l : ℕ) :
    gapCount x y z k l = if Gap x y z k l L then 1 else 0 := by
  let _ : Subsingleton (LinExt P) := linExt_subsingleton_of_notNonchain h
  have huniv : (univ : Finset (LinExt P)) = {L} := by
    ext M
    simp [Subsingleton.elim M L]
  unfold gapCount
  rw [huniv]
  by_cases hg : Gap x y z k l L
  · have hf : ({L} : Finset (LinExt P)).filter (Gap x y z k l) = {L} := by
      apply Finset.filter_eq_self.mpr
      intro M hM
      have hML := Finset.mem_singleton.mp hM
      rwa [hML]
    rw [hf]
    simp [hg]
  · simp [hg]

theorem chain_before (h : ¬Nonchain P) (L : LinExt P) (x y : P) :
    before x y = if rankAt L x < rankAt L y then 1 else 0 := by
  let _ : Subsingleton (LinExt P) := linExt_subsingleton_of_notNonchain h
  have huniv : (univ : Finset (LinExt P)) = {L} := by
    ext M
    simp [Subsingleton.elim M L]
  unfold before
  rw [huniv]
  by_cases hl : rankAt L x < rankAt L y
  · have hf : ({L} : Finset (LinExt P)).filter
          (fun M => rankAt M x < rankAt M y) = {L} := by
      apply Finset.filter_eq_self.mpr
      intro M hM
      have hML := Finset.mem_singleton.mp hM
      rwa [hML]
    rw [hf]
    simp [hl]
  · have hle : rankAt L y ≤ rankAt L x := le_of_not_gt hl
    simp [hl,hle]

/-- In a chain, both diagonal counts cannot be positive at two distinct gaps. -/
theorem chain_cpc (h : ¬Nonchain P) : CPCAt P := by
  intro x y z _ _ _ k l _ _
  obtain ⟨L⟩ := linExt_nonempty P
  have ha := chain_gapCount h L x y z k l
  have hb := chain_gapCount h L x y z (k+1) (l+1)
  rw [ha,hb]
  by_cases h₁ : Gap x y z k l L
  · have h₂ : ¬ Gap x y z (k+1) (l+1) L := by
      intro hg
      unfold Gap at h₁ hg
      omega
    simp [h₁,h₂]
  · simp [h₁]

theorem chain_noBalanced (h : ¬Nonchain P) (a b : P) : ¬ Balanced a b := by
  obtain ⟨L⟩ := linExt_nonempty P
  unfold Balanced
  rw [chain_linExt_card h, chain_before h L]
  split_ifs <;> omega

/-- Every pair of distinct points is comparable in the rank order of
    an extension, so the two before counts partition the extension set. -/
theorem ext_before_add_reverse {a b : P} (hab : a ≠ b) :
    before a b + before b a = Fintype.card (LinExt P) := by
  have hfilter : (univ.filter (fun L : LinExt P => ¬rankAt L a < rankAt L b)) =
      univ.filter (fun L : LinExt P => rankAt L b < rankAt L a) := by
    ext L
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    have hne : rankAt L a ≠ rankAt L b := fun h => hab (rankAt_injective L h)
    omega
  unfold before
  rw [←hfilter, Finset.card_filter_add_card_filter_not]
  simp

/-- In an antichain every permutation is a valid linear extension. -/
def antichainRankPerm (h : ∀ a b : P, a ≤ b → a = b)
    (e : P ≃ Fin (Fintype.card P)) : LinExt P :=
  ⟨e,fun a b hab => by rw [h a b hab]⟩

def antichainLinExtEquiv (h : ∀ a b : P, a ≤ b → a = b) :
    LinExt P ≃ (P ≃ Fin (Fintype.card P)) where
  toFun := Subtype.val
  invFun := antichainRankPerm h
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

theorem antichain_linExt_card (h : ∀ a b : P, a ≤ b → a = b) :
    Fintype.card (LinExt P) = (Fintype.card P).factorial := by
  rw [Fintype.card_congr (antichainLinExtEquiv h)]
  exact Fintype.card_equiv (Fintype.equivFin P)

def antichainSwap (h : ∀ a b : P, a ≤ b → a = b) (a b : P) :
    LinExt P ≃ LinExt P where
  toFun L := antichainRankPerm h ((Equiv.swap a b).trans L.val)
  invFun L := antichainRankPerm h ((Equiv.swap a b).trans L.val)
  left_inv L := by apply Subtype.ext; ext x; simp [antichainRankPerm]
  right_inv L := by apply Subtype.ext; ext x; simp [antichainRankPerm]

theorem antichain_before_eq_reverse (h : ∀ a b : P, a ≤ b → a = b)
    (a b : P) : before a b = before b a := by
  unfold before
  apply Finset.card_equiv (antichainSwap h a b)
  intro L
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change rankAt L a < rankAt L b ↔
    rankAt (antichainRankPerm h ((Equiv.swap a b).trans L.val)) b <
      rankAt (antichainRankPerm h ((Equiv.swap a b).trans L.val)) a
  simp [rankAt,antichainRankPerm]

theorem antichain_before_half (h : ∀ a b : P, a ≤ b → a = b)
    (a b : P) (hab : a ≠ b) : 2 * before a b = Fintype.card (LinExt P) := by
  have hs := ext_before_add_reverse hab
  rw [←antichain_before_eq_reverse h a b] at hs
  omega

theorem antichain_balanced (h : ∀ a b : P, a ≤ b → a = b)
    (a b : P) (hab : a ≠ b) : Balanced a b := by
  have hs := antichain_before_half h a b hab
  unfold Balanced
  omega


section ExactCatalogue
variable [DecidableEq P] [DecidableRel (fun a b:P=>a≤b)]

/-- A word lists the original elements in increasing rank order. The
filter is genuinely executable on any finite explicitly decidable order. -/
def rankWord (L:LinExt P) : List P := List.ofFn L.val.symm

def wordValid (r:List P) : Bool :=
  r.all fun a=>r.all fun b=>decide (a≤b → r.idxOf a≤r.idxOf b)

def extensionCatalogue (enum:List P) : List (List P) :=
  enum.permutations'.filter wordValid

omit [DecidableEq P] [DecidableRel (fun a b:P=>a≤b)] in
theorem rankWord_nodup (L:LinExt P) : (rankWord L).Nodup :=
  List.nodup_ofFn_ofInjective L.val.symm.injective

omit [DecidableEq P] [DecidableRel (fun a b:P=>a≤b)] in
theorem rankWord_all (L:LinExt P) (x:P) : x∈rankWord L := by
  unfold rankWord
  rw [List.mem_ofFn]
  exact ⟨L.val x,L.val.symm_apply_apply x⟩

omit [DecidableRel (fun a b:P=>a≤b)] in
theorem rankWord_idx (L:LinExt P) (x:P) : (rankWord L).idxOf x=rankAt L x := by
  let i : Fin (rankWord L).length := ⟨rankAt L x,by
    simp [rankWord,rankAt]⟩
  have h := List.get_idxOf (rankWord_nodup L) i
  have hget : (rankWord L).get i=x := by
    simp [rankWord,i,rankAt]
  rw [hget] at h
  exact h

omit [DecidableRel (fun a b:P=>a≤b)] in
theorem rankWord_injective : Function.Injective (rankWord : LinExt P→List P) := by
  intro L K h
  apply Subtype.ext
  ext x
  change rankAt L x=rankAt K x
  exact (rankWord_idx L x).symm.trans ((congrArg (List.idxOf x) h).trans (rankWord_idx K x))

omit [Fintype P] in
theorem wordValid_iff (r:List P) :
    wordValid r=true ↔ ∀ a ∈ r, ∀ b ∈ r, a ≤ b → r.idxOf a ≤ r.idxOf b := by
  simp [wordValid,List.all_eq_true,imp_iff_not_or]

theorem rankWord_mem_catalogue (enum:List P) (hn:enum.Nodup) (ha:∀ x:P,x∈enum)
    (L:LinExt P) : rankWord L∈extensionCatalogue enum := by
  unfold extensionCatalogue
  rw [List.mem_filter,List.mem_permutations']
  refine ⟨?_,?_⟩
  · apply (List.perm_ext_iff_of_nodup (rankWord_nodup L) hn).mpr
    intro x
    simp [rankWord_all L x,ha x]
  · apply (wordValid_iff _).mpr
    intro a _ b _ hab
    rw [rankWord_idx,rankWord_idx]
    exact L.property a b hab

theorem catalogue_word_represented (enum:List P) (hn:enum.Nodup) (ha:∀ x:P,x∈enum)
    (r:List P) (hr:r∈extensionCatalogue enum) :
    ∃ L:LinExt P,rankWord L=r := by
  unfold extensionCatalogue at hr
  rw [List.mem_filter,List.mem_permutations'] at hr
  obtain ⟨hp,hvalid⟩ := hr
  have hnd : r.Nodup := hp.nodup_iff.mpr hn
  have hAll (x:P) : x∈r := hp.mem_iff.mpr (ha x)
  have hEnum : enum.toFinset=(Finset.univ:Finset P) := by ext x; simp [ha x]
  have hlen : r.length=Fintype.card P := by
    rw [hp.length_eq,←List.toFinset_card_of_nodup hn,hEnum,Finset.card_univ]
  let e : Fin r.length≃P := Equiv.ofBijective r.get
    ⟨List.nodup_iff_injective_get.mp hnd,fun x=>List.mem_iff_get.mp (hAll x)⟩
  let E : P≃Fin (Fintype.card P) := e.symm.trans (finCongr hlen)
  have hidx (x:P) : (E x).val=r.idxOf x := by
    have h := List.get_idxOf hnd (e.symm x)
    have hg : r.get (e.symm x)=x := e.apply_symm_apply x
    rw [hg] at h
    exact h.symm
  have hmono (a b:P) (hab:a≤b) : E a≤E b := by
    change (E a).val≤(E b).val
    rw [hidx,hidx]
    exact (wordValid_iff r).mp hvalid a (hAll a) b (hAll b) hab
  let L : LinExt P := ⟨E,hmono⟩
  refine ⟨L,?_⟩
  apply List.ext_getElem
  · simp [rankWord,hlen]
  · intro i hi1 hi2
    simp [rankWord,L,E,e]
    rfl

omit [Fintype P] in
theorem catalogue_nodup (enum:List P) (hn:enum.Nodup) : (extensionCatalogue enum).Nodup :=
  ((List.permutations_perm_permutations' enum).nodup_iff.mp (List.nodup_permutations _ hn)).filter _

/-- Exact checked-count theorem for any Boolean event expressed in the
rank map. Both directions of the bijection are proved, and the list is
duplicate-free. No generated certificate can omit a linear extension. -/
theorem catalogue_count_eq (enum:List P) (hn:enum.Nodup) (ha:∀ x:P,x∈enum)
    (test:(P→ℕ)→Bool) :
    (univ.filter fun L:LinExt P=>test (rankAt L)=true).card =
      ((extensionCatalogue enum).filter fun r=>test (fun x=>r.idxOf x)).length := by
  classical
  let B := (extensionCatalogue enum).filter fun r=>test (fun x=>r.idxOf x)
  have hB : B.Nodup := (catalogue_nodup enum hn).filter _
  rw [←List.toFinset_card_of_nodup hB]
  apply Finset.card_bij (fun L _=>rankWord L)
  · intro L hL
    have htest : test (rankAt L)=true := (Finset.mem_filter.mp hL).2
    simp only [List.mem_toFinset,B,List.mem_filter]
    refine ⟨rankWord_mem_catalogue enum hn ha L,?_⟩
    have he : (fun x=>(rankWord L).idxOf x)=rankAt L := funext (rankWord_idx L)
    rwa [he]
  · intro L _ K _ h
    exact rankWord_injective h
  · intro r hr
    simp only [List.mem_toFinset,B,List.mem_filter] at hr
    obtain ⟨L,hL⟩ := catalogue_word_represented enum hn ha r hr.1
    refine ⟨L,?_,hL⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have he : rankAt L=(fun x=>r.idxOf x) := by
      funext x
      rw [←hL,rankWord_idx]
    rw [he]
    exact hr.2

theorem catalogue_card_eq (enum:List P) (hn:enum.Nodup) (ha:∀ x:P,x∈enum) :
    Fintype.card (LinExt P)=(extensionCatalogue enum).length := by
  simpa using catalogue_count_eq enum hn ha (fun _=>true)

theorem catalogue_before_eq (enum:List P) (hn:enum.Nodup) (ha:∀x:P,x∈enum) (x y:P) :
    before x y=((extensionCatalogue enum).filter fun r=>decide (r.idxOf x<r.idxOf y)).length := by
  simpa [before] using catalogue_count_eq enum hn ha (fun rank=>decide (rank x<rank y))

theorem catalogue_gap_eq (enum:List P) (hn:enum.Nodup) (ha:∀x:P,x∈enum)
    (x y z:P) (k l:ℕ) :
    gapCount x y z k l=((extensionCatalogue enum).filter fun r=>
      decide (r.idxOf y=r.idxOf x+k ∧ r.idxOf z=r.idxOf y+l)).length := by
  let test (rank:P→ℕ) := decide (rank y=rank x+k ∧ rank z=rank y+l)
  have he : (univ.filter (Gap x y z k l)) =
      (univ.filter fun L:LinExt P=>test (rankAt L)=true) := by
    ext L; simp [test,Gap]
  unfold gapCount
  rw [he]
  exact catalogue_count_eq enum hn ha test

theorem catalogue_joint_eq (enum:List P) (hn:enum.Nodup) (ha:∀x:P,x∈enum)
    (a b x y z:P) (k l:ℕ) :
    joint a b x y z k l=((extensionCatalogue enum).filter fun r=>
      decide ((r.idxOf y=r.idxOf x+k ∧ r.idxOf z=r.idxOf y+l) ∧ r.idxOf a<r.idxOf b)).length := by
  let test (rank:P→ℕ) := decide ((rank y=rank x+k ∧ rank z=rank y+l) ∧ rank a<rank b)
  have he : (univ.filter fun L:LinExt P=>Gap x y z k l L ∧ rankAt L a<rankAt L b) =
      (univ.filter fun L:LinExt P=>test (rankAt L)=true) := by
    ext L
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    simp [test,Gap]
  unfold joint
  rw [he]
  exact catalogue_count_eq enum hn ha test

end ExactCatalogue



/-- The two-element chain with one isolated point, the sharp 1/3 example. -/
inductive Sharp21
| a | b | c
deriving DecidableEq, Fintype

instance : LE Sharp21 :=
  ⟨fun x y => x = y ∨ (x = .a ∧ y = .b)⟩

instance : DecidableRel (fun x y : Sharp21 => x ≤ y) :=
  fun x y => inferInstanceAs (Decidable (x = y ∨ (x = .a ∧ y = .b)))

instance : PartialOrder Sharp21 where
  le x y := x = y ∨ (x = .a ∧ y = .b)
  le_refl := by intro x; cases x <;> decide
  le_trans := by intro x y z; cases x <;> cases y <;> cases z <;> decide
  le_antisymm := by intro x y; cases x <;> cases y <;> decide +kernel

def sharp21Enum : List Sharp21 := [.a,.b,.c]

theorem sharp21Enum_nodup : sharp21Enum.Nodup := by decide

theorem sharp21Enum_all (x : Sharp21) : x ∈ sharp21Enum := by cases x <;> decide

theorem sharp21_card : Fintype.card (LinExt Sharp21) = 3 := by
  rw [catalogue_card_eq sharp21Enum sharp21Enum_nodup sharp21Enum_all]
  decide +kernel

def sharp21Expected (x y : Sharp21) : Nat :=
  match x,y with
  | .a,.b => 3
  | .a,.c => 2
  | .b,.c => 1
  | .c,.a => 1
  | .c,.b => 2
  | _,_ => 0

theorem sharp21_before (x y : Sharp21) : before x y = sharp21Expected x y := by
  rw [catalogue_before_eq sharp21Enum sharp21Enum_nodup sharp21Enum_all]
  cases x <;> cases y <;> decide +kernel

theorem sharp21_nonchain : Nonchain Sharp21 := by
  refine ⟨.a,.c,?_,?_⟩ <;> decide

theorem sharp21_best :
    (∃ x y : Sharp21, Balanced x y) ∧
    (∀ x y : Sharp21, 3 * min (before x y) (before y x) ≤ Fintype.card (LinExt Sharp21)) ∧
    (∃ x y : Sharp21, 3 * min (before x y) (before y x) = Fintype.card (LinExt Sharp21)) := by
  refine ⟨⟨.a,.c,?_⟩, ?_, ⟨.a,.c,?_⟩⟩
  · unfold Balanced
    rw [sharp21_card, sharp21_before]
    decide +kernel
  · intro x y
    simp only [sharp21_before, sharp21_card]
    cases x <;> cases y <;> decide +kernel
  · simp only [sharp21_before, sharp21_card]
    decide +kernel

/-- Five-element antichain, where the ordinary CPC inequality is strict. -/
inductive SharpAnti5
| a | b | c | d | e
deriving DecidableEq, Fintype

instance : LE SharpAnti5 := ⟨fun x y => x=y⟩

instance : DecidableRel (fun x y : SharpAnti5 => x ≤ y) :=
  fun x y => inferInstanceAs (Decidable (x=y))

instance : PartialOrder SharpAnti5 where
  le x y := x = y
  le_refl := by intro x; rfl
  le_trans := by intro x y z; exact Eq.trans
  le_antisymm := by intro x y h _; exact h

def sharpAnti5Enum : List SharpAnti5 := [.a,.b,.c,.d,.e]

theorem sharpAnti5Enum_nodup : sharpAnti5Enum.Nodup := by decide

theorem sharpAnti5Enum_all (x : SharpAnti5) : x ∈ sharpAnti5Enum := by cases x <;> decide

theorem sharpAnti5_card : Fintype.card (LinExt SharpAnti5) = 120 := by
  rw [catalogue_card_eq sharpAnti5Enum sharpAnti5Enum_nodup sharpAnti5Enum_all]
  decide +kernel

theorem sharpAnti5_gaps :
    gapCount SharpAnti5.a .b .c 1 1 = 6 ∧
    gapCount SharpAnti5.a .b .c 2 1 = 4 ∧
    gapCount SharpAnti5.a .b .c 1 2 = 4 ∧
    gapCount SharpAnti5.a .b .c 2 2 = 2 := by
  simp only [catalogue_gap_eq sharpAnti5Enum sharpAnti5Enum_nodup sharpAnti5Enum_all]
  decide +kernel

theorem sharpAnti5_strict_CPC :
    gapCount SharpAnti5.a .b .c 1 1 * gapCount SharpAnti5.a .b .c 2 2 <
    gapCount SharpAnti5.a .b .c 2 1 * gapCount SharpAnti5.a .b .c 1 2 := by
  rcases sharpAnti5_gaps with ⟨h1,h2,h3,h4⟩
  rw [h1,h2,h3,h4]
  decide +kernel


/-- Two-level likelihood: u copies of each a-before-b extension, v copies of
each reverse extension. No arbitrary redistribution within either side. -/
def tilted (a b : P) (u v : ℕ) (x y z : P) (k l : ℕ) : ℕ :=
  u * joint a b x y z k l + v * joint b a x y z k l

def CrossStable (a b : P) (u v : ℕ) : Prop :=
  ∀ x y z : P, x ≠ y → y ≠ z → x ≠ z → ∀ k l : ℕ, 0 < k → 0 < l →
    tilted a b u v x y z k l * tilted a b u v x y z (k+1) (l+1) ≤
      tilted a b u v x y z (k+1) l * tilted a b u v x y z k (l+1)

/-- A single segment of extension measures from uniform to a fair
comparison. Homogeneous integer coordinates represent all rational mixtures. -/
def FairSegment (a b : P) : Prop :=
  a ≠ b ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u ≤ 2*v ∧ v ≤ 2*u ∧
    u * before a b = v * before b a ∧
    ∀ r s : ℕ, 0 < r+s → CrossStable a b (r+s*u) (r+s*v)

def FairGapTransport : Prop :=
  ∀ (P : Type u) [Fintype P] [PartialOrder P], Nonchain P → ∃ a b : P, FairSegment a b


theorem joint_split {a b : P} (hab : a ≠ b) (x y z : P) (k l : ℕ) :
    joint a b x y z k l + joint b a x y z k l = gapCount x y z k l := by
  let S := univ.filter (Gap x y z k l)
  have h := card_filter_add_card_filter_not (s := S)
    (fun L : LinExt P => rankAt L a < rankAt L b)
  have flip (L : LinExt P) : (¬ rankAt L a < rankAt L b) ↔ rankAt L b < rankAt L a := by
    have hne := (rankAt_injective L).ne hab
    omega
  simpa only [S, filter_filter, flip, joint, gapCount] using h

theorem FairSegment.balanced {a b : P} (h : FairSegment a b) : Balanced a b := by
  obtain ⟨hab,u,v,hu,hv,huv,hvu,he,_⟩ := h
  have h₁ : before a b ≤ 2 * before b a := by
    apply Nat.le_of_mul_le_mul_left _ hu
    rw [he, mul_left_comm, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hvu
  have h₂ : before b a ≤ 2 * before a b := by
    apply Nat.le_of_mul_le_mul_left _ hv
    rw [← he, mul_left_comm, ← mul_assoc]
    exact Nat.mul_le_mul_right _ huv
  unfold Balanced
  rw [← ext_before_add_reverse hab]
  omega

theorem before_zero_of_ge {a b : P} (h : b ≤ a) : before a b = 0 := by
  unfold before
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro L hL
  exact (not_lt_of_ge (show rankAt L b ≤ rankAt L a from L.property b a h))
    (mem_filter.mp hL).2

theorem FairSegment.incomp {a b : P} (h : FairSegment a b) : ¬ a ≤ b ∧ ¬ b ≤ a := by
  have hb := h.balanced
  have hc := linExt_card_pos P
  have he := ext_before_add_reverse h.1
  unfold Balanced at hb
  constructor <;> intro hle <;> have := before_zero_of_ge hle <;> omega

theorem FairSegment.ordinary {a b : P} (h : FairSegment a b) : CPCAt P := by
  obtain ⟨hab,u,v,_,_,_,_,_,hs⟩ := h
  intro x y z hxy hyz hxz k l hk hl
  simpa only [tilted,zero_mul,add_zero,one_mul,joint_split hab] using
    hs 1 0 (by decide) x y z hxy hyz hxz k l hk hl

theorem transport_implies_balance (h : FairGapTransport.{u}) : OneThirdTwoThirds.{u} := by
  intro P _ _ hn
  obtain ⟨a,b,hf⟩ := h P hn
  exact ⟨a,b,hf.balanced⟩

theorem transport_implies_cpc (h : FairGapTransport.{u}) : CrossProductConjecture.{u} := by
  intro P _ _
  by_cases hn : Nonchain P
  · obtain ⟨_,_,hf⟩ := h P hn
    exact hf.ordinary
  · exact chain_cpc hn

/-- A fair endpoint on a neutral CPC ray incurs no extra requirement. -/
theorem half_pair_transport {a b : P} (hne : a ≠ b)
    (he : before a b = before b a) (hc : CPCAt P) : FairSegment a b := by
  refine ⟨hne,1,1,by decide,by decide,by decide,by decide,by simpa using he,?_⟩
  intro r s _ x y z hxy hyz hxz k l hk hl
  have h := hc x y z hxy hyz hxz k l hk hl
  simp only [tilted, mul_one, ← mul_add, joint_split hne]
  nlinarith only [Nat.mul_le_mul_left ((r+s)*(r+s)) h]

/-- The five-element obstruction has two covering chains a<d and b<c<e,
and only two additional cross-chain comparisons b<d and a<e. -/
inductive Hinge
  | a | b | c | d | e
  deriving DecidableEq, Fintype

namespace Hinge
instance : LE Hinge := ⟨fun x y => x = y ∨
  (x = a ∧ (y = d ∨ y = e)) ∨ (x = b ∧ (y = c ∨ y = d ∨ y = e)) ∨ (x = c ∧ y = e)⟩
instance : DecidableRel (fun x y : Hinge => x ≤ y) := fun x y =>
  inferInstanceAs (Decidable (x = y ∨
    (x = a ∧ (y = d ∨ y = e)) ∨ (x = b ∧ (y = c ∨ y = d ∨ y = e)) ∨ (x = c ∧ y = e)))
instance : PartialOrder Hinge where
  le_refl := by intro x; cases x <;> decide
  le_trans := by intro x y z; cases x <;> cases y <;> cases z <;> decide
  le_antisymm := by intro x y; cases x <;> cases y <;> decide
end Hinge

open Hinge

def hingeEnum := [a,b,c,d,e]
theorem hinge_all : ∀ x : Hinge, x ∈ hingeEnum := by decide
theorem hinge_nodup : hingeEnum.Nodup := by decide
theorem hinge_nonchain : Nonchain Hinge := ⟨a,b,by decide,by decide⟩

theorem hinge_width_two :
    ∀ x y z : Hinge, x≤y ∨ y≤x ∨ x≤z ∨ z≤x ∨ y≤z ∨ z≤y := by decide

theorem hinge_card : Fintype.card (LinExt Hinge) = 8 := by
  rw [catalogue_card_eq hingeEnum hinge_nodup hinge_all]
  decide +kernel

theorem hinge_balanced : Balanced a b := by
  rw [Balanced,hinge_card,catalogue_before_eq hingeEnum hinge_nodup hinge_all]
  decide +kernel

/-- A singleton square carrying exactly one rare comparison on a diagonal
corner. Uniform CPC is tight; any relative boost to that side breaks it. -/
def Exposed (p q x y z : P) : Prop :=
  x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
  gapCount x y z 1 1 = 1 ∧ gapCount x y z 2 1 = 1 ∧
  gapCount x y z 1 2 = 1 ∧ gapCount x y z 2 2 = 1 ∧
  joint p q x y z 1 1 + joint p q x y z 2 2 = 1 ∧
  joint p q x y z 1 2 = 0 ∧ joint p q x y z 2 1 = 0

theorem exposed_blocks {p q x y z : P} (hne : p ≠ q) (h : Exposed p q x y z)
    {u v : ℕ} (hv : 0 < v) (hu : v < u) : ¬ CrossStable p q u v := by
  obtain ⟨hxy,hyz,hxz,h11,h21,h12,h22,hd,hp12,hp21⟩ := h
  intro hc
  have hh := hc x y z hxy hyz hxz 1 1 (by decide) (by decide)
  have aux (k l : ℕ) (hk : gapCount x y z k l = 1) :
      joint q p x y z k l = 1 - joint p q x y z k l := by
    have := joint_split hne x y z k l
    omega
  have hj : joint p q x y z 1 1 = 1 ∧ joint p q x y z 2 2 = 0 ∨
      joint p q x y z 1 1 = 0 ∧ joint p q x y z 2 2 = 1 := by omega
  rcases hj with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    norm_num [tilted, aux 1 1 h11, aux 2 1 h21, aux 1 2 h12, aux 2 2 h22,
      h₁,h₂,hp12,hp21] at hh <;> nlinarith

theorem crossStable_swap {p q : P} {u v : ℕ} (h : CrossStable p q u v) :
    CrossStable q p v u := by
  intro x y z hxy hyz hxz k l hk hl
  simpa only [tilted, add_comm] using h x y z hxy hyz hxz k l hk hl

set_option synthInstance.maxSize 4096 in
theorem hinge_exposure :
    ∀ p q : Hinge, before p q < before q p → 0 < before p q →
      Exposed p q a d e ∨ Exposed p q b a d := by
  simp only [Exposed, catalogue_before_eq hingeEnum hinge_nodup hinge_all,
    catalogue_joint_eq hingeEnum hinge_nodup hinge_all,
    catalogue_gap_eq hingeEnum hinge_nodup hinge_all]
  decide +kernel

theorem hinge_no_half :
    ∀ p q : Hinge, p ≠ q → before p q ≠ before q p := by
  simp only [catalogue_before_eq hingeEnum hinge_nodup hinge_all]
  decide +kernel

theorem hinge_tilt_obstruction (p q : Hinge) (hp : 0 < before p q)
    (hlt : before p q < before q p) {u v : ℕ} (hv : 0 < v) (hu : v < u) :
    ¬ CrossStable p q u v := by
  have hne : p ≠ q := by intro h; subst q; exact lt_irrefl _ hlt
  rcases hinge_exposure p q hlt hp with h|h
  · exact exposed_blocks hne h hv hu
  · exact exposed_blocks hne h hv hu

/-- Failure already at the fair endpoint, even with no distortion bound. -/
theorem hinge_no_fair_endpoint (p q : Hinge) (hne : p ≠ q) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (he : u * before p q = v * before q p) :
    ¬ CrossStable p q u v := by
  intro h
  rcases lt_or_gt_of_ne (hinge_no_half p q hne) with hlt|hlt
  · have hp : 0 < before p q := by nlinarith
    have huv : v < u := by nlinarith
    exact hinge_tilt_obstruction p q hp hlt hv huv h
  · have hq : 0 < before q p := by nlinarith
    have hvu : u < v := by nlinarith
    exact hinge_tilt_obstruction q p hq hlt hu hvu (crossStable_swap h)

theorem hinge_no_segment : ¬ ∃ p q : Hinge, FairSegment p q := by
  rintro ⟨p,q,hne,u,v,hu,hv,_,_,he,h⟩
  exact hinge_no_fair_endpoint p q hne hu hv he (by simpa using h 0 1 (by decide))

theorem fairGapTransport_refuted : ¬ FairGapTransport.{0} :=
  fun h => hinge_no_segment (h Hinge hinge_nonchain)

theorem hinge_cpc : CPCAt Hinge := by
  have base : ∀ x y z : Hinge, gapCount x y z 1 1 * gapCount x y z 2 2 ≤
      gapCount x y z 2 1 * gapCount x y z 1 2 := by
    simp only [catalogue_gap_eq hingeEnum hinge_nodup hinge_all]
    decide +kernel
  intro x y z _ _ _ k l hk hl
  by_cases h : 5 ≤ (k+1)+(l+1)
  · rw [gapCount_zero_of_large x y z (k+1) (l+1) (by rw [show Fintype.card Hinge = 5 by decide]; exact h)]
    simp
  · obtain ⟨rfl,rfl⟩ : k = 1 ∧ l = 1 := by omega
    exact base x y z

theorem hinge_separates : CPCAt Hinge ∧ (∃ p q : Hinge, Balanced p q) ∧
    ¬ ∃ p q : Hinge, FairSegment p q :=
  ⟨hinge_cpc, ⟨a,b,hinge_balanced⟩, hinge_no_segment⟩


/-- The native ordinal sum appends a chain, above every original element. -/
abbrev PaddedOrder (P : Type u) (m : ℕ) := P ⊕ₗ Fin m

theorem pad_card88 (P : Type u) [Fintype P] (m : ℕ) :
    Fintype.card (PaddedOrder P m) = Fintype.card P + m := by
  simp [PaddedOrder,Fintype.card_lex,Fintype.card_sum]

def padExtend88 (m : ℕ) (L : LinExt P) : LinExt (PaddedOrder P m) := by
  let E : PaddedOrder P m ≃ Fin (Fintype.card (PaddedOrder P m)) :=
    (ofLex.trans (Equiv.sumCongr L.val (Equiv.refl (Fin m)))).trans
      (finSumFinEquiv.trans (finCongr (pad_card88 P m).symm))
  refine ⟨E,?_⟩
  rintro (a|a) (b|b) hab
  · change (E (Sum.inlₗ a)).val ≤ (E (Sum.inlₗ b)).val
    change (L.val a).val ≤ (L.val b).val
    exact L.property a b (Sum.Lex.inl_le_inl_iff.mp hab)
  · change (E (Sum.inlₗ a)).val ≤ (E (Sum.inrₗ b)).val
    change (L.val a).val ≤ Fintype.card P + b.val
    have h := (L.val a).isLt
    omega
  · exact False.elim (Sum.Lex.not_inr_le_inl hab)
  · change (E (Sum.inrₗ a)).val ≤ (E (Sum.inrₗ b)).val
    change Fintype.card P + a.val ≤ Fintype.card P + b.val
    have h : a ≤ b := Sum.Lex.inr_le_inr_iff.mp hab
    omega

theorem pad_rank88 (m : ℕ) (L : LinExt P) (x : P) :
    rankAt (padExtend88 m L) (Sum.inlₗ x) = rankAt L x := by
  rfl

theorem pad_rank_suffix88 (m : ℕ) (L : LinExt P) (j : Fin m) :
    rankAt (padExtend88 m L) (Sum.inrₗ j) = Fintype.card P + j.val := by
  rfl

theorem pad_original_lt_suffix88 (m : ℕ) (L : LinExt (PaddedOrder P m)) (x : P) (j : Fin m) :
    L.val (Sum.inlₗ x) < L.val (Sum.inrₗ j) := by
  apply lt_of_le_of_ne (L.property _ _ (Sum.Lex.inl_le_inr x j))
  intro he
  have h := L.val.injective he
  have hh := congrArg ofLex h
  cases hh

/-- All original ranks are forced into the initial interval by counting
the m strictly greater suffix ranks. -/
theorem pad_original_bound88 (m : ℕ) (L : LinExt (PaddedOrder P m)) (x : P) :
    rankAt L (Sum.inlₗ x) < Fintype.card P := by
  classical
  let f : Fin m → Fin (Fintype.card (PaddedOrder P m)) := fun j => L.val (Sum.inrₗ j)
  have hf : Function.Injective f := by
    intro i j h
    have he := L.val.injective h
    exact Sum.inr.inj (congrArg ofLex he)
  have hsub : (Finset.univ.image f) ⊆ Finset.Ioi (L.val (Sum.inlₗ x)) := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Ioi.mpr (pad_original_lt_suffix88 m L x j)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin,Fin.card_Ioi] at hc
  change m ≤ Fintype.card (PaddedOrder P m) - 1 - rankAt L (Sum.inlₗ x) at hc
  have hb : rankAt L (Sum.inlₗ x) < Fintype.card (PaddedOrder P m) := (L.val (Sum.inlₗ x)).isLt
  have hcard := pad_card88 P m
  omega

/-- Conversely, the suffix must occupy the last m positions. -/
theorem pad_suffix_bound88 (m : ℕ) (L : LinExt (PaddedOrder P m)) (j : Fin m) :
    Fintype.card P ≤ rankAt L (Sum.inrₗ j) := by
  classical
  let f : P → Fin (Fintype.card (PaddedOrder P m)) := fun x => L.val (Sum.inlₗ x)
  have hf : Function.Injective f := by
    intro x y h
    have he := L.val.injective h
    exact Sum.inl.inj (congrArg ofLex he)
  have hsub : (Finset.univ.image f) ⊆ Finset.Iio (L.val (Sum.inrₗ j)) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Iio.mpr (pad_original_lt_suffix88 m L x j)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fin.card_Iio] at hc
  exact hc

def padRestrict88 (m : ℕ) (L : LinExt (PaddedOrder P m)) : LinExt P := by
  let f : P → Fin (Fintype.card P) := fun x => ⟨rankAt L (Sum.inlₗ x),pad_original_bound88 m L x⟩
  have hf : Function.Injective f := by
    intro x y h
    have he' : rankAt L (Sum.inlₗ x) = rankAt L (Sum.inlₗ y) := congrArg (fun t : Fin (Fintype.card P) => t.val) h
    have he := L.val.injective (Fin.ext he')
    exact Sum.inl.inj (congrArg ofLex he)
  have hb : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by simp⟩
  refine ⟨Equiv.ofBijective f hb,?_⟩
  intro x y h
  change rankAt L (Sum.inlₗ x) ≤ rankAt L (Sum.inlₗ y)
  exact L.property _ _ (Sum.Lex.inl_le_inl_iff.mpr h)

theorem pad_restrict_rank88 (m : ℕ) (L : LinExt (PaddedOrder P m)) (x : P) :
    rankAt (padRestrict88 m L) x = rankAt L (Sum.inlₗ x) := rfl

/-- The ordered suffix rank map is a strict self-embedding of Fin m and
hence the identity. This also covers the empty suffix. -/
theorem pad_suffix_exact88 (m : ℕ) (L : LinExt (PaddedOrder P m)) (j : Fin m) :
    rankAt L (Sum.inrₗ j) = Fintype.card P + j.val := by
  let f : Fin m → Fin m := fun i =>
    ⟨rankAt L (Sum.inrₗ i) - Fintype.card P,by
      have h : rankAt L (Sum.inrₗ i) < Fintype.card (PaddedOrder P m) := (L.val (Sum.inrₗ i)).isLt
      have hcard := pad_card88 P m
      have hi := i.isLt
      omega⟩
  have hs : StrictMono f := by
    intro a b hab
    have hle := L.property (Sum.inrₗ a) (Sum.inrₗ b) (Sum.Lex.inr_le_inr_iff.mpr (le_of_lt hab))
    have hne : L.val (Sum.inrₗ a) ≠ L.val (Sum.inrₗ b) := by
      intro h
      have he := L.val.injective h
      exact (ne_of_lt hab) (Sum.inr.inj (congrArg ofLex he))
    have hlt' : L.val (Sum.inrₗ a) < L.val (Sum.inrₗ b) := lt_of_le_of_ne hle hne
    have hlt : rankAt L (Sum.inrₗ a) < rankAt L (Sum.inrₗ b) := hlt'
    have ha := pad_suffix_bound88 m L a
    change rankAt L (Sum.inrₗ a) - Fintype.card P <
      rankAt L (Sum.inrₗ b) - Fintype.card P
    omega
  have he := congrFun hs.eq_id j
  have hh := congrArg Fin.val he
  change rankAt L (Sum.inrₗ j) - Fintype.card P = j.val at hh
  have hb := pad_suffix_bound88 m L j
  omega

/-- Exact extension-space equivalence, not merely equality of total counts. -/
def padLinExtEquiv88 (P : Type u) [Fintype P] [PartialOrder P] (m : ℕ) :
    LinExt P ≃ LinExt (PaddedOrder P m) where
  toFun := padExtend88 m
  invFun := padRestrict88 m
  left_inv L := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply Fin.ext
    change rankAt (padRestrict88 m (padExtend88 m L)) x = rankAt L x
    rw [pad_restrict_rank88,pad_rank88]
  right_inv L := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    apply Fin.ext
    rcases x with a|b
    · change rankAt (padExtend88 m (padRestrict88 m L)) (Sum.inlₗ a) = rankAt L (Sum.inlₗ a)
      rw [pad_rank88,pad_restrict_rank88]
    · change rankAt (padExtend88 m (padRestrict88 m L)) (Sum.inrₗ b) = rankAt L (Sum.inrₗ b)
      rw [pad_rank_suffix88,pad_suffix_exact88]

theorem pad_linExt_card88 (m : ℕ) :
    Fintype.card (LinExt (PaddedOrder P m)) = Fintype.card (LinExt P) :=
  (Fintype.card_congr (padLinExtEquiv88 P m)).symm

theorem pad_filter_count88 (m : ℕ) (A : LinExt P → Prop)
    (B : LinExt (PaddedOrder P m) → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ L, A L ↔ B (padExtend88 m L)) :
    (Finset.univ.filter A).card = (Finset.univ.filter B).card := by
  apply Finset.card_bijective (padLinExtEquiv88 P m) (padLinExtEquiv88 P m).bijective
  intro i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change A i ↔ B (padExtend88 m i)
  exact h i

theorem pad_before88 (m : ℕ) (x y : P) :
    before (Sum.inlₗ x : PaddedOrder P m) (Sum.inlₗ y) = before x y := by
  unfold before
  symm
  apply pad_filter_count88 m
  intro i
  rw [pad_rank88,pad_rank88]

theorem pad_gapCount88 (m : ℕ) (x y z : P) (k l : ℕ) :
    gapCount (Sum.inlₗ x : PaddedOrder P m) (Sum.inlₗ y) (Sum.inlₗ z) k l =
      gapCount x y z k l := by
  unfold gapCount
  symm
  apply pad_filter_count88 m
  intro i
  unfold Gap
  simp only [pad_rank88]

theorem pad_joint88 (m : ℕ) (a b x y z : P) (k l : ℕ) :
    joint (Sum.inlₗ a : PaddedOrder P m) (Sum.inlₗ b)
      (Sum.inlₗ x) (Sum.inlₗ y) (Sum.inlₗ z) k l = joint a b x y z k l := by
  unfold joint
  symm
  apply pad_filter_count88 m
  intro i
  unfold Gap
  simp only [pad_rank88]

theorem pad_tilted88 (m : ℕ) (a b : P) (u v : ℕ) (x y z : P) (k l : ℕ) :
    tilted (Sum.inlₗ a : PaddedOrder P m) (Sum.inlₗ b) u v
      (Sum.inlₗ x) (Sum.inlₗ y) (Sum.inlₗ z) k l = tilted a b u v x y z k l := by
  unfold tilted
  rw [pad_joint88,pad_joint88]

omit [Fintype P] in
theorem pad_nonchain88 (m : ℕ) (hn : Nonchain P) :
    Nonchain (PaddedOrder P m) := by
  obtain ⟨a,b,hab,hba⟩ := hn
  exact ⟨Sum.inlₗ a,Sum.inlₗ b,
    fun h => hab (Sum.Lex.inl_le_inl_iff.mp h),
    fun h => hba (Sum.Lex.inl_le_inl_iff.mp h)⟩

theorem pad_fairSegment_restrict88 (m : ℕ) (a b : P)
    (h : FairSegment (Sum.inlₗ a : PaddedOrder P m) (Sum.inlₗ b)) :
    FairSegment a b := by
  obtain ⟨hne,u,v,hu,hv,huv,hvu,hcomp,hstable⟩ := h
  refine ⟨fun he => hne (congrArg (Sum.inlₗ : P → PaddedOrder P m) he),
    u,v,hu,hv,huv,hvu,?_,?_⟩
  · simpa only [pad_before88] using hcomp
  · intro r s hrs
    have hs := hstable r s hrs
    intro x y z hxy hyz hxz k l hk hl
    have h' := hs (Sum.inlₗ x) (Sum.inlₗ y) (Sum.inlₗ z)
      (fun e => hxy (Sum.inl.inj (congrArg ofLex e)))
      (fun e => hyz (Sum.inl.inj (congrArg ofLex e)))
      (fun e => hxz (Sum.inl.inj (congrArg ofLex e))) k l hk hl
    simpa only [pad_tilted88] using h'

theorem pad_noFairSegment88 (m : ℕ) (h : ¬ ∃ a b : P, FairSegment a b) :
    ¬ ∃ a b : PaddedOrder P m, FairSegment a b := by
  rintro ⟨a,b,hf⟩
  have hi := hf.incomp
  rcases a with a|a <;> rcases b with b|b
  · exact h ⟨a,b,pad_fairSegment_restrict88 m a b hf⟩
  · exact hi.1 (Sum.Lex.inl_le_inr a b)
  · exact hi.2 (Sum.Lex.inl_le_inr b a)
  · rcases le_total a b with hab|hba
    · exact hi.1 (Sum.Lex.inr_le_inr_iff.mpr hab)
    · exact hi.2 (Sum.Lex.inr_le_inr_iff.mpr hba)

theorem pad_failure88 (h : ¬ ∃ a b : P, FairSegment a b) (hn : Nonchain P) (m : ℕ) :
    Nonchain (PaddedOrder P m) ∧
      ¬ ∃ a b : PaddedOrder P m, FairSegment a b :=
  ⟨pad_nonchain88 m hn,pad_noFairSegment88 m h⟩

/-- The same five-element obstruction persists at every larger finite order. -/
theorem hinge_padding_all_size88 (n : ℕ) (hn : 5 ≤ n) :
    Fintype.card (PaddedOrder Hinge (n-5)) = n ∧
      Nonchain (PaddedOrder Hinge (n-5)) ∧
      ¬ ∃ a b : PaddedOrder Hinge (n-5), FairSegment a b := by
  have hp : Fintype.card Hinge=5 := by decide
  exact ⟨by rw [pad_card88,hp]; omega,
    pad_failure88 hinge_no_segment hinge_nonchain (n-5)⟩


/-- If the upper-right gap corner cannot occur, all likelihood ratios pass. -/
theorem joint_le_gap (p q x y z : P) (k l : ℕ) :
    joint p q x y z k l ≤ gapCount x y z k l := by
  apply card_le_card
  intro L h
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩

theorem small_crossStable (hs : Fintype.card P ≤ 4) (p q : P) (u v : ℕ) :
    CrossStable p q u v := by
  intro x y z _ _ _ k l hk hl
  have h0 := gapCount_zero_of_large x y z (k+1) (l+1) (by omega)
  have h1 (a b : P) := Nat.eq_zero_of_le_zero ((joint_le_gap a b x y z (k+1) (l+1)).trans h0.le)
  simp [tilted,h1]

theorem small_segment_iff (hs : Fintype.card P ≤ 4) (p q : P) (hpq : p ≠ q) :
    FairSegment p q ↔ Balanced p q := by
  refine ⟨FairSegment.balanced,fun h => ?_⟩
  have he := ext_before_add_reverse hpq
  have hc := linExt_card_pos P
  unfold Balanced at h
  exact ⟨hpq,before q p,before p q,by omega,by omega,by omega,by omega,
    Nat.mul_comm _ _,fun _ _ _ => small_crossStable hs p q _ _⟩

theorem sharp21_segment : FairSegment Sharp21.a Sharp21.c := by
  apply (small_segment_iff (by decide) _ _ (by decide)).mpr
  rw [Balanced,sharp21_card,sharp21_before]
  decide

theorem sharp21_requires_two (p q : Sharp21) (hne : p ≠ q) (u v : ℕ)
    (hu : 0 < u) (hv : 0 < v) (he : u * before p q = v * before q p) :
    u = 2*v ∨ v = 2*u := by
  rw [sharp21_before,sharp21_before] at he
  cases p <;> cases q <;> simp [sharp21Expected] at he hne <;> omega

/-- A control on the same obstruction. Duplicate exactly the extensions
starting a,b,c. This distinguishes words on the SAME side of a<b. -/
def bonusWord (r : Hinge → ℕ) : Bool := decide (r a = 0 ∧ r b = 1 ∧ r c = 2)

def bonusGap (x y z : Hinge) (k l : ℕ) : ℕ :=
  (univ.filter fun L : LinExt Hinge => Gap x y z k l L ∧ bonusWord (rankAt L) = true).card

theorem bonus_table (x y z : Hinge) (k l : ℕ) :
    bonusGap x y z k l = ((extensionCatalogue hingeEnum).filter fun r =>
      decide ((r.idxOf y = r.idxOf x + k ∧ r.idxOf z = r.idxOf y + l) ∧
        bonusWord (fun t => r.idxOf t) = true)).length := by
  let test := fun r : Hinge → ℕ =>
    decide ((r y = r x+k ∧ r z = r y+l) ∧ bonusWord r = true)
  have h := catalogue_count_eq hingeEnum hinge_nodup hinge_all test
  have he : (univ.filter fun L : LinExt Hinge => Gap x y z k l L ∧ bonusWord (rankAt L) = true) =
      (univ.filter fun L : LinExt Hinge => test (rankAt L) = true) := by
    ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simp [Gap,test]
  unfold bonusGap
  rw [he]
  exact h

def bonusBefore (p q : Hinge) : ℕ :=
  (univ.filter fun L : LinExt Hinge =>
    decide (rankAt L p < rankAt L q ∧ bonusWord (rankAt L) = true) = true).card

theorem bonus_fair :
    before a b = 3 ∧ before b a = 5 ∧ bonusBefore a b = 2 ∧ bonusBefore b a = 0 := by
  have ht (p q : Hinge) := catalogue_count_eq hingeEnum hinge_nodup hinge_all
    (fun r => decide (r p < r q ∧ bonusWord r = true))
  unfold bonusBefore
  rw [ht a b,ht b a,catalogue_before_eq hingeEnum hinge_nodup hinge_all,
    catalogue_before_eq hingeEnum hinge_nodup hinge_all]
  decide +kernel

def enrichedGap (r s : ℕ) (x y z : Hinge) (k l : ℕ) :=
  r * gapCount x y z k l + s * bonusGap x y z k l

set_option synthInstance.maxSize 4096 in
theorem hinge_coefficients : ∀ x y z : Hinge,
    bonusGap x y z 1 1 * bonusGap x y z 2 2 ≤ bonusGap x y z 2 1 * bonusGap x y z 1 2 ∧
    gapCount x y z 1 1 * bonusGap x y z 2 2 + bonusGap x y z 1 1 * gapCount x y z 2 2 ≤
    gapCount x y z 2 1 * bonusGap x y z 1 2 + bonusGap x y z 2 1 * gapCount x y z 1 2 := by
  simp only [bonus_table,catalogue_gap_eq hingeEnum hinge_nodup hinge_all]
  decide +kernel

theorem hinge_bonus_stable (r s : ℕ) (x y z : Hinge) (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
    enrichedGap r s x y z k l * enrichedGap r s x y z (k+1) (l+1) ≤
      enrichedGap r s x y z (k+1) l * enrichedGap r s x y z k (l+1) := by
  by_cases h : 5 ≤ (k+1)+(l+1)
  · have ht := gapCount_zero_of_large x y z (k+1) (l+1)
      (by rw [show Fintype.card Hinge = 5 by decide]; exact h)
    have hb : bonusGap x y z (k+1) (l+1) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply le_trans _ ht.le
      apply card_le_card
      exact fun L hL => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hL).2.1⟩
    simp [enrichedGap,ht,hb]
  · obtain ⟨rfl,rfl⟩ : k=1 ∧ l=1 := by omega
    have hh := hinge_cpc x y z hxy hyz hxz 1 1 (by decide) (by decide)
    obtain ⟨hs,hm⟩ := hinge_coefficients x y z
    unfold enrichedGap
    norm_num at hh ⊢
    nlinarith only [Nat.mul_le_mul_left (r*r) hh, Nat.mul_le_mul_left (r*s) hm,
      Nat.mul_le_mul_left (s*s) hs]

theorem hinge_all_sizes (m : ℕ) :
    Fintype.card (PaddedOrder Hinge m) = 5 + m ∧
    Fintype.card (LinExt (PaddedOrder Hinge m)) = 8 ∧
    Nonchain (PaddedOrder Hinge m) ∧
    Balanced (Sum.inlₗ a : PaddedOrder Hinge m) (Sum.inlₗ b) ∧
    ¬ ∃ p q : PaddedOrder Hinge m, FairSegment p q := by
  have hp := pad_failure88 hinge_no_segment hinge_nonchain m
  refine ⟨?_, ?_, hp.1, ?_, hp.2⟩
  · rw [pad_card88,show Fintype.card Hinge = 5 by decide]
  · rw [pad_linExt_card88,hinge_card]
  · rw [Balanced,pad_linExt_card88,pad_before88]
    exact hinge_balanced

/-- Scope check from Luke, Hexagon 2612.05676v1 §2. The adjacent variant
fails already in width two. It is not the ordinary positive-gap CPC. -/
inductive LukeFive
  | x | y | z | u | d
  deriving DecidableEq, Fintype

namespace LukeFive
def rel : LukeFive → LukeFive → Bool
  | x,y | x,z | x,d | y,z | u,y | u,z | d,z => true
  | i,j => i == j
instance : LE LukeFive := ⟨fun i j => rel i j = true⟩
instance : DecidableRel (fun i j : LukeFive => i ≤ j) :=
  fun i j => inferInstanceAs (Decidable (rel i j = true))
instance : PartialOrder LukeFive where
  le_refl := by intro i; cases i <;> decide
  le_antisymm := by intro i j; cases i <;> cases j <;> decide
  le_trans := by intro i j k; cases i <;> cases j <;> cases k <;> decide
end LukeFive

def lukeEnum : List LukeFive := [.x,.y,.z,.u,.d]
theorem luke_all : ∀ i : LukeFive, i ∈ lukeEnum := by decide
theorem luke_nodup : lukeEnum.Nodup := by decide

theorem luke_width_two : Nonchain LukeFive ∧
    ∀ i j k : LukeFive, i ≤ j ∨ j ≤ i ∨ j ≤ k ∨ k ≤ j ∨ i ≤ k ∨ k ≤ i :=
  ⟨⟨.x,.u,by decide,by decide⟩,by decide⟩

theorem luke_separation : CPCAt LukeFive ∧
    let F := gapCount LukeFive.x .y .z
    F 2 1 * F 2 2 < F 3 1 * F 1 2 := by
  constructor
  · have base : ∀ xx yy zz : LukeFive, gapCount xx yy zz 1 1 * gapCount xx yy zz 2 2 ≤
        gapCount xx yy zz 2 1 * gapCount xx yy zz 1 2 := by
      simp only [catalogue_gap_eq lukeEnum luke_nodup luke_all]
      decide +kernel
    intro xx yy zz _ _ _ k l hk hl
    by_cases h : 5 ≤ (k+1)+(l+1)
    · rw [gapCount_zero_of_large xx yy zz (k+1) (l+1)
        (by rw [show Fintype.card LukeFive = 5 by decide]; exact h)]
      simp
    · obtain ⟨rfl,rfl⟩ : k = 1 ∧ l = 1 := by omega
      exact base xx yy zz
  · simp only [catalogue_gap_eq lukeEnum luke_nodup luke_all]
    decide +kernel

end NextRiemannChallenge.CampaignXXX
end
