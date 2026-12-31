module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.CampaignXXXIIIPhaseOne
public import Mathlib.Tactic
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.CampaignXXXIV
open CampaignXXXIII Finset
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W] {m n : ℕ}

def PrefixCHCCSSLaw : Prop :=
  ∀ (V : Type u) [Fintype V] (G : ThreeFreeDigraph V), PrefixCHCCSS G

def Valid (G : ThreeFreeDigraph V) (r : V ≃ Fin m) :=
  ∀ x, 3 * b G r x ≤ (r x).val ∧ CSSAt G r x

theorem prefixCHCCSS_implies_chc3 (G : ThreeFreeDigraph V) :
    PrefixCHCCSS G → CaccettaHaggkvistThree G := CampaignXXXIII.prefixCHCCSS_implies_chc3 G

theorem total (G : ThreeFreeDigraph V) (r : V ≃ Fin m) (h : Valid G r) :
    TotalCSS G r := by
  cases isEmpty_or_nonempty V with
  | inl e => simp [TotalCSS]
  | inr ne =>
    obtain ⟨x,_,hx⟩ := exists_max_image univ r (univ_nonempty : (univ : Finset V).Nonempty)
    have hmax : ∀ y, r y ≤ r x := fun y => hx y (mem_univ _)
    simpa [CSSAt, TotalCSS, hmax] using (h x).2

theorem prefixCHCCSS_implies_css (G : ThreeFreeDigraph V) :
    PrefixCHCCSS G → ChudnovskySeymourSullivan G := by
  rintro ⟨m,r,h⟩
  exact ⟨m,r,total G r h⟩

def induced (G : ThreeFreeDigraph V) (P : V → Prop) : ThreeFreeDigraph (Subtype P) where
  arc x y := G.arc x y
  irr x := G.irr x
  asym x y := G.asym x y
  free x y z := G.free x y z

def loadAt (r : V ≃ Fin m) (w : V → V → ℕ) (x : V) :=
  ∑ y, if r y < r x then w x y else 0
def back (G : ThreeFreeDigraph V) (x y : V) := (G.arc x y).toNat
def hole (G : ThreeFreeDigraph V) (x y : V) := (!(G.arc x y || G.arc y x)).toNat

theorem back_eq (G : ThreeFreeDigraph V) (r : V ≃ Fin m) : b G r = loadAt r (back G) := by
  funext x
  unfold b loadAt
  rw [card_filter]
  apply sum_congr rfl
  intro y _
  cases h : G.arc x y <;> simp [back,h]

theorem hole_eq (G : ThreeFreeDigraph V) (r : V ≃ Fin m) : nd G r = loadAt r (hole G) := by
  funext x
  unfold nd loadAt
  rw [card_filter]
  apply sum_congr rfl
  intro y _
  cases h : G.arc x y <;> cases j : G.arc y x <;> simp [hole,h,j]

theorem splitSum (P : V → Prop) [DecidablePred P] (g : V → ℕ) :
    (∑ x, g x) = (∑ x : Subtype P, g x) + ∑ x : {x // ¬ P x}, g x :=
  (Fintype.sum_subtype_add_sum_subtype P g).symm

section Initial
variable {P : V → Prop} [DecidablePred P] (r : V ≃ Fin m) (s : Subtype P ≃ Fin n)
  (hs : ∀ x, (s x).val = (r x).val) (cut : ∀ x : Subtype P, ∀ y, ¬ P y → r x < r y)
include hs cut

theorem initial_load (w : V → V → ℕ) (x : Subtype P) :
    loadAt r w x = loadAt s (fun i j => w i j) x := by
  unfold loadAt
  rw [splitSum P]
  have z : ∀ y : {y // ¬ P y}, ¬r y < r x := fun y => (cut x y y.2).not_gt
  simp only [z, ite_false, sum_const_zero, add_zero]
  simp only [Fin.lt_def,hs]

theorem initial_prefix (w : V → V → ℕ) (x : Subtype P) :
    (∑ y ∈ univ.filter (fun y => r y ≤ r x), loadAt r w y) =
    ∑ y ∈ univ.filter (fun y => s y ≤ s x), loadAt s (fun i j => w i j) y := by
  rw [sum_filter,splitSum P,sum_filter]
  have z : ∀ y : {y // ¬ P y}, ¬r y ≤ r x := fun y => (cut x y y.2).not_ge
  simp only [z, ite_false, sum_const_zero, add_zero]
  simp only [Fin.le_def, hs, initial_load r s hs cut w]

theorem initial_valid (G : ThreeFreeDigraph V) (h : Valid G r) :
    Valid (induced G P) s := by
  intro x
  have a := h x.val
  simp only [CSSAt, back_eq, hole_eq, initial_prefix r s hs cut, initial_load r s hs cut] at a
  rw [hs]
  simp only [CSSAt,back_eq,hole_eq]
  exact a
end Initial

def prefixRank (r : V ≃ Fin m) (k : Fin m) :
    {x // r x ≤ k} ≃ Fin (k.val+1) where
  toFun x := ⟨(r x).val, Nat.lt_succ_of_le x.2⟩
  invFun i := ⟨r.symm ⟨i.val, by omega⟩, by rw [r.apply_symm_apply]; exact Nat.le_of_lt_succ i.isLt⟩
  left_inv x := Subtype.ext (r.symm_apply_apply x)
  right_inv i := by apply Fin.ext; simp

theorem prefixCHCCSS_hereditary_prefix (G : ThreeFreeDigraph V)
    (r : V ≃ Fin m) (h : Valid G r) (k : Fin m) :
    Valid (induced G fun x => r x ≤ k) (prefixRank r k) :=
  initial_valid r (prefixRank r k) (fun _ => rfl)
    (fun x _ hy => lt_of_le_of_lt x.2 (not_le.mp hy)) G h

section Cut
variable (P : V → Prop) [DecidablePred P] (s : Subtype P ≃ Fin m)
    (t : {x // ¬ P x} ≃ Fin n)

def joinRank : V ≃ Fin (m+n) :=
  (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr s t).trans finSumFinEquiv)

omit [Fintype V] in
theorem left_rank (x : Subtype P) : (joinRank P s t x).val = (s x).val := by
  change (joinRank P s t ((Equiv.sumCompl P) (.inl x))).val = _
  simp [joinRank]

omit [Fintype V] in
theorem right_rank (x : {x // ¬ P x}) : (joinRank P s t x).val = m + (t x).val := by
  change (joinRank P s t ((Equiv.sumCompl P) (.inr x))).val = _
  simp [joinRank]

omit [Fintype V] in
theorem cross_rank (x : Subtype P) (y : {x // ¬ P x}) :
    joinRank P s t x < joinRank P s t y := by
  rw [Fin.lt_def,left_rank,right_rank]
  omega

theorem join_load (w : V → V → ℕ) (x : {x // ¬ P x}) :
    loadAt (joinRank P s t) w x = (∑ y : Subtype P, w x y) +
      loadAt t (fun i j => w i j) x := by
  unfold loadAt
  rw [splitSum P]
  simp only [Fin.lt_def, right_rank, left_rank, Nat.add_lt_add_iff_left]
  congr 1
  apply sum_congr rfl
  intro y _
  split <;> first | rfl | omega

theorem join_prefix (w : V → V → ℕ) (x : {x // ¬ P x}) :
    (∑ y ∈ univ.filter (fun y => joinRank P s t y ≤ joinRank P s t x),
      loadAt (joinRank P s t) w y) =
    (∑ y, loadAt s (fun i j => w i j) y) +
    ∑ y ∈ univ.filter (fun y => t y ≤ t x),
      ((∑ z : Subtype P, w y z) + loadAt t (fun i j => w i j) y) := by
  rw [sum_filter, splitSum P, sum_filter]
  have a := initial_load (joinRank P s t) s (fun i => (left_rank P s t i).symm)
    (fun i j h => cross_rank P s t i ⟨j,h⟩) w
  have h : ∀ i : Subtype P, joinRank P s t i ≤ joinRank P s t x :=
    fun i => (cross_rank P s t i x).le
  simp only [h, ite_true, a, join_load]
  simp only [Fin.le_def,right_rank,Nat.add_le_add_iff_left]

theorem join_zero (G : ThreeFreeDigraph V)
    (cut : ∀ y : {x // ¬ P x}, ∀ z : Subtype P, G.arc y z = false) :

    (∀ x, b (induced G P) s x = 0) → (∀ x, b (induced G (fun x => ¬ P x)) t x = 0) →
    ∀ x, b G (joinRank P s t) x = 0 := by
  intro z w x
  rw [back_eq]
  by_cases h : P x
  · rw [initial_load (joinRank P s t) s (fun i => (left_rank P s t i).symm)
      (fun i j hj => cross_rank P s t i ⟨j,hj⟩) _ (⟨x,h⟩ : Subtype P)]
    rw [back_eq] at z
    exact z ⟨x,h⟩
  · rw [join_load P s t _ (⟨x,h⟩ : {x // ¬ P x})]
    rw [back_eq] at w
    have e : (∑ j : Subtype P, back G x j) = 0 := by
      simp [back,cut ⟨x,h⟩]
    rw [e,zero_add]
    exact w ⟨x,h⟩

theorem join_order (G : ThreeFreeDigraph V)
    (cut : ∀ y : {x // ¬ P x}, ∀ z : Subtype P, G.arc y z = false)
    (a : Valid (induced G P) s) (d : Valid (induced G (fun x => ¬ P x)) t) :
    Valid G (joinRank P s t) := by
  have z : ∀ y : {x // ¬ P x}, (∑ j : Subtype P, back G y j) = 0 := by
    intro y
    simp [back,cut]
  intro x
  simp only [CSSAt,back_eq,hole_eq]
  by_cases hx : P x
  · let y : Subtype P := ⟨x,hx⟩
    have h := a y
    simp only [CSSAt,back_eq,hole_eq] at h
    have c := fun i j hj => cross_rank P s t i ⟨j,hj⟩
    rw [left_rank P s t y, initial_load (joinRank P s t) s (fun i => (left_rank P s t i).symm) c _ y,
      initial_prefix (joinRank P s t) s (fun i => (left_rank P s t i).symm) c _ y,
      initial_prefix (joinRank P s t) s (fun i => (left_rank P s t i).symm) c _ y]
    exact h
  · let y : {x // ¬ P x} := ⟨x,hx⟩
    rw [right_rank P s t y, join_load P s t _ y, z y, zero_add,
      join_prefix P s t _ y, join_prefix P s t _ y]
    simp only [z,zero_add,mul_add]
    have h := d y
    have g := total _ s a
    simp only [CSSAt, TotalCSS,back_eq,hole_eq] at h g
    exact ⟨le_trans h.1 (Nat.le_add_left _ _),add_le_add g (le_trans h.2
      (sum_le_sum fun i _ => Nat.le_add_left _ _))⟩

theorem topological_cut (G : ThreeFreeDigraph V)
    (cut : ∀ y : {x // ¬ P x}, ∀ z : Subtype P, G.arc y z = false)
    (a : PrefixCHCCSS (induced G P)) (d : PrefixCHCCSS (induced G (fun x => ¬ P x))) :
    PrefixCHCCSS G := by
  obtain ⟨_,s,hs⟩ := a
  obtain ⟨_,t,ht⟩ := d
  exact ⟨_,_,join_order P s t G cut hs ht⟩
end Cut

def Reach (G : ThreeFreeDigraph V) := Relation.ReflTransGen (fun x y => G.arc x y = true)
def Strong (G : ThreeFreeDigraph V) := ∀ x y, Reach G x y
def Acyclic (G : ThreeFreeDigraph V) := ∀ x y, G.arc x y → ¬ Reach G y x
def Live (G : ThreeFreeDigraph V) := ∀ x, (∃ y, G.arc x y) ∧ ∃ z, G.arc z x

omit [Fintype V] in
theorem strong_live (G : ThreeFreeDigraph V) [Nontrivial V] (h : Strong G) :
    Live G := by
  intro x
  obtain ⟨y,ne⟩ := exists_ne x
  obtain ⟨z,hz,_⟩ := (Relation.ReflTransGen.cases_head (h x y)).resolve_left ne.symm
  obtain ⟨w,_,hw⟩ := (Relation.ReflTransGen.cases_tail (h y x)).resolve_left ne.symm
  exact ⟨⟨z,hz⟩,w,hw⟩

omit [Fintype V] in
theorem arc_ne (G : ThreeFreeDigraph V) {x y : V} (a : G.arc x y) : x ≠ y := by
  rintro rfl
  simp [G.irr] at a

omit [Fintype V] in
theorem dist_two (G : ThreeFreeDigraph V) {x y z : V} (a : G.arc x y) (b' : G.arc y z) :
    x ≠ z := by
  rintro rfl
  simp [G.asym x y a] at b'

theorem live_four (G : ThreeFreeDigraph V) [Nonempty V] (h : Live G) : 4 ≤ Fintype.card V := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨⟨y,a⟩,w,c⟩ := h x
  obtain ⟨z,d⟩ := (h y).1
  have ne : z ≠ w := by
    rintro rfl
    simp [G.free x y z a d] at c
  have e : #({w,x,y,z} : Finset V) = 4 := by
    simp [arc_ne G c, arc_ne G a, arc_ne G d, dist_two G c a, dist_two G a d, ne.symm]
  exact e ▸ card_le_univ _

omit [Fintype V] in
theorem acyclic_induced (G : ThreeFreeDigraph V) (a : Acyclic G) (P : V → Prop) :
    Acyclic (induced G P) := by
  intro x y xy p
  apply a x y xy
  clear xy
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih e

theorem zero_valid (G : ThreeFreeDigraph V) (r : V ≃ Fin m) (z : ∀ x, b G r x = 0) :
    Valid G r := by
  intro x
  simp [z,CSSAt]

def StrongLaw : Prop := ∀ (V : Type u) [Fintype V] (G : ThreeFreeDigraph V),
    Strong G → 4 ≤ Fintype.card V → Live G → PrefixCHCCSS G

-- Parameterize the same induction by whether the input is known acyclic.
theorem assemble {V : Type u} [Fintype V] (G : ThreeFreeDigraph V) (hyp : StrongLaw.{u} ∨ Acyclic G) :
    ∃ m, ∃ r : V ≃ Fin m, Valid G r ∧ (Acyclic G → ∀ x, b G r x = 0) := by
  classical
  by_cases hs : Strong G
  · cases subsingleton_or_nontrivial V with
    | inl h =>
      let r := Fintype.equivFin V
      have z : ∀ x, b G r x = 0 := by
        intro x
        unfold b
        apply card_eq_zero.mpr
        exact eq_empty_of_forall_notMem fun y hy =>
          (mem_filter.mp hy).2.1.ne (congrArg r (Subsingleton.elim y x))
      exact ⟨_,r,zero_valid G r z,fun _ => z⟩
    | inr h =>
      have l := strong_live G hs
      have na : ¬Acyclic G := by
        intro a
        obtain ⟨x⟩ := (inferInstance : Nonempty V)
        obtain ⟨y,e⟩ := (l x).1
        exact a x y e (hs y x)
      obtain ⟨m,r,hv⟩ := hyp.resolve_right na V G hs (live_four G l) l
      exact ⟨m,r,hv,fun a => (na a).elim⟩
  · unfold Strong at hs
    push Not at hs
    obtain ⟨x,y,ne⟩ := hs
    let P := fun z => ¬ Reach G x z
    have hp : Fintype.card (Subtype P) < Fintype.card V :=
      Fintype.card_subtype_lt (x := x) (by exact fun h => h .refl)
    have hq : Fintype.card {z // ¬ P z} < Fintype.card V :=
      Fintype.card_subtype_lt (x := y) (by exact fun h => h ne)
    have cut : ∀ w : {z // ¬ P z}, ∀ z : Subtype P, G.arc w z = false := by
      intro w z
      apply Bool.eq_false_iff.mpr
      intro e
      exact z.2 (.tail (not_not.mp w.2) e)
    obtain ⟨m,s,a,az⟩ := assemble (induced G P) (hyp.imp_right fun h => acyclic_induced G h P)
    obtain ⟨n,t,d,dz⟩ := assemble (induced G (fun z => ¬ P z))
      (hyp.imp_right fun h => acyclic_induced G h _)
    exact ⟨_,_,join_order P s t G cut a d, fun h =>
      join_zero P s t G cut (az (acyclic_induced G h _)) (dz (acyclic_induced G h _))⟩
termination_by Fintype.card V

theorem prefixCHCCSS_iff_stronglyConnected : PrefixCHCCSSLaw.{u} ↔ StrongLaw.{u} := by
  refine ⟨fun h V _ G _ _ _ => h V G, ?_⟩
  intro h V _ G
  obtain ⟨m,r,p,_⟩ := assemble G (.inl h)
  exact ⟨m,r,p⟩

theorem acyclic_order (G : ThreeFreeDigraph V) (a : Acyclic G) :
    ∃ m, ∃ r : V ≃ Fin m, Valid G r ∧ ∀ x, b G r x = 0 := by
  obtain ⟨m,r,h,z⟩ := assemble G (.inr a)
  exact ⟨m,r,h,z a⟩

section ProductOrder
variable [DecidableEq V]

def lexGraph (G : ThreeFreeDigraph V) (H : ThreeFreeDigraph W) :
    ThreeFreeDigraph (V × W) where
  arc x y := if x.1 = y.1 then H.arc x.2 y.2 else G.arc x.1 y.1
  irr x := by simp [H.irr]
  asym x y := by
    by_cases h : x.1 = y.1
    · simpa [h] using H.asym x.2 y.2
    · simpa [h,Ne.symm h] using G.asym x.1 y.1
  free := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩
    by_cases a : i = j
    · subst j
      by_cases c : k = i
      · subst k; simpa using H.free x y z
      · simp only [c,Ne.symm c,ite_false,ite_true]; exact fun _ => G.asym i k
    · by_cases d : j = k
      · subst k
        simp only [a,Ne.symm a,ite_false,ite_true]; exact fun e _ => G.asym i j e
      · by_cases c : k = i
        · subst k
          simp only [a,Ne.symm a,ite_false,ite_true]; intro e e2; simp [G.asym i j e] at e2
        · simpa [a,d,c] using G.free i j k

def lexRank (r : V ≃ Fin m) (s : W ≃ Fin n) : V × W ≃ Fin (m*n) :=
  (Equiv.prodCongr r s).trans finProdFinEquiv

omit [DecidableEq V] [Fintype V] [Fintype W] in
theorem lex_val (r : V ≃ Fin m) (s : W ≃ Fin n) (i : V) (x : W) :
    (lexRank r s (i,x)).val = (s x).val + n*(r i).val := finProdFinEquiv_apply_val _

omit [DecidableEq V] [Fintype V] [Fintype W] in
theorem lex_before (r : V ≃ Fin m) (s : W ≃ Fin n) {i j : V} (h : r j < r i) (y x : W) :
    lexRank r s (j,y) < lexRank r s (i,x) := by
  rw [Fin.lt_def,lex_val,lex_val]
  have := Nat.mul_le_mul_left n (show (r j).val + 1 ≤ (r i).val from h)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

theorem lex_load (r : V ≃ Fin m) (s : W ≃ Fin n)
    (w : V → V → ℕ) (z : W → W → ℕ) (q : V × W → V × W → ℕ)
    (diag : ∀ i x y, q (i,x) (i,y) = z x y)
    (off : ∀ i j x y, i ≠ j → q (i,x) (j,y) = w i j) (i : V) (x : W) :
    loadAt (lexRank r s) q (i,x) = n * loadAt r w i + loadAt s z x := by
  unfold loadAt
  rw [Fintype.sum_prod_type, mul_sum]
  conv_rhs =>
    rhs
    rw [← sum_ite_eq' univ i (fun _ => ∑ y, if s y < s x then z x y else 0) |>.trans (ite_eq_left (mem_univ i))]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy (r j) (r i) with h|h|h
  · have hj := mt (congrArg r) h.ne
    have hn : Fintype.card W = n := by simpa using Fintype.card_congr s
    simp [lex_before r s h,h,hj,fun y => off i j x y (Ne.symm hj),hn]
  · obtain rfl := r.injective h
    simp only [Fin.lt_def,lex_val,Nat.add_lt_add_iff_right,diag,lt_self_iff_false,
      ite_false,ite_true,mul_zero,zero_add]
  · have hj := mt (congrArg r) h.ne
    simp [h.not_gt,Ne.symm hj,fun y => (lex_before r s h x y).not_gt]

theorem lex_b (G : ThreeFreeDigraph V) (H : ThreeFreeDigraph W)
    (r : V ≃ Fin m) (s : W ≃ Fin n) (i : V) (x : W) :
    b (lexGraph G H) (lexRank r s) (i,x) = n * b G r i + b H s x := by
  simp only [back_eq]
  apply lex_load
  · intros; simp [back,lexGraph]
  · intro i j x y ne; simp [back,lexGraph,ne]

theorem lex_nd (G : ThreeFreeDigraph V) (H : ThreeFreeDigraph W)
    (r : V ≃ Fin m) (s : W ≃ Fin n) (i : V) (x : W) :
    nd (lexGraph G H) (lexRank r s) (i,x) = n * nd G r i + nd H s x := by
  simp only [hole_eq]
  apply lex_load
  · intros; simp [hole,lexGraph]
  · intro i j x y ne; simp [hole,lexGraph,ne,ne.symm]

def Paid (r : V ≃ Fin m) (p q : V → ℕ) :=
  ∀ x, 2 * (∑ y ∈ univ.filter (fun y => r y ≤ r x), p y) ≤
    ∑ y ∈ univ.filter (fun y => r y ≤ r x), q y

omit [DecidableEq V] in
theorem paid_strict (r : V ≃ Fin m) {p q : V → ℕ} (h : Paid r p q) (i : V) :
    2 * (∑ j ∈ univ.filter (fun j => r j < r i), p j) ≤
    ∑ j ∈ univ.filter (fun j => r j < r i), q j := by
  let s := univ.filter (fun j => r j < r i)
  by_cases a : s.Nonempty
  · obtain ⟨x,hx,hm⟩ := exists_max_image s r a
    have e : s = univ.filter (fun j => r j ≤ r x) := by
      ext y
      exact ⟨fun hy => mem_filter.mpr ⟨mem_univ _,hm y hy⟩,
        fun hy => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp hy).2
          (mem_filter.mp hx).2⟩⟩
    change 2 * (∑ j ∈ s, p j) ≤ ∑ j ∈ s, q j
    rw [e]; exact h x
  · have e := not_nonempty_iff_eq_empty.mp a
    change 2 * (∑ j ∈ s, p j) ≤ ∑ j ∈ s, q j
    simp [e]

omit [DecidableEq V] [Fintype V] [Fintype W] in
theorem same_rank (r : V ≃ Fin m) (s : W ≃ Fin n) (i : V) (y x : W) :
    lexRank r s (i,y) ≤ lexRank r s (i,x) ↔ s y ≤ s x := by
  rw [Fin.le_def,lex_val,lex_val,Nat.add_le_add_iff_right,Fin.le_def]

omit [DecidableEq V] in
theorem outer_paid (r : V ≃ Fin m) (s : W ≃ Fin n) {p q : V → ℕ} (h : Paid r p q) :
    Paid (lexRank r s) (fun a => n * p a.1) (fun a => n * q a.1) := by
  rintro ⟨i,x⟩
  rw [sum_filter,sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type,
    sum_comm, sum_comm (s := (univ : Finset V)) (t := (univ : Finset W)), mul_sum]
  apply sum_le_sum
  intro y _
  by_cases e : s y ≤ s x
  · have eq : ∀ j, lexRank r s (j,y) ≤ lexRank r s (i,x) ↔ r j ≤ r i := by
      intro j
      rcases lt_trichotomy (r j) (r i) with a|a|a
      · simp [a.le,(lex_before r s a y x).le]
      · obtain rfl := r.injective a; simp [same_rank,e]
      · simp [a.not_ge,(lex_before r s a x y).not_ge]
    simp only [eq, ← sum_filter, ← mul_sum]
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (h i)
  · have eq : ∀ j, lexRank r s (j,y) ≤ lexRank r s (i,x) ↔ r j < r i := by
      intro j
      rcases lt_trichotomy (r j) (r i) with a|a|a
      · simp [a,(lex_before r s a y x).le]
      · obtain rfl := r.injective a; simp [same_rank,e]
      · simp [a.not_gt,(lex_before r s a x y).not_ge]
    simp only [eq, ← sum_filter, ← mul_sum]
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (paid_strict r h i)

omit [DecidableEq V] in
theorem inner_paid (r : V ≃ Fin m) (s : W ≃ Fin n) {p q : W → ℕ} (h : Paid s p q)
    (tot : 2 * ∑ y, p y ≤ ∑ y, q y) :
    Paid (lexRank r s) (fun a => p a.2) (fun a => q a.2) := by
  rintro ⟨i,x⟩
  rw [sum_filter,sum_filter,Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro j _
  rcases lt_trichotomy (r j) (r i) with a|a|a
  · simpa only [fun y => (lex_before r s a y x).le,ite_true] using tot
  · obtain rfl := r.injective a
    simpa only [same_rank,sum_filter] using h x
  · simp [fun y => (lex_before r s a x y).not_ge]

theorem lex_valid (G : ThreeFreeDigraph V) (H : ThreeFreeDigraph W)
    (r : V ≃ Fin m) (s : W ≃ Fin n) (a : Valid G r) (d : Valid H s) :
    Valid (lexGraph G H) (lexRank r s) := by
  rintro ⟨i,x⟩
  constructor
  · rw [lex_b, lex_val,mul_add,mul_left_comm,add_comm (s x).val]
    exact add_le_add (Nat.mul_le_mul_left _ (a i).1) (d x).1
  · have e := outer_paid r s (p := b G r) (q := nd G r) (fun j => (a j).2) (i,x)
    have l := inner_paid r s (p := b H s) (q := nd H s) (fun y => (d y).2) (total H s d) (i,x)
    have eb : ∀ y : V × W, b (lexGraph G H) (lexRank r s) y =
        n * b G r y.1 + b H s y.2 := fun y => lex_b G H r s y.1 y.2
    have ed : ∀ y : V × W, nd (lexGraph G H) (lexRank r s) y =
        n * nd G r y.1 + nd H s y.2 := fun y => lex_nd G H r s y.1 y.2
    simp only [CSSAt,eb,ed,sum_add_distrib,mul_add]
    exact add_le_add e l

theorem homogeneous_substitution (G : ThreeFreeDigraph V) (H : ThreeFreeDigraph W)
    (a : PrefixCHCCSS G) (d : PrefixCHCCSS H) : PrefixCHCCSS (lexGraph G H) := by
  obtain ⟨_,r,p⟩ := a
  obtain ⟨_,s,q⟩ := d
  exact ⟨_,_,lex_valid G H r s p q⟩

theorem lex_total (G : ThreeFreeDigraph V) (H : ThreeFreeDigraph W)
    (r : V ≃ Fin m) (s : W ≃ Fin n) :
    (∑ a, b (lexGraph G H) (lexRank r s) a) =
      n*n*(∑ i, b G r i) + m*(∑ x, b H s x) ∧
    (∑ a, nd (lexGraph G H) (lexRank r s) a) =
      n*n*(∑ i, nd G r i) + m*(∑ x, nd H s x) := by
  have hn : Fintype.card W = n := by simpa using Fintype.card_congr s
  have hm : Fintype.card V = m := by simpa using Fintype.card_congr r
  constructor <;> simp [Fintype.sum_prod_type,lex_b,lex_nd,sum_add_distrib,hn,hm,
    ← mul_sum,mul_assoc]

theorem lex_out (G : ThreeFreeDigraph V) (H : ThreeFreeDigraph W) (i : V) (x : W) :
    outDeg (lexGraph G H) (i,x) = Fintype.card W * outDeg G i + outDeg H x := by
  unfold outDeg
  simp only [card_filter,Fintype.sum_prod_type]
  rw [mul_sum]
  conv_rhs =>
    rhs
    rw [← sum_ite_eq' univ i (fun _ => ∑ y, if H.arc x y then 1 else 0) |>.trans (ite_eq_left (mem_univ i))]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : i = j
  · subst j; simp [lexGraph,G.irr]
  · simp [lexGraph,e,Ne.symm e]
end ProductOrder

def square : ThreeFreeDigraph (Fin 4) where
  arc := nextBlock
  irr := by decide
  asym := by decide
  free := by decide

def idRank (k : ℕ) := Equiv.refl (Fin k)

theorem square_profile :
    Valid square (idRank 4) ∧ (∀ i, outDeg square i = 1) ∧
    (∑ x, b square (idRank 4) x) = 1 ∧ (∑ x, nd square (idRank 4) x) = 2 := by
  unfold Valid CSSAt
  decide +kernel

-- Optimality also holds among arbitrary injective timestamps, with gaps.
def toll (G : ThreeFreeDigraph V) (r : V → ℕ) (x y : V) :=
  if r y < r x ∧ G.arc x y then 1 else 0
def costOf (G : ThreeFreeDigraph V) (r : V → ℕ) := ∑ x, ∑ y, toll G r x y

theorem cost_eq (G : ThreeFreeDigraph V) (r : V ≃ Fin m) :
    costOf G (fun x => (r x).val) = ∑ x, b G r x := by
  simp only [costOf,toll,b,card_filter,Fin.val_fin_lt]

theorem cycle_cost {i j k l : ℕ} (_a : i ≠ j) (_d : j ≠ k) (_e : k ≠ l) (g : l ≠ i) :
    1 ≤ (if j < i then 1 else 0) + (if k < j then 1 else 0) +
      (if l < k then 1 else 0) + (if i < l then 1 else 0) := by
  split_ifs <;> omega

theorem square_lower (r : Fin 4 → ℕ) (hr : Function.Injective r) :
    1 ≤ costOf square r := by
  have h := cycle_cost (hr.ne (show (0 : Fin 4) ≠ 1 by decide))
    (hr.ne (show (1 : Fin 4) ≠ 2 by decide)) (hr.ne (show (2 : Fin 4) ≠ 3 by decide))
    (hr.ne (show (3 : Fin 4) ≠ 0 by decide))
  simp only [costOf,Fin.sum_univ_four]
  simpa [toll,square,nextBlock] using h

theorem square_product_lower (H : ThreeFreeDigraph W) (L : ℕ)
    (h : ∀ r : W → ℕ, Function.Injective r → L ≤ costOf H r)
    (r : Fin 4 × W → ℕ) (hr : Function.Injective r) :
    Fintype.card W * Fintype.card W + 4*L ≤ costOf (lexGraph square H) r := by
  let u := fun (i j : Fin 4) (x y : W) => toll (lexGraph square H) r (i,x) (j,y)
  let c := fun i j => ∑ x, ∑ y, u i j x y
  have diag (i) : L ≤ c i i := by
    simpa [c,u,costOf,toll,lexGraph] using h (fun x => r (i,x))
      (fun _ _ e => (Prod.mk.inj (hr e)).2)
  have cross (x y : W) : 1 ≤ u 0 1 x y + u 1 2 y x + u 2 3 x y + u 3 0 y x := by
    have ne (i j : Fin 4) (x y : W) (e : i ≠ j) : r (i,x) ≠ r (j,y) :=
      hr.ne (fun a => e (Prod.mk.inj a).1)
    simpa [u,toll,lexGraph,square,nextBlock] using cycle_cost (ne 0 1 x y (by decide))
      (ne 1 2 y x (by decide)) (ne 2 3 x y (by decide)) (ne 3 0 y x (by decide))
  have crossSum := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => cross x y
  simp only [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at crossSum
  rw [sum_comm (f := fun x y => u 1 2 y x), sum_comm (f := fun x y => u 3 0 y x)] at crossSum
  change _ ≤ c 0 1 + c 1 2 + c 2 3 + c 3 0 at crossSum
  have eq : costOf (lexGraph square H) r = ∑ i, ∑ j, c i j := by
    simp only [costOf,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    exact sum_comm
  rw [eq]
  simp only [Fin.sum_univ_four]
  have := diag 0
  have := diag 1
  have := diag 2
  have := diag 3
  omega

structure Model where
  X : Type
  [fin : Fintype X]
  size : ℕ
  G : ThreeFreeDigraph X
  r : X ≃ Fin size
attribute [instance] Model.fin

def baseModel : Model where
  X := Fin 1
  size := 1
  G := ⟨fun _ _ => false, by simp, by simp, by simp⟩
  r := idRank 1

def grow (a : Model) : Model where
  X := Fin 4 × a.X
  size := 4 * a.size
  G := lexGraph square a.G
  r := lexRank (idRank 4) a.r

def c4Tower : ℕ → Model
  | 0 => baseModel
  | k+1 => grow (c4Tower k)

def Sharp (a : Model) : Prop :=
  Valid a.G a.r ∧ (∀ x, 3 * outDeg a.G x + 1 = a.size) ∧
  2 * (∑ x, b a.G a.r x) = ∑ x, nd a.G a.r x ∧
  ∀ q : a.X → ℕ, Function.Injective q → (∑ x, b a.G a.r x) ≤ costOf a.G q

theorem model_card (a : Model) : Fintype.card a.X = a.size := by
  simpa using Fintype.card_congr a.r

theorem grow_sharp (a : Model) (h : Sharp a) : Sharp (grow a) := by
  obtain ⟨p,d,t,o⟩ := h
  obtain ⟨s,c,b1,n2⟩ := square_profile
  obtain ⟨eb,en⟩ := lex_total square a.G (idRank 4) a.r
  rw [b1,mul_one] at eb
  rw [n2] at en
  refine ⟨lex_valid _ _ _ _ s p,?_,?_,?_⟩
  · rintro ⟨i,x⟩
    change 3 * outDeg (lexGraph square a.G) (i,x) + 1 = 4 * a.size
    rw [lex_out,c i,model_card,mul_one]
    have := d x
    omega
  · exact (congrArg (2 * ·) eb).trans ((by nlinarith : 2 * (a.size * a.size + 4 * ∑ x, b a.G a.r x) = a.size * a.size * 2 + 4 * ∑ x, nd a.G a.r x).trans en.symm)
  · intro q hq
    have e := square_product_lower a.G _ o q hq
    rw [model_card] at e
    exact le_trans (le_of_eq eb) e

theorem tower_sharp (k : ℕ) : Sharp (c4Tower k) := by
  induction k with
  | zero =>
    refine ⟨?_,?_,?_,?_⟩
    · change Valid baseModel.G (idRank 1)
      simp [Valid,CSSAt,b,baseModel]
    · simp [c4Tower,baseModel,outDeg]
    · decide +kernel
    · intro q _
      simp [c4Tower,baseModel,b]
  | succ k ih => exact grow_sharp _ ih

theorem tower_order (k : ℕ) : Fintype.card (c4Tower k).X = 4^k := by
  rw [model_card]
  induction k with
  | zero => rfl
  | succ k ih => rw [c4Tower]; change 4 * (c4Tower k).size = _; rw [ih,pow_succ']

theorem tower_prefix (k : ℕ) : PrefixCHCCSS (c4Tower k).G :=
  ⟨_,_,(tower_sharp k).1⟩

theorem tower_optimal (k : ℕ) (q : (c4Tower k).X ≃ Fin n) :
    (∑ x, nd (c4Tower k).G q x) ≤ 2 * ∑ x, b (c4Tower k).G q x := by
  obtain ⟨_,_,t,h⟩ := tower_sharp k
  rw [missing_invariant _ q (c4Tower k).r, ← t, ← cost_eq _ q]
  exact Nat.mul_le_mul_left _ (h _ (Fin.val_injective.comp q.injective))

theorem square_strict_step_impossible (r : Fin 4 ≃ Fin n) :
    ¬∀ x, 0 < (r x).val → 3 * b square r x < (r x).val := by
  have hn : n = 4 := by simpa using (Fintype.card_congr r).symm
  subst n
  let x := r.symm 3
  have hx : r x = 3 := r.apply_symm_apply _
  have hb : b square r x = outDeg square x := by
    unfold b outDeg
    congr 1
    ext y
    simp only [mem_filter,mem_univ,true_and]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    have ne := r.injective.ne (arc_ne square h).symm
    omega
  intro h
  have := h x (by rw [hx]; decide)
  rw [hb,square_profile.2.1,hx] at this
  contradiction

theorem square_stronger_budget_impossible (r : Fin 4 ≃ Fin n) :
    ¬ 3 * (∑ x, b square r x) ≤ ∑ x, nd square r x := by
  rw [missing_invariant _ r (idRank 4),square_profile.2.2.2,← cost_eq _ r]
  have := square_lower (fun x => (r x).val) (Fin.val_injective.comp r.injective)
  omega

theorem strict_separation : PrefixCHCCSS trap ∧ ¬ PrefixTriBalancedCSS trap :=
  ⟨trap_prefixCHCCSS,trap_no_order⟩

-- Two edge-disjoint directed squares, touching at vertices 2 and 5.
def sixArc (x y : Fin 6) := decide ((x < 2 ∧ y = 2) ∨
  (x = 2 ∧ (y = 3 ∨ y = 4)) ∨ ((x = 3 ∨ x = 4) ∧ y = 5) ∨ (x = 5 ∧ y < 2))

def six : ThreeFreeDigraph (Fin 6) := ⟨sixArc, by decide, by decide, by decide⟩
def sixOrder : Fin 6 ≃ Fin 6 where
  toFun := ![0,5,1,2,3,4]
  invFun := ![0,2,3,4,5,1]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

theorem six_pass : PrefixCHCCSS six := by
  refine ⟨6,sixOrder,?_⟩
  unfold CSSAt
  decide +kernel

theorem sum_six (p : Fin 6 → ℕ) : ∑ x, p x = p 0 + p 1 + p 2 + p 3 + p 4 + p 5 := by
  simp [Fin.sum_univ_succ,add_assoc]

theorem six_lower (r : Fin 6 → ℕ) (h : Function.Injective r) : 2 ≤ costOf six r := by
  have l := cycle_cost (h.ne (show (0 : Fin 6) ≠ 2 by decide)) (h.ne (show (2 : Fin 6) ≠ 3 by decide))
    (h.ne (show (3 : Fin 6) ≠ 5 by decide)) (h.ne (show (5 : Fin 6) ≠ 0 by decide))
  have j := cycle_cost (h.ne (show (1 : Fin 6) ≠ 2 by decide)) (h.ne (show (2 : Fin 6) ≠ 4 by decide))
    (h.ne (show (4 : Fin 6) ≠ 5 by decide)) (h.ne (show (5 : Fin 6) ≠ 1 by decide))
  simp only [costOf,sum_six]
  norm_num [toll,six,sixArc]
  omega

theorem css_optimal_bad_last :
    TotalCSS six (idRank 6) ∧
    (∀ m (r : Fin 6 ≃ Fin m), (∑ x, b six (idRank 6) x) ≤ ∑ x, b six r x) ∧
    ((idRank 6) 5).val = 5 ∧ ¬3 * outDeg six 5 < Fintype.card (Fin 6) ∧ PrefixCHCCSS six := by
  refine ⟨?_,?_,rfl,by decide +kernel,six_pass⟩
  · unfold TotalCSS; decide +kernel
  · intro m r
    rw [show (∑ x, b six (idRank 6) x) = 2 by decide +kernel,← cost_eq _ r]
    exact six_lower _ (Fin.val_injective.comp r.injective)

def fiveArc (x y : Fin 5) := decide ((x = 0 ∧ (y = 4 ∨ y = 1)) ∨
  (x = 1 ∧ (y = 4 ∨ y = 2)) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 0) ∨ (x = 4 ∧ y = 2))
def five : ThreeFreeDigraph (Fin 5) := ⟨fiveArc, by decide, by decide, by decide⟩
def fiveOrder : Fin 5 ≃ Fin 5 where
  toFun := ![0,1,3,4,2]
  invFun := ![0,1,4,2,3]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def Greedy (G : ThreeFreeDigraph V) (r : V ≃ Fin m) :=
  ∀ x y, r y ≤ r x → b G r x ≤ #{z | r z ≤ r x ∧ G.arc y z}

theorem greedy_bad_budget :
    Greedy five (idRank 5) ∧ (∀ x, 3 * b five (idRank 5) x ≤ ((idRank 5) x).val) ∧
    ¬TotalCSS five (idRank 5) ∧ PrefixCHCCSS five := by
  refine ⟨?_,?_,?_,5,fiveOrder,?_⟩
  · unfold Greedy; decide +kernel
  · decide +kernel
  · unfold TotalCSS; decide +kernel
  · unfold CSSAt; decide +kernel

def StepCHCTerminalCSS (G : ThreeFreeDigraph V) :=
  ∃ m, ∃ r : V ≃ Fin m, (∀ x, 3 * b G r x ≤ (r x).val) ∧ TotalCSS G r
def GlobalCHCCSS (G : ThreeFreeDigraph V) :=
  ∃ m, ∃ r : V ≃ Fin m, TotalCSS G r ∧
    ∀ x, (r x).val + 1 = m → 3 * outDeg G x < m

theorem terminal_relaxation (G : ThreeFreeDigraph V) (p : PrefixCHCCSS G) :
    StepCHCTerminalCSS G := by
  obtain ⟨m,r,h⟩ := p
  exact ⟨m,r,fun x => (h x).1,total G r h⟩

theorem global_relaxation (G : ThreeFreeDigraph V) (p : StepCHCTerminalCSS G) :
    GlobalCHCCSS G := by
  obtain ⟨m,r,h,d⟩ := p
  refine ⟨m,r,d,fun x e => ?_⟩
  have u : outDeg G x ≤ b G r x := by
    apply card_le_card
    intro y hy
    have a := (mem_filter.mp hy).2
    have ne := r.injective.ne (arc_ne G a).symm
    exact mem_filter.mpr ⟨mem_univ _,by omega,a⟩
  have := h x
  omega

-- Append one isolate. This is a witness-level separation, not a graph-level gap.
def paddedArc (x y : Fin 6) :=
  if hx : x.val < 5 then
    if hy : y.val < 5 then fiveArc ⟨x.val,hx⟩ ⟨y.val,hy⟩ else false
  else false

def padded : ThreeFreeDigraph (Fin 6) := ⟨paddedArc,by decide,by decide,by decide⟩
def paddedOrder : Fin 6 ≃ Fin 6 where
  toFun := ![0,1,3,4,2,5]
  invFun := ![0,1,4,2,3,5]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

theorem intermediate_failure :
    (∀ x, 3 * b padded (idRank 6) x ≤ ((idRank 6) x).val) ∧ TotalCSS padded (idRank 6) ∧
    ¬CSSAt padded (idRank 6) 4 ∧ PrefixCHCCSS padded := by
  refine ⟨?_,?_,?_,6,paddedOrder,?_⟩
  · decide +kernel
  · unfold TotalCSS; decide +kernel
  · unfold CSSAt; decide +kernel
  · unfold CSSAt; decide +kernel

def reverseGraph (G : ThreeFreeDigraph V) : ThreeFreeDigraph V where
  arc x y := G.arc y x
  irr := G.irr
  asym x y := G.asym y x
  free x y z a d := G.free z y x d a

theorem fixed_order_asymmetry :
    Valid square (idRank 4) ∧ ¬ Valid (reverseGraph square) (idRank 4) := by
  unfold Valid CSSAt
  decide +kernel

-- A rotation certificate for unequal four-block substitution. The first
-- argument is the last block, and the second is the first block.
def RotationOK (a b' c d : ℕ) := 2*b' ≤ c+d ∧ 2*a*b' ≤ a*c+b'*d

theorem least_block_rotation (x y z w : ℕ) (p : 0 < x) (a : x ≤ y)
    (d : x ≤ z) (e : x ≤ w) :
    RotationOK w x y z ∨ RotationOK x y z w ∨ RotationOK y z w x := by
  unfold RotationOK
  by_cases h : 2*w*x ≤ w*y+x*z
  · exact Or.inl ⟨by omega,h⟩
  right
  have j : x*z+w*y < 2*x*w := by nlinarith
  have zy : z < w := by nlinarith
  by_cases l : 2*y ≤ z+w
  · exact Or.inl ⟨l, by nlinarith [Nat.mul_le_mul_left x l]⟩
  right
  have k : z < y := by omega
  have m : y < 2*x := by nlinarith
  constructor
  · by_contra! v
    have u : 2*x ≤ z+x := by omega
    have u1 : w+y > 0 := by omega
    have h1 : 2*x*w + y*x < 4*x*z + y*w := by nlinarith
    have h2 : 2*x*x + 2*y*z < 3*x*z + x*y := by
      nlinarith [Nat.mul_le_mul_left (2*z) m]
    by_cases t : 3*x ≤ 2*y
    · nlinarith
    · nlinarith [sq_nonneg ((x : ℤ) - y)]
  · by_contra! v
    have u1 := Nat.mul_le_mul_left x v.le
    have u2 := Nat.mul_le_mul_left y j.le
    have u3 := Nat.mul_le_mul_left w (show 4*x*y ≤ 2*x*x+2*y*y by
      nlinarith [sq_nonneg ((x : ℤ) - y)])
    nlinarith

theorem terminal_out (G : ThreeFreeDigraph V) (r : V ≃ Fin m) (x : V)
    (last : (r x).val + 1 = m) : b G r x = outDeg G x := by
  unfold b outDeg
  congr 1
  ext y
  simp only [mem_filter,mem_univ,true_and]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  have ne := r.injective.ne (arc_ne G h).symm
  omega

theorem tower_terminal (k : ℕ) :
    ∃ x, ((c4Tower k).r x).val + 1 = 4^k ∧
      3 * b (c4Tower k).G (c4Tower k).r x = ((c4Tower k).r x).val ∧
      2 * (∑ y, b (c4Tower k).G (c4Tower k).r y) =
        ∑ y, nd (c4Tower k).G (c4Tower k).r y := by
  have sz := (model_card (c4Tower k)).symm.trans (tower_order k)
  have pos : 0 < (c4Tower k).size := by rw [sz]; positivity
  obtain ⟨x,h⟩ := (c4Tower k).r.surjective ⟨(c4Tower k).size - 1,by omega⟩
  have last : ((c4Tower k).r x).val + 1 = (c4Tower k).size := by rw [h]; simp; omega
  refine ⟨x,last.trans sz,?_,(tower_sharp k).2.2.1⟩
  rw [terminal_out _ _ _ last]
  have := (tower_sharp k).2.1 x
  omega


-- Optimal substructure: minimizing under the step constraint automatically
-- minimizes under that constraint on each induced prefix.
def Steps (G : ThreeFreeDigraph V) (r : V ≃ Fin m) :=
  ∀ x, 3 * b G r x ≤ (r x).val
def Best (G : ThreeFreeDigraph V) (r : V ≃ Fin m) :=
  Steps G r ∧ ∀ n (s : V ≃ Fin n), Steps G s → (∑ x, b G r x) ≤ ∑ x, b G s x

theorem best_exists (G : ThreeFreeDigraph V) (h : StepCHCTerminalCSS G) :
    ∃ m, ∃ r : V ≃ Fin m, Best G r := by
  classical
  obtain ⟨m,r,d,_⟩ := h
  let P := fun t : ℕ => ∃ n, ∃ s : V ≃ Fin n, Steps G s ∧ (∑ x, b G s x) = t
  have p : ∃ t, P t := ⟨_,m,r,d,rfl⟩
  obtain ⟨l,q,a,e⟩ := Nat.find_spec p
  refine ⟨l,q,a,fun n s hs => ?_⟩
  rw [e]
  exact Nat.find_min' p ⟨n,s,hs,rfl⟩

section Splice
variable (P : V → Prop) [DecidablePred P] (r q : V ≃ Fin m)
  (s : Subtype P ≃ Fin n) {l : ℕ} (t : Subtype P ≃ Fin l)
  (rs : ∀ x, (s x).val = (r x).val)
  (qt : ∀ x, (t x).val = (q x).val)
  (rc : ∀ x : Subtype P, ∀ y, ¬ P y → r x < r y)
  (qc : ∀ x : Subtype P, ∀ y, ¬ P y → q x < q y)
  (out : ∀ y, ¬ P y → q y = r y)

include rc qc out in
theorem splice_out (G : ThreeFreeDigraph V) (y : V) (hy : ¬ P y) :
    b G q y = b G r y := by
  unfold b
  rw [out y hy]
  congr 1
  ext z
  by_cases h : P z
  · have d : q z < r y := (out y hy) ▸ qc ⟨z,h⟩ y hy
    simp [d,show r z < r y from rc ⟨z,h⟩ y hy]
  · simp [out z h]

include rs qt rc qc out in
theorem splice_cost (G : ThreeFreeDigraph V) (h : Best G r)
    (a : Steps (induced G P) t) :
    (∑ x, b (induced G P) s x) ≤ ∑ x, b (induced G P) t x := by
  have e := splice_out P r q rc qc out G
  have lo (x : Subtype P) : b G r x = b (induced G P) s x := by
    rw [back_eq,back_eq]; exact initial_load r s rs rc (back G) x
  have hi (x : Subtype P) : b G q x = b (induced G P) t x := by
    rw [back_eq,back_eq]; exact initial_load q t qt qc (back G) x
  have st : Steps G q := by
    intro y
    by_cases hy : P y
    · rw [hi ⟨y,hy⟩,← qt ⟨y,hy⟩]; exact a ⟨y,hy⟩
    · rw [e y hy,out y hy]; exact h.1 y
  have cost := h.2 m q st
  rw [splitSum P,splitSum P (b G q)] at cost
  simpa only [lo,hi,show ∀ y : {y // ¬P y}, b G q y = b G r y from fun y => e y y.2,
    Nat.add_le_add_iff_right] using cost
end Splice

theorem best_prefix_budget (G : ThreeFreeDigraph V) (r : V ≃ Fin m) (h : Best G r)
    (x : V) (hyp : StepCHCTerminalCSS (induced G fun y => r y ≤ r x)) :
    CSSAt G r x := by
  let P := fun y => r y ≤ r x
  let s : Subtype P ≃ Fin ((r x).val+1) := prefixRank r (r x)
  have rc : ∀ i : Subtype P, ∀ y, ¬P y → r i < r y :=
    fun i _ hy => lt_of_le_of_lt i.2 (not_le.mp hy)
  have rs : ∀ i, (s i).val = (r i).val := fun _ => rfl
  obtain ⟨l,t,a,bud⟩ := hyp
  have en : l = (r x).val + 1 := by simpa using Fintype.card_congr (t.symm.trans s)
  subst l
  let u : Subtype P ≃ Subtype P := t.trans s.symm
  let w := Equiv.sumCompl P
  let q := w.symm.trans ((Equiv.sumCongr u (Equiv.refl _)).trans (w.trans r))
  have inside (i : Subtype P) : q i = r (u i) := by
    change q (w (.inl i)) = _
    simp [q,w]
  have outside (y) (hy : ¬ P y) : q y = r y := by
    change q (w (.inr ⟨y,hy⟩)) = _
    unfold q; rw [Equiv.trans_apply,w.symm_apply_apply]; rfl
  have qt : ∀ i, (t i).val = (q i).val := by
    intro i
    rw [inside i,← rs]
    simp [u]
  have qc : ∀ i : Subtype P, ∀ y, ¬P y → q i < q y := by
    intro i y hy
    rw [inside i,outside y hy]
    exact rc _ y hy
  have c := splice_cost P r q s t rs qt rc qc outside G h a
  have small : TotalCSS (induced G P) s := by
    unfold TotalCSS
    rw [missing_invariant _ s t]
    exact le_trans (Nat.mul_le_mul_left 2 c) bud
  have full : ∀ y, s y ≤ s (⟨x,le_rfl⟩ : Subtype P) := fun y => y.2
  unfold CSSAt
  rw [back_eq,hole_eq,initial_prefix r s rs rc _ (⟨x,le_rfl⟩ : Subtype P),
    initial_prefix r s rs rc _ (⟨x,le_rfl⟩ : Subtype P)]
  simp only [full,filter_true]
  rw [TotalCSS,back_eq,hole_eq] at small
  exact small

def TerminalLaw : Prop := ∀ (V : Type u) [Fintype V] (G : ThreeFreeDigraph V), StepCHCTerminalCSS G

theorem universal_terminal_iff : PrefixCHCCSSLaw.{u} ↔ TerminalLaw.{u} := by
  refine ⟨fun h V _ G => terminal_relaxation G (h V G), ?_⟩
  intro h V _ G
  obtain ⟨m,r,p⟩ := best_exists G (h V G)
  exact ⟨m,r,fun x => ⟨p.1 x,best_prefix_budget G r p x (h _ _)⟩⟩

end NextRiemannChallenge.CampaignXXXIV
