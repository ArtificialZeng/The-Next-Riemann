module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.CampaignXXXIVPhaseOne
public import Mathlib.Tactic
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.CampaignXXXIV
open CampaignXXXIII Finset
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W] {m n : ℕ}

noncomputable def gamma (G : ThreeFreeDigraph V) := ∑ x, nd G (Fintype.equivFin V) x
def arcs (G : ThreeFreeDigraph V) := ∑ x, outDeg G x

theorem gamma_rank (G : ThreeFreeDigraph V) (r : V ≃ Fin m) :
    gamma G = ∑ x, nd G r x := missing_invariant G _ r

section Degrees
variable [DecidableEq V]

theorem degree_split (G : ThreeFreeDigraph V) (v : V) :
    outDeg G v + inDeg G v + nonDeg G v + 1 = Fintype.card V := by
  have h : (1 : ℕ) = ∑ y : V, if y = v then 1 else 0 := by simp
  unfold outDeg inDeg nonDeg
  rw [h,← card_univ]
  simp only [card_filter,← sum_add_distrib]
  conv_rhs => rw [show (univ : Finset V).card = ∑ _ : V, (1:ℕ) by simp]
  apply sum_congr rfl
  intro y _
  by_cases e : y = v
  · subst y; simp [G.irr]
  have a := G.asym v y
  cases b' : G.arc v y <;> cases c : G.arc y v <;> simp_all

theorem twice_gamma (G : ThreeFreeDigraph V) :
    2 * gamma G = ∑ x, nonDeg G x := by
  let r := Fintype.equivFin V
  rw [two_mul,gamma_rank G r]
  unfold nd nonDeg
  simp only [card_filter]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  rcases lt_trichotomy (r x) (r y) with h|h|h
  · simp [h,h.not_gt,(r.injective.ne_iff.mp h.ne).symm,and_comm]
  · simp [r.injective h]
  · simp [h,h.not_gt,r.injective.ne_iff.mp h.ne]

theorem density_of_filter (G : ThreeFreeDigraph V)
    (h : ∀ x, nonDeg G x < 2 * outDeg G x) :
    Fintype.card V ^ 2 ≤ 4 * arcs G ∧
    gamma G + (Fintype.card V ^ 2 + 3) / 4 ≤ Fintype.card V * (Fintype.card V - 1) / 2 := by
  have hi : ∑ x, inDeg G x = arcs G := by
    simp only [inDeg,arcs,outDeg,card_filter]; rw [sum_comm]
  have a := sum_congr (s₁ := univ) rfl (fun x _ => degree_split G x)
  have d := sum_le_sum (s := univ) (fun x _ => Nat.succ_le_of_lt (h x))
  simp only [Nat.succ_eq_add_one,sum_add_distrib,← mul_sum,hi,← twice_gamma,
    sum_const,card_univ,smul_eq_mul,mul_one,← sq] at a d
  rw [Nat.mul_sub,mul_one,← sq]
  unfold arcs at *
  omega

def MinimalBad (G : ThreeFreeDigraph V) : Prop :=
  ¬ PrefixCHCCSS G ∧ ∀ (W : Type u) [Fintype W] (H : ThreeFreeDigraph W),
    Fintype.card W < Fintype.card V → PrefixCHCCSS H

abbrev Del (v : V) := {x : V // x ≠ v}
abbrev eraseV (G : ThreeFreeDigraph V) (v : V) := induced G (· ≠ v)

theorem delete_order (G : ThreeFreeDigraph V) (v : V) (s : Del v ≃ Fin m) :
    ∃ r : V ≃ Fin (m+1), (r v).val = m ∧
    (∀ i : Del v, (r i).val = (s i).val) ∧
    (∀ i : Del v, b G r i = b (eraseV G v) s i) ∧
    (∑ x, b G r x) = (∑ i, b (eraseV G v) s i) + outDeg G v ∧
    gamma G = gamma (eraseV G v) + nonDeg G v := by
  let P := fun x => x ≠ v
  let t : {x // ¬P x} ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨v,by simp [P]⟩
      left_inv := fun i => Subtype.ext (not_not.mp i.2).symm
      right_inv := fun _ => Subsingleton.elim _ _ }
  let r := joinRank P s t
  let w := t.symm 0
  have last : (r v).val = m := by
    exact (right_rank P s t w).trans (Nat.add_zero m)
  have cross := fun i j hj => cross_rank P s t i ⟨j,hj⟩
  have left := fun i => left_rank P s t i
  have a (i : Del v) : b G r i = b (eraseV G v) s i := by
    rw [back_eq,back_eq]; exact initial_load r s (fun i => (left i).symm) cross _ i
  have d (i : Del v) : nd G r i = nd (eraseV G v) s i := by
    rw [hole_eq,hole_eq]; exact initial_load r s (fun i => (left i).symm) cross _ i
  have e : nd G r v = nonDeg G v := by
    have aux (y : V) : r y < r v ↔ y ≠ v := by
      refine ⟨fun lt eq => lt.ne (congrArg r eq),fun ne => ?_⟩
      have := left (⟨y,ne⟩ : Del v)
      change (r y).val < (r v).val
      rw [last]; exact this.symm ▸ (s ⟨y,ne⟩).isLt
    simp [nd,nonDeg,aux]
  have split (g : V → ℕ) : ∑ x, g x = (∑ x : Del v, g x) + g v := by
    rw [splitSum P]
    congr 1
    rw [← Equiv.sum_comp t.symm]
    simp [t]
  refine ⟨r,last,left,a,?_,?_⟩
  · rw [split,terminal_out G r v (by omega)]
    simp only [a]
  · rw [gamma_rank G r,gamma_rank _ s,split,e]
    simp only [d]

omit [DecidableEq V] in
theorem minimal_no_terminal (G : ThreeFreeDigraph V) (h : MinimalBad G) :
    ¬ StepCHCTerminalCSS G := by
  intro ht
  obtain ⟨k,r,br⟩ := best_exists G ht
  apply h.1
  refine ⟨_,r,fun x => ⟨br.1 x,?_⟩⟩
  by_cases hx : ∀ y, r y ≤ r x
  · obtain ⟨_,s,hstep,hs⟩ := ht
    simp only [CSSAt,hx,filter_true]
    rw [missing_invariant G r s]
    exact le_trans (Nat.mul_le_mul_left _ (br.2 _ s (by
      assumption))) hs
  · push Not at hx
    obtain ⟨y,hy⟩ := hx
    exact best_prefix_budget G r br x (terminal_relaxation _ (h.2 _ _
      (Fintype.card_subtype_lt (x := y) hy.not_ge)))

theorem excess (G : ThreeFreeDigraph V) (h : MinimalBad G) (v : V)
    (hv : 3*outDeg G v < Fintype.card V) (s : Del v ≃ Fin m)
    (hs : Steps (eraseV G v) s) :
    gamma G < 2 * ((∑ x, b (eraseV G v) s x) + outDeg G v) := by
  obtain ⟨r,last,rank,a,c,_⟩ := delete_order G v s
  have card : Fintype.card V = m+1 := by simpa using Fintype.card_congr r
  have endv := terminal_out G r v (by omega)
  by_contra! bad
  apply minimal_no_terminal G h
  refine ⟨_,r,?_,?_⟩
  · intro x
    by_cases e : x = v
    · subst x; omega
    let i : Del v := ⟨x,e⟩
    change 3 * b G r i ≤ (r i).val
    rw [a,rank]
    exact hs i
  · rw [TotalCSS,c,← gamma_rank]
    exact bad

theorem min_counterexample_degree_bound (G : ThreeFreeDigraph V) (h : MinimalBad G) (v : V) :
    nonDeg G v < 2*outDeg G v ∧ Fintype.card V ≤ 3*outDeg G v + inDeg G v ∧
    1 ≤ outDeg G v ∧ (3*outDeg G v < Fintype.card V → 1 ≤ inDeg G v) := by
  have d := degree_split G v
  suffices nonDeg G v < 2*outDeg G v by omega
  by_contra! le
  obtain ⟨m,s,hs⟩ := h.2 _ (eraseV G v) (Fintype.card_subtype_lt (x := v) (by simp))
  have a := excess G h v (by omega) s (fun x => (hs x).1)
  obtain ⟨_,_,_,_,_,b'⟩ := delete_order G v s
  have c := total _ s hs
  rw [TotalCSS,← gamma_rank] at c
  omega
end Degrees

theorem degree_inference_fails :
    (∀ x, nonDeg square x < 2*outDeg square x ∧
      3*outDeg square x < 4 ∧ outDeg square x = inDeg square x) := by decide

theorem minimal_strong (G : ThreeFreeDigraph V) (h : MinimalBad G) :
    Strong G ∧ 4 ≤ Fintype.card V ∧ Live G := by
  classical
  have hs : Strong G := by
    by_contra hn
    unfold Strong at hn
    push Not at hn
    obtain ⟨x,y,ne⟩ := hn
    let P := fun z => ¬ Reach G x z
    have hp : Fintype.card (Subtype P) < Fintype.card V :=
      Fintype.card_subtype_lt (x := x) (by exact fun a => a .refl)
    have hq : Fintype.card {z // ¬ P z} < Fintype.card V :=
      Fintype.card_subtype_lt (x := y) (by exact fun a => a ne)
    apply h.1
    apply topological_cut P G _ (h.2 _ _ hp) (h.2 _ _ hq)
    intro w z
    exact Bool.eq_false_iff.mpr fun e => z.2 (.tail (not_not.mp w.2) e)
  cases subsingleton_or_nontrivial V with
  | inl a =>
    obtain ⟨_,r,bh,_⟩ := acyclic_order G (fun x y e => (arc_ne G e (Subsingleton.elim x y)).elim)
    exact (h.1 ⟨_,r,bh⟩).elim
  | inr a =>
    have live := strong_live G hs
    exact ⟨hs,live_four G live,live⟩

theorem minimal_counterexample_obstruction [DecidableEq V] (G : ThreeFreeDigraph V)
    (h : MinimalBad G) :
    (Strong G ∧ 4 ≤ Fintype.card V ∧ Live G) ∧
    (∀ v, nonDeg G v < 2*outDeg G v) ∧
    (Fintype.card V ^ 2 ≤ 4*arcs G ∧
      gamma G + (Fintype.card V ^ 2 + 3)/4 ≤ Fintype.card V * (Fintype.card V - 1)/2) ∧
    ∀ v, 3*outDeg G v < Fintype.card V → ∀ k (s : Del v ≃ Fin k),
      Best (eraseV G v) s →
      let cost := ∑ x, b (eraseV G v) s x
      2*cost ≤ gamma (eraseV G v) ∧ gamma G < 2*(cost+outDeg G v) ∧
      gamma (eraseV G v) - 2*cost < 2*outDeg G v - nonDeg G v := by
  have deg := fun x => (min_counterexample_degree_bound G h x).1
  refine ⟨minimal_strong G h,deg,density_of_filter G deg,?_⟩
  intro v hv k s best
  obtain ⟨_,t,ht⟩ := h.2 _ (eraseV G v) (Fintype.card_subtype_lt (x := v) (by simp))
  have bud := total _ t ht
  rw [TotalCSS,← gamma_rank] at bud
  have c := best.2 _ t (fun x => (ht x).1)
  have a := excess G h v hv s best.1
  obtain ⟨_,_,_,_,_,b'⟩ := delete_order G v s
  dsimp only
  omega

theorem min_counterexample_reduced_iff : PrefixCHCCSSLaw.{u} ↔
    ∀ (X : Type u) [Fintype X] [DecidableEq X] (G : ThreeFreeDigraph X),
      Strong G → 4 ≤ Fintype.card X → (∀ v, nonDeg G v < 2*outDeg G v) → PrefixCHCCSS G := by
  refine ⟨fun h X _ _ G _ _ _ => h X G,?_⟩
  classical
  intro h X inst G
  induction hn : Fintype.card X using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    by_contra bad
    have m' : MinimalBad G := ⟨bad,fun W _ H lt => ih _ (lt.trans_eq hn) W H rfl⟩
    obtain ⟨s,c,_⟩ := minimal_strong G m'
    exact bad (h X G s c (fun v => (min_counterexample_degree_bound G m' v).1))

section Four
variable {A B C D : Type u} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable (g : ThreeFreeDigraph A) (h : ThreeFreeDigraph B)
  (i : ThreeFreeDigraph C) (j : ThreeFreeDigraph D)

-- In the displayed sum order the wrap goes from D to A.
def fourArc : A ⊕ B ⊕ C ⊕ D → A ⊕ B ⊕ C ⊕ D → Bool
  | .inl x, .inl y => g.arc x y
  | .inr (.inl x), .inr (.inl y) => h.arc x y
  | .inr (.inr (.inl x)), .inr (.inr (.inl y)) => i.arc x y
  | .inr (.inr (.inr x)), .inr (.inr (.inr y)) => j.arc x y
  | .inl _, .inr (.inl _) => true
  | .inr (.inl _), .inr (.inr (.inl _)) => true
  | .inr (.inr (.inl _)), .inr (.inr (.inr _)) => true
  | .inr (.inr (.inr _)), .inl _ => true
  | _,_ => false

def fourBlockSubst : ThreeFreeDigraph (A ⊕ B ⊕ C ⊕ D) where
  arc := fourArc g h i j
  irr := by rintro (x|x|x|x) <;> simp [fourArc,g.irr,h.irr,i.irr,j.irr]
  asym := by
    rintro (x|x|x|x) (y|y|y|y) <;> simp [fourArc] <;>
      first | apply g.asym | apply h.asym | apply i.asym | apply j.asym
  free := by
    rintro (x|x|x|x) (y|y|y|y) (z|z|z|z) <;> simp [fourArc] <;>
      first | apply g.free | apply h.free | apply i.free | apply j.free

def catRank (r : V ≃ Fin m) (s : W ≃ Fin n) :=
  (Equiv.sumCongr r s).trans finSumFinEquiv

omit [Fintype V] [Fintype W] in
theorem cat_left (r : V ≃ Fin m) (s : W ≃ Fin n) (x : V) :
    (catRank r s (.inl x)).val = (r x).val := rfl
omit [Fintype V] [Fintype W] in
theorem cat_right (r : V ≃ Fin m) (s : W ≃ Fin n) (x : W) :
    (catRank r s (.inr x)).val = m + (s x).val := by simp [catRank]
omit [Fintype V] [Fintype W] in
theorem cat_lt (r : V ≃ Fin m) (s : W ≃ Fin n) (x : V) (y : W) :
    catRank r s (.inl x) < catRank r s (.inr y) := by
  rw [Fin.lt_def,cat_left,cat_right]; omega

theorem transfer (G : ThreeFreeDigraph V) (H : ThreeFreeDigraph W) (e : V ≃ W)
    (a : ∀ x y, H.arc (e x) (e y) = G.arc x y) (p : PrefixCHCCSS H) : PrefixCHCCSS G := by
  obtain ⟨k,s,hs⟩ := p
  let r := e.trans s
  have b1 (x : V) : b H s (e x) = b G r x := by
    rw [back_eq,back_eq,loadAt,← Equiv.sum_comp e]
    simp [back,a,r,loadAt]
    rfl
  have b2 (x : V) : nd H s (e x) = nd G r x := by
    rw [hole_eq,hole_eq,loadAt,← Equiv.sum_comp e]
    simp [hole,a,r,loadAt]
  refine ⟨_,r,fun x => ?_⟩
  have t := hs (e x)
  simp only [CSSAt,sum_filter] at t ⊢
  rw [← Equiv.sum_comp e (fun y => if s y ≤ s (e x) then b H s y else 0),
    ← Equiv.sum_comp e (fun y => if s y ≤ s (e x) then nd H s y else 0)] at t
  simp only [b1,b2] at t
  exact t

theorem rotate_four (p : PrefixCHCCSS (fourBlockSubst h i j g)) :
    PrefixCHCCSS (fourBlockSubst g h i j) := by
  let e : (A ⊕ B ⊕ C ⊕ D) ≃ (B ⊕ C ⊕ D ⊕ A) :=
    (Equiv.sumComm _ _).trans ((Equiv.sumAssoc _ _ _).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumAssoc _ _ _)))
  apply transfer _ _ e _ p
  rintro (x|x|x|x) (y|y|y|y) <;> rfl

theorem interpolate_charge (a b' c d t : ℕ) (rot : RotationOK a b' c d) (ht : t ≤ a) :
    2*(t*b') ≤ b'*d + t*c := by
  unfold RotationOK at rot
  by_cases h : 2*b' ≤ c
  · nlinarith
  · nlinarith [Nat.mul_le_mul (show c ≤ 2*b' by omega) (show 0 ≤ a-t by omega),
      Nat.mul_le_mul (show c ≤ 2*b' by omega) ht]

omit [Fintype V] [Fintype W] in
theorem catLtll (r : V ≃ Fin m) (s : W ≃ Fin n) (x : V) (y : V) :
    catRank r s (.inl x) < catRank r s (.inl y) ↔ r x < r y := by
  simp only [Fin.lt_def,cat_left]
omit [Fintype V] [Fintype W] in
theorem catLtlr (r : V ≃ Fin m) (s : W ≃ Fin n) (x : V) (y : W) :
    catRank r s (.inl x) < catRank r s (.inr y) ↔ True := by
  simp only [Fin.lt_def,cat_left,cat_right]
  simp only [iff_true]
  omega
omit [Fintype V] [Fintype W] in
theorem catLtrl (r : V ≃ Fin m) (s : W ≃ Fin n) (x : W) (y : V) :
    catRank r s (.inr x) < catRank r s (.inl y) ↔ False := by
  simp only [Fin.lt_def,cat_left,cat_right]
  simp only [iff_false]
  omega
omit [Fintype V] [Fintype W] in
theorem catLtrr (r : V ≃ Fin m) (s : W ≃ Fin n) (x : W) (y : W) :
    catRank r s (.inr x) < catRank r s (.inr y) ↔ s x < s y := by
  simp only [Fin.lt_def,cat_right]
  omega
omit [Fintype V] [Fintype W] in
theorem catLell (r : V ≃ Fin m) (s : W ≃ Fin n) (x : V) (y : V) :
    catRank r s (.inl x) ≤ catRank r s (.inl y) ↔ r x ≤ r y := by
  simp only [Fin.le_def,cat_left]
omit [Fintype V] [Fintype W] in
theorem catLelr (r : V ≃ Fin m) (s : W ≃ Fin n) (x : V) (y : W) :
    catRank r s (.inl x) ≤ catRank r s (.inr y) ↔ True := by
  simp only [Fin.le_def,cat_left,cat_right]
  simp only [iff_true]
  omega
omit [Fintype V] [Fintype W] in
theorem catLerl (r : V ≃ Fin m) (s : W ≃ Fin n) (x : W) (y : V) :
    catRank r s (.inr x) ≤ catRank r s (.inl y) ↔ False := by
  simp only [Fin.le_def,cat_left,cat_right]
  simp only [iff_false]
  omega
omit [Fintype V] [Fintype W] in
theorem catLerr (r : V ≃ Fin m) (s : W ≃ Fin n) (x : W) (y : W) :
    catRank r s (.inr x) ≤ catRank r s (.inr y) ↔ s x ≤ s y := by
  simp only [Fin.le_def,cat_right]
  omega

set_option maxHeartbeats 2000000 in
theorem ordered_four (p : PrefixCHCCSS g) (q : PrefixCHCCSS h)
    (u : PrefixCHCCSS i) (v : PrefixCHCCSS j)
    (rot : RotationOK (Fintype.card D) (Fintype.card A) (Fintype.card B) (Fintype.card C)) :
    PrefixCHCCSS (fourBlockSubst g h i j) := by
  obtain ⟨l,r,hr⟩ := p
  obtain ⟨k,s,hs⟩ := q
  obtain ⟨o,t,ht⟩ := u
  obtain ⟨w,z,hz⟩ := v
  have ca : Fintype.card A = l := by simpa using Fintype.card_congr r
  have cb : Fintype.card B = k := by simpa using Fintype.card_congr s
  have cc : Fintype.card C = o := by simpa using Fintype.card_congr t
  have ga := total g r hr
  have gb := total h s hs
  have gc := total i t ht
  let R := catRank r (catRank s (catRank t z))
  let G := fourBlockSubst g h i j
  have cost : ∀ x, b G R x = Sum.elim (b g r)
      (Sum.elim (b h s) (Sum.elim (b i t) (fun y => Fintype.card A + b j z y))) x := by
    rintro (x|x|x|x) <;>
      simp [back_eq,loadAt,Fintype.sum_sum_type,back,R,G,fourBlockSubst,fourArc,
        catLtll,catLtlr,catLtrl,catLtrr]
  have miss : ∀ x, nd G R x = Sum.elim (nd g r)
      (Sum.elim (nd h s) (Sum.elim (fun y => Fintype.card A + nd i t y)
        (fun y => Fintype.card B + nd j z y))) x := by
    rintro (x|x|x|x) <;>
      simp [hole_eq,loadAt,Fintype.sum_sum_type,hole,R,G,fourBlockSubst,fourArc,
        catLtll,catLtlr,catLtrl,catLtrr]
  refine ⟨_,R,?_⟩
  unfold TotalCSS at ga gb gc
  unfold G R at cost miss
  rintro (x|x|x|x) <;> simp only [CSSAt,sum_filter,Fintype.sum_sum_type,cost,miss,
    Sum.elim_inl,Sum.elim_inr,R,catLell,catLelr,catLerl,catLerr,ite_true,ite_false,sum_const_zero,add_zero,cat_left,cat_right]
  · simpa only [CSSAt,sum_filter] using hr x
  · have hx := hs x
    simp only [CSSAt,sum_filter] at hx
    omega
  · have hx := ht x
    simp only [CSSAt,sum_filter] at hx
    simp only [← sum_filter,sum_add_distrib,sum_const,smul_eq_mul]
    simp only [← sum_filter] at hx
    omega
  · have hx := hz x
    unfold CSSAt at hx
    have aux := interpolate_charge _ _ _ _ _ rot (card_le_univ (univ.filter fun y => z y ≤ z x))
    have step := rot.1
    simp only [← sum_filter,sum_add_distrib,sum_const,smul_eq_mul,card_univ]
    rw [mul_comm (Fintype.card C) (Fintype.card A)]
    omega

theorem rotation_exists (a b' c d : ℕ) :
    RotationOK d a b' c ∨ RotationOK a b' c d ∨ RotationOK b' c d a ∨ RotationOK c d a b' := by
  by_cases zero : a = 0 ∨ b' = 0 ∨ c = 0 ∨ d = 0
  · rcases zero with e|e|e|e <;> simp [RotationOK,e]
  rcases (show (a ≤ b' ∧ a ≤ c ∧ a ≤ d) ∨ (b' ≤ c ∧ b' ≤ d ∧ b' ≤ a) ∨
      (c ≤ d ∧ c ≤ a ∧ c ≤ b') ∨ (d ≤ a ∧ d ≤ b' ∧ d ≤ c) by omega) with
      ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
  · have := least_block_rotation _ _ _ _ (by omega) x y z; tauto
  · have := least_block_rotation _ _ _ _ (by omega) x y z; tauto
  · have := least_block_rotation _ _ _ _ (by omega) x y z; tauto
  · have := least_block_rotation _ _ _ _ (by omega) x y z; tauto

theorem unequal_four_block_closure (p : PrefixCHCCSS g) (q : PrefixCHCCSS h)
    (u : PrefixCHCCSS i) (v : PrefixCHCCSS j) :
    PrefixCHCCSS (fourBlockSubst g h i j) := by
  rcases rotation_exists (Fintype.card A) (Fintype.card B) (Fintype.card C)
    (Fintype.card D) with a|a|a|a
  · exact ordered_four g h i j p q u v a
  · apply rotate_four
    exact ordered_four h i j g q u v p a
  · apply rotate_four; apply rotate_four
    exact ordered_four i j g h u v p q a
  · apply rotate_four; apply rotate_four; apply rotate_four
    exact ordered_four j g h i v p q u a
end Four

-- B,C,D,A in reference order. The four cell sizes cyclically are 1,4,2,5.
abbrev Point99 := Fin 12
def cell99 (x : Point99) : Fin 4 :=
  if x < 4 then 0 else if x < 6 then 1 else if x < 11 then 2 else 3
def gapGraph : ThreeFreeDigraph Point99 where
  arc x y := nextBlock (cell99 x) (cell99 y) ||
    (cell99 x == cell99 y && decide (x < y))
  irr := by decide
  asym := by decide
  free := by decide

def paid99 : Point99 ≃ Fin 12 where
  toFun := fun x => x + 1
  invFun := fun x => x - 1
  left_inv := fun _ => add_sub_cancel_right _ _
  right_inv := fun _ => sub_add_cancel _ _

set_option maxHeartbeats 2000000 in
theorem gap_costs :
    Valid gapGraph paid99 ∧ (∑ x, b gapGraph paid99 x) = 5 ∧
    (∑ x, b gapGraph (idRank 12) x) = 4 ∧ gamma gapGraph = 22 := by
  rw [gamma_rank gapGraph (idRank 12)]
  unfold Valid CSSAt
  decide +kernel

abbrev Pair99 := Point99 × Point99
def ring99 (x y : Point99) : Finset Pair99 := {(11,x),(x,4),(4,y),(y,11)}

-- Four disjoint squares unconditionally. With an eligible last point in D,
-- avoid that point and charge its wrap separately. In B use two forced arcs.
def tickets (v : Point99) (k : Fin 5) : Finset Pair99 :=
  let x : Point99 := ⟨k.val,by omega⟩
  if v < 4 then
    if k.val < 3 then ring99 (if x < v then x else x+1) (6+x)
    else {(v,x+1)}
  else if k.val < 4 then ring99 x (if 6+x < v then 6+x else 7+x)
  else {(v,11)}

def Usable (v : Point99) (s : Finset Pair99) :=
  (∃ x : Point99, gapGraph.arc v x = true ∧ s = {(v,x)}) ∨
  ∃ x y : Point99, x < 4 ∧ 6 ≤ y ∧ y < 11 ∧ s = ring99 x y

set_option maxHeartbeats 3000000 in
theorem ticket_check :
    ∀ v : Point99, 3 * outDeg gapGraph v < 12 →
      (∀ k, Usable v (tickets v k)) ∧
      ∀ k l, k ≠ l → Disjoint (tickets v k) (tickets v l) := by
  unfold Usable
  simp only [Finset.disjoint_left]
  decide +kernel

theorem ticket_cost (r : Point99 → ℕ) (inj : Function.Injective r)
    (v : Point99) (hv : ∀ x, r x ≤ r v) (s : Finset Pair99) (h : Usable v s) :
    ∃ e ∈ s, toll gapGraph r e.1 e.2 = 1 := by
  rcases h with ⟨x,a,rfl⟩|⟨x,y,hx,hy,hz,rfl⟩
  · exact ⟨(v,x),mem_singleton_self _,ite_eq_left ⟨lt_of_le_of_ne (hv x)
      (inj.ne (arc_ne gapGraph a).symm),a⟩⟩
  have cycle : ∀ i j : Point99, i < 4 → 6 ≤ j → j < 11 →
      gapGraph.arc 11 i ∧ gapGraph.arc i 4 ∧ gapGraph.arc 4 j ∧ gapGraph.arc j 11 :=
    by decide
  obtain ⟨a,b',c,d⟩ := cycle x y hx hy hz
  by_cases t : r x < r 11
  · exact ⟨(11,x),by simp [ring99],ite_eq_left ⟨t,a⟩⟩
  by_cases u : r 4 < r x
  · exact ⟨(x,4),by simp [ring99],ite_eq_left ⟨u,b'⟩⟩
  by_cases w : r y < r 4
  · exact ⟨(4,y),by simp [ring99],ite_eq_left ⟨w,c⟩⟩
  have ne := inj.ne (arc_ne gapGraph d)
  exact ⟨(y,11),by simp [ring99],ite_eq_left ⟨by change r 11 < r y; omega,d⟩⟩

theorem ticket_bound {k : ℕ} (r : Point99 → ℕ) (inj : Function.Injective r)
    (v : Point99) (hv : ∀ x, r x ≤ r v) (T : Fin k → Finset Pair99)
    (h : ∀ i, Usable v (T i)) (dis : ∀ i j, i ≠ j → Disjoint (T i) (T j)) :
    k ≤ costOf gapGraph r := by
  choose e mem paid using fun i => ticket_cost r inj v hv (T i) (h i)
  let f : Fin k ↪ Pair99 := ⟨e,fun i j eq => by
    by_contra ne
    exact disjoint_left.mp (dis i j ne) (mem i) (eq.symm ▸ mem j)⟩
  let charge := fun p : Pair99 => toll gapGraph r p.1 p.2
  have total' := sum_le_sum_of_subset (f := charge) (subset_univ (univ.map f))
  rw [sum_map,Fintype.sum_prod_type] at total'
  have p (i) : charge (f i) = 1 := paid i
  simp only [p,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at total'
  exact total'

theorem gap_lower (r : Point99 → ℕ) (inj : Function.Injective r) :
    4 ≤ costOf gapGraph r := by
  obtain ⟨v,_,hv⟩ := exists_max_image univ r univ_nonempty
  apply ticket_bound r inj v (fun x => hv x (mem_univ _))
    (fun i : Fin 4 => ring99 ⟨i.val,by omega⟩ ⟨6+i.val,by omega⟩)
  · intro i
    refine Or.inr ⟨⟨i.val,by omega⟩,⟨6+i.val,by omega⟩,?_,?_,?_,rfl⟩ <;> fin_cases i <;> decide
  · simp only [disjoint_left]
    decide +kernel

theorem step_gap_witness :
    PrefixCHCCSS gapGraph ∧ (∑ x, b gapGraph (idRank 12) x) = 4 ∧
    (∑ x, b gapGraph paid99 x) = 5 ∧
    ∀ k (r : Point99 ≃ Fin k), Steps gapGraph r →
      (∑ x, b gapGraph (idRank 12) x) < ∑ x, b gapGraph r x := by
  refine ⟨⟨_,paid99,gap_costs.1⟩,gap_costs.2.2.1,gap_costs.2.1,?_⟩
  intro k r hs
  have size : k = 12 := by simpa using (Fintype.card_congr r).symm
  subst k
  let v := r.symm 11
  have last : (r v).val + 1 = 12 := by simp [v]
  have a := hs v
  rw [terminal_out gapGraph r v last] at a
  obtain ⟨p,q⟩ := ticket_check v (by omega)
  rw [gap_costs.2.2.1,← cost_eq]
  exact ticket_bound _ (fun _ _ e => r.injective (Fin.ext e)) v
    (fun x => by omega) (tickets v) p q

-- Adding a universal sink lets the terminal test be paid at ordinary optimum.
def sink99 : ThreeFreeDigraph (Point99 ⊕ Unit) where
  arc
    | .inl x,.inl y => gapGraph.arc x y
    | .inl _,.inr _ => true
    | .inr _,_ => false
  irr := by rintro (x|x); exact gapGraph.irr x; rfl
  asym := by rintro (x|x) (y|y) <;> simp; apply gapGraph.asym
  free := by rintro (x|x) (y|y) (z|z) <;> simp; apply gapGraph.free

def one99 : Unit ≃ Fin 1 := ⟨fun _ => 0, fun _ => (),fun _ => rfl,fun _ => Subsingleton.elim _ _⟩

set_option maxHeartbeats 2000000 in
theorem sink_orders :
    ((∑ x, b sink99 (catRank (idRank 12) one99) x) = 4 ∧
     ∀ x, (catRank (idRank 12) one99 x).val + 1 = 13 → 3 * outDeg sink99 x < 13) ∧
    Valid sink99 (catRank paid99 one99) ∧
      (∑ x, b sink99 (catRank paid99 one99) x) = 5 := by
  unfold Valid CSSAt
  decide +kernel

theorem sink_gap (r : (Point99 ⊕ Unit) ≃ Fin m) :
    4 ≤ (∑ x, b sink99 r x) ∧ (Steps sink99 r → 5 ≤ ∑ x, b sink99 r x) := by
  let q := fun x : Point99 => (r (.inl x)).val
  have inj : Function.Injective q := fun _ _ eq => Sum.inl.inj (r.injective (Fin.ext eq))
  let fee := fun x : Point99 => if r (.inr ()) < r (.inl x) then 1 else 0
  have cost : (∑ x, b sink99 r x) = costOf gapGraph q + ∑ x, fee x := by
    rw [← cost_eq]
    simp only [costOf,Fintype.sum_sum_type]
    simp [-sum_boole,toll,sink99,q,fee,sum_add_distrib]
  have lb := gap_lower q inj
  rw [cost]
  refine ⟨by omega,fun hs => ?_⟩
  obtain ⟨v,_,hv⟩ := exists_max_image univ q univ_nonempty
  by_cases early : r (.inr ()) < r (.inl v)
  · have paid : fee v ≤ ∑ x, fee x := single_le_sum (f := fee) (fun _ _ => Nat.zero_le _) (mem_univ v)
    have : fee v = 1 := ite_eq_left early
    omega
  have bv : outDeg gapGraph v ≤ b sink99 r (.inl v) := by
    unfold outDeg b
    apply card_le_card_of_injOn Sum.inl
    · intro x hx
      have ax := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hv x (mem_univ _))
        (fun e => inj.ne (arc_ne gapGraph ax).symm (congrArg Fin.val e)),ax⟩
    · exact Sum.inl_injective.injOn
  have sz : m = 13 := by simpa [Point99] using (Fintype.card_congr r).symm
  have ne := r.injective.ne (show (Sum.inl v : Point99 ⊕ Unit) ≠ .inr () by simp)
  have a := hs (.inl v)
  obtain ⟨p,d⟩ := ticket_check v (by omega)
  exact le_trans (ticket_bound q inj v (fun x => hv x (mem_univ _)) (tickets v) p d)
    (Nat.le_add_right _ _)

end NextRiemannChallenge.CampaignXXXIV
