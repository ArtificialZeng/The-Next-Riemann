module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.CampaignXXXIII
open Finset
universe u

structure ThreeFreeDigraph (V : Type u) where
  arc : V → V → Bool
  irr : ∀ x, arc x x = false
  asym : ∀ x y, arc x y → arc y x = false
  free : ∀ x y z, arc x y → arc y z → arc z x = false

variable {V : Type u} [Fintype V] {n : ℕ}
-- The inverse permutation stores positions instead of enumerating vertices.
def b (G : ThreeFreeDigraph V) (r : V ≃ Fin n) (x : V) :=
  #{y | r y < r x ∧ G.arc x y}
def f (G : ThreeFreeDigraph V) (r : V ≃ Fin n) (x : V) :=
  #{y | r y < r x ∧ G.arc y x}
def nd (G : ThreeFreeDigraph V) (r : V ≃ Fin n) (x : V) :=
  #{y | r y < r x ∧ G.arc x y = false ∧ G.arc y x = false}
def outDeg (G : ThreeFreeDigraph V) (x : V) := #{y | G.arc x y}
def inDeg (G : ThreeFreeDigraph V) (x : V) := #{y | G.arc y x}
def nonDeg [DecidableEq V] (G : ThreeFreeDigraph V) (x : V) :=
  #{y | y ≠ x ∧ G.arc x y = false ∧ G.arc y x = false}

def Balanced (G : ThreeFreeDigraph V) (r : V ≃ Fin n) (x : V) :=
  b G r x ≤ f G r x ∧ b G r x ≤ nd G r x
def CSSAt (G : ThreeFreeDigraph V) (r : V ≃ Fin n) (x : V) :=
  2 * (∑ y ∈ univ.filter (fun y => r y ≤ r x), b G r y) ≤
      ∑ y ∈ univ.filter (fun y => r y ≤ r x), nd G r y
def Good (G : ThreeFreeDigraph V) (r : V ≃ Fin n) :=
  ∀ x, Balanced G r x ∧ CSSAt G r x
def PrefixTriBalancedCSS (G : ThreeFreeDigraph V) := ∃ n, ∃ r : V ≃ Fin n, Good G r
def Law : Prop := ∀ (V : Type u) [Fintype V] (G : ThreeFreeDigraph V), PrefixTriBalancedCSS G
def TotalCSS (G : ThreeFreeDigraph V) (r : V ≃ Fin n) :=
  2 * (∑ x, b G r x) ≤ ∑ x, nd G r x
def GlobalTriBalancedCSS (G : ThreeFreeDigraph V) :=
  ∃ n, ∃ r : V ≃ Fin n, TotalCSS G r ∧ ∀ x, (r x).val + 1 = n → Balanced G r x
def PrefixCHCCSS (G : ThreeFreeDigraph V) :=
  ∃ n, ∃ r : V ≃ Fin n, ∀ x, 3 * b G r x ≤ (r x).val ∧ CSSAt G r x
def TriBalancedVertex [DecidableEq V] (G : ThreeFreeDigraph V) :=
  ∃ x, outDeg G x ≤ inDeg G x ∧ outDeg G x ≤ nonDeg G x
def CaccettaHaggkvistThree (G : ThreeFreeDigraph V) :=
  Nonempty V → ∃ x, 3 * outDeg G x < Fintype.card V
def ChudnovskySeymourSullivan (G : ThreeFreeDigraph V) :=
  ∃ n, ∃ r : V ≃ Fin n, TotalCSS G r

theorem step_partition_eq_t (G : ThreeFreeDigraph V) (r : V ≃ Fin n) (x : V) :
    b G r x + f G r x + nd G r x = (r x).val := by
  have eq : #{y | r y < r x} = (r x).val := by
    rw [← Fin.card_Iio (r x)]
    exact card_bij' (fun y _ => r y) (fun i _ => r.symm i)
      (by simp) (by simp) (by simp) (by simp)
  rw [← eq]
  unfold b f nd
  simp only [card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have := G.asym x y
  cases h : G.arc x y <;> cases j : G.arc y x <;> by_cases k : r y < r x <;> simp_all

theorem total_of_good (G : ThreeFreeDigraph V) (r : V ≃ Fin n) (p : Good G r)
    (x : V) (hx : ∀ y, r y ≤ r x) : TotalCSS G r := by
  have h := (p x).2
  simpa [CSSAt, TotalCSS, hx] using h

theorem missing_invariant (G : ThreeFreeDigraph V) (r : V ≃ Fin n)
    {m : ℕ} (q : V ≃ Fin m) : ∑ x, nd G r x = ∑ x, nd G q x := by
  suffices h : (∑ x, nd G r x) + (∑ x, nd G r x) =
      (∑ x, nd G q x) + (∑ x, nd G q x) by omega
  unfold nd
  simp only [card_filter]
  conv_lhs => rhs; rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rcases lt_trichotomy (r x) (r y) with h|h|h
  · have hn := mt r.injective.eq_iff.mpr h.ne
    rcases lt_or_gt_of_ne (q.injective.ne hn) with j|j <;>
      simp [h, j, h.not_gt, j.not_gt, and_comm]
  · simp [r.injective h]
  · have hn := mt r.injective.eq_iff.mpr h.ne
    rcases lt_or_gt_of_ne (q.injective.ne hn) with j|j <;>
      simp [h, j, h.not_gt, j.not_gt, and_comm]

-- Four blocks A -> B -> C -> D -> A. The identity ranking is D,A-,B,C,A+.
abbrev X := Fin 53
def block (x : X) : Fin 4 :=
  if x.val < 4 then 3 else if x.val < 44 then 0 else if x.val < 47 then 1
  else if x.val < 52 then 2 else 0

def nextBlock (i j : Fin 4) : Bool := decide ((i.val + 1) % 4 = j.val)
def edge (x y : X) : Bool :=
  nextBlock (block x) (block y) ||
    (block x == block y && block x != 2 && decide (x < y))

theorem block_rules : ∀ i j k : Fin 4,
    (nextBlock i j → ¬nextBlock j i) ∧
    (nextBlock i j → nextBlock j k → ¬nextBlock k i) ∧ ¬nextBlock i i := by decide

def trap : ThreeFreeDigraph X where
  arc := edge
  irr x := by simp [edge, Bool.eq_false_iff.mpr (block_rules (block x) 0 0).2.2]
  asym x y := by
    have a := (block_rules (block x) (block y) 0).1
    have c := (block_rules (block x) 0 0).2.2
    intro hx
    apply Bool.eq_false_iff.mpr
    intro hy
    revert hx hy
    simp only [edge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rintro (h|⟨⟨h,_⟩,l⟩) (j|⟨⟨j,_⟩,m⟩)
    · exact a h j
    · exact c (j ▸ h)
    · exact c (h.symm ▸ j)
    · exact l.not_ge m.le
  free x y z := by
    have h := block_rules (block x) (block y) (block z)
    have j := block_rules (block y) (block z) (block x)
    have l := block_rules (block z) (block x) (block y)
    intro hx hy
    apply Bool.eq_false_iff.mpr
    intro hz
    revert hx hy hz
    simp only [edge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rintro (a|⟨⟨a,_⟩,s⟩) (b'|⟨⟨b',_⟩,t⟩) (c|⟨⟨c,_⟩,u⟩)
    · exact h.2.1 a b' c
    · exact h.1 a (by rwa [c] at b')
    · exact l.1 c (by rwa [b'] at a)
    · exact h.2.2 (by rwa [b', c] at a)
    · exact j.1 b' (by rwa [a] at c)
    · exact j.2.2 (by rwa [c, a] at b')
    · exact l.2.2 (by rwa [a, b'] at c)
    · exact (s.trans t).not_ge u.le

def part (i : Fin 4) := univ.filter (fun x : X => block x = i)
theorem sizes : #(part 0) = 41 ∧ #(part 1) = 3 ∧ #(part 2) = 5 ∧ #(part 3) = 4 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem degree_bounds : ∀ x : X,
    (block x = 1 → nonDeg trap x = 4) ∧
    (block x = 2 → inDeg trap x = 3) ∧
    (block x = 3 → nonDeg trap x = 3 ∧ inDeg trap x ≤ 8) := by
  decide +kernel

def natural : X ≃ Fin 53 := Equiv.refl _
def cost (x : X) := if x.val < 47 then 0 else if x.val < 52 then 4 else 3
def holes (x : X) := if x.val < 44 then 0 else if x.val < 47 then 4
  else if x.val < 52 then 40 + (x.val - 47) else 5

set_option maxHeartbeats 6000000 in
theorem profile : ∀ x, b trap natural x = cost x ∧ nd trap natural x = holes x := by
  decide +kernel

theorem profile_totals : (∑ x, cost x) = 23 ∧ (∑ x, holes x) = 227 := by
  decide +kernel

theorem earlier_block (r : X ≃ Fin n) (x : X) (i : Fin 4)
    (h : nextBlock (block x) i) (early : ∀ y, block y = i → r y ≤ r x) :
    #(part i) ≤ b trap r x := by
  apply card_le_card
  intro y hy
  have e := (mem_filter.mp hy).2
  have a : trap.arc x y := by simp [trap, edge, e, h]
  have ne : r y ≠ r x := by
    intro eq
    rw [r.injective eq, trap.irr] at a
    contradiction
  exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (early y e) ne, a⟩

theorem last_outside (r : X ≃ Fin n) (p : ∀ x, Balanced trap r x) (x : X)
    (hx : block x ≠ 0) (last : ∀ y, block y ≠ 0 → r y ≤ r x) :
    (r x).val ≤ 14 := by
  have hi : f trap r x ≤ inDeg trap x :=
    card_le_card fun y h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩
  have hn : nd trap r x ≤ nonDeg trap x := by
    apply card_le_card
    intro y h
    obtain ⟨_, lt, ne⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _, fun e => lt.ne (congrArg r e), ne⟩
  obtain ⟨a,d⟩ := p x
  have t := step_partition_eq_t trap r x
  rcases show block x = 1 ∨ block x = 2 ∨ block x = 3 by omega with h|h|h
  · have e := earlier_block r x 2 (by rw [h]; decide)
      (fun y hy => last y (by rw [hy]; decide))
    have := (degree_bounds x).1 h
    have := sizes.2.2.1
    omega
  · have e := earlier_block r x 3 (by rw [h]; decide)
      (fun y hy => last y (by rw [hy]; decide))
    have := (degree_bounds x).2.1 h
    have := sizes.2.2.2
    omega
  · obtain ⟨m,i⟩ := (degree_bounds x).2.2 h
    omega

theorem forced_tail (r : X ≃ Fin n) (p : ∀ x, Balanced trap r x)
    (z : X) (hz : 15 ≤ (r z).val) : block z = 0 ∧ 3 ≤ b trap r z := by
  let s := univ.filter (fun y : X => block y ≠ 0)
  obtain ⟨x,hx,hm⟩ := exists_max_image s r ⟨0, by decide +kernel⟩
  have last : ∀ y, block y ≠ 0 → r y ≤ r x :=
    fun y hy => hm y (mem_filter.mpr ⟨mem_univ _,hy⟩)
  have := last_outside r p x (mem_filter.mp hx).2 last
  have h : block z = 0 := by
    by_contra hn
    have := last z hn
    omega
  refine ⟨h, sizes.2.1 ▸ ?_⟩
  apply earlier_block r z 1 (by rw [h]; decide)
  intro y hy
  have := last y (by rw [hy]; decide)
  omega

theorem balanced_cost (r : X ≃ Fin n) (p : ∀ x, Balanced trap r x) :
    114 ≤ ∑ x, b trap r x := by
  have hn : n = 53 := by simpa using (Fintype.card_congr r).symm
  subst n
  let price := fun i : Fin 53 => if 15 ≤ i.val then 3 else 0
  calc
    114 = ∑ i, price i := by decide +kernel
    _ = ∑ x, price (r x) := (Equiv.sum_comp r price).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      unfold price
      split
      · exact (forced_tail r p x ‹_›).2
      · exact Nat.zero_le _

theorem trap_missing (r : X ≃ Fin n) : ∑ x, nd trap r x = 227 := by
  rw [missing_invariant trap r natural, show nd trap natural = holes from
    funext fun x => (profile x).2]
  exact profile_totals.2

theorem balance_excludes_total (r : X ≃ Fin n) (p : ∀ x, Balanced trap r x) :
    ¬ TotalCSS trap r := by
  unfold TotalCSS
  have := balanced_cost r p
  rw [trap_missing]
  omega

theorem trap_no_order : ¬ PrefixTriBalancedCSS trap := by
  rintro ⟨n,r,p⟩
  obtain ⟨x,_,h⟩ := exists_max_image univ r (univ_nonempty : (univ : Finset X).Nonempty)
  exact balance_excludes_total r (fun y => (p y).1)
    (total_of_good trap r p x fun y => h y (mem_univ _))

theorem prefixTriBalancedCSS_refuted : ¬ Law.{0} := fun h => trap_no_order (h X trap)

-- Separate the mechanisms. The same order witnesses both requested weakenings.
theorem natural_prefix (x : X) :
    3 * b trap natural x ≤ (natural x).val ∧ CSSAt trap natural x := by
  unfold CSSAt
  rw [show b trap natural = cost from funext fun y => (profile y).1,
      show nd trap natural = holes from funext fun y => (profile y).2]
  revert x
  decide +kernel

theorem trap_prefixCHCCSS : PrefixCHCCSS trap := ⟨53,natural,natural_prefix⟩

theorem trap_global : GlobalTriBalancedCSS trap := by
  refine ⟨53,natural,?_,?_⟩
  · unfold TotalCSS
    rw [trap_missing, show b trap natural = cost from funext fun y => (profile y).1,
      profile_totals.1]
    decide
  · intro x h
    change x.val + 1 = 53 at h
    have hx : x = 52 := by apply Fin.ext; exact Nat.succ.inj h
    subst x
    unfold Balanced
    decide +kernel

theorem trap_vertex : TriBalancedVertex trap := by
  refine ⟨52, ?_⟩
  decide +kernel

theorem trap_chc : CaccettaHaggkvistThree trap := by
  intro _
  refine ⟨52, ?_⟩
  decide +kernel

theorem trap_css : ChudnovskySeymourSullivan trap := by
  obtain ⟨m,r,h,_⟩ := trap_global
  exact ⟨m,r,h⟩

-- B,C,D,A (internal orders unchanged): balance alone is feasible as well.
def rotateRank (x : X) : X :=
  if h : x.val < 44 then ⟨x.val + 8, by omega⟩
  else if x.val < 52 then ⟨x.val - 44, by omega⟩ else x

def unrotateRank (x : X) : X :=
  if h : x.val < 8 then ⟨x.val + 44, by omega⟩
  else if x.val < 52 then ⟨x.val - 8, by omega⟩ else x

def rotateOrder : X ≃ Fin 53 where
  toFun := rotateRank
  invFun := unrotateRank
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

set_option maxHeartbeats 6000000 in
theorem trap_balanced_only : ∀ x, b trap rotateOrder x ≤ f trap rotateOrder x ∧
    b trap rotateOrder x ≤ nd trap rotateOrder x := by decide +kernel

theorem exact_diagnosis :
    TriBalancedVertex trap ∧ GlobalTriBalancedCSS trap ∧ PrefixCHCCSS trap ∧
    (∃ r : X ≃ Fin 53, ∀ x, Balanced trap r x) ∧
    ¬ (∃ r : X ≃ Fin 53, (∀ x, Balanced trap r x) ∧ TotalCSS trap r) := by
  refine ⟨trap_vertex, trap_global, trap_prefixCHCCSS, ⟨rotateOrder, trap_balanced_only⟩, ?_⟩
  rintro ⟨r,p,h⟩
  exact balance_excludes_total r p h

theorem prefixTriBalancedCSS_implies_hereditary_chc3 (G : ThreeFreeDigraph V)
    (h : PrefixTriBalancedCSS G) : PrefixCHCCSS G := by
  obtain ⟨m,r,p⟩ := h
  refine ⟨m,r,fun x => ⟨?_,(p x).2⟩⟩
  obtain ⟨a,d⟩ := (p x).1
  have := step_partition_eq_t G r x
  omega

theorem prefixTriBalancedCSS_implies_css (G : ThreeFreeDigraph V)
    (h : PrefixTriBalancedCSS G) : ChudnovskySeymourSullivan G := by
  obtain ⟨m,r,p⟩ := h
  refine ⟨m,r,?_⟩
  cases isEmpty_or_nonempty V with
  | inl e => simp [TotalCSS]
  | inr ne =>
    obtain ⟨x,_,h⟩ := exists_max_image univ r (univ_nonempty : (univ : Finset V).Nonempty)
    exact total_of_good G r p x fun y => h y (mem_univ _)

theorem prefixCHCCSS_implies_chc3 (G : ThreeFreeDigraph V)
    (h : PrefixCHCCSS G) : CaccettaHaggkvistThree G := by
  intro ne
  obtain ⟨m,r,p⟩ := h
  obtain ⟨x,_,h⟩ := exists_max_image univ r (univ_nonempty : (univ : Finset V).Nonempty)
  have out : outDeg G x = b G r x := by
    unfold outDeg b
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun a => ⟨lt_of_le_of_ne (h y (mem_univ _)) ?_,a⟩, And.right⟩
    intro eq
    rw [r.injective eq, G.irr] at a
    contradiction
  refine ⟨x,?_⟩
  rw [out, Fintype.card_congr r, Fintype.card_fin]
  exact lt_of_le_of_lt (p x).1 (r x).isLt

theorem prefixTriBalancedCSS_implies_chc3 (G : ThreeFreeDigraph V)
    (h : PrefixTriBalancedCSS G) : CaccettaHaggkvistThree G :=
  prefixCHCCSS_implies_chc3 G (prefixTriBalancedCSS_implies_hereditary_chc3 G h)

end NextRiemannChallenge.CampaignXXXIII
