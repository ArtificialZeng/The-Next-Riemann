module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.CampaignXXXIVPhaseTwo
public import Mathlib.Tactic
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.CampaignXXXIV
open CampaignXXXIII Finset
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W] {m n : ℕ}

def Spans (H G : ThreeFreeDigraph V) := ∀ x y, H.arc x y → G.arc x y
def GapPair (G : ThreeFreeDigraph V) (x y : V) :=
  x ≠ y ∧ G.arc x y = false ∧ G.arc y x = false
def TwoPath (G : ThreeFreeDigraph V) (x y : V) :=
  ∃ z, G.arc x z ∧ G.arc z y
def Saturated (G : ThreeFreeDigraph V) :=
  ∀ x y, GapPair G x y → TwoPath G x y ∧ TwoPath G y x
def OneMore (G H : ThreeFreeDigraph V) :=
  ∃ x y, GapPair G x y ∧ ∀ u v, H.arc u v ↔ G.arc u v ∨ u = x ∧ v = y

theorem filterImp {P Q : V → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x → Q x) :
    univ.filter P ⊆ univ.filter Q := fun x e => mem_filter.mpr ⟨mem_univ _,h x (mem_filter.mp e).2⟩

theorem arc_deletion_preserves_valid {H G : ThreeFreeDigraph V} (a : Spans H G)
    (r : V ≃ Fin n) (h : Valid G r) : Valid H r := by
  have b' (x) : b H r x ≤ b G r x := card_le_card (filterImp fun y t =>
    ⟨t.1,a _ _ t.2⟩)
  have d (x) : nd G r x ≤ nd H r x := card_le_card (filterImp fun y t =>
    ⟨t.1,Bool.eq_false_iff.mpr (fun e => Bool.eq_false_iff.mp t.2.1 (a _ _ e)),
      Bool.eq_false_iff.mpr (fun e => Bool.eq_false_iff.mp t.2.2 (a _ _ e))⟩)
  exact fun x => ⟨(Nat.mul_le_mul_left 3 (b' x)).trans (h x).1,
    (Nat.mul_le_mul_left 2 (sum_le_sum (fun i _ => b' i))).trans
      ((h x).2.trans (sum_le_sum fun i _ => d i))⟩

omit [Fintype V] in
theorem add_arc (G : ThreeFreeDigraph V) (x y : V) (p : GapPair G x y)
    (q : ¬ TwoPath G y x) : ∃ H, OneMore G H := by
  classical
  let f := fun u v => G.arc u v || decide (u = x ∧ v = y)
  have iff' (u v) : f u v ↔ G.arc u v ∨ u = x ∧ v = y := by simp [f]
  obtain ⟨ne,xy,yx⟩ := p
  refine ⟨⟨f,?_,?_,?_⟩,x,y,⟨ne,xy,yx⟩,iff'⟩
  · intro u; apply Bool.eq_false_iff.mpr
    rw [ne_eq,iff',G.irr]; grind
  · intro a b'
    rw [iff',Bool.eq_false_iff,ne_eq,iff']
    have := G.asym a b'
    grind
  · intro a b' c
    rw [iff',iff',Bool.eq_false_iff,ne_eq,iff']
    have f1 := G.free a b' c
    have f2 (z) : G.arc y z → ¬ G.arc z x := fun l r => q ⟨z,l,r⟩
    have := f2 a
    have := f2 b'
    have := f2 c
    grind

omit [Fintype V] in
theorem saturated_missing_two_paths (G : ThreeFreeDigraph V) :
    Saturated G ↔ ¬ ∃ H, OneMore G H := by
  constructor
  · rintro h ⟨H,x,y,p,a⟩
    obtain ⟨z,l,r⟩ := (h x y p).2
    exact Bool.eq_false_iff.mp (H.free x y z ((a x y).2 (.inr ⟨rfl,rfl⟩))
      ((a y z).2 (.inl l))) ((a z x).2 (.inl r))
  · intro h x y p
    exact ⟨by_contra fun q => h (add_arc G y x ⟨p.1.symm,p.2.2,p.2.1⟩ q),
      by_contra fun q => h (add_arc G x y p q)⟩

theorem saturated_extension_exists (G : ThreeFreeDigraph V) :
    ∃ H, Spans G H ∧ Saturated H := by
  classical
  by_cases h : Saturated G
  · exact ⟨G,fun _ _ => id,h⟩
  rw [saturated_missing_two_paths,not_not] at h
  obtain ⟨J,x,y,p,a⟩ := h
  have sub : Spans G J := fun u v t => (a u v).2 (.inl t)
  have inc : arcs G < arcs J := by
    apply sum_lt_sum
    · intro i _
      exact card_le_card (filterImp (sub i))
    · refine ⟨x,mem_univ _,card_lt_card ⟨filterImp (sub x),?_⟩⟩
      intro l
      exact Bool.eq_false_iff.mp p.2.1 (mem_filter.mp
        (l (mem_filter.mpr ⟨mem_univ y,(a x y).2 (.inr ⟨rfl,rfl⟩)⟩))).2
  have cap : arcs J ≤ Fintype.card V * Fintype.card V := by
    simpa [arcs] using sum_le_sum (s := univ) (fun i _ =>
      (show outDeg J i ≤ Fintype.card V from card_le_univ _))
  obtain ⟨H,b',c⟩ := saturated_extension_exists J
  exact ⟨H,fun u v t => b' u v (sub u v t),c⟩
termination_by Fintype.card V * Fintype.card V - arcs G
decreasing_by omega

theorem prefixCHCCSS_iff_saturated_reduced : PrefixCHCCSSLaw.{u} ↔
    ∀ (X : Type u) [Fintype X] [DecidableEq X] (G : ThreeFreeDigraph X),
      Saturated G → Strong G → 4 ≤ Fintype.card X →
      (∀ v, nonDeg G v < 2*outDeg G v) → Fintype.card X ^ 2 ≤ 4*arcs G → PrefixCHCCSS G := by
  refine ⟨fun h X _ _ G _ _ _ _ _ => h X G,?_⟩
  intro h
  apply min_counterexample_reduced_iff.mpr
  intro X _ _ G strong sz d
  obtain ⟨H,a,sat⟩ := saturated_extension_exists G
  have deg (x) : nonDeg H x < 2*outDeg H x := by
    have m' : outDeg G x ≤ outDeg H x := card_le_card (filterImp (a x))
    have l : inDeg G x ≤ inDeg H x := card_le_card (filterImp fun _ => a _ _)
    have := degree_split G x
    have := degree_split H x
    specialize d x
    omega
  have st : Strong H := fun x y => Relation.ReflTransGen.mono (fun i j => a i j) x y (strong x y)
  obtain ⟨_,r,p⟩ := h X H sat st sz deg (density_of_filter H deg).1
  exact ⟨_,r,arc_deletion_preserves_valid a r p⟩

section Powers
variable {k : ℕ}
abbrev Wheel (k : ℕ) := Fin (3*k+1)
def jump (x y : Wheel k) := (x.val < y.val ∧ y.val ≤ x.val+k) ∨ y.val+2*k < x.val
instance (x y : Wheel k) : Decidable (jump x y) := by unfold jump; infer_instance

theorem jump_mod (x y : Wheel k) :
    jump x y ↔ 1 ≤ (y-x).val ∧ (y-x).val ≤ k := by
  unfold jump
  rw [Fin.val_sub]
  by_cases h : x.val ≤ y.val
  · rw [show 3*k+1-x.val+y.val = (y.val-x.val)+(3*k+1) by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

def circulantPower (k : ℕ) (_hk : 1 ≤ k) : ThreeFreeDigraph (Wheel k) where
  arc x y := decide (jump x y)
  irr := by intro x; simp [jump]
  asym := by intro x y; simp only [decide_eq_true_eq,decide_eq_false_iff_not,jump]; omega
  free := by intro x y z; simp only [decide_eq_true_eq,decide_eq_false_iff_not,jump]; omega

theorem mid_jump (hk : 1 ≤ k) (x y : Wheel k)
    (a : k < (y-x).val) (b' : (y-x).val ≤ 2*k) :
    TwoPath (circulantPower k hk) x y := by
  let d : Wheel k := ⟨k,by omega⟩
  refine ⟨x+d,?_,?_⟩ <;> simp only [circulantPower,decide_eq_true_eq,jump_mod]
  · rw [add_sub_cancel_left]; exact ⟨hk,le_rfl⟩
  · rw [← sub_sub,Fin.val_sub]
    have eq : 3*k+1-d.val+(y-x).val = ((y-x).val-k)+(3*k+1) := by dsimp [d]; omega
    rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega

theorem hole_distance (hk : 1 ≤ k) (x y : Wheel k) (a : GapPair (circulantPower k hk) x y) :
    k < (y-x).val ∧ (y-x).val ≤ 2*k := by
  simp only [GapPair,circulantPower,decide_eq_false_iff_not,jump] at a
  have ne : x.val ≠ y.val := fun e => a.1 (Fin.ext e)
  rw [Fin.val_sub]
  by_cases h : x.val ≤ y.val
  · rw [show 3*k+1-x.val+y.val = (y.val-x.val)+(3*k+1) by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem power_sat (hk : 1 ≤ k) : Saturated (circulantPower k hk) := by
  intro x y p
  have a := hole_distance hk x y p
  have b' := hole_distance hk y x ⟨p.1.symm,p.2.2,p.2.1⟩
  exact ⟨mid_jump hk x y a.1 a.2,mid_jump hk y x b'.1 b'.2⟩

theorem power_strong (hk : 1 ≤ k) : Strong (circulantPower k hk) := by
  intro x y
  suffices aux : ∀ (i : ℕ) (p : i < 3*k+1), Reach (circulantPower k hk) x (x + (⟨i,p⟩ : Wheel k)) by
    have h := aux (y-x).val (y-x).isLt
    rw [Fin.eta,add_sub_cancel] at h
    exact h
  intro i
  induction i with
  | zero => intro p; change Reach _ x (x + 0); rw [add_zero]; exact .refl
  | succ i ih =>
    intro p
    refine .tail (ih (by omega)) ?_
    simp only [circulantPower,decide_eq_true_eq,jump_mod,add_sub_add_left_eq_sub]
    rw [Fin.val_sub]
    rw [show 3*k+1-i+(i+1) = 1+(3*k+1) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    exact ⟨le_rfl,hk⟩

theorem power_degrees (hk : 1 ≤ k) (x : Wheel k) :
    outDeg (circulantPower k hk) x = k ∧ inDeg (circulantPower k hk) x = k ∧
    nonDeg (circulantPower k hk) x = k := by
  have count (e : Wheel k ≃ Wheel k) :
      #{y | 1 ≤ (e y).val ∧ (e y).val ≤ k} = k := by
    let z : Wheel k := ⟨k,by omega⟩
    refine Eq.trans (b := #(Ioc (0 : Wheel k) z)) ?_ (by simp [Fin.card_Ioc,z])
    apply card_bij' (fun y _ => e y) (fun y _ => e.symm y)
    · simp only [mem_filter,mem_univ,true_and,mem_Ioc,Fin.lt_def,Fin.le_def,z,Fin.val_zero]; intros; constructor <;> omega
    · simp only [mem_filter,mem_univ,true_and,mem_Ioc,Fin.lt_def,Fin.le_def,z,Equiv.apply_symm_apply,Fin.val_zero]; intros; constructor <;> omega
    · simp
    · simp
  have o : outDeg (circulantPower k hk) x = k := by
    simp only [outDeg,circulantPower,decide_eq_true_eq,jump_mod]
    exact count (Equiv.subRight x)
  have i : inDeg (circulantPower k hk) x = k := by
    simp only [inDeg,circulantPower,decide_eq_true_eq,jump_mod]
    exact count (Equiv.subLeft x)
  have := degree_split (circulantPower k hk) x
  rw [Fintype.card_fin] at this
  exact ⟨o,i,by omega⟩

theorem power_b (hk : 1 ≤ k) (x : Wheel k) :
    b (circulantPower k hk) (idRank _) x = x.val - 2*k := by
  let z : Wheel k := ⟨x.val-2*k,by omega⟩
  unfold b
  refine Eq.trans (b := #(Iio z)) ?_ ?_
  · congr 1
    ext y
    simp only [mem_filter,mem_univ,true_and,idRank,Equiv.refl_apply,circulantPower,
      decide_eq_true_eq,jump,mem_Iio,Fin.lt_def,z]
    omega
  · exact Fin.card_Iio z

theorem power_nd (hk : 1 ≤ k) (x : Wheel k) (hx : 2*k ≤ x.val) :
    nd (circulantPower k hk) (idRank _) x = k := by
  let a : Wheel k := ⟨x.val-2*k,by omega⟩
  let c : Wheel k := ⟨x.val-k,by omega⟩
  unfold nd
  refine Eq.trans (b := #(Ico a c)) ?_ ?_
  · congr 1; ext y
    simp only [mem_filter,mem_univ,true_and,idRank,Equiv.refl_apply,circulantPower,
      decide_eq_false_iff_not,jump,mem_Ico,Fin.le_def,Fin.lt_def,a,c]
    omega
  · rw [Fin.card_Ico]; dsimp [a,c]; omega

theorem ramp (N a : ℕ) :
    2 * (∑ i ∈ range N, (i-a)) = (N-a)*(N-a-1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    by_cases h : n ≤ a
    · have : n+1-a-1 = 0 := by omega
      rw [this,mul_zero,Nat.sub_eq_zero_of_le h]; simp
    · rw [show n+1-a=n-a+1 by omega,Nat.add_sub_cancel]
      have : n-a-1+1=n-a := by omega
      nlinarith

theorem power_valid (hk : 1 ≤ k) : Valid (circulantPower k hk) (idRank _) := by
  intro x
  constructor
  · rw [power_b]; change _ ≤ x.val; omega
  unfold CSSAt
  simp only [power_b]
  change 2 * (∑ y : Wheel k with y ≤ x, (y.val-2*k)) ≤ ∑ y : Wheel k with y ≤ x, nd (circulantPower k hk) (idRank _) y
  let a : Wheel k := ⟨2*k,by omega⟩
  have l : (∑ y : Wheel k with y ≤ x, (y.val-2*k)) =
      ∑ i ∈ range (x.val+1), (i-2*k) := by
    apply sum_bij (fun y _ => y.val)
    · intro y hy; exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hy).2)
    · exact fun _ _ _ _ => Fin.ext
    · intro i hi
      simp only [mem_range] at hi
      exact ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ hi⟩,rfl⟩
    · intros; rfl
  rw [l,ramp]
  apply le_trans _ (sum_le_sum_of_subset (s := Icc a x) (by
    intro y hy; exact mem_filter.mpr ⟨mem_univ _,(mem_Icc.mp hy).2⟩))
  rw [sum_congr rfl (fun y hy => power_nd hk y (mem_Icc.mp hy).1),
    sum_const,smul_eq_mul,Fin.card_Icc]
  dsimp [a]
  exact Nat.mul_le_mul_left _ (by omega)

theorem power_counts (hk : 1 ≤ k) :
    (∑ x, b (circulantPower k hk) (idRank _) x) = k*(k+1)/2 ∧
    gamma (circulantPower k hk) = k*(3*k+1)/2 := by
  constructor
  · simp only [power_b]
    rw [Fin.sum_univ_eq_sum_range (fun i => i-2*k)]
    have h := ramp (3*k+1) (2*k)
    rw [show 3*k+1-2*k=k+1 by omega,Nat.add_sub_cancel,mul_comm (k+1)] at h
    omega
  · have h := twice_gamma (circulantPower k hk)
    rw [sum_congr rfl (fun x _ => (power_degrees hk x).2.2),sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm (3*k+1) k] at h
    omega
end Powers

section Cells
variable {k : ℕ} {X : Fin k → Type u} [∀ i, Fintype (X i)]

def succArc (i j : Fin k) := i.val+1 = j.val ∨ (i.val+1=k ∧ j.val=0)
instance (i j : Fin k) : Decidable (succArc i j) := by unfold succArc; infer_instance

def cycleArc (H : ∀ i, ThreeFreeDigraph (X i)) (x y : Sigma X) :=
  if e : y.1 = x.1 then (H x.1).arc x.2 (e ▸ y.2) else decide (succArc x.1 y.1)

def cycleSubst (hk : 5 ≤ k) (H : ∀ i, ThreeFreeDigraph (X i)) :
    ThreeFreeDigraph (Sigma X) where
  arc := cycleArc H
  irr := by rintro ⟨i,x⟩; simp [cycleArc,(H i).irr]
  asym := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    by_cases e : j = i
    · subst j; simpa [cycleArc] using (H i).asym x y
    · simp [cycleArc,e,Ne.symm e,succArc]; omega
  free := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨l,z⟩
    by_cases e : j = i
    · subst j
      by_cases f' : l = i
      · subst l; simpa [cycleArc] using (H i).free x y z
      · simp [cycleArc,f',Ne.symm f',succArc]; omega
    by_cases a : l = j
    · subst l; simp [cycleArc,e,Ne.symm e,succArc]; omega
    by_cases c : l = i
    · subst l; simp [cycleArc,e,Ne.symm e,succArc]; omega
    simp [cycleArc,e,a,Ne.symm c,succArc]; omega

theorem rank_exists {L : Type v} [LinearOrder L] (w : V → L) (inj : Function.Injective w) :
    ∃ r : V ≃ Fin (Fintype.card V), ∀ x y, r x < r y ↔ w x < w y := by
  let s := univ.image w
  let e : V ≃ ↥s := Equiv.ofBijective (fun x => ⟨w x,mem_image_of_mem _ (mem_univ _)⟩)
    ⟨fun _ _ h => inj (congrArg Subtype.val h),by
      rintro ⟨z,h⟩
      obtain ⟨x,_,hx⟩ := mem_image.mp h
      exact ⟨x,Subtype.ext hx⟩⟩
  let f' := s.orderIsoOfFin (show s.card = Fintype.card V by simp [s,card_image_of_injective _ inj])
  exact ⟨e.trans f'.symm.toEquiv,fun x y => f'.symm.lt_iff_lt⟩

theorem cell_rank (d : Equiv.Perm (Fin k)) {m' : Fin k → ℕ} (s : ∀ i, X i ≃ Fin (m' i)) :
    ∃ r : Sigma X ≃ Fin (Fintype.card (Sigma X)), ∀ i j (x : X i) (y : X j),
      r ⟨i,x⟩ < r ⟨j,y⟩ ↔ d i < d j ∨ d i = d j ∧ (s i x).val < (s j y).val := by
  let w := fun x : Sigma X => toLex (d x.1,(s x.1 x.2).val)
  have hi : Function.Injective w := by
    rintro ⟨i,x⟩ ⟨j,y⟩ e
    have eq := (toLex.injective e)
    have a : i = j := d.injective (congrArg Prod.fst eq)
    subst j
    have b' : x = y := (s i).injective (Fin.ext (congrArg Prod.snd eq))
    subst y; rfl
  obtain ⟨r,a⟩ := rank_exists w hi
  exact ⟨r,fun i j x y => (a _ _).trans Prod.Lex.toLex_lt_toLex⟩

def external (d : Equiv.Perm (Fin k)) (sizes : Fin k → ℕ) (p : Fin k → Prop)
    [DecidablePred p] (i : Fin k) :=
  ∑ j, if d j < d i ∧ p j then sizes j else 0

theorem cell_count (d : Equiv.Perm (Fin k)) {m' : Fin k → ℕ}
    (s : ∀ i, X i ≃ Fin (m' i)) (r : Sigma X ≃ Fin n)
    (rank : ∀ i j (x : X i) (y : X j), r ⟨i,x⟩ < r ⟨j,y⟩ ↔
      d i < d j ∨ d i = d j ∧ (s i x).val < (s j y).val)
    (i : Fin k) (x : X i) (P : Sigma X → Prop) (Q : X i → Prop) (p : Fin k → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred p]
    (self : ∀ y, P ⟨i,y⟩ ↔ Q y) (diff : ∀ j, j ≠ i → ∀ y, P ⟨j,y⟩ ↔ p j) :
    #{y | r y < r ⟨i,x⟩ ∧ P y} = #{y | s i y < s i x ∧ Q y} +
      external d (fun j => Fintype.card (X j)) p i := by
  rw [card_filter,Fintype.sum_sigma,← add_sum_erase _ _ (mem_univ i),
    external,← add_sum_erase _ _ (mem_univ i)]
  simp only [lt_self_iff_false,false_and,ite_false,zero_add]
  congr 1
  · simp [rank,self,card_filter,-sum_boole]
  · apply sum_congr rfl
    intro j hj
    have h := (mem_erase.mp hj).1
    simp only [rank,d.injective.ne h,false_and,or_false,diff j h,sum_const,card_univ,smul_eq_mul]
    split <;> simp

theorem two_external (d : Equiv.Perm (Fin k)) (sizes : Fin k → ℕ)
    (p : Fin k → Prop) [DecidablePred p] (i j l : Fin k) (ne : j ≠ l)
    (aj : d j < d i ∧ p j) (al : d l < d i ∧ p l) :
    sizes j + sizes l ≤ external d sizes p i := by
  let f' := fun a => if d a < d i ∧ p a then sizes a else 0
  have h := sum_le_sum_of_subset (f := f') (subset_univ ({j,l} : Finset _))
  rw [sum_pair ne] at h
  change _ ≤ ∑ a, f' a
  simpa only [f',ite_eq_left aj,ite_eq_left al] using h

theorem outer_cycle (hk : 5 ≤ k) (sizes : Fin k → ℕ) :
    ∃ d : Equiv.Perm (Fin k), ∀ i,
      let B := external d sizes (succArc i) i
      3*B ≤ external d sizes (fun _ => True) i ∧
      2*B ≤ external d sizes (fun j => ¬succArc i j ∧ ¬succArc j i) i := by
  obtain ⟨z,_,hz⟩ := exists_min_image univ sizes
    (show (univ : Finset (Fin k)).Nonempty from ⟨⟨0,by omega⟩,mem_univ _⟩)
  let : NeZero k := ⟨by omega⟩
  let d := Equiv.subRight z
  have dx (x : Fin k) : (d x).val = if z.val ≤ x.val then x.val-z.val else k-z.val+x.val := by
    change (x-z).val = _
    rw [Fin.val_sub]
    split
    · rw [show k-z.val+x.val=x.val-z.val+k by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have cyc (a b' : Fin k) (e : succArc a b') : succArc (d a) (d b') := by
    unfold succArc at *
    rw [dx,dx]; split_ifs <;> omega
  have dz : (d z).val = 0 := by simp [dx]
  refine ⟨d,fun i => ?_⟩
  dsimp only
  by_cases last : (d i).val+1 = k
  · let j := d.symm ⟨1,by omega⟩
    let l := d.symm ⟨2,by omega⟩
    have dj : (d j).val = 1 := by simp [j]
    have dl : (d l).val = 2 := by simp [l]
    have ne : j ≠ l := by intro e; rw [e] at dj; omega
    have mid (x) (a : 1 ≤ (d x).val) (b' : (d x).val ≤ 2) :
        d x < d i ∧ ¬succArc i x ∧ ¬succArc x i := by
      refine ⟨by omega,fun h => ?_,fun h => ?_⟩
      · have := cyc _ _ h; unfold succArc at this; omega
      · have := cyc _ _ h; unfold succArc at this; omega
    have m' := two_external d sizes (fun x => ¬succArc i x ∧ ¬succArc x i) i j l ne
      (mid _ (by omega) (by omega)) (mid _ (by omega) (by omega))
    have lb : sizes z + (sizes j + sizes l) ≤ external d sizes (fun _ => True) i := by
      let f' := fun x => if d x < d i ∧ True then sizes x else 0
      have aux := sum_le_sum_of_subset (f := f') (subset_univ ({z,j,l} : Finset _))
      have za : z ≠ j := fun h => by rw [h] at dz; omega
      have zb : z ≠ l := fun h => by rw [h] at dz; omega
      have p : d z < d i := by omega
      have q : d j < d i := by omega
      have u : d l < d i := by omega
      simpa [f',za,zb,ne,p,q,u,external] using aux
    have ub : external d sizes (succArc i) i ≤ sizes z := by
      unfold external
      rw [sum_eq_single z]
      · split <;> omega
      · intro x _ h
        split
        · rename_i a
          have e := cyc _ _ a.2
          unfold succArc at e
          have := d.injective.ne h
          omega
        · rfl
      · simp
    have := hz j (mem_univ _)
    have := hz l (mem_univ _)
    omega
  · have e : external d sizes (succArc i) i = 0 := by
      apply sum_eq_zero
      intro x _
      split
      · rename_i a
        have e := cyc _ _ a.2
        unfold succArc at e; omega
      · rfl
    simp [e]

theorem rank_card (r : V ≃ Fin m) (x : V) : #{y | r y < r x} = (r x).val := by
  rw [← Fin.card_Iio (r x)]
  exact card_bij' (fun y _ => r y) (fun i _ => r.symm i)
    (by simp) (by simp) (by simp) (by simp)

theorem paid_cut (r : V ≃ Fin m) {p q : V → ℕ} (h : Paid r p q)
    (T : Finset V) (ht : ∀ x ∈ T, ∀ y, r y ≤ r x → y ∈ T) :
    2*(∑ x ∈ T,p x) ≤ ∑ x ∈ T,q x := by
  rcases T.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨x,hx,u⟩ := exists_max_image T r ne
  have eq : T = univ.filter (fun y => r y ≤ r x) := by
    ext y; simp only [mem_filter,mem_univ,true_and]; exact ⟨u y,ht x hx y⟩
  rw [eq]; exact h x

set_option maxHeartbeats 1000000 in
theorem unequal_cycle_closure_ge5 (hk : 5 ≤ k) (H : ∀ i, ThreeFreeDigraph (X i))
    (p : ∀ i, PrefixCHCCSS (H i)) : PrefixCHCCSS (cycleSubst hk H) := by
  choose m' s hs using p
  let G := cycleSubst hk H
  let sizes := fun i => Fintype.card (X i)
  obtain ⟨d,bud⟩ := outer_cycle hk sizes
  obtain ⟨r,rank⟩ := cell_rank d s
  let B := fun i => external d sizes (succArc i) i
  let N := fun i => external d sizes (fun j => ¬succArc i j ∧ ¬succArc j i) i
  have cb (i) (x : X i) : b G r ⟨i,x⟩ = b (H i) (s i) x + B i := by
    apply cell_count d s r rank i x (fun y => G.arc ⟨i,x⟩ y) (fun y => (H i).arc x y) (succArc i)
    · simp [G,cycleSubst,cycleArc]
    · intro j ne; simp [G,cycleSubst,cycleArc,ne]
  have cn (i) (x : X i) : nd G r ⟨i,x⟩ = nd (H i) (s i) x + N i := by
    apply cell_count d s r rank i x (fun y => G.arc ⟨i,x⟩ y = false ∧ G.arc y ⟨i,x⟩ = false)
      (fun y => (H i).arc x y = false ∧ (H i).arc y x = false)
      (fun j => ¬succArc i j ∧ ¬succArc j i)
    · simp [G,cycleSubst,cycleArc]
    · intro j ne; simp [G,cycleSubst,cycleArc,ne,Ne.symm ne]
  refine ⟨_,r,?_⟩
  rintro ⟨i,x⟩
  constructor
  · have eq := cell_count d s r rank i x (fun _ => True) (fun _ => True)
      (fun _ => True) (by simp) (by simp)
    simp only [and_true,rank_card] at eq
    rw [cb,eq,mul_add]
    exact add_le_add (hs i x).1 (bud i).1
  unfold CSSAt
  rw [sum_filter,sum_filter,Fintype.sum_sigma,Fintype.sum_sigma,mul_sum]
  apply sum_le_sum
  intro j _
  let T := univ.filter (fun y : X j => r ⟨j,y⟩ ≤ r ⟨i,x⟩)
  have down : ∀ y ∈ T, ∀ z, s j z ≤ s j y → z ∈ T := by
    intro y hy z e
    apply mem_filter.mpr
    refine ⟨mem_univ _,le_trans ?_ (mem_filter.mp hy).2⟩
    apply le_of_not_gt
    simp only [rank,lt_self_iff_false,true_and,false_or]
    exact not_lt.mpr e
  have base := paid_cut (s j) (p := b (H j) (s j)) (q := nd (H j) (s j))
    (fun y => (hs j y).2) T down
  rw [← sum_filter,← sum_filter]
  change 2*(∑ y ∈ T,b G r ⟨j,y⟩) ≤ ∑ y ∈ T, nd G r ⟨j,y⟩
  simp only [cb,cn,sum_add_distrib,mul_add]
  exact add_le_add base (by rw [mul_sum]; exact sum_le_sum fun _ _ => (bud j).2)
end Cells

-- Costs of reverse deletion traces for four independent cells.
inductive Peel (step : Prop) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | nil : Peel step 0 0 0 0 0
  | a {x y z w s} : Peel step x y z w s → (step → 3*y ≤ x+y+z+w) →
      Peel step (x+1) y z w (s+y)
  | b {x y z w s} : Peel step x y z w s → (step → 3*z ≤ x+y+z+w) →
      Peel step x (y+1) z w (s+z)
  | c {x y z w s} : Peel step x y z w s → (step → 3*w ≤ x+y+z+w) →
      Peel step x y (z+1) w (s+w)
  | d {x y z w s} : Peel step x y z w s → (step → 3*x ≤ x+y+z+w) →
      Peel step x y z (w+1) (s+x)

theorem peel_free {x y z w s : ℕ} {p : Prop} (e : Peel p x y z w s) :
    min x z * min y w ≤ s := by
  induction e with
  | nil => simp
  | @a x y z w s _ _ ih =>
    have := Nat.mul_le_mul_right (min y w) (show min (x+1) z ≤ min x z + 1 by omega)
    rw [add_mul,one_mul] at this; omega
  | @b x y z w s _ _ ih =>
    have := Nat.mul_le_mul_left (min x z) (show min (y+1) w ≤ min y w + 1 by omega)
    rw [mul_add,mul_one] at this; omega
  | @c x y z w s _ _ ih =>
    have := Nat.mul_le_mul_right (min y w) (show min x (z+1) ≤ min x z + 1 by omega)
    rw [add_mul,one_mul] at this; omega
  | @d x y z w s _ _ ih =>
    have := Nat.mul_le_mul_left (min x z) (show min y (w+1) ≤ min y w + 1 by omega)
    rw [mul_add,mul_one] at this; omega

-- A,B,D are the numbers removed before the first C deletion.
theorem peel_bound (t : ℕ) {x y z w s : ℕ} (e : Peel True x y z w s)
    (A B D : ℕ) (ax : x+A=t) (by' : y+B=4*t) (cz : z=2*t) (dw : w+D=5*t)
    (inv : A ≤ 2*B) :
    4*t^2+t*((t+1)/2) ≤ s+2*t*B+A*y+D*x := by
  induction e generalizing A B D with
  | nil => have : t=0 := by omega
           simp [this]
  | @a x y z w s _ ok ih =>
    have h := ok trivial
    have p := ih (A+1) B D (by omega) by' cz dw (by omega)
    nlinarith
  | @b x y z w s _ _ ih =>
    have p := ih A (B+1) D ax (by omega) cz dw (by omega)
    nlinarith [congrArg (fun i => i*B) cz]
  | @d x y z w s _ _ ih =>
    have p := ih A B (D+1) ax by' cz (by omega) (by omega)
    nlinarith
  | @c x y z w s prev ok _ =>
    have bound := peel_free (Peel.c prev ok)
    rw [min_eq_left (show x ≤ z+1 by omega)] at bound
    have := ok trivial
    have h1 := Nat.mul_le_mul_left t (show (t+1)/2 ≤ x+B by omega)
    have h2 := congrArg (fun i => i*t) by'
    have h3 := congrArg (fun i => i*y) ax
    have h4 := congrArg (fun i => i*x) by'
    have h5 := congrArg (fun i => i*x) dw
    rcases le_total y w with a|a
    · rw [min_eq_left a] at bound
      nlinarith [Nat.mul_le_mul_right x (show t ≤ D by omega)]
    · rw [min_eq_right a] at bound
      nlinarith

section Gap
def mass (c : V → Fin 4) (S : Finset V) (i : Fin 4) := #(S.filter (fun x => c x = i))

def cycleCells (c : V → Fin 4) : ThreeFreeDigraph V where
  arc x y := nextBlock (c x) (c y)
  irr _ := Bool.eq_false_iff.mpr (block_rules _ 0 0).2.2
  asym _ _ e := Bool.eq_false_iff.mpr ((block_rules _ _ 0).1 e)
  free _ _ _ e f' := Bool.eq_false_iff.mpr ((block_rules _ _ _).2.1 e f')

omit [Fintype V] in
theorem mass_size (c : V → Fin 4) (S : Finset V) :
    S.card = mass c S 0 + mass c S 1 + mass c S 2 + mass c S 3 := by
  rw [show S.card = ∑ _ ∈ S, (1:ℕ) by simp]
  simp only [mass,card_filter,← sum_add_distrib]
  apply sum_congr rfl; intro x _
  generalize c x = i; fin_cases i <;> decide

omit [Fintype V] in
theorem mass_insert [DecidableEq V] (c : V → Fin 4) (S : Finset V) (x) (e : x ∉ S) (i) :
    mass c (insert x S) i = mass c S i + if c x = i then 1 else 0 := by
  simp only [mass,card_filter,sum_insert e]; omega

theorem trace_order (c : V → Fin 4) (r : V ≃ Fin m) (step : Prop)
    (hs : step → Steps (cycleCells c) r) (S : Finset V)
    (down : ∀ x ∈ S, ∀ y, r y < r x → y ∈ S) :
    Peel step (mass c S 0) (mass c S 1) (mass c S 2) (mass c S 3)
      (∑ x ∈ S, b (cycleCells c) r x) := by
  classical
  induction S using Finset.strongInductionOn
  · rename_i S ih
    rcases S.eq_empty_or_nonempty with e|ne
    · simpa [e,mass] using (Peel.nil (step := step))
    obtain ⟨x,hx,mx⟩ := exists_max_image S r ne
    let T := S.erase x
    have eq : univ.filter (fun y => r y < r x) = T := by
      ext y
      simp only [T,mem_filter,mem_univ,true_and,mem_erase]
      exact ⟨fun a => ⟨fun e => a.ne (congrArg r e),down x hx y a⟩,
        fun a => lt_of_le_of_ne (mx y a.2) (r.injective.ne a.1)⟩
    have prev := ih T (erase_ssubset hx) (by
      intro y hy z l
      rw [← eq] at hy ⊢
      exact mem_filter.mpr ⟨mem_univ _,l.trans (mem_filter.mp hy).2⟩)
    have load : b (cycleCells c) r x = mass c T ⟨(c x + 1).val,(c x + 1).isLt⟩ := by
      rw [← eq,b,mass,filter_filter]
      congr 1
      ext y
      rw [mem_filter,mem_filter]
      have rule : ∀ i j : Fin 4, nextBlock i j = true ↔ j = i+1 := by decide
      simp only [cycleCells,rule]
    have ok (a : step) := hs a x
    have size := mass_size c T
    rw [← show T.card = (r x).val by rw [← eq,rank_card]] at ok
    rw [size,load] at ok
    have ins : insert x T = S := insert_erase hx
    have e : x ∉ T := notMem_erase _ _
    rw [← ins,sum_insert e,add_comm _ (∑ _ ∈ T, _),load]
    simp only [mass_insert c T x e]
    generalize c x = i at ok ⊢
    fin_cases i
    · exact .a prev ok
    · exact .b prev ok
    · exact .c prev ok
    · exact .d prev ok

abbrev Population (t : ℕ) := Fin (12*t)
def label (t : ℕ) (x : Population t) : Fin 4 :=
  if x.val < 4*t then 1 else if x.val < 6*t then 2 else if x.val < 11*t then 3 else 0
def gapFamily (t : ℕ) := cycleCells (label t)

theorem interval_mass (N a b' : ℕ) (h : b' ≤ N) :
    #{x : Fin N | a ≤ x.val ∧ x.val < b'} = b'-a := by
  rw [← Nat.card_Ico a b']
  apply card_bij (fun x _ => x.val)
  · simp
  · exact fun _ _ _ _ => Fin.ext
  · intro i hi
    rw [mem_Ico] at hi
    exact ⟨⟨i,by omega⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem gap_sizes (t : ℕ) :
    mass (label t) univ 0 = t ∧ mass (label t) univ 1 = 4*t ∧
    mass (label t) univ 2 = 2*t ∧ mass (label t) univ 3 = 5*t := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals unfold mass
  · apply Eq.trans _ ((interval_mass (12*t) (11*t) (12*t) le_rfl).trans (by omega))
    congr 1; ext x; rw [mem_filter,mem_filter]; unfold label; split_ifs <;> simp <;> omega
  · apply Eq.trans _ ((interval_mass (12*t) 0 (4*t) (by omega)).trans (by omega))
    congr 1; ext x; rw [mem_filter,mem_filter]; unfold label; split_ifs <;> simp <;> omega
  · apply Eq.trans _ ((interval_mass (12*t) (4*t) (6*t) (by omega)).trans (by omega))
    congr 1; ext x; rw [mem_filter,mem_filter]; unfold label; split_ifs <;> simp <;> omega
  · apply Eq.trans _ ((interval_mass (12*t) (6*t) (11*t) (by omega)).trans (by omega))
    congr 1; ext x; rw [mem_filter,mem_filter]; unfold label; split_ifs <;> simp <;> omega

variable {t q : ℕ}
def late (t q i : ℕ) := 4*t-q ≤ i ∧ i < 4*t
instance (t q i : ℕ) : Decidable (late t q i) := by unfold late; infer_instance

def pos (t q i : ℕ) := if i < 4*t-q then i else if i < 4*t then i+8*t else i-q

noncomputable def gapRank (t q : ℕ) (hq : q ≤ t) : Population t ≃ Fin (12*t) :=
  Equiv.ofBijective (fun x => ⟨pos t q x.val,by unfold pos; split_ifs <;> omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y h
      have e : pos t q x.val = pos t q y.val := congrArg Fin.val h
      apply Fin.ext
      unfold pos at e
      split_ifs at e <;> omega,rfl⟩)

theorem gap_pair (hq : q ≤ t) (x y : Population t) :
    (gapRank t q hq y < gapRank t q hq x ∧ (gapFamily t).arc x y) ↔
    (11*t ≤ x.val ∧ y.val < 4*t-q) ∨ (late t q x.val ∧ 4*t ≤ y.val ∧ y.val < 6*t) := by
  change (pos t q y.val < pos t q x.val ∧ nextBlock (label t x) (label t y)) ↔ _
  unfold late pos label
  split_ifs <;> first | omega | (simp [nextBlock]; omega)

theorem gap_b (hq : q ≤ t) (x : Population t) :
    b (gapFamily t) (gapRank t q hq) x =
    (if 11*t ≤ x.val then 4*t-q else 0) + if late t q x.val then 2*t else 0 := by
  unfold b
  by_cases e : 11*t ≤ x.val
  · have l : ¬late t q x.val := by unfold late; omega
    rw [ite_eq_left e,ite_eq_right l,add_zero]
    apply Eq.trans _ ((interval_mass (12*t) 0 (4*t-q) (by omega)).trans (by omega))
    congr 1; ext y; simp only [mem_filter,gap_pair,e,l]; simp
  by_cases l : late t q x.val
  · rw [ite_eq_right e,zero_add,ite_eq_left l]
    apply Eq.trans _ ((interval_mass (12*t) (4*t) (6*t) (by omega)).trans (by omega))
    congr 1; ext y; simp only [mem_filter,gap_pair,e,l]; simp
  · have a : ∀ y, ¬ (gapRank t q hq y < gapRank t q hq x ∧ (gapFamily t).arc x y) := by
      intro y; rw [gap_pair]; simp [e,l]
    simp [e,l,a]

theorem gap_total (hq : q ≤ t) :
    ∑ x, b (gapFamily t) (gapRank t q hq) x = 4*t^2+t*q := by
  simp only [gap_b,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul]
  have a : #{x : Population t | 11*t ≤ x.val} = t := by
    apply Eq.trans _ ((interval_mass (12*t) (11*t) (12*t) le_rfl).trans (by omega))
    congr 1; ext x; simp
  have l : #{x : Population t | late t q x.val} = q :=
    (interval_mass _ _ _ (by omega)).trans (by omega)
  rw [a,l]
  nlinarith [congrArg (fun i => t*i) (show 4*t-q+q=4*t by omega)]

def middleD (t i : ℕ) := 6*t ≤ i ∧ i < 11*t
instance (t i : ℕ) : Decidable (middleD t i) := by unfold middleD; infer_instance

theorem gap_local_budget (hq : q ≤ t) (x : Population t) :
    2*b (gapFamily t) (gapRank t q hq) x + (if middleD t x.val then 4*t-q else 0) ≤
    nd (gapFamily t) (gapRank t q hq) x + (if 11*t ≤ x.val then 2*(4*t-q) else 0) := by
  rw [gap_b]
  by_cases d : middleD t x.val
  · unfold middleD at d
    have e : 4*t-q ≤ nd (gapFamily t) (gapRank t q hq) x := by
      apply le_trans ((interval_mass (12*t) 0 (4*t-q) (by omega)).trans (Nat.sub_zero _)).symm.le
      apply card_le_card
      intro y hy
      have a := (mem_filter.mp hy).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_,?_,?_⟩
      · change pos t q y.val < pos t q x.val
        unfold pos; split_ifs <;> omega
      all_goals
        simp only [gapFamily,cycleCells,label]
        split_ifs <;> first | omega | decide
    unfold late middleD
    split_ifs <;> omega
  by_cases l : late t q x.val
  · unfold late at l
    have e : 5*t ≤ nd (gapFamily t) (gapRank t q hq) x := by
      apply le_trans (show #{y : Population t | 6*t ≤ y.val ∧ y.val < 11*t} = 5*t from
        (interval_mass _ _ _ (by omega)).trans (by omega)).symm.le
      apply card_le_card
      intro y hy
      have a := (mem_filter.mp hy).2
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_,?_,?_⟩
      · change pos t q y.val < pos t q x.val
        unfold pos; split_ifs <;> omega
      all_goals
        simp only [gapFamily,cycleCells,label]
        split_ifs <;> first | omega | decide
    unfold late middleD
    split_ifs <;> omega
  rw [ite_eq_right d,ite_eq_right l]
  split <;> omega

theorem gap_valid (hq : q ≤ t) (enough : t ≤ 2*q) :
    Valid (gapFamily t) (gapRank t q hq) := by
  intro x
  constructor
  · rw [gap_b]
    change _ ≤ pos t q x.val
    unfold pos late
    split_ifs <;> omega
  let S := univ.filter (fun y => gapRank t q hq y ≤ gapRank t q hq x)
  have budget := sum_le_sum (s := S) (fun y _ => gap_local_budget hq y)
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at budget
  let a := S.filter (fun y => 11*t ≤ y.val)
  let d := S.filter (fun y => middleD t y.val)
  suffices h : a.card * (2*(4*t-q)) ≤ d.card * (4*t-q) by
    rw [mul_left_comm] at h
    unfold a d at h
    unfold S at h budget
    unfold CSSAt
    omega
  rcases a.eq_empty_or_nonempty with e|⟨z,hz⟩
  · simp [e]
  have ua : a.card ≤ t := by
    apply le_trans _ (gap_sizes t).1.le
    apply card_le_card
    intro y hy
    have := (mem_filter.mp hy).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold label; split_ifs <;> omega
  have ld : 5*t ≤ d.card := by
    apply le_trans (show #{y : Population t | 6*t ≤ y.val ∧ y.val < 11*t} = 5*t from
        (interval_mass _ _ _ (by omega)).trans (by omega)).symm.le
    apply card_le_card
    intro y hy
    have e := (mem_filter.mp hy).2
    obtain ⟨zs,zl⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,le_trans ?_ (mem_filter.mp zs).2⟩,e⟩
    change pos t q y.val ≤ pos t q z.val
    unfold pos; split_ifs <;> omega
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem gap_trace {p : Prop} (r : Population t ≃ Fin m)
    (h : p → Steps (gapFamily t) r) :
    Peel p t (4*t) (2*t) (5*t) (∑ x, b (gapFamily t) r x) := by
  have e := trace_order (label t) r p h univ (by simp)
  obtain ⟨a,b',c,d⟩ := gap_sizes t
  rw [a,b',c,d] at e
  exact e

theorem quadratic_gap_family (t : ℕ) (ht : 1 ≤ t) :
    Fintype.card (Population t) = 12*t ∧ PrefixCHCCSS (gapFamily t) ∧
    (∑ x, b (gapFamily t) (gapRank t 0 (by omega)) x) = 4*t^2 ∧
    (∀ n (r : Population t ≃ Fin n), 4*t^2 ≤ ∑ x, b (gapFamily t) r x) ∧
    Valid (gapFamily t) (gapRank t ((t+1)/2) (by omega)) ∧
    (∑ x, b (gapFamily t) (gapRank t ((t+1)/2) (by omega)) x) = 4*t^2 + t*((t+1)/2) ∧
    ∀ n (r : Population t ≃ Fin n), Steps (gapFamily t) r →
      4*t^2+t*((t+1)/2) ≤ ∑ x, b (gapFamily t) r x := by
  have valid := gap_valid (t := t) (q := (t+1)/2) (by omega) (by omega)
  refine ⟨Fintype.card_fin _,⟨_,_,valid⟩,by rw [gap_total]; simp,?_,valid,gap_total _,?_⟩
  · intro n r
    have e := peel_free (gap_trace (p := False) r False.elim)
    rw [min_eq_left (by omega),min_eq_left (by omega)] at e
    nlinarith
  · intro n r h
    simpa using peel_bound t (gap_trace (p := True) r (fun _ => h)) 0 0 0
      (by simp) (by simp) rfl (by simp) (by simp)
end Gap

theorem circulant_certificate (k : ℕ) (hk : 1 ≤ k) :
    Saturated (circulantPower k hk) ∧ Strong (circulantPower k hk) ∧
    PrefixCHCCSS (circulantPower k hk) ∧
    ∀ x, nonDeg (circulantPower k hk) x < 2*outDeg (circulantPower k hk) x ∧
      3*outDeg (circulantPower k hk) x + 1 = Fintype.card (Wheel k) := by
  refine ⟨power_sat hk,power_strong hk,⟨_,_,power_valid hk⟩,fun x => ?_⟩
  obtain ⟨o,_,d⟩ := power_degrees hk x
  rw [d,o,Fintype.card_fin]
  omega

def Homogeneous (G : ThreeFreeDigraph V) (M : Set V) :=
  ∀ x ∈ M, ∀ y ∈ M, ∀ z ∉ M, G.arc x z = G.arc y z ∧ G.arc z x = G.arc z y

def PrimeDigraph (G : ThreeFreeDigraph V) :=
  ∀ M : Set V, Homogeneous G M → ∀ x ∈ M, ∀ y ∈ M, x ≠ y → ∀ z, z ∈ M

omit [Fintype V] in
theorem convex_two {G : ThreeFreeDigraph V} {M : Set V} (h : Homogeneous G M)
    {x y z : V} (a : x ∈ M) (b' : y ∈ M) (u : G.arc x z) (v : G.arc z y) : z ∈ M := by
  by_contra ne
  rw [(h x a y b' z ne).1,G.asym _ _ v] at u
  contradiction

theorem power_prime (k : ℕ) (hk : 1 ≤ k) : PrimeDigraph (circulantPower k hk) := by
  let G := circulantPower k hk
  let e : Wheel k := ⟨1,by omega⟩
  have criterion (x y) : G.arc x y ↔ 1 ≤ (y-x).val ∧ (y-x).val ≤ k :=
    by simp only [G,circulantPower,decide_eq_true_eq,jump_mod]
  have one (x) : G.arc x (x+e) := by
    rw [criterion,add_sub_cancel_left]
    exact ⟨le_rfl,hk⟩
  intro M h x a y b' ne
  have adjacent : ∃ u ∈ M, ∃ v ∈ M, G.arc u v := by
    by_cases f' : G.arc x y
    · exact ⟨x,a,y,b',f'⟩
    by_cases g : G.arc y x
    · exact ⟨y,b',x,a,g⟩
    obtain ⟨z,l,r⟩ := (power_sat hk x y ⟨ne,Bool.eq_false_iff.mpr f',Bool.eq_false_iff.mpr g⟩).1
    exact ⟨x,a,z,convex_two h a b' l r,l⟩
  have next (u v) (p : u ∈ M) (q : v ∈ M) (f' : G.arc u v) : u+e ∈ M := by
    obtain ⟨lo,hi⟩ := (criterion _ _).mp f'
    by_cases eq : (v-u).val = 1
    · have z : v-u = e := Fin.ext eq
      rwa [show u+e=v by rw [← z,add_sub_cancel]]
    apply convex_two h p q (one u)
    rw [criterion,← sub_sub,Fin.val_sub]
    rw [show 3*k+1-e.val+(v-u).val = ((v-u).val-1)+(3*k+1) by dsimp [e]; omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  have progress (u) (p : u ∈ M) (q : u+e ∈ M) : u+e+e ∈ M := by
    let d : Wheel k := ⟨k+1,by omega⟩
    have l : G.arc (u+e) (u+d) := by
      rw [criterion,add_sub_add_left_eq_sub,Fin.val_sub]
      rw [show 3*k+1-e.val+d.val = k+(3*k+1) by dsimp [e,d]; omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      exact ⟨hk,le_rfl⟩
    apply next _ _ q _ l
    by_contra no
    have t := (h u p (u+e) q (u+d) no).1.trans l
    rw [criterion,add_sub_cancel_left] at t
    exact Nat.not_succ_le_self _ t.2
  obtain ⟨u,p,v,q,link⟩ := adjacent
  have walk (i : ℕ) (s : i < 3*k+1) :
      u + (⟨i,s⟩ : Wheel k) ∈ M ∧ u + (⟨i,s⟩ : Wheel k) + e ∈ M := by
    induction i with
    | zero =>
      change u+0 ∈ M ∧ u+0+e ∈ M
      rw [add_zero]; exact ⟨p,next _ _ p q link⟩
    | succ i ih =>
      have lt : i < 3*k+1 := by omega
      have eq : (⟨i+1,s⟩ : Wheel k) = (⟨i,lt⟩ : Wheel k) + e := by
        apply Fin.ext
        rw [Fin.val_add,Nat.mod_eq_of_lt (show i+1 < _ from s)]
      rw [eq,← add_assoc]
      exact ⟨(ih lt).2,progress _ (ih lt).1 (ih lt).2⟩
  intro z
  have goal := (walk (z-u).val (z-u).isLt).1
  rwa [Fin.eta,add_sub_cancel] at goal

end NextRiemannChallenge.CampaignXXXIV
