module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import Mathlib.Tactic
public import Mathlib.Algebra.Field.ZMod
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace NextRiemannChallenge.CampaignXXXI
universe u v
structure MultiGraph (V : Type u) (E : Type v) where
  src : E → V
  dst : E → V

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]

def cutEdges (G : MultiGraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => ¬ (G.src e ∈ S ↔ G.dst e ∈ S)

def CutBound (G : MultiGraph V E) (k : ℕ) : Prop :=
  ∀ S : Finset V, (cutEdges G S).Nonempty → k ≤ (cutEdges G S).card

def Bridgeless (G : MultiGraph V E) : Prop := CutBound G 2
def FourEdgeConnected (G : MultiGraph V E) : Prop := CutBound G 4
def InSmallCut (G : MultiGraph V E) (e : E) : Prop :=
  ∃ S : Finset V, e ∈ cutEdges G S ∧ (cutEdges G S).card ≤ 3

def divAt {R : Type*} [AddCommGroup R] (G : MultiGraph V E) (f : E → R) (x : V) : R :=
  (∑ e : E, if G.src e = x then f e else 0) - ∑ e : E, if G.dst e = x then f e else 0

def IsKirchhoffFlow (G : MultiGraph V E) (f : E → ℤ) : Prop :=
  ∀ x, divAt G f x = 0
def IsNZFlow (G : MultiGraph V E) (k : ℕ) (f : E → ℤ) : Prop :=
  IsKirchhoffFlow G f ∧ ∀ e, 1 ≤ |f e| ∧ |f e| < (k : ℤ)
def Localized (G : MultiGraph V E) (f : E → ℤ) : Prop :=
  IsNZFlow G 5 f ∧ ∀ e, ¬ InSmallCut G e → |f e| ≤ 2
def CutLocalizedFiveFlow : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph V E), Bridgeless G → ∃ f, Localized G f

def ModularNZ (G : MultiGraph V E) (k : ℕ) (f : E → ZMod k) : Prop :=
  (∀ x, divAt G f x = 0) ∧ ∀ e, f e ≠ 0

def TutteFlow (r k : ℕ) : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph V E), CutBound G r → ∃ f, IsNZFlow G k f

def TutteFiveFlow : Prop := TutteFlow.{u,v} 2 5
def TutteThreeFlow : Prop := TutteFlow.{u,v} 4 3

def ModularTutteFlow (r k : ℕ) : Prop :=
  ∀ (V : Type u) (E : Type v) [Fintype V] [Fintype E] [DecidableEq V]
    (G : MultiGraph V E), CutBound G r → ∃ f, ModularNZ G k f

omit [Fintype V] in
theorem reduceNZ {G : MultiGraph V E} {k : ℕ} {f : E → ℤ} (h : IsNZFlow G k f) :
    ModularNZ G k (fun e => (f e : ZMod k)) := by
  constructor
  · intro x
    simpa [divAt, Int.cast_sum] using congrArg (fun t : ℤ => (t : ZMod k)) (h.1 x)
  · intro e he
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (f e) k).mp he
    have q := h.2 e
    have := Int.le_of_dvd (show 0 < |f e| by omega) ((dvd_abs _ _).mpr d)
    omega

theorem tutte_to_modular {r k : ℕ} (h : TutteFlow.{u,v} r k) :
    ModularTutteFlow.{u,v} r k := by
  intro A B _ _ _ G hG
  obtain ⟨f,hf⟩ := h A B G hG
  exact ⟨_, reduceNZ hf⟩

omit [Fintype V] in
theorem four_iff_no_small {G : MultiGraph V E} :
    FourEdgeConnected G ↔ ∀ e, ¬ InSmallCut G e := by
  constructor
  · rintro h e ⟨S, he, hs⟩
    have := h S ⟨e,he⟩
    omega
  · rintro h S ⟨e,he⟩
    by_contra! hl
    exact h e ⟨S, he, by omega⟩

omit [Fintype V] in
theorem four_bridgeless {G : MultiGraph V E} (h : FourEdgeConnected G) :
    Bridgeless G := fun S hs => le_trans (by decide : 2 ≤ 4) (h S hs)

omit [Fintype V] in
theorem localized_iff_three {G : MultiGraph V E} (h : FourEdgeConnected G) (f : E → ℤ) :
    Localized G f ↔ IsNZFlow G 3 f := by
  constructor
  · intro a
    refine ⟨a.1.1, fun e => ⟨(a.1.2 e).1, ?_⟩⟩
    have := a.2 e (four_iff_no_small.mp h e)
    omega
  · intro a
    exact ⟨⟨a.1, fun e => by have := a.2 e; omega⟩, fun e _ => by have := a.2 e; omega⟩

omit [Fintype V] in
theorem localized_iff_five {G : MultiGraph V E} (h : ∀ e, InSmallCut G e) (f : E → ℤ) :
    Localized G f ↔ IsNZFlow G 5 f :=
  ⟨And.left, fun a => ⟨a, fun e he => (he (h e)).elim⟩⟩

theorem localized_implies_tutteFiveFlow (h : CutLocalizedFiveFlow.{u,v}) :
    TutteFiveFlow.{u,v} := by
  intro A B _ _ _ G hG
  obtain ⟨f,hf⟩ := h A B G hG
  exact ⟨f,hf.1⟩

theorem localized_implies_tutteThreeFlow (h : CutLocalizedFiveFlow.{u,v}) :
    TutteThreeFlow.{u,v} := by
  intro A B _ _ _ G hG
  obtain ⟨f,hf⟩ := h A B G (four_bridgeless hG)
  exact ⟨f,(localized_iff_three hG f).mp hf⟩

theorem localized_implies_zmodFive (h : CutLocalizedFiveFlow.{u,v}) :
    ModularTutteFlow.{u,v} 2 5 := tutte_to_modular (localized_implies_tutteFiveFlow h)

theorem localized_implies_zmodThree (h : CutLocalizedFiveFlow.{u,v}) :
    ModularTutteFlow.{u,v} 4 3 := tutte_to_modular (localized_implies_tutteThreeFlow h)

/- Integral circulation criterion. The augmenting set stores a separate
   internal unit transfer for every reached vertex, never an assumed oracle. -/
section Boxes
variable (G : MultiGraph V E) (lo hi f : E → ℤ)

def InBox (a b g : E → ℤ) : Prop := ∀ e, a e ≤ g e ∧ g e ≤ b e

def fluxTerm (S : Finset V) (e : E) (w : ℤ) : ℤ :=
  (if G.src e ∈ S then w else 0) - (if G.dst e ∈ S then w else 0)

omit [Fintype V] in
theorem flux_sum (S : Finset V) :
    ∑ x ∈ S, divAt G f x = ∑ e, fluxTerm G S e (f e) := by
  unfold divAt fluxTerm
  rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (s := S),
    Finset.sum_sub_distrib]
  simp

def upperFlux (S : Finset V) (e : E) : ℤ :=
  fluxTerm G S e (if G.src e ∈ S then hi e else lo e)

omit [Fintype V] [Fintype E] in
theorem upperFlux_bound (hf : InBox lo hi f) (S : Finset V) (e : E) :
    fluxTerm G S e (f e) ≤ upperFlux G lo hi S e := by
  have := hf e
  unfold upperFlux fluxTerm
  split_ifs <;> omega

def Reached (x : V) (S : Finset V) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ∃ g, InBox lo hi g ∧
    (∀ e, G.src e ∉ S ∨ G.dst e ∉ S → g e = f e) ∧
    ∀ v, divAt G g v = divAt G f v + (if x = v then 1 else 0) - (if y = v then 1 else 0)

omit [Fintype V] in
theorem div_bump [DecidableEq E] (e : E) (d : ℤ) (v : V) :
    divAt G (fun i => f i + if e = i then d else 0) v =
    divAt G f v + (if G.src e = v then d else 0) - (if G.dst e = v then d else 0) := by
  have aux (a : E → V) :
      (∑ i, if a i = v then f i + if e = i then d else 0 else 0) =
      (∑ i, if a i = v then f i else 0) + (if a e = v then d else 0) := by
    have eq : (∑ i : E, if e = i then (if a i = v then d else 0) else 0) = (if a e = v then d else 0) := by simp
    rw [← eq]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp_all
  unfold divAt
  rw [aux, aux]
  ring

omit [Fintype V] in
theorem reached_insert {x y z : V} {S : Finset V} (hs : Reached G lo hi f x S)
    (hy : y ∈ S) (hz : z ∉ S) (e : E) (d : ℤ)
    (hed : (G.src e = y ∧ G.dst e = z ∧ d = 1) ∨
           (G.src e = z ∧ G.dst e = y ∧ d = -1))
    (hb : lo e ≤ f e + d ∧ f e + d ≤ hi e) :
    Reached G lo hi f x (insert z S) := by
  classical
  refine ⟨Finset.mem_insert_of_mem hs.1, ?_⟩
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | ht
  · obtain ⟨g,hg,ho,hd⟩ := hs.2 y hy
    have he : g e = f e := ho e (by rcases hed with h|h <;> simp [h.1,h.2.1,hz])
    refine ⟨fun i => g i + if e = i then d else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases h : e = i
      · subst i; simpa [he] using hb
      · simpa [h] using hg i
    · intro i hi'
      simp only [Finset.mem_insert, not_or] at hi'
      have hi0 : e ≠ i := by
        rintro rfl
        rcases hed with h|h <;> simp [h.1,h.2.1,hy] at hi'
      simp [hi0, ho i (hi'.imp And.right And.right)]
    · intro v
      rw [div_bump, hd]
      rcases hed with h|h <;> rw [h.1,h.2.1,h.2.2] <;> split_ifs <;> omega
  · obtain ⟨g,hg,ho,hd⟩ := hs.2 t ht
    refine ⟨g,hg,fun i hi' => ho i ?_,hd⟩
    simp only [Finset.mem_insert, not_or] at hi'
    exact hi'.imp And.right And.right

theorem saturated_reached (hf : InBox lo hi f) (x : V) :
    ∃ S, Reached G lo hi f x S ∧ ∀ e, fluxTerm G S e (f e) = upperFlux G lo hi S e := by
  classical
  let A := Finset.univ.filter (Reached G lo hi f x)
  have ha : A.Nonempty := by
    refine ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_⟩⟩
    intro y hy
    obtain rfl := Finset.mem_singleton.mp hy
    exact ⟨f,hf, fun _ _ => rfl, fun _ => by omega⟩
  obtain ⟨S,hs,hm⟩ := A.exists_max_image Finset.card ha
  have hr := (Finset.mem_filter.mp hs).2
  have stop (z : V) (hz : z ∉ S) (h : Reached G lo hi f x (insert z S)) : False := by
    have := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [hz] at this
  refine ⟨S,hr,fun e => ?_⟩
  have he := hf e
  by_contra h
  unfold upperFlux fluxTerm at h
  by_cases a : G.src e ∈ S <;> by_cases b : G.dst e ∈ S <;> simp [a,b] at h
  · exact stop _ b (reached_insert G lo hi f hr a b e 1 (Or.inl ⟨rfl,rfl,rfl⟩) (by omega))
  · exact stop _ a (reached_insert G lo hi f hr b a e (-1) (Or.inr ⟨rfl,rfl,rfl⟩) (by omega))

def imbalance (b : V → ℤ) : ℕ := ∑ v, (divAt G f v - b v).natAbs

theorem div_zero_total : ∑ v, divAt G f v = 0 := by
  rw [flux_sum]
  simp [fluxTerm]

theorem integral_box_criterion (b : V → ℤ) (hb : ∑ v, b v = 0)
    (hl : ∀ e, lo e ≤ hi e) :
    (∃ g, InBox lo hi g ∧ ∀ v, divAt G g v = b v) ↔
      ∀ S : Finset V, ∑ v ∈ S, b v ≤ ∑ e, upperFlux G lo hi S e := by
  classical
  constructor
  · rintro ⟨g,hg,he⟩ S
    simp_rw [← he]
    rw [flux_sum]
    exact Finset.sum_le_sum fun e _ => upperFlux_bound G lo hi g hg S e
  intro hc
  have h0 : ∃ n : ℕ, ∃ g, InBox lo hi g ∧ imbalance G g b = n :=
    ⟨_,lo,fun e => ⟨le_rfl,hl e⟩,rfl⟩
  obtain ⟨g,hg,hn⟩ := Nat.find_spec h0
  refine ⟨g,hg,?_⟩
  have lower (x : V) : b x ≤ divAt G g x := by
    by_contra! hx
    obtain ⟨S,hs,hmax⟩ := saturated_reached G lo hi g hg x
    have hcut := hc S
    simp_rw [← hmax] at hcut
    rw [← flux_sum] at hcut
    have hy : ∃ y ∈ S, b y < divAt G g y := by
      by_contra! h
      exact (not_lt_of_ge hcut) (Finset.sum_lt_sum h ⟨x,hs.1,hx⟩)
    obtain ⟨y,hy,hp⟩ := hy
    obtain ⟨g',hg',-,he⟩ := hs.2 y hy
    have hmin := Nat.find_min' h0 (show ∃ t, InBox lo hi t ∧ imbalance G t b = imbalance G g' b
      from ⟨_,hg',rfl⟩)
    rw [← hn] at hmin
    have hxy : y ≠ x := by rintro rfl; omega
    apply (not_lt_of_ge hmin)
    unfold imbalance
    apply Finset.sum_lt_sum
    · intro v _
      rw [he]
      by_cases a : x = v
      · subst v; simp only [ite_true, ite_eq_right hxy]; omega
      by_cases d : y = v
      · subst v; simp only [ite_true, ite_eq_right a]; omega
      simp [a,d]
    · refine ⟨x, Finset.mem_univ _, ?_⟩
      rw [he]
      simp only [ite_true, ite_eq_right hxy]
      omega
  intro v
  by_contra hne
  have := Finset.sum_lt_sum (s := Finset.univ) (fun x _ => lower x)
    ⟨v,Finset.mem_univ _, lt_of_le_of_ne (lower v) (Ne.symm hne)⟩
  rw [hb, div_zero_total] at this
  exact lt_irrefl _ this
end Boxes

open scoped Classical in
noncomputable def edgeLimit (G : MultiGraph V E) (e : E) : ℤ :=
  if InSmallCut G e then 4 else 2

noncomputable def signedLow (G : MultiGraph V E) (s : E → Bool) (e : E) : ℤ :=
  if s e then 1 else -edgeLimit G e

noncomputable def signedHigh (G : MultiGraph V E) (s : E → Bool) (e : E) : ℤ :=
  if s e then edgeLimit G e else -1

omit [Fintype V] in
theorem limit_bounds (G : MultiGraph V E) (e : E) :
    2 ≤ edgeLimit G e ∧ edgeLimit G e ≤ 4 := by
  unfold edgeLimit; split <;> omega

omit [Fintype V] in
theorem local_box_iff (G : MultiGraph V E) (f : E → ℤ) :
    Localized G f ↔ IsKirchhoffFlow G f ∧
      ∃ s, InBox (signedLow G s) (signedHigh G s) f := by
  classical
  constructor
  · intro h
    refine ⟨h.1.1,fun e => decide (0 < f e),fun e => ?_⟩
    have := h.1.2 e; rw [abs_eq_max_neg] at this
    have h2 := h.2 e; rw [abs_eq_max_neg] at h2
    simp only [signedLow, signedHigh,edgeLimit,decide_eq_true_eq]
    by_cases he : InSmallCut G e
    · split_ifs <;> omega
    · specialize h2 he; split_ifs <;> omega
  rintro ⟨hf,s,hs⟩
  have aux (e : E) : 1 ≤ |f e| ∧ |f e| ≤ edgeLimit G e := by
    have := hs e
    rw [abs_eq_max_neg]
    unfold signedLow signedHigh at this
    split_ifs at this <;> omega
  refine ⟨⟨hf,fun e => ⟨(aux e).1,?_⟩⟩,fun e he => ?_⟩
  · have := aux e
    have := (limit_bounds G e).2
    omega
  · simpa [edgeLimit,he] using (aux e).2

theorem localized_orientation_cut_iff (G : MultiGraph V E) :
    (∃ f, Localized G f) ↔ ∃ s : E → Bool, ∀ S : Finset V,
      0 ≤ ∑ e, upperFlux G (signedLow G s) (signedHigh G s) S e := by
  have hs (s : E → Bool) : ∀ e, signedLow G s e ≤ signedHigh G s e := by
    intro e
    have := limit_bounds G e
    unfold signedLow signedHigh; split <;> omega
  have eq (s : E → Bool) := integral_box_criterion G _ _ (fun _ => 0) (by simp) (hs s)
  simp only [Finset.sum_const_zero] at eq
  simp_rw [local_box_iff, ← eq]
  exact ⟨fun ⟨f,hf,s,hs'⟩ => ⟨s,f,hs',hf⟩, fun ⟨s,f,hs',hf⟩ => ⟨f,hf,s,hs'⟩⟩

/- Fixing a modular solution leaves only two possible integer representatives
   per edge. Local limits can force one of these. -/
section Residues
variable (G : MultiGraph V E) {k : ℕ} [NeZero k] (r : E → ZMod k)

def residueRep (r : E → ZMod k) (e : E) : ℤ := (r e).val
def correction (r : E → ZMod k) (t : E → ℤ) (e : E) : ℤ :=
  residueRep r e - k * t e

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem correction_cast (t : E → ℤ) (e : E) :
    (correction r t e : ZMod k) = r e := by simp [correction,residueRep]

omit [Fintype V] [NeZero k] in
theorem correction_div (t : E → ℤ) (v : V) :
    divAt G (correction r t) v = divAt G (residueRep r) v - k * divAt G t v := by
  have aux (a : E → V) :
      (∑ e, if a e = v then correction r t e else 0) =
      (∑ e, if a e = v then residueRep r e else 0) - k * ∑ e, if a e = v then t e else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : a i = v <;> simp [correction,h]
  unfold divAt
  rw [aux,aux]
  ring

omit [Fintype V] in
theorem residue_interval (h : ModularNZ G k r) (e : E) :
    1 ≤ residueRep r e ∧ residueRep r e < k := by
  have := (r e).val_lt
  have hz : (r e).val ≠ 0 := fun he => h.2 e (by rw [← ZMod.natCast_zmod_val (r e),he]; simp)
  unfold residueRep
  omega

theorem modular_lift (h : ModularNZ G k r) :
    ∃ f, IsNZFlow G k f ∧ ∀ e, (f e : ZMod k) = r e := by
  have hk : (0 : ℤ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hd (x : V) : (k : ℤ) ∣ divAt G (residueRep r) x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [divAt,residueRep,Int.cast_sum] using h.1 x
  choose b hb using hd
  have hsum : ∑ v, b v = 0 := by
    apply mul_left_cancel₀ hk.ne'
    rw [mul_zero, Finset.mul_sum]
    simp_rw [← hb]
    exact div_zero_total G _
  have hc (S : Finset V) :
      ∑ v ∈ S, b v ≤ ∑ e, upperFlux G (fun _ => 0) (fun _ => 1) S e := by
    apply le_of_mul_le_mul_left _ hk
    rw [Finset.mul_sum,Finset.mul_sum]
    simp_rw [← hb]
    rw [flux_sum]
    apply Finset.sum_le_sum
    intro e _
    have := residue_interval G r h e
    unfold upperFlux fluxTerm
    split_ifs <;> simp <;> omega
  obtain ⟨t,ht,he⟩ := (integral_box_criterion G _ _ b hsum (fun _ => by decide : ∀ _ : E, (0 : ℤ) ≤ 1)).mpr hc
  refine ⟨correction r t, ⟨?_,?_⟩,correction_cast r t⟩
  · intro v; rw [correction_div,hb,he,sub_self]
  · intro e
    have hq := residue_interval G r h e
    have hu : t e = 0 ∨ t e = 1 := by have hx : 0 ≤ t e ∧ t e ≤ 1 := ht e; omega
    unfold correction
    rcases hu with h0|h0 <;> rw [h0,abs_eq_max_neg] <;> simp <;> omega

theorem tutte_iff_modular (d k : ℕ) [NeZero k] :
    TutteFlow.{u,v} d k ↔ ModularTutteFlow.{u,v} d k := by
  refine ⟨tutte_to_modular,?_⟩
  intro A X Y _ _ _ H hH
  obtain ⟨r,hr⟩ := A X Y H hH
  obtain ⟨f,hf,-⟩ := modular_lift H r hr
  exact ⟨f,hf⟩
end Residues

def dipole : MultiGraph Bool (Fin 5) := ⟨fun _ => false, fun _ => true⟩

theorem dipole_four : FourEdgeConnected dipole := by
  intro S hs
  obtain ⟨i,hi⟩ := hs
  have he : cutEdges dipole S = Finset.univ := by
    ext e
    exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩) (Finset.mem_univ _)
  rw [he]
  decide

theorem dipole_positive : Localized dipole ![1,1,1,-1,-2] := by
  rw [localized_iff_three dipole_four]
  constructor
  · intro x; cases x <;> decide
  · intro e; fin_cases e <;> decide

theorem dipole_modular_obstruction :
    ModularNZ dipole 5 (fun _ => 1) ∧
    ¬ ∃ f, Localized dipole f ∧ ∀ e, (f e : ZMod 5) = 1 := by
  constructor
  · exact ⟨fun x => by cases x <;> decide, fun _ => (by decide : (1 : ZMod 5) ≠ 0)⟩
  rintro ⟨f,hf,he⟩
  have hc : f = fun _ => 1 := by
    funext i
    have hi := hf.2 i (four_iff_no_small.mp dipole_four i)
    rw [abs_le] at hi
    have hz : (5 : ℤ) ∣ f i - 1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      simp [he]
    omega
  rw [hc] at hf
  exact (by decide : divAt dipole (fun _ => (1 : ℤ)) false ≠ 0) (hf.1.1 false)

omit [Fintype V] in
theorem localized_fixed_residue_iff (G : MultiGraph V E) (r : E → ZMod 5)
    (h : ModularNZ G 5 r) :
    (∃ f, Localized G f ∧ ∀ e, (f e : ZMod 5) = r e) ↔
    ∃ t : E → ℤ, (∀ e, t e = 0 ∨ t e = 1) ∧
      (∀ e, ¬ InSmallCut G e → (t e = 1 ↔ 3 ≤ residueRep r e)) ∧
      ∀ x, divAt G (residueRep r) x = 5 * divAt G t x := by
  constructor
  · rintro ⟨f,hf,hr⟩
    have hd (e : E) : (5 : ℤ) ∣ residueRep r e - f e := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
      simp [residueRep,hr]
    choose t ht using hd
    have eq : correction r t = f := by
      funext e
      have := ht e
      unfold correction
      omega
    refine ⟨t,?_,?_,?_⟩
    · intro e
      have h1 := residue_interval G r h e
      have h2 := (hf.1.2 e).2
      rw [abs_lt] at h2
      have := ht e
      omega
    · intro e he
      have h1 := residue_interval G r h e
      have h2 := abs_le.mp (hf.2 e he)
      have := ht e
      omega
    · intro x
      have hv := hf.1.1 x
      rw [← eq, correction_div] at hv
      omega
  rintro ⟨t,ht,hp,hb⟩
  refine ⟨_,⟨⟨?_,?_⟩,?_⟩,correction_cast r t⟩
  · intro x; rw [correction_div,hb]; norm_num
  · intro e
    have := residue_interval G r h e
    unfold correction
    rw [abs_eq_max_neg]
    rcases ht e with h0|h0 <;> rw [h0] <;> norm_num <;> omega
  · intro e he
    have := residue_interval G r h e
    have := hp e he
    unfold correction
    rw [abs_le]
    rcases ht e with h0|h0 <;> simp only [h0,mul_zero,mul_one] <;> omega

section G12
/-- The three-clique graph, each pair of cliques connected by two matching edges. -/
def g12 : MultiGraph (Fin 12) (Fin 24) where
  src := ![0,0,0,1,1,2,4,4,4,5,5,6,8,8,8,9,9,10,0,1,6,7,10,11]
  dst := ![1,2,3,2,3,3,5,6,7,6,7,7,9,10,11,10,11,11,4,5,8,9,2,3]

def g12Outgoing (f : Fin 24 → ZMod 3) (x : Fin 12) (e : Fin 24) : ℕ :=
  if (g12.src e = x ∧ f e = 1) ∨ (g12.dst e = x ∧ f e = -1) then 1 else 0

def g12Incoming (f : Fin 24 → ZMod 3) (x : Fin 12) (e : Fin 24) : ℕ :=
  if (g12.dst e = x ∧ f e = 1) ∨ (g12.src e = x ∧ f e = -1) then 1 else 0

def g12Outdegree (f : Fin 24 → ZMod 3) (x : Fin 12) : ℕ := ∑ e, g12Outgoing f x e

theorem g12_loopless : ∀ e : Fin 24, g12.src e ≠ g12.dst e := by decide

theorem g12_degree_four (x : Fin 12) :
    (∑ e : Fin 24, if g12.src e = x ∨ g12.dst e = x then (1:ℕ) else 0) = 4 := by
  fin_cases x <;> decide

theorem g12_zMod3_cases (z : ZMod 3) (hz : z ≠ 0) : z = 1 ∨ z = -1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (hz rfl)

theorem g12_outgoing_incoming (f : Fin 24 → ZMod 3) (hf : ∀ e, f e ≠ 0)
    (x : Fin 12) (e : Fin 24) :
    g12Outgoing f x e + g12Incoming f x e =
      if g12.src e = x ∨ g12.dst e = x then 1 else 0 := by
  have h := g12_loopless e
  rcases g12_zMod3_cases (f e) (hf e) with hval | hval
  <;> by_cases hs : g12.src e = x <;> by_cases ht : g12.dst e = x
  <;> simp_all [g12Outgoing, g12Incoming, show (1 : ZMod 3) ≠ -1 by decide,
    show (-1 : ZMod 3) ≠ 1 by decide]

theorem g12_div_term (f : Fin 24 → ZMod 3) (hf : ∀ e, f e ≠ 0)
    (x : Fin 12) (e : Fin 24) :
    ((g12Outgoing f x e : ℕ) : ZMod 3) - (g12Incoming f x e : ZMod 3) =
      (if g12.src e = x then f e else 0) - (if g12.dst e = x then f e else 0) := by
  have h := g12_loopless e
  rcases g12_zMod3_cases (f e) (hf e) with hval | hval
  <;> by_cases hs : g12.src e = x <;> by_cases ht : g12.dst e = x
  <;> simp_all [g12Outgoing, g12Incoming, show (1 : ZMod 3) ≠ -1 by decide,
    show (-1 : ZMod 3) ≠ 1 by decide]

theorem g12_outdegree_cases (f : Fin 24 → ZMod 3) (hf : ∀ e, f e ≠ 0)
    (x : Fin 12) (hdiv : divAt g12 f x = 1) :
    g12Outdegree f x = 1 ∨ g12Outdegree f x = 4 := by
  let o := g12Outdegree f x
  let i := ∑ e : Fin 24, g12Incoming f x e
  have hsum : o + i = 4 := by
    change (∑ e : Fin 24, g12Outgoing f x e) + (∑ e : Fin 24, g12Incoming f x e) = 4
    rw [← Finset.sum_add_distrib]
    simp_rw [g12_outgoing_incoming f hf x]
    exact g12_degree_four x
  have hd : (o : ZMod 3) - (i : ZMod 3) = 1 := by
    change ((∑ e : Fin 24, g12Outgoing f x e : ℕ) : ZMod 3) -
      ((∑ e : Fin 24, g12Incoming f x e : ℕ) : ZMod 3) = 1
    push_cast
    rw [← Finset.sum_sub_distrib]
    simp_rw [g12_div_term f hf x]
    rw [Finset.sum_sub_distrib]
    exact hdiv
  change o = 1 ∨ o = 4
  have ho : o ≤ 4 := by omega
  have hi : i ≤ 4 := by omega
  have htab : ∀ a b : Fin 5, a.val + b.val = 4 →
      (a.val : ZMod 3) - (b.val : ZMod 3) = 1 → a.val = 1 ∨ a.val = 4 := by decide +kernel
  exact htab ⟨o, by omega⟩ ⟨i, by omega⟩ hsum hd

theorem g12_total_outdegree (f : Fin 24 → ZMod 3) (hf : ∀ e, f e ≠ 0) :
    (∑ x : Fin 12, g12Outdegree f x) = 24 := by
  unfold g12Outdegree
  rw [Finset.sum_comm]
  have h (e : Fin 24) : (∑ x : Fin 12, g12Outgoing f x e) = 1 := by
    rcases g12_zMod3_cases (f e) (hf e) with hv | hv
    <;> simp [g12Outgoing, hv, show (1 : ZMod 3) ≠ -1 by decide,
        show (-1 : ZMod 3) ≠ 1 by decide, eq_comm]
  simp_rw [h]
  decide

theorem g12_source_outgoing (f : Fin 24 → ZMod 3) (hf : ∀ e, f e ≠ 0)
    (x : Fin 12) (hx : g12Outdegree f x = 4) (e : Fin 24)
    (he : g12.src e = x ∨ g12.dst e = x) : g12Outgoing f x e = 1 := by
  have hz : (∑ e : Fin 24, g12Incoming f x e) = 0 := by
    have h : g12Outdegree f x + ∑ e : Fin 24, g12Incoming f x e = 4 := by
      unfold g12Outdegree
      rw [← Finset.sum_add_distrib]
      simp_rw [g12_outgoing_incoming f hf x]
      exact g12_degree_four x
    omega
  have hi : g12Incoming f x e = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun (j : Fin 24) _ => Nat.zero_le (g12Incoming f x j))).mp hz
    exact h e (Finset.mem_univ e)
  have := g12_outgoing_incoming f hf x e
  simpa [hi, he] using this

theorem g12_adjacent_within_clique : ∀ x y : Fin 12, x ≠ y → x.val / 4 = y.val / 4 →
    ∃ e : Fin 24, (g12.src e = x ∧ g12.dst e = y) ∨
      (g12.src e = y ∧ g12.dst e = x) := by decide +kernel

theorem g12_sources_separated (f : Fin 24 → ZMod 3) (hf : ∀ e, f e ≠ 0)
    (x y : Fin 12) (hx : g12Outdegree f x = 4) (hy : g12Outdegree f y = 4)
    (hc : x.val / 4 = y.val / 4) : x = y := by
  by_contra xy
  obtain ⟨e, h⟩ := g12_adjacent_within_clique x y xy hc
  have ex : g12.src e = x ∨ g12.dst e = x := h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  have ey : g12.src e = y ∨ g12.dst e = y := h.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
  have ox := g12_source_outgoing f hf x hx e ex
  have oy := g12_source_outgoing f hf y hy e ey
  rcases h with ⟨he1,he2⟩ | ⟨he1,he2⟩ <;>
    rcases g12_zMod3_cases (f e) (hf e) with hv | hv <;>
    simp [g12Outgoing, he1, he2, hv, xy, Ne.symm xy,
      show (1 : ZMod 3) ≠ -1 by decide, show (-1 : ZMod 3) ≠ 1 by decide] at ox oy

theorem g12_not_Z3_connected : ¬ ∃ f : Fin 24 → ZMod 3,
    (∀ e, f e ≠ 0) ∧ (∀ x, divAt g12 f x = 1) := by
  rintro ⟨f,hf,hd⟩
  let S : Finset (Fin 12) := Finset.univ.filter fun x => g12Outdegree f x = 4
  have hS : S.card ≤ 3 := by
    let map : Fin 12 → Fin 3 := fun x => ⟨x.val / 4, by omega⟩
    have hinj : Set.InjOn map S := by
      intro x hx y hy hxy
      have hx' : g12Outdegree f x = 4 := (Finset.mem_filter.mp hx).2
      have hy' : g12Outdegree f y = 4 := (Finset.mem_filter.mp hy).2
      exact g12_sources_separated f hf x y hx' hy' (congrArg Fin.val hxy)
    have h := Finset.card_le_card_of_injOn map (fun x _ => Finset.mem_univ (map x)) hinj
    simpa using h
  have heq (x : Fin 12) : g12Outdegree f x = 1 + (if x ∈ S then 3 else 0) := by
    rcases g12_outdegree_cases f hf x (hd x) with h | h <;> simp [S,h]
  have ht := g12_total_outdegree f hf
  simp_rw [heq] at ht
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at ht
  simp at ht
  omega

end G12

section G12Cut

def g12Pairs : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7),
   (8,9),(8,10),(8,11),(9,10),(9,11),(10,11),(0,4),(1,5),(6,8),(7,9),(10,2),(11,3)]

def maskCut (m : ℕ) : ℕ :=
  (g12Pairs.filter fun e => m.testBit e.1 != m.testBit e.2).length

theorem g12Pairs_exact : (List.finRange 24).map (fun e => ((g12.src e).val,(g12.dst e).val)) = g12Pairs := by decide

theorem bitVector_mask (n : ℕ) (b : Fin n → Bool) :
    ∃ m : ℕ, m < 2^n ∧ ∀ i : Fin n, m.testBit i.val = b i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,hm,hb⟩ := ih (fun i => b i.succ)
    refine ⟨Nat.bit (b 0) m, ?_, ?_⟩
    · rw [pow_succ]
      cases b 0 <;> simp [Nat.bit] <;> omega
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Nat.testBit_bit_zero (b 0) m
      · change (Nat.bit (b 0) m).testBit (j.val + 1) = b j.succ
        rw [Nat.testBit_bit_succ]
        exact hb j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem g12_mask_cut_table : (List.range 4096).all (fun m => decide (maskCut m = 0 ∨ 4 ≤ maskCut m)) = true := by
  decide +kernel

theorem g12_mask_cut_bound (m : Fin 4096) : maskCut m.val = 0 ∨ 4 ≤ maskCut m.val := by
  have h := List.all_eq_true.mp g12_mask_cut_table m.val (List.mem_range.mpr m.isLt)
  exact of_decide_eq_true h

theorem g12_fourEdgeConnected : FourEdgeConnected g12 := by
  intro S hn
  obtain ⟨m,hm,hb⟩ := bitVector_mask 12 (fun x => decide (x ∈ S))
  have h : maskCut m = (cutEdges g12 S).card := by
    unfold maskCut cutEdges
    rw [← g12Pairs_exact, List.filter_map, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 24).filter _)]
    congr 1
    ext e
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Finset.mem_filter, Finset.mem_univ, Function.comp_apply]
    rw [hb (g12.src e), hb (g12.dst e)]
    by_cases h1 : g12.src e ∈ S <;> by_cases h2 : g12.dst e ∈ S <;> simp [h1,h2]
  have hg := g12_mask_cut_bound ⟨m,hm⟩
  change maskCut m = 0 ∨ 4 ≤ maskCut m at hg
  rw [h] at hg
  exact hg.resolve_left (Finset.card_ne_zero.mpr hn)

end G12Cut

def g12Flow2 : Fin 24 → ℤ :=
  ![-1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1,1,1,-1,-1,1,-1,1]

theorem g12_nz2 : IsNZFlow g12 2 g12Flow2 := by
  constructor
  · intro x
    fin_cases x <;> decide
  · intro e
    fin_cases e <;> decide

section Hub

/-- All twelve ports are protected from subdivision on the core side;
    each spoke itself has a degree-two midpoint. -/
abbrev HubV := Fin 12 ⊕ (Fin 12 ⊕ Unit)
abbrev HubE := Fin 24 ⊕ (Fin 12 ⊕ Fin 12)

def hubGraph : MultiGraph HubV HubE where
  src := Sum.elim (fun e => .inl (g12.src e))
    (Sum.elim (fun _ => .inr (.inr ())) (fun v => .inr (.inl v)))
  dst := Sum.elim (fun e => .inl (g12.dst e))
    (Sum.elim (fun v => .inr (.inl v)) (fun v => .inl v))

def spokeFlow (a : Fin 24 → ℤ) (b : Fin 12 → ℤ) : HubE → ℤ :=
  Sum.elim a (Sum.elim b b)

def hardPort : Fin 12 → ℤ := ![-2,1,1,1,-2,1,1,1,1,-2,1,-2]
def cheapRoute : Fin 24 → ℤ :=
  ![-1,-1,0,0,0,0,-1,-1,0,0,0,0,1,0,0,0,0,1,0,0,0,1,0,-1]
def tightRoute : Fin 24 → ℤ :=
  ![-3,1,-2,-2,2,-2,1,-3,2,2,-2,2,-1,2,-2,-2,2,3,2,-2,-2,3,-2,1]
def easyRoute (i : Fin 24) : ℤ := if i.val < 18 then g12Flow2 i else 2 * g12Flow2 i
def easyPort := divAt g12 easyRoute

theorem spoke_balance (a : Fin 24 → ℤ) (b : Fin 12 → ℤ) (v : Fin 12) :
    divAt hubGraph (spokeFlow a b) (.inl v) = divAt g12 a v - b v := by
  simp [divAt,hubGraph,spokeFlow,Fintype.sum_sum_type,sub_add_eq_sub_sub]

theorem spoke_kirchhoff (a : Fin 24 → ℤ) (b : Fin 12 → ℤ) (h : divAt g12 a = b) :
    IsKirchhoffFlow hubGraph (spokeFlow a b) := by
  have h0 : ∑ v, b v = 0 := h ▸ div_zero_total g12 a
  rintro (v|v|u)
  · rw [spoke_balance,h,sub_self]
  · simp [divAt,hubGraph,spokeFlow,Fintype.sum_sum_type]
  · cases u; simp [divAt,hubGraph,spokeFlow,Fintype.sum_sum_type,h0]

theorem hub_core_protected (e : Fin 24) : ¬ InSmallCut hubGraph (.inl e) := by
  rintro ⟨S,he,hc⟩
  let T := Finset.univ.filter fun x : Fin 12 => (Sum.inl x : HubV) ∈ S
  have mem (i : Fin 24) : i ∈ cutEdges g12 T ↔ Sum.inl i ∈ cutEdges hubGraph S := by
    simp only [cutEdges, Finset.mem_filter, T, Finset.mem_univ, true_and]; rfl
  have h := g12_fourEdgeConnected T ⟨e, (mem e).mpr he⟩
  have le : (cutEdges g12 T).card ≤ (cutEdges hubGraph S).card := Finset.card_le_card_of_injOn (Sum.inl : Fin 24 → HubE)
    (show Set.MapsTo (Sum.inl : Fin 24 → HubE) (↑(cutEdges g12 T)) (↑(cutEdges hubGraph S)) from
      fun i hi => (mem i).mp hi) Sum.inl_injective.injOn
  omega

theorem hardPort_congestion_one :
    divAt g12 cheapRoute = hardPort ∧ ∀ i, |cheapRoute i| ≤ 1 := by
  constructor
  · funext v; fin_cases v <;> decide
  · intro i; fin_cases i <;> decide

theorem hardPort_no_two :
    ¬ ∃ a : Fin 24 → ℤ, divAt g12 a = hardPort ∧ ∀ i, 1 ≤ |a i| ∧ |a i| ≤ 2 := by
  rintro ⟨a,ha,hb⟩
  apply g12_not_Z3_connected
  refine ⟨fun e => (a e : ZMod 3), ?_, ?_⟩
  · intro e he
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd (a e) 3).mp he
    have := hb e; rw [abs_eq_max_neg] at this
    norm_num at d
    omega
  · intro x
    have hx : (hardPort x : ZMod 3) = 1 := by fin_cases x <;> decide
    rw [← ha] at hx
    simpa [divAt, Int.cast_sum] using hx

theorem hardPort_no_localized_lift (f : HubE → ℤ)
    (hb : ∀ v, f (.inr (.inr v)) = hardPort v) : ¬ Localized hubGraph f := by
  intro h
  apply hardPort_no_two
  refine ⟨fun e => f (.inl e),?_,fun e => ⟨(h.1.2 _).1,h.2 _ (hub_core_protected e)⟩⟩
  funext v
  have he := h.1.1 (.inl v)
  simp [divAt,hubGraph,Fintype.sum_sum_type,hb,sub_add_eq_sub_sub] at he
  exact sub_eq_zero.mp he

theorem hub_hard_ordinary : IsNZFlow hubGraph 4 (spokeFlow tightRoute hardPort) := by
  refine ⟨spoke_kirchhoff _ _ (by funext v; fin_cases v <;> decide), ?_⟩
  rintro (i|i|i) <;> fin_cases i <;> decide

theorem hub_easy_three : IsNZFlow hubGraph 3 (spokeFlow easyRoute easyPort) := by
  refine ⟨spoke_kirchhoff _ _ rfl, ?_⟩
  rintro (i|i|i) <;> fin_cases i <;> decide

theorem hub_localized : Localized hubGraph (spokeFlow easyRoute easyPort) := by
  exact ⟨⟨hub_easy_three.1,fun e => by have := hub_easy_three.2 e; omega⟩,
    fun e _ => by have := hub_easy_three.2 e; omega⟩

end Hub

omit [Fintype V] in
theorem nz_bridgeless {G : MultiGraph V E} {k : ℕ} {f : E → ℤ}
    (h : IsNZFlow G k f) : Bridgeless G := by
  classical
  intro S hs
  by_contra! h2
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp (show (cutEdges G S).card = 1 by
    have := Finset.card_pos.mpr hs; omega)
  have hz := flux_sum G f S
  simp_rw [show ∀ v, divAt G f v = 0 from h.1] at hz
  rw [Finset.sum_const_zero, Finset.sum_eq_single_of_mem e (Finset.mem_univ _)] at hz
  · have hm : e ∈ cutEdges G S := by simp [he]
    have := (h.2 e).1; rw [abs_eq_max_neg] at this
    simp only [cutEdges, Finset.mem_filter] at hm
    unfold fluxTerm at hz
    split_ifs at hz <;> first | omega | tauto
  · intro i _ hi
    have hn : i ∉ cutEdges G S := by simp [he,hi]
    simp [cutEdges] at hn
    simp [fluxTerm,hn]

theorem hub_bridgeless : Bridgeless hubGraph := nz_bridgeless hub_easy_three

theorem spoke_two_cut (v : Fin 12) :
    cutEdges hubGraph {Sum.inr (.inl v)} =
    {Sum.inr (.inl v),Sum.inr (.inr v)} := by
  ext e
  rcases e with e|e|e <;> simp [cutEdges,hubGraph]

theorem hub_spokes_small (e : Fin 12 ⊕ Fin 12) : InSmallCut hubGraph (.inr e) := by
  rcases e with v|v <;> exact ⟨{.inr (.inl v)},by simp [spoke_two_cut],by simp [spoke_two_cut]⟩

theorem hub_lift_gap :
    Bridgeless hubGraph ∧ (∃ f, Localized hubGraph f) ∧
    (∃ f, IsNZFlow hubGraph 4 f ∧ ∀ v, f (.inr (.inr v)) = hardPort v) ∧
    ¬ ∃ f, Localized hubGraph f ∧ ∀ v, f (.inr (.inr v)) = hardPort v :=
  ⟨hub_bridgeless,⟨_,hub_localized⟩,⟨_,hub_hard_ordinary,fun _ => rfl⟩,
    fun ⟨f,hf,hb⟩ => hardPort_no_localized_lift f hb hf⟩

section DualHeight

variable {W : Type*}

/-- A directed edge difference of integral dual heights. -/
def heightTension (D : MultiGraph W E) (h : W → ℤ) (e : E) : ℤ :=
  h (D.dst e) - h (D.src e)

def heightMod3 (h : W → ℤ) (x : W) : ℤ := h x % 3
def heightSide (h : W → ℤ) (x : W) : Bool := decide (h x % 6 < 3)

omit [Fintype E] in
theorem mono_tension_eq_pm3 (D : MultiGraph W E) (h : W → ℤ) (e : E)
    (hb : 1 ≤ |heightTension D h e| ∧ |heightTension D h e| < 5)
    (hm : heightMod3 h (D.src e) = heightMod3 h (D.dst e)) :
    heightTension D h e = 3 ∨ heightTension D h e = -3 := by
  unfold heightMod3 at hm
  unfold heightTension at hb ⊢
  simp only [abs_lt] at hb
  rcases le_total 0 (h (D.dst e) - h (D.src e)) with hp | hp
  · rw [abs_of_nonneg hp] at hb
    omega
  · rw [abs_of_nonpos hp] at hb
    omega

omit [Fintype E] in
theorem mono_tension_bicolored (D : MultiGraph W E) (h : W → ℤ) (e : E)
    (hb : 1 ≤ |heightTension D h e| ∧ |heightTension D h e| < 5)
    (hm : heightMod3 h (D.src e) = heightMod3 h (D.dst e)) :
    heightSide h (D.src e) ≠ heightSide h (D.dst e) := by
  have hp := mono_tension_eq_pm3 D h e hb hm
  unfold heightTension at hp
  unfold heightSide
  intro hc
  have he : (h (D.src e) % 6 < 3) ↔ (h (D.dst e) % 6 < 3) := by
    exact decide_eq_decide.mp hc
  rcases hp with hp | hp <;> omega

omit [Fintype E] in
theorem protected_tension_proper (D : MultiGraph W E) (h : W → ℤ) (e : E)
    (hb : 1 ≤ |heightTension D h e| ∧ |heightTension D h e| ≤ 2) :
    heightMod3 h (D.src e) ≠ heightMod3 h (D.dst e) := by
  intro hm
  have hs : |heightTension D h e| < 5 := by omega
  rcases mono_tension_eq_pm3 D h e ⟨hb.1, hs⟩ hm with he | he <;>
    rw [he] at hb <;> norm_num at hb

/-- Undirected monochromatic adjacency induced by a bounded tension. -/
def MonoAdj (D : MultiGraph W E) (h : W → ℤ) (a b : W) : Prop :=
  ∃ e : E, ((D.src e = a ∧ D.dst e = b) ∨ (D.src e = b ∧ D.dst e = a)) ∧
    heightMod3 h (D.src e) = heightMod3 h (D.dst e)

omit [Fintype E] in
theorem mono_adj_bicolored (D : MultiGraph W E) (h : W → ℤ)
    (hb : ∀ e : E, 1 ≤ |heightTension D h e| ∧ |heightTension D h e| < 5)
    {a b : W} (ha : MonoAdj D h a b) : heightSide h a ≠ heightSide h b := by
  obtain ⟨e, he, hm⟩ := ha
  have hs := mono_tension_bicolored D h e (hb e) hm
  rcases he with ⟨he1,he2⟩ | ⟨he1,he2⟩
  · rwa [he1,he2] at hs
  · rw [he1,he2] at hs
    exact Ne.symm hs

omit [Fintype E] in
theorem mono_triangle_impossible (D : MultiGraph W E) (h : W → ℤ)
    (hb : ∀ e : E, 1 ≤ |heightTension D h e| ∧ |heightTension D h e| < 5)
    (a b c : W) (hab : MonoAdj D h a b) (hbc : MonoAdj D h b c) :
    ¬ MonoAdj D h c a := by
  intro hca
  have h1 := mono_adj_bicolored D h hb hab
  have h2 := mono_adj_bicolored D h hb hbc
  have h3 := mono_adj_bicolored D h hb hca
  cases ha : heightSide h a <;> cases hb' : heightSide h b <;>
    cases hc : heightSide h c <;> simp_all

/-- Signed traversal of a dual edge. True follows the stored orientation. -/
def walkSrc (D : MultiGraph W E) (s : E × Bool) : W :=
  if s.2 then D.src s.1 else D.dst s.1

def walkDst (D : MultiGraph W E) (s : E × Bool) : W :=
  if s.2 then D.dst s.1 else D.src s.1

def walkSign (s : E × Bool) : ℤ := if s.2 then 1 else -1

/-- A signed edge list with prescribed initial and terminal vertices. -/
inductive SignedWalk (D : MultiGraph W E) : W → W → List (E × Bool) → Prop
| nil (a : W) : SignedWalk D a a []
| cons (s : E × Bool) {b : W} {l : List (E × Bool)}
    (hs : SignedWalk D (walkDst D s) b l) :
    SignedWalk D (walkSrc D s) b (s :: l)

omit [Fintype E] in
theorem walk_tension_step (D : MultiGraph W E) (h : W → ℤ) (s : E × Bool) :
    walkSign s * heightTension D h s.1 = h (walkDst D s) - h (walkSrc D s) := by
  rcases s with ⟨e,b⟩
  cases b <;> simp [walkSign,heightTension,walkDst,walkSrc]

omit [Fintype E] in
theorem walk_tension_telescope (D : MultiGraph W E) (h : W → ℤ)
    {a b : W} {l : List (E × Bool)} (hw : SignedWalk D a b l) :
    (l.map fun s => walkSign s * heightTension D h s.1).sum = h b - h a := by
  induction hw with
  | nil => simp
  | cons s hs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [walk_tension_step,ih]
    ring

variable [DecidableEq E]

/-- Signed multiplicity in an oriented boundary list. -/
def signedMultiplicity (l : List (E × Bool)) (e : E) : ℤ :=
  (l.map fun s => if s.1 = e then walkSign s else 0).sum

theorem signedMultiplicity_weighted (l : List (E × Bool)) (f : E → ℤ) :
    (∑ e : E, signedMultiplicity l e * f e) =
      (l.map fun s => walkSign s * f s.1).sum := by
  induction l with
  | nil => simp [signedMultiplicity]
  | cons s l ih =>
    simp only [signedMultiplicity,List.map_cons,List.sum_cons] at ih ⊢
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib,ih]
    congr 1
    simp [ite_mul]

/-- Conditional planar-duality interface: for each primal vertex a closed
signed dual edge walk has exactly the primal signed incidence vector.
No assertion of existence for a planar embedding is built into the type. -/
def FaceIncidence (G : MultiGraph V E) (D : MultiGraph W E) : Prop :=
  ∀ x : V, ∃ a : W, ∃ l : List (E × Bool), SignedWalk D a a l ∧
    ∀ e : E, signedMultiplicity l e =
      (if G.src e = x then 1 else 0) - (if G.dst e = x then 1 else 0)

omit [Fintype V] in
theorem dual_height_is_flow (G : MultiGraph V E) (D : MultiGraph W E)
    (hc : FaceIncidence G D) (h : W → ℤ) : IsKirchhoffFlow G (heightTension D h) := by
  intro x
  obtain ⟨a,l,hw,hm⟩ := hc x
  have ht := walk_tension_telescope D h hw
  have hf := signedMultiplicity_weighted l (heightTension D h)
  rw [ht,sub_self] at hf
  simp_rw [hm,sub_mul] at hf
  rw [Finset.sum_sub_distrib] at hf
  simpa [divAt,ite_mul] using hf

omit [Fintype V] in
theorem dual_height_localized (G : MultiGraph V E) (D : MultiGraph W E)
    (hc : FaceIncidence G D) (h : W → ℤ)
    (hb : ∀ e : E, 1 ≤ |heightTension D h e| ∧ |heightTension D h e| < 5)
    (hp : ∀ e : E, ¬ InSmallCut G e → |heightTension D h e| ≤ 2) :
    Localized G (heightTension D h) :=
  ⟨⟨dual_height_is_flow G D hc h, hb⟩, hp⟩

/-- An edge between distinct endpoints that belongs to a dual triangle. -/
def DualTriangleEdge (D : MultiGraph W E) (e : E) : Prop :=
  D.src e ≠ D.dst e ∧ ∃ w : W, w ≠ D.src e ∧ w ≠ D.dst e ∧
    (∃ f : E, (D.src f = D.src e ∧ D.dst f = w) ∨
      (D.dst f = D.src e ∧ D.src f = w)) ∧
    (∃ f : E, (D.src f = D.dst e ∧ D.dst f = w) ∨
      (D.dst f = D.dst e ∧ D.src f = w))

omit [Fintype V] [DecidableEq E] in
/-- When the small-cut classification is supplied, every edge outside dual
triangles receives a proper mod-3 color. The hypothesis is explicit:
dual parallel edges, for example, must not be silently discarded. -/
theorem dual_height_nontriangle_proper (G : MultiGraph V E) (D : MultiGraph W E)
    (h : W → ℤ)
    (hc : ∀ e : E, InSmallCut G e → DualTriangleEdge D e)
    (hf : Localized G (heightTension D h))
    (e : E) (he : ¬ DualTriangleEdge D e) :
    heightMod3 h (D.src e) ≠ heightMod3 h (D.dst e) := by
  have hp : ¬ InSmallCut G e := fun hs => he (hc e hs)
  exact protected_tension_proper D h e ⟨(hf.1.2 e).1,hf.2 e hp⟩

omit [Fintype V] in
/-- A proper 3-coloring by 0,1,2 suffices whenever the face-incidence
certificate is available. Only the explicit duality interface is assumed. -/
theorem dual_proper_threeColor_localized (G : MultiGraph V E) (D : MultiGraph W E)
    (hc : FaceIncidence G D) (c : W → Fin 3)
    (hp : ∀ e : E, c (D.src e) ≠ c (D.dst e)) :
    Localized G (heightTension D fun x => (c x).val) := by
  apply dual_height_localized G D hc
  · intro e
    have hn := hp e
    have hne : (c (D.src e)).val ≠ (c (D.dst e)).val := fun he => hn (Fin.ext he)
    have hs := (c (D.src e)).isLt
    have ht := (c (D.dst e)).isLt
    unfold heightTension
    rcases le_total ((c (D.src e)).val : ℤ) ((c (D.dst e)).val : ℤ) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      omega
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      omega
  · intro e _
    have hs := (c (D.src e)).isLt
    have ht := (c (D.dst e)).isLt
    change |((c (D.dst e)).val : ℤ) - ((c (D.src e)).val : ℤ)| ≤ 2
    rw [abs_le]
    omega

end DualHeight

open scoped BigOperators
open Finset

/-- Four protected parallel edges, and n two-edge paths.  Core edges point
    from 1 to 0, while all paths point from 0 to 1. -/
abbrev MixedLiftV (n : ℕ) := Fin 2 ⊕ Fin n
abbrev MixedLiftE (n : ℕ) := Fin 4 ⊕ (Fin n ⊕ Fin n)
abbrev MixedContractV (n : ℕ) := Unit ⊕ Fin n
abbrev MixedContractE (n : ℕ) := Fin n ⊕ Fin n

def mixedLiftGraph (n : ℕ) : MultiGraph (MixedLiftV n) (MixedLiftE n) where
  src
    | .inl _ => .inl 1
    | .inr (.inl _) => .inl 0
    | .inr (.inr i) => .inr i
  dst
    | .inl _ => .inl 0
    | .inr (.inl i) => .inr i
    | .inr (.inr _) => .inl 1

/-- The contract graph drops the four internal edges and identifies the
    two distinct endpoints. -/
def mixedContractGraph (n : ℕ) : MultiGraph (MixedContractV n) (MixedContractE n) where
  src
    | .inl _ => .inl ()
    | .inr i => .inr i
  dst
    | .inl i => .inr i
    | .inr _ => .inl ()

def mixedContractVertex {n : ℕ} : MixedLiftV n → MixedContractV n
  | .inl _ => .inl ()
  | .inr i => .inr i

theorem mixed_contract_src (n : ℕ) (e : MixedContractE n) :
    (mixedContractGraph n).src e =
      mixedContractVertex ((mixedLiftGraph n).src (.inr e)) := by
  cases e <;> rfl

theorem mixed_contract_dst (n : ℕ) (e : MixedContractE n) :
    (mixedContractGraph n).dst e =
      mixedContractVertex ((mixedLiftGraph n).dst (.inr e)) := by
  cases e <;> rfl

theorem mixed_core_contracts (n : ℕ) (e : Fin 4) :
    mixedContractVertex ((mixedLiftGraph n).src (.inl e)) =
      mixedContractVertex ((mixedLiftGraph n).dst (.inl e)) := rfl


theorem mixed_card_filter_sum {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ a : A, if p a then 1 else 0 := by
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

theorem mixed_contract_cut_card (n : ℕ) (S : Finset (MixedContractV n)) :
    (cutEdges (mixedContractGraph n) S).card =
      2 * (univ.filter (fun i : Fin n => ¬(Sum.inl () ∈ S ↔ Sum.inr i ∈ S))).card := by
  unfold cutEdges
  rw [mixed_card_filter_sum,Fintype.sum_sum_type]
  change (∑ i : Fin n, if ¬(Sum.inl () ∈ S ↔ Sum.inr i ∈ S) then 1 else 0) +
    (∑ i : Fin n, if ¬(Sum.inr i ∈ S ↔ Sum.inl () ∈ S) then 1 else 0) = _
  rw [←mixed_card_filter_sum (fun i : Fin n => ¬(Sum.inl () ∈ S ↔ Sum.inr i ∈ S)),
    ←mixed_card_filter_sum (fun i : Fin n => ¬(Sum.inr i ∈ S ↔ Sum.inl () ∈ S))]
  have heq : (univ.filter (fun i : Fin n => ¬(Sum.inr i ∈ S ↔ Sum.inl () ∈ S))) =
      univ.filter (fun i : Fin n => ¬(Sum.inl () ∈ S ↔ Sum.inr i ∈ S)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  rw [heq]
  omega

theorem mixed_contract_bridgeless (n : ℕ) : Bridgeless (mixedContractGraph n) := by
  intro S hs
  have hp : 0 < (cutEdges (mixedContractGraph n) S).card := Finset.card_pos.mpr hs
  rw [mixed_contract_cut_card] at hp ⊢
  omega

/-- Every cut count splits into the four possible core crossings and one
    contribution for each leg of each length-two path. -/
theorem mixed_cut_card (n : ℕ) (S : Finset (MixedLiftV n)) :
    (cutEdges (mixedLiftGraph n) S).card =
      (if ¬(Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S) then 4 else 0) +
      (univ.filter (fun i : Fin n => ¬(Sum.inl 0 ∈ S ↔ Sum.inr i ∈ S))).card +
      (univ.filter (fun i : Fin n => ¬(Sum.inr i ∈ S ↔ Sum.inl 1 ∈ S))).card := by
  unfold cutEdges
  rw [mixed_card_filter_sum,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ _i : Fin 4, if ¬(Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S) then 1 else 0) +
    ((∑ i : Fin n, if ¬(Sum.inl 0 ∈ S ↔ Sum.inr i ∈ S) then 1 else 0) +
      (∑ i : Fin n, if ¬(Sum.inr i ∈ S ↔ Sum.inl 1 ∈ S) then 1 else 0)) = _
  rw [←mixed_card_filter_sum (fun i : Fin n => ¬(Sum.inl 0 ∈ S ↔ Sum.inr i ∈ S)),
    ←mixed_card_filter_sum (fun i : Fin n => ¬(Sum.inr i ∈ S ↔ Sum.inl 1 ∈ S))]
  by_cases h : ¬(Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S) <;> simp [h,add_assoc]

theorem mixed_cut_separates (n : ℕ) (S : Finset (MixedLiftV n))
    (h : ¬(Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S)) :
    (cutEdges (mixedLiftGraph n) S).card = 4+n := by
  rw [mixed_cut_card]
  simp only [h]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n))) (fun i => Sum.inr i ∈ S)
  by_cases h0 : Sum.inl 0 ∈ S <;> by_cases h1 : Sum.inl 1 ∈ S <;>
    simp [h0,h1] at h ⊢
  all_goals simp at hpart
  all_goals omega

theorem mixed_cut_same (n : ℕ) (S : Finset (MixedLiftV n))
    (h : Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S) :
    (cutEdges (mixedLiftGraph n) S).card =
      2 * (univ.filter (fun i : Fin n => ¬(Sum.inl 0 ∈ S ↔ Sum.inr i ∈ S))).card := by
  rw [mixed_cut_card]
  have heq : (univ.filter (fun i : Fin n => ¬(Sum.inr i ∈ S ↔ Sum.inl 1 ∈ S))) =
      univ.filter (fun i : Fin n => ¬(Sum.inl 0 ∈ S ↔ Sum.inr i ∈ S)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  rw [heq]
  simp [h]
  omega

theorem mixed_bridgeless (n : ℕ) : Bridgeless (mixedLiftGraph n) := by
  intro S hs
  have hp : 0 < (cutEdges (mixedLiftGraph n) S).card := Finset.card_pos.mpr hs
  by_cases h : Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S
  · rw [mixed_cut_same n S h] at hp ⊢
    omega
  · rw [mixed_cut_separates n S h]
    omega

theorem mixed_core_protected (n : ℕ) (e : Fin 4) :
    ¬ InSmallCut (mixedLiftGraph n) (.inl e) := by
  rintro ⟨S,he,hcard⟩
  have h : ¬(Sum.inl 1 ∈ S ↔ Sum.inl 0 ∈ S) := by
    exact (Finset.mem_filter.mp he).2
  rw [mixed_cut_separates n S h] at hcard
  omega

theorem mixed_mid_cut (n : ℕ) (i : Fin n) :
    cutEdges (mixedLiftGraph n) {Sum.inr i} =
      ({Sum.inr (Sum.inl i),Sum.inr (Sum.inr i)} : Finset (MixedLiftE n)) := by
  ext e
  cases e with
  | inl e => simp [cutEdges,mixedLiftGraph]
  | inr p => cases p <;> simp [cutEdges,mixedLiftGraph,eq_comm]

theorem mixed_mid_cut_card (n : ℕ) (i : Fin n) :
    (cutEdges (mixedLiftGraph n) {Sum.inr i}).card = 2 := by
  rw [mixed_mid_cut]
  simp

theorem mixed_outside_small (n : ℕ) (e : MixedContractE n) :
    InSmallCut (mixedLiftGraph n) (.inr e) := by
  cases e with
  | inl i =>
    refine ⟨{Sum.inr i},?_,?_⟩
    · rw [mixed_mid_cut]; simp
    · rw [mixed_mid_cut_card]; decide
  | inr i =>
    refine ⟨{Sum.inr i},?_,?_⟩
    · rw [mixed_mid_cut]; simp
    · rw [mixed_mid_cut_card]; decide

/-- Signed divergence at the two core vertices and the individual middle
    vertex. These identities retain arbitrary integer current values. -/
theorem mixed_div_zero (n : ℕ) (f : MixedLiftE n → ℤ) :
    divAt (mixedLiftGraph n) f (.inl 0) =
      (∑ i : Fin n, f (.inr (.inl i))) - ∑ e : Fin 4, f (.inl e) := by
  simp [divAt,mixedLiftGraph,Fintype.sum_sum_type]

theorem mixed_div_one (n : ℕ) (f : MixedLiftE n → ℤ) :
    divAt (mixedLiftGraph n) f (.inl 1) =
      (∑ e : Fin 4, f (.inl e)) - ∑ i : Fin n, f (.inr (.inr i)) := by
  simp [divAt,mixedLiftGraph,Fintype.sum_sum_type]

theorem mixed_div_mid (n : ℕ) (f : MixedLiftE n → ℤ) (i : Fin n) :
    divAt (mixedLiftGraph n) f (.inr i) = f (.inr (.inr i)) - f (.inr (.inl i)) := by
  simp [divAt,mixedLiftGraph,Fintype.sum_sum_type]

/-- A balanced alternating choice on the paths has total load 0 or 1. -/
def mixedPathValue {n : ℕ} (i : Fin n) : ℤ :=
  if i.val % 2 = 0 then 1 else -1

theorem mixed_path_sum (n : ℕ) :
    (∑ i : Fin n, mixedPathValue i) = if n % 2 = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin n, mixedPathValue i.castSucc) =
        ∑ i : Fin n, mixedPathValue i := by rfl
    rw [hprev,ih]
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm with hm|hm
    · have hn : (n+1)%2 = 1 := by omega
      simp [mixedPathValue,hm,hn]
    · have hn : (n+1)%2 = 0 := by omega
      simp [mixedPathValue,hm,hn]

def mixedCoreValue (n : ℕ) (e : Fin 4) : ℤ :=
  if n % 2 = 0 then (![1,1,-1,-1] : Fin 4 → ℤ) e
  else (![1,1,1,-2] : Fin 4 → ℤ) e

theorem mixed_core_sum (n : ℕ) :
    (∑ e : Fin 4, mixedCoreValue n e) = if n%2=0 then 0 else 1 := by
  by_cases h : n%2=0 <;> simp [mixedCoreValue,h,Fin.sum_univ_succ]

theorem mixed_path_bounds {n : ℕ} (i : Fin n) :
    1 ≤ |mixedPathValue i| ∧ |mixedPathValue i| ≤ 2 := by
  unfold mixedPathValue
  split_ifs <;> norm_num

theorem mixed_core_bounds (n : ℕ) (e : Fin 4) :
    1 ≤ |mixedCoreValue n e| ∧ |mixedCoreValue n e| ≤ 2 := by
  unfold mixedCoreValue
  split_ifs <;> fin_cases e <;> norm_num

def mixedExampleFlow (n : ℕ) : MixedLiftE n → ℤ
  | .inl e => mixedCoreValue n e
  | .inr (.inl i) => mixedPathValue i
  | .inr (.inr i) => mixedPathValue i

theorem mixed_example_bounds (n : ℕ) (e : MixedLiftE n) :
    1 ≤ |mixedExampleFlow n e| ∧ |mixedExampleFlow n e| ≤ 2 := by
  cases e with
  | inl i => exact mixed_core_bounds n i
  | inr e => cases e <;> exact mixed_path_bounds _

theorem mixed_example_localized (n : ℕ) :
    Localized (mixedLiftGraph n) (mixedExampleFlow n) := by
  refine ⟨⟨?_,?_⟩,fun e _ => (mixed_example_bounds n e).2⟩
  · intro v
    cases v with
    | inl i =>
      fin_cases i
      · change divAt (mixedLiftGraph n) (mixedExampleFlow n) (.inl 0) = 0
        rw [mixed_div_zero]
        simp [mixedExampleFlow,mixed_path_sum,mixed_core_sum]
      · change divAt (mixedLiftGraph n) (mixedExampleFlow n) (.inl 1) = 0
        rw [mixed_div_one]
        simp [mixedExampleFlow,mixed_path_sum,mixed_core_sum]
    | inr i =>
      rw [mixed_div_mid]
      simp [mixedExampleFlow]
  · intro e
    have h := mixed_example_bounds n e
    refine ⟨h.1,?_⟩
    norm_num
    omega

/-- The constant two-current on every outer leg becomes a perfectly
    valid localized integer five-flow after contraction. -/
def mixedContractFlow (n : ℕ) : MixedContractE n → ℤ := fun _ => 2

theorem mixed_contractFlow_localized (n : ℕ) :
    Localized (mixedContractGraph n) (mixedContractFlow n) := by
  refine ⟨⟨?_,fun _ => by norm_num [mixedContractFlow]⟩,fun _ _ => by norm_num [mixedContractFlow]⟩
  intro v
  cases v with
  | inl u =>
    cases u
    simp [divAt,mixedContractGraph,mixedContractFlow,Fintype.sum_sum_type]
  | inr i =>
    simp [divAt,mixedContractGraph,mixedContractFlow,Fintype.sum_sum_type]

/-- A localized lift of the perfectly valid contracted flow would have
    core capacity at most 8, but total outer load 2n. -/
theorem mixed_no_localized_lift (n : ℕ) (hn : 5 ≤ n) :
    ¬ ∃ f : MixedLiftE n → ℤ, Localized (mixedLiftGraph n) f ∧
      ∀ e : MixedContractE n, f (.inr e) = mixedContractFlow n e := by
  rintro ⟨f,hf,hout⟩
  have hdiv := hf.1.1 (.inl 0)
  rw [mixed_div_zero] at hdiv
  have hload : (∑ i : Fin n, f (.inr (.inl i))) = 2*(n:ℤ) := by
    simp [hout,mixedContractFlow,mul_comm]
  have hcap : (∑ i : Fin 4, f (.inl i)) ≤ (8:ℤ) := by
    calc
      _ ≤ ∑ _i : Fin 4, (2:ℤ) := Finset.sum_le_sum
        (fun i _ => (abs_le.mp (hf.2 _ (mixed_core_protected n i))).2)
      _ = _ := by norm_num
  have hn' : (5:ℤ) ≤ n := by exact_mod_cast hn
  omega

theorem mixed_non_decomposable (n : ℕ) (hn : 5 ≤ n) :
    Bridgeless (mixedLiftGraph n) ∧
    (∃ f, Localized (mixedLiftGraph n) f) ∧
    Localized (mixedContractGraph n) (mixedContractFlow n) ∧
    (¬ ∃ f : MixedLiftE n → ℤ, Localized (mixedLiftGraph n) f ∧
      ∀ e : MixedContractE n, f (.inr e) = mixedContractFlow n e) :=
  ⟨mixed_bridgeless n,⟨mixedExampleFlow n,mixed_example_localized n⟩,
    mixed_contractFlow_localized n,mixed_no_localized_lift n hn⟩

/-- The load threshold for the prescribed two-current is sharp. The following
    five bounded assignments realize loads 0,2,4,6,8 respectively. -/
def mixedSmallCore (n : ℕ) : Fin 4 → ℤ :=
  match n with
  | 0 => ![1,1,-1,-1]
  | 1 => ![1,1,1,-1]
  | 2 => ![1,1,1,1]
  | 3 => ![2,2,1,1]
  | _ => ![2,2,2,2]

def mixedSmallLift (n : ℕ) : MixedLiftE n → ℤ
  | .inl e => mixedSmallCore n e
  | .inr _ => 2

theorem mixed_small_lift (n : ℕ) (hn : n ≤ 4) :
    ∃ f : MixedLiftE n → ℤ, Localized (mixedLiftGraph n) f ∧
      ∀ e : MixedContractE n, f (.inr e) = mixedContractFlow n e := by
  refine ⟨mixedSmallLift n,?_,fun _ => rfl⟩
  have hb : ∀ e : MixedLiftE n, 1 ≤ |mixedSmallLift n e| ∧ |mixedSmallLift n e| ≤ 2 := by
    interval_cases n <;> decide
  refine ⟨⟨?_,fun e => ⟨(hb e).1,(lt_of_le_of_lt (hb e).2 (by norm_num))⟩⟩,
    fun e _ => (hb e).2⟩
  unfold IsKirchhoffFlow
  interval_cases n <;> decide

theorem mixed_lift_iff_n_le_four (n : ℕ) :
    (∃ f : MixedLiftE n → ℤ, Localized (mixedLiftGraph n) f ∧
      ∀ e : MixedContractE n, f (.inr e) = mixedContractFlow n e) ↔ n ≤ 4 := by
  constructor
  · intro h
    by_contra hn
    exact mixed_no_localized_lift n (by omega) h
  · exact mixed_small_lift n

end NextRiemannChallenge.CampaignXXXI
