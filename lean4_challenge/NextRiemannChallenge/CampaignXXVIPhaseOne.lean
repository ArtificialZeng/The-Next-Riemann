module
/-
Author: Zijian Zeng
Affiliation: PhD in Computer Science, Institute of Computer Science and Digital Innovation, UCSI University, Kuala Lumpur, 56000, MALAYSIA
ORCID: 0000-0002-6038-5155
Email: ShawnZengAI@outlook.com
-/
public import NextRiemannChallenge.OptimalProofSystemSanity
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Ring
@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NextRiemannChallenge.CampaignXXVI

/-- Syntactic finite enumeration, not a polynomial-size circuit selector. -/
def gateCatalogue (n k : ℕ) : List (BoolGate (Fin n) k) :=
  List.ofFn BoolGate.input ++ [.const false, .const true] ++
    List.ofFn BoolGate.neg ++
    (List.ofFn fun i : Fin k => (List.ofFn fun j : Fin k => BoolGate.conj i j)).flatten ++
    (List.ofFn fun i : Fin k => (List.ofFn fun j : Fin k => BoolGate.disj i j)).flatten

theorem gateCatalogue_complete {n k : ℕ} (g : BoolGate (Fin n) k) :
    g ∈ gateCatalogue n k := by
  cases g <;> simp [gateCatalogue, List.mem_flatten]

def circuitCatalogue (n : ℕ) : (s : ℕ) → List (BoolCircuit (Fin n) s)
  | 0 => [.nil]
  | k+1 => (circuitCatalogue n k).flatMap fun c => (gateCatalogue n k).map (BoolCircuit.snoc c)

theorem circuitCatalogue_complete {n s : ℕ} (c : BoolCircuit (Fin n) s) :
    c ∈ circuitCatalogue n s := by
  induction c with
  | nil => simp [circuitCatalogue]
  | @snoc k c g ih =>
    exact List.mem_flatMap.mpr ⟨c,ih,List.mem_map.mpr ⟨g,gateCatalogue_complete g,rfl⟩⟩

def formulaConj : List Formula → Formula
  | [] => Formula.bot.neg
  | p::ps => (p.imp (formulaConj ps).neg).neg

def formulaDisj : List Formula → Formula
  | [] => .bot
  | p::ps => p.neg.imp (formulaDisj ps)

theorem formulaConj_eval (ps : List Formula) (v : ℕ → Prop) :
    (formulaConj ps).eval v ↔ ∀ p ∈ ps, p.eval v := by
  classical
  induction ps with
  | nil => simp [formulaConj, Formula.eval, Formula.neg]
  | cons p ps ih =>
    simp only [formulaConj, Formula.eval, Formula.neg, ih]
    constructor
    · intro h q hq
      have hh : p.eval v ∧ ∀ t ∈ ps, t.eval v := by tauto
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hh.1
      · exact hh.2 q hq
    · intro h
      have hp := h p List.mem_cons_self
      have hps : ∀ q∈ps,q.eval v := fun q hq => h q (List.mem_cons_of_mem _ hq)
      tauto

theorem formulaDisj_eval (ps : List Formula) (v : ℕ → Prop) :
    (formulaDisj ps).eval v ↔ ∃ p ∈ ps, p.eval v := by
  classical
  induction ps with
  | nil => simp [formulaDisj, Formula.eval]
  | cons p ps ih =>
    simp only [formulaDisj, Formula.eval, Formula.neg, ih]
    constructor
    · intro h
      by_cases hp : p.eval v
      · exact ⟨p,List.mem_cons_self,hp⟩
      · obtain ⟨q,hq,he⟩ := h hp
        exact ⟨q,List.mem_cons_of_mem _ hq,he⟩
    · rintro ⟨q,hq,hqe⟩ hp
      rcases List.mem_cons.mp hq with rfl | hq
      · exact False.elim (hp hqe)
      · exact ⟨q,hq,hqe⟩

def renameFormula (f : ℕ → ℕ) : Formula → Formula
  | .var i => .var (f i)
  | .bot => .bot
  | .imp p q => (renameFormula f p).imp (renameFormula f q)

theorem renameFormula_eval (f : ℕ → ℕ) (p : Formula) (v : ℕ → Prop) :
    (renameFormula f p).eval v ↔ p.eval (v ∘ f) := by
  induction p with
  | var => rfl
  | bot => rfl
  | imp p q ihp ihq => simp [renameFormula, Formula.eval, ihp, ihq]

def truthLiteral (i : ℕ) (b : Bool) : Formula :=
  if b then .var i else (Formula.var i).neg

theorem truthLiteral_eval (i : ℕ) (b : Bool) (v : ℕ → Prop) :
    (truthLiteral i b).eval v ↔ (v i ↔ b = true) := by
  cases b <;> simp [truthLiteral, Formula.eval, Formula.neg]

/-- One row fixes every input bit, all gate equations, and the designated output. -/
def rowEncoding {n s : ℕ} (c : BoolCircuit (Fin n) s) (out : Fin s)
    (x : Fin n → Bool) (b : Bool) : Formula :=
  formulaConj ((List.ofFn fun i : Fin n => truthLiteral i.val (x i)) ++
    c.tseitin ++ [truthLiteral (n + out.val) b])

theorem rowEncoding_eval {n s : ℕ} (c : BoolCircuit (Fin n) s) (out : Fin s)
    (x : Fin n → Bool) (b : Bool) (v : ℕ → Prop) :
    (rowEncoding c out x b).eval v ↔
      (∀ i : Fin n, v i.val ↔ x i = true) ∧
      (∀ p ∈ c.tseitin, p.eval v) ∧
      (v (n+out.val) ↔ b = true) := by
  rw [rowEncoding,formulaConj_eval]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i
      exact (truthLiteral_eval _ _ _).mp (h _
        (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
          (List.mem_ofFn.mpr ⟨i,rfl⟩))))))
    · intro p hp
      exact h p (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hp))))
    · exact (truthLiteral_eval _ _ _).mp (h _ (List.mem_append.mpr (Or.inr (by simp))))
  · rintro ⟨hx,hg,ho⟩ p hp
    simp only [List.mem_append,List.mem_ofFn,List.mem_singleton] at hp
    rcases hp with (⟨i,rfl⟩ | hg') | rfl
    · exact (truthLiteral_eval _ _ _).mpr (hx i)
    · exact hg p hg'
    · exact (truthLiteral_eval _ _ _).mpr ho

theorem rowEncoding_sound {n s : ℕ} (c : BoolCircuit (Fin n) s) (out : Fin s)
    (x : Fin n → Bool) (b : Bool) (v : ℕ → Prop)
    (h : (rowEncoding c out x b).eval v) :
    c.eval x out = b := by
  obtain ⟨hx,hgate,hout⟩ := (rowEncoding_eval c out x b v).mp h
  have hwire := tseitin_wire_iff c x v hx hgate out
  cases h : c.eval x out <;> cases b <;> simp_all

theorem rowEncoding_model {n s : ℕ} (c : BoolCircuit (Fin n) s) (out : Fin s)
    (x : Fin n → Bool) (b : Bool) (h : c.eval x out = b) :
    (rowEncoding c out x b).eval (tseitinModel c x) := by
  apply (rowEncoding_eval c out x b _).mpr
  refine ⟨tseitinModel_input c x, tseitinModel_satisfies c x, ?_⟩
  simpa [h] using tseitinModel_wire c x out

theorem formulaConj_bounded (ps : List Formula) (m : ℕ)
    (h : ∀ p ∈ ps, p.Bounded m) : (formulaConj ps).Bounded m := by
  induction ps with
  | nil => simp [formulaConj, Formula.Bounded, Formula.neg]
  | cons p ps ih =>
    simp only [formulaConj, Formula.neg, Formula.Bounded]
    exact ⟨⟨h p (by simp), ih (fun q hq => h q (List.mem_cons_of_mem _ hq)), trivial⟩, trivial⟩

theorem truthLiteral_bounded (i m : ℕ) (b : Bool) (h : i<m) :
    (truthLiteral i b).Bounded m := by
  cases b <;> simp [truthLiteral, Formula.neg, Formula.Bounded, h]

theorem rowEncoding_bounded {n s : ℕ} (c : BoolCircuit (Fin n) s) (out : Fin s)
    (x : Fin n → Bool) (b : Bool) : (rowEncoding c out x b).Bounded (n+s) := by
  apply formulaConj_bounded
  intro p hp
  simp only [List.mem_append,List.mem_ofFn,List.mem_singleton] at hp
  rcases hp with (⟨i,rfl⟩ | hc) | rfl
  · exact truthLiteral_bounded _ _ _ (by have := i.isLt; omega)
  · exact (tseitin_extendedFrege c).bounds.2 p hc
  · exact truthLiteral_bounded _ _ _ (by have := out.isLt; omega)

noncomputable def rowCode {n s : ℕ} (x : Fin n → Bool) (i : ℕ) : ℕ :=
  if hi : i<n+s then (Fintype.equivFin ((Fin n→Bool) × Fin (n+s)) (x,⟨i,hi⟩)).val else 0

theorem rowCode_inj {n s : ℕ} {x y : Fin n → Bool} {i j : ℕ}
    (hi : i<n+s) (hj : j<n+s)
    (h : rowCode (s:=s) x i = rowCode (s:=s) y j) : x=y ∧ i=j := by
  simp only [rowCode, hi,hj,dite_eq_left] at h
  have h' := (Fintype.equivFin ((Fin n→Bool) × Fin (n+s))).injective (Fin.ext h)
  exact ⟨congrArg Prod.fst h', congrArg (fun a => a.2.val) h'⟩

noncomputable def truthRows (n : ℕ) : List (Fin n → Bool) :=
  List.ofFn (Fintype.equivFin (Fin n → Bool)).symm

theorem truthRows_complete {n : ℕ} (x : Fin n → Bool) : x ∈ truthRows n := by
  simp only [truthRows,List.mem_ofFn]
  exact ⟨_, (Fintype.equivFin _).symm_apply_apply x⟩

noncomputable def fixedCircuitEncoding {n s : ℕ} (c : BoolCircuit (Fin n) s) (out : Fin s)
    (table : (Fin n → Bool) → Bool) : Formula :=
  formulaConj ((truthRows n).map fun x =>
    renameFormula (rowCode (s:=s) x) (rowEncoding c out x (table x)))

theorem fixedCircuitEncoding_sound {n s : ℕ} (c : BoolCircuit (Fin n) s) (out : Fin s)
    (table : (Fin n → Bool) → Bool) (v : ℕ → Prop)
    (h : (fixedCircuitEncoding c out table).eval v) :
    ∀ x, c.eval x out = table x := by
  intro x
  have hp := (formulaConj_eval _ v).mp h _ (List.mem_map.mpr ⟨x,truthRows_complete x,rfl⟩)
  exact rowEncoding_sound c out x (table x) _ ((renameFormula_eval _ _ v).mp hp)

noncomputable def circuitAllRowsModel {n s : ℕ} (c : BoolCircuit (Fin n) s)
    (m : ℕ) : Prop :=
  ∃ (x : Fin n → Bool) (i : ℕ), i<n+s ∧ rowCode (s:=s) x i=m ∧ tseitinModel c x i

theorem circuitAllRowsModel_agree {n s : ℕ} (c : BoolCircuit (Fin n) s)
    (x : Fin n → Bool) (i : ℕ) (hi : i<n+s) :
    circuitAllRowsModel c (rowCode (s:=s) x i) ↔ tseitinModel c x i := by
  constructor
  · rintro ⟨y,j,hj,he,h⟩
    obtain ⟨rfl,rfl⟩ := rowCode_inj hj hi he
    exact h
  · intro h
    exact ⟨x,i,hi,rfl,h⟩

theorem fixedCircuitEncoding_complete {n s : ℕ} (c : BoolCircuit (Fin n) s) (out : Fin s)
    (table : (Fin n → Bool) → Bool) (h : ∀ x, c.eval x out = table x) :
    (fixedCircuitEncoding c out table).eval (circuitAllRowsModel c) := by
  apply (formulaConj_eval _ _).mpr
  intro p hp
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
  apply (renameFormula_eval _ _ _).mpr
  exact (Formula.eval_congr (rowEncoding_bounded c out x _)
    (fun i hi => circuitAllRowsModel_agree c x i hi)).mpr
      (rowEncoding_model c out x _ (h x))

/-- Exact circuit lower-bound formula. Explicit catalogue expansion may be exponentially
larger than a compact one-hot selector encoding. No efficiency claim is made. -/
noncomputable def circuitExistenceFormula (n s : ℕ) (table : (Fin n → Bool) → Bool) : Formula :=
  formulaDisj ((circuitCatalogue n s).flatMap fun c =>
    List.ofFn fun out : Fin s => fixedCircuitEncoding c out table)

noncomputable def circuitLowerBoundFormula (n s : ℕ) (table : (Fin n → Bool) → Bool) : Formula :=
  (circuitExistenceFormula n s table).neg

theorem circuitExistenceFormula_iff (n s : ℕ) (table : (Fin n → Bool) → Bool) :
    (∃ v : ℕ → Prop, (circuitExistenceFormula n s table).eval v) ↔
      ∃ (c : BoolCircuit (Fin n) s) (out : Fin s), ∀ x, c.eval x out = table x := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨p,hp,he⟩ := (formulaDisj_eval _ v).mp hv
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp hp
    obtain ⟨out,rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨c,out,fixedCircuitEncoding_sound c out table v he⟩
  · rintro ⟨c,out,h⟩
    refine ⟨circuitAllRowsModel c,(formulaDisj_eval _ _).mpr ⟨_,?_,fixedCircuitEncoding_complete c out table h⟩⟩
    exact List.mem_flatMap.mpr ⟨c,circuitCatalogue_complete c,List.mem_ofFn.mpr ⟨out,rfl⟩⟩

theorem circuitLowerBoundFormula_iff (n s : ℕ) (table : (Fin n → Bool) → Bool) :
    (circuitLowerBoundFormula n s table).Tautology ↔
      ¬ ∃ (c : BoolCircuit (Fin n) s) (out : Fin s), ∀ x, c.eval x out = table x := by
  rw [← circuitExistenceFormula_iff]
  simp [circuitLowerBoundFormula,Formula.Tautology,Formula.neg,Formula.eval]

theorem circuitLowerBoundFormula_EFProof (n s : ℕ) (table : (Fin n → Bool) → Bool)
    (h : ¬ ∃ (c : BoolCircuit (Fin n) s) (out : Fin s), ∀ x, c.eval x out = table x) :
    ∃ Γ : List Formula, EFProof (circuitLowerBoundFormula n s table) Γ :=
  efrege_complete _ ((circuitLowerBoundFormula_iff n s table).mpr h)

def identityTable (x : Fin 1 → Bool) : Bool := x 0

def negationTable (x : Fin 1 → Bool) : Bool := !(x 0)

theorem identityTable_realizable :
    ∃ (c : BoolCircuit (Fin 1) 1) (out : Fin 1), ∀ x, c.eval x out = identityTable x := by
  refine ⟨.snoc .nil (.input 0),0,?_⟩
  intro x
  rfl

theorem negationTable_not_realizable :
    ¬ ∃ (c : BoolCircuit (Fin 1) 1) (out : Fin 1), ∀ x, c.eval x out = negationTable x := by
  rintro ⟨c,out,h⟩
  have h0 : out=0 := Subsingleton.elim _ _
  subst out
  cases c with
  | snoc c g =>
    cases c with
    | nil =>
      cases g with
      | input i =>
        have hi : i=0 := Subsingleton.elim _ _
        subst i
        have hn := h (fun _ => false)
        change false = true at hn
        contradiction
      | const b =>
        cases b
        · have hn := h (fun _ => false)
          change false = true at hn
          contradiction
        · have hn := h (fun _ => true)
          change true = false at hn
          contradiction
      | neg i => exact Fin.elim0 i
      | conj i j => exact Fin.elim0 i
      | disj i j => exact Fin.elim0 i

theorem negationTable_lowerBound_EF :
    (circuitLowerBoundFormula 1 1 negationTable).Tautology ∧
    ∃ Γ : List Formula, EFProof (circuitLowerBoundFormula 1 1 negationTable) Γ :=
  ⟨(circuitLowerBoundFormula_iff _ _ _).mpr negationTable_not_realizable,
    circuitLowerBoundFormula_EFProof _ _ _ negationTable_not_realizable⟩

theorem identityTable_lowerBound_not_tautology :
    ¬ (circuitLowerBoundFormula 1 1 identityTable).Tautology :=
  fun h => (circuitLowerBoundFormula_iff _ _ _).mp h identityTable_realizable

theorem formulaConj_size (ps : List Formula) :
    (formulaConj ps).size = 3 + 5*ps.length + (ps.map Formula.size).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [formulaConj, Formula.neg, Formula.size, ih, List.length_cons,
      List.map_cons,List.sum_cons]
    omega

theorem formulaDisj_size (ps : List Formula) :
    (formulaDisj ps).size = 1 + 3*ps.length + (ps.map Formula.size).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [formulaDisj, Formula.neg, Formula.size, ih, List.length_cons,
      List.map_cons,List.sum_cons]
    omega

theorem renameFormula_size (f : ℕ → ℕ) (p : Formula) :
    (renameFormula f p).size = p.size := by
  induction p <;> simp [renameFormula,Formula.size, *]

theorem truthLiteral_size (i : ℕ) (b : Bool) : (truthLiteral i b).size ≤ 3 := by
  cases b <;> simp [truthLiteral, Formula.neg, Formula.size]

theorem rowEncoding_size {n s : ℕ} (c : BoolCircuit (Fin n) s) (out : Fin s)
    (x : Fin n → Bool) (b : Bool) :
    (rowEncoding c out x b).size ≤ 8*n + 28*s + 11 := by
  have h (ps : List Formula) (hp : ∀ p∈ps, p.size ≤ 3) :
      (ps.map Formula.size).sum ≤ 3*ps.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have h₁ := hp p (by simp)
      have h₂ := ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have h₁ := h (List.ofFn fun i : Fin n => truthLiteral i.val (x i)) (by
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact truthLiteral_size _ _)
  have h₂ := tseitin_total_size c
  have h₃ := truthLiteral_size (n+out.val) b
  simp only [List.length_ofFn] at h₁
  rw [rowEncoding,formulaConj_size]
  simp only [List.length_append,List.length_ofFn,tseitin_length,List.length_singleton,
    List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
  omega

theorem circuitLowerBoundFormula_nativeWitness (n s : ℕ) (table : (Fin n → Bool) → Bool)
    (h : ¬ ∃ (c : BoolCircuit (Fin n) s) (out : Fin s), ∀ x, c.eval x out = table x) :
    ∃ w : List Bool, treeHilbertCandidate w = encodeFormula (circuitLowerBoundFormula n s table) :=
  treeHilbert_isProofSystem.2.2 _ ((circuitLowerBoundFormula_iff n s table).mpr h)

theorem negationTable_nativeWitness :
    ∃ w : List Bool, treeHilbertCandidate w = encodeFormula (circuitLowerBoundFormula 1 1 negationTable) :=
  circuitLowerBoundFormula_nativeWitness _ _ _ negationTable_not_realizable

theorem gateCatalogue_length (n k : ℕ) :
    (gateCatalogue n k).length = n + 2 + k + 2*k*k := by
  simp [gateCatalogue, List.length_flatten, List.map_ofFn, Function.comp_def]
  ring

end NextRiemannChallenge.CampaignXXVI


namespace NextRiemannChallenge.CampaignXXVI

def uniAnd (p q : Formula) : Formula := (p.imp q.neg).neg
def uniOr (p q : Formula) : Formula := p.neg.imp q
def uniLit (b : Bool) : Formula := if b then Formula.bot.neg else .bot

def uniAll : List Formula → Formula
  | [] => Formula.bot.neg
  | p::ps => uniAnd p (uniAll ps)

def uniAny : List Formula → Formula
  | [] => .bot
  | p::ps => uniOr p (uniAny ps)

theorem uniAnd_eval (p q : Formula) (v : ℕ → Prop) :
    (uniAnd p q).eval v ↔ p.eval v ∧ q.eval v := by
  classical
  simp only [uniAnd,Formula.eval,Formula.neg]
  tauto

theorem uniOr_eval (p q : Formula) (v : ℕ → Prop) :
    (uniOr p q).eval v ↔ p.eval v ∨ q.eval v := by
  classical
  simp only [uniOr,Formula.eval,Formula.neg]
  tauto

theorem uniEquiv_eval (p q : Formula) (v : ℕ → Prop) :
    (p.equiv q).eval v ↔ (p.eval v ↔ q.eval v) := by
  classical
  simp only [Formula.equiv,Formula.neg,Formula.eval]
  tauto

theorem uniAll_eval (ps : List Formula) (v : ℕ → Prop) :
    (uniAll ps).eval v ↔ ∀ p ∈ ps, p.eval v := by
  induction ps with
  | nil => simp [uniAll,Formula.neg,Formula.eval]
  | cons p ps ih => simp only [uniAll,uniAnd_eval,ih,List.mem_cons]; aesop

theorem uniAny_eval (ps : List Formula) (v : ℕ → Prop) :
    (uniAny ps).eval v ↔ ∃ p ∈ ps, p.eval v := by
  induction ps with
  | nil => simp [uniAny,Formula.eval]
  | cons p ps ih => simp only [uniAny,uniOr_eval,ih,List.mem_cons]; aesop

theorem uniLit_eval (b : Bool) (v : ℕ → Prop) :
    (uniLit b).eval v ↔ b=true := by cases b <;> simp [uniLit,Formula.neg,Formula.eval]

def uniGates (m k : ℕ) : List (BoolGate (Fin m) k) :=
  List.ofFn BoolGate.input ++ [.const false, .const true] ++
    List.ofFn BoolGate.neg ++
    (List.ofFn fun i : Fin k => (List.ofFn fun j : Fin k => BoolGate.conj i j)).flatten ++
    (List.ofFn fun i : Fin k => (List.ofFn fun j : Fin k => BoolGate.disj i j)).flatten

theorem uniGates_complete {m k : ℕ} (g : BoolGate (Fin m) k) : g ∈ uniGates m k := by
  cases g <;> simp [uniGates,List.mem_flatten]

def uniWire (R k r : ℕ) : Formula := .var (k*R+r)

noncomputable def uniWireVal (v : ℕ → Prop) (R k r : ℕ) : Bool :=
  @decide (v (k*R+r)) (Classical.propDecidable _)

theorem uniWire_eval (v : ℕ → Prop) (R k r : ℕ) :
    (uniWire R k r).eval v ↔ uniWireVal v R k r=true := by
  classical
  simp [uniWire,uniWireVal,Formula.eval]

def uniGateExpr {m k R : ℕ} (row : Fin m → Bool) (r : Fin R) :
    BoolGate (Fin m) k → Formula
  | .input i => uniLit (row i)
  | .const b => uniLit b
  | .neg j => (uniWire R j.val r.val).neg
  | .conj i j => uniAnd (uniWire R i.val r.val) (uniWire R j.val r.val)
  | .disj i j => uniOr (uniWire R i.val r.val) (uniWire R j.val r.val)

theorem uniGateExpr_eval {m k R : ℕ} (row : Fin m → Bool) (r : Fin R)
    (g : BoolGate (Fin m) k) (v : ℕ → Prop) :
    (uniGateExpr row r g).eval v ↔
      g.eval row (fun j => uniWireVal v R j.val r.val)=true := by
  cases g <;> simp [uniGateExpr,uniLit_eval,uniAnd_eval,uniOr_eval,
    Formula.neg,Formula.eval,BoolGate.eval,uniWire,uniWireVal]

def uniBlock {m R : ℕ} (rows : Fin R → Fin m → Bool) (k : ℕ) : Formula :=
  uniAny ((uniGates m k).map fun g =>
    uniAll (List.ofFn fun r : Fin R =>
      (uniWire R k r.val).equiv (uniGateExpr (rows r) r g)))

def uniOutput {R : ℕ} (y : Fin R → Bool) (s : ℕ) : Formula :=
  uniAny (List.ofFn fun o : Fin s =>
    uniAll (List.ofFn fun r : Fin R =>
      (uniWire R o.val r.val).equiv (uniLit (y r))))

def uniRealization {m R : ℕ} (rows : Fin R → Fin m → Bool)
    (y : Fin R → Bool) (s : ℕ) : Formula :=
  uniAnd (uniAll (List.ofFn fun k : Fin s => uniBlock rows k.val)) (uniOutput y s)

def uniLowerBound {m R : ℕ} (rows : Fin R → Fin m → Bool)
    (y : Fin R → Bool) (s : ℕ) : Formula := (uniRealization rows y s).neg

theorem uniBlock_eval {m R : ℕ} (rows : Fin R → Fin m → Bool)
    (k : ℕ) (v : ℕ → Prop) :
    (uniBlock rows k).eval v ↔
      ∃ g : BoolGate (Fin m) k, ∀ r : Fin R,
        uniWireVal v R k r.val = g.eval (rows r) (fun j => uniWireVal v R j.val r.val) := by
  classical
  simp only [uniBlock,uniAny_eval,List.mem_map]
  constructor
  · rintro ⟨p,⟨g,hg,rfl⟩,hp⟩
    refine ⟨g,fun r => ?_⟩
    have hr := (uniAll_eval _ v).mp hp _ (List.mem_ofFn.mpr ⟨r,rfl⟩)
    have he := (uniEquiv_eval _ _ v).mp hr
    have hh := (uniWire_eval v R k r.val).symm.trans (he.trans (uniGateExpr_eval _ _ _ _))
    exact Bool.eq_iff_iff.mpr hh
  · rintro ⟨g,hg⟩
    refine ⟨_,⟨g,uniGates_complete g,rfl⟩,(uniAll_eval _ _).mpr ?_⟩
    intro p hp
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hp
    apply (uniEquiv_eval _ _ _).mpr
    rw [uniWire_eval,uniGateExpr_eval,hg r]

theorem uniOutput_eval {R : ℕ} (y : Fin R → Bool) (s : ℕ) (v : ℕ → Prop) :
    (uniOutput y s).eval v ↔ ∃ o : Fin s, ∀ r : Fin R,
      uniWireVal v R o.val r.val = y r := by
  classical
  simp only [uniOutput,uniAny_eval,List.mem_ofFn]
  constructor
  · rintro ⟨p,⟨o,rfl⟩,hp⟩
    refine ⟨o,fun r => ?_⟩
    have hr := (uniAll_eval _ v).mp hp _ (List.mem_ofFn.mpr ⟨r,rfl⟩)
    have he := (uniEquiv_eval _ _ v).mp hr
    exact Bool.eq_iff_iff.mpr ((uniWire_eval _ _ _ _).symm.trans
      (he.trans (uniLit_eval _ _)))
  · rintro ⟨o,ho⟩
    refine ⟨_,⟨o,rfl⟩,(uniAll_eval _ _).mpr ?_⟩
    intro p hp
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hp
    exact (uniEquiv_eval _ _ _).mpr (by rw [uniWire_eval,uniLit_eval,ho r])

theorem uniBuild_from_blocks {m R s : ℕ} (rows : Fin R → Fin m → Bool)
    (v : ℕ → Prop)
    (h : ∀ k : Fin s, ∃ g : BoolGate (Fin m) k.val, ∀ r : Fin R,
      uniWireVal v R k.val r.val = g.eval (rows r) (fun j => uniWireVal v R j.val r.val)) :
    ∃ c : BoolCircuit (Fin m) s, ∀ i : Fin s, ∀ r : Fin R,
      c.eval (rows r) i = uniWireVal v R i.val r.val := by
  induction s with
  | zero => exact ⟨.nil,fun i => Fin.elim0 i⟩
  | succ s ih =>
    obtain ⟨c,hc⟩ := ih (fun k => h k.castSucc)
    obtain ⟨g,hg⟩ := h (Fin.last s)
    refine ⟨.snoc c g,fun i => Fin.lastCases ?_ (fun j r => ?_) i⟩
    · intro r
      simp only [BoolCircuit.eval,Fin.lastCases_last]
      rw [show c.eval (rows r) = fun j => uniWireVal v R j.val r.val from funext (fun j => hc j r)]
      exact (hg r).symm
    · change Fin.lastCases (g.eval (rows r) (c.eval (rows r))) (c.eval (rows r)) j.castSucc =
          uniWireVal v R j.val r.val
      rw [Fin.lastCases_castSucc]
      exact hc j r

theorem uniCircuit_has_local {m s : ℕ} (c : BoolCircuit (Fin m) s) (k : Fin s) :
    ∃ g : BoolGate (Fin m) k.val, ∀ x : Fin m → Bool,
      c.eval x k = g.eval x (fun j => c.eval x ⟨j.val,lt_trans j.isLt k.isLt⟩) := by
  induction c with
  | nil => exact Fin.elim0 k
  | @snoc t c g ih =>
    refine Fin.lastCases ?_ (fun j => ?_) k
    · exact ⟨g,fun x => by
        simp only [BoolCircuit.eval,Fin.lastCases_last]
        congr 1
        funext i
        change c.eval x i = Fin.lastCases (g.eval x (c.eval x)) (c.eval x) i.castSucc
        rw [Fin.lastCases_castSucc]⟩
    · obtain ⟨g',hg'⟩ := ih j
      refine ⟨g',fun x => ?_⟩
      simp only [BoolCircuit.eval,Fin.lastCases_castSucc]
      rw [hg' x]
      congr 1
      funext i
      let i' : Fin t := ⟨i.val,lt_trans i.isLt j.isLt⟩
      change c.eval x i' = Fin.lastCases (g.eval x (c.eval x)) (c.eval x) i'.castSucc
      rw [Fin.lastCases_castSucc]

theorem uniWireIndex_injective {R : ℕ} {i j : ℕ} {r t : Fin R}
    (h : i*R+r.val=j*R+t.val) : i=j ∧ r=t := by
  have hi : i ≤ j := by
    by_contra hc
    have hlt : j+1 ≤ i := by omega
    have hm := Nat.mul_le_mul_right R hlt
    rw [Nat.add_mul,Nat.one_mul] at hm
    omega
  have hj : j ≤ i := by
    by_contra hc
    have hlt : i+1 ≤ j := by omega
    have hm := Nat.mul_le_mul_right R hlt
    rw [Nat.add_mul,Nat.one_mul] at hm
    omega
  have he := le_antisymm hi hj
  subst j
  exact ⟨rfl,Fin.ext (by omega)⟩

noncomputable def uniCircuitVal {m R s : ℕ} (rows : Fin R → Fin m → Bool)
    (c : BoolCircuit (Fin m) s) : ℕ → Prop :=
  fun t => ∃ i : Fin s, ∃ r : Fin R, t=i.val*R+r.val ∧ c.eval (rows r) i=true

theorem uniCircuitVal_wire {m R s : ℕ} (rows : Fin R → Fin m → Bool)
    (c : BoolCircuit (Fin m) s) (i : Fin s) (r : Fin R) :
    uniWireVal (uniCircuitVal rows c) R i.val r.val=c.eval (rows r) i := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [← uniWire_eval]
  unfold uniWire Formula.eval uniCircuitVal
  constructor
  · rintro ⟨j,t,he,hv⟩
    obtain ⟨h1,h2⟩ := uniWireIndex_injective he
    have h3 : i=j := Fin.ext h1
    subst j; subst t; exact hv
  · intro h
    exact ⟨i,r,rfl,h⟩

theorem uniLowerBound_exact {m R : ℕ} (rows : Fin R → Fin m → Bool)
    (y : Fin R → Bool) (s : ℕ) :
    (uniLowerBound rows y s).Tautology ↔
      ¬ ∃ c : BoolCircuit (Fin m) s, ∃ o : Fin s,
        ∀ r : Fin R, c.eval (rows r) o=y r := by
  classical
  constructor
  · intro h
    rintro ⟨c,o,hc⟩
    let v := uniCircuitVal rows c
    apply h v
    apply (uniAnd_eval _ _ _).mpr
    constructor
    · apply (uniAll_eval _ _).mpr
      intro p hp
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
      apply (uniBlock_eval _ _ _).mpr
      obtain ⟨g,hg⟩ := uniCircuit_has_local c k
      refine ⟨g,fun r => ?_⟩
      rw [uniCircuitVal_wire]
      have hW : (fun j : Fin k.val => uniWireVal v R j.val r.val) =
          (fun j : Fin k.val => c.eval (rows r) ⟨j.val,lt_trans j.isLt k.isLt⟩) := by
        funext j
        exact uniCircuitVal_wire rows c ⟨j.val,lt_trans j.isLt k.isLt⟩ r
      rw [hW]
      exact hg (rows r)
    · apply (uniOutput_eval _ _ _).mpr
      exact ⟨o,fun r => (uniCircuitVal_wire rows c o r).trans (hc r)⟩
  · intro h v hv
    obtain ⟨h1,h2⟩ := (uniAnd_eval _ _ _).mp hv
    have hb (k : Fin s) := (uniBlock_eval rows k.val v).mp
      ((uniAll_eval _ _).mp h1 _ (List.mem_ofFn.mpr ⟨k,rfl⟩))
    obtain ⟨c,hc⟩ := uniBuild_from_blocks rows v hb
    obtain ⟨o,ho⟩ := (uniOutput_eval _ _ _).mp h2
    exact h ⟨c,o,fun r => (hc o r).trans (ho r)⟩



theorem uniAnd_size (p q : Formula) : (uniAnd p q).size=p.size+q.size+5 := by
  simp [uniAnd,Formula.neg,Formula.size]
  omega
theorem uniOr_size (p q : Formula) : (uniOr p q).size=p.size+q.size+3 := by
  simp [uniOr,Formula.neg,Formula.size]
  omega
theorem uniEquiv_size (p q : Formula) : (p.equiv q).size=2*(p.size+q.size)+7 := by
  simp [Formula.equiv,Formula.neg,Formula.size]
  omega
theorem uniLit_size (b : Bool) : (uniLit b).size ≤ 3 := by
  cases b <;> decide

theorem uniAll_size (ps : List Formula) (B : ℕ) (h : ∀ p ∈ ps, p.size ≤ B) :
    (uniAll ps).size ≤ (B+5)*ps.length+3 := by
  induction ps with
  | nil => simp [uniAll,Formula.neg,Formula.size]
  | cons p ps ih =>
    have h1 := h p (by simp)
    have h2 := ih (fun q hq => h q (by simp [hq]))
    simp only [uniAll,uniAnd_size,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem uniAny_size (ps : List Formula) (B : ℕ) (h : ∀ p ∈ ps, p.size ≤ B) :
    (uniAny ps).size ≤ (B+3)*ps.length+1 := by
  induction ps with
  | nil => simp [uniAny,Formula.size]
  | cons p ps ih =>
    have h1 := h p (by simp)
    have h2 := ih (fun q hq => h q (by simp [hq]))
    simp only [uniAny,uniOr_size,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem uniGates_length (m k : ℕ) :
    (uniGates m k).length = m+2+k+2*k*k := by
  simp [uniGates,List.map_ofFn,Function.comp_def,List.ofFn_const]
  ring

theorem uniGateExpr_size {m R k : ℕ} (row : Fin m → Bool) (r : Fin R)
    (g : BoolGate (Fin m) k) : (uniGateExpr row r g).size ≤ 7 := by
  cases g with
  | input i => exact (uniLit_size (row i)).trans (by decide)
  | const b => exact (uniLit_size b).trans (by decide)
  | neg j => simp [uniGateExpr,uniWire,Formula.neg,Formula.size]
  | conj i j => simp [uniGateExpr,uniWire,uniAnd,Formula.neg,Formula.size]
  | disj i j => simp [uniGateExpr,uniWire,uniOr,Formula.neg,Formula.size]

theorem uniBlock_size {m R : ℕ} (rows : Fin R → Fin m → Bool) (k : ℕ) :
    (uniBlock rows k).size ≤ (28*R+6)*(m+2+k+2*k*k)+1 := by
  unfold uniBlock
  have H := uniAny_size ((uniGates m k).map fun g =>
      uniAll (List.ofFn fun r : Fin R =>
        (uniWire R k r.val).equiv (uniGateExpr (rows r) r g))) (28*R+3) (by
    intro p hp
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
    have H := uniAll_size (List.ofFn fun r : Fin R =>
      (uniWire R k r.val).equiv (uniGateExpr (rows r) r g)) 23 (by
        intro f hf
        obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
        rw [uniEquiv_size]
        have hb := uniGateExpr_size (rows r) r g
        change 2*(1+(uniGateExpr (rows r) r g).size)+7 ≤ 23
        omega)
    simpa using H)
  simpa [uniGates_length] using H

theorem uniOutput_size {R : ℕ} (y : Fin R → Bool) (s : ℕ) :
    (uniOutput y s).size ≤ (28*R+6)*s+1 := by
  unfold uniOutput
  have H := uniAny_size (List.ofFn fun o : Fin s =>
      uniAll (List.ofFn fun r : Fin R =>
        (uniWire R o.val r.val).equiv (uniLit (y r)))) (28*R+3) (by
    intro p hp
    obtain ⟨o,rfl⟩ := List.mem_ofFn.mp hp
    have H := uniAll_size (List.ofFn fun r : Fin R =>
      (uniWire R o.val r.val).equiv (uniLit (y r))) 23 (by
        intro f hf
        obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
        rw [uniEquiv_size]
        have hb := uniLit_size (y r)
        change 2*(1+(uniLit (y r)).size)+7 ≤ 23
        omega)
    simpa using H)
  simpa using H

theorem uniLowerBound_size {m R : ℕ} (rows : Fin R → Fin m → Bool)
    (y : Fin R → Bool) (s : ℕ) :
    (uniLowerBound rows y s).size ≤
      ((28*R+6)*(m+2+s+2*s*s)+6)*s+(28*R+6)*s+11 := by
  have H := uniAll_size (List.ofFn fun k : Fin s => uniBlock rows k.val)
    ((28*R+6)*(m+2+s+2*s*s)+1) (by
      intro f hf
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hf
      calc
        _ ≤ (28*R+6)*(m+2+k.val+2*k.val*k.val)+1 := uniBlock_size rows k.val
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (by
          have hk := k.isLt.le
          gcongr)) _)
  have h1 : (uniAll (List.ofFn fun k : Fin s => uniBlock rows k.val)).size ≤
      ((28*R+6)*(m+2+s+2*s*s)+6)*s+3 := by
    simpa [Nat.add_assoc] using H
  have h2 := uniOutput_size y s
  simp only [uniLowerBound,uniRealization,Formula.neg,Formula.size,uniAnd_size]
  omega

theorem uniAll_bounded (ps : List Formula) (N : ℕ)
    (h : ∀ p ∈ ps, p.Bounded N) : (uniAll ps).Bounded N := by
  induction ps with
  | nil => simp [uniAll,Formula.neg,Formula.Bounded]
  | cons p ps ih =>
    have h1 := h p (by simp)
    have h2 := ih (fun q hq => h q (by simp [hq]))
    simp [uniAll,uniAnd,Formula.neg,Formula.Bounded,h1,h2]

theorem uniAny_bounded (ps : List Formula) (N : ℕ)
    (h : ∀ p ∈ ps, p.Bounded N) : (uniAny ps).Bounded N := by
  induction ps with
  | nil => simp [uniAny,Formula.Bounded]
  | cons p ps ih =>
    have h1 := h p (by simp)
    have h2 := ih (fun q hq => h q (by simp [hq]))
    simp [uniAny,uniOr,Formula.neg,Formula.Bounded,h1,h2]

theorem uniLit_bounded (b : Bool) (N : ℕ) : (uniLit b).Bounded N := by
  cases b <;> simp [uniLit,Formula.neg,Formula.Bounded]

theorem uniWire_bounded {R k s : ℕ} (r : Fin R) (hk : k<s) :
    (uniWire R k r.val).Bounded (s*R) := by
  have h := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hk)
  change (k+1)*R≤s*R at h
  rw [Nat.add_mul,Nat.one_mul] at h
  change k*R+r.val < s*R
  omega

theorem uniGateExpr_bounded {m R k s : ℕ} (row : Fin m → Bool) (r : Fin R)
    (g : BoolGate (Fin m) k) (hk : k<s) :
    (uniGateExpr row r g).Bounded (s*R) := by
  cases g with
  | input i => exact uniLit_bounded _ _
  | const b => exact uniLit_bounded _ _
  | neg j =>
    simp [uniGateExpr,Formula.neg,Formula.Bounded,uniWire_bounded r (lt_trans j.isLt hk)]
  | conj i j =>
    simp [uniGateExpr,uniAnd,Formula.neg,Formula.Bounded,
      uniWire_bounded r (lt_trans i.isLt hk),uniWire_bounded r (lt_trans j.isLt hk)]
  | disj i j =>
    simp [uniGateExpr,uniOr,Formula.neg,Formula.Bounded,
      uniWire_bounded r (lt_trans i.isLt hk),uniWire_bounded r (lt_trans j.isLt hk)]

theorem uniEquiv_bounded (p q : Formula) (N : ℕ) (hp : p.Bounded N) (hq : q.Bounded N) :
    (p.equiv q).Bounded N := by simp [Formula.equiv,Formula.neg,Formula.Bounded,hp,hq]

theorem uniBlock_bounded {m R k s : ℕ} (rows : Fin R → Fin m → Bool) (hk : k<s) :
    (uniBlock rows k).Bounded (s*R) := by
  unfold uniBlock
  apply uniAny_bounded
  intro p hp
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
  apply uniAll_bounded
  intro f hf
  obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
  exact uniEquiv_bounded _ _ _ (uniWire_bounded r hk) (uniGateExpr_bounded (rows r) r g hk)

theorem uniOutput_bounded {R : ℕ} (y : Fin R → Bool) (s : ℕ) :
    (uniOutput y s).Bounded (s*R) := by
  unfold uniOutput
  apply uniAny_bounded
  intro p hp
  obtain ⟨o,rfl⟩ := List.mem_ofFn.mp hp
  apply uniAll_bounded
  intro f hf
  obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hf
  exact uniEquiv_bounded _ _ _ (uniWire_bounded r o.isLt) (uniLit_bounded _ _)

theorem uniLowerBound_bounded {m R : ℕ} (rows : Fin R → Fin m → Bool)
    (y : Fin R → Bool) (s : ℕ) :
    (uniLowerBound rows y s).Bounded (s*R) := by
  have H : (uniAll (List.ofFn fun k : Fin s => uniBlock rows k.val)).Bounded (s*R) := by
    apply uniAll_bounded
    intro p hp
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
    exact uniBlock_bounded rows k.isLt
  simp [uniLowerBound,uniRealization,uniAnd,Formula.neg,Formula.Bounded,H,uniOutput_bounded]

theorem uniLowerBound_bits {m R : ℕ} (rows : Fin R → Fin m → Bool)
    (y : Fin R → Bool) (s : ℕ) :
    (encodeFormula (uniLowerBound rows y s)).length ≤
      (((28*R+6)*(m+2+s+2*s*s)+6)*s+(28*R+6)*s+11)*(2*(s*R).size+3) :=
  (encodeFormula_length_bound (s*R) _ (uniLowerBound_bounded rows y s)).trans
    (Nat.mul_le_mul_right _ (uniLowerBound_size rows y s))

/-- Lexicographic explicit truth-table rows, avoiding a noncomputable Fintype enumeration. -/
def uniBitRows : (m : ℕ) → List (Fin m → Bool)
  | 0 => [Fin.elim0]
  | m+1 => (uniBitRows m).map (Fin.cons false) ++ (uniBitRows m).map (Fin.cons true)

theorem uniBitRows_length (m : ℕ) : (uniBitRows m).length=2^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [uniBitRows,ih,pow_succ]; ring

theorem uniBitRows_complete {m : ℕ} (x : Fin m → Bool) : x ∈ uniBitRows m := by
  induction m with
  | zero =>
    have H : x = Fin.elim0 := by funext i; exact Fin.elim0 i
    simp [uniBitRows,H]
  | succ m ih =>
    have H : Fin.cons (x 0) (fun i : Fin m => x i.succ) = x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [← H]
    cases hx : x 0 <;> simp [uniBitRows,ih]

def uniFullRows (m : ℕ) (r : Fin (2^m)) : Fin m → Bool :=
  (uniBitRows m).get ⟨r.val,by rw [uniBitRows_length]; exact r.isLt⟩

theorem uniFullRows_surjective (m : ℕ) : Function.Surjective (uniFullRows m) := by
  intro x
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (uniBitRows_complete x)
  refine ⟨⟨i.val,by rw [← uniBitRows_length]; exact i.isLt⟩,?_⟩
  exact hi

def uniFullLowerBound {m : ℕ} (f : (Fin m → Bool) → Bool) (s : ℕ) : Formula :=
  uniLowerBound (uniFullRows m) (f ∘ uniFullRows m) s

theorem uniFullLowerBound_exact {m : ℕ} (f : (Fin m → Bool) → Bool) (s : ℕ) :
    (uniFullLowerBound f s).Tautology ↔
      ¬ ∃ c : BoolCircuit (Fin m) s, ∃ o : Fin s, ∀ x, c.eval x o=f x := by
  unfold uniFullLowerBound
  rw [uniLowerBound_exact]
  constructor
  · intro h
    rintro ⟨c,o,hc⟩
    exact h ⟨c,o,fun r => hc (uniFullRows m r)⟩
  · intro h
    rintro ⟨c,o,hc⟩
    apply h
    refine ⟨c,o,fun x => ?_⟩
    have hs := uniFullRows_surjective m
    obtain ⟨r,rfl⟩ := hs x
    exact hc r

theorem uniFullLowerBound_bounded {m : ℕ} (f : (Fin m → Bool) → Bool) (s : ℕ) :
    (uniFullLowerBound f s).Bounded (s*2^m) := by
  exact
    uniLowerBound_bounded (uniFullRows m) (f ∘ uniFullRows m) s

theorem uniFullLowerBound_size {m : ℕ} (f : (Fin m → Bool) → Bool) (s : ℕ) :
    (uniFullLowerBound f s).size ≤
      ((28*2^m+6)*(m+2+s+2*s*s)+6)*s+(28*2^m+6)*s+11 := by
  exact
    uniLowerBound_size (uniFullRows m) (f ∘ uniFullRows m) s

theorem uniFullLowerBound_bits {m : ℕ} (f : (Fin m → Bool) → Bool) (s : ℕ) :
    (encodeFormula (uniFullLowerBound f s)).length ≤
      (((28*2^m+6)*(m+2+s+2*s*s)+6)*s+(28*2^m+6)*s+11)*(2*(s*2^m).size+3) := by
  exact
    uniLowerBound_bits (uniFullRows m) (f ∘ uniFullRows m) s

theorem uniFullRows_bijective (m : ℕ) : Function.Bijective (uniFullRows m) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  exact ⟨uniFullRows_surjective m, by simp⟩

/-- Extra constant gates preserve any selected earlier output: exact size and at-most size
have the same existence semantics on the frozen native circuit type. -/
theorem uniPad_output {I : Type} {t s : ℕ} (c : BoolCircuit I t) (o : Fin t)
    (h : t≤s) : ∃ (d : BoolCircuit I s) (j : Fin s), ∀ x, d.eval x j=c.eval x o := by
  induction s with
  | zero =>
    have he : t=0 := by omega
    subst t
    exact Fin.elim0 o
  | succ s ih =>
    by_cases ht : t=s+1
    · subst t
      exact ⟨c,o,fun _ => rfl⟩
    · obtain ⟨d,j,hj⟩ := ih (by omega)
      refine ⟨.snoc d (.const false),j.castSucc,fun x => ?_⟩
      change Fin.lastCases false (d.eval x) j.castSucc = c.eval x o
      rw [Fin.lastCases_castSucc,hj x]

theorem uniFullLowerBound_atMost {m : ℕ} (f : (Fin m → Bool) → Bool) (s : ℕ) :
    (uniFullLowerBound f s).Tautology ↔
      ¬ ∃ t ≤ s, ∃ c : BoolCircuit (Fin m) t, ∃ o : Fin t, ∀ x, c.eval x o=f x := by
  rw [uniFullLowerBound_exact]
  constructor
  · intro h
    rintro ⟨t,ht,c,o,hc⟩
    obtain ⟨d,j,hj⟩ := uniPad_output c o ht
    exact h ⟨d,j,fun x => (hj x).trans (hc x)⟩
  · intro h
    rintro ⟨c,o,hc⟩
    exact h ⟨s,le_rfl,c,o,hc⟩

end NextRiemannChallenge.CampaignXXVI


namespace NextRiemannChallenge.CampaignXXVI

abbrev FullTable (n : ℕ) := (Fin n → Bool) → Bool

def Realizable (n s : ℕ) (f : FullTable n) : Prop :=
  ∃ c : BoolCircuit (Fin n) s, ∃ o : Fin s, ∀ x, c.eval x o = f x

theorem realizable_succ {n s : ℕ} {f : FullTable n} (h : Realizable n s f) :
    Realizable n (s+1) f := by
  obtain ⟨c,o,hc⟩ := h
  exact ⟨.snoc c (.const false),o.castSucc,fun x => by simpa [BoolCircuit.eval] using hc x⟩

theorem realizable_monotone {n : ℕ} {f : FullTable n} {s t : ℕ} (h : s ≤ t)
    (hc : Realizable n s f) : Realizable n t f := by
  induction h with
  | refl => exact hc
  | step _ ih => exact realizable_succ ih

theorem not_realizable_atMost {n s : ℕ} {f : FullTable n} :
    ¬ Realizable n s f ↔ ∀ t ≤ s, ¬ Realizable n t f := by
  constructor
  · intro h t ht hc
    exact h (realizable_monotone ht hc)
  · intro h
    exact h s le_rfl

theorem circuitCatalogue_length_succ (n s : ℕ) :
    (circuitCatalogue n (s+1)).length =
      (circuitCatalogue n s).length * (n+2+s+2*s*s) := by
  rw [circuitCatalogue,List.length_flatMap]
  simp only [List.length_map,gateCatalogue_length]
  simp

theorem circuitCatalogue_length_bound (n s t : ℕ) (h : s ≤ t) :
    (circuitCatalogue n s).length ≤ (n+2+t+2*t*t)^s := by
  induction s with
  | zero => simp [circuitCatalogue]
  | succ s ih =>
    rw [circuitCatalogue_length_succ,pow_succ]
    have hs : s ≤ t := by omega
    apply Nat.mul_le_mul (ih hs)
    gcongr

def tableCatalogue (n s : ℕ) : List (FullTable n) :=
  (circuitCatalogue n s).flatMap fun c => List.ofFn fun o : Fin s => fun x => c.eval x o

theorem tableCatalogue_length (n s : ℕ) :
    (tableCatalogue n s).length = (circuitCatalogue n s).length * s := by
  simp [tableCatalogue,List.length_flatMap]

theorem tableCatalogue_iff (n s : ℕ) (f : FullTable n) :
    f ∈ tableCatalogue n s ↔ Realizable n s f := by
  constructor
  · intro h
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp h
    obtain ⟨o,ho⟩ := List.mem_ofFn.mp hc
    exact ⟨c,o,fun x => congrFun ho x⟩
  · rintro ⟨c,o,h⟩
    exact List.mem_flatMap.mpr ⟨c,circuitCatalogue_complete c,List.mem_ofFn.mpr ⟨o,funext h⟩⟩

noncomputable def easyTables (n s : ℕ) : Finset (FullTable n) := by
  classical
  exact (tableCatalogue n s).toFinset

noncomputable def hardTables (n s : ℕ) : Finset (FullTable n) := by
  classical
  exact Finset.univ \ easyTables n s

theorem easyTables_iff (n s : ℕ) (f : FullTable n) :
    f ∈ easyTables n s ↔ Realizable n s f := by
  classical
  exact (List.mem_toFinset).trans (tableCatalogue_iff n s f)

theorem hardTables_iff (n s : ℕ) (f : FullTable n) :
    f ∈ hardTables n s ↔ ¬ Realizable n s f := by
  classical
  simp [hardTables,easyTables_iff]

theorem easyTables_card (n s : ℕ) :
    (easyTables n s).card ≤ s*(n+2+s+2*s*s)^s := by
  classical
  have h := List.toFinset_card_le (tableCatalogue n s)
  rw [tableCatalogue_length] at h
  exact h.trans (by rw [mul_comm s]; exact Nat.mul_le_mul_right _ (circuitCatalogue_length_bound n s s le_rfl))

theorem fullTable_card (n : ℕ) : Fintype.card (FullTable n) = 2^(2^n) := by
  simp [FullTable]

theorem hardTables_card_exact (n s : ℕ) :
    (hardTables n s).card + (easyTables n s).card = 2^(2^n) := by
  classical
  unfold hardTables
  have h := Finset.card_sdiff_add_card_eq_card (s := easyTables n s)
    (t := (Finset.univ : Finset (FullTable n))) (Finset.subset_univ _)
  simpa only [Finset.card_univ,fullTable_card] using h

theorem hardTables_card_lower (n s : ℕ) :
    2^(2^n) - s*(n+2+s+2*s*s)^s ≤ (hardTables n s).card := by
  have h := hardTables_card_exact n s
  have he := easyTables_card n s
  omega

theorem hardTables_nonempty_of_count (n s : ℕ)
    (h : s*(n+2+s+2*s*s)^s < 2^(2^n)) :
    ∃ f : FullTable n, ¬ Realizable n s f := by
  classical
  have hne : 0 < (hardTables n s).card := by
    have hL := hardTables_card_lower n s
    omega
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hne
  exact ⟨f,(hardTables_iff n s f).mp hf⟩

/-- Conjunction of two independent inputs is a genuine three-gate
example with a nonempty factor-two gap promise at threshold one. -/
def andTable (x : Fin 2 → Bool) : Bool := x 0 && x 1

def andCircuit : BoolCircuit (Fin 2) 3 :=
  .snoc (.snoc (.snoc .nil (.input 0)) (.input 1)) (.conj 0 1)

theorem andTable_realizable_three : Realizable 2 3 andTable := by
  refine ⟨andCircuit,2,fun x => ?_⟩
  rfl

def fourRows : List (Fin 2 → Bool) :=
  [![false,false],![false,true],![true,false],![true,true]]

def finiteCatalogueTest (n s : ℕ) (rows : List (Fin n → Bool)) (f : FullTable n) : Bool :=
  (circuitCatalogue n s).any fun c =>
    (List.ofFn fun o : Fin s => rows.all fun x => c.eval x o == f x).any id

theorem finiteCatalogueTest_complete {n s : ℕ} {rows : List (Fin n → Bool)}
    {f : FullTable n} (h : Realizable n s f) :
    finiteCatalogueTest n s rows f = true := by
  obtain ⟨c,o,hc⟩ := h
  apply List.any_eq_true.mpr
  refine ⟨c,circuitCatalogue_complete c,?_⟩
  apply List.any_eq_true.mpr
  refine ⟨true,?_,rfl⟩
  apply List.mem_ofFn.mpr
  refine ⟨o,?_⟩
  exact List.all_eq_true.mpr (fun x _ => by simp [hc x])

theorem andTable_two_gate_screen : finiteCatalogueTest 2 2 fourRows andTable = false := by
  decide

theorem andTable_not_realizable_two : ¬ Realizable 2 2 andTable := by
  intro h
  have hh := finiteCatalogueTest_complete (rows:=fourRows) h
  rw [andTable_two_gate_screen] at hh
  contradiction

end NextRiemannChallenge.CampaignXXVI


namespace NextRiemannChallenge.CampaignXXVI
open Turing NativeDispatch

/-- A raw-bit tagged disjoint union. The guard only repairs the empty (untagged)
case for sound branches, and does not pretend to test tautologicity. -/
def joinProofMap (P Q : ProofMap) : ProofMap := rawFormulaGuard ∘ choose P Q

theorem joinProofMap_native {P Q : ProofMap}
    (hP : Nonempty (TM2ComputableInPolyTime id id P))
    (hQ : Nonempty (TM2ComputableInPolyTime id id Q)) :
    Nonempty (TM2ComputableInPolyTime id id (joinProofMap P Q)) :=
  nativeComp (choose_native hP hQ) ⟨rawFormulaGuard_native⟩

theorem joinProofMap_empty (P Q : ProofMap) :
    joinProofMap P Q [] = encodeFormula (Formula.bot.imp Formula.bot) := by
  change rawFormulaGuard [] = _
  simp [rawFormulaGuard,rawFormulaOK,rawFormulaFrom,formulaGuardFallback,encodeFormula]

theorem joinProofMap_true {P Q : ProofMap} (hP : ProofMapSound P) (w : ProofWord) :
    joinProofMap P Q (true::w) = P w := by
  obtain ⟨p,_,hp⟩ := hP w
  simp only [joinProofMap,Function.comp_apply,choose_true,hp]
  exact rawFormulaGuard_exact p

theorem joinProofMap_false {P Q : ProofMap} (hQ : ProofMapSound Q) (w : ProofWord) :
    joinProofMap P Q (false::w) = Q w := by
  obtain ⟨p,_,hp⟩ := hQ w
  simp only [joinProofMap,Function.comp_apply,choose_false,hp]
  exact rawFormulaGuard_exact p

theorem joinProofMap_sound {P Q : ProofMap} (hP : ProofMapSound P) (hQ : ProofMapSound Q) :
    ProofMapSound (joinProofMap P Q) := by
  intro w
  cases w with
  | nil => exact ⟨Formula.bot.imp Formula.bot,(by intro v; exact id),joinProofMap_empty P Q⟩
  | cons b w =>
    cases b with
    | false => rw [joinProofMap_false hQ]; exact hQ w
    | true => rw [joinProofMap_true hP]; exact hP w

theorem joinProofMap_complete_right {P Q : ProofMap} (hQ : ProofMapSound Q)
    (hc : ProofMapComplete Q) : ProofMapComplete (joinProofMap P Q) := by
  intro p hp
  obtain ⟨w,hw⟩ := hc p hp
  exact ⟨false::w,(joinProofMap_false hQ w).trans hw⟩

theorem joinProofMap_complete_left {P Q : ProofMap} (hP : ProofMapSound P)
    (hc : ProofMapComplete P) : ProofMapComplete (joinProofMap P Q) := by
  intro p hp
  obtain ⟨w,hw⟩ := hc p hp
  exact ⟨true::w,(joinProofMap_true hP w).trans hw⟩

theorem joinProofMap_isProofSystem_right {P Q : ProofMap}
    (hn : Nonempty (TM2ComputableInPolyTime id id P)) (hs : ProofMapSound P)
    (hQ : IsProofSystem Q) : IsProofSystem (joinProofMap P Q) :=
  ⟨joinProofMap_native hn hQ.1,joinProofMap_sound hs hQ.2.1,
    joinProofMap_complete_right hQ.2.1 hQ.2.2⟩

theorem joinProofMap_isProofSystem {P Q : ProofMap} (hP : IsProofSystem P)
    (hQ : IsProofSystem Q) : IsProofSystem (joinProofMap P Q) :=
  joinProofMap_isProofSystem_right hP.1 hP.2.1 hQ

theorem joinProofMap_psimulates_left {P Q : ProofMap} (hP : ProofMapSound P) :
    PSimulates P (joinProofMap P Q) :=
  ⟨prependBits [true],⟨prependBits_native [true]⟩,joinProofMap_true hP⟩

theorem joinProofMap_psimulates_right {P Q : ProofMap} (hQ : ProofMapSound Q) :
    PSimulates Q (joinProofMap P Q) :=
  ⟨prependBits [false],⟨prependBits_native [false]⟩,joinProofMap_false hQ⟩

/-- Every hardcoded word is exactly the frozen encoding of the given formula. -/
def hardcodeProofMap : List Formula → ProofMap → ProofMap
  | [], P => P
  | p::ps, P => joinProofMap (fun _ => encodeFormula p) (hardcodeProofMap ps P)

theorem hardcodeProofMap_native (ps : List Formula) {P : ProofMap}
    (hP : Nonempty (TM2ComputableInPolyTime id id P)) :
    Nonempty (TM2ComputableInPolyTime id id (hardcodeProofMap ps P)) := by
  induction ps with
  | nil => exact hP
  | cons p ps ih =>
    exact joinProofMap_native ⟨constWordComputable (encodeFormula p)⟩ ih

theorem hardcodeProofMap_isProofSystem (ps : List Formula) {P : ProofMap}
    (hps : ∀ p ∈ ps, p.Tautology) (hP : IsProofSystem P) :
    IsProofSystem (hardcodeProofMap ps P) := by
  induction ps with
  | nil => exact hP
  | cons p ps ih =>
    have hp : p.Tautology := hps p (List.mem_cons_self)
    have htail := ih (fun p hp => hps p (List.mem_cons_of_mem _ hp))
    exact joinProofMap_isProofSystem_right ⟨constWordComputable (encodeFormula p)⟩
      (fun _ => ⟨p,hp,rfl⟩) htail

theorem hardcodeProofMap_short (ps : List Formula) {P : ProofMap}
    (hps : ∀ p ∈ ps, p.Tautology) (hP : IsProofSystem P)
    (p : Formula) (hp : p ∈ ps) :
    ∃ w : ProofWord, hardcodeProofMap ps P w = encodeFormula p ∧ w.length ≤ ps.length := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    have hq : q.Tautology := hps q List.mem_cons_self
    have htail : ∀ p ∈ qs, p.Tautology := fun p hp => hps p (List.mem_cons_of_mem _ hp)
    rcases List.mem_cons.mp hp with he | hm
    · subst q
      refine ⟨[true],?_,by simp⟩
      exact joinProofMap_true (fun _ => ⟨p,hq,rfl⟩) []
    · obtain ⟨w,hw,hl⟩ := ih htail hm
      refine ⟨false::w,?_,by simpa using Nat.succ_le_succ hl⟩
      exact (joinProofMap_false (hardcodeProofMap_isProofSystem qs htail hP).2.1 w).trans hw

theorem hardcodeProofMap_old_proofs (ps : List Formula) {P : ProofMap}
    (hps : ∀ p ∈ ps, p.Tautology) (hP : IsProofSystem P) (w : ProofWord) :
    hardcodeProofMap ps P (List.replicate ps.length false ++ w) = P w := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have htail : ∀ p ∈ ps, p.Tautology := fun p hp => hps p (List.mem_cons_of_mem _ hp)
    simp only [hardcodeProofMap,List.length_cons,List.replicate_succ,List.cons_append]
    rw [joinProofMap_false (hardcodeProofMap_isProofSystem ps htail hP).2.1]
    exact ih htail

theorem hardcodeProofMap_psimulates (ps : List Formula) {P : ProofMap}
    (hps : ∀ p ∈ ps, p.Tautology) (hP : IsProofSystem P) :
    PSimulates P (hardcodeProofMap ps P) :=
  ⟨prependBits (List.replicate ps.length false),⟨prependBits_native _⟩,
    hardcodeProofMap_old_proofs ps hps hP⟩

theorem hardcodeProofMap_concrete (ps : List Formula) (hps : ∀ p ∈ ps, p.Tautology) :
    IsProofSystem (hardcodeProofMap ps treeHilbertCandidate) :=
  hardcodeProofMap_isProofSystem ps hps treeHilbert_isProofSystem

theorem joinProofMap_range {P Q : ProofMap} (hP : ProofMapSound P) (hQ : ProofMapSound Q) :
    Set.range (joinProofMap P Q) = Set.range P ∪ Set.range Q ∪
      {encodeFormula (Formula.bot.imp Formula.bot)} := by
  ext u
  constructor
  · rintro ⟨w,rfl⟩
    cases w with
    | nil => exact Or.inr (joinProofMap_empty P Q)
    | cons b w =>
      cases b with
      | true => exact Or.inl (Or.inl ⟨w,(joinProofMap_true hP w).symm⟩)
      | false => exact Or.inl (Or.inr ⟨w,(joinProofMap_false hQ w).symm⟩)
  · rintro ((⟨w,rfl⟩ | ⟨w,rfl⟩) | hu)
    · exact ⟨true::w,joinProofMap_true hP w⟩
    · exact ⟨false::w,joinProofMap_false hQ w⟩
    · exact ⟨[],(joinProofMap_empty P Q).trans hu.symm⟩

theorem finite_tautology_short_proof_system (ps : List Formula) (hps : ∀ p ∈ ps, p.Tautology) :
    ∃ P : ProofMap, IsProofSystem P ∧
      ∀ p ∈ ps, ∃ w : ProofWord, P w = encodeFormula p ∧ w.length ≤ ps.length :=
  ⟨hardcodeProofMap ps treeHilbertCandidate,hardcodeProofMap_concrete ps hps,
    hardcodeProofMap_short ps hps treeHilbert_isProofSystem⟩

theorem one_bit_tautology_proof_system (p : Formula) (hp : p.Tautology) :
    ∃ P : ProofMap, IsProofSystem P ∧ P [true] = encodeFormula p := by
  refine ⟨joinProofMap (fun _ => encodeFormula p) treeHilbertCandidate,?_,?_⟩
  · exact joinProofMap_isProofSystem_right ⟨constWordComputable (encodeFormula p)⟩
      (fun _ => ⟨p,hp,rfl⟩) treeHilbert_isProofSystem
  · exact joinProofMap_true (fun _ => ⟨p,hp,rfl⟩) []

/-- A fixed proof map, even before complexity assumptions, cannot encode all four
distinct reflexive tautologies in its three words of length at most one. -/
theorem any_map_misses_short_tautology (P : ProofMap) :
    ∃ p : Formula, p.Tautology ∧
      ∀ w : ProofWord, w.length ≤ 1 → P w ≠ encodeFormula p := by
  let p : Fin 4 → Formula := fun i => (Formula.var i.val).imp (.var i.val)
  let f : Fin 4 → ProofWord := fun i => encodeFormula (p i)
  have hfi : Function.Injective f := by
    intro a b h
    have h1 := encodeFormula_injective h
    have h2 := (Formula.imp.inj h1).1
    exact Fin.ext (Formula.var.inj h2)
  let targets : Finset ProofWord := Finset.univ.image f
  have htargets : targets.card=4 := by
    unfold targets
    rw [Finset.card_image_of_injective _ hfi]
    simp
  let short : Finset ProofWord := {[],[false],[true]}
  have hshort : short.card=3 := by decide
  have hshortImg : (short.image P).card ≤ 3 := by
    calc
      _ ≤ short.card := Finset.card_image_le
      _ = _ := hshort
  have hmiss : ∃ u∈targets, u∉short.image P := by
    by_contra hn
    have hsub : targets ⊆ short.image P := by
      intro u hu
      by_contra h
      exact hn ⟨u,hu,h⟩
    have hh := Finset.card_le_card hsub
    omega
  obtain ⟨u,hu,hm⟩ := hmiss
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  refine ⟨p i,(by intro v; exact id),?_⟩
  intro w hw he
  have hs : w∈short := by
    cases w with
    | nil => simp [short]
    | cons b w =>
      cases w with
      | nil => cases b <;> simp [short]
      | cons c w => simp at hw
  exact hm (Finset.mem_image.mpr ⟨w,hs,he⟩)

/-- Exact, pointwise shortest-proof universality is impossible, in contrast to
the still-open polynomial simulation question. -/
theorem no_pointwise_shortest_proof_system :
    ¬ ∃ P : ProofMap, IsProofSystem P ∧
      ∀ Q : ProofMap, IsProofSystem Q → ∀ w : ProofWord,
        ∃ v : ProofWord, P v=Q w ∧ v.length≤w.length := by
  rintro ⟨P,hP,hopt⟩
  obtain ⟨p,hp,hm⟩ := any_map_misses_short_tautology P
  obtain ⟨Q,hQ,hq⟩ := one_bit_tautology_proof_system p hp
  obtain ⟨v,hv,hl⟩ := hopt Q hQ [true]
  exact hm v hl (hv.trans hq)


theorem simulate_all_complete_iff_all_native_sound (P : ProofMap) :
    (∀ Q, IsProofSystem Q → Simulates Q P) ↔
      ∀ Q, Nonempty (TM2ComputableInPolyTime id id Q) → ProofMapSound Q → Simulates Q P := by
  constructor
  · intro h Q hn hs
    have H := h (joinProofMap Q treeHilbertCandidate)
      (joinProofMap_isProofSystem_right hn hs treeHilbert_isProofSystem)
    exact simulates_trans H (pSimulates_implies_simulates (joinProofMap_psimulates_left hs))
  · intro h Q hQ
    exact h Q hQ.1 hQ.2.1

theorem psimulate_all_complete_iff_all_native_sound (P : ProofMap) :
    (∀ Q, IsProofSystem Q → PSimulates Q P) ↔
      ∀ Q, Nonempty (TM2ComputableInPolyTime id id Q) → ProofMapSound Q → PSimulates Q P := by
  constructor
  · intro h Q hn hs
    have H := h (joinProofMap Q treeHilbertCandidate)
      (joinProofMap_isProofSystem_right hn hs treeHilbert_isProofSystem)
    exact pSimulates_trans H (joinProofMap_psimulates_left hs)
  · intro h Q hQ
    exact h Q hQ.1 hQ.2.1

end NextRiemannChallenge.CampaignXXVI


namespace NextRiemannChallenge.CampaignXXVI
open Turing NativeDispatch NativeRegister Polynomial

/-- Native all-input certificate equality test. The first frame is a claimed
conclusion; the rest is an arbitrary proof word. -/
def claimCheck (P : ProofMap) : ProofWord → Bool :=
  rawPairEqual ∘ keepHead (encodeBitDigits ∘ List.reverse) ∘ keepHead P

def claimPacket (p w : ProofWord) : ProofWord := encodeBitDigits p ++ w

theorem claimCheck_native {P : ProofMap} (h : RawNative P) :
    RawNative (fun w => [claimCheck P w]) := by
  have h1 : RawNative (keepHead P) := nativeKeep h
  have h2 : RawNative (keepHead (encodeBitDigits ∘ List.reverse)) :=
    nativeKeep (nativeComp ⟨reverseWord_native⟩ frameWord_native)
  have h3 : RawNative (fun w => [rawPairEqual w]) := by
    exact ⟨{rawPairEqual_native with outputsFun := rawPairEqual_native.outputsFun}⟩
  exact nativeComp (nativeComp h1 h2) h3

theorem claimCheck_packet (P : ProofMap) (p w : ProofWord) :
    claimCheck P (claimPacket p w) = true ↔ p = P w := by
  simp only [claimCheck, claimPacket, Function.comp_apply, keepHead_encode]
  exact rawPairEqual_encoding p (P w)

/-- Read the first frame, discarding its arbitrary suffix. Invalid frames
produce the empty raw word. -/
def claimRead : ProofMap := unframeOne ∘ keepHead (fun _ => [])

theorem claimRead_native : RawNative claimRead :=
  nativeComp (nativeKeep (nativeConst [])) unframeOne_native

theorem claimRead_scan (w : ProofWord) :
    claimRead w = if (scanFrame w).2.2 then (scanFrame w).1 else [] := by
  unfold claimRead
  simp only [Function.comp_apply, keepHead]
  cases h : scanFrame w with
  | mk a rest =>
    rcases rest with ⟨s,b⟩
    cases b
    · rfl
    · simp only [ite_true, List.append_nil]
      simpa only [List.append_nil] using unframeOne_exact a []

theorem claimRead_packet (p w : ProofWord) :
    claimRead (claimPacket p w) = p := by
  simp [claimRead_scan, claimPacket, scanFrame_encode]

theorem claimCheck_sound {P : ProofMap} (hP : ProofMapSound P) {w : ProofWord}
    (h : claimCheck P w = true) :
    ∃ p : Formula, p.Tautology ∧ claimRead w = encodeFormula p := by
  cases hw : scanFrame w with
  | mk a rest =>
    rcases rest with ⟨s,b⟩
    cases b
    · have he : keepHead P w = [] := by simp [keepHead,hw]
      rw [claimCheck,Function.comp_apply,Function.comp_apply,he] at h
      change rawPairEqual [] = true at h
      contradiction
    · have he : keepHead P w = encodeBitDigits a ++ P s := by simp [keepHead,hw]
      rw [claimCheck,Function.comp_apply,Function.comp_apply,he,keepHead_encode] at h
      have hEq : a = P s := (rawPairEqual_encoding a (P s)).mp h
      obtain ⟨p,hp,hout⟩ := hP s
      exact ⟨p,hp,by simp [claimRead_scan,hw,hEq,hout]⟩

/-- Soundness is required even for malformed inputs, not only the promise
packets. The witness relation accepts only a single Boolean bit. -/
def NativeClaimVerifier (V : ProofWord → Bool) : Prop :=
  RawNative (fun w => [V w]) ∧
    ∀ w, V w = true → ∃ p : Formula, p.Tautology ∧ claimRead w = encodeFormula p

theorem claimCheck_verifier {P : ProofMap} (hP : IsProofSystem P) :
    NativeClaimVerifier (claimCheck P) :=
  ⟨claimCheck_native hP.1, fun _ h => claimCheck_sound hP.2.1 h⟩

/-- Preserve an exact framed copy of the raw input after the verifier's
one-bit response. Every operation is a previously certified native machine. -/
def claimRelayPre (V : ProofWord → Bool) : ProofMap :=
  unframeOne ∘ mapHead (fun w => [V w]) ∘
    (fun w : ProofWord => w ++ w) ∘ encodeBitDigits

theorem claimRelayPre_native {V : ProofWord → Bool} (h : RawNative (fun w => [V w])) :
    RawNative (claimRelayPre V) :=
  nativeComp (nativeComp (nativeComp frameWord_native ⟨duplicateWord_native⟩)
    (nativeMap h)) unframeOne_native

theorem claimRelayPre_exact (V : ProofWord → Bool) (w : ProofWord) :
    claimRelayPre V w = V w :: encodeBitDigits w := by
  simp only [claimRelayPre,Function.comp_apply,mapHead_encode,unframeOne_exact,List.singleton_append]

def claimFallback : Formula := Formula.bot.imp Formula.bot

theorem claimFallback_true : claimFallback.Tautology := by
  intro v; exact id

def claimRelay (V : ProofWord → Bool) : ProofMap :=
  choose (claimRead ∘ unframeOne) (fun _ => encodeFormula claimFallback) ∘ claimRelayPre V

theorem claimRelay_native {V : ProofWord → Bool} (h : RawNative (fun w => [V w])) :
    RawNative (claimRelay V) :=
  nativeComp (claimRelayPre_native h)
    (choose_native (nativeComp unframeOne_native claimRead_native)
      (nativeConst (encodeFormula claimFallback)))

theorem claimRelay_exact (V : ProofWord → Bool) (w : ProofWord) :
    claimRelay V w = if V w then claimRead w else encodeFormula claimFallback := by
  simp only [claimRelay,Function.comp_apply,claimRelayPre_exact]
  cases h : V w
  · simp
  · rw [choose_true]
    have he : unframeOne (encodeBitDigits w) = w := by
      simpa only [List.append_nil] using unframeOne_exact w []
    simp [he]

theorem claimRelay_sound {V : ProofWord → Bool} (hV : NativeClaimVerifier V) :
    ProofMapSound (claimRelay V) := by
  intro w
  rw [claimRelay_exact]
  cases h : V w
  · exact ⟨claimFallback,claimFallback_true,rfl⟩
  · simpa only [Bool.true_eq,ite_true] using hV.2 w h

theorem claimRelay_accepts {V : ProofWord → Bool} (p w : ProofWord)
    (h : V (claimPacket p w) = true) :
    claimRelay V (claimPacket p w) = p := by simp [claimRelay_exact,h,claimRead_packet]

theorem claimPacket_length (p w : ProofWord) :
    (claimPacket p w).length = 2*p.length + 1 + w.length := by
  unfold claimPacket
  simp [encodeBitDigits_length]

/-- A resource bound for actual encoded conclusions. The envelope is separate
from the semantic promise so an exponentially padded formula cannot silently
pass as a polynomial-size circuit reduction. -/
def SliceCoverage {ι : Type} (P : ProofMap) (F : ι → Formula) (Strong : ι → Prop)
    (size : ι → ℕ) : Prop :=
  ∃ B : Polynomial ℕ, ∀ i, Strong i → ∃ w,
    P w = encodeFormula (F i) ∧ w.length ≤ B.eval (size i)

def SliceVerifier {ι : Type} (F : ι → Formula) (Strong : ι → Prop)
    (size : ι → ℕ) : Prop :=
  ∃ V : ProofWord → Bool, NativeClaimVerifier V ∧ ∃ B : Polynomial ℕ,
    ∀ i, Strong i → ∃ w,
      V (claimPacket (encodeFormula (F i)) w) = true ∧
      w.length ≤ B.eval (size i)

theorem sliceCoverage_verifier {ι : Type} {P : ProofMap} (hP : IsProofSystem P)
    {F : ι → Formula} {Strong : ι → Prop} {size : ι → ℕ}
    (h : SliceCoverage P F Strong size) : SliceVerifier F Strong size := by
  obtain ⟨B,hB⟩ := h
  refine ⟨claimCheck P,claimCheck_verifier hP,B,?_⟩
  intro i hi
  obtain ⟨w,hw,hLen⟩ := hB i hi
  exact ⟨w,(claimCheck_packet P _ _).mpr hw.symm,hLen⟩

theorem sliceCoverage_transfer {ι : Type} {P Q : ProofMap}
    {F : ι → Formula} {Strong : ι → Prop} {size : ι → ℕ}
    (h : SliceCoverage Q F Strong size) (hPQ : Simulates Q P) :
    SliceCoverage P F Strong size := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨A,hA⟩ := hPQ
  refine ⟨A.comp B,?_⟩
  intro i hi
  obtain ⟨w,hw,hLen⟩ := hB i hi
  obtain ⟨v,hv,hvlen⟩ := hA w
  refine ⟨v,hv.trans hw,?_⟩
  rw [Polynomial.eval_comp]
  exact hvlen.trans (natPolynomial_eval_monotone A hLen)

end NextRiemannChallenge.CampaignXXVI


namespace NextRiemannChallenge.CampaignXXVI
open Turing NativeDispatch NativeRegister Polynomial

theorem sliceVerifier_coverage {ι : Type} {F : ι → Formula} {Strong : ι → Prop}
    {size : ι → ℕ} (C : Polynomial ℕ)
    (hC : ∀ i, (encodeFormula (F i)).length ≤ C.eval (size i))
    (h : SliceVerifier F Strong size) :
    ∃ P, IsProofSystem P ∧ SliceCoverage P F Strong size := by
  obtain ⟨V,hV,B,hB⟩ := h
  have hs := claimRelay_sound hV
  refine ⟨joinProofMap (claimRelay V) treeHilbertCandidate,
    joinProofMap_isProofSystem_right (claimRelay_native hV.1) hs treeHilbert_isProofSystem,
    2*C+B+2,?_⟩
  intro i hi
  obtain ⟨w,hw,hlen⟩ := hB i hi
  refine ⟨true :: claimPacket (encodeFormula (F i)) w,
    (joinProofMap_true hs _).trans (claimRelay_accepts _ _ hw),?_⟩
  simp only [List.length_cons,claimPacket_length,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_ofNat]
  have hc := hC i
  omega

theorem sliceCoverage_exists_iff_verifier {ι : Type} {F : ι → Formula} {Strong : ι → Prop}
    {size : ι → ℕ} (C : Polynomial ℕ)
    (hC : ∀ i, (encodeFormula (F i)).length ≤ C.eval (size i)) :
    (∃ P, IsProofSystem P ∧ SliceCoverage P F Strong size) ↔ SliceVerifier F Strong size :=
  ⟨fun ⟨_,hP,h⟩ => sliceCoverage_verifier hP h, sliceVerifier_coverage C hC⟩

theorem sliceCoverage_polyBounded {ι : Type} {F : ι → Formula} {Strong : ι → Prop}
    {size : ι → ℕ} {P : ProofMap} (hP : PolyBounded P) (C : Polynomial ℕ)
    (hC : ∀ i, (encodeFormula (F i)).length ≤ C.eval (size i))
    (hT : ∀ i, Strong i → (F i).Tautology) :
    SliceCoverage P F Strong size := by
  obtain ⟨B,hB⟩ := hP
  refine ⟨B.comp C,?_⟩
  intro i hi
  obtain ⟨w,hw,hLen⟩ := hB (F i) (hT i hi)
  refine ⟨w,hw,?_⟩
  rw [Polynomial.eval_comp]
  exact hLen.trans (natPolynomial_eval_monotone B (hC i))

/-- Optimality does not create a new coupling to one distinguished proof
slice: the available polynomial-length certificates transfer by the ordinary
simulation bound. This does not assume an optimal system exists. -/
theorem sliceOptimal_factorization {ι : Type} {F : ι → Formula} {Strong : ι → Prop}
    {size : ι → ℕ} (C : Polynomial ℕ)
    (hC : ∀ i, (encodeFormula (F i)).length ≤ C.eval (size i)) :
    (∃ P, IsProofSystem P ∧ (∀ Q, IsProofSystem Q → Simulates Q P) ∧
      SliceCoverage P F Strong size) ↔
      (¬ NoOptimalProofSystem ∧ SliceVerifier F Strong size) := by
  classical
  constructor
  · rintro ⟨P,hP,hopt,hS⟩
    exact ⟨fun h => h ⟨P,hP,hopt⟩,sliceCoverage_verifier hP hS⟩
  · rintro ⟨hO,hV⟩
    have hExists : ∃ P, IsProofSystem P ∧ ∀ Q, IsProofSystem Q → Simulates Q P := by
      by_contra hn
      exact hO hn
    obtain ⟨P,hP,hopt⟩ := hExists
    obtain ⟨Q,hQ,hCov⟩ := sliceVerifier_coverage C hC hV
    exact ⟨P,hP,hopt,sliceCoverage_transfer hCov (hopt Q hQ)⟩

theorem slicePOptimal_factorization {ι : Type} {F : ι → Formula} {Strong : ι → Prop}
    {size : ι → ℕ} (C : Polynomial ℕ)
    (hC : ∀ i, (encodeFormula (F i)).length ≤ C.eval (size i)) :
    (∃ P, IsProofSystem P ∧ (∀ Q, IsProofSystem Q → PSimulates Q P) ∧
      SliceCoverage P F Strong size) ↔
      (¬ NoPOptimalProofSystem ∧ SliceVerifier F Strong size) := by
  classical
  constructor
  · rintro ⟨P,hP,hopt,hS⟩
    exact ⟨fun h => h ⟨P,hP,hopt⟩,sliceCoverage_verifier hP hS⟩
  · rintro ⟨hO,hV⟩
    have hExists : ∃ P, IsProofSystem P ∧ ∀ Q, IsProofSystem Q → PSimulates Q P := by
      by_contra hn
      exact hO hn
    obtain ⟨P,hP,hopt⟩ := hExists
    obtain ⟨Q,hQ,hCov⟩ := sliceVerifier_coverage C hC hV
    exact ⟨P,hP,hopt,sliceCoverage_transfer hCov (pSimulates_implies_simulates (hopt Q hQ))⟩

theorem encodeFormula_nonempty (p : Formula) : encodeFormula p ≠ [] := by
  cases p <;> simp [encodeFormula]

theorem claimRead_empty : claimRead [] = [] := rfl

theorem claimVerifier_reject_empty {V : ProofWord → Bool} (hV : NativeClaimVerifier V) :
    V [] = false := by
  cases h : V [] with
  | false => rfl
  | true =>
    obtain ⟨p,_,hp⟩ := hV.2 [] h
    rw [claimRead_empty] at hp
    exact False.elim (encodeFormula_nonempty p hp.symm)

/-- A native reduction must reflect tautologicity on ALL raw words, not
merely always output a hard table decorated with the input syntax. -/
def NativeReflectingMap (R : ProofMap) : Prop :=
  RawNative R ∧ ∀ b, ProofMapSound (fun _ => R b) → ProofMapSound (fun _ => b)

theorem claimVerifier_pullback {V : ProofWord → Bool} {R : ProofMap}
    (hV : NativeClaimVerifier V) (hR : NativeReflectingMap R) :
    NativeClaimVerifier (V ∘ mapHead R) := by
  refine ⟨nativeComp (nativeMap hR.1) hV.1,?_⟩
  intro w h
  change V (mapHead R w) = true at h
  cases hw : scanFrame w with
  | mk a rest =>
    rcases rest with ⟨s,b⟩
    cases b
    · have hm : mapHead R w = [] := by simp [mapHead,hw]
      rw [hm,claimVerifier_reject_empty hV] at h
      contradiction
    · have hm : mapHead R w = claimPacket (R a) s := by simp [mapHead,hw,claimPacket]
      rw [hm] at h
      obtain ⟨p,hp,hout⟩ := hV.2 _ h
      rw [claimRead_packet] at hout
      obtain ⟨q,hq,houtq⟩ := hR.2 a (fun _ => ⟨p,hp,hout⟩) []
      exact ⟨q,hq,by simp [claimRead_scan,hw,houtq]⟩

theorem pullback_packet (V : ProofWord → Bool) (R : ProofMap) (p w : ProofWord) :
    (V ∘ mapHead R) (claimPacket p w) = V (claimPacket (R p) w) := by
  simp only [Function.comp_apply,claimPacket,mapHead_encode]

/-- Exact missing semantic reduction step, with a polynomial-size strong
promise output. No claim that such a reduction exists for full truth tables. -/
def NativeSliceReduction {ι : Type} (F : ι → Formula) (Strong : ι → Prop)
    (size : ι → ℕ) : Prop :=
  ∃ R : ProofMap, NativeReflectingMap R ∧ ∃ C : Polynomial ℕ,
    ∀ p : Formula, p.Tautology → ∃ i, Strong i ∧
      R (encodeFormula p) = encodeFormula (F i) ∧
      size i ≤ C.eval (encodeFormula p).length

theorem sliceVerifier_full_coverage {ι : Type} {F : ι → Formula} {Strong : ι → Prop}
    {size : ι → ℕ} (hS : SliceVerifier F Strong size) (hR : NativeSliceReduction F Strong size) :
    ∃ P, IsProofSystem P ∧ PolyBounded P := by
  obtain ⟨V,hV,B,hB⟩ := hS
  obtain ⟨R,hR,C,hC⟩ := hR
  let W := V ∘ mapHead R
  have hW : NativeClaimVerifier W := claimVerifier_pullback hV hR
  have hFull : SliceVerifier (fun p : Formula => p) Formula.Tautology
      (fun p => (encodeFormula p).length) := by
    refine ⟨W,hW,B.comp C,?_⟩
    intro p hp
    obtain ⟨i,hi,hr,hsize⟩ := hC p hp
    obtain ⟨w,hw,hLen⟩ := hB i hi
    refine ⟨w,?_,?_⟩
    · change (V ∘ mapHead R) (claimPacket (encodeFormula p) w) = true
      rwa [pullback_packet,hr]
    · rw [Polynomial.eval_comp]
      exact hLen.trans (natPolynomial_eval_monotone B hsize)
  have hC' : ∀ p : Formula, (encodeFormula p).length ≤
      (Polynomial.X : Polynomial ℕ).eval (encodeFormula p).length := by simp
  exact sliceVerifier_coverage Polynomial.X hC' hFull

/-- The uninformative map to a fixed true hard-table claim cannot be a
reflecting reduction: already the encoded bottom is a counterexample. -/
theorem constant_tautology_not_reflecting (p : Formula) (hp : p.Tautology) :
    ¬ NativeReflectingMap (fun _ => encodeFormula p) := by
  intro h
  obtain ⟨q,hq,he⟩ := h.2 (encodeFormula Formula.bot) (fun _ => ⟨p,hp,rfl⟩) []
  have : Formula.bot = q := encodeFormula_injective he
  subst q
  exact hq (fun _ => False)

end NextRiemannChallenge.CampaignXXVI


namespace NextRiemannChallenge.CampaignXXVI
open Turing NativeDispatch Polynomial

/-- A full, explicitly indexed truth table, not a succinct circuit
description. The size threshold is charged in unary. -/
structure GapInstance where
  n : ℕ
  s : ℕ
  table : FullTable n

def gapClaim (i : GapInstance) : Formula := uniFullLowerBound i.table i.s

def gapStrong (i : GapInstance) : Prop :=
  0 < i.s ∧ ¬ Realizable i.n (2*i.s) i.table

def gapSize (i : GapInstance) : ℕ := 2^i.n + i.n + i.s + 1

noncomputable def gapFormulaBudget : Polynomial ℕ :=
  (((28*X+6)*(X+2+X+2*X*X)+6)*X+(28*X+6)*X+11)*(2*X*X+3)

theorem gapClaim_bits (i : GapInstance) :
    (encodeFormula (gapClaim i)).length ≤ gapFormulaBudget.eval (gapSize i) := by
  have hb := uniFullLowerBound_bits i.table i.s
  simp only [gapClaim]
  refine hb.trans ?_
  have hL : 1 ≤ gapSize i := by unfold gapSize; exact Nat.le_add_left 1 _
  have hp : 0 < 2^i.n := by positivity
  have hR : 2^i.n ≤ gapSize i := by unfold gapSize; omega
  have hn : i.n ≤ gapSize i := by unfold gapSize; omega
  have hs : i.s ≤ gapSize i := by unfold gapSize; omega
  have hsize : (i.s*2^i.n).size ≤ gapSize i * gapSize i :=
    (nat_size_le_self _).trans (Nat.mul_le_mul hs hR)
  simp only [gapFormulaBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  apply Nat.mul_le_mul
  · gcongr
  · rw [Nat.mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsize) 3

theorem gapClaim_exact (i : GapInstance) :
    (gapClaim i).Tautology ↔ ¬ Realizable i.n i.s i.table :=
  uniFullLowerBound_exact i.table i.s

theorem gapStrong_taut (i : GapInstance) (h : gapStrong i) : (gapClaim i).Tautology := by
  apply (gapClaim_exact i).mpr
  intro hc
  exact h.2 (realizable_monotone (by omega) hc)

theorem gapStrong_EF (i : GapInstance) (h : gapStrong i) :
    ∃ Γ : List Formula, EFProof (gapClaim i) Γ :=
  efrege_complete _ (gapStrong_taut i h)

theorem gapStrong_native (i : GapInstance) (h : gapStrong i) :
    ∃ w, treeHilbertCandidate w = encodeFormula (gapClaim i) :=
  treeHilbert_isProofSystem.2.2 _ (gapStrong_taut i h)

def andGap : GapInstance := ⟨2,1,andTable⟩

theorem andGap_strong : gapStrong andGap :=
  ⟨by decide,andTable_not_realizable_two⟩

theorem andGap_exact_minimum :
    ¬ Realizable 2 2 andGap.table ∧ Realizable 2 3 andGap.table :=
  ⟨andTable_not_realizable_two,andTable_realizable_three⟩

theorem andGap_native_nonvacuous :
    ∃ w, treeHilbertCandidate w = encodeFormula (gapClaim andGap) :=
  gapStrong_native andGap andGap_strong

theorem andGap_EF_nonvacuous :
    ∃ Γ : List Formula, EFProof (gapClaim andGap) Γ :=
  gapStrong_EF andGap andGap_strong

theorem gapStrong_exists_of_count (n s : ℕ) (hs : 0<s)
    (h : (2*s)*(n+2+2*s+2*(2*s)*(2*s))^(2*s) < 2^(2^n)) :
    ∃ i : GapInstance, i.n=n ∧ i.s=s ∧ gapStrong i := by
  obtain ⟨f,hf⟩ := hardTables_nonempty_of_count n (2*s) h
  exact ⟨⟨n,s,f⟩,rfl,rfl,hs,hf⟩

/-- The selected factor-two gap proof barrier. A single proof system
must cover every hard truth table and every positive weak threshold;
proof length is polynomial in the full table and unary threshold.
Negation asserts failure of such uniform certificates, not absence of
proofs of individual true claims. -/
def CircuitGapProofBarrier : Prop :=
  ¬ ∃ P, IsProofSystem P ∧ SliceCoverage P gapClaim gapStrong gapSize

theorem circuitGapProofBarrier_iff_no_native_certificate :
    CircuitGapProofBarrier ↔ ¬ SliceVerifier gapClaim gapStrong gapSize := by
  unfold CircuitGapProofBarrier
  rw [sliceCoverage_exists_iff_verifier gapFormulaBudget gapClaim_bits]

theorem circuitGapProofBarrier_implies_cookReckhow :
    CircuitGapProofBarrier → NoPolyBoundedProofSystem := by
  intro h
  rintro ⟨P,hP,hB⟩
  exact h ⟨P,hP,sliceCoverage_polyBounded hB gapFormulaBudget gapClaim_bits gapStrong_taut⟩

/-- The converse would follow from an actual native promise reduction.
The hypothesis is exposed, not supplied by an unimplemented oracle. -/
theorem circuitGapProofBarrier_iff_cookReckhow_of_reflecting_map
    (hR : NativeSliceReduction gapClaim gapStrong gapSize) :
    CircuitGapProofBarrier ↔ NoPolyBoundedProofSystem := by
  refine ⟨circuitGapProofBarrier_implies_cookReckhow,?_⟩
  intro h
  rw [circuitGapProofBarrier_iff_no_native_certificate]
  intro hV
  exact h (sliceVerifier_full_coverage hV hR)

theorem gapOptimal_factorization :
    (∃ P, IsProofSystem P ∧ (∀ Q, IsProofSystem Q → Simulates Q P) ∧
      SliceCoverage P gapClaim gapStrong gapSize) ↔
      (¬ NoOptimalProofSystem ∧ SliceVerifier gapClaim gapStrong gapSize) :=
  sliceOptimal_factorization gapFormulaBudget gapClaim_bits

theorem gapPOptimal_factorization :
    (∃ P, IsProofSystem P ∧ (∀ Q, IsProofSystem Q → PSimulates Q P) ∧
      SliceCoverage P gapClaim gapStrong gapSize) ↔
      (¬ NoPOptimalProofSystem ∧ SliceVerifier gapClaim gapStrong gapSize) :=
  slicePOptimal_factorization gapFormulaBudget gapClaim_bits

theorem constant_gap_claim_not_reflecting (i : GapInstance) (h : gapStrong i) :
    ¬ NativeReflectingMap (fun _ => encodeFormula (gapClaim i)) :=
  constant_tautology_not_reflecting _ (gapStrong_taut i h)

/-- Input relabeling preserves the exact frozen gate budget, including
arbitrary selected earlier output wires. -/
def relabelGate {I J : Type} (f : I → J) {s : ℕ} : BoolGate I s → BoolGate J s
  | .input i => .input (f i)
  | .const b => .const b
  | .neg i => .neg i
  | .conj i j => .conj i j
  | .disj i j => .disj i j

def relabelCircuit {I J : Type} (f : I → J) {s : ℕ} : BoolCircuit I s → BoolCircuit J s
  | .nil => .nil
  | .snoc c g => .snoc (relabelCircuit f c) (relabelGate f g)

theorem relabelGate_eval {I J : Type} (f : I → J) {s : ℕ} (g : BoolGate I s)
    (x : J → Bool) (w : Fin s → Bool) :
    (relabelGate f g).eval x w = g.eval (x ∘ f) w := by
  cases g <;> rfl

theorem relabelCircuit_eval {I J : Type} (f : I → J) {s : ℕ} (c : BoolCircuit I s)
    (x : J → Bool) :
    (relabelCircuit f c).eval x = c.eval (x ∘ f) := by
  induction c with
  | nil => rfl
  | snoc c g ih =>
    simp only [relabelCircuit,BoolCircuit.eval,relabelGate_eval,ih]

/-- Canonical total completion of adjacency inputs: delete loops and
require both directed bits of an edge. No graph promise is smuggled into
the full truth table. -/
def completeGraphBits {n : ℕ} (x : Fin n × Fin n → Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ x (u,v) = true ∧ x (v,u) = true
  symm := ⟨by intro a b h; exact ⟨Ne.symm h.1,h.2.2,h.2.1⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

theorem graphBits_true {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) :
    graphBits G (a,b) = true ↔ G.Adj a b := by
  classical
  simp [graphBits]

theorem completeGraphBits_exact {n : ℕ} (G : SimpleGraph (Fin n)) :
    completeGraphBits (graphBits G) = G := by
  ext a b
  constructor
  · intro h
    exact (graphBits_true G a b).mp h.2.1
  · intro h
    exact ⟨h.ne,(graphBits_true G a b).mpr h,(graphBits_true G b a).mpr h.symm⟩

noncomputable def fullCliqueTable (n k : ℕ) : FullTable (n*n) := by
  classical
  exact fun x => decide (∃ S : Finset (Fin n),
    (completeGraphBits (x ∘ finProdFinEquiv)).IsNClique k S)

theorem fullCliqueTable_exact (n k : ℕ) (G : SimpleGraph (Fin n)) :
    fullCliqueTable n k (graphBits G ∘ finProdFinEquiv.symm) = true ↔
      ∃ S : Finset (Fin n), G.IsNClique k S := by
  classical
  have he : (graphBits G ∘ finProdFinEquiv.symm) ∘
      (finProdFinEquiv : Fin n × Fin n ≃ Fin (n*n)) = graphBits G := by
    funext p
    simp
  simp [fullCliqueTable,he,completeGraphBits_exact]

theorem realizable_clique_restrict {n k s : ℕ}
    (hc : Realizable (n*n) s (fullCliqueTable n k)) :
    ∃ (c : BoolCircuit (Fin n × Fin n) s) (out : Fin s),
      ∀ G : SimpleGraph (Fin n), c.eval (graphBits G) out = true ↔
        ∃ S : Finset (Fin n), G.IsNClique k S := by
  obtain ⟨c,out,h⟩ := hc
  refine ⟨relabelCircuit finProdFinEquiv.symm c,out,fun G => ?_⟩
  rw [relabelCircuit_eval,h]
  exact fullCliqueTable_exact n k G

/-- Frozen CLIQUE hardness produces hard full-table circuit claims,
but this measures table length 2^(n*n), not clique vertex count n.
No short-proof conclusion is inferred from semantic hardness alone. -/
theorem cliqueLowerBound_gap_claims (h : CliqueLowerBound) (d a : ℕ) (ha : 0<a) :
    ∃ n k : ℕ, 0<n ∧ k≤n ∧
      gapStrong ⟨n*n,a*(n+1)^d,fullCliqueTable n k⟩ := by
  obtain ⟨n,k,hn,hk,hLB⟩ := h d (2*a) (by omega)
  refine ⟨n,k,hn,hk,?_⟩
  constructor
  · exact Nat.mul_pos ha (pow_pos (by omega) _)
  · intro hc
    obtain ⟨c,o,hc⟩ := realizable_clique_restrict hc
    have hcontr := hLB _ c o hc
    rw [Nat.mul_assoc] at hcontr
    exact (Nat.lt_irrefl _) hcontr

end NextRiemannChallenge.CampaignXXVI

namespace NextRiemannChallenge.CampaignXXVI
open Polynomial

/-- Exact data tape. Both parameters use self-delimiting unary fields;
the remaining bits are the genuine lexicographic full truth table. -/
def gapTape (i : GapInstance) : List Bool :=
  encodeBitDigits (List.replicate i.n true) ++
    encodeBitDigits (List.replicate i.s true) ++
    List.ofFn (i.table ∘ uniFullRows i.n)

theorem gapTape_length (i : GapInstance) :
    (gapTape i).length = 2*i.n+2*i.s+2+2^i.n := by
  simp [gapTape,encodeBitDigits_length]
  omega

theorem gapTape_size_bounds (i : GapInstance) :
    gapSize i ≤ (gapTape i).length ∧ (gapTape i).length ≤ 2*gapSize i := by
  rw [gapTape_length,gapSize]
  have h : 0 < 2^i.n := by positivity
  omega

theorem gapTape_injective : Function.Injective gapTape := by
  rintro ⟨n,s,f⟩ ⟨n',s',f'⟩ h
  unfold gapTape at h
  simp only [List.append_assoc] at h
  obtain ⟨hn,h1⟩ := encodeBitDigits_prefix _ _ _ _ h
  have hn' : n = n' := by
    simpa using congrArg List.length hn
  subst n'
  obtain ⟨hs,h2⟩ := encodeBitDigits_prefix _ _ _ _ h1
  have hs' : s = s' := by
    simpa using congrArg List.length hs
  subst s'
  have he : f = f' := by
    funext x
    obtain ⟨r,rfl⟩ := uniFullRows_surjective n x
    have hrow := congrArg (fun l : List Bool => l[r.val]?) h2
    simpa [Function.comp_apply] using hrow
  subst f'
  rfl

theorem four_mul_le_two_pow (n : ℕ) (hn : 4≤n) : 4*n ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- An explicit Shannon-scale counting window: at thresholds t satisfying
32*n*t ≤ 2^n, at least half of all full tables are not realizable.
The proof charges the actual frozen input and output gate conventions. -/
theorem half_tables_hard (n t : ℕ) (hn : 4≤n) (ht : 32*n*t ≤ 2^n) :
    2^(2^n-1) ≤ (hardTables n t).card := by
  let N : ℕ := 2^n
  have hnN : 4*n ≤ N := four_mul_le_two_pow n hn
  have hN : 2≤N := by omega
  have htN : t ≤ N := calc
    t ≤ 32*n*t := by
      have h : 1 ≤ 32*n := by omega
      simpa using Nat.mul_le_mul_right t h
    _ ≤ N := ht
  have hNN : N≤N*N := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left N (show 1≤N by omega)
  have hpow : 2^(2*n+3) = 8*N*N := by
    rw [pow_add,pow_mul]
    have he : (2^2)^n = N*N := by
      rw [pow_succ,pow_one,mul_pow]
    rw [he]
    ring
  have hG : n+2+t+2*t*t ≤ 2^(2*n+3) := by
    rw [hpow]
    calc
      n+2+t+2*t*t ≤ N+N+N+2*N*N := by gcongr; omega
      _ ≤ 8*N*N := by nlinarith
  have ht2 : (2*n+3)*t ≤ 8*n*t :=
    Nat.mul_le_mul_right t (by omega)
  have hh : 4*((2*n+3)*t) ≤ N := calc
    4*((2*n+3)*t) ≤ 4*(8*n*t) := Nat.mul_le_mul_left _ ht2
    _ = 32*n*t := by ring
    _ ≤ N := ht
  have he : n+(2*n+3)*t ≤ N-1 := by omega
  have hEasy : (easyTables n t).card ≤ 2^(N-1) := calc
    (easyTables n t).card ≤ t*(n+2+t+2*t*t)^t := easyTables_card n t
    _ ≤ N*(2^(2*n+3))^t := Nat.mul_le_mul htN (Nat.pow_le_pow_left hG _)
    _ = 2^(n+(2*n+3)*t) := by
      change 2^n*(2^(2*n+3))^t= _
      rw [← pow_mul, ← pow_add]
    _ ≤ 2^(N-1) := Nat.pow_le_pow_right (by decide) he
  have hsum := hardTables_card_exact n t
  change (hardTables n t).card + (easyTables n t).card = 2^N at hsum
  have hdouble : 2^(N-1)+2^(N-1)=2^N := by
    conv_rhs => rw [show N=(N-1)+1 by omega,pow_succ]
    omega
  change 2^(N-1) ≤ (hardTables n t).card
  omega

theorem half_tables_factor_two_gap (n s : ℕ) (hn : 4≤n) (hs : 0<s)
    (h : 64*n*s ≤ 2^n) :
    2^(2^n-1) ≤ (hardTables n (2*s)).card ∧
      ∀ f ∈ hardTables n (2*s), gapStrong ⟨n,s,f⟩ := by
  have h' : 32*n*(2*s) ≤ 2^n := by nlinarith
  refine ⟨half_tables_hard n (2*s) hn h',?_⟩
  intro f hf
  exact ⟨hs,(hardTables_iff n (2*s) f).mp hf⟩

/-- Exact mass of certificate-covered hard tables at any finite budget.
This is a calibration of the selected law, not an additional conjecture. -/
noncomputable def provedHardTables (P : ProofMap) (n s b : ℕ) : Finset (FullTable n) := by
  classical
  exact (hardTables n (2*s)).filter fun f =>
    ∃ w : ProofWord, w.length≤b ∧ P w=encodeFormula (uniFullLowerBound f s)

noncomputable def acceptedHardTables (V : ProofWord → Bool) (n s b : ℕ) : Finset (FullTable n) := by
  classical
  exact (hardTables n (2*s)).filter fun f =>
    ∃ w : ProofWord, w.length≤b ∧ V (claimPacket (encodeFormula (uniFullLowerBound f s)) w)=true

theorem hard_certificate_mass_exact (P : ProofMap) (n s b : ℕ) :
    provedHardTables P n s b = acceptedHardTables (claimCheck P) n s b := by
  classical
  ext f
  simp only [provedHardTables,acceptedHardTables,Finset.mem_filter,claimCheck_packet]
  constructor
  · rintro ⟨hf,w,hw,he⟩
    exact ⟨hf,w,hw,he.symm⟩
  · rintro ⟨hf,w,hw,he⟩
    exact ⟨hf,w,hw,he.symm⟩

theorem hard_certificate_card_exact (P : ProofMap) (n s b : ℕ) :
    (provedHardTables P n s b).card = (acceptedHardTables (claimCheck P) n s b).card := by
  rw [hard_certificate_mass_exact]

end NextRiemannChallenge.CampaignXXVI

namespace NextRiemannChallenge.CampaignXXVI

theorem uniIdentity_realizable :
    ¬ (uniFullLowerBound identityTable 1).Tautology :=
  fun h => (uniFullLowerBound_exact _ _).mp h identityTable_realizable

theorem uniNegation_nonrealizable :
    (uniFullLowerBound negationTable 1).Tautology :=
  (uniFullLowerBound_exact _ _).mpr negationTable_not_realizable

theorem uniNegation_EF :
    ∃ Γ : List Formula, EFProof (uniFullLowerBound negationTable 1) Γ :=
  efrege_complete _ uniNegation_nonrealizable

theorem andGap_one_bit_native :
    ∃ P : ProofMap, IsProofSystem P ∧ P [true] = encodeFormula (gapClaim andGap) :=
  one_bit_tautology_proof_system _ (gapStrong_taut andGap andGap_strong)

theorem finite_gap_claims_short (instances : List GapInstance) (hi : ∀ i ∈ instances, gapStrong i) :
    ∃ P : ProofMap, IsProofSystem P ∧
      ∀ i ∈ instances, ∃ w : ProofWord, P w = encodeFormula (gapClaim i) ∧ w.length ≤ instances.length := by
  have ht : ∀ p ∈ instances.map gapClaim, p.Tautology := by
    intro p hp
    obtain ⟨i,his,rfl⟩ := List.mem_map.mp hp
    exact gapStrong_taut i (hi i his)
  obtain ⟨P,hP,h⟩ := finite_tautology_short_proof_system (instances.map gapClaim) ht
  refine ⟨P,hP,?_⟩
  intro i his
  simpa using h (gapClaim i) (List.mem_map.mpr ⟨i,his,rfl⟩)

theorem native_gap_check_calibration :
    ∃ P : ProofMap, IsProofSystem P ∧
      NativeClaimVerifier (claimCheck P) ∧
      claimCheck P (claimPacket (encodeFormula (gapClaim andGap)) [true]) = true ∧
      claimCheck P [] = false := by
  obtain ⟨P,hP,h⟩ := andGap_one_bit_native
  refine ⟨P,hP,claimCheck_verifier hP,(claimCheck_packet _ _ _).mpr h.symm,?_⟩
  exact claimVerifier_reject_empty (claimCheck_verifier hP)

end NextRiemannChallenge.CampaignXXVI
