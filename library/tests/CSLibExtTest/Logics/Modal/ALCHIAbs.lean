/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.ALCHIAbs

/-!
# Tests for description logics with abstraction and refinement

* **Uniqueness.** The clauses in the type of `alchiAbs` determine its two predicates.
* **All six statements.** An ontology with one statement of each form is satisfiable. In the model,
  two linked objects refine to two linked pairs of parts.
* **Levels.** A labeled inclusion of a concept in itself holds exactly when its level is present. An
  ontology in which one level refines two different coarser levels is unsatisfiable.
* **Ensembles.** If `⊤` abstracts `r(x, y)`, then `A ⊓ ∃r.∃r.¬A` is unsatisfiable at the finer level,
  because the ensembles of the two `r`-edges share an object.
* **Inverse roles.** `A ⊓ ∃r.¬∃r⁻.A` is unsatisfiable.

The proofs use only the clauses in the type of `alchiAbs`, not its construction.
-/

namespace CSLibExtTest.Logics.Modal.ALCHIAbs

open Cslib.Logic.Modal WantedExt.Logic.ALCHIAbsWanted

universe u v w d l

variable {ConceptName : Type u} {RoleName : Type v} {Individual : Type w} {Level : Type l}

/-- The clauses in the type of `alchiAbs` determine both predicates. -/
example [Countable Level] :
    Subsingleton (type_of% (alchiAbs.{u, v, w, d, l} ConceptName RoleName Individual Level)) := by
  constructor
  rintro ⟨s, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ⟨t, h₁', h₂', h₃', h₄', h₅', h₆', h₇'⟩
  have hm : s.models = t.models := by
    funext A st
    cases st <;> simp only [h₁, h₁', h₂, h₂', h₃, h₃', h₄, h₄', h₅, h₅', h₆, h₆']
  have hs : s.satisfiable = t.satisfiable := by
    funext O C L
    simp only [h₇, h₇', IsModel, hm]
  cases s
  cases t
  cases hm
  cases hs
  rfl

/-- `∃R.C`. -/
private abbrev ex (R : Role RoleName) (C : ALCIConcept ConceptName RoleName) :
    ALCIConcept ConceptName RoleName :=
  .triangle R fun _ => C

private theorem mem_ex
    {I : ALC.Interpretation.{u, v, w, d} ConceptName (Role RoleName) Individual}
    {R : Role RoleName} {C : ALCIConcept ConceptName RoleName} {x : I.Domain} :
    x ∈ conceptExtension I (ex R C) ↔
      ∃ y, (x, y) ∈ roleExtension I R ∧ y ∈ conceptExtension I C :=
  ⟨fun ⟨ws, h, hC⟩ => ⟨ws ⟨⟩, h, hC ⟨⟩⟩, fun ⟨y, h, hC⟩ => ⟨fun _ => y, h, fun _ => hC⟩⟩

private theorem mem_and
    {I : ALC.Interpretation.{u, v, w, d} ConceptName (Role RoleName) Individual}
    {C D : ALCIConcept ConceptName RoleName} {x : I.Domain} :
    x ∈ conceptExtension I (C.and D) ↔ x ∈ conceptExtension I C ∧ x ∈ conceptExtension I D := by
  change ¬ (¬ _ ∨ ¬ _) ↔ _ ∧ _
  rw [not_or, not_not, not_not]
  rfl

private theorem mem_not
    {I : ALC.Interpretation.{u, v, w, d} ConceptName (Role RoleName) Individual}
    {C : ALCIConcept ConceptName RoleName} {x : I.Domain} :
    x ∈ conceptExtension I C.not ↔ x ∉ conceptExtension I C :=
  .rfl

private theorem mem_true
    {I : ALC.Interpretation.{u, v, w, d} ConceptName (Role RoleName) Individual} {x : I.Domain} :
    x ∈ conceptExtension I (.true : ALCIConcept ConceptName RoleName) :=
  id

/-- The query `r(x, y)`. -/
private abbrev edge (r : RoleName) : DLQuery ConceptName RoleName := ⟨[0, 1], [.role r 0 1]⟩

private theorem mem_answers_edge
    {I : ALC.Interpretation.{u, v, w, d} ConceptName (Role RoleName) Individual}
    {r : RoleName} {t : List I.Domain} :
    t ∈ queryAnswers I (edge r) ↔ ∃ x y, (x, y) ∈ roleExtension I (.name r) ∧ [x, y] = t :=
  ⟨fun ⟨σ, h, ht⟩ => ⟨σ 0, σ 1, h _ (.head _), ht⟩,
    fun ⟨x, y, h, ht⟩ => ⟨fun n => if n = 0 then x else y, by simpa [AtomHolds] using h, ht⟩⟩

private theorem edge_isFull (r : RoleName) : (edge (ConceptName := ConceptName) r).IsFull := by
  simp [DLQuery.IsFull, DLQuery.atomVars, DLAtom.vars]

private theorem edge_wellFormed (r : RoleName) :
    (edge (ConceptName := ConceptName) r).WellFormed := by
  simp [DLQuery.WellFormed, DLQuery.atomVars, DLAtom.vars]

private theorem isConnected_of {q : DLQuery ConceptName RoleName} {z : ℕ}
    (h : ∀ x ∈ q.atomVars, Relation.ReflTransGen q.Adj z x) : q.IsConnected :=
  have : Std.Symm q.Adj := ⟨fun _ _ ⟨r, h⟩ => ⟨r, h.symm⟩⟩
  fun x hx y hy => (symm (h x hx)).trans (h y hy)

private theorem edge_isConnected (r : RoleName) :
    (edge (ConceptName := ConceptName) r).IsConnected := by
  have h : (edge (ConceptName := ConceptName) r).Adj 0 1 := ⟨r, .inl (.head _)⟩
  exact isConnected_of (z := 0) (by simp [DLQuery.atomVars, DLAtom.vars, Relation.ReflTransGen.refl,
    Relation.ReflTransGen.single h])

/-- A labeled inclusion of a concept in itself holds exactly when its level is present. -/
example [Countable Level] (A : AInterpretation.{u, v, w, d, l} ConceptName RoleName Individual Level)
    (C : ALCIConcept ConceptName RoleName) (L : Level) :
    (alchiAbs ConceptName RoleName Individual Level).1.models A (.labeledCI C C L) ↔
      L ∈ A.levels := by
  simp [(alchiAbs.{u, v, w, d, l} ConceptName RoleName Individual Level).2.1]

/-- The levels form a tree, so an ontology in which one level refines two different coarser levels
is unsatisfiable. -/
example [Countable Level] (O : Ontology ConceptName RoleName Level)
    (q q' : DLQuery ConceptName RoleName) (C C' D : ALCIConcept ConceptName RoleName)
    (L L₁ L₂ L' : Level) (hL : L₁ ≠ L₂) (h₁ : .conceptRefinement L q L₁ C ∈ O.statements)
    (h₂ : .conceptRefinement L q' L₂ C' ∈ O.statements) :
    ¬ (alchiAbs.{u, v, w, d, l} ConceptName RoleName Individual Level).1.satisfiable O D L' := by
  obtain ⟨s, -, -, hr, -, -, -, hs⟩ :=
    alchiAbs.{u, v, w, d, l} ConceptName RoleName Individual Level
  rw [hs]
  rintro ⟨A, hA, ⟨root, -, hroot, hparent, -⟩, -⟩
  have h₁ := ((hr ..).1 (hA _ h₁)).1
  have h₂ := ((hr ..).1 (hA _ h₂)).1
  obtain ⟨hmem, hmem₁⟩ := A.prec_mem _ _ h₁
  have hmem₂ := (A.prec_mem _ _ h₂).2
  refine hL ((hparent L hmem ?_).unique ⟨hmem₁, h₁⟩ ⟨hmem₂, h₂⟩)
  rintro rfl
  exact hroot _ hmem₁ h₁

/-- `L'` : `⊤` abstracts `L` : `r(x, y)`. -/
private def abstractEdges (r : RoleName) (L' L : Level) : Ontology ConceptName RoleName Level where
  statements := [.conceptAbstraction L' .true L (edge r)]
  wellformed := by
    simp [Statement.WellFormed, edge_isFull, edge_wellFormed, edge_isConnected]

/-- An object is in at most one ensemble of its level. When every `r`-edge abstracts to an object,
two consecutive edges abstract to the same one, so their ends agree. -/
example [Countable Level] (A : ConceptName) (r : RoleName) (L' L : Level) :
    ¬ (alchiAbs.{u, v, w, d, l} ConceptName RoleName Individual Level).1.satisfiable
      (abstractEdges r L' L) ((Proposition.atom A).and (ex (.name r) (ex (.name r)
        (.not (.atom A))))) L := by
  obtain ⟨s, -, -, -, ha, -, -, hs⟩ :=
    alchiAbs.{u, v, w, d, l} ConceptName RoleName Individual Level
  rw [hs]
  rintro ⟨I, hI, -, hL, x, hx⟩
  simp only [mem_and, mem_ex, mem_not] at hx
  obtain ⟨hxA, y, hxy, z, hyz, hzA⟩ := hx
  obtain ⟨-, hab⟩ := (ha ..).1 (hI _ (.head _))
  obtain ⟨d₁, -, h₁⟩ := hab _ (mem_answers_edge.2 ⟨x, y, hxy, rfl⟩)
  obtain ⟨d₂, -, h₂⟩ := hab _ (mem_answers_edge.2 ⟨y, z, hyz, rfl⟩)
  obtain rfl := I.ensembleUnique L hL L' d₁ d₂ y ⟨_, h₁, by simp⟩ ⟨_, h₂, by simp⟩
  have h := h₁.symm.trans h₂
  simp only [Option.some.injEq, List.cons.injEq, and_true] at h
  exact hzA (h.2 ▸ h.1 ▸ hxA)

/-- A role and its inverse denote converse relations at every level that is present. -/
example [Countable Level] (O : Ontology ConceptName RoleName Level) (A : ConceptName)
    (r : RoleName) (L : Level) :
    ¬ (alchiAbs.{u, v, w, d, l} ConceptName RoleName Individual Level).1.satisfiable O
      ((Proposition.atom A).and (ex (.name r) (.not (ex (.inv r) (.atom A))))) L := by
  obtain ⟨s, -, -, -, -, -, -, hs⟩ :=
    alchiAbs.{u, v, w, d, l} ConceptName RoleName Individual Level
  rw [hs]
  rintro ⟨I, -, -, hL, x, hx⟩
  simp only [mem_and, mem_ex, mem_not, not_exists, not_and] at hx
  obtain ⟨hxA, y, hxy, h⟩ := hx
  exact h x (((I.inverseCorrect L hL r).diagonalInverse x y).1 hxy) hxA

/-! ### A model of an ontology with all six statements -/

/-- The role names of the example: `part` links the two parts of an object, `link` two objects. -/
private inductive Name
  | part
  | link

open Name

/-- The coarse level `true` has two objects, and the fine level `false` two parts of each. -/
private abbrev Obj : Bool → Type
  | true => Bool
  | false => Bool × Bool

/-- On the coarse level `link` relates the first object to the second. On the fine level `part`
relates the two parts of each object, and `link` the last part of the first object to the first part
of the second. -/
private def rel : (L : Bool) → Name → Obj L → Obj L → Prop
  | true, part, _, _ => False
  | true, link, x, y => x = false ∧ y = true
  | false, part, x, y => x.1 = y.1 ∧ x.2 = false ∧ y.2 = true
  | false, link, x, y => x = (false, true) ∧ y = (true, false)

/-- Every coarse object refines to the pair of its parts. -/
private def twoParts : AInterpretation.{0, 0, 0, 0, 0} Empty Name Empty Bool where
  levels := Set.univ
  prec L L' := L = false ∧ L' = true
  prec_mem _ _ _ := ⟨trivial, trivial⟩
  interp L :=
    { Domain := Obj L
      nonempty_domain := by cases L <;> infer_instance
      modal := ⟨⟨fun
        | .name r, x, ys => rel L r x (ys ⟨⟩)
        | .inv r, x, ys => rel L r (ys ⟨⟩) x⟩, fun _ => Empty.elim⟩
      individual := Empty.elim }
  inverseCorrect _ _ _ := ⟨fun _ _ => .rfl⟩
  rho
    | true, d, false => some [(d, false), (d, true)]
    | _, _, _ => none
  rho_mem L' d L ens h := by cases L' <;> cases L <;> simp_all
  rho_nonempty L' d L ens h := by cases L' <;> cases L <;> simp_all; simp [← h]
  ensembleUnique L _ L' d₁ d₂ d := by
    cases L' <;> cases L <;> simp
    rintro (rfl | rfl) (h | h) <;> simp_all

/-- The query `part(x₀, x₁) ∧ link(x₁, x₂) ∧ part(x₂, x₃)`. -/
private abbrev chain : DLQuery Empty Name :=
  ⟨[0, 1, 2, 3], [.role part 0 1, .role link 1 2, .role part 2 3]⟩

/-- The role query `⊤(x) ∧ link(x, y) ∧ ⊤(y)`. -/
private abbrev linked : DLQuery Empty Name :=
  ⟨[0, 1], [.concept .true 0, .role link 0 1, .concept .true 1]⟩

/-- One statement of each form: every coarse object has a link to or from some object, the coarse
parts are links, and coarse objects and links correspond to fine pairs and linked pairs of parts. -/
private def allForms : Ontology Empty Name Bool where
  statements :=
    [.labeledCI .true (.or (ex (.name link) .true) (ex (.inv link) .true)) true,
      .labeledRI (.name part) (.name link) true,
      .conceptRefinement false (edge part) true .true,
      .conceptAbstraction true .true false (edge part),
      .roleRefinement false chain 2 true linked,
      .roleAbstraction true (.name link) false chain 2]
  wellformed := by
    have hfull : chain.IsFull := by simp [DLQuery.IsFull, DLQuery.atomVars, DLAtom.vars]
    have hwf : chain.WellFormed := by simp [DLQuery.WellFormed, DLQuery.atomVars, DLAtom.vars]
    have h₁ : chain.Adj 0 1 := ⟨part, .inl (by simp)⟩
    have h₂ : chain.Adj 1 2 := ⟨link, .inl (by simp)⟩
    have h₃ : chain.Adj 2 3 := ⟨part, .inl (by simp)⟩
    have hconn : chain.IsConnected := isConnected_of (z := 0) (by
      simp [DLQuery.atomVars, DLAtom.vars, Relation.ReflTransGen.refl,
        Relation.ReflTransGen.single h₁, (Relation.ReflTransGen.single h₁).tail h₂,
        ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃])
    have hl : linked.IsFull ∧ linked.WellFormed ∧ linked.IsRoleQuery :=
      ⟨by simp [DLQuery.IsFull, DLQuery.atomVars, DLAtom.vars],
        by simp [DLQuery.WellFormed, DLQuery.atomVars, DLAtom.vars],
        .true, .true, 0, 1, rfl, .inl ⟨link, rfl⟩⟩
    simp [Statement.WellFormed, edge_isFull, edge_wellFormed, edge_isConnected, hfull, hwf, hconn,
      hl]

/-- All six statements have a common model, in which some coarse object has a link. -/
example : (alchiAbs.{0, 0, 0, 0, 0} Empty Name Empty Bool).1.satisfiable allForms
    (ex (.name link) .true) true := by
  obtain ⟨s, h₁, h₂, h₃, h₄, h₅, h₆, hs⟩ := alchiAbs.{0, 0, 0, 0, 0} Empty Name Empty Bool
  rw [hs]
  refine ⟨twoParts, ?_, ⟨true, trivial, ?_, ?_, ?_⟩, trivial, false,
    mem_ex.2 ⟨true, ⟨rfl, rfl⟩, mem_true⟩⟩
  · change ∀ st ∈ [_, _, _, _, _, _], _
    simp only [List.forall_mem_cons, h₁, h₂, h₃, h₄, h₅, h₆]
    refine ⟨⟨trivial, ?_⟩, ⟨trivial, ?_⟩, ⟨⟨rfl, rfl⟩, ?_⟩, ⟨⟨rfl, rfl⟩, ?_⟩, ⟨⟨rfl, rfl⟩, ?_⟩,
      ⟨⟨rfl, rfl⟩, ?_⟩, nofun⟩
    · rintro (_ | _) -
      · exact .inl (mem_ex.2 ⟨true, ⟨rfl, rfl⟩, mem_true⟩)
      · exact .inr (mem_ex.2 ⟨false, ⟨rfl, rfl⟩, mem_true⟩)
    · exact fun _ h => h.elim
    · exact fun d _ => ⟨_, mem_answers_edge.2 ⟨(d, false), (d, true), ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩
    · intro e he
      obtain ⟨⟨x, i⟩, ⟨y, j⟩, h, rfl⟩ := mem_answers_edge.1 he
      obtain ⟨rfl, rfl, rfl⟩ : x = y ∧ i = false ∧ j = true := h
      exact ⟨x, mem_true, rfl⟩
    · rintro d₁ d₂ ⟨σ, hσ, hd⟩
      obtain ⟨h₁, h₂⟩ : σ 0 = false ∧ σ 1 = true := hσ (.role link 0 1) (by simp)
      obtain ⟨rfl, rfl⟩ : σ 0 = d₁ ∧ σ 1 = d₂ := by simpa using hd
      rw [h₁, h₂]
      refine ⟨[(false, false), (false, true)], [(true, false), (true, true)], rfl,
        ⟨fun n => if n = 0 then (false, false) else if n = 1 then (false, true) else
          if n = 2 then (true, false) else (true, true), ?_, rfl⟩, rfl, rfl⟩
      simp only [List.forall_mem_cons]
      exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, nofun⟩
    · rintro e₁ e₂ he ⟨σ, hσ, h⟩
      obtain ⟨h₁, h₂, -⟩ : (σ 0).1 = (σ 1).1 ∧ (σ 0).2 = false ∧ (σ 1).2 = true :=
        hσ (.role part 0 1) (by simp)
      obtain ⟨h₃, h₄⟩ : σ 1 = (false, true) ∧ σ 2 = (true, false) := hσ (.role link 1 2) (by simp)
      obtain ⟨h₅, -, h₆⟩ : (σ 2).1 = (σ 3).1 ∧ (σ 2).2 = false ∧ (σ 3).2 = true :=
        hσ (.role part 2 3) (by simp)
      obtain ⟨rfl, rfl⟩ := List.append_inj (s₁ := [σ 0, σ 1]) (t₁ := [σ 2, σ 3]) h he.symm
      rw [h₃] at h₁
      rw [h₄] at h₅
      refine ⟨false, true, ⟨rfl, rfl⟩, ?_, ?_⟩
      · rw [h₃, show σ 0 = (false, false) from Prod.ext h₁ h₂]
        rfl
      · rw [h₄, show σ 3 = (true, true) from Prod.ext h₅.symm h₆]
        rfl
  · rintro _ - ⟨h, -⟩
    exact nomatch h
  · rintro (_ | _) - h
    · exact ⟨true, ⟨trivial, rfl, rfl⟩, fun _ h => h.2.2⟩
    · exact absurd rfl h
  · rintro (_ | _) -
    · exact .single ⟨trivial, trivial, rfl, rfl⟩
    · exact .refl

end CSLibExtTest.Logics.Modal.ALCHIAbs
