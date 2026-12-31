/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
public import CSLibExt.Languages.LogicProgramming.NormalAnswerSets
public import Mathlib.ModelTheory.Satisfiability

/-!
# Ground logical consequences of a definite program

Let `P` be a definite logic program over a signature with a constant symbol.
This module proves `groundConsequences_characterization`: atoms in every
Herbrand model are logical consequences, atoms in the least Herbrand model
are logical consequences, and the least Herbrand model is exactly the set
of ground logical consequences.

## References

- *Definite programs*, lecture handout for CSE 505, 29 October 2008,
  copy hosted at Radboud University Nijmegen,
  `http://www.cs.ru.nl/~herman/onderwijs/soflp2013/defpgms-handout.pdf`.
- H. Strass (based on slides by M. Thielscher), *Least Herbrand Models*,
  Lecture 5 of Foundations of Logic Programming, TU Dresden, 2026,
  `https://iccl.inf.tu-dresden.de/w/images/8/8b/FLP2026-05.pdf`.
- M. H. van Emden and R. A. Kowalski, The semantics of predicate logic as a
  programming language, *J. ACM* 23(4) (1976), 733–742.
- J. W. Lloyd, *Foundations of Logic Programming*, 2nd ed., Springer, 1987.
-/

@[expose] public section

namespace Cslib.LogicProgramming

open FirstOrder FirstOrder.Language

/-- For an atom with relation symbol `p` and arguments `t₁, …, tₙ`, the atomic formula
`p(t₁, …, tₙ)`. -/
def RuleAtom.toFormula {L : Language} {α : Type*} (A : RuleAtom L α) :
    L.Formula α :=
  A.rel.formula A.args

/-- Simultaneous substitution of terms for the variables of an atom. -/
def RuleAtom.subst {L : Language} {α β : Type*} (A : RuleAtom L α)
    (σ : α → L.Term β) : RuleAtom L β :=
  ⟨A.arity, A.rel, fun i ↦ (A.args i).subst σ⟩

/-- A definite clause as nested implications from its body atoms to its head.
An empty body gives the head formula itself. -/
def DefiniteClause.toFormula {L : Language} {α : Type*}
    (c : DefiniteClause (RuleAtom L α)) : L.Formula α :=
  (c.body.map RuleAtom.toFormula).foldr BoundedFormula.imp c.head.toFormula

/-- A ground instance of a definite clause, using the same substitution in head and body. -/
def DefiniteClause.groundInstance {L : Language} {n : ℕ}
    (c : DefiniteClause (RuleAtom L (Fin n))) (σ : Fin n → L.Term Empty) :
    DefiniteClause (RuleAtom L Empty) :=
  ⟨c.head.subst σ, c.body.map (fun A ↦ A.subst σ)⟩

/-- All ground instances of a program whose clauses have finite variable contexts. -/
def groundInstances {L : Language}
    (P : Set (Σ n : ℕ, DefiniteClause (RuleAtom L (Fin n)))) :
    Set (DefiniteClause (RuleAtom L Empty)) :=
  {c | ∃ d ∈ P, ∃ σ : Fin d.1 → L.Term Empty, d.2.groundInstance σ = c}

/-- The theory of the universal closures of the clauses of a definite program. -/
def programTheory {L : Language}
    (P : Set (Σ n : ℕ, DefiniteClause (RuleAtom L (Fin n)))) : L.Theory :=
  (fun d : Σ n : ℕ, DefiniteClause (RuleAtom L (Fin n)) ↦
    (BoundedFormula.relabel Sum.inr d.2.toFormula).alls) '' P

section

variable {L : Language} {M : Type*} [L.Structure M]
  {P : Set (Σ n : ℕ, DefiniteClause (RuleAtom L (Fin n)))}

private theorem realize_clause {α : Type*} (c : DefiniteClause (RuleAtom L α)) (v : α → M) :
    c.toFormula.Realize v ↔
      ((∀ b ∈ c.body, b.toFormula.Realize v) → c.head.toFormula.Realize v) := by
  simp only [DefiniteClause.toFormula, Formula.Realize, BoundedFormula.realize_foldr_imp,
    List.forall_mem_map]

private theorem subst_atom_realize {n : ℕ} (A : RuleAtom L (Fin n)) (σ : Fin n → L.Term Empty) :
    ((A.subst σ).toFormula).Realize (default : Empty → M) ↔
      (A.toFormula).Realize (fun i ↦ (σ i).realize (default : Empty → M)) := by
  simp only [RuleAtom.toFormula, RuleAtom.subst, Formula.realize_rel, Term.realize_subst]

private theorem subst_clause_realize {n : ℕ} (c : DefiniteClause (RuleAtom L (Fin n)))
    (σ : Fin n → L.Term Empty) :
    ((c.groundInstance σ).toFormula).Realize (default : Empty → M) ↔
      (c.toFormula).Realize (fun i ↦ (σ i).realize (default : Empty → M)) := by
  simp only [realize_clause, DefiniteClause.groundInstance, List.forall_mem_map, subst_atom_realize]

private theorem model_iff_realize : M ⊨ programTheory P ↔
    ∀ d ∈ P, ∀ v : Fin d.1 → M, d.2.toFormula.Realize v := by
  rw [Theory.model_iff]
  simp only [programTheory, Set.forall_mem_image, Sentence.Realize, BoundedFormula.realize_alls,
    Formula.realize_relabel_sumInr]
  rfl

private theorem model_to_herbrand (hM : M ⊨ programTheory P) :
    IsModel (groundInstances P) {A : RuleAtom L Empty | M ⊨ A.toFormula} := by
  rintro _ ⟨d, hd, σ, rfl⟩ hbody
  have hclause := (subst_clause_realize (M := M) d.2 σ).mpr
    (model_iff_realize.mp hM d hd _)
  exact (realize_clause _ _).mp hclause hbody

end

private theorem term_nonempty {L : Language} [Nonempty L.Constants] :
    Nonempty (L.Term Empty) :=
  ⟨Constants.term (Classical.choice inferInstance)⟩

@[instance_reducible]
private def herbrandStructure {L : Language}
    (P : Set (Σ n : ℕ, DefiniteClause (RuleAtom L (Fin n)))) :
    L.Structure (L.Term Empty) where
  funMap := fun f ts ↦ Term.func f ts
  RelMap := fun R ts ↦ (⟨_, R, ts⟩ : RuleAtom L Empty) ∈ leastModel (groundInstances P)

/-- **Ground logical consequences of a definite program.** Let `P` be a possibly infinite
set of definite clauses over a first-order signature with at least one constant symbol.
Atoms are predicate applications without built-in equality, bodies are finite and may be empty,
and clauses are interpreted through their universal closures. If a ground atom belongs to
every Herbrand model of the ground instances of `P`, it is a logical consequence of `P`.
In particular, every atom in the least Herbrand model is a logical consequence. The least
Herbrand model is exactly the set of ground logical consequences. Here `⊨ᵇ` is ordinary
first-order semantic consequence in all nonempty models, without a term-generation restriction.

Sources: *Definite programs*, CSE 505 handout, 29 October 2008, slides 9, 10 and 13,
<http://www.cs.ru.nl/~herman/onderwijs/soflp2013/defpgms-handout.pdf>;
H. Strass, *Least Herbrand Models*, TU Dresden, 2026, Theorems 4.29 and 4.30;
M. H. van Emden and R. A. Kowalski, *The semantics of predicate logic as a programming language*,
J. ACM 23(4) (1976), Sections 4 and 5. -/
public theorem groundConsequences_characterization {L : Language} [Nonempty L.Constants]
    (P : Set (Σ n : ℕ, DefiniteClause (RuleAtom L (Fin n)))) :
    (∀ A : RuleAtom L Empty,
      (∀ I : Set (RuleAtom L Empty), IsModel (groundInstances P) I → A ∈ I) →
        programTheory P ⊨ᵇ A.toFormula) ∧
    (∀ A : RuleAtom L Empty, A ∈ leastModel (groundInstances P) →
      programTheory P ⊨ᵇ A.toFormula) ∧
    leastModel (groundInstances P) =
      {A : RuleAtom L Empty | programTheory P ⊨ᵇ A.toFormula} := by
  have part1 : ∀ A : RuleAtom L Empty,
      (∀ I : Set (RuleAtom L Empty), IsModel (groundInstances P) I → A ∈ I) →
        programTheory P ⊨ᵇ A.toFormula := by
    intro A hA
    rw [Theory.models_sentence_iff]
    intro M
    exact hA _ (model_to_herbrand (M := M) (P := P) M.is_model)
  have part2 : ∀ A : RuleAtom L Empty, A ∈ leastModel (groundInstances P) →
      programTheory P ⊨ᵇ A.toFormula :=
    fun A hA ↦ part1 A fun _ hI ↦
      (leastModel_characterization (groundInstances P)).2.1.2 hI hA
  refine ⟨part1, part2, Set.ext fun A ↦ ⟨?_, ?_⟩⟩
  · exact part2 A
  · intro hA
    have hNe : Nonempty (L.Term Empty) := term_nonempty
    let str : L.Structure (L.Term Empty) := herbrandStructure P
    have hrealize : ∀ (t : L.Term Empty) (v : Empty → L.Term Empty),
        @Term.realize L (L.Term Empty) str Empty v t = t := by
      intro t v
      induction t with
      | var e => exact Empty.elim e
      | func f ts ih =>
        simp only [Term.realize_func]
        change Term.func f (fun i ↦ @Term.realize L (L.Term Empty) str Empty v (ts i)) =
          Term.func f ts
        congr 1
        funext i
        exact ih i
    have hatom : ∀ B : RuleAtom L Empty,
        (L.Term Empty) ⊨ B.toFormula ↔ B ∈ leastModel (groundInstances P) := by
      intro B
      simp only [Sentence.Realize, RuleAtom.toFormula, Formula.realize_rel, hrealize]
      rfl
    have hLeastModel := (leastModel_characterization (groundInstances P)).2.1.1
    have hmodel : (L.Term Empty) ⊨ programTheory P := by
      apply model_iff_realize.mpr
      intro d hd v
      have hc : d.2.groundInstance v ∈ groundInstances P := ⟨d, hd, v, rfl⟩
      have hiff := subst_clause_realize (M := L.Term Empty) d.2 v
      simp only [hrealize] at hiff
      apply hiff.mp
      rw [realize_clause]
      intro hb
      exact (hatom _).mpr (hLeastModel _ hc fun b h ↦ (hatom b).mp (hb b h))
    have hconseq : (L.Term Empty) ⊨ A.toFormula :=
      Theory.ModelsBoundedFormula.realize_sentence hA _
    exact (hatom A).mp hconseq

end Cslib.LogicProgramming
