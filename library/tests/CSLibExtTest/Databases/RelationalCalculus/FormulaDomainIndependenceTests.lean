/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.RelationalCalculus.FormulaDomainIndependence
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for domain independence of relational calculus formulas
-/

namespace Cslib.Databases.RelationalCalculus.FormulaTests

section General

variable {N A D : Type*} {S : N → Finset A} {n k : ℕ}

-- The answer of `{x₁, …, x_k | φ}` on `I` over the underlying domain `d`.
private def answer (φ : Formula S D k) (I : Instance S D) (d : Set D) : Set (Fin k → D) :=
  {x | (∀ i, x i ∈ d) ∧ φ.Sat I d x}

variable [Fintype N]

-- Any two domains that contain the active domain and the constants give the same answer.
example (φ : Formula S D k) : φ.DomainIndependent ↔ ∀ (I : Instance S D) (d e : Set D),
    (I.values ∪ φ.constants : Set D) ⊆ d → (I.values ∪ φ.constants : Set D) ⊆ e →
      answer φ I d = answer φ I e :=
  ⟨fun h I d e hd he => (h I d hd).trans (h I e he).symm, fun h I d hd => h I d _ hd subset_rfl⟩

-- Domain independence of a query that outputs variables, in any order, is that of its formula.
example (q : Query S D n k) (hq : ∀ j, ∃ i, q.head j = .var i) :
    q.DomainIndependent ↔ q.body.DomainIndependent :=
  q.domainIndependent_iff_body fun j => by obtain ⟨i, hi⟩ := hq j; simp [hi, Term.constants]

-- Safe range is decidable.
example (φ : Formula S D k) : Decidable φ.SafeRange := inferInstance

end General

-- One table `R` with one column, over the natural numbers.
private abbrev schema (_ : Unit) : Finset Unit := Finset.univ
private abbrev F (n : ℕ) := Formula schema ℕ n
private abbrev R {n : ℕ} (t : Term ℕ n) : F n := .rel () fun _ => t
private def noRow : Instance schema ℕ := ⟨fun _ => ∅, by simp [Expr.Conforms, IsOver]⟩
private def oneRow : Instance schema ℕ :=
  ⟨fun _ => {fun _ => some 0}, by simp [Expr.Conforms, IsOver, Tuple.IsOver]⟩

private theorem values_noRow : noRow.values = ∅ := by ext; simp [Instance.mem_values, noRow]
private theorem values_oneRow : oneRow.values = {0} := by
  ext; simp [Instance.mem_values, oneRow, eq_comm]

-- `{x | R(x)}` and `{x | x = 42}` are safe range, so they are domain independent. The second one
-- returns 42 over every domain considered, since 42 is a constant of the formula.
example : (R (.var 0) : F 1).DomainIndependent :=
  Formula.domainIndependent_of_safeRange _ (by decide) (by decide)
example : (.eq (.var 0) (.const 42) : F 1).DomainIndependent :=
  Formula.domainIndependent_of_safeRange _ (by decide) (by decide)

-- `{x | ¬R(x)}` is not domain independent: without rows it returns the whole underlying domain.
example : ¬((R (.var 0)).neg : F 1).DomainIndependent := by
  intro h
  have h5 : answer _ noRow {5} = answer _ noRow _ :=
    h noRow {5} (by simp [values_noRow, Formula.constants, Term.constants])
  have hx : ![5] ∈ answer ((R (.var 0)).neg : F 1) noRow {5} := by
    simp [answer, Formula.Sat, noRow]
  rw [h5] at hx
  simpa [values_noRow, Formula.constants, Term.constants] using hx.1 0

-- `{x, y | R(x)}` is not either, although `R(x)` is safe range: `y` is not free in it.
example : (R (.var 0) : F 2).SafeRange := by decide
example : ¬(R (.var 0) : F 2).DomainIndependent := by
  intro h
  have h1 : answer _ oneRow {0, 1} = answer _ oneRow _ :=
    h oneRow {0, 1} (by simp [values_oneRow, Formula.constants, Term.constants])
  have hx : ![0, 1] ∈ answer (R (.var 0) : F 2) oneRow {0, 1} := by
    simp [answer, Formula.Sat, oneRow, Term.eval, Fin.forall_fin_two]
  rw [h1] at hx
  simpa [values_oneRow, Formula.constants, Term.constants] using hx.1 1

-- `∃ y, y ≠ y` is domain independent, being false over every domain, but not safe range.
example : ¬(.ex (.neg (.eq (.var 0) (.var 0))) : F 0).SafeRange := by decide
example : (.ex (.neg (.eq (.var 0) (.var 0))) : F 0).DomainIndependent := by
  intro I d _
  simp [Formula.Sat]

-- A constant that only the output contains can matter: `{7 | ∃ y, y = y}` is domain independent,
-- but its formula is not, being false over the empty domain.
private def seven : Query schema ℕ 0 1 where
  head _ := .const 7
  body := .ex (.eq (.var 0) (.var 0))
  head_vars := by decide
  body_vars := by decide

example : seven.DomainIndependent := by
  have h (I : Instance schema ℕ) (d : Set ℕ) (hd : ↑(seven.activeDomain I) ⊆ d) :
      seven.imageOn I d = {fun _ => some 7} := by
    have h7 : 7 ∈ d := hd (by simp [Query.activeDomain, seven, Term.constants])
    ext t
    constructor
    · rintro ⟨v, -, -, rfl⟩
      rfl
    · rintro rfl
      exact ⟨Fin.elim0, fun i => i.elim0, ⟨7, h7, rfl⟩, rfl⟩
  exact seven.domainIndependent_iff.mpr fun I d e hd he => (h I d hd).trans (h I e he).symm

example : ¬seven.body.DomainIndependent := by
  intro h
  have h5 : answer _ noRow {5} = answer _ noRow _ :=
    h noRow {5} (by simp [values_noRow, seven, Formula.constants, Term.constants])
  have hx : ![] ∈ answer seven.body noRow {5} := ⟨fun i => i.elim0, 5, rfl, rfl⟩
  rw [h5] at hx
  obtain ⟨-, y, hy, -⟩ := hx
  simp [values_noRow, seven, Formula.constants, Term.constants] at hy

end Cslib.Databases.RelationalCalculus.FormulaTests
