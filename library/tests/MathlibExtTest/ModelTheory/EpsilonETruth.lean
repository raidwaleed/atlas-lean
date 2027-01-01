/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.EpsilonETruth
import Mathlib.Probability.UniformOn

/-!
# Tests for εE-truth in a structure with a probability measure

The clauses in the type of `epsilonETruth` determine the relation: any two relations that satisfy
them are equal. The other tests use only these clauses. They evaluate the formula "every $x$ equals
$y$", with $y$ free, in the two-element set `Bool`, which has no symbols besides equality:

* under the uniform measure with every subset measurable, the formula is $\varepsilon$E-true exactly
  when $\varepsilon \ge 1/2$, its negation is always $\varepsilon$E-true, and so for
  $\varepsilon = 1/2$ both are;
* when only the empty set and the whole set are measurable, the formula is not even $1$E-true.
-/

namespace MathlibExtTest.ModelTheory.EpsilonETruth

open FirstOrder FirstOrder.Language MeasureTheory ProbabilityTheory
open WantedExt.Logic.EpsilonETruthWanted

universe u v w z

-- The clauses determine εE-truth.
example (L : Language.{u, v}) [Countable L.Symbols] (M : Type w) [L.Structure M]
    [MeasurableSpace M] (D : Measure M) [IsProbabilityMeasure D] (ε : ℝ) (hε₀ : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (α : Type z) :
    Subsingleton (type_of% (epsilonETruth L M D ε hε₀ hε₁ α)) := by
  refine ⟨fun ⟨t, ht⟩ ⟨s, hs⟩ => Subtype.ext ?_⟩
  suffices h : ∀ (n : ℕ) (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (t n φ v xs ↔ s n φ v xs) ∧ (t n φ.not v xs ↔ s n φ.not v xs) by
    funext n φ v xs
    exact propext (h n φ v xs).1
  have hatom (n : ℕ) (φ : L.BoundedFormula α n) (hφ : φ.IsAtomic) (v : α → M) (xs : Fin n → M) :
      (t n φ v xs ↔ s n φ v xs) ∧ (t n φ.not v xs ↔ s n φ.not v xs) := by
    obtain ⟨-, -, ht, -, -, -, htn, -⟩ := ht n v xs
    obtain ⟨-, -, hs, -, -, -, hsn, -⟩ := hs n v xs
    rw [htn φ hφ, hsn φ hφ, ht φ hφ, hs φ hφ]
    exact ⟨Iff.rfl, Iff.rfl⟩
  intro n φ
  induction φ with
  | falsum =>
    intro v xs
    obtain ⟨ht, htn, -⟩ := ht _ v xs
    obtain ⟨hs, hsn, -⟩ := hs _ v xs
    exact ⟨ht.trans hs.symm, htn.trans hsn.symm⟩
  | equal a b => exact hatom _ _ (.equal a b)
  | rel R ts => exact hatom _ _ (.rel R ts)
  | imp φ ψ ihφ ihψ =>
    intro v xs
    obtain ⟨-, -, -, htc, -, -, -, -, htnn, -, hti⟩ := ht _ v xs
    obtain ⟨-, -, -, hsc, -, -, -, -, hsnn, -, hsi⟩ := hs _ v xs
    rw [(hti φ ψ).1, (hsi φ ψ).1, (hti φ ψ).2.1, (hsi φ ψ).2.1, (htc φ _).1, (hsc φ _).1,
      (ihφ v xs).1, (ihφ v xs).2, (ihψ v xs).1, (ihψ v xs).2]
    exact ⟨Iff.rfl, Iff.rfl⟩
  | all φ ih =>
    intro v xs
    obtain ⟨-, -, -, -, hte, hta, -, -, -, htq, -⟩ := ht _ v xs
    obtain ⟨-, -, -, -, hse, hsa, -, -, -, hsq, -⟩ := hs _ v xs
    rw [hta φ, hsa φ, (htq φ).2, (hsq φ).2, hte, hse]
    simp only [(ih _ _).1, (ih _ _).2, and_self]

-- The set `Bool` as a structure of the language with no symbols.
private instance : Language.empty.Structure Bool := emptyStructure

-- The formula "`x` equals `y`", with `x` the variable to be quantified and `y` free.
private abbrev varsEqual : Language.empty.BoundedFormula Unit 1 :=
  (Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inl ()))

private theorem realize_varsEqual (v : Unit → Bool) (a : Bool) :
    varsEqual.Realize v (Fin.snoc default a) ↔ a = v () := by
  simp [Fin.snoc]

-- Under the uniform measure, "every `x` equals `y`" is εE-true exactly when `ε` is at least `1/2`.
private theorem uniform_all_varsEqual (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (v : Unit → Bool) :
    (epsilonETruth Language.empty Bool (uniformOn Set.univ) ε hε₀ hε₁ Unit).1
      0 varsEqual.all v default ↔ 1 / 2 ≤ ε := by
  obtain ⟨t, ht⟩ := epsilonETruth Language.empty Bool (uniformOn Set.univ) ε hε₀ hε₁ Unit
  have hset : {a : Bool | t 1 varsEqual v (Fin.snoc default a)} = {v ()} := by
    ext a
    exact ((ht 1 v _).2.2.1 _ (.equal _ _)).trans (realize_varsEqual v a)
  have hhalf : uniformOn Set.univ {v ()} = ENNReal.ofReal (1 / 2) := by
    rw [uniformOn_univ, Measure.count_singleton, ENNReal.ofReal_div_of_pos two_pos]
    simp
  refine ((ht 0 v default).2.2.2.2.2.1 varsEqual).trans ?_
  rw [hset, hhalf, and_iff_right (measurableSet_singleton _),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)]
  constructor <;> intro h <;> linarith

-- Its negation is εE-true for every `ε`, by the other element as a witness.
private theorem uniform_not_all_varsEqual (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (v : Unit → Bool) :
    (epsilonETruth Language.empty Bool (uniformOn Set.univ) ε hε₀ hε₁ Unit).1
      0 varsEqual.all.not v default := by
  obtain ⟨t, ht⟩ := epsilonETruth Language.empty Bool (uniformOn Set.univ) ε hε₀ hε₁ Unit
  refine ((ht 0 v default).2.2.2.2.2.2.2.2.2.1 varsEqual).2.2 ?_
  refine ((ht 0 v default).2.2.2.2.1 varsEqual.not).2 ⟨!v (), ?_⟩
  refine ((ht 1 v _).2.2.2.2.2.2.1 varsEqual (.equal _ _)).2 fun h => ?_
  have := (realize_varsEqual v _).1 (((ht 1 v _).2.2.1 _ (.equal _ _)).1 h)
  simp at this

-- A formula and its negation can both be εE-true.
example (v : Unit → Bool) :
    (epsilonETruth Language.empty Bool (uniformOn Set.univ) (1 / 2) (by norm_num) (by norm_num)
        Unit).1 0 varsEqual.all v default ∧
      (epsilonETruth Language.empty Bool (uniformOn Set.univ) (1 / 2) (by norm_num) (by norm_num)
        Unit).1 0 varsEqual.all.not v default :=
  ⟨(uniform_all_varsEqual _ _ _ v).2 le_rfl, uniform_not_all_varsEqual _ _ _ v⟩

-- A universal formula whose satisfying set is not measurable is not 1E-true.
example (D : @Measure Bool ⊥) (hD : @IsProbabilityMeasure Bool ⊥ D) (v : Unit → Bool) :
    ¬ (@epsilonETruth Language.empty _ Bool _ ⊥ D hD 1 zero_le_one le_rfl Unit).1
      0 varsEqual.all v default := by
  obtain ⟨t, ht⟩ := @epsilonETruth Language.empty _ Bool _ ⊥ D hD 1 zero_le_one le_rfl Unit
  have hset : {a : Bool | t 1 varsEqual v (Fin.snoc default a)} = {v ()} := by
    ext a
    exact ((ht 1 v _).2.2.1 _ (.equal _ _)).trans (realize_varsEqual v a)
  intro h
  have hmeas := (((ht 0 v default).2.2.2.2.2.1 varsEqual).1 h).1
  rw [hset, MeasurableSpace.measurableSet_bot_iff] at hmeas
  rcases hmeas with hempty | huniv
  · exact Set.singleton_ne_empty _ hempty
  · have : (!v ()) ∈ ({v ()} : Set Bool) := huniv ▸ Set.mem_univ _
    simp at this

end MathlibExtTest.ModelTheory.EpsilonETruth
