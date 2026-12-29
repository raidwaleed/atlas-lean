/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EventuallyPeriodicSequence
public import MathlibExt.NumberTheory.MallowsRepresentation
public import MathlibExt.NumberTheory.MallowsRepresentationDefs

/-!
# Typical Mallows representations

The almost-everywhere factor complexity is maximal, so every finite word occurs.
An occurrence of a prefix with one extra letter prepended gives a positive return.
A word with unequal letters one proposed period apart rules out eventual periodicity.
-/

namespace MetaMathlibExt

open InfiniteWord

/-- Every possible block occurs when the number of distinct blocks equals the alphabet power. -/
private lemma occurs_of_full_complexity {x : ℕ → MallowsLetter} {n : ℕ}
    (h : wordFactorComplexity x n = 3 ^ n) (w : Fin n → MallowsLetter) : w ∈ factorSet x n := by
  have hfull : factorSet x n = Set.univ := by
    apply (Set.eq_univ_iff_ncard _).2
    simpa only [wordFactorComplexity, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
      show Fintype.card MallowsLetter = 3 by decide] using h
  exact hfull ▸ Set.mem_univ w

/-- A proposed eventual period is contradicted by a block that differs at that distance. -/
private lemma not_periodic_of_all_blocks {x : ℕ → MallowsLetter}
    (h : ∀ n (w : Fin n → MallowsLetter), w ∈ factorSet x n) : ¬ IsEventuallyPeriodic x := by
  rintro ⟨p, k, hp, hper⟩
  let w (j : Fin (k + p + 1)) : MallowsLetter := if j.val = k then .L else .R
  obtain ⟨i, hi⟩ := h _ w
  have hl : x (i + k) = .L := by
    simpa [factor_apply, w] using congrFun hi ⟨k, by omega⟩
  have hr : x (i + k + p) = .R := by
    simpa [factor_apply, w, Nat.add_assoc, Nat.ne_of_gt hp] using congrFun hi ⟨k + p, by omega⟩
  rw [hper _ (by omega), hl] at hr
  contradiction

/-- Prepending a letter to a prefix forces an occurrence of the prefix at a positive shift. -/
private lemma poisson_stable_of_all_blocks {A : Type*} {x : ℕ → A}
    (h : ∀ n (w : Fin n → A), w ∈ factorSet x n) : IsPositivelyPoissonStable x := by
  refine ⟨0, fun ℓ => ?_⟩
  obtain ⟨i, hi⟩ := h (ℓ + 1) (fun j => x (j.val - 1))
  refine ⟨i + 1, Nat.succ_pos _, fun t ht => ?_⟩
  simpa [factor_apply, Nat.add_assoc, Nat.add_comm 1 t] using congrFun hi ⟨t + 1, by omega⟩

/-- **Typical properties of Mallows representations.** Each of the following holds for
Lebesgue-almost every $\alpha \in (0, 1)$, provided $\alpha$ is irrational: (i) the Mallows
representation $M(\alpha)$ is not eventually periodic; (ii) $M(\alpha)$ is positively Poisson
stable; (iii) $M(\alpha)$ is transitive, that is, every finite word over $\{L, M, R\}$ occurs in
$M(\alpha)$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Proposition 15 (`integers-2025-A78-prop-15`). -/
public theorem mallowsRep_ae_properties :
    (∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)), Irrational α →
      ¬ IsEventuallyPeriodic (mallowsRep α)) ∧
    (∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)), Irrational α →
      IsPositivelyPoissonStable (mallowsRep α)) ∧
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)), Irrational α →
      ∀ w : List MallowsLetter, InfiniteWord.IsFactor w (mallowsRep α) := by
  have hall := mallowsRep_ae_factorComplexity.mono fun x hx (hi : Irrational x) n =>
    occurs_of_full_complexity (hx hi n)
  refine ⟨hall.mono fun _ hx hi => not_periodic_of_all_blocks (hx hi),
    hall.mono fun _ hx hi => poisson_stable_of_all_blocks (hx hi), ?_⟩
  filter_upwards [hall] with x hx hi w
  simpa only [List.ofFn_get] using (isFactor_ofFn_iff_mem_factorSet w.get (mallowsRep x)).2
    (hx hi w.length w.get)

end MetaMathlibExt
