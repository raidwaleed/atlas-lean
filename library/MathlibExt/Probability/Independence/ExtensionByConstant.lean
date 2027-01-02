/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic

/-!
# Extending an independent family by constants

A family of random variables indexed by part of an index set, independent under a measure, stays
independent when it is extended to the whole index set by a constant: a constant is
independent of everything. A typical use extends $n$ independent variables $Z_0, \dots, Z_{n-1}$
to a sequence by $0$, so that results stated for independent sequences apply to finite families.

* `ProbabilityTheory.iIndepFun.ite_const`: for a predicate $p$ on the indices, if the $Z_i$ with
  $p(i)$ are independent, then so is the family equal to $Z_i$ where $p(i)$ holds and to a constant
  $c$ elsewhere.
* `ProbabilityTheory.iIndepFun.ite_lt_const`: if $Z_0, \dots, Z_{n-1}$ are independent, then so
  is the sequence equal to $Z_i$ for $i < n$ and to a constant $c$ for $i \ge n$.

**Reading.** Independence of a family is a statement about its finite subfamilies; a constant
contributes the factor $1$ or $0$ to each product, and the same to the measure of the
intersection.
-/

public section

open MeasureTheory Finset

namespace ProbabilityTheory

variable {Ω ι β : Type*} {mΩ : MeasurableSpace Ω} {mβ : MeasurableSpace β} {μ : Measure Ω}

/-- **For a measure $\mu$, a predicate $p$ on a set of indices $\iota$, random
variables $Z_i$ with values in a measurable space $\beta$ such that the $Z_i$ with $p(i)$ are
independent under $\mu$, and a point $c \in \beta$, the family equal to $Z_i$ where $p(i)$ holds and
to the constant $c$ elsewhere is independent under $\mu$.**

Source: derived here. -/
theorem iIndepFun.ite_const {p : ι → Prop} [DecidablePred p]
    {Z : ι → Ω → β} (h : iIndepFun (fun i : Subtype p ↦ Z i) μ) (c : β) :
    iIndepFun (fun i ↦ if p i then Z i else fun _ ↦ c) μ := by
  classical
  have := h.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hsets
  set W : ι → Ω → β := fun i ↦ if p i then Z i else fun _ ↦ c with hW
  by_cases hbad : ∃ i ∈ S, ¬ p i ∧ c ∉ sets i
  · -- Some constant misses its set: both sides vanish.
    obtain ⟨i, hiS, hpi, hc⟩ := hbad
    have hempty : W i ⁻¹' sets i = ∅ := by
      ext ω
      simp [hW, hpi, hc]
    rw [prod_eq_zero hiS (by rw [hempty, measure_empty])]
    exact measure_mono_null (Set.biInter_subset_of_mem hiS) (by rw [hempty, measure_empty])
  · -- Every constant meets its set: the constants contribute the whole space.
    push Not at hbad
    have hL : ⋂ i ∈ S, W i ⁻¹' sets i = ⋂ j ∈ S.subtype p, Z j ⁻¹' sets j := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, mem_subtype]
      constructor
      · intro hω j hj
        have := hω j hj
        simpa [hW, j.2] using this
      · intro hω i hi
        by_cases hpi : p i
        · simpa [hW, hpi] using hω ⟨i, hpi⟩ hi
        · simpa [hW, hpi] using hbad i hi hpi
    have hone : ∏ i ∈ S.filter (fun i ↦ ¬ p i), μ (W i ⁻¹' sets i) = 1 := by
      refine prod_eq_one fun i hi ↦ ?_
      obtain ⟨hiS, hpi⟩ := mem_filter.1 hi
      have : W i ⁻¹' sets i = Set.univ := by
        ext ω
        simp [hW, hpi, hbad i hiS hpi]
      rw [this, measure_univ]
    rw [hL, h (S.subtype p) fun j hj ↦ hsets j (mem_subtype.1 hj),
      ← prod_filter_mul_prod_filter_not S p, hone, mul_one, ← prod_subtype_eq_prod_filter]
    refine prod_congr rfl fun j _ ↦ ?_
    simp [j.2]

/-- **For a measure $\mu$, a natural number $n$, random variables $Z_i$,
$i \in \mathbb N$, with values in a measurable space $\beta$ such that $Z_0, \dots, Z_{n-1}$ are
independent under $\mu$, and a point $c \in \beta$, the sequence equal to $Z_i$ for $i < n$ and to
the constant $c$ for $i \ge n$ is independent under $\mu$.**

Source: derived here. -/
theorem iIndepFun.ite_lt_const {n : ℕ} {Z : ℕ → Ω → β}
    (h : iIndepFun (fun i : Fin n ↦ Z i) μ) (c : β) :
    iIndepFun (fun i ↦ if i < n then Z i else fun _ ↦ c) μ :=
  iIndepFun.ite_const (p := fun i ↦ i < n)
    ((iIndepFun_precomp_of_bijective Fin.equivSubtype.symm.bijective).2 h) c

end ProbabilityTheory
