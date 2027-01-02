/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Probability.Independence.ExtensionByConstant

/-!
# Tests for extending an independent family by constants

* For a probability law $\nu$ on $\mathbb R$ and $n$ independent draws from $\nu$, the coordinates
  extended by $0$ after the first $n$ indices form an independent sequence.
* If the variables with even indices are independent, the family that equals them at even indices
  and a constant $c$ at odd indices is independent.

The first example assumes a probability law $\nu$; the second assumes a measure and random
variables whose even-indexed ones are independent. Every other hypothesis is proved.
-/

namespace MathlibExtTest.Probability.ExtensionByConstantTests

open MeasureTheory ProbabilityTheory

-- The coordinates of a point of `ℝ^n`, extended by `0` after the first `n` indices.
private noncomputable def coord (n : ℕ) (i : ℕ) (x : Fin n → ℝ) : ℝ :=
  if h : i < n then x ⟨i, h⟩ else 0

/-- For a probability law $\nu$ on $\mathbb R$, the coordinates of $n$ independent draws from
$\nu$, extended by $0$ after the first $n$ indices, form an independent sequence. -/
example (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    iIndepFun (fun i ↦ if i < n then coord n i else fun _ ↦ 0)
      (Measure.pi fun _ : Fin n ↦ ν) := by
  have h : (fun i : Fin n ↦ coord n i) = fun i x ↦ id (x i) := by
    funext i x
    simp [coord, i.2]
  refine iIndepFun.ite_lt_const ?_ 0
  rw [h]
  exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable

/-- If the variables with even indices are independent under a measure, the family
that equals them at even indices and a constant $c$ at odd indices is independent. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : ℕ → Ω → ℝ} (h : iIndepFun (fun i : {i : ℕ // Even i} ↦ Z i) μ) (c : ℝ) :
    iIndepFun (fun i ↦ if Even i then Z i else fun _ ↦ c) μ :=
  h.ite_const c

end MathlibExtTest.Probability.ExtensionByConstantTests
