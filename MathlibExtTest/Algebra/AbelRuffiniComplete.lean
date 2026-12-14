/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.AbelRuffiniComplete
import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.Algebra.AbelRuffiniComplete`

Positive nonzero tests for `abel_ruffini` at $n = 4$ (every root of $X^4 - 2$ lies in
`solvableByRad ℚ ℂ`) and $n = 5$ (existence of a degree-$5$ rational polynomial with a complex
root outside `solvableByRad ℚ ℂ`), plus a genuine negative boundary test dropping only $1 \le n$
at $n = 0$ (where $0 \le 4$ holds yet $p = 0 \in \mathbb{Q}[X]$ has $\operatorname{natDegree} = 0$
and vanishes on every complex number, including non-solvable roots).
-/

open Polynomial MathlibExt.Algebra.AbelRuffiniWanted

namespace MathlibExtTest.Algebra.AbelRuffiniComplete

/-- Positive nonzero test at `n = 4`: `p = X ^ 4 - C 2` has degree `4`, and every complex root
lies in `solvableByRad ℚ ℂ`. -/
example :
    ∀ x : ℂ, aeval x (X ^ 4 - C (2 : ℚ)) = 0 → x ∈ solvableByRad ℚ ℂ := by
  have hdeg : (X ^ 4 - C (2 : ℚ)).natDegree = 4 := by
    have hlt : (-C (2 : ℚ)).natDegree < (X ^ 4 : ℚ[X]).natDegree := by
      rw [natDegree_neg, natDegree_C, natDegree_X_pow]
      decide
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  exact (abel_ruffini 4 (by decide)).mpr (by decide) (X ^ 4 - C 2) hdeg

/-- Positive nonzero test at `n = 5`: not every degree-`5` rational polynomial has all its
complex roots in `solvableByRad ℚ ℂ`. -/
example :
    ∃ p : ℚ[X], p.natDegree = 5 ∧ ∃ x : ℂ, aeval x p = 0 ∧ x ∉ solvableByRad ℚ ℂ := by
  have h := (abel_ruffini 5 (by decide)).not.mpr (by decide)
  push Not at h
  exact h

/-- Genuine negative boundary test: dropping ONLY `_hn : 1 ≤ n` at `n = 0`, the right-hand side
`0 ≤ 4` holds while the left-hand side fails because `p = 0 : ℚ[X]` has `natDegree = 0` and
vanishes at every `x : ℂ`, including a complex root outside `solvableByRad ℚ ℂ`. -/
example :
    ¬ (1 ≤ (0 : ℕ)) ∧
      ¬ ((∀ p : ℚ[X], p.natDegree = 0 → ∀ x : ℂ, aeval x p = 0 →
        x ∈ solvableByRad ℚ ℂ) ↔ (0 : ℕ) ≤ 4) := by
  refine ⟨by decide, fun hiff => ?_⟩
  have h0 := hiff.mpr (by decide)
  have h5 := (abel_ruffini 5 (by decide)).not.mpr (by decide)
  push Not at h5
  obtain ⟨_, _, x, _, hx_not⟩ := h5
  exact hx_not (h0 0 natDegree_zero x (by simp))

end MathlibExtTest.Algebra.AbelRuffiniComplete
