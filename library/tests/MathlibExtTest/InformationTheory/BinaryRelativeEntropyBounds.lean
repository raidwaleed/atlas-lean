/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryRelativeEntropyBounds

/-!
# Tests for the lower bounds and inversions of the binary relative entropy

* Item 1 at `q = 1/4` and `p = 1/2`: `kl(1/4 ‖ 1/2) ≥ 1/16`.
* Item 2 at `q = 1/4` and `p = 1/2`: every `c ≥ 0` with `kl(1/4 ‖ 1/2) ≤ c` satisfies
  `1/4 ≤ √(c / 2)`.
* Item 3 at `q = 0`: `kl(0 ‖ p) ≤ c` and `p < 1` give `p ≤ 2 c`.
* Item 4 with `c = 0`: `kl(0 ‖ p) ≤ 0` for `p < 1` forces `p = 0`.
-/

open scoped ENNReal unitInterval
open MathlibExt.InformationTheory

namespace MathlibExtTest.InformationTheory.BinaryRelativeEntropyBounds

private noncomputable abbrev quarter : I := ⟨1 / 4, by constructor <;> norm_num⟩
private noncomputable abbrev half : I := ⟨1 / 2, by constructor <;> norm_num⟩

-- Item 1: the lower bound `(p - q)² / (2p)` at `q = 1/4`, `p = 1/2` is `1/16`.
example : ENNReal.ofReal (1 / 16) ≤ binaryRelativeEntropy quarter half := by
  have h := (binaryRelativeEntropy_lowerBounds_inversions quarter half (le_refl 0)).1
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

-- Item 2: a bound `kl(q ‖ p) ≤ c` keeps `q` within `√(c / 2)` of `p`.
example {c : ℝ} (hc : 0 ≤ c) (h : binaryRelativeEntropy quarter half ≤ ENNReal.ofReal c) :
    1 / 4 ≤ √(c / 2) := by
  have h₂ := (binaryRelativeEntropy_lowerBounds_inversions quarter half hc).2.1
    (by norm_num) (by norm_num) h
  have e : |((half : I) : ℝ) - (quarter : I)| = 1 / 4 := by norm_num [abs_of_pos]
  rw [e] at h₂
  exact h₂

-- Item 3 at `q = 0`: both bounds become `p ≤ 2 c`.
example (p : I) (hp : (p : ℝ) < 1) {c : ℝ} (hc : 0 ≤ c)
    (h : binaryRelativeEntropy 0 p ≤ ENNReal.ofReal c) : (p : ℝ) ≤ 2 * c := by
  simpa using ((binaryRelativeEntropy_lowerBounds_inversions 0 p hc).2.2.1 hp h).2

-- Item 4 with `c = 0`: `kl(0 ‖ p) ≤ 0` and `p < 1` force `p = 0`.
example (p : I) (hp : (p : ℝ) < 1) (h : binaryRelativeEntropy 0 p ≤ 0) : (p : ℝ) = 0 := by
  have h₄ := ((binaryRelativeEntropy_lowerBounds_inversions 0 p (le_refl 0)).2.2.2 hp
    (by simpa using h)).1
  simp at h₄
  exact le_antisymm h₄ p.2.1

end MathlibExtTest.InformationTheory.BinaryRelativeEntropyBounds
