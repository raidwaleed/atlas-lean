/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SierpinskiRieselRepstringCovering
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.NumberTheory.SierpinskiRieselRepstringCovering` -/

namespace MathlibExtTest.NumberTheory.SierpinskiRieselRepstringCovering

open MetaMathlibExt

-- Positive test: forward correspondence for k = 659, z = 2, t ≡ 131 (mod 2730) at t' = 2599.
example
    (h : ∃ S : Finset (ℕ × ℕ × ℕ), ∀ t : ℕ, 1 ≤ t → t ≡ 131 [MOD 2730] →
      IsSierpinskiCoveringData (repstring 2 659 2 t) S) :
    ∃ S' : Finset (ℕ × ℕ × ℕ),
      IsRieselCoveringData (repstring 2 659 2 2599) S' ∧
        IsRieselCoveringData (repstring 2 659 2 (2599 + 2730)) S' := by
  obtain ⟨S', hS'⟩ :=
    (sierpinskiCoveringData_repstring_iff_riesel
      (k := 659) (𝔱 := 131) (w := 2730) (by decide) (by decide) (by decide) 2).mp h
  exact ⟨S', hS' 2599 (by decide) (by decide), hS' (2599 + 2730) (by decide) (by decide)⟩

-- Positive test: backward correspondence for k = 659, z = 2 at t = 131 and t = 131 + 2730.
example
    (h : ∃ S' : Finset (ℕ × ℕ × ℕ), ∀ t' : ℕ, 1 ≤ t' → (t' : ℤ) ≡ -(131 : ℤ) [ZMOD 2730] →
      IsRieselCoveringData (repstring 2 659 2 t') S') :
    ∃ S : Finset (ℕ × ℕ × ℕ),
      IsSierpinskiCoveringData (repstring 2 659 2 131) S ∧
        IsSierpinskiCoveringData (repstring 2 659 2 (131 + 2730)) S := by
  obtain ⟨S, hS⟩ :=
    (sierpinskiCoveringData_repstring_iff_riesel
      (k := 659) (𝔱 := 131) (w := 2730) (by decide) (by decide) (by decide) 2).mpr h
  exact ⟨S, hS 131 (by decide) (by decide), hS (131 + 2730) (by decide) (by decide)⟩

-- Negative test: k = 1, z = 0, t = 1 gives 2^1 - 1, which admits no Sierpiński covering data,
-- so by the correspondence neither side holds for (k = 1, 𝔱 = 1, w = 1, z = 0).
private theorem no_sierpinski_repunit :
    ¬ ∃ S : Finset (ℕ × ℕ × ℕ), ∀ t : ℕ, 1 ≤ t → t ≡ 1 [MOD 1] →
      IsSierpinskiCoveringData (repstring 2 1 0 t) S := by
  rintro ⟨S, hS⟩
  have h1 : IsSierpinskiCoveringData (repstring 2 1 0 1) S := hS 1 le_rfl Nat.ModEq.rfl
  have hrep : repstring 2 1 0 1 = 2 ^ 1 - 1 := by norm_num [repstring]
  rw [hrep] at h1
  exact not_isSierpinskiCoveringData_two_pow_sub_one (by decide : 1 ≤ 1) S h1

example :
    ¬ ∃ S' : Finset (ℕ × ℕ × ℕ), ∀ t' : ℕ, 1 ≤ t' → (t' : ℤ) ≡ -(1 : ℤ) [ZMOD 1] →
      IsRieselCoveringData (repstring 2 1 0 t') S' := by
  rw [← sierpinskiCoveringData_repstring_iff_riesel
    (k := 1) (𝔱 := 1) (w := 1) (by decide) (by decide) (by decide) 0]
  exact no_sierpinski_repunit

-- Negative test: the empty set never witnesses either side.
example (k z t : ℕ) :
    ¬ IsSierpinskiCoveringData (repstring 2 k z t) ∅ ∧
      ¬ IsRieselCoveringData (repstring 2 k z t) ∅ :=
  ⟨not_isSierpinskiCoveringData_empty _, not_isRieselCoveringData_empty _⟩

-- Edge-case test: hypothesis hw (1 ≤ w) is necessary, since for w = 0 the Riesel side holds
-- vacuously while the Sierpiński side fails at k = 1, 𝔱 = 1, z = 0.
example :
    (∃ S' : Finset (ℕ × ℕ × ℕ), ∀ t' : ℕ, 1 ≤ t' → (t' : ℤ) ≡ -(1 : ℤ) [ZMOD 0] →
      IsRieselCoveringData (repstring 2 1 0 t') S') ∧
    ¬ (∃ S : Finset (ℕ × ℕ × ℕ), ∀ t : ℕ, 1 ≤ t → t ≡ 1 [MOD 0] →
      IsSierpinskiCoveringData (repstring 2 1 0 t) S) := by
  refine ⟨⟨∅, fun t' _ ht' => ?_⟩, ?_⟩
  · have : (t' : ℤ) = -1 := by simpa [Int.ModEq] using ht'
    omega
  · rintro ⟨S, hS⟩
    have h1 : IsSierpinskiCoveringData (repstring 2 1 0 1) S := hS 1 le_rfl Nat.ModEq.rfl
    have hrep : repstring 2 1 0 1 = 2 ^ 1 - 1 := by norm_num [repstring]
    rw [hrep] at h1
    exact not_isSierpinskiCoveringData_two_pow_sub_one (by decide : 1 ≤ 1) S h1

-- Edge-case test: hypothesis hk (1 ≤ k) is necessary for the Sierpiński covering property.
example (z t : ℕ) (S : Finset (ℕ × ℕ × ℕ)) :
    ¬ IsSierpinskiCoveringData (repstring 2 0 z t) S := by
  intro ⟨hcov, _, hdata⟩
  obtain ⟨c, hc, _⟩ := hcov 0
  obtain ⟨s, hs, _⟩ := Finset.mem_image.mp hc
  obtain ⟨_, hp, _, hdvd⟩ := hdata s hs
  have hrep : repstring 2 0 z t = 0 := by simp [repstring]
  rw [hrep, zero_mul, zero_add] at hdvd
  exact hp.not_dvd_one hdvd

end MathlibExtTest.NumberTheory.SierpinskiRieselRepstringCovering
