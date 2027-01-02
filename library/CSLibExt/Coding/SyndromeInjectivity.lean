/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.LinearCode

/-!
# Distinct syndromes below half the minimum weight

Throughout: `H` is a matrix over a field with columns indexed by a finite set `ι`, `ofParityCheck H`
is the linear code of the words `c` with `H c = 0`, and the syndrome of a word `e` is `H e`.

`injOn_syndrome_of_two_mul_add_one_le`: if every nonzero codeword has Hamming weight at least
`2 t + 1`, then words of Hamming weight at most `t` with the same syndrome are equal. The difference
of two such words is a codeword of weight at most `2 t`.

`syndromeDecode_add_of_hammingNorm_le` in `CSLibExt.Coding.LinearCode` uses the same argument for
decoding with a syndrome table.
-/

public section

open Matrix

namespace Cslib.CodingTheory.LinearCode

variable {F ι ρ : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- **Distinct syndromes below half the minimum weight.** Let `F` be a field, `ι` a finite set and
`H` a matrix over `F` with columns indexed by `ι`. Let `t` be a natural number such that every
nonzero codeword of the code with parity-check matrix `H` has Hamming weight at least `2 t + 1`.
Then the syndrome map `e ↦ H e` is injective on the words of Hamming weight at most `t`. -/
theorem injOn_syndrome_of_two_mul_add_one_le (H : Matrix ρ ι F) (t : ℕ)
    (hC : ∀ c ∈ ofParityCheck H, c ≠ 0 → 2 * t + 1 ≤ hammingNorm c) :
    Set.InjOn (syndrome H) {e | hammingNorm e ≤ t} := by
  intro e he e' he' h
  by_contra hne
  have hmem : e - e' ∈ ofParityCheck H := by
    rw [mem_ofParityCheck, syndrome, mulVec_sub]
    exact sub_eq_zero.mpr h
  have h1 := hC _ hmem (sub_ne_zero.mpr hne)
  have h2 := hammingNorm_sub_le e e'
  simp only [Set.mem_ofPred_eq] at he he'
  omega

end Cslib.CodingTheory.LinearCode
