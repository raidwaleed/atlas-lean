/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# An annihilator criterion for ideal multiples

Nakayama's lemma gives a common annihilator congruent to one. Conversely, subtracting
that annihilator from one gives an element of the ideal acting as the identity.
-/

namespace AnnihilatorMultiple

/-- **An annihilator criterion for equality with an ideal multiple.** Let $M$ be a finitely
generated module over a commutative ring $R$ with identity, and let $I$ be an ideal of $R$.
Then $IM=M$ if and only if there is a single $u\in R$ with $u-1\in I$ such that
$u x=0$ for every $x\in M$.

Source: Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, September 3, 2012
version, Proposition 10.3 and Theorem 10.2 (not read; unverified). -/
public theorem eq_top_iff_annihilator {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (I : Ideal R) :
    I • (⊤ : Submodule R M) = ⊤ ↔ ∃ u : R, u - 1 ∈ I ∧ ∀ x : M, u • x = 0 := by
  constructor
  · intro h
    obtain ⟨u, hu, hz⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      I (⊤ : Submodule R M) Module.Finite.fg_top h.ge
    exact ⟨u, hu, fun x => hz x Submodule.mem_top⟩
  · rintro ⟨u, hu, hz⟩
    have h : 1 - u ∈ I := by simpa only [neg_sub] using I.neg_mem hu
    refine top_unique fun x hx => ?_
    simpa only [sub_smul, one_smul, hz x, sub_zero] using Submodule.smul_mem_smul h hx

end AnnihilatorMultiple
