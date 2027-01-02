/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Stabilization of the colons of consecutive ideal powers

The chain starts at index zero. The union defining the Ratliff–Rush closure starts at one.
-/

open scoped Pointwise

namespace EventualColon

/-- For an ideal `I` in a commutative Noetherian ring, let `C k = (I^(k+1) : I^k)` with
`I^0` the whole ring. Then `C 0 = I`, and from some index onward each `C k` equals the
Ratliff–Rush closure, the union of the `C j` for `j ≥ 1`. The ideal need not contain a
non-zero-divisor.

Source: [T. J. Puthenpurakal and F. Zulfeqarr, *Ratliff-Rush filtrations associated with
ideals and modules over a Noetherian ring* (§1, ascending chain and Remarks 1.1(a)–(b), p. 3,
with the ring as module)][puthenpurakal2007ratliffv2] (not read; unverified). For regular
ideals, [M. E. Rossi and I. Swanson, *Notes on the behavior of the Ratliff-Rush filtration*
(introduction, p. 2, paragraph on stabilization)][rossi2002notesv1] (not read; unverified). -/
public theorem stable_power_colons {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    let C := fun k : ℕ ↦ (I ^ (k + 1)).colon (I ^ k : Ideal R)
    C 0 = I ∧ ∃ N : ℕ, ∀ k ≥ N, (C k : Set R) = ⋃ j : ℕ, (C (j + 1) : Set R) := by
  intro C
  refine ⟨by simp [C], ?_⟩
  have mono : Monotone C := by
    apply monotone_nat_of_le_succ
    intro k x hx
    have h : x • (I ^ k : Ideal R) ≤ I ^ (k + 1) := Submodule.mem_colon_iff_le.mp hx
    apply Submodule.mem_colon_iff_le.mpr
    rw [pow_succ I k, ← smul_mul_assoc, pow_succ I (k + 1)]
    exact Ideal.mul_mono_left h
  obtain ⟨N, hN : ∀ k ≥ N, C N = C k⟩ :=
    monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) ⟨C, mono⟩
  refine ⟨N, fun k hk ↦ Set.Subset.antisymm ?_ ?_⟩
  · exact Set.subset_iUnion_of_subset k (mono (Nat.le_succ k))
  · refine Set.iUnion_subset fun j ↦ ?_
    rw [← hN k hk, hN (max N (j + 1)) (le_max_left ..)]
    exact mono (le_max_right ..)

end EventualColon
