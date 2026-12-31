/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CentralSeriesByCommutators

/-!
# The commutator test for a central series

For an ascending chain `1 = A 0 ≤ A 1 ≤ ⋯` and a descending chain `G = B 0 ≥ B 1 ≥ ⋯` of subgroups
of a group `G`, each chain is central (every term normal in `G`, each successive factor central in
the quotient of `G` by the smaller term) if and only if `⁅⊤, A (k + 1)⁆ ≤ A k`, respectively
`⁅⊤, B k⁆ ≤ B (k + 1)`, for every `k`. This file states both cases together.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- **Testing a central series by commutators.** Let `A : ℕ → Subgroup G` be an ascending chain
(`Monotone A`) with `A 0 = ⊥`, and `B : ℕ → Subgroup G` a descending chain (`Antitone B`) with
`B 0 = ⊤`. Then:

* the ascending chain is central, meaning every `A k` is normal in `G` and the image of `A (k + 1)`
  in `G ⧸ A k` lies in the center of `G ⧸ A k`, if and only if `⁅⊤, A (k + 1)⁆ ≤ A k` for
  every `k`;
* the descending chain is central, meaning `B 0` and every `B (k + 1)` are normal in `G` and the
  image of `B k` in `G ⧸ B (k + 1)` lies in the center of `G ⧸ B (k + 1)`, if and only if
  `⁅⊤, B k⁆ ≤ B (k + 1)` for every `k`.

The two cases are `Subgroup.ascending_chain_isCentral_iff` and
`Subgroup.descending_chain_isCentral_iff`; the hypothesis `B 0 = ⊤` gives the normality of `B 0`.

Source: [K. Conrad, *Subgroup series I* (June 2025, §4, Definition 4.1 and the central-series
assertions of Theorem 4.3, p. 7)][conrad-subgroup-series-1] (not read; unverified). -/
theorem isCentral_chain_iff_commutator_le (A B : ℕ → Subgroup G) (hA0 : A 0 = ⊥)
    (hA : Monotone A) (hB0 : B 0 = ⊤) (hB : Antitone B) :
    ((∀ k, ∃ _ : (A k).Normal,
        (A (k + 1)).map (QuotientGroup.mk' (A k)) ≤ center (G ⧸ A k)) ↔
      ∀ k, ⁅(⊤ : Subgroup G), A (k + 1)⁆ ≤ A k) ∧
    (((B 0).Normal ∧ ∀ k, ∃ _ : (B (k + 1)).Normal,
        (B k).map (QuotientGroup.mk' (B (k + 1))) ≤ center (G ⧸ B (k + 1))) ↔
      ∀ k, ⁅(⊤ : Subgroup G), B k⁆ ≤ B (k + 1)) := by
  have hN : (B 0).Normal := by rw [hB0]; infer_instance
  exact ⟨ascending_chain_isCentral_iff A hA0 hA,
    (and_iff_right hN).trans (descending_chain_isCentral_iff B hB)⟩

end Subgroup
