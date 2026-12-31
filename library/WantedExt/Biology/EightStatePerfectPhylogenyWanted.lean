/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.CharacterCompatibility
public import Mathlib

@[expose] public section

namespace WantedExt.Biology.EightStatePerfectPhylogenyWanted

open Domains.Biology.Phylogenetics.CharacterCompatibility (Compatible)

/-- **No size bound for eight-state perfect phylogeny obstructions.** For every integer
$r \ge 8$ and every integer $t$, there is an incompatible family of characters on a finite
taxon set, each with at most $r$ nonempty states, for which every subfamily of size at
most $t$ is compatible. For every even $n \ge 4$, there is an incompatible family of
$2n-4$ distinct characters on $2n$ taxa, each with at most eight nonempty states, such that
deleting any single character restores compatibility.

L. van Iersel, M. Jones, and S. Kelk, “A third strike against perfect phylogeny,”
arXiv:1804.07232v2, Section 1.1, Section 3.2 (Definition 4, Lemmas 22 and 29), and Theorem 30. -/
theorem_wanted unboundedMinimalObstructions :
    (∀ r : ℕ, 8 ≤ r → ∀ t : ℤ,
      ∃ (m : ℕ) (C : Finset (Setoid (Fin m))),
        (∀ χ ∈ C, Nat.card (Quotient χ) ≤ r) ∧
        ¬ Compatible (C : Set (Setoid (Fin m))) ∧
        ∀ D : Finset (Setoid (Fin m)), D ⊆ C → (D.card : ℤ) ≤ t →
          Compatible (D : Set (Setoid (Fin m)))) ∧
    (∀ n : ℕ, Even n → 4 ≤ n →
      ∃ C : Finset (Setoid (Fin (2 * n))),
        (∀ χ ∈ C, Nat.card (Quotient χ) ≤ 8) ∧
        C.card = 2 * n - 4 ∧
        ¬ Compatible (C : Set (Setoid (Fin (2 * n)))) ∧
        ∀ χ ∈ C, Compatible ((C : Set (Setoid (Fin (2 * n)))) \ {χ}))

end WantedExt.Biology.EightStatePerfectPhylogenyWanted
