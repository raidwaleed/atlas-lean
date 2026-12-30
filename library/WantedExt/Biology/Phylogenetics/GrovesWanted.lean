/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.Groves
public import Domains.Biology.Phylogenetics.GrovesMaximalTwoOverlapGrovesPartition
public import Domains.Biology.Phylogenetics.GrovesGroveUnionConjectureEquiv
public import Domains.Biology.Phylogenetics.GrovesIsGroveOfIsTwoOverlapGrove
public import Domains.Biology.Phylogenetics.GrovesIsGroveIffIsTripartitionGrove
public import Domains.Biology.Phylogenetics.GrovesStrictlyInformativeGroveUnionCounterexample
public import Domains.Biology.Phylogenetics.GrovesInformativeGroveUnionCounterexample

/-!
# Testing groves and taking their unions

The tripartition test concerns a single family. In contrast, the grove union conjecture
compares three assertions about *all* finite databases. Its counterexamples below use
natural numbers as taxon labels. For 2-overlap groves the partition has a graph description.

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (§§3.1–3.2, 3.4–3.5)][fischer2011groves] (not read; unverified).
-/

namespace Domains.Biology.Phylogenetics.Groves

variable {α : Type*} [DecidableEq α]

/-- For natural-number taxa the nonempty maximal groves need not partition the database,
distinct maximal groves need not be disjoint, and union closure fails. In particular, adjoining
`{1}` separately to the one-member families on `{1,2,3}` and `{1,4,5}` gives two groves with
a common member whose union is not a grove.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(Lemma 3.8 and Proposition 3.9, including its proof)][fischer2011groves] (not read; unverified). -/
public theorem_wanted groveUnion_counterexample :
    let A : Finset (Finset ℕ) := {{1, 2, 3}, {1}}
    let B : Finset (Finset ℕ) := {{1, 4, 5}, {1}}
    IsGrove A ∧ IsGrove B ∧ (A ∩ B).Nonempty ∧ ¬ IsGrove (A ∪ B) ∧
      ¬ MaximalGrovesPartition (IsGrove (α := ℕ)) ∧ ¬ GroveUnionClosed (IsGrove (α := ℕ)) ∧
      ¬ MaximalGrovesDisjoint (IsGrove (α := ℕ))

end Domains.Biology.Phylogenetics.Groves
