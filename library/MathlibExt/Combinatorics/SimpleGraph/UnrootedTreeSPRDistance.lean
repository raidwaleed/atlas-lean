/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.UnrootedTreeSPR
public import Mathlib.Data.ENat.Lattice

/-!
# The SPR distance between unrooted binary phylogenetic trees

`UnrootedBinaryTree.sprEdist T T'` is the least number of subtree prune and regraft moves
(`UnrootedBinaryTree.IsSPRStep`) leading from `T` to a tree isomorphic to `T'`, as an extended
natural number: it is `⊤` when no such sequence of moves exists.

## Main definitions

* `UnrootedBinaryTree.sprEdist`: the SPR distance.

## Main results

* `UnrootedBinaryTree.exists_isLeast_sprEdist`: if some sequence of moves exists, the least
  length is attained and equals the distance.
* `UnrootedBinaryTree.sprEdist_eq_zero_iff`: the distance is `0` exactly for isomorphic trees.
* `UnrootedBinaryTree.sprEdist_ne_top_iff`: the distance is finite exactly when some sequence of
  moves exists.

## Implementation notes

The value `⊤` for trees joined by no sequence of moves keeps the distance `0` only for
isomorphic trees. Allen and Steel show that such a sequence exists for every pair of trees on
the same taxa, so the distance is always finite; that is not proved here. This distance uses the
graph-surgery step `UnrootedBinaryTree.IsSPRStep`, not the split-defined step of
`Domains.Biology.Phylogenetics.MaximumParsimonyDistance.sprDist`.

## References

* B. L. Allen and M. Steel, *Subtree transfer operations and their induced metrics on
  evolutionary trees*, Ann. Comb. 5 (2001), 1–15, Definition 2.6, Section 2.3 and
  Theorem 2.10(1).
-/

@[expose] public section

namespace MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree

variable {X : Type}

/-- **SPR distance.** For unrooted binary phylogenetic trees $T$ and $T'$ on the same set $X$
of taxa, $d_{\mathrm{SPR}}(T, T')$ is the least $k \ge 0$ for which there are trees
$T = T_0, T_1, \dots, T_k$ on $X$ such that each $T_i$ is obtained from $T_{i-1}$ by one SPR
(`IsSPRStep`) and $T_k$ is isomorphic to $T'$ (`Iso`). It is an extended natural number, equal
to $\top$ when there is no such $k$. Allen and Steel show that such a sequence exists for every
pair $T, T'$; that is not part of this definition.

Source: B. L. Allen and M. Steel, *Subtree transfer operations and their induced metrics on
evolutionary trees*, Ann. Comb. 5 (2001), 1–15, Definition 2.6 (p. 5), Section 2.3 (p. 5) and
Theorem 2.10(1) (p. 6). -/
noncomputable def sprEdist (T T' : UnrootedBinaryTree X) : ℕ∞ :=
  ⨅ k ∈ {k : ℕ | ∃ f : Fin (k + 1) → UnrootedBinaryTree X, f 0 = T ∧ (f (Fin.last k)).Iso T' ∧
    ∀ i : Fin k, (f i.castSucc).IsSPRStep (f i.succ)}, (k : ℕ∞)

-- A consequence of the definition of `sprEdist`: if some sequence of SPR moves leads from `T`
-- to a tree isomorphic to `T'`, a least length is attained and equals the distance.
theorem exists_isLeast_sprEdist {T T' : UnrootedBinaryTree X}
    (h : ∃ k : ℕ, ∃ f : Fin (k + 1) → UnrootedBinaryTree X, f 0 = T ∧ (f (Fin.last k)).Iso T' ∧
      ∀ i : Fin k, (f i.castSucc).IsSPRStep (f i.succ)) :
    ∃ k : ℕ, IsLeast {k : ℕ | ∃ f : Fin (k + 1) → UnrootedBinaryTree X, f 0 = T ∧
      (f (Fin.last k)).Iso T' ∧ ∀ i : Fin k, (f i.castSucc).IsSPRStep (f i.succ)} k ∧
      sprEdist T T' = k := by
  refine ⟨sInf _, ⟨Nat.sInf_mem h, fun j hj => Nat.sInf_le hj⟩, ?_⟩
  rw [sprEdist, ENat.natCast_sInf (s := {k : ℕ | _}) h]

-- A consequence of the definition of `sprEdist`: the distance is finite exactly when some
-- sequence of SPR moves leads from `T` to a tree isomorphic to `T'`.
theorem sprEdist_ne_top_iff {T T' : UnrootedBinaryTree X} :
    sprEdist T T' ≠ ⊤ ↔ ∃ k : ℕ, ∃ f : Fin (k + 1) → UnrootedBinaryTree X, f 0 = T ∧
      (f (Fin.last k)).Iso T' ∧ ∀ i : Fin k, (f i.castSucc).IsSPRStep (f i.succ) := by
  constructor
  · intro h
    by_contra hne
    refine h ?_
    rw [sprEdist]
    exact iInf₂_eq_top.2 fun k hk => (hne ⟨k, hk⟩).elim
  · intro h
    obtain ⟨k, -, hk⟩ := exists_isLeast_sprEdist h
    rw [hk]
    exact ENat.natCast_ne_top k

-- A consequence of the definition of `sprEdist`: the distance is `0` exactly when `T` and `T'`
-- are isomorphic.
theorem sprEdist_eq_zero_iff {T T' : UnrootedBinaryTree X} : sprEdist T T' = 0 ↔ T.Iso T' := by
  constructor
  · intro h
    obtain ⟨k, ⟨⟨f, hf0, hfT, -⟩, -⟩, hk⟩ :=
      exists_isLeast_sprEdist (sprEdist_ne_top_iff.1 (h ▸ ENat.zero_ne_top))
    rw [h, eq_comm, Nat.cast_eq_zero] at hk
    subst hk
    exact hf0 ▸ hfT
  · intro h
    obtain ⟨k, ⟨-, hle⟩, hk⟩ := exists_isLeast_sprEdist
      ⟨0, fun _ => T, rfl, h, fun i => i.elim0⟩
    have : k = 0 := Nat.le_zero.1 (hle ⟨fun _ => T, rfl, h, fun i => i.elim0⟩)
    rw [hk, this, Nat.cast_zero]

end MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree
