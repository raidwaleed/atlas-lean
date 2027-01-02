/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
import Mathlib.Data.List.TakeDrop

/-!
# Exchanging blocks with equal borders preserves the `k`-mer multiset

For a word `s` over an alphabet `α` and a length `L`,
`Cslib.Bioinformatics.Assembly.DeBruijn.kmers L s` lists the `|s| + 1 - L` factors
`(s.drop i).take L` of `s`, read left to right. Two blocks of a word may be exchanged without
disturbing that list, up to order, as soon as the blocks agree on their first `L - 1` letters
and on their last `L - 1` letters: the `L`-mers inside a block move with it, and an `L`-mer
straddling a junction sees only the last `L - 1` letters on its left and the first `L - 1`
letters on its right, which such an exchange leaves unchanged.

Two instances are proved here. In the first, a word
`c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z ++ B ++ c₂` carries two interleaved repeated factors `A` and
`B`, and the gaps `x` and `z` are exchanged; it assumes `1 ≤ L`, `L - 1 ≤ |A|` and
`L - 1 ≤ |B|`. In the second, a word `c₀ ++ A ++ d₁ ++ A ++ d₂ ++ A ++ c₃` carries three copies
of `A`, and the two gaps `d₁` and `d₂` between consecutive copies are exchanged; it assumes
`1 ≤ L` and `L - 1 ≤ |A|`. Nothing is assumed about the gaps or about the flanks `c₀`, `c₁`,
`c₂`, `c₃`, which may be empty or shorter than `L - 1`.

These exchanges are the ones behind the lower bound on the read length in shotgun sequencing:
at read lengths where no read can reach across a repeated factor, the reads of the exchanged
word at all starting positions are those of the original one, with the same multiplicities.
-/

namespace Cslib.Bioinformatics.Assembly.BlockExchangeKmers

@[expose] public section

open Cslib.Bioinformatics.Assembly.DeBruijn (kmers kmers_cons)

variable {α : Type*} {L : ℕ} {A B v : List α}

/-- **Peeling the last block.** If `1 ≤ L` and `v` has at least `L - 1` letters, then the `L`-mers
of `u ++ v ++ q`, in order, are the `L`-mers of `u ++ v` followed by the `L`-mers of the word made
of the last `L - 1` letters of `v` and then `q`. -/
private theorem kmers_peel (hL : 1 ≤ L) (hv : L - 1 ≤ v.length) (u q : List α) :
    kmers L (u ++ v ++ q) =
      kmers L (u ++ v) ++ kmers L (v.drop (v.length - (L - 1)) ++ q) := by
  have key (t b : List α) (hb : b.length = L - 1) :
      kmers L (t ++ b ++ q) = kmers L (t ++ b) ++ kmers L (b ++ q) := by
    induction t with
    | nil => simp [kmers, show b.length + 1 - L = 0 by omega]
    | cons a t ih =>
        have hhead : (a :: (t ++ b ++ q)).take L = (a :: (t ++ b)).take L :=
          List.take_append_of_le_length (l₁ := a :: (t ++ b)) (by simp; omega)
        simp only [List.cons_append]
        rw [kmers_cons L a _ (by simp; omega), kmers_cons L a _ (by simp; omega), ih, hhead,
          List.cons_append]
  have h := key (u ++ v.take (v.length - (L - 1))) (v.drop (v.length - (L - 1))) (by simp; omega)
  rwa [List.append_assoc u, List.take_append_drop] at h

/-- `kmers_peel` for a last block written as `y ++ w`: if `1 ≤ L` and `v` has at least `L - 1`
letters, then the `L`-mers of `u ++ v ++ y ++ w`, in order, are the `L`-mers of `u ++ v` followed
by the `L`-mers of the word made of the last `L - 1` letters of `v`, then `y`, then `w`. -/
private theorem kmers_peel₂ (hL : 1 ≤ L) (hv : L - 1 ≤ v.length) (u y w : List α) :
    kmers L (u ++ v ++ y ++ w) =
      kmers L (u ++ v) ++ kmers L (v.drop (v.length - (L - 1)) ++ y ++ w) := by
  simpa only [List.append_assoc] using kmers_peel hL hv u (y ++ w)

private theorem perm_swap_middle {β : Type*} (X P Q Z : List β) :
    (X ++ P ++ Q ++ Z).Perm (X ++ Q ++ P ++ Z) := by
  simp only [List.append_assoc]
  exact List.Perm.append_left X (List.perm_append_comm_assoc P Q Z)

private theorem perm_swap_blocks {β : Type*} (X P Y Q Z : List β) :
    (X ++ P ++ Y ++ Q ++ Z).Perm (X ++ Q ++ Y ++ P ++ Z) := by
  simp only [List.append_assoc]
  refine List.Perm.append_left X ?_
  refine (List.perm_append_comm_assoc P Y (Q ++ Z)).trans ?_
  exact (List.Perm.append_left Y (List.perm_append_comm_assoc P Q Z)).trans
    (List.perm_append_comm_assoc Q Y (P ++ Z)).symm

/-- **Exchanging the gaps of two interleaved repeats.** Let a word read
`c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z ++ B ++ c₂`, so that the factor `A` occurs once before each
of the two occurrences of the factor `B` and the two pairs of occurrences interleave, and let
`L` satisfy `1 ≤ L`, `L - 1 ≤ |A|` and `L - 1 ≤ |B|`. Exchanging the gap `x` between the first
occurrence of `A` and the first occurrence of `B` with the gap `z` between the second ones
permutes the list `kmers L` of length-`L` factors: the two words have the same `L`-mers with the
same multiplicities.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Figure 4 and Theorem 1, where the segments lying between two interleaved
repeats are swapped. -/
theorem kmers_exchange_interleaved (hL : 1 ≤ L) (hA : L - 1 ≤ A.length)
    (hB : L - 1 ≤ B.length) (c₀ x c₁ z c₂ : List α) :
    (kmers L (c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z ++ B ++ c₂)).Perm
      (kmers L (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂)) := by
  simp only [kmers_peel hL hB, kmers_peel₂ hL hA, kmers_peel₂ hL hB]
  exact perm_swap_blocks _ _ _ _ _

/-- **Exchanging the gaps of a triple repeat.** Let a word read
`c₀ ++ A ++ d₁ ++ A ++ d₂ ++ A ++ c₃`, so that the factor `A` occurs three times, and let `L`
satisfy `1 ≤ L` and `L - 1 ≤ |A|`. Exchanging the gap `d₁` between the first two occurrences
with the gap `d₂` between the last two permutes the list `kmers L` of length-`L` factors: the
two words have the same `L`-mers with the same multiplicities.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1 and the paragraph introducing triple repeats, where three
unbridged copies of a triple repeat allow the exchange analogous to that of Figure 4. -/
theorem kmers_exchange_triple (hL : 1 ≤ L) (hA : L - 1 ≤ A.length) (c₀ d₁ d₂ c₃ : List α) :
    (kmers L (c₀ ++ A ++ d₁ ++ A ++ d₂ ++ A ++ c₃)).Perm
      (kmers L (c₀ ++ A ++ d₂ ++ A ++ d₁ ++ A ++ c₃)) := by
  simp only [kmers_peel hL hA, kmers_peel₂ hL hA]
  exact perm_swap_middle _ _ _ _

end

end Cslib.Bioinformatics.Assembly.BlockExchangeKmers
