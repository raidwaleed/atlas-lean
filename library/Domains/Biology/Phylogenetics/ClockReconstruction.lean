/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.ConcatenatedDistances
import all CSLibExt.Bioinformatics.Phylogenetics.Splits

/-!
**Robustness of average linkage on a resolved clock tree.** If positive differences between
distances from the same taxon are at least $2r$, perturbing all entries by less than $r$ does
not reverse a rooted triplet in any complete UPGMA run. Heights of unrelated internal nodes
need not be separated. The observed matrix need not itself be ultrametric.

Source: G. Dasarathy, R. Nowak and S. Roch, *Data requirement for phylogenetic inference from
multiple loci: a new distance method*, [arXiv:1404.7055][dasarathy2015metal],
Theorem 2; deterministic stability argument given here.
-/

public section

open Finset
open Cslib.Bioinformatics.Phylogenetics.Splits

namespace Domains.Biology.Phylogenetics.ClockReconstruction

private theorem average_close {X : Type} (p : X → X → ℝ)
    {A B : Finset X} (hA : A.Nonempty) (hB : B.Nonempty) {v r : ℝ}
    (h : ∀ a ∈ A, ∀ b ∈ B, |p a b - v| < r) : |avgDist p A B - v| < r := by
  have hlow : ∑ a ∈ A, ∑ b ∈ B, (v - r) < ∑ a ∈ A, ∑ b ∈ B, p a b :=
    sum_lt_sum_of_nonempty hA fun a ha ↦ sum_lt_sum_of_nonempty hB fun b hb ↦ by
      linarith [(abs_lt.mp (h a ha b hb)).1]
  have hhigh : ∑ a ∈ A, ∑ b ∈ B, p a b < ∑ _a ∈ A, ∑ _b ∈ B, (v + r) :=
    sum_lt_sum_of_nonempty hA fun a ha ↦ sum_lt_sum_of_nonempty hB fun b hb ↦ by
      linarith [(abs_lt.mp (h a ha b hb)).2]
  have hpos : 0 < (A.card : ℝ) * B.card := by exact_mod_cast Nat.mul_pos hA.card_pos hB.card_pos
  simp only [sum_const, nsmul_eq_mul] at hlow hhigh
  change |(∑ a ∈ A, ∑ b ∈ B, p a b) / (A.card * B.card : ℝ) - v| < r
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hpos, div_lt_iff₀ hpos]
  constructor <;> nlinarith only [hlow, hhigh]

private theorem average_close_cross {X : Type} {p d : X → X → ℝ} (hd : IsUltrametric d)
    {r : ℝ} (herr : ∀ x y, |p x y - d x y| < r) {A B : Finset X}
    (ha : IsWeakCluster d A) (hb : IsWeakCluster d B) (hab : Disjoint A B)
    {x y : X} (hx : x ∈ A) (hy : y ∈ B) : |avgDist p A B - d x y| < r := by
  apply average_close p ⟨x, hx⟩ ⟨y, hy⟩
  intro a ha' b hb'
  have hfirst : d a b = d x b := cross_eq hd ha hab ha' hx hb'
  have hlast : d b x = d y x := cross_eq hd hb hab.symm hb' hy hx
  have heq : d a b = d x y := hfirst.trans ((hd.symm x b).trans (hlast.trans (hd.symm y x)))
  rw [← heq]
  exact herr a b

/-- **Strict triplet decisions survive entrywise error.** If $d_{ab}+2r\le d_{ac}$ and
$d_{ab}+2r\le d_{bc}$, errors of magnitude less than $r$ give
$\hat d_{ab}<\min(\hat d_{ac},\hat d_{bc})$.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 2, triplet comparison. -/
theorem noisy_triplet {X : Type*} {p d : X → X → ℝ} {r : ℝ} (herr : ∀ x y, |p x y - d x y| < r)
    (a b c : X) (hac : d a b + 2 * r ≤ d a c) (hbc : d a b + 2 * r ≤ d b c) :
    p a b < min (p a c) (p b c) := by
  exact lt_min (by linarith [(abs_lt.mp (herr a b)).2, (abs_lt.mp (herr a c)).1])
    (by linarith [(abs_lt.mp (herr a b)).2, (abs_lt.mp (herr b c)).1])

private theorem merge_order {X : Type} {d p : X → X → ℝ} {r : ℝ}
    (hgap : ∀ x y z, x ≠ y → x ≠ z → d x y < d x z → d x y + 2 * r ≤ d x z)
    (hd : IsUltrametric d) (herr : ∀ x y, |p x y - d x y| < r)
    {A B E : Finset X} (ha : IsWeakCluster d A) (hb : IsWeakCluster d B)
    (he : IsWeakCluster d E) (hab : Disjoint A B) (hae : Disjoint A E)
    (hmin : avgDist p A B ≤ avgDist p A E) {x y z : X} (hx : x ∈ A) (hy : y ∈ B)
    (hz : z ∈ E) : d x y ≤ d x z := by
  by_contra! hrev
  have hxz : x ≠ z := fun h ↦ disjoint_left.mp hae hx (h ▸ hz)
  have hxy : x ≠ y := fun h ↦ disjoint_left.mp hab hx (h ▸ hy)
  have hsep := hgap x z y hxz hxy hrev
  have hone := average_close_cross hd herr ha hb hab hx hy
  have htwo := average_close_cross hd herr ha he hae hx hz
  linarith [(abs_lt.mp hone).1, (abs_lt.mp htwo).2]

private theorem avg_comm {X : Type} {p : X → X → ℝ} (hs : ∀ x y, p x y = p y x)
    (A B : Finset X) : avgDist p A B = avgDist p B A := by
  delta avgDist
  rw [sum_comm, mul_comm (A.card : ℝ)]
  congr 1
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ hs x y

private theorem run_invariant {X : Type} [Fintype X] [DecidableEq X] {d p : X → X → ℝ}
    (hd : IsUltrametric d) (hs : ∀ x y, p x y = p y x) {r : ℝ} (hr : 0 < r)
    (herr : ∀ x y, |p x y - d x y| < r)
    (hgap : ∀ x y z, x ≠ y → x ≠ z → d x y < d x z → d x y + 2 * r ≤ d x z)
    {P : Finset (Finset X)} {c : X → X → ℝ} (h : UpgmaReaches p P c) :
    (∀ A ∈ P, IsWeakCluster d A) ∧ ∀ A ∈ P, ∀ x ∈ A, ∀ y ∈ A, |c x y - d x y| < r := by
  induction h with
  | init =>
    constructor
    · intro A hA
      obtain ⟨x, _, rfl⟩ := mem_image.mp hA
      intro y hy z hz w hw
      obtain rfl := mem_singleton.mp hy
      obtain rfl := mem_singleton.mp hz
      rw [hd.self]
      exact (hd.pos _ _ (fun e ↦ hw (mem_singleton.mpr e.symm))).le
    · intro A hA
      obtain ⟨x, _, rfl⟩ := mem_image.mp hA
      simpa [hd.self] using hr
  | @step P c A B hrun hA hB hAB hmin ih =>
    have hpart := isPartition_of_upgmaReaches hrun
    have hdis := hpart.2.2 A hA B hB hAB
    have hdist {x y : X} (hx : x ∈ A) (hy : y ∈ B) :=
      average_close_cross hd herr (ih.1 A hA) (ih.1 B hB) hdis hx hy
    constructor
    · intro D hD
      obtain rfl | hkeep := mem_insert.mp hD
      · intro x hx y hy z hz
        obtain ⟨E, hE, hzE⟩ := hpart.2.1 z
        have hzA : z ∉ A := fun hzA ↦ hz (mem_union_left B hzA)
        have hzB : z ∉ B := fun hzB ↦ hz (mem_union_right A hzB)
        have hAE : A ≠ E := fun e ↦ hzA (e ▸ hzE)
        have hBE : B ≠ E := fun e ↦ hzB (e ▸ hzE)
        rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
        · exact ih.1 A hA x hx y hy z hzA
        · exact merge_order hgap hd herr (ih.1 A hA) (ih.1 B hB) (ih.1 E hE) hdis
            (hpart.2.2 A hA E hE hAE) (hmin A hA E hE hAE) hx hy hzE
        · apply merge_order hgap hd herr (ih.1 B hB) (ih.1 A hA) (ih.1 E hE) hdis.symm
            (hpart.2.2 B hB E hE hBE) _ hx hy hzE
          rw [avg_comm hs B A]
          exact hmin B hB E hE hBE
        · exact ih.1 B hB x hx y hy z hzB
      · exact ih.1 D (mem_of_mem_erase (mem_of_mem_erase hkeep))
    · intro D hD x hx y hy
      dsimp only
      split_ifs with hcross
      · rcases hcross with ⟨hx', hy'⟩ | ⟨hy', hx'⟩
        · exact hdist hx' hy'
        · rw [hd.symm x y]
          exact hdist hx' hy'
      · obtain rfl | hkeep := mem_insert.mp hD
        · rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
          · exact ih.2 A hA x hx y hy
          · exact (hcross (Or.inl ⟨hx, hy⟩)).elim
          · exact (hcross (Or.inr ⟨hx, hy⟩)).elim
          · exact ih.2 B hB x hx y hy
        · exact ih.2 D (mem_of_mem_erase (mem_of_mem_erase hkeep)) x hx y hy

/-- **Noisy UPGMA preserves the resolved rooted triples.** Let $d$ be ultrametric and let
$p$ be symmetric with $|p_{xy}-d_{xy}|<r$ for $r>0$. Suppose unequal distances from a
taxon to two other taxa differ by at least $2r$. In any completed run the recorded heights
$c_{xy}$ obey $|c_{xy}-d_{xy}|<r$. Every resolved rooted triple $ab\mid z$ of $d$ has
$c_{ab}<\min(c_{az},c_{bz})$, independently of the tie-breaking between merges.

Source: Dasarathy, Nowak and Roch, [arXiv:1404.7055][dasarathy2015metal],
Theorem 2; robustness for the rooted triples derived here. -/
theorem upgma_preserves_triplets {X : Type} [Fintype X] [DecidableEq X] {d p : X → X → ℝ}
    (hd : IsUltrametric d) (hs : ∀ x y, p x y = p y x) {r : ℝ} (hr : 0 < r)
    (herr : ∀ x y, |p x y - d x y| < r)
    (hgap : ∀ x y z, x ≠ y → x ≠ z → d x y < d x z → d x y + 2 * r ≤ d x z)
    {c : X → X → ℝ} (h : UpgmaReaches p {univ} c) :
    (∀ x y, |c x y - d x y| < r) ∧ ∀ a b z, a ≠ b → a ≠ z → b ≠ z →
      d a b < min (d a z) (d b z) → c a b < min (c a z) (c b z) := by
  have hclose (x y : X) := (run_invariant hd hs hr herr hgap h).2 univ (mem_singleton_self _)
    x (mem_univ x) y (mem_univ y)
  refine ⟨hclose, fun a b z hab haz hbz htr ↦ ?_⟩
  obtain ⟨hac, hbc⟩ := lt_min_iff.mp htr
  apply noisy_triplet hclose a b z (hgap a b z hab haz hac)
  rw [hd.symm a b] at hbc ⊢
  exact hgap b a z hab.symm hbz hbc

end Domains.Biology.Phylogenetics.ClockReconstruction
