/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SetFamily.RelativeSpread
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spread lower bounds for families without `r` pairwise disjoint members

Companion lower-bound barrier to `SetFamily.exists_pairwiseDisjoint_of_isRelSpread`.
For integers `r ≥ 2`, `h ≥ 2`, `b = r + h - 2`, and `M` satisfying `b ^ h ≤ M * b.choose h`,
partition `M * b` elements into `M` disjoint blocks of size `b`, and let `heavyBlockFamily M b h`
consist of all `(M + h - 1)`-element sets formed by choosing one *heavy* block `i`, an `h`-element
subset of block `i`, and one element from each of the remaining `M - 1` blocks.

This family is `(M + h - 1)`-uniform, contains no `r` pairwise disjoint sets (if `A₁, …, Aᵣ` were
pairwise disjoint, then `A₁`'s heavy block would contain `h` elements of `A₁` and at least one
element from each of `A₂, …, Aᵣ`, exceeding `b = r + h - 2`), and is relatively `κ`-spread with
`κ = M * b / (M + h - 1)`. Setting `M = ⌈b ^ h / b.choose h⌉` yields additive spread
`κ = r + (1 - o(1)) * log w / log log w` at uniformity `w = M + h - 1`. In particular, for
`r = 2` (`b = h = s`, `M = s ^ s`), there exist intersecting uniform families of arbitrarily large
relative spread (`SetFamily.exists_intersecting_uniform_isRelSpread_gt`), proving that the
dependence on the set-size bound `ℓ` in `exists_pairwiseDisjoint_of_isRelSpread` cannot be removed
even for `r = 2`.

## Proof

Because `h ≥ 2`, the heavy block of a member `A ∈ heavyBlockFamily M b h` is uniquely determined,
giving `|heavyBlockFamily M b h| = M * b.choose h * b ^ (M - 1)`. For any `S ⊆ Fin M × Fin b`:
* If `S = ∅`, the spread inequality is an equality.
* If `S` meets some block `i₀` in `a ≥ 2` elements, then any superset of `S` in the family must
  have heavy block `i₀` and meet every other block in at most one element of `S`; the fraction of
  such members is at most `((b - a).choose (h - a) / (M * b.choose h)) * b ^ (-t) ≤ b ^ (-|S|)
  ≤ κ ^ (-|S|)` using `(b - a).choose (h - a) ≤ b ^ (h - a)` and `b ^ h ≤ M * b.choose h`.
* If `S` meets `t = |S|` blocks in one element each, summing over the `t` hit blocks and `M - t`
  missed blocks and applying `b * (b - 1).choose (h - 1) = h * b.choose h` together with
  Bernoulli's inequality `(1 + (h - 1) / M) ^ t ≥ 1 + t * (h - 1) / M` gives fraction
  `b ^ (-t) * (1 + t * (h - 1) / M) ≤ (M * b / (M + h - 1)) ^ (-t) = κ ^ (-|S|)`.

## References

* R. Alweiss, S. Lovett, K. Wu and J. Zhang, *Improved bounds for the sunflower lemma*, Ann. of
  Math. 194 (2021), arXiv:1908.08483v3.
* T. Bell, S. Chueluecha and L. Warnke, *Note on sunflowers*, Discrete Math. 344 (2021) 112367,
  arXiv:2009.09327v2.
-/

open Finset

namespace SetFamily

section Construction

/-- Encoding of a member of `heavyBlockFamily M b h`: a heavy block `i : Fin M`, an `h`-element
subset of block `i`, and one chosen element in every other block `j ≠ i`. -/
private abbrev HeavyBlockCode (M b h : ℕ) :=
  Σ i : Fin M, {C : Finset (Fin b) // #C = h} × ({j : Fin M // j ≠ i} → Fin b)

/-- Realize a `HeavyBlockCode` as a subset of `Fin M × Fin b`. -/
private def evalHeavyCode {M b h : ℕ} (c : HeavyBlockCode M b h) : Finset (Fin M × Fin b) :=
  c.2.1.1.image (fun y => (c.1, y)) ∪
    (univ : Finset {j : Fin M // j ≠ c.1}).image (fun j => (j.1, c.2.2 j))

private lemma mem_evalHeavyCode_iff {M b h : ℕ} (c : HeavyBlockCode M b h)
    (p : Fin M × Fin b) :
    p ∈ evalHeavyCode c ↔
      (p.1 = c.1 ∧ p.2 ∈ c.2.1.1) ∨
      ∃ hne : p.1 ≠ c.1, p.2 = c.2.2 ⟨p.1, hne⟩ := by
  simp only [evalHeavyCode, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro (⟨y, hy, hp⟩ | ⟨j, hp⟩)
    · left
      rcases Prod.mk.inj hp with ⟨h1, h2⟩
      exact ⟨h1.symm, h2 ▸ hy⟩
    · right
      rcases Prod.mk.inj hp with ⟨h1, h2⟩
      have hne : p.1 ≠ c.1 := h1 ▸ j.2
      have hj : (⟨p.1, hne⟩ : {k : Fin M // k ≠ c.1}) = j := Subtype.ext h1.symm
      exact ⟨hne, by rw [hj, ← h2]⟩
  · rintro (⟨h1, h2⟩ | ⟨hne, h2⟩)
    · left; exact ⟨p.2, h2, Prod.ext h1.symm rfl⟩
    · right; exact ⟨⟨p.1, hne⟩, Prod.ext rfl h2.symm⟩

private lemma filter_evalHeavyCode_eq {M b h : ℕ} (c : HeavyBlockCode M b h) :
    (evalHeavyCode c).filter (fun p => p.1 = c.1) = c.2.1.1.image (fun y => (c.1, y)) := by
  ext p
  simp only [mem_filter, mem_evalHeavyCode_iff, mem_image]
  constructor
  · rintro ⟨(⟨h1, h2⟩ | ⟨hne, _⟩), hp⟩
    · exact ⟨p.2, h2, Prod.ext h1.symm rfl⟩
    · exact (hne hp).elim
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Or.inl ⟨rfl, hy⟩, rfl⟩

private lemma filter_evalHeavyCode_ne {M b h : ℕ} (c : HeavyBlockCode M b h)
    {j : Fin M} (hj : j ≠ c.1) :
    (evalHeavyCode c).filter (fun p => p.1 = j) = {(j, c.2.2 ⟨j, hj⟩)} := by
  ext p
  simp only [mem_filter, mem_evalHeavyCode_iff, mem_singleton]
  constructor
  · rintro ⟨(⟨h1, _⟩ | ⟨hne, h2⟩), hp⟩
    · exact (hj (hp.symm.trans h1)).elim
    · have hjEq : (⟨p.1, hne⟩ : {k : Fin M // k ≠ c.1}) = ⟨j, hj⟩ := Subtype.ext hp
      exact Prod.ext hp (by rw [h2, hjEq])
  · rintro rfl
    exact ⟨Or.inr ⟨hj, rfl⟩, rfl⟩

private lemma card_filter_evalHeavyCode_eq {M b h : ℕ} (c : HeavyBlockCode M b h) :
    #((evalHeavyCode c).filter (fun p => p.1 = c.1)) = h := by
  rw [filter_evalHeavyCode_eq, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  exact c.2.1.2

private lemma card_filter_evalHeavyCode_ne {M b h : ℕ} (c : HeavyBlockCode M b h)
    {j : Fin M} (hj : j ≠ c.1) :
    #((evalHeavyCode c).filter (fun p => p.1 = j)) = 1 := by
  rw [filter_evalHeavyCode_ne c hj, card_singleton]

private lemma card_subtype_ne_fin {M : ℕ} (i : Fin M) :
    Fintype.card {j : Fin M // j ≠ i} = M - 1 := by
  rw [← card_univ]
  have hbij : #(univ : Finset {j : Fin M // j ≠ i}) = #(univ.erase i) := by
    refine card_bij (fun j _ => j.1) ?_ ?_ ?_
    · intro j _; exact mem_erase.2 ⟨j.2, mem_univ _⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro j hj
      exact ⟨⟨j, (mem_erase.1 hj).1⟩, mem_univ _, rfl⟩
  rw [hbij, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

private lemma card_evalHeavyCode {M b h : ℕ} (hM : 1 ≤ M) (c : HeavyBlockCode M b h) :
    #(evalHeavyCode c) = M + h - 1 := by
  have hdisj : Disjoint (c.2.1.1.image (fun y => (c.1, y)))
      ((univ : Finset {j : Fin M // j ≠ c.1}).image (fun j => (j.1, c.2.2 j))) := by
    rw [disjoint_left]
    intro p hp1 hp2
    rcases mem_image.1 hp1 with ⟨_, _, rfl⟩
    rcases mem_image.1 hp2 with ⟨j, _, hj⟩
    exact j.2 (Prod.mk.inj hj).1
  rw [evalHeavyCode, card_union_of_disjoint hdisj,
    card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    card_image_of_injective _ (fun _ _ h => Subtype.ext (Prod.mk.inj h).1),
    c.2.1.2, card_univ, card_subtype_ne_fin c.1]
  omega

private lemma evalHeavyCode_injective {M b h : ℕ} (hh : 2 ≤ h) :
    Function.Injective (@evalHeavyCode M b h) := by
  intro c₁ c₂ hEq
  have hi : c₁.1 = c₂.1 := by
    by_contra hne
    have h1 : #((evalHeavyCode c₁).filter (fun p => p.1 = c₁.1)) = h :=
      card_filter_evalHeavyCode_eq c₁
    have h2 : #((evalHeavyCode c₂).filter (fun p => p.1 = c₁.1)) = 1 :=
      card_filter_evalHeavyCode_ne c₂ hne
    rw [hEq] at h1
    omega
  cases c₁ with
  | mk i₁ p₁ =>
    cases c₂ with
    | mk i₂ p₂ =>
      dsimp only at hi
      subst hi
      congr 1
      cases p₁ with
      | mk C₁ x₁ =>
        cases p₂ with
        | mk C₂ x₂ =>
          congr 1
          · apply Subtype.ext
            ext y
            have hmem := congrArg (fun S => (i₁, y) ∈ S) hEq
            simp only [mem_evalHeavyCode_iff, eq_iff_iff] at hmem
            simpa using hmem
          · funext j
            have hmem := congrArg (fun S => (j.1, x₁ j) ∈ S) hEq
            simp only [mem_evalHeavyCode_iff, eq_iff_iff] at hmem
            rcases hmem.1 (Or.inr ⟨j.2, trivial⟩) with ⟨hji, _⟩ | ⟨_, hx⟩
            · exact (j.2 hji).elim
            · exact hx

/-- The underlying `Finset` of `heavyBlockFamily M b h`. -/
private def heavyBlockFinset (M b h : ℕ) : Finset (Finset (Fin M × Fin b)) :=
  (univ : Finset (HeavyBlockCode M b h)).image evalHeavyCode

/-- The heavy-block uniform set family `G_{r, h, M}` on `Fin M × Fin b`: every member picks one
heavy block `i : Fin M`, an `h`-element subset of block `i`, and one element from each of the
remaining `M - 1` blocks. -/
public def heavyBlockFamily (M b h : ℕ) : Multiset (Finset (Fin M × Fin b)) :=
  (heavyBlockFinset M b h).val

private lemma mem_heavyBlockFamily_iff {M b h : ℕ} {A : Finset (Fin M × Fin b)} :
    A ∈ heavyBlockFamily M b h ↔ ∃ c : HeavyBlockCode M b h, evalHeavyCode c = A := by
  change A ∈ (heavyBlockFinset M b h) ↔ _
  simp [heavyBlockFinset]

/-- Every member of `heavyBlockFamily M b h` has cardinality `M + h - 1` (for `1 ≤ M`). -/
public theorem card_eq_of_mem_heavyBlockFamily {M b h : ℕ} (hM : 1 ≤ M)
    {A : Finset (Fin M × Fin b)} (hA : A ∈ heavyBlockFamily M b h) :
    #A = M + h - 1 := by
  rcases mem_heavyBlockFamily_iff.1 hA with ⟨c, rfl⟩
  exact card_evalHeavyCode hM c

/-- Every member of `heavyBlockFamily M b h` is nonempty (for `1 ≤ M` and `2 ≤ h`). -/
public theorem nonempty_of_mem_heavyBlockFamily {M b h : ℕ} (hM : 1 ≤ M) (hh : 2 ≤ h)
    {A : Finset (Fin M × Fin b)} (hA : A ∈ heavyBlockFamily M b h) :
    A.Nonempty := by
  rw [← card_pos, card_eq_of_mem_heavyBlockFamily hM hA]
  omega

/-- **No `r` pairwise disjoint members:** with block size `b = r + h - 2`, the family
`heavyBlockFamily M (r + h - 2) h` contains no `r` pairwise disjoint sets. -/
public theorem not_exists_pairwiseDisjoint_heavyBlockFamily
    {M r h : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h) :
    ¬ ∃ G : Finset (Finset (Fin M × Fin (r + h - 2))),
        #G = r ∧ (∀ A ∈ G, A ∈ heavyBlockFamily M (r + h - 2) h) ∧
        (G : Set (Finset (Fin M × Fin (r + h - 2)))).PairwiseDisjoint id := by
  rintro ⟨G, hGcard, hGmem, hGdisj⟩
  have hGne : G.Nonempty := card_pos.1 (by omega)
  obtain ⟨A₀, hA₀G⟩ := hGne
  rcases mem_heavyBlockFamily_iff.1 (hGmem A₀ hA₀G) with ⟨c₀, rfl⟩
  let i₀ : Fin M := c₀.1
  let slice : Finset (Fin M × Fin (r + h - 2)) → Finset (Fin (r + h - 2)) :=
    fun A => (A.filter (fun p => p.1 = i₀)).image Prod.snd
  have hslice_card : ∀ A ∈ G, 1 ≤ #(slice A) := by
    intro A hAG
    rcases mem_heavyBlockFamily_iff.1 (hGmem A hAG) with ⟨c, rfl⟩
    rw [card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h2 =>
      Prod.ext ((mem_filter.1 hp₁).2.trans (mem_filter.1 hp₂).2.symm) h2]
    by_cases heq : i₀ = c.1
    · rw [heq, card_filter_evalHeavyCode_eq c]; omega
    · rw [card_filter_evalHeavyCode_ne c heq]
  have hslice_A₀ : #(slice (evalHeavyCode c₀)) = h := by
    rw [card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h2 =>
      Prod.ext ((mem_filter.1 hp₁).2.trans (mem_filter.1 hp₂).2.symm) h2]
    exact card_filter_evalHeavyCode_eq c₀
  have hslice_disj : (G : Set _).PairwiseDisjoint slice := by
    intro A₁ hA₁ A₂ hA₂ hne
    rw [Function.onFun, disjoint_left]
    intro y hy₁ hy₂
    rcases mem_image.1 hy₁ with ⟨p₁, hp₁, rfl⟩
    rcases mem_image.1 hy₂ with ⟨p₂, hp₂, hyEq⟩
    rcases mem_filter.1 hp₁ with ⟨hp₁A, hp₁i⟩
    rcases mem_filter.1 hp₂ with ⟨hp₂A, hp₂i⟩
    have hpEq : p₁ = p₂ := Prod.ext (hp₁i.trans hp₂i.symm) hyEq.symm
    exact disjoint_left.1 (hGdisj hA₁ hA₂ hne) hp₁A (hpEq ▸ hp₂A)
  have hsum_le : ∑ A ∈ G, #(slice A) ≤ r + h - 2 := by
    rw [← card_biUnion hslice_disj]
    calc #(G.biUnion slice)
        ≤ #(univ : Finset (Fin (r + h - 2))) := card_le_univ _
      _ = r + h - 2 := Fintype.card_fin _
  have hsum_ge : h + (r - 1) ≤ ∑ A ∈ G, #(slice A) := by
    rw [← add_sum_erase G (fun A => #(slice A)) hA₀G, hslice_A₀]
    have hrest : r - 1 ≤ ∑ A ∈ G.erase (evalHeavyCode c₀), #(slice A) := by
      calc r - 1 = #(G.erase (evalHeavyCode c₀)) := by
            rw [card_erase_of_mem hA₀G, hGcard]
        _ = ∑ _ ∈ G.erase (evalHeavyCode c₀), 1 := by simp
        _ ≤ ∑ A ∈ G.erase (evalHeavyCode c₀), #(slice A) :=
            sum_le_sum fun A hA => hslice_card A (mem_of_mem_erase hA)
    omega
  omega

/-- Elements of `S` lying in block `j`. -/
private def blockFiber {M b : ℕ} (S : Finset (Fin M × Fin b)) (j : Fin M) : Finset (Fin b) :=
  (S.filter (fun p => p.1 = j)).image Prod.snd

private lemma card_blockFiber {M b : ℕ} (S : Finset (Fin M × Fin b)) (j : Fin M) :
    #(blockFiber S j) = #(S.filter (fun p => p.1 = j)) := by
  refine card_image_of_injOn ?_
  intro p₁ hp₁ p₂ hp₂ h2
  exact Prod.ext ((mem_filter.1 hp₁).2.trans (mem_filter.1 hp₂).2.symm) h2

private lemma sum_card_blockFiber {M b : ℕ} (S : Finset (Fin M × Fin b)) :
    ∑ j : Fin M, #(blockFiber S j) = #S := by
  simp_rw [card_blockFiber]
  rw [← card_biUnion]
  · congr 1
    ext p
    simp
  · intro j₁ _ j₂ _ hj
    change Disjoint _ _
    rw [disjoint_left]
    intro p hp1 hp2
    exact hj ((mem_filter.1 hp1).2.symm.trans (mem_filter.1 hp2).2)

private lemma subset_evalHeavyCode_iff {M b h : ℕ}
    (S : Finset (Fin M × Fin b)) (c : HeavyBlockCode M b h) :
    S ⊆ evalHeavyCode c ↔
      blockFiber S c.1 ⊆ c.2.1.1 ∧
      ∀ j : {j : Fin M // j ≠ c.1}, blockFiber S j.1 ⊆ {c.2.2 j} := by
  constructor
  · intro hS
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases mem_image.1 hy with ⟨p, hp, rfl⟩
      rcases mem_filter.1 hp with ⟨hpS, hp1⟩
      rcases (mem_evalHeavyCode_iff c p).1 (hS hpS) with ⟨_, hyC⟩ | ⟨hne, _⟩
      · exact hyC
      · exact (hne hp1).elim
    · intro j y hy
      rcases mem_image.1 hy with ⟨p, hp, rfl⟩
      rcases mem_filter.1 hp with ⟨hpS, hp1⟩
      rcases (mem_evalHeavyCode_iff c p).1 (hS hpS) with ⟨h1, _⟩ | ⟨hne, h2⟩
      · exact (j.2 (hp1.symm.trans h1)).elim
      · simp only [mem_singleton]
        have hjEq : (⟨p.1, hne⟩ : {k : Fin M // k ≠ c.1}) = j := Subtype.ext hp1
        rw [← hjEq]
        exact h2
  · rintro ⟨hC, hx⟩ p hpS
    rw [mem_evalHeavyCode_iff]
    by_cases h1 : p.1 = c.1
    · left
      exact ⟨h1, hC (mem_image.2 ⟨p, mem_filter.2 ⟨hpS, h1⟩, rfl⟩)⟩
    · right
      refine ⟨h1, ?_⟩
      have hy : p.2 ∈ blockFiber S p.1 :=
        mem_image.2 ⟨p, mem_filter.2 ⟨hpS, rfl⟩, rfl⟩
      exact mem_singleton.1 (hx ⟨p.1, h1⟩ hy)

private lemma card_subsets_containing {b h : ℕ} (T : Finset (Fin b)) :
    #(univ.filter (fun C : {C : Finset (Fin b) // #C = h} => T ⊆ C.1)) =
      if #T ≤ h then (b - #T).choose (h - #T) else 0 := by
  by_cases hle : #T ≤ h
  · simp only [hle, ↓reduceIte]
    let comp : Finset (Fin b) := univ \ T
    have hcompCard : #comp = b - #T := by
      rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]
    rw [← hcompCard, ← card_powersetCard (h - #T) comp]
    refine card_bij (fun C _ => C.1 \ T) ?_ ?_ ?_
    · intro C hC
      have hTC : T ⊆ C.1 := (mem_filter.1 hC).2
      rw [mem_powersetCard]
      refine ⟨fun x hx => mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩, ?_⟩
      rw [card_sdiff_of_subset hTC, C.2]
    · intro C₁ hC₁ C₂ hC₂ hEq
      apply Subtype.ext
      rw [← union_sdiff_of_subset (mem_filter.1 hC₁).2,
        ← union_sdiff_of_subset (mem_filter.1 hC₂).2, hEq]
    · intro D hD
      rw [mem_powersetCard] at hD
      have hdisj : Disjoint T D := by
        rw [disjoint_left]
        intro x hxT hxD
        exact (mem_sdiff.1 (hD.1 hxD)).2 hxT
      have hcard : #(T ∪ D) = h := by
        rw [card_union_of_disjoint hdisj, hD.2]
        omega
      exact ⟨⟨T ∪ D, hcard⟩, mem_filter.2 ⟨mem_univ _, subset_union_left⟩,
        union_sdiff_cancel_left hdisj⟩
  · simp only [hle, ↓reduceIte]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro C _ hTC
    have := card_le_card hTC
    rw [C.2] at this
    omega

private lemma card_assignments_covering {M b : ℕ} (S : Finset (Fin M × Fin b)) (i : Fin M) :
    #(univ.filter (fun x : {j : Fin M // j ≠ i} → Fin b =>
        ∀ j, blockFiber S j.1 ⊆ {x j})) =
      if ∀ j : {j : Fin M // j ≠ i}, #(blockFiber S j.1) ≤ 1 then
        b ^ #(univ.filter (fun j : {j : Fin M // j ≠ i} => blockFiber S j.1 = ∅))
      else 0 := by
  let avail : {j : Fin M // j ≠ i} → Finset (Fin b) :=
    fun j => univ.filter (fun y : Fin b => blockFiber S j.1 ⊆ {y})
  have hfilt :
      univ.filter (fun x : {j : Fin M // j ≠ i} → Fin b =>
        ∀ j, blockFiber S j.1 ⊆ {x j}) = Fintype.piFinset avail := by
    ext x
    simp [avail]
  rw [hfilt, Fintype.card_piFinset]
  by_cases hall : ∀ j : {j : Fin M // j ≠ i}, #(blockFiber S j.1) ≤ 1
  · simp only [eq_true hall, ↓reduceIte]
    have hcardJ : ∀ j : {j : Fin M // j ≠ i},
        #(avail j) = if blockFiber S j.1 = ∅ then b else 1 := by
      intro j
      by_cases hemp : blockFiber S j.1 = ∅
      · simp only [hemp, ↓reduceIte]
        have : avail j = univ := by ext y; simp [avail, hemp]
        rw [this, card_univ, Fintype.card_fin]
      · simp only [hemp, ↓reduceIte]
        have hpos : 0 < #(blockFiber S j.1) :=
          card_pos.2 (nonempty_iff_ne_empty.2 hemp)
        have h1 : #(blockFiber S j.1) = 1 := le_antisymm (hall j) hpos
        rcases card_eq_one.1 h1 with ⟨y₀, hy₀⟩
        have : avail j = {y₀} := by ext y; simp [avail, hy₀, eq_comm]
        rw [this, card_singleton]
    simp_rw [hcardJ]
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    rcases hall with ⟨j₀, hj₀⟩
    refine prod_eq_zero (mem_univ j₀) ?_
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y _ hsub
    have := card_le_card hsub
    rw [card_singleton] at this
    omega

private lemma card_heavyBlockFinset {M b h : ℕ} (hh : 2 ≤ h) :
    #(heavyBlockFinset M b h) = M * b.choose h * b ^ (M - 1) := by
  rw [heavyBlockFinset, card_image_of_injective _ (evalHeavyCode_injective hh),
    card_univ, Fintype.card_sigma]
  have hCcard : Fintype.card {C : Finset (Fin b) // #C = h} = b.choose h := by
    have hC := card_subsets_containing (b := b) (h := h) (∅ : Finset (Fin b))
    simp only [card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero, empty_subset,
      filter_true, card_univ] at hC
    exact hC
  have hfiber : ∀ i : Fin M,
      Fintype.card ({C : Finset (Fin b) // #C = h} × ({j : Fin M // j ≠ i} → Fin b)) =
        b.choose h * b ^ (M - 1) := by
    intro i
    rw [Fintype.card_prod, hCcard, Fintype.card_fun, Fintype.card_fin, card_subtype_ne_fin i]
  simp_rw [hfiber]
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

private lemma card_filter_add_card_filter_not {β : Type*} (s : Finset β)
    (p : β → Prop) [DecidablePred p] :
    #(s.filter p) + #(s.filter (fun x => ¬ p x)) = #s := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [disjoint_left]
    intro x h1 h2
    exact (mem_filter.1 h2).2 (mem_filter.1 h1).2
  rw [← card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [mem_union, mem_filter]
  tauto

private lemma bernoulli_ineq {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, 1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : (1 + (k : ℝ) * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (k : ℝ) * x * x := by positivity
    linarith

private lemma mul_choose_pred {b h : ℕ} (hh : 1 ≤ h) (hb : 1 ≤ b) :
    b * (b - 1).choose (h - 1) = h * b.choose h := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  have h1 : (b' + 1) * b'.choose h' = (b' + 1).choose (h' + 1) * (h' + 1) :=
    Nat.add_one_mul_choose_eq b' h'
  linarith

private lemma two_le_M_of_pow_le_mul_choose {M b h : ℕ}
    (hh : 2 ≤ h) (hhb : h ≤ b) (hMb : b ^ h ≤ M * b.choose h) : 2 ≤ M := by
  have hpos : 0 < b.choose h := Nat.choose_pos hhb
  have hfact : 2 ≤ h.factorial := by
    obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    obtain ⟨h'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h' ≠ 0)
    have h1 : 1 ≤ (h'' + 1) * h''.factorial :=
      Nat.mul_pos (Nat.succ_pos h'') (Nat.factorial_pos h'')
    simp only [Nat.factorial_succ]
    nlinarith
  have hdesc : b.choose h * h.factorial ≤ b ^ h := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow b h
  have hmul : 2 * b.choose h ≤ M * b.choose h := by
    calc 2 * b.choose h ≤ h.factorial * b.choose h := Nat.mul_le_mul_right _ hfact
      _ = b.choose h * h.factorial := Nat.mul_comm _ _
      _ ≤ b ^ h := hdesc
      _ ≤ M * b.choose h := hMb
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Under `2 ≤ h ≤ b` and `b ^ h ≤ M * b.choose h`, the spread parameter
`M * b / (M + h - 1)` is strictly greater than `1`. -/
public theorem one_lt_heavyBlockSpread {M b h : ℕ}
    (hh : 2 ≤ h) (hhb : h ≤ b) (hMb : b ^ h ≤ M * b.choose h) :
    (1 : ℝ) < (M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ) := by
  have hM2 : 2 ≤ M := two_le_M_of_pow_le_mul_choose hh hhb hMb
  have hwPos : (0 : ℝ) < ((M + h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + h - 1)
  rw [one_lt_div hwPos]
  have hnat : M + h - 1 < M * b := by
    have : M * 2 ≤ M * b := Nat.mul_le_mul_left M (by omega)
    have : 2 * (h - 1) ≤ M * (b - 1) := Nat.mul_le_mul hM2 (by omega)
    have hmul : M * (b - 1) + M = M * b := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  exact_mod_cast hnat

/-- `heavyBlockFamily M b h` is nonzero whenever `1 ≤ M` and `2 ≤ h ≤ b`. -/
public theorem heavyBlockFamily_ne_zero {M b h : ℕ}
    (hM : 1 ≤ M) (hh : 2 ≤ h) (hhb : h ≤ b) :
    heavyBlockFamily M b h ≠ 0 := by
  intro h0
  have hcard : #(heavyBlockFinset M b h) = 0 := by
    simpa [heavyBlockFamily] using congrArg Multiset.card h0
  rw [card_heavyBlockFinset hh] at hcard
  have hpos : 0 < M * b.choose h * b ^ (M - 1) := by
    have := Nat.choose_pos hhb
    have : 0 < b := by omega
    positivity
  omega

/-- **Exact relative spread of `heavyBlockFamily M b h`:**
whenever `2 ≤ h ≤ b` and `b ^ h ≤ M * b.choose h`, the multiset `heavyBlockFamily M b h` is
relatively `κ`-spread (`SetFamily.IsRelSpread`) with `κ = M * b / (M + h - 1) > 1`. -/
public theorem isRelSpread_heavyBlockFamily
    {M b h : ℕ} (hh : 2 ≤ h) (hhb : h ≤ b) (hMb : b ^ h ≤ M * b.choose h) :
    IsRelSpread (heavyBlockFamily M b h)
      ⟨(M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ), one_lt_heavyBlockSpread hh hhb hMb⟩ := by
  have hM2 : 2 ≤ M := two_le_M_of_pow_le_mul_choose hh hhb hMb
  have hM : 1 ≤ M := by omega
  have hbPos : 0 < b := by omega
  have hbPosR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hbPos
  have hMPosR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
  have hwPosR : (0 : ℝ) < ((M + h - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hκgt1 : (1 : ℝ) < (M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ) :=
    one_lt_heavyBlockSpread hh hhb hMb
  have hκPos : (0 : ℝ) < (M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ) := zero_lt_one.trans hκgt1
  have hFcard : #(heavyBlockFinset M b h) = M * b.choose h * b ^ (M - 1) :=
    card_heavyBlockFinset hh
  intro S
  let target := #((heavyBlockFinset M b h).filter (S ⊆ ·))
  have hcountEq : ∀ (d : DecidablePred (S ⊆ ·)),
      @Multiset.countP _ (S ⊆ ·) d (heavyBlockFamily M b h) = target := by
    intro d
    rw [heavyBlockFamily, Multiset.countP_eq_card_filter]
    dsimp only [target]
    rw [Finset.card, Finset.filter_val]
    congr 1
    exact @Multiset.filter_congr _ (S ⊆ ·) (S ⊆ ·) d (fun a => S.instDecidableLE a) _
      (fun _ _ => Iff.rfl)
  have hcardEq : (heavyBlockFamily M b h).card = #(heavyBlockFinset M b h) := rfl
  rw [hcountEq _, hcardEq]
  dsimp only [target]
  by_cases hSemp : S = ∅
  · subst hSemp
    simp
  have hSpos : 0 < #S := card_pos.2 (nonempty_iff_ne_empty.2 hSemp)
  have hfiltEq :
      #((heavyBlockFinset M b h).filter (S ⊆ ·)) =
        ∑ i : Fin M,
          (if #(blockFiber S i) ≤ h then (b - #(blockFiber S i)).choose (h - #(blockFiber S i))
            else 0) *
          (if ∀ j : {j : Fin M // j ≠ i}, #(blockFiber S j.1) ≤ 1 then
            b ^ #(univ.filter (fun j : {j : Fin M // j ≠ i} => blockFiber S j.1 = ∅))
          else 0) := by
    have hpre :
        #((heavyBlockFinset M b h).filter (S ⊆ ·)) =
          #(univ.filter (fun c : HeavyBlockCode M b h => S ⊆ evalHeavyCode c)) := by
      rw [heavyBlockFinset, filter_image,
        card_image_of_injOn (fun a _ b _ h => evalHeavyCode_injective hh h)]
    rw [hpre]
    have hsig :
        #(univ.filter (fun c : HeavyBlockCode M b h => S ⊆ evalHeavyCode c)) =
          ∑ i : Fin M,
            #(univ.filter (fun p : {C : Finset (Fin b) // #C = h} ×
                ({j : Fin M // j ≠ i} → Fin b) =>
              S ⊆ evalHeavyCode ⟨i, p⟩)) := by
      have hcardSum :
          #(univ.filter (fun c : HeavyBlockCode M b h => S ⊆ evalHeavyCode c)) =
            ∑ i : Fin M,
              #((univ.filter (fun c : HeavyBlockCode M b h => S ⊆ evalHeavyCode c)).filter
                (fun c => c.1 = i)) := by
        rw [← card_biUnion]
        · congr 1; ext c; simp
        · intro i₁ _ i₂ _ hi
          change Disjoint _ _
          rw [disjoint_left]
          intro c h1 h2
          exact hi ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
      rw [hcardSum]
      refine sum_congr rfl fun i _ => ?_
      refine card_bij (fun c hc =>
        ((mem_filter.1 hc).2 ▸ c.2 :
          {C : Finset (Fin b) // #C = h} × ({j : Fin M // j ≠ i} → Fin b))) ?_ ?_ ?_
      · intro c hc
        rcases c with ⟨i', p⟩
        have h1 : i' = i := (mem_filter.1 hc).2
        subst h1
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_filter.1 hc).1).2⟩
      · intro c₁ hc₁ c₂ hc₂ hEq
        rcases c₁ with ⟨i₁, p₁⟩
        rcases c₂ with ⟨i₂, p₂⟩
        have h1 : i₁ = i := (mem_filter.1 hc₁).2
        have h2 : i₂ = i := (mem_filter.1 hc₂).2
        subst h1; subst h2
        dsimp only at hEq
        rw [hEq]
      · intro p hp
        exact ⟨⟨i, p⟩, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩, rfl⟩, rfl⟩
    rw [hsig]
    refine sum_congr rfl fun i _ => ?_
    have hprod :
        univ.filter (fun p : {C : Finset (Fin b) // #C = h} ×
            ({j : Fin M // j ≠ i} → Fin b) => S ⊆ evalHeavyCode ⟨i, p⟩) =
          (univ.filter (fun C : {C : Finset (Fin b) // #C = h} => blockFiber S i ⊆ C.1)) ×ˢ
          (univ.filter (fun x : {j : Fin M // j ≠ i} → Fin b =>
            ∀ j, blockFiber S j.1 ⊆ {x j})) := by
      ext ⟨C, x⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, subset_evalHeavyCode_iff]
    rw [hprod, card_product, card_subsets_containing, card_assignments_covering]
  have hκLeB : (M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by
    rw [div_le_iff₀ hwPosR]
    have hMle : (M : ℝ) ≤ ((M + h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ M + h - 1)
    nlinarith
  have hinvBLe : (b : ℝ)⁻¹ ≤ ((M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ))⁻¹ :=
    inv_anti₀ hκPos hκLeB
  by_cases hge2 : ∃ i₀ : Fin M, 2 ≤ #(blockFiber S i₀)
  · rcases hge2 with ⟨i₀, hi₀⟩
    have hotherZero : ∀ i : Fin M, i ≠ i₀ →
        (if #(blockFiber S i) ≤ h then (b - #(blockFiber S i)).choose (h - #(blockFiber S i))
          else 0) *
        (if ∀ j : {j : Fin M // j ≠ i}, #(blockFiber S j.1) ≤ 1 then
          b ^ #(univ.filter (fun j : {j : Fin M // j ≠ i} => blockFiber S j.1 = ∅))
        else 0) = 0 := by
      intro i hi
      have hnot : ¬ ∀ j : {j : Fin M // j ≠ i}, #(blockFiber S j.1) ≤ 1 := by
        intro hall
        have : #(blockFiber S i₀) ≤ 1 := hall ⟨i₀, hi.symm⟩
        omega
      simp only [hnot, ↓reduceIte, mul_zero]
    rw [hfiltEq, sum_eq_single i₀ (fun i _ hi => hotherZero i hi) (by simp)]
    by_cases hvalid :
        #(blockFiber S i₀) ≤ h ∧ ∀ j : {j : Fin M // j ≠ i₀}, #(blockFiber S j.1) ≤ 1
    · rcases hvalid with ⟨haLe, hrestLe1⟩
      simp only [haLe, eq_true hrestLe1, ↓reduceIte]
      let a := #(blockFiber S i₀)
      let emptySet := univ.filter (fun j : {j : Fin M // j ≠ i₀} => blockFiber S j.1 = ∅)
      let hitSet := univ.filter (fun j : {j : Fin M // j ≠ i₀} => blockFiber S j.1 ≠ ∅)
      have hcardS : #S = a + #hitSet := by
        rw [← sum_card_blockFiber S, ← add_sum_erase _ _ (mem_univ i₀)]
        congr 1
        have hbijHit : ∑ j ∈ univ.erase i₀, #(blockFiber S j) =
            ∑ j : {j : Fin M // j ≠ i₀}, #(blockFiber S j.1) := by
          refine sum_bij (fun j hj => ⟨j, (mem_erase.1 hj).1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro j _; exact ⟨j.1, mem_erase.2 ⟨j.2, mem_univ _⟩, rfl⟩
          · intro _ _; rfl
        rw [hbijHit]
        have hval : ∀ j : {j : Fin M // j ≠ i₀},
            #(blockFiber S j.1) = if blockFiber S j.1 ≠ ∅ then 1 else 0 := by
          intro j
          by_cases hemp : blockFiber S j.1 = ∅
          · simp [hemp]
          · have hpos : 1 ≤ #(blockFiber S j.1) :=
              card_pos.2 (nonempty_iff_ne_empty.2 hemp)
            have h1 : #(blockFiber S j.1) = 1 := le_antisymm (hrestLe1 j) hpos
            simp [hemp, h1]
        simp_rw [hval, sum_boole, Nat.cast_id]
        rfl
      have hpartOther : #emptySet + #hitSet = M - 1 := by
        have h := card_filter_add_card_filter_not
          (univ : Finset {j : Fin M // j ≠ i₀}) (fun j => blockFiber S j.1 = ∅)
        rw [card_univ, card_subtype_ne_fin i₀] at h
        exact h
      have hchoosePow : (b - a).choose (h - a) ≤ b ^ (h - a) :=
        (Nat.choose_le_pow (b - a) (h - a)).trans (Nat.pow_le_pow_left (Nat.sub_le b a) (h - a))
      have hnat : (b - a).choose (h - a) * b ^ #emptySet * b ^ #S ≤
          M * b.choose h * b ^ (M - 1) := by
        calc (b - a).choose (h - a) * b ^ #emptySet * b ^ #S
            = ((b - a).choose (h - a) * b ^ a) * (b ^ #emptySet * b ^ #hitSet) := by
              rw [hcardS, pow_add]; ring
          _ = ((b - a).choose (h - a) * b ^ a) * b ^ (M - 1) := by
              rw [← pow_add, hpartOther]
          _ ≤ b ^ h * b ^ (M - 1) := by
              refine Nat.mul_le_mul_right _ ?_
              calc (b - a).choose (h - a) * b ^ a
                  ≤ b ^ (h - a) * b ^ a := Nat.mul_le_mul_right _ hchoosePow
                _ = b ^ h := by rw [← pow_add, Nat.sub_add_cancel haLe]
          _ ≤ (M * b.choose h) * b ^ (M - 1) := Nat.mul_le_mul_right _ hMb
      have hreal : (((b - a).choose (h - a) * b ^ #emptySet : ℕ) : ℝ) ≤
          (b : ℝ)⁻¹ ^ #S * (#(heavyBlockFinset M b h) : ℝ) := by
        rw [hFcard]
        have hcast : (((b - a).choose (h - a) * b ^ #emptySet : ℕ) : ℝ) * (b : ℝ) ^ #S ≤
            ((M * b.choose h * b ^ (M - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hbPosR #S)]
        exact hcast
      calc (((b - a).choose (h - a) * b ^ #emptySet : ℕ) : ℝ)
          ≤ (b : ℝ)⁻¹ ^ #S * (#(heavyBlockFinset M b h) : ℝ) := hreal
        _ ≤ ((M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ))⁻¹ ^ #S * (#(heavyBlockFinset M b h) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact pow_le_pow_left₀ (inv_nonneg.2 hbPosR.le) hinvBLe #S
    · have hzero :
          (if #(blockFiber S i₀) ≤ h then (b - #(blockFiber S i₀)).choose (h - #(blockFiber S i₀))
            else 0) *
          (if ∀ j : {j : Fin M // j ≠ i₀}, #(blockFiber S j.1) ≤ 1 then
            b ^ #(univ.filter (fun j : {j : Fin M // j ≠ i₀} => blockFiber S j.1 = ∅))
          else 0) = 0 := by
        by_cases h1 : #(blockFiber S i₀) ≤ h
        · have h2 : ¬ ∀ j : {j : Fin M // j ≠ i₀}, #(blockFiber S j.1) ≤ 1 :=
            fun h2 => hvalid ⟨h1, h2⟩
          simp only [h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      rw [hzero, Nat.cast_zero]
      positivity
  · push Not at hge2
    have hle1 : ∀ j : Fin M, #(blockFiber S j) ≤ 1 := fun j => Nat.lt_succ_iff.1 (hge2 j)
    let hitAll : Finset (Fin M) := univ.filter (fun j : Fin M => blockFiber S j ≠ ∅)
    let t := #hitAll
    have htEq : #S = t := by
      rw [← sum_card_blockFiber S]
      have hval : ∀ j : Fin M, #(blockFiber S j) = if blockFiber S j ≠ ∅ then 1 else 0 := by
        intro j
        by_cases hemp : blockFiber S j = ∅
        · simp [hemp]
        · have hpos : 1 ≤ #(blockFiber S j) := card_pos.2 (nonempty_iff_ne_empty.2 hemp)
          have h1 : #(blockFiber S j) = 1 := le_antisymm (hle1 j) hpos
          simp [hemp, h1]
      simp_rw [hval, sum_boole, Nat.cast_id]
      rfl
    have htLeM : t ≤ M := by
      calc t = #hitAll := rfl
        _ ≤ #(univ : Finset (Fin M)) := card_le_univ _
        _ = M := Fintype.card_fin M
    have hterm : ∀ i : Fin M,
        (if #(blockFiber S i) ≤ h then (b - #(blockFiber S i)).choose (h - #(blockFiber S i))
          else 0) *
        (if ∀ j : {j : Fin M // j ≠ i}, #(blockFiber S j.1) ≤ 1 then
          b ^ #(univ.filter (fun j : {j : Fin M // j ≠ i} => blockFiber S j.1 = ∅))
        else 0) =
        if i ∈ hitAll then (b - 1).choose (h - 1) * b ^ (M - t)
        else b.choose h * b ^ (M - 1 - t) := by
      intro i
      have hiLeH : #(blockFiber S i) ≤ h := (hle1 i).trans (by omega)
      have hallJ : ∀ j : {j : Fin M // j ≠ i}, #(blockFiber S j.1) ≤ 1 := fun j => hle1 j.1
      simp only [hiLeH, eq_true hallJ, ↓reduceIte]
      let emptyAll : Finset (Fin M) := univ.filter (fun j : Fin M => blockFiber S j = ∅)
      have hemptyAll : #emptyAll = M - t := by
        have h := card_filter_add_card_filter_not (univ : Finset (Fin M))
          (fun j => blockFiber S j = ∅)
        rw [card_univ, Fintype.card_fin] at h
        change #emptyAll + t = M at h
        omega
      have hemptySub :
          #(univ.filter (fun j : {j : Fin M // j ≠ i} => blockFiber S j.1 = ∅)) =
            #(emptyAll.erase i) := by
        refine card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          exact mem_erase.2 ⟨j.2, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro j hj
          rcases mem_erase.1 hj with ⟨hne, hjE⟩
          exact ⟨⟨j, hne⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hjE).2⟩, rfl⟩
      rw [hemptySub]
      by_cases hi : i ∈ hitAll
      · simp only [hi, ↓reduceIte]
        have hiNe : blockFiber S i ≠ ∅ := (mem_filter.1 hi).2
        have hiCard1 : #(blockFiber S i) = 1 :=
          le_antisymm (hle1 i) (card_pos.2 (nonempty_iff_ne_empty.2 hiNe))
        have hiNotEmpty : i ∉ emptyAll := by simp [emptyAll, hiNe]
        rw [hiCard1, erase_eq_of_notMem hiNotEmpty, hemptyAll]
      · simp only [hi, ↓reduceIte]
        have hiEmp : blockFiber S i = ∅ := by simpa [hitAll] using hi
        have hiCard0 : #(blockFiber S i) = 0 := by simp [hiEmp]
        have hiInEmpty : i ∈ emptyAll := by simp [emptyAll, hiEmp]
        rw [hiCard0, Nat.sub_zero, Nat.sub_zero, card_erase_of_mem hiInEmpty, hemptyAll]
        congr 2
        omega
    rw [hfiltEq, sum_congr rfl (fun i _ => hterm i), sum_ite, sum_const, sum_const,
      smul_eq_mul, smul_eq_mul]
    have hhitCard : #(univ.filter (fun i : Fin M => i ∈ hitAll)) = t := by simp [t]
    have hnotHitCard : #(univ.filter (fun i : Fin M => i ∉ hitAll)) = M - t := by
      have h := card_filter_add_card_filter_not (univ : Finset (Fin M)) (fun i => i ∈ hitAll)
      rw [hhitCard, card_univ, Fintype.card_fin] at h
      omega
    rw [hhitCard, hnotHitCard]
    have hlhsMul :
        ((t * ((b - 1).choose (h - 1) * b ^ (M - t)) +
            (M - t) * (b.choose h * b ^ (M - 1 - t)) : ℕ) : ℝ) * (b : ℝ) ^ t =
        ((t * h + (M - t) : ℕ) : ℝ) * (b.choose h : ℝ) * (b : ℝ) ^ (M - 1) := by
      have hnatId :
          (t * ((b - 1).choose (h - 1) * b ^ (M - t)) +
            (M - t) * (b.choose h * b ^ (M - 1 - t))) * b ^ t =
          (t * h + (M - t)) * b.choose h * b ^ (M - 1) := by
        have h1 : t * ((b - 1).choose (h - 1) * b ^ (M - t)) * b ^ t =
            t * h * b.choose h * b ^ (M - 1) := by
          have hpow : b ^ (M - t) * b ^ t = b * b ^ (M - 1) := by
            rw [← pow_add, Nat.sub_add_cancel htLeM, ← pow_succ', Nat.sub_add_cancel hM]
          calc t * ((b - 1).choose (h - 1) * b ^ (M - t)) * b ^ t
              = t * ((b - 1).choose (h - 1) * (b ^ (M - t) * b ^ t)) := by ring
            _ = t * ((b - 1).choose (h - 1) * (b * b ^ (M - 1))) := by rw [hpow]
            _ = t * ((b * (b - 1).choose (h - 1)) * b ^ (M - 1)) := by ring
            _ = t * ((h * b.choose h) * b ^ (M - 1)) := by rw [mul_choose_pred (by omega) hbPos]
            _ = t * h * b.choose h * b ^ (M - 1) := by ring
        have h2 : (M - t) * (b.choose h * b ^ (M - 1 - t)) * b ^ t =
            (M - t) * b.choose h * b ^ (M - 1) := by
          by_cases htM : t = M
          · simp [htM]
          · have hlt : t ≤ M - 1 := by omega
            calc (M - t) * (b.choose h * b ^ (M - 1 - t)) * b ^ t
                = (M - t) * b.choose h * (b ^ (M - 1 - t) * b ^ t) := by ring
              _ = (M - t) * b.choose h * b ^ (M - 1) := by
                  rw [← pow_add, Nat.sub_add_cancel hlt]
        rw [add_mul, h1, h2]
        ring
      exact_mod_cast hnatId
    have hbern : ((t * h + (M - t) : ℕ) : ℝ) / (M : ℝ) ≤
        (((M + h - 1 : ℕ) : ℝ) / (M : ℝ)) ^ t := by
      have hnum : ((t * h + (M - t) : ℕ) : ℝ) = (M : ℝ) + (t : ℝ) * ((h - 1 : ℕ) : ℝ) := by
        have : t * h + (M - t) = M + t * (h - 1) := by
          have : t * h = t * (h - 1) + t := by
            calc t * h = t * ((h - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
              _ = t * (h - 1) + t := by ring
          omega
        exact_mod_cast this
      have hbase : ((M + h - 1 : ℕ) : ℝ) / (M : ℝ) = 1 + ((h - 1 : ℕ) : ℝ) / (M : ℝ) := by
        have hsum : ((M + h - 1 : ℕ) : ℝ) = (M : ℝ) + ((h - 1 : ℕ) : ℝ) := by
          have : M + h - 1 = M + (h - 1) := by omega
          exact_mod_cast this
        rw [hsum, add_div, div_self hMPosR.ne']
      rw [hnum, hbase, add_div, div_self hMPosR.ne', mul_div_assoc]
      exact bernoulli_ineq (by positivity) t
    have hinvEq : ((M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ))⁻¹ =
        (((M + h - 1 : ℕ) : ℝ) / (M : ℝ)) / (b : ℝ) := by
      field_simp [hMPosR.ne', hbPosR.ne', hwPosR.ne']
    rw [htEq, hFcard, hinvEq, div_pow, div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos hbPosR t), hlhsMul]
    have hcastF : ((M * b.choose h * b ^ (M - 1) : ℕ) : ℝ) =
        (M : ℝ) * (b.choose h : ℝ) * (b : ℝ) ^ (M - 1) := by push_cast; ring
    rw [hcastF]
    have hbernMul : ((t * h + (M - t) : ℕ) : ℝ) ≤
        (((M + h - 1 : ℕ) : ℝ) / (M : ℝ)) ^ t * (M : ℝ) :=
      (div_le_iff₀ hMPosR).1 hbern
    have hfacNonneg : (0 : ℝ) ≤ (b.choose h : ℝ) * (b : ℝ) ^ (M - 1) := by positivity
    calc ((t * h + (M - t) : ℕ) : ℝ) * (b.choose h : ℝ) * (b : ℝ) ^ (M - 1)
        = ((t * h + (M - t) : ℕ) : ℝ) * ((b.choose h : ℝ) * (b : ℝ) ^ (M - 1)) := by ring
      _ ≤ ((((M + h - 1 : ℕ) : ℝ) / (M : ℝ)) ^ t * (M : ℝ)) *
            ((b.choose h : ℝ) * (b : ℝ) ^ (M - 1)) :=
          mul_le_mul_of_nonneg_right hbernMul hfacNonneg
      _ = (((M + h - 1 : ℕ) : ℝ) / (M : ℝ)) ^ t *
            ((M : ℝ) * (b.choose h : ℝ) * (b : ℝ) ^ (M - 1)) := by ring

end Construction

section Consequences

/-- Transporting a multiset family along an equivalence preserves `IsRelSpread`. -/
private lemma isRelSpread_map_equiv {α β : Type*} (e : α ≃ β)
    {F : Multiset (Finset α)} {κ : Set.Ioi (1 : ℝ)} (hF : IsRelSpread F κ) :
    IsRelSpread (F.map (Finset.map e.toEmbedding)) κ := by
  open scoped Classical in
  intro S
  let S' : Finset α := S.map e.symm.toEmbedding
  have hcard : #S' = #S := card_map _
  have hcount :
      (F.map (Finset.map e.toEmbedding)).countP (S ⊆ ·) = F.countP (S' ⊆ ·) := by
    rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
    congr 1
    refine Multiset.filter_congr fun A _ => ?_
    constructor
    · intro h x hx
      rcases mem_map.1 hx with ⟨y, hyS, rfl⟩
      rcases mem_map.1 (h hyS) with ⟨z, hzA, hzy⟩
      have : e.symm y = z := by
        apply e.injective
        simpa using hzy.symm
      exact this ▸ hzA
    · intro h y hyS
      have hx : e.symm y ∈ A := h (mem_map.2 ⟨y, hyS, rfl⟩)
      exact mem_map.2 ⟨e.symm y, hx, by simp⟩
  have hcount' :
      ((F.map (Finset.map e.toEmbedding)).countP (S ⊆ ·) : ℝ) = (F.countP (S' ⊆ ·) : ℝ) := by
    exact_mod_cast hcount
  rw [hcount', Multiset.card_map, ← hcard]
  exact hF S'

/-- **Additive spread lower bound for families without `r` pairwise disjoint sets.**
For every `r ≥ 2`, `h ≥ 2`, and `M` with `(r + h - 2) ^ h ≤ M * (r + h - 2).choose h`, there
exists a nonzero `(M + h - 1)`-uniform multiset of nonempty subsets of `Fin (M * (r + h - 2))`
that is relatively `κ`-spread with `κ = M * (r + h - 2) / (M + h - 1)` and has no `r` pairwise
disjoint members. -/
public theorem exists_uniform_noPairwiseDisjoint_isRelSpread
    {r h M : ℕ} (hr : 2 ≤ r) (hh : 2 ≤ h)
    (hM : (r + h - 2) ^ h ≤ M * (r + h - 2).choose h) :
    ∃ (n : ℕ) (F : Multiset (Finset (Fin n))) (κ : Set.Ioi (1 : ℝ)),
      F ≠ 0 ∧
      (∀ A ∈ F, #A = M + h - 1) ∧
      (∀ A ∈ F, A.Nonempty) ∧
      IsRelSpread F κ ∧
      (κ : ℝ) = (M * (r + h - 2) : ℝ) / ((M + h - 1 : ℕ) : ℝ) ∧
      ¬ ∃ G : Finset (Finset (Fin n)), #G = r ∧ (∀ A ∈ G, A ∈ F) ∧
          (G : Set (Finset (Fin n))).PairwiseDisjoint id := by
  let b := r + h - 2
  have hhb : h ≤ b := by omega
  have hM2 : 2 ≤ M := two_le_M_of_pow_le_mul_choose hh hhb hM
  have hM1 : 1 ≤ M := by omega
  let e : Fin M × Fin b ≃ Fin (M * b) := finProdFinEquiv
  let F₀ := heavyBlockFamily M b h
  let F := F₀.map (Finset.map e.toEmbedding)
  let κ : Set.Ioi (1 : ℝ) :=
    ⟨(M * b : ℝ) / ((M + h - 1 : ℕ) : ℝ), one_lt_heavyBlockSpread hh hhb hM⟩
  refine ⟨M * b, F, κ, ?_, ?_, ?_, isRelSpread_map_equiv e (isRelSpread_heavyBlockFamily hh hhb hM),
    ?_, ?_⟩
  · simp only [F, ne_eq, Multiset.map_eq_zero]
    exact heavyBlockFamily_ne_zero hM1 hh hhb
  · intro A hA
    rcases Multiset.mem_map.1 hA with ⟨A₀, hA₀, rfl⟩
    rw [card_map]
    exact card_eq_of_mem_heavyBlockFamily hM1 hA₀
  · intro A hA
    rcases Multiset.mem_map.1 hA with ⟨A₀, hA₀, rfl⟩
    exact (nonempty_of_mem_heavyBlockFamily hM1 hh hA₀).map
  · change (M * (b : ℝ)) / ((M + h - 1 : ℕ) : ℝ) = _
    have hbCast : (b : ℝ) = (r : ℝ) + (h : ℝ) - 2 := by
      dsimp [b]
      rw [Nat.cast_sub (by omega : 2 ≤ r + h), Nat.cast_add, Nat.cast_ofNat]
    rw [hbCast]
  · rintro ⟨G, hGcard, hGmem, hGdisj⟩
    apply not_exists_pairwiseDisjoint_heavyBlockFamily (M := M) hr hh
    let G₀ : Finset (Finset (Fin M × Fin b)) := G.image (Finset.map e.symm.toEmbedding)
    have hinj : Function.Injective (Finset.map e.symm.toEmbedding) := by
      intro S₁ S₂ hEq
      ext y
      have := congrArg (fun S => e.symm y ∈ S) hEq
      simpa using this
    refine ⟨G₀, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ hinj, hGcard]
    · intro A₀ hA₀
      rcases mem_image.1 hA₀ with ⟨A, hAG, rfl⟩
      rcases Multiset.mem_map.1 (hGmem A hAG) with ⟨B₀, hB₀, rfl⟩
      have hback : (B₀.map e.toEmbedding).map e.symm.toEmbedding = B₀ := by
        ext p; simp
      rwa [hback]
    · intro A₁ hA₁ A₂ hA₂ hne
      rcases mem_image.1 (mem_coe.1 hA₁) with ⟨B₁, hB₁, rfl⟩
      rcases mem_image.1 (mem_coe.1 hA₂) with ⟨B₂, hB₂, rfl⟩
      have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
      rw [Function.onFun, disjoint_left]
      intro p hp₁ hp₂
      rcases mem_map.1 hp₁ with ⟨y₁, hy₁, hp₁eq⟩
      rcases mem_map.1 hp₂ with ⟨y₂, hy₂, hp₂eq⟩
      have hyEq : y₁ = y₂ := e.symm.injective (hp₁eq.trans hp₂eq.symm)
      exact disjoint_left.1 (hGdisj hB₁ hB₂ hBne) hy₁ (hyEq ▸ hy₂)

/-- **Unbounded relative spread for intersecting uniform families:**
for every real threshold `C`, there exists a nonzero uniform multiset of nonempty finite sets
that is pairwise intersecting (no two disjoint members) and relatively `κ`-spread with `κ > C`.

This proves that the dependence on the set-size bound `ℓ` in
`SetFamily.exists_pairwiseDisjoint_of_isRelSpread` cannot be dropped even for `r = 2`. -/
public theorem exists_intersecting_uniform_isRelSpread_gt (C : ℝ) :
    ∃ (n w : ℕ) (F : Multiset (Finset (Fin n))) (κ : Set.Ioi (1 : ℝ)),
      F ≠ 0 ∧
      (∀ A ∈ F, #A = w) ∧
      (∀ A ∈ F, A.Nonempty) ∧
      (∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B) ∧
      IsRelSpread F κ ∧
      C < (κ : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let s : ℕ := max k 2 + 1
  have hs3 : 3 ≤ s := by omega
  have hr2 : 2 ≤ (2 : ℕ) := le_rfl
  have hh2 : 2 ≤ s := by omega
  have hbEq : 2 + s - 2 = s := by omega
  obtain ⟨n, F, κ, hFne, hunif, hne, hsp, hκEq, hnodisj⟩ :=
    exists_uniform_noPairwiseDisjoint_isRelSpread (r := 2) (h := s) (M := s ^ s)
      hr2 hh2 (by simp [hbEq])
  refine ⟨n, s ^ s + s - 1, F, κ, hFne, hunif, hne, ?_, hsp, ?_⟩
  · intro A hA B hB hdisj
    have hAB : A ≠ B := by
      intro heq
      subst heq
      obtain ⟨x, hx⟩ := hne A hA
      exact disjoint_left.1 hdisj hx hx
    apply hnodisj
    refine ⟨{A, B}, card_pair hAB, ?_, ?_⟩
    · intro X hX
      rcases mem_insert.1 hX with rfl | hX
      · exact hA
      · exact (mem_singleton.1 hX) ▸ hB
    · intro X hX Y hY hXY
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hX hY
      rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact (hXY rfl).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (hXY rfl).elim
  · rw [hκEq]
    have h2s : (2 : ℝ) + (s : ℝ) - 2 = (s : ℝ) := by ring
    rw [Nat.cast_ofNat, h2s]
    have hpow : (s : ℕ) ^ s ≥ s * s := by
      calc (s : ℕ) ^ s ≥ s ^ 3 := Nat.pow_le_pow_right (by omega) hs3
        _ = s * s * s := by ring
        _ ≥ s * s * 1 := Nat.mul_le_mul_left _ (by omega)
        _ = s * s := mul_one _
    have hnat : (s - 1) * (s ^ s + s - 1) < s ^ s * s := by
      have h1 : (s - 1) * (s ^ s + s - 1) + s ^ s = s * s ^ s + (s - 1) * (s - 1) := by
        have : s ^ s + s - 1 = s ^ s + (s - 1) := by omega
        rw [this, mul_add]
        have : (s - 1) * s ^ s + s ^ s = s * s ^ s := by
          calc (s - 1) * s ^ s + s ^ s = ((s - 1) + 1) * s ^ s := by ring
            _ = s * s ^ s := by rw [Nat.sub_add_cancel (by omega)]
        omega
      have h2 : (s - 1) * (s - 1) < s ^ s := by
        have hsub : (s - 1) + 1 = s := Nat.sub_add_cancel (by omega)
        have : (s - 1) * (s - 1) < s * s := by nlinarith
        omega
      have h3 : s ^ s * s = s * s ^ s := Nat.mul_comm _ _
      omega
    have hdenPos : (0 : ℝ) < ((s ^ s + s - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < s ^ s + s - 1)
    have hgt : ((s - 1 : ℕ) : ℝ) < ((s ^ s : ℕ) * (s : ℝ)) / ((s ^ s + s - 1 : ℕ) : ℝ) := by
      rw [lt_div_iff₀ hdenPos]
      have hcast : ((s - 1 : ℕ) : ℝ) * ((s ^ s + s - 1 : ℕ) : ℝ) < ((s ^ s : ℕ) : ℝ) * (s : ℝ) := by
        exact_mod_cast hnat
      exact hcast
    have hkLe : (k : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ s - 1)
    linarith

end Consequences

end SetFamily
