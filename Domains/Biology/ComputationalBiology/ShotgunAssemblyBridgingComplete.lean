/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
public import Domains.Biology.ComputationalBiology.UniqueLmerAbundance

/-!
# The bridging form of Ukkonen's condition

This file proves the bridging form of Ukkonen's condition (Bresler–Bresler–Tse 2013, Theorem 1)
for both interleaved repeat pairs (`exists_confusable_of_unbridged_interleaved`) and triple
repeats (`exists_confusable_of_unbridged_tripleRepeat`). When no read bridges any copy of the
repeats, exchanging the segments between the repeats yields a distinct sequence of the same
length carrying the exact same observed reads at shifted starting positions.

## References

* G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
  sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
  "Ukkonen's condition", Theorem 1 with Figures 4 and 5.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ShotgunAssemblyBridgingWanted

open Cslib.Algorithms.Lean.StringMatching
open Cslib.Bioinformatics.Indexing.MaximalRepeats
open Domains.Biology.ComputationalBiology.ShotgunAssemblyUkkonen
open Domains.Biology.ComputationalBiology.UniqueLmerAbundance (lmer)

section Helpers

private theorem exists_split {α : Type*} {s X : List α} {p : ℕ} (h : MatchAt X s p) :
    ∃ u v, s = u ++ (X ++ v) ∧ u.length = p ∧ v = s.drop (p + X.length) := by
  obtain ⟨hle, t, ht⟩ := h
  refine ⟨s.take p, t, ?_, ?_, ?_⟩
  · rw [ht, List.take_append_drop]
  · rw [List.length_take]; omega
  · rw [← List.drop_drop, ← ht, List.drop_left]

private theorem matchAt_drop {α : Type*} {s X : List α} {k r : ℕ} (h : MatchAt X s (k + r)) :
    MatchAt X (s.drop k) r := by
  obtain ⟨hle, hpre⟩ := h
  have hd : (s.drop k).drop r = s.drop (k + r) := by simp [List.drop_drop]
  exact ⟨by rw [List.length_drop]; omega, by rw [hd]; exact hpre⟩

private theorem head?_append_append {α : Type*} {B : List α} (hB : B ≠ []) (y u v : List α) :
    (y ++ B ++ u).head? = (y ++ B ++ v).head? := by
  cases y with
  | nil =>
      cases B with
      | nil => exact absurd rfl hB
      | cons b bs => simp
  | cons a as => simp

/-- If `w` occurs as a contiguous factor at offset `u.length` in `u ++ w ++ v` and at offset
`u'.length` in `u' ++ w ++ v'`, then any `L`-mer contained inside `w` has the same letters at
the corresponding shifted offset. -/
private theorem lmer_eq_of_factor {α : Type*} (u u' w v v' : List α) {L t : ℕ}
    (hlo : u.length ≤ t) (hhi : t + L ≤ u.length + w.length) :
    lmer L (u' ++ w ++ v') (t - u.length + u'.length) = lmer L (u ++ w ++ v) t := by
  unfold lmer
  have hd1 : (u ++ w ++ v).drop t = w.drop (t - u.length) ++ v := by
    rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le hlo, List.nil_append,
      List.drop_append_of_le_length (by omega)]
  have hd2 : (u' ++ w ++ v').drop (t - u.length + u'.length) = w.drop (t - u.length) ++ v' := by
    rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show t - u.length + u'.length - u'.length = t - u.length by omega,
      List.drop_append_of_le_length (by omega)]
  rw [hd1, hd2, List.take_append_of_le_length (by rw [List.length_drop]; omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- If `s` and `s'` share a common prefix `w`, any `L`-mer contained in `w` agrees in `s` and
`s'`. -/
private theorem lmer_eq_of_prefix {α : Type*} (w v v' : List α) {L t : ℕ}
    (hhi : t + L ≤ w.length) :
    lmer L (w ++ v') t = lmer L (w ++ v) t := by
  simpa using lmer_eq_of_factor [] [] w v v' (Nat.zero_le t) (by simpa using hhi)

/-- If `s` and `s'` share a common suffix `w` starting at equal-length prefixes `u` and `u'`, any
`L`-mer starting at or after `u.length` agrees in `s` and `s'`. -/
private theorem lmer_eq_of_suffix {α : Type*} (u u' w : List α) {L t : ℕ}
    (hlen : u'.length = u.length) (hlo : u.length ≤ t) :
    lmer L (u' ++ w) t = lmer L (u ++ w) t := by
  unfold lmer
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
    List.drop_append, List.drop_eq_nil_of_le hlo, List.nil_append, hlen]

end Helpers

/-- **Unbridged interleaved repeats leave the observed reads unchanged (Theorem 1).** Let the
sequence `s` carry an interleaved pair of maximal repeats `A` at the positions `t₁, t₃` and `B`
at the positions `t₂, t₄`, with both factors nonempty and the four copies pairwise disjoint and
inside `s`; let the reads have length `L` with `2 ≤ L`, start at the positions listed in `T`,
and each have its `L` letters inside `s`; and let none of the four copies be bridged by those
reads. Then some sequence `s'` differs from `s`, has the same length, and carries the same
reads: there are as many starting positions in `s'` as there are in `T`, each with its `L`
letters inside `s'`, at which the reads are exactly those observed in `s`, in the same order.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1, for a pair of interleaved repeats whose copies are all
unbridged. -/
public theorem exists_confusable_of_unbridged_interleaved {α : Type*} {s A B : List α}
    {L t₁ t₂ t₃ t₄ : ℕ} (T : List ℕ) (_hL : 2 ≤ L) (hT : ∀ t ∈ T, t + L ≤ s.length)
    (_hA : A ≠ []) (hB : B ≠ []) (h : IsInterleavedRepeatPair s A B t₁ t₂ t₃ t₄)
    (hb₁ : ¬ IsBridged L T t₁ A.length) (hb₃ : ¬ IsBridged L T t₃ A.length)
    (hb₂ : ¬ IsBridged L T t₂ B.length) (hb₄ : ¬ IsBridged L T t₄ B.length) :
    ∃ s' : List α, s' ≠ s ∧ s'.length = s.length ∧
      ∃ T' : List ℕ, T'.length = T.length ∧ (∀ t' ∈ T', t' + L ≤ s'.length) ∧
        T'.map (fun t => lmer L s' t) = T.map (fun t => lmer L s t) := by
  obtain ⟨⟨-, hA₁, hA₃, -, hrA⟩, ⟨-, hB₂, hB₄, -, -⟩, o₁, o₂, o₃, o₄⟩ := h
  obtain ⟨c₀, s₁, e₀, hc₀, hs₁⟩ := exists_split hA₁
  have hB₂' : MatchAt B s₁ (t₂ - (t₁ + A.length)) := by
    rw [hs₁]
    refine matchAt_drop ?_
    rwa [show t₁ + A.length + (t₂ - (t₁ + A.length)) = t₂ by omega]
  obtain ⟨x, s₂, e₁, hx, hs₂⟩ := exists_split hB₂'
  have hs₂' : s₂ = s.drop (t₂ + B.length) := by
    rw [hs₂, hs₁, List.drop_drop]
    congr 1; omega
  have hA₃' : MatchAt A s₂ (t₃ - (t₂ + B.length)) := by
    rw [hs₂']
    refine matchAt_drop ?_
    rwa [show t₂ + B.length + (t₃ - (t₂ + B.length)) = t₃ by omega]
  obtain ⟨c₁, s₃, e₂, hc₁, hs₃⟩ := exists_split hA₃'
  have hs₃' : s₃ = s.drop (t₃ + A.length) := by
    rw [hs₃, hs₂', List.drop_drop]
    congr 1; omega
  have hB₄' : MatchAt B s₃ (t₄ - (t₃ + A.length)) := by
    rw [hs₃']
    refine matchAt_drop ?_
    rwa [show t₃ + A.length + (t₄ - (t₃ + A.length)) = t₄ by omega]
  obtain ⟨z, c₂, e₃, hz, -⟩ := exists_split hB₄'
  have hdec : s = c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z ++ B ++ c₂ := by
    rw [e₀, e₁, e₂, e₃]; simp [List.append_assoc]
  let s' : List α := c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂
  have hs'_len : s'.length = s.length := by
    rw [hdec]; simp only [s', List.length_append]; omega
  have hs'_ne : s' ≠ s := by
    intro heq
    have hlen : (c₀ ++ A).length = t₁ + A.length := by rw [List.length_append, hc₀]
    have hs : s.drop (t₁ + A.length) = x ++ B ++ (c₁ ++ A ++ z ++ B ++ c₂) := by
      rw [hdec, ← hlen]; simp [List.append_assoc]
    have hs' : s'.drop (t₁ + A.length) = z ++ B ++ (c₁ ++ A ++ x ++ B ++ c₂) := by
      dsimp only [s']; rw [← hlen]; simp [List.append_assoc]
    have hs₃'' : s.drop (t₃ + A.length) = z ++ B ++ c₂ := by
      rw [← hs₃', e₃]; simp [List.append_assoc]
    have h₁ : rightChar s A t₁ = (x ++ B ++ (c₁ ++ A ++ z ++ B ++ c₂)).head? := by
      rw [rightChar, ← List.head?_drop, hs]
    have h₃ : rightChar s A t₃ = (z ++ B ++ c₂).head? := by
      rw [rightChar, ← List.head?_drop, hs₃'']
    rw [heq] at hs'
    rw [h₁, h₃] at hrA
    exact hrA (by rw [hs.symm.trans hs']; exact head?_append_append hB z _ _)
  -- Define the position-shifting map on the 5 unbridged regions:
  let e₁_pos := t₁ + A.length
  let e₂_pos := t₂ + B.length
  let e₃_pos := t₃ + A.length
  let e₄_pos := t₄ + B.length
  let t₂' := (c₀ ++ A ++ z).length
  let t₃' := (c₀ ++ A ++ z ++ B ++ c₁).length
  let mapPos : ℕ → ℕ := fun t =>
    if t + L ≤ e₁_pos then t
    else if t + L ≤ e₂_pos then t - t₁ + t₃'
    else if t + L ≤ e₃_pos then t - t₂ + t₂'
    else if t + L ≤ e₄_pos then t - t₃ + t₁
    else t
  refine ⟨s', hs'_ne, hs'_len, T.map mapPos, List.length_map mapPos, ?_, ?_⟩
  · intro t' ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    have htle : t + L ≤ s.length := hT t ht
    have hlen_s : s.length =
        c₀.length + A.length + x.length + B.length + c₁.length + A.length + z.length +
          B.length + c₂.length := by
      rw [hdec]; simp [List.length_append]; omega
    simp only [mapPos]
    split_ifs with h1 h2 h3 h4
    · omega
    · have hge : t₁ ≤ t := by
        by_contra hlt; exact hb₁ ⟨t, ht, by omega, by omega⟩
      simp only [t₃', List.length_append] at *
      omega
    · have hge : t₂ ≤ t := by
        by_contra hlt; exact hb₂ ⟨t, ht, by omega, by omega⟩
      simp only [t₂', List.length_append] at *
      omega
    · have hge : t₃ ≤ t := by
        by_contra hlt; exact hb₃ ⟨t, ht, by omega, by omega⟩
      omega
    · omega
  · rw [List.map_map]
    refine List.map_congr_left fun t ht => ?_
    change lmer L s' (mapPos t) = lmer L s t
    simp only [mapPos]
    split_ifs with h1 h2 h3 h4
    · -- Case 1: inside common prefix `c₀ ++ A`
      have hfac1 : s = (c₀ ++ A) ++ (x ++ B ++ c₁ ++ A ++ z ++ B ++ c₂) := by
        rw [hdec]; simp [List.append_assoc]
      have hfac2 : s' = (c₀ ++ A) ++ (z ++ B ++ c₁ ++ A ++ x ++ B ++ c₂) := by
        dsimp only [s']; simp [List.append_assoc]
      rw [hfac1, hfac2]
      exact lmer_eq_of_prefix (c₀ ++ A) _ _ (by simp [List.length_append, hc₀]; omega)
    · -- Case 2: inside `A ++ x ++ B` (at `t₁` in `s`, at `t₃'` in `s'`)
      have hge : t₁ ≤ t := by
        by_contra hlt; exact hb₁ ⟨t, ht, by omega, by omega⟩
      have hfac1 : s = c₀ ++ (A ++ x ++ B) ++ (c₁ ++ A ++ z ++ B ++ c₂) := by
        rw [hdec]; simp [List.append_assoc]
      have hfac2 : s' = (c₀ ++ A ++ z ++ B ++ c₁) ++ (A ++ x ++ B) ++ c₂ := by
        dsimp only [s']; simp [List.append_assoc]
      rw [hfac1, hfac2, ← hc₀]
      exact lmer_eq_of_factor c₀ (c₀ ++ A ++ z ++ B ++ c₁) (A ++ x ++ B) _ _
        (by omega) (by simp [List.length_append, hc₀, hx]; omega)
    · -- Case 3: inside `B ++ c₁ ++ A` (at `t₂` in `s`, at `t₂'` in `s'`)
      have hge : t₂ ≤ t := by
        by_contra hlt; exact hb₂ ⟨t, ht, by omega, by omega⟩
      have hfac1 : s = (c₀ ++ A ++ x) ++ (B ++ c₁ ++ A) ++ (z ++ B ++ c₂) := by
        rw [hdec]; simp [List.append_assoc]
      have hfac2 : s' = (c₀ ++ A ++ z) ++ (B ++ c₁ ++ A) ++ (x ++ B ++ c₂) := by
        dsimp only [s']; simp [List.append_assoc]
      have hpre_len : (c₀ ++ A ++ x).length = t₂ := by
        simp [List.length_append, hc₀, hx]; omega
      rw [hfac1, hfac2, ← hpre_len]
      exact lmer_eq_of_factor (c₀ ++ A ++ x) (c₀ ++ A ++ z) (B ++ c₁ ++ A) _ _
        (by omega) (by simp [List.length_append, hc₀, hx, hc₁]; omega)
    · -- Case 4: inside `A ++ z ++ B` (at `t₃` in `s`, at `t₁` in `s'`)
      have hge : t₃ ≤ t := by
        by_contra hlt; exact hb₃ ⟨t, ht, by omega, by omega⟩
      have hfac1 : s = (c₀ ++ A ++ x ++ B ++ c₁) ++ (A ++ z ++ B) ++ c₂ := by
        rw [hdec]; simp [List.append_assoc]
      have hfac2 : s' = c₀ ++ (A ++ z ++ B) ++ (c₁ ++ A ++ x ++ B ++ c₂) := by
        dsimp only [s']; simp [List.append_assoc]
      have hpre_len : (c₀ ++ A ++ x ++ B ++ c₁).length = t₃ := by
        simp [List.length_append, hc₀, hx, hc₁]; omega
      rw [hfac1, hfac2, ← hpre_len, ← hc₀]
      exact lmer_eq_of_factor (c₀ ++ A ++ x ++ B ++ c₁) c₀ (A ++ z ++ B) _ _
        (by omega) (by simp [List.length_append, hc₀, hx, hc₁, hz]; omega)
    · -- Case 5: inside common suffix `B ++ c₂` (at `t₄` in both `s` and `s'`)
      have hge : t₄ ≤ t := by
        by_contra hlt; exact hb₄ ⟨t, ht, by omega, by omega⟩
      have hfac1 : s = (c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z) ++ (B ++ c₂) := by
        rw [hdec]; simp [List.append_assoc]
      have hfac2 : s' = (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x) ++ (B ++ c₂) := by
        dsimp only [s']; simp [List.append_assoc]
      have hlen_eq : (c₀ ++ A ++ z ++ B ++ c₁ ++ A ++ x).length =
          (c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z).length := by
        simp [List.length_append]; omega
      have hpre_len : (c₀ ++ A ++ x ++ B ++ c₁ ++ A ++ z).length = t₄ := by
        simp [List.length_append, hc₀, hx, hc₁, hz]; omega
      rw [hfac1, hfac2]
      exact lmer_eq_of_suffix _ _ (B ++ c₂) hlen_eq (by omega)

/-- **An unbridged triple repeat leaves the observed reads unchanged (Theorem 1).** Let the
sequence `s` carry a triple repeat `A` at the positions `t₁, t₂, t₃`, with `A` nonempty, the
three copies pairwise disjoint and inside `s`, and the letters following the first two copies
different; let the reads have length `L` with `2 ≤ L`, start at the positions listed in `T`, and
each have its `L` letters inside `s`; and let none of the three copies be bridged by those
reads. Then some sequence `s'` differs from `s`, has the same length, and carries the same
reads: there are as many starting positions in `s'` as there are in `T`, each with its `L`
letters inside `s'`, at which the reads are exactly those observed in `s`, in the same order.

Source: G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun
sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection
"Ukkonen's condition", Theorem 1, for a triple repeat whose copies are all unbridged. -/
public theorem exists_confusable_of_unbridged_tripleRepeat {α : Type*} {s A : List α}
    {L t₁ t₂ t₃ : ℕ} (T : List ℕ) (_hL : 2 ≤ L) (hT : ∀ t ∈ T, t + L ≤ s.length)
    (hA : A ≠ []) (h : IsTripleRepeat s A t₁ t₂ t₃)
    (hr : Cslib.Bioinformatics.Indexing.MaximalRepeats.rightChar s A t₁ ≠
      Cslib.Bioinformatics.Indexing.MaximalRepeats.rightChar s A t₂)
    (hb₁ : ¬ IsBridged L T t₁ A.length) (hb₂ : ¬ IsBridged L T t₂ A.length)
    (hb₃ : ¬ IsBridged L T t₃ A.length) :
    ∃ s' : List α, s' ≠ s ∧ s'.length = s.length ∧
      ∃ T' : List ℕ, T'.length = T.length ∧ (∀ t' ∈ T', t' + L ≤ s'.length) ∧
        T'.map (fun t => lmer L s' t) = T.map (fun t => lmer L s t) := by
  obtain ⟨hA₁, hA₂, hA₃, -, -, o₁, o₂, o₃⟩ := h
  obtain ⟨c₀, s₁, e₀, hc₀, hs₁⟩ := exists_split hA₁
  have hA₂' : MatchAt A s₁ (t₂ - (t₁ + A.length)) := by
    rw [hs₁]
    refine matchAt_drop ?_
    rwa [show t₁ + A.length + (t₂ - (t₁ + A.length)) = t₂ by omega]
  obtain ⟨d₁, s₂, e₁, hd₁, hs₂⟩ := exists_split hA₂'
  have hs₂' : s₂ = s.drop (t₂ + A.length) := by
    rw [hs₂, hs₁, List.drop_drop]
    congr 1; omega
  have hA₃' : MatchAt A s₂ (t₃ - (t₂ + A.length)) := by
    rw [hs₂']
    refine matchAt_drop ?_
    rwa [show t₂ + A.length + (t₃ - (t₂ + A.length)) = t₃ by omega]
  obtain ⟨d₂, c₃, e₂, hd₂, -⟩ := exists_split hA₃'
  have hdec : s = c₀ ++ A ++ d₁ ++ A ++ d₂ ++ A ++ c₃ := by
    rw [e₀, e₁, e₂]; simp [List.append_assoc]
  let s' : List α := c₀ ++ A ++ d₂ ++ A ++ d₁ ++ A ++ c₃
  have hs'_len : s'.length = s.length := by
    rw [hdec]; simp only [s', List.length_append]; omega
  have hs'_ne : s' ≠ s := by
    intro heq
    have hlen : (c₀ ++ A).length = t₁ + A.length := by rw [List.length_append, hc₀]
    have hs : s.drop (t₁ + A.length) = d₁ ++ A ++ (d₂ ++ A ++ c₃) := by
      rw [hdec, ← hlen]; simp [List.append_assoc]
    have hs' : s'.drop (t₁ + A.length) = d₂ ++ A ++ (d₁ ++ A ++ c₃) := by
      dsimp only [s']; rw [← hlen]; simp [List.append_assoc]
    have hs₂'' : s.drop (t₂ + A.length) = d₂ ++ A ++ c₃ := by
      rw [← hs₂', e₂]; simp [List.append_assoc]
    have h₁ : rightChar s A t₁ = (d₁ ++ A ++ (d₂ ++ A ++ c₃)).head? := by
      rw [rightChar, ← List.head?_drop, hs]
    have h₂ : rightChar s A t₂ = (d₂ ++ A ++ c₃).head? := by
      rw [rightChar, ← List.head?_drop, hs₂'']
    rw [heq] at hs'
    rw [h₁, h₂] at hr
    exact hr (by rw [hs.symm.trans hs']; exact head?_append_append hA d₂ _ _)
  -- Define the position-shifting map on the 4 unbridged regions:
  let e₁_pos := t₁ + A.length
  let e₂_pos := t₂ + A.length
  let e₃_pos := t₃ + A.length
  let t₂' := (c₀ ++ A ++ d₂).length
  let mapPos : ℕ → ℕ := fun t =>
    if t + L ≤ e₁_pos then t
    else if t + L ≤ e₂_pos then t - t₁ + t₂'
    else if t + L ≤ e₃_pos then t - t₂ + t₁
    else t
  refine ⟨s', hs'_ne, hs'_len, T.map mapPos, List.length_map mapPos, ?_, ?_⟩
  · intro t' ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    have htle : t + L ≤ s.length := hT t ht
    have hlen_s : s.length =
        c₀.length + A.length + d₁.length + A.length + d₂.length + A.length + c₃.length := by
      rw [hdec]; simp [List.length_append]; omega
    simp only [mapPos]
    split_ifs with h1 h2 h3
    · omega
    · have hge : t₁ ≤ t := by
        by_contra hlt; exact hb₁ ⟨t, ht, by omega, by omega⟩
      simp only [t₂', List.length_append] at *
      omega
    · have hge : t₂ ≤ t := by
        by_contra hlt; exact hb₂ ⟨t, ht, by omega, by omega⟩
      omega
    · omega
  · rw [List.map_map]
    refine List.map_congr_left fun t ht => ?_
    change lmer L s' (mapPos t) = lmer L s t
    simp only [mapPos]
    split_ifs with h1 h2 h3
    · -- Case 1: inside common prefix `c₀ ++ A`
      have hfac1 : s = (c₀ ++ A) ++ (d₁ ++ A ++ d₂ ++ A ++ c₃) := by
        rw [hdec]; simp [List.append_assoc]
      have hfac2 : s' = (c₀ ++ A) ++ (d₂ ++ A ++ d₁ ++ A ++ c₃) := by
        dsimp only [s']; simp [List.append_assoc]
      rw [hfac1, hfac2]
      exact lmer_eq_of_prefix (c₀ ++ A) _ _ (by simp [List.length_append, hc₀]; omega)
    · -- Case 2: inside `A ++ d₁ ++ A` (at `t₁` in `s`, at `t₂'` in `s'`)
      have hge : t₁ ≤ t := by
        by_contra hlt; exact hb₁ ⟨t, ht, by omega, by omega⟩
      have hfac1 : s = c₀ ++ (A ++ d₁ ++ A) ++ (d₂ ++ A ++ c₃) := by
        rw [hdec]; simp [List.append_assoc]
      have hfac2 : s' = (c₀ ++ A ++ d₂) ++ (A ++ d₁ ++ A) ++ c₃ := by
        dsimp only [s']; simp [List.append_assoc]
      rw [hfac1, hfac2, ← hc₀]
      exact lmer_eq_of_factor c₀ (c₀ ++ A ++ d₂) (A ++ d₁ ++ A) _ _
        (by omega) (by simp [List.length_append, hc₀, hd₁]; omega)
    · -- Case 3: inside `A ++ d₂ ++ A` (at `t₂` in `s`, at `t₁` in `s'`)
      have hge : t₂ ≤ t := by
        by_contra hlt; exact hb₂ ⟨t, ht, by omega, by omega⟩
      have hfac1 : s = (c₀ ++ A ++ d₁) ++ (A ++ d₂ ++ A) ++ c₃ := by
        rw [hdec]; simp [List.append_assoc]
      have hfac2 : s' = c₀ ++ (A ++ d₂ ++ A) ++ (d₁ ++ A ++ c₃) := by
        dsimp only [s']; simp [List.append_assoc]
      have hpre_len : (c₀ ++ A ++ d₁).length = t₂ := by
        simp [List.length_append, hc₀, hd₁]; omega
      rw [hfac1, hfac2, ← hpre_len, ← hc₀]
      exact lmer_eq_of_factor (c₀ ++ A ++ d₁) c₀ (A ++ d₂ ++ A) _ _
        (by omega) (by simp [List.length_append, hc₀, hd₁, hd₂]; omega)
    · -- Case 4: inside common suffix `A ++ c₃` (at `t₃` in both `s` and `s'`)
      have hge : t₃ ≤ t := by
        by_contra hlt; exact hb₃ ⟨t, ht, by omega, by omega⟩
      have hfac1 : s = (c₀ ++ A ++ d₁ ++ A ++ d₂) ++ (A ++ c₃) := by
        rw [hdec]; simp [List.append_assoc]
      have hfac2 : s' = (c₀ ++ A ++ d₂ ++ A ++ d₁) ++ (A ++ c₃) := by
        dsimp only [s']; simp [List.append_assoc]
      have hlen_eq : (c₀ ++ A ++ d₂ ++ A ++ d₁).length =
          (c₀ ++ A ++ d₁ ++ A ++ d₂).length := by
        simp [List.length_append]; omega
      have hpre_len : (c₀ ++ A ++ d₁ ++ A ++ d₂).length = t₃ := by
        simp [List.length_append, hc₀, hd₁, hd₂]; omega
      rw [hfac1, hfac2]
      exact lmer_eq_of_suffix _ _ (A ++ c₃) hlen_eq (by omega)

end WantedExt.Biology.ComputationalBiology.ShotgunAssemblyBridgingWanted

end
