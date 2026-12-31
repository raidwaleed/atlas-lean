/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Ladder.Basic
import Mathlib.Tactic

/-!
# The four blocks between two sites

A factor `W` of a canonical word of rank `r - 1` between the cuts of two long occurrences of rank
`r` gives four blocks, one for each pair of states of the two occurrences, with the properties a
ladder needs (Section 4.7 of Atkarskaya, Rips and Tent, arXiv:2303.15997v5).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal

/- A word with a long periodic end ends with a power of the period. -/
theorem exists_eq_append_wpow_of_le_lext {c W : Word} {m : ℕ} (h : m * c.length ≤ lext c W) :
    ∃ X, W = X ++ wpow c m := by
  rcases eq_or_ne c [] with rfl | hc
  · refine ⟨W, ?_⟩
    simp [wpow]
  have hc0 := List.length_pos_iff.mpr hc
  obtain ⟨P₀, v, N, hP, hv, hN⟩ := lext_spec c W
  have hmN : m ≤ N := by
    have h1 := hN.length_le
    rw [Data.wpow_length] at h1
    exact Nat.le_of_mul_le_mul_right (by omega) hc0
  have h1 : wpow c m <:+ wpow c N := ⟨wpow c (N - m), by rw [← Data.wpow_add]; congr 1; omega⟩
  obtain ⟨t, ht⟩ := List.suffix_of_suffix_length_le h1 hN (by rw [Data.wpow_length]; omega)
  exact ⟨P₀ ++ t, by rw [hP, List.append_assoc, ht]⟩

/- A word with a long periodic start starts with a power of the period. -/
theorem exists_eq_wpow_append_of_le_rext {c W : Word} {m : ℕ} (h : m * c.length ≤ rext c W) :
    ∃ Y, W = wpow c m ++ Y := by
  obtain ⟨X, hX⟩ := exists_eq_append_wpow_of_le_lext (c := FreeGroup.invRev c)
    (W := FreeGroup.invRev W) (m := m) (by rw [FreeGroup.invRev_length]; exact h)
  refine ⟨FreeGroup.invRev X, ?_⟩
  have := congrArg FreeGroup.invRev hX
  rw [FreeGroup.invRev_invRev, FreeGroup.invRev_append, ← Data.invRev_wpow,
    FreeGroup.invRev_invRev] at this
  exact this

namespace Data

variable {D : Data} {n r : ℕ}

/- The four blocks between a site with root `d` and `K` periods to the right of its cut and the
next site with root `c` and `K'` periods to the left of its cut: factors of canonical words with the
right ends, related by the turns of the two sites, with the bounds of the chain lemmas, and with
periodic ends that do not cover the block. -/
structure Block4 (D : Data) (n r : ℕ) (d c : Word) (K K' : ℕ) (L R : Word)
    (B : Bool → Bool → Word) : Prop where
  factor : ∀ s s', ∃ L' R', L' ++ B s s' ++ R' ∈ D.Can (r - 1) ∧ (s = false → L' = L) ∧
    (s' = false → R' = R)
  start : ∀ s s', ∃ Y, B s s' = wpow (sideRoot d s) τ ++ Y
  stop : ∀ s s', ∃ X, B s s' = X ++ wpow (sideRoot c s') τ
  flip_start : ∀ s', D.Equiv n (r - 1) (B true s') (FreeGroup.invRev (wpow d K) ++ B false s')
  flip_stop : ∀ s, D.Equiv n (r - 1) (B s true) (B s false ++ FreeGroup.invRev (wpow c K'))
  right_sum_lo : ∀ s', K * d.length <
    rext d (B false s') + rext (FreeGroup.invRev d) (B true s') + τ * d.length
  right_sum_hi : ∀ s', rext d (B false s') + rext (FreeGroup.invRev d) (B true s') <
    K * d.length + τ * d.length
  right_change : ∀ s, rext (sideRoot d s) (B s false) <
      rext (sideRoot d s) (B s true) + (τ + τ + 1) * d.length ∧
    rext (sideRoot d s) (B s true) < rext (sideRoot d s) (B s false) + (τ + τ + 1) * d.length
  left_sum_lo : ∀ s, K' * c.length <
    lext c (B s false) + lext (FreeGroup.invRev c) (B s true) + τ * c.length
  left_sum_hi : ∀ s, lext c (B s false) + lext (FreeGroup.invRev c) (B s true) <
    K' * c.length + τ * c.length
  left_change : ∀ s', lext (sideRoot c s') (B false s') <
      lext (sideRoot c s') (B true s') + (τ + τ + 1) * c.length ∧
    lext (sideRoot c s') (B true s') < lext (sideRoot c s') (B false s') + (τ + τ + 1) * c.length
  sep : ∀ s s', lext (sideRoot c s') (B s s') < (B s s').length ∧
    rext (sideRoot d s) (B s s') < (B s s').length

/- **A long periodic start keeps a periodic end of another root from covering the word**: if the
`d`-periodic prefix of `B` has at least `(τ + 1) |d|` letters and is not all of `B`, then the
`c'`-periodic suffix of `B` is not all of `B`, for roots `d`, `c'` of rank `r`. -/
private theorem RootData.lext_lt_of_rext (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n)
    {d c' B : Word} (hd : d ∈ D.Root r) (hc' : c' ∈ D.Root r)
    (hlong : (τ + 1) * d.length ≤ rext d B) (hlt : rext d B < B.length) : lext c' B < B.length := by
  have hR := H.roots r (by omega) le_rfl
  have hsc := H.small r (by omega) le_rfl
  have hd0 : 0 < d.length := List.length_pos_iff.mpr (hR.primitive d hd).2.1
  refine lt_of_le_of_ne (lext_le c' B) fun heq => ?_
  obtain ⟨P₀, v, N, hP, hv, hN⟩ := lext_spec c' B
  have hP₀ : P₀ = [] := by
    have := congrArg List.length hP
    rw [List.length_append] at this
    exact List.length_eq_zero_iff.mp (by omega)
  rw [hP₀, List.nil_append] at hP
  rw [← hP] at hN
  obtain ⟨z, Q₀, M, hz, hzl, hzM⟩ := rext_spec d B
  set g := z.take ((τ + 1) * d.length) with hg
  have hglen : g.length = (τ + 1) * d.length := by
    rw [hg, List.length_take]; omega
  have hgz : g <:+: z := (List.take_prefix _ _).isInfix
  have hgv : g <:+: B := hgz.trans ⟨[], Q₀, by rw [hz, List.nil_append]⟩
  obtain ⟨k₁, hk₁⟩ := exists_rotate_of_infix_wpow (hgv.trans hN.isInfix)
  obtain ⟨k₂, hk₂⟩ := exists_rotate_of_infix_wpow (hgz.trans hzM.isInfix)
  obtain ⟨k, hk⟩ := eq_rotate_of_common (by omega) (by simp only [τ]; omega) hsc hR hd hc' hk₁ hk₂
    (Or.inl hglen.ge)
  have hclen : c'.length = d.length := by rw [hk, List.length_rotate]
  -- then all of `v` is `d`-periodic
  have h1 := lext_eq_length_of_overlap (c := FreeGroup.invRev d) (W := FreeGroup.invRev B)
    (List.ne_nil_of_length_pos (by rw [FreeGroup.invRev_length]; exact hd0)) le_rfl ?_ ?_ ?_
  · rw [← rext_invRev, FreeGroup.invRev_invRev, FreeGroup.invRev_invRev, FreeGroup.invRev_length]
      at h1
    exact absurd h1 (Nat.ne_of_lt hlt)
  · rw [List.take_length, FreeGroup.invRev_length, ← hclen]
    have : FreeGroup.invRev B <:+: wpow (FreeGroup.invRev c') N := by
      rw [← invRev_wpow]
      obtain ⟨t, ht⟩ := hN
      exact ⟨[], FreeGroup.invRev t, by rw [← ht, FreeGroup.invRev_append, List.nil_append]⟩
    have h2 := (hasPeriod_flatten_replicate (FreeGroup.invRev c') N).infix this
    rwa [FreeGroup.invRev_length] at h2
  · rw [← rext_invRev, FreeGroup.invRev_invRev, FreeGroup.invRev_invRev, FreeGroup.invRev_length]
    have : 1 * d.length ≤ (τ + 1) * d.length := Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [← rext_invRev, FreeGroup.invRev_invRev, FreeGroup.invRev_invRev, FreeGroup.invRev_length,
      FreeGroup.invRev_length]
    have : 1 * d.length ≤ (τ + 1) * d.length := Nat.mul_le_mul_right _ (by omega)
    omega

/- The mirror of `lext_lt_of_rext`. -/
private theorem RootData.rext_lt_of_lext (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n)
    {c d' B : Word} (hc : c ∈ D.Root r) (hd' : d' ∈ D.Root r)
    (hlong : (τ + 1) * c.length ≤ lext c B) (hlt : lext c B < B.length) : rext d' B < B.length := by
  have hR := H.roots r (by omega) le_rfl
  have h := H.lext_lt_of_rext hr hn (d := FreeGroup.invRev c) (c' := FreeGroup.invRev d')
    (B := FreeGroup.invRev B) (hR.inv c hc) (hR.inv d' hd')
    (by rw [rext_invRev, FreeGroup.invRev_length]; exact hlong)
    (by rw [rext_invRev, FreeGroup.invRev_length]; exact hlt)
  rwa [← rext_invRev, FreeGroup.invRev_invRev, FreeGroup.invRev_invRev,
    FreeGroup.invRev_length] at h

/- **The four blocks.** A factor `W` of a canonical word of rank `r - 1` that starts with a long
periodic part of a root `d` and ends with one of a root `c` (both of rank `r`, each at least
`(3 τ + 2)` periods and leaving `2 τ` periods of the other alone), with enough room `K`, `K'`, has
the four blocks of `Block4`. -/
theorem RootData.exists_block4 (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n)
    {L W R d c X Y : Word} {K K' : ℕ} (hd : d ∈ D.Root r) (hc : c ∈ D.Root r)
    (hW : L ++ W ++ R ∈ D.Can (r - 1)) (hWd : W = wpow d (τ + τ) ++ Y)
    (hWc : W = X ++ wpow c (τ + τ))
    (hxd : (3 * τ + 2) * d.length ≤ rext d W) (hxc : (3 * τ + 2) * c.length ≤ lext c W)
    (hsd : rext d W + (τ + τ) * c.length ≤ W.length)
    (hsc : lext c W + (τ + τ) * d.length ≤ W.length)
    (hK : rext d W + (4 * τ + 2) * d.length ≤ K * d.length)
    (hK' : lext c W + (4 * τ + 2) * c.length ≤ K' * c.length) :
    ∃ B, B false false = W ∧ D.Block4 n r d c K K' L R B := by
  have hR := H.roots r (by omega) le_rfl
  have h := H.ih (r - 1) (by omega) le_rfl
  have hdp := hR.primitive d hd
  have hcp := hR.primitive c hc
  have hd0 : 0 < d.length := List.length_pos_iff.mpr hdp.2.1
  have hc0 : 0 < c.length := List.length_pos_iff.mpr hcp.2.1
  have hdl : (FreeGroup.invRev d).length = d.length := FreeGroup.invRev_length
  have hcl : (FreeGroup.invRev c).length = c.length := FreeGroup.invRev_length
  -- linear facts about the constants
  have e1 : ∀ x : ℕ, (3 * τ + 2) * x = 3 * (τ * x) + 2 * x := fun x => by ring
  have e2 : ∀ x : ℕ, (4 * τ + 2) * x = 4 * (τ * x) + 2 * x := fun x => by ring
  have e4 : ∀ x : ℕ, (τ + τ + 1) * x = 2 * (τ * x) + x := fun x => by ring
  have e5 : ∀ x : ℕ, (τ + τ) * x = 2 * (τ * x) := fun x => by ring
  have e6 : ∀ x : ℕ, (τ + 1) * x = τ * x + x := fun x => by ring
  have hτd : 0 < τ * d.length := Nat.mul_pos (by simp [τ]) hd0
  have hτc : 0 < τ * c.length := Nat.mul_pos (by simp [τ]) hc0
  rw [e1] at hxd hxc
  rw [e2] at hK hK'
  rw [e5] at hsd hsc
  -- the right flip and the left flip of `W`
  obtain ⟨W01, R01, hcan01, ⟨Y01, hY01⟩, ⟨X01, hX01⟩, heq01, hlo01, hhi01, hf01a, hf01b, hs01,
      -⟩ := H.flip_block_right hr hn (K := K') hc hd hW hWd (by omega) (by rw [e5]; omega)
        (by rw [e5]; omega)
  obtain ⟨W10, L10, hcan10, ⟨X10, hX10⟩, ⟨Y10, hY10⟩, heq10, hlo10, hhi10, hf10a, hf10b, hs10,
      -⟩ := H.flip_block_left hr hn (K := K) hd hc hW hWc (by omega) (by rw [e5]; omega)
        (by rw [e5]; omega)
  rw [e4] at hf01a hf01b hf10a hf10b hs01 hs10
  -- the long new ends
  have hW01c : ∃ X', W01 = X' ++ wpow (FreeGroup.invRev c) (τ + τ) :=
    exists_eq_append_wpow_of_le_lext (by rw [hcl, e5]; omega)
  have hW10d : ∃ Y', W10 = wpow (FreeGroup.invRev d) (τ + τ) ++ Y' :=
    exists_eq_wpow_append_of_le_rext (by rw [hdl, e5]; omega)
  obtain ⟨X01', hX01'⟩ := hW01c
  obtain ⟨Y10', hY10'⟩ := hW10d
  -- `W11` as the left flip of `W01` and as the right flip of `W10`
  obtain ⟨W11, L11, hcan11, ⟨X11, hX11⟩, ⟨Y11, hY11⟩, heq11, hlo11, hhi11, hf11a, hf11b, hs11,
      -⟩ := H.flip_block_left hr hn (K := K) hd (hR.inv c hc) hcan01 hX01' (by omega)
        (by rw [hcl, e5]; omega) (by rw [e5]; omega)
  obtain ⟨W11', R11', hcan11', ⟨Y11', hY11'⟩, ⟨X11', hX11'⟩, heq11', hlo11', hhi11', hf11'a, hf11'b,
      hs11', -⟩ := H.flip_block_right hr hn (K := K') hc (hR.inv d hd) hcan10 hY10' (by omega)
        (by rw [hdl, e5]; omega) (by rw [e5]; omega)
  rw [e4] at hs11 hs11'
  have hnot : ∀ {a : Word}, a ∈ D.Root r → ∀ j, 1 ≤ j → j ≤ r - 1 → a ∉ D.Root j :=
    fun {a} ha j _ hj haj => Set.disjoint_left.mp (hR.disjoint j (by omega)) haj ha
  have h11 : W11 = W11' := by
    refine factor_unique h (hR.primitive _ (hR.inv d hd)) (hnot (hR.inv d hd))
      (hR.primitive _ (hR.inv c hc)) (hnot (hR.inv c hc)) hcan11 hcan11' hY11 hY11' hX11 hX11' ?_
    unfold Equiv at heq11 heq11' heq01 heq10 ⊢
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk] at heq11 heq11' heq01 heq10 ⊢
    set N := D.N n (r - 1)
    have hN := N_normal (D := D) (n := n) (r - 1)
    -- `W11 ≡ d⁻ᴷ W01 ≡ d⁻ᴷ W c⁻ᴷ'` and `W11' ≡ W10 c⁻ᴷ' ≡ d⁻ᴷ W c⁻ᴷ'`
    have g1 := hN.conj_mem _ heq01 (FreeGroup.mk (wpow d K))⁻¹
    have g5 := N.mul_mem (N.mul_mem (N.mul_mem heq11 g1) (N.inv_mem heq10)) (N.inv_mem heq11')
    convert g5 using 1
    group
  subst h11
  -- the blocks
  let B : Bool → Bool → Word := fun s s' => match s, s' with
    | false, false => W
    | false, true => W01
    | true, false => W10
    | true, true => W11
  have hd2 : wpow d (τ + τ) = wpow d τ ++ wpow d τ := Data.wpow_add d τ τ
  have hc2 : wpow c (τ + τ) = wpow c τ ++ wpow c τ := Data.wpow_add c τ τ
  refine ⟨B, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- factor
    rintro (_ | _) (_ | _)
    · exact ⟨L, R, hW, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨L, R01, hcan01, fun _ => rfl, fun h => absurd h (by simp)⟩
    · exact ⟨L10, R, hcan10, fun h => absurd h (by simp), fun _ => rfl⟩
    · exact ⟨L11, R01, hcan11, fun h => absurd h (by simp), fun h => absurd h (by simp)⟩
  · -- start
    rintro (_ | _) (_ | _)
    · exact ⟨wpow d τ ++ Y, by
        simp only [B, sideRoot, Bool.false_eq_true, ↓reduceIte]; rw [hWd, hd2, List.append_assoc]⟩
    · exact ⟨Y01, by simp only [B, sideRoot, Bool.false_eq_true, ↓reduceIte]; exact hY01⟩
    · exact ⟨Y10, by simp only [B, sideRoot, ↓reduceIte]; exact hY10⟩
    · exact ⟨Y11, by simp only [B, sideRoot, ↓reduceIte]; exact hY11⟩
  · -- stop
    rintro (_ | _) (_ | _)
    · exact ⟨X ++ wpow c τ, by
        simp only [B, sideRoot, Bool.false_eq_true, ↓reduceIte]; rw [hWc, hc2, List.append_assoc]⟩
    · exact ⟨X01, by simp only [B, sideRoot, ↓reduceIte]; exact hX01⟩
    · exact ⟨X10, by simp only [B, sideRoot, Bool.false_eq_true, ↓reduceIte]; exact hX10⟩
    · exact ⟨X11, by simp only [B, sideRoot, ↓reduceIte]; exact hX11⟩
  · -- flip_start
    rintro (_ | _)
    · exact heq10
    · exact heq11
  · -- flip_stop
    rintro (_ | _)
    · exact heq01
    · exact heq11'
  · rintro (_ | _)
    · simp only [B]; omega
    · simp only [B]; omega
  · rintro (_ | _)
    · simp only [B]; omega
    · simp only [B]; omega
  · rintro (_ | _)
    · simp only [B, sideRoot, Bool.false_eq_true, ↓reduceIte]; rw [e4]; exact ⟨by omega, by omega⟩
    · simp only [B, sideRoot, ↓reduceIte]; rw [hdl] at hf11'a hf11'b; exact ⟨by omega, by omega⟩
  · rintro (_ | _)
    · simp only [B]; omega
    · simp only [B]; omega
  · rintro (_ | _)
    · simp only [B]; omega
    · simp only [B]; omega
  · rintro (_ | _)
    · simp only [B, sideRoot, Bool.false_eq_true, ↓reduceIte]; rw [e4]; exact ⟨by omega, by omega⟩
    · simp only [B, sideRoot, ↓reduceIte]; rw [hcl] at hf11a hf11b; exact ⟨by omega, by omega⟩
  · -- sep
    rintro (_ | _) (_ | _)
    · simp only [B, sideRoot, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    · simp only [B, sideRoot, Bool.false_eq_true, ↓reduceIte]
      refine ⟨H.lext_lt_of_rext hr hn hd (hR.inv c hc) (by rw [e6]; omega) (by omega),
        by omega⟩
    · simp only [B, sideRoot, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by omega, H.rext_lt_of_lext hr hn hc (hR.inv d hd) (by rw [e6]; omega) (by omega)⟩
    · simp only [B, sideRoot, ↓reduceIte]
      exact ⟨by omega, by omega⟩

/- The first block of a ladder, before site `1` with root `c`, in both states of that site. -/
structure Block0 (D : Data) (n r : ℕ) (c : Word) (K' : ℕ) (R : Word) (B : Bool → Word) : Prop where
  factor : ∀ s', ∃ R', B s' ++ R' ∈ D.Can (r - 1) ∧ (s' = false → R' = R)
  stop : ∀ s', ∃ X, B s' = X ++ wpow (sideRoot c s') τ
  flip_stop : D.Equiv n (r - 1) (B true) (B false ++ FreeGroup.invRev (wpow c K'))
  left_sum_lo : K' * c.length < lext c (B false) + lext (FreeGroup.invRev c) (B true) + τ * c.length
  left_sum_hi : lext c (B false) + lext (FreeGroup.invRev c) (B true) < K' * c.length + τ * c.length
  /-- The flipped block keeps the start of the present one, up to a canonical triangle. -/
  flip_shape : ∃ Y₀ D₁ D₂ D₃ v β, D.CanTriangle n (r - 1) D₁ D₂ D₃ ∧ B false = Y₀ ++ D₁ ++ v ∧
    B true = Y₀ ++ D₃ ++ β ∧ v.length = lext c (B false) ∧
      ∃ N, β <:+ wpow (FreeGroup.invRev c) N

/- **The first block**: a prefix `W` of a canonical word that ends with a long periodic part of a
root `c` of rank `r`, with room `K'`. -/
theorem RootData.exists_block0 (H : D.RootData n r) (hr : 2 ≤ r) {W R c : Word} {K' : ℕ}
    (hc : c ∈ D.Root r) (hW : W ++ R ∈ D.Can (r - 1)) (hxc : τ * c.length ≤ lext c W)
    (hK' : lext c W + (τ + τ) * c.length ≤ K' * c.length) :
    ∃ B, B false = W ∧ D.Block0 n r c K' R B := by
  have hR := H.roots r (by omega) le_rfl
  have hc0 : 0 < c.length := List.length_pos_iff.mpr (hR.primitive c hc).2.1
  have e5 : (τ + τ) * c.length = τ * c.length + τ * c.length := add_mul _ _ _
  have e6 : (τ + 1) * c.length = τ * c.length + c.length := by rw [add_mul, one_mul]
  have hτc : c.length ≤ τ * c.length := Nat.le_mul_of_pos_left _ (by simp [τ])
  obtain ⟨Lt, D₁, D₂, D₃, v, β, R', htri, hsplit, hv, -, hD₂, hcan, hDβ, hlen, hmk, hβ1, hβ2⟩ :=
    H.flip_end hr hc (P := W) (T := R) (K := K') hW hxc (by omega)
  have hβs : β <:+ wpow (FreeGroup.invRev c) K' := (List.suffix_append D₂ β).trans hDβ
  have hτK : τ ≤ K' := by
    by_contra h; push Not at h
    have : K' * c.length < τ * c.length := Nat.mul_lt_mul_of_pos_right h hc0
    omega
  have hβend : wpow (FreeGroup.invRev c) τ <:+ β := by
    refine List.suffix_of_suffix_length_le ?_ hβs ?_
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hτK
      rw [Data.wpow_add]; exact List.suffix_append _ _
    · rw [Data.wpow_length, FreeGroup.invRev_length]; omega
  obtain ⟨X', hX'⟩ := hβend
  have hlow : β.length ≤ lext (FreeGroup.invRev c) (Lt ++ D₃ ++ β) := hβ1
  let B : Bool → Word := fun s' => if s' then Lt ++ D₃ ++ β else W
  refine ⟨B, rfl, ⟨?_, ?_, ?_, ?_, ?_, ⟨Lt, D₁, D₂, D₃, v, β, htri, hsplit, rfl, hv, K', hβs⟩⟩⟩
  · rintro (_ | _)
    · exact ⟨R, hW, fun _ => rfl⟩
    · exact ⟨R', hcan, fun h => absurd h (by simp)⟩
  · rintro (_ | _)
    · obtain ⟨X, hX⟩ := exists_eq_append_wpow_of_le_lext (m := τ) hxc
      exact ⟨X, by simp only [B, sideRoot, Bool.false_eq_true, ↓reduceIte]; exact hX⟩
    · exact ⟨Lt ++ D₃ ++ X', by
        simp only [B, sideRoot, ↓reduceIte]; rw [← hX']; simp only [List.append_assoc]⟩
  · have hD := htri.2.2.2.1
    unfold Equiv at hD ⊢
    simp only [B, Bool.false_eq_true, ↓reduceIte]
    rw [hsplit]
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mk_wpow] at hD hmk ⊢
    have hβ : FreeGroup.mk β =
        (FreeGroup.mk D₂)⁻¹ * (FreeGroup.mk v * (FreeGroup.mk c ^ K')⁻¹) := by
      rw [← hmk]; group
    rw [hβ]
    have := (N_normal (D := D) (n := n) (r - 1)).conj_mem _ ((D.N n (r - 1)).inv_mem hD)
      (FreeGroup.mk Lt)
    convert this using 1
    group
  · simp only [B, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [B, Bool.false_eq_true, ↓reduceIte]; omega

/- The last block of a ladder, after site `t` with root `d`, in both states of that site. -/
structure BlockT (D : Data) (n r : ℕ) (d : Word) (K : ℕ) (L : Word) (B : Bool → Word) : Prop where
  factor : ∀ s, ∃ L', L' ++ B s ∈ D.Can (r - 1) ∧ (s = false → L' = L)
  start : ∀ s, ∃ Y, B s = wpow (sideRoot d s) τ ++ Y
  flip_start : D.Equiv n (r - 1) (B true) (FreeGroup.invRev (wpow d K) ++ B false)
  right_sum_lo : K * d.length < rext d (B false) + rext (FreeGroup.invRev d) (B true) + τ * d.length
  right_sum_hi : rext d (B false) + rext (FreeGroup.invRev d) (B true) < K * d.length + τ * d.length
  /-- The flipped block keeps the end of the present one, up to a canonical triangle. -/
  flip_shape : ∃ Y₀ D₁ D₂ D₃ v β, D.CanTriangle n (r - 1) D₁ D₂ D₃ ∧
    B false = FreeGroup.invRev (Y₀ ++ D₁ ++ v) ∧ B true = FreeGroup.invRev (Y₀ ++ D₃ ++ β) ∧
      v.length = rext d (B false) ∧ ∃ N, β <:+ wpow d N

/- The side root of the inverse period is the inverse of the side root. -/
theorem sideRoot_invRev (d : Word) (s : Bool) :
    FreeGroup.invRev (sideRoot (FreeGroup.invRev d) s) = sideRoot d s := by
  cases s <;> simp [sideRoot, FreeGroup.invRev_invRev]

/- **The last block**, from the first block of the inverse word. -/
theorem RootData.exists_blockT (H : D.RootData n r) (hr : 2 ≤ r) {L W d : Word} {K : ℕ}
    (hd : d ∈ D.Root r) (hW : L ++ W ∈ D.Can (r - 1)) (hxd : τ * d.length ≤ rext d W)
    (hK : rext d W + (τ + τ) * d.length ≤ K * d.length) :
    ∃ B, B false = W ∧ D.BlockT n r d K L B := by
  have hR := H.roots r (by omega) le_rfl
  have h := H.ih (r - 1) (by omega) le_rfl
  have hdl : (FreeGroup.invRev d).length = d.length := FreeGroup.invRev_length
  have hW' : FreeGroup.invRev W ++ FreeGroup.invRev L ∈ D.Can (r - 1) := by
    have := invRev_mem_Can H.base H.ih h hW
    rwa [FreeGroup.invRev_append] at this
  obtain ⟨B0, hB0, hB⟩ := H.exists_block0 hr (hR.inv d hd) hW' (by rw [hdl]; exact hxd)
    (by rw [hdl]; exact hK)
  refine ⟨fun s => FreeGroup.invRev (B0 s), by simp only [hB0, FreeGroup.invRev_invRev],
    ⟨fun s => ?_, fun s => ?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨R', hR', h1⟩ := hB.factor s
    refine ⟨FreeGroup.invRev R', ?_, fun hs => by rw [h1 hs, FreeGroup.invRev_invRev]⟩
    have := invRev_mem_Can H.base H.ih h hR'
    rwa [FreeGroup.invRev_append] at this
  · obtain ⟨X, hX⟩ := hB.stop s
    refine ⟨FreeGroup.invRev X, ?_⟩
    rw [hX, FreeGroup.invRev_append, invRev_wpow, sideRoot_invRev]
  · have := equiv_invRev hB.flip_stop
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at this
    rw [invRev_wpow]
    exact this
  · have h1 := hB.left_sum_lo
    rw [hdl] at h1
    have e1 : rext d (FreeGroup.invRev (B0 false)) = lext (FreeGroup.invRev d) (B0 false) := by
      rw [rext, FreeGroup.invRev_invRev]
    have e2 : rext (FreeGroup.invRev d) (FreeGroup.invRev (B0 true)) =
        lext (FreeGroup.invRev (FreeGroup.invRev d)) (B0 true) := by
      rw [rext, FreeGroup.invRev_invRev, FreeGroup.invRev_invRev]
    simp only [e1, e2]
    omega
  · have h1 := hB.left_sum_hi
    rw [hdl] at h1
    have e1 : rext d (FreeGroup.invRev (B0 false)) = lext (FreeGroup.invRev d) (B0 false) := by
      rw [rext, FreeGroup.invRev_invRev]
    have e2 : rext (FreeGroup.invRev d) (FreeGroup.invRev (B0 true)) =
        lext (FreeGroup.invRev (FreeGroup.invRev d)) (B0 true) := by
      rw [rext, FreeGroup.invRev_invRev, FreeGroup.invRev_invRev]
    simp only [e1, e2]
    omega
  · obtain ⟨Y₀, D₁, D₂, D₃, v, β, htri, h1, h2, h3, N, h4⟩ := hB.flip_shape
    refine ⟨Y₀, D₁, D₂, D₃, v, β, htri, by rw [h1], by rw [h2], ?_, N, ?_⟩
    · rw [h3, rext, FreeGroup.invRev_invRev]
    · rwa [FreeGroup.invRev_invRev] at h4

end Data

end MathlibExt.GroupTheory.FreeBurnside.Internal
