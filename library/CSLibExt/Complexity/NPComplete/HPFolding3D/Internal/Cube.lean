/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.HypercubicLattice
import MathlibExt.Combinatorics.LoomisWhitney
import Mathlib.Tactic

/-!
# Sets of sites of the cubic lattice with the most adjacent pairs

Of the sets of `m ^ 3` sites of `ℤ³`, only the cubes of side `m` have `3 * m ^ 3 - 3 * m ^ 2` or
more adjacent pairs. In each direction, every line that meets the set has a last site, so the pairs
in this direction and the lines together number at most `m ^ 3`. The Loomis-Whitney inequality
bounds the number of lines from below, and when it is sharp every layer of the set is full.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

open StatMech.Lattice Finset

/- The next site in direction `i`. -/
def next (i : Fin 3) (x : Site 3) : Site 3 := Function.update x i (x i + 1)

/- The adjacent pairs of `S` in direction `i`, each counted at its first site. -/
def pairs (S : Finset (Site 3)) (i : Fin 3) : Finset (Site 3) := S.filter fun x => next i x ∈ S

/- The lines in direction `i` that meet `S`, each named by its site at height zero. -/
private def lines (S : Finset (Site 3)) (i : Fin 3) : Finset (Site 3) :=
  S.image fun x => Function.update x i 0

/- The cube of side `m` with lowest corner `o`. -/
def InCube (o : Site 3) (m : ℕ) (x : Site 3) : Prop := ∀ i, o i ≤ x i ∧ x i < o i + m

/- The last site of `S` on each line. -/
private def tops (S : Finset (Site 3)) (i : Fin 3) : Finset (Site 3) :=
  S.filter fun x => next i x ∉ S

private theorem pairs_add_tops (S : Finset (Site 3)) (i : Fin 3) :
    (pairs S i).card + (tops S i).card = S.card :=
  card_filter_add_card_filter_not _

private theorem lines_subset (S : Finset (Site 3)) (i : Fin 3) :
    lines S i ⊆ (tops S i).image fun x => Function.update x i 0 := by
  refine image_subset_iff.mpr fun y hy => ?_
  let T := S.filter fun x => Function.update x i 0 = Function.update y i 0
  obtain ⟨x, hx, hmax⟩ := T.exists_max_image (· i) ⟨y, by simp [T, hy]⟩
  have hxT := mem_filter.mp hx
  have hlast : next i x ∉ T := fun h => by simpa [next] using hmax _ h
  refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hxT.1, fun h => hlast ?_⟩, hxT.2⟩
  exact mem_filter.mpr ⟨h, by rw [← hxT.2, next, Function.update_idem]⟩

private theorem pairs_add_lines_le (S : Finset (Site 3)) (i : Fin 3) :
    (pairs S i).card + (lines S i).card ≤ S.card := by
  rw [← pairs_add_tops S i]
  exact Nat.add_le_add_left ((card_le_card (lines_subset S i)).trans card_image_le) _

private theorem loomis_whitney (S : Finset (Site 3)) :
    S.card ^ 2 ≤ (lines S 0).card * (lines S 1).card * (lines S 2).card := by
  let e (x : Site 3) : ℤ × ℤ × ℤ := (x 0, x 1, x 2)
  have he : Function.Injective e := fun x y h => by
    simp only [e, Prod.mk.injEq] at h
    funext i
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  have h := MathlibExt.Combinatorics.LoomisWhitney.card_sq_le_card_mul_card_mul_card (S.image e)
  rw [card_image_of_injective _ he] at h
  refine h.trans (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_)
  · rw [show (S.image e).image MathlibExt.Combinatorics.LoomisWhitney.projYZ =
      (lines S 0).image fun x => (x 1, x 2) by
        simp only [lines, image_image]
        exact image_congr fun x _ => by
          simp [e, MathlibExt.Combinatorics.LoomisWhitney.projYZ]]
    exact card_image_le
  · rw [show (S.image e).image MathlibExt.Combinatorics.LoomisWhitney.projXZ =
      (lines S 1).image fun x => (x 0, x 2) by
        simp only [lines, image_image]
        exact image_congr fun x _ => by
          simp [e, MathlibExt.Combinatorics.LoomisWhitney.projXZ]]
    exact card_image_le
  · rw [show (S.image e).image MathlibExt.Combinatorics.LoomisWhitney.projXY =
      (lines S 2).image fun x => (x 0, x 1) by
        simp only [lines, image_image]
        exact image_congr fun x _ => by
          simp [e, MathlibExt.Combinatorics.LoomisWhitney.projXY]]
    exact card_image_le

/- Three numbers with the product of three equal ones and no larger sum are equal. -/
private theorem eq_of_mean {a b c k : ℕ} (hs : a + b + c ≤ 3 * k) (hp : k ^ 3 ≤ a * b * c) :
    a = k ∧ b = k ∧ c = k := by
  have h : (a + b + c) ^ 3 ≤ 27 * (a * b * c) :=
    (Nat.pow_le_pow_left hs 3).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left 27 hp)
  zify at h hs hp ⊢
  have ha : (0 : ℤ) ≤ a := by positivity
  have hb : (0 : ℤ) ≤ b := by positivity
  have hc : (0 : ℤ) ≤ c := by positivity
  have hk : (0 : ℤ) ≤ k := by positivity
  generalize (a : ℤ) = a at *
  generalize (b : ℤ) = b at *
  generalize (c : ℤ) = c at *
  generalize (k : ℤ) = k at *
  have e : 2 * ((a + b + c) ^ 3 - 27 * (a * b * c)) =
      (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
        6 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
  have h₀ : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by positivity
  have h₁ : 0 ≤ a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by positivity
  have h₂ : (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) = 0 := by linarith
  have hab : a = b ∧ b = c := by
    rcases mul_eq_zero.mp h₂ with h | h
    · constructor <;> linarith
    · constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  obtain ⟨rfl, rfl⟩ := hab
  have : k ≤ a := by
    by_contra! hlt
    have := pow_lt_pow_left₀ hlt ha (show 3 ≠ 0 by norm_num)
    linarith [show a * a * a = a ^ 3 by ring]
  exact ⟨by linarith, by linarith, by linarith⟩

/- The three directions, counted from `i`. -/
theorem axes (i l : Fin 3) : l = i ∨ l = i + 1 ∨ l = i + 2 := by
  fin_cases i <;> fin_cases l <;> decide

/- When every direction has `m ^ 2` lines, each layer that meets the set is full. -/
private theorem card_layer {S : Finset (Site 3)} {m : ℕ} (h : S.card = m ^ 3)
    (hl : ∀ i, (lines S i).card = m ^ 2) (i : Fin 3) {t : ℤ} (ht : t ∈ S.image fun x => x i) :
    (S.filter fun x => x i = t).card = m ^ 2 := by
  have h₁ : i + 1 ≠ i := by fin_cases i <;> decide
  have h₂ : i + 2 ≠ i := by fin_cases i <;> decide
  have h₃ : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  let T := S.image fun x => x i
  let s (t : ℤ) := (S.filter fun x => x i = t).card
  let a (t : ℤ) := ((S.filter fun x => x i = t).image fun x => x (i + 1)).card
  let b (t : ℤ) := ((S.filter fun x => x i = t).image fun x => x (i + 2)).card
  have hs : ∑ t ∈ T, s t = m ^ 3 := by rw [← h]; exact (card_eq_sum_card_image _ S).symm
  -- The lines in direction `k` that lie in the layer `t`, for `j`, `k` the other two directions.
  have fiber (j k : Fin 3) (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k)
      (hall : ∀ l, l = i ∨ l = j ∨ l = k) :
      ∑ t ∈ T, ((S.filter fun x => x i = t).image fun x => x j).card = m ^ 2 := by
    rw [← hl k, card_eq_sum_card_image (fun l => l i) (lines S k),
      show (lines S k).image (fun l => l i) = T by
        simp only [lines, image_image, T]
        exact image_congr fun x _ => by simp [hk.symm]]
    refine sum_congr rfl fun t _ => ?_
    refine card_nbij' (fun z l => if l = i then t else if l = j then z else 0) (fun l => l j) ?_ ?_
      ?_ ?_
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨hxS, rfl⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_image.mpr ⟨x, hxS, ?_⟩, by simp⟩
      funext l
      rcases hall l with rfl | rfl | rfl <;> simp [*, hk.symm, hjk.symm]
    · intro l hl'
      obtain ⟨hl', ht⟩ := mem_filter.mp hl'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hl'
      refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, by simpa [hk.symm] using ht⟩, by simp [hjk]⟩
    · intro z _
      simp [hj]
    · intro l hl'
      obtain ⟨hl', ht⟩ := mem_filter.mp hl'
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hl'
      funext l
      rcases hall l with rfl | rfl | rfl <;> simp_all
  have ha : ∑ t ∈ T, a t = m ^ 2 := fiber _ _ h₁ h₂ h₃ (axes i)
  have hb : ∑ t ∈ T, b t = m ^ 2 :=
    fiber _ _ h₂ h₁ h₃.symm fun l => (axes i l).imp_right Or.symm
  have small (t : ℤ) : s t ≤ m ^ 2 := by
    rw [← hl i]
    refine card_le_card_of_injOn (fun x => Function.update x i 0)
      (fun x hx => mem_image_of_mem _ (mem_filter.mp hx).1) fun x hx y hy hxy => ?_
    have hx := (mem_filter.mp hx).2
    have hy := (mem_filter.mp hy).2
    rw [← Function.update_eq_self i x, ← Function.update_eq_self i y, hx, hy]
    simpa using congrArg (fun z => Function.update z i t) hxy
  have wide (t : ℤ) : s t ≤ a t * b t := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun x => (x (i + 1), x (i + 2)))
      (fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩)
      fun x hx y hy hxy => ?_
    have hx := (mem_filter.mp hx).2
    have hy := (mem_filter.mp hy).2
    simp only [Prod.mk.injEq] at hxy
    funext l
    rcases axes i l with rfl | rfl | rfl
    exacts [hx.trans hy.symm, hxy.1, hxy.2]
  have half (t : ℤ) : 2 * s t ≤ m * (a t + b t) := by
    refine Nat.pow_le_pow_iff_left (n := 2) (by norm_num) |>.mp ?_
    have h := Nat.mul_le_mul (small t) (wide t)
    have := four_mul_le_pow_two_add (a t) (b t)
    calc (2 * s t) ^ 2 = 4 * (s t * s t) := by ring
      _ ≤ 4 * (m ^ 2 * (a t * b t)) := Nat.mul_le_mul_left _ h
      _ = m ^ 2 * (4 * a t * b t) := by ring
      _ ≤ m ^ 2 * (a t + b t) ^ 2 := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have heq : ∑ t ∈ T, 2 * s t = ∑ t ∈ T, m * (a t + b t) := by
    rw [← mul_sum, ← mul_sum, sum_add_distrib, hs, ha, hb]; ring
  have he := (sum_eq_sum_iff_of_le fun t _ => half t).mp heq t ht
  have pos : 0 < s t := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  refine le_antisymm (small t) (Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 * s t by omega))
  calc 4 * s t * m ^ 2 ≤ 4 * (a t * b t) * m ^ 2 := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (wide t))
    _ ≤ (a t + b t) ^ 2 * m ^ 2 := by
        refine Nat.mul_le_mul_right _ ?_
        rw [← mul_assoc]; exact four_mul_le_pow_two_add _ _
    _ = (2 * s t) ^ 2 := by rw [he]; ring
    _ = 4 * s t * s t := by ring

/- A finite set of integers that contains the successor of each element but the largest is an
interval. -/
private theorem interval {X : Finset ℤ} (hX : X.Nonempty)
    (h : ∀ x ∈ X, x < X.max' hX → x + 1 ∈ X) (x : ℤ) :
    x ∈ X ↔ X.min' hX ≤ x ∧ x < X.min' hX + X.card := by
  have hall : X = Icc (X.min' hX) (X.max' hX) := by
    ext y
    refine ⟨fun hy => mem_Icc.mpr ⟨X.min'_le y hy, X.le_max' y hy⟩, fun hy => ?_⟩
    have hk (k : ℕ) : X.min' hX + k ≤ X.max' hX → X.min' hX + k ∈ X := by
      induction k with
      | zero => exact fun _ => by simpa using X.min'_mem hX
      | succ k ih =>
        intro hk
        rw [Nat.cast_succ, ← add_assoc] at hk ⊢
        exact h _ (ih (by omega)) (by omega)
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hy
    have := hk (y - X.min' hX).toNat
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
    exact this h₂
  have hc := congrArg card hall
  rw [Int.card_Icc] at hc
  have := X.min'_le _ (X.max'_mem hX)
  conv_lhs => rw [hall]
  rw [mem_Icc, hc]
  omega

/- Of the sets of `m ^ 3` sites, only a cube has `3 * m ^ 3 - 3 * m ^ 2` or more adjacent pairs. -/
theorem cube_of_pairs {S : Finset (Site 3)} {m : ℕ} (h : S.card = m ^ 3)
    (he : 3 * m ^ 3 ≤ ∑ i, (pairs S i).card + 3 * m ^ 2) :
    ∃ o, ∀ x, x ∈ S ↔ InCube o m x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : S = ∅ := card_eq_zero.mp (by simpa using h)
    refine ⟨0, fun x => ⟨fun hx => by simp [this] at hx, fun hx => ?_⟩⟩
    have := hx 0
    simp only [Nat.cast_zero, add_zero] at this
    omega
  have hle := pairs_add_lines_le S
  have hl : ∀ i, (lines S i).card = m ^ 2 := by
    rw [Fin.sum_univ_three] at he
    have := hle 0
    have := hle 1
    have := hle 2
    have hlw := loomis_whitney S
    rw [h, ← pow_mul, mul_comm 3 2, pow_mul] at hlw
    obtain ⟨h₀, h₁, h₂⟩ := eq_of_mean (by omega) hlw
    intro i
    fin_cases i
    exacts [h₀, h₁, h₂]
  have htops : ∀ i, (tops S i).card = m ^ 2 := by
    have key : ∀ i, m ^ 3 ≤ (pairs S i).card + m ^ 2 := by
      rw [Fin.sum_univ_three] at he
      have h₀ := hle 0
      have h₁ := hle 1
      have h₂ := hle 2
      rw [hl, h] at h₀ h₁ h₂
      intro i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    intro i
    have h₁ := pairs_add_tops S i
    have h₂ := hle i
    have h₃ := key i
    rw [hl] at h₂
    omega
  -- Two sites of the set can exchange a coordinate.
  have swap (i : Fin 3) {x y : Site 3} (hx : x ∈ S) (hy : y ∈ S) :
      Function.update y i (x i) ∈ S := by
    have hinj : Set.InjOn (fun z : Site 3 => Function.update z i 0)
        (S.filter fun z => z i = x i) := fun z hz w hw hzw => by
      have hz := (mem_filter.mp hz).2
      have hw := (mem_filter.mp hw).2
      rw [← Function.update_eq_self i z, ← Function.update_eq_self i w, hz, hw]
      simpa using congrArg (fun z => Function.update z i (x i)) hzw
    have hsurj := (eq_of_subset_of_card_le (t := lines S i)
      (image_subset_iff.mpr fun z hz => mem_image_of_mem _ (mem_filter.mp hz).1)
      (by rw [card_image_of_injOn hinj, hl, card_layer h hl i (mem_image_of_mem _ hx)]))
    have hy' : Function.update y i 0 ∈ lines S i := mem_image_of_mem _ hy
    rw [← hsurj] at hy'
    obtain ⟨z, hz, hzy⟩ := mem_image.mp hy'
    obtain ⟨hz, hzx⟩ := mem_filter.mp hz
    have := congrArg (fun w : Site 3 => Function.update w i (x i)) hzy
    simp only [Function.update_idem] at this
    rwa [← this, ← hzx, Function.update_eq_self]
  have hne : S.Nonempty := card_pos.mp (by rw [h]; positivity)
  let X (i : Fin 3) := S.image fun x => x i
  have hX (i) : (X i).Nonempty := hne.image _
  have hXm (i) : (X i).card = m := by
    have := card_eq_sum_card_image (fun x : Site 3 => x i) S
    rw [sum_congr rfl fun t ht => card_layer h hl i ht, sum_const, smul_eq_mul, h] at this
    refine Nat.eq_of_mul_eq_mul_right (show 0 < m ^ 2 by positivity) ?_
    rw [← this]; ring
  have hsucc (i) : ∀ t ∈ X i, t < (X i).max' (hX i) → t + 1 ∈ X i := by
    intro t ht hlt
    by_contra hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨y, hy, hymax⟩ := mem_image.mp ((X i).max'_mem (hX i))
    have hinj : Set.InjOn (fun z : Site 3 => Function.update z i 0) (tops S i) := by
      refine card_image_iff.mp (le_antisymm card_image_le ?_)
      rw [htops, ← hl i]
      exact card_le_card (lines_subset S i)
    have h₁ : x ∈ tops S i :=
      mem_filter.mpr ⟨hx, fun h => hn (mem_image.mpr ⟨_, h, by simp [next]⟩)⟩
    have h₂ : Function.update x i (y i) ∈ tops S i := by
      refine mem_filter.mpr ⟨swap i hy hx, fun h => ?_⟩
      have := (X i).le_max' _ (mem_image.mpr ⟨_, h, rfl⟩)
      simp only [next, Function.update_self] at this
      omega
    have := congrFun (hinj h₁ h₂ (by simp)) i
    simp only [Function.update_self] at this
    omega
  refine ⟨fun i => (X i).min' (hX i), fun x => ?_⟩
  have hmem (i) (t : ℤ) := interval (hX i) (hsucc i) t
  simp only [hXm] at hmem
  simp only [InCube, ← hmem]
  refine ⟨fun hx i => mem_image_of_mem _ hx, fun hx => ?_⟩
  obtain ⟨x₀, h₀, e₀⟩ := mem_image.mp (hx 0)
  obtain ⟨x₁, h₁, e₁⟩ := mem_image.mp (hx 1)
  obtain ⟨x₂, h₂, e₂⟩ := mem_image.mp (hx 2)
  convert swap 1 h₁ (swap 2 h₂ h₀) using 1
  funext i
  fin_cases i <;> simp [e₀, e₁, e₂]

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
