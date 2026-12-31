/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic

/-!
# Items between separators on a line

Items with `s * a i` sites each and `p + 1` separators have disjoint places on a line. No separator
is far from the one with the next number, some separator is near the lower end of the line, and some
separator is near the upper end. Then the items lie in the `p` gaps between the separators. A gap
has no room for more than `t` units of the items, so if the items have `p * t` units in total, every
gap contains exactly `t` units.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

open Finset

/- Item `i` has the places `z i 0, z i 1, …`, and separator `k` has the place `w k`. -/
structure Line (n p t s u : ℕ) (a : ℕ → ℕ) (z : ℕ → ℕ → ℤ) (w : ℕ → ℤ) : Prop where
  pos : ∀ i < n, 0 < a i
  room : ∀ i < n, ∀ j < s * a i, 1 ≤ z i j ∧ z i j ≤ u
  step : ∀ i < n, ∀ j, j + 1 < s * a i → (z i j - z i (j + 1)).natAbs = 1
  inj : ∀ i j i' j', i < n → j < s * a i → i' < n → j' < s * a i' → z i j = z i' j' →
    i = i' ∧ j = j'
  free : ∀ i < n, ∀ j < s * a i, ∀ k ≤ p, z i j ≠ w k
  distinct : ∀ k k', k ≤ p → k' ≤ p → w k = w k' → k = k'
  near : ∀ k < p, (w k - w (k + 1)).natAbs ≤ s * t + s - 2
  low : ∃ k ≤ p, w k ≤ s
  high : ∃ k ≤ p, u + 1 ≤ w k + s
  total : ∑ i ∈ range n, a i = p * t

namespace Line

variable {n p t s u : ℕ} {a : ℕ → ℕ} {z : ℕ → ℕ → ℤ} {w : ℕ → ℤ}

/- An item lies on one side of a separator. -/
private theorem side (h : Line n p t s u a z w) {i k : ℕ} (hi : i < n) (hk : k ≤ p) :
    (w k < z i 0 → ∀ j < s * a i, w k < z i j) ∧ (z i 0 < w k → ∀ j < s * a i, z i j < w k) := by
  constructor <;> intro h₀ j <;> induction j with
  | zero => exact fun _ => h₀
  | succ j ih =>
    intro hj
    have := ih (by omega)
    have := h.step i hi j hj
    have := h.free i hi _ hj k hk
    omega

/- Items between the places `x` and `y` have together at most as many sites as there are places
between `x` and `y`. -/
private theorem size_le (h : Line n p t s u a z w) {I : Finset ℕ} (hI : ∀ i ∈ I, i < n) {x y : ℤ}
    (hz : ∀ i ∈ I, ∀ j < s * a i, x < z i j ∧ z i j < y) :
    s * ∑ i ∈ I, a i ≤ (y - x - 1).toNat := by
  rw [mul_sum, ← Int.card_Ioo, ← sum_congr rfl fun i _ => card_range (s * a i), ← card_sigma]
  refine card_le_card_of_injOn (fun q => z q.1 q.2) (fun q hq => ?_) fun q hq r hr hqr => ?_
  · obtain ⟨hq₁, hq₂⟩ := mem_sigma.mp hq
    exact mem_Ioo.mpr (hz _ hq₁ _ (mem_range.mp hq₂))
  · obtain ⟨hq₁, hq₂⟩ := mem_sigma.mp hq
    obtain ⟨hr₁, hr₂⟩ := mem_sigma.mp hr
    obtain ⟨h₁, h₂⟩ := h.inj _ _ _ _ (hI _ hq₁) (mem_range.mp hq₂) (hI _ hr₁) (mem_range.mp hr₂) hqr
    exact Sigma.ext h₁ (heq_of_eq h₂)

/- The items can be divided into `p` groups of `t` units each: the gaps between the separators. -/
theorem packs (h : Line n p t s u a z w) (hs : 2 ≤ s) : ∃ g : ℕ → ℕ, (∀ i < n, g i < p) ∧
    ∀ b < p, ∑ i ∈ (range n).filter (g · = b), a i = t := by
  classical
  have big {i : ℕ} (hi : i < n) {x y : ℤ} (hz : ∀ j < s * a i, x < z i j ∧ z i j < y) :
      (s : ℤ) < y - x := by
    have := h.size_le (I := {i}) (by simpa using hi) (by simpa using hz)
    rw [sum_singleton] at this
    have : s ≤ s * a i := Nat.le_mul_of_pos_right s (h.pos i hi)
    omega
  have first {i : ℕ} (hi : i < n) : 0 < s * a i := Nat.mul_pos (by omega) (h.pos i hi)
  -- The highest separator below an item.
  have hkey (i : ℕ) (hi : i < n) : ∃ k ≤ p, w k < z i 0 ∧ ∀ l ≤ p, w l < z i 0 → w l ≤ w k := by
    obtain ⟨l, hl, hlow⟩ := h.low
    have hli : w l < z i 0 := by
      rcases lt_trichotomy (w l) (z i 0) with h₁ | h₁ | h₁
      · exact h₁
      · exact (h.free i hi 0 (first hi) l hl h₁.symm).elim
      · have := big hi (x := 0) (y := w l) fun j hj =>
          ⟨by have := (h.room i hi j hj).1; omega, (h.side hi hl).2 h₁ j hj⟩
        omega
    obtain ⟨k, hk, hmax⟩ := exists_max_image ((range (p + 1)).filter fun l => w l < z i 0) w
      ⟨l, mem_filter.mpr ⟨mem_range.mpr (by omega), hli⟩⟩
    obtain ⟨hk₁, hk₂⟩ := mem_filter.mp hk
    exact ⟨k, Nat.lt_succ_iff.mp (mem_range.mp hk₁), hk₂, fun l hl hli =>
      hmax l (mem_filter.mpr ⟨mem_range.mpr (by omega), hli⟩)⟩
  choose! key hkp hkz hkm using hkey
  -- The highest separator of all has no item above it.
  obtain ⟨m, hm, htop⟩ := exists_max_image (range (p + 1)) w ⟨0, by simp⟩
  have hmp : m ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hkey_ne (i : ℕ) (hi : i < n) : key i ≠ m := by
    intro he
    obtain ⟨l, hl, hhigh⟩ := h.high
    have := htop l (mem_range.mpr (by omega))
    have := big hi (x := w m) (y := u + 1) fun j hj =>
      ⟨(h.side hi hmp).1 (he ▸ hkz i hi) j hj, by have := (h.room i hi j hj).2; omega⟩
    omega
  let K := (range (p + 1)).erase m
  have hK : K.card = p := by rw [card_erase_of_mem hm, card_range]; omega
  have hkeyK (i : ℕ) (hi : i < n) : key i ∈ K :=
    mem_erase.mpr ⟨hkey_ne i hi, mem_range.mpr (Nat.lt_succ_iff.mpr (hkp i hi))⟩
  -- Some step from one separator to the next leads over the gap above the separator `k`.
  have next (k : ℕ) (hk : k ∈ K) : ∃ l ≤ p, w k < w l ∧ w l ≤ w k + (s * t + s - 2 : ℕ) := by
    obtain ⟨hkm, hk⟩ := mem_erase.mp hk
    have hk := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hlt : w k < w m := lt_of_le_of_ne (htop k (mem_range.mpr (by omega)))
      fun he => hkm (h.distinct _ _ hk hmp he)
    by_contra! hno
    have up (l : ℕ) : k + l ≤ p → w (k + l) ≤ w k := by
      induction l with
      | zero => simp
      | succ l ih =>
        intro hl
        have h₁ := ih (by omega)
        have h₂ := h.near (k + l) (by omega)
        by_contra! h₃
        have := hno _ hl h₃
        rw [← add_assoc] at this
        omega
    have down (l : ℕ) : l ≤ k → w (k - l) ≤ w k := by
      induction l with
      | zero => simp
      | succ l ih =>
        intro hl
        have h₁ := ih (by omega)
        have h₂ := h.near (k - (l + 1)) (by omega)
        rw [show k - (l + 1) + 1 = k - l by omega] at h₂
        by_contra! h₃
        have := hno _ (by omega) h₃
        omega
    rcases le_total k m with hle | hle
    · have := up (m - k) (by omega)
      rw [show k + (m - k) = m by omega] at this
      omega
    · have := down (k - m) (by omega)
      rw [show k - (k - m) = m by omega] at this
      omega
  have cap (k : ℕ) (hk : k ∈ K) : ∑ i ∈ (range n).filter (key · = k), a i ≤ t := by
    obtain ⟨l, hl, hkl, hle⟩ := next k hk
    have := h.size_le (I := (range n).filter (key · = k))
      (fun i hi => mem_range.mp (mem_filter.mp hi).1) (x := w k) (y := w l) fun i hi j hj => by
        obtain ⟨hin, rfl⟩ := mem_filter.mp hi
        have hin := mem_range.mp hin
        refine ⟨(h.side hin (hkp i hin)).1 (hkz i hin) j hj, (h.side hin hl).2 ?_ j hj⟩
        refine lt_of_le_of_ne (not_lt.mp fun hlt => ?_) (h.free i hin 0 (first hin) l hl)
        have := hkm i hin l hl hlt
        omega
    by_contra! hlt
    have := Nat.mul_le_mul_left s (show t + 1 ≤ _ from hlt)
    rw [Nat.mul_succ] at this
    omega
  have hsum : ∑ k ∈ K, ∑ i ∈ (range n).filter (key · = k), a i = ∑ k ∈ K, t := by
    rw [sum_fiberwise_of_maps_to (fun i hi => hkeyK i (mem_range.mp hi)), h.total, sum_const, hK,
      smul_eq_mul]
  have heq := (sum_eq_sum_iff_of_le cap).mp hsum
  let e := K.equivFinOfCardEq hK
  refine ⟨fun i => if hi : key i ∈ K then e ⟨key i, hi⟩ else 0, fun i hi => ?_, fun b hb => ?_⟩
  · simp only [hkeyK i hi, dite_true]
    exact (e _).2
  · rw [← heq _ (e.symm ⟨b, hb⟩).2]
    refine sum_congr (filter_congr fun i hi => ?_) fun _ _ => rfl
    have hi := hkeyK i (mem_range.mp hi)
    simp only [hi, dite_true]
    rw [← Fin.ext_iff (a := e ⟨key i, hi⟩) (b := ⟨b, hb⟩), ← Equiv.eq_symm_apply, Subtype.ext_iff]

end Line

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
