/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Possible orders at ten points

Assume the degree is positive, the ratio is strictly below `177/560`, and the bounds
from moving and swapping points hold. Each ordered pair of unequal orders contributes
at least the excess of the sum of squares over the squared degree to the sum of
squared gaps. If every order differs from at least two others, the variance identity
gives a contradiction.

Thus nine orders agree. We bound the common and exceptional orders and check the
remaining integer pairs using the largest degree allowed by the strict inequality.
-/

@[expose] public section

namespace MathlibExt.PlaneInterpolation

private theorem swap_identity (x : Fin 10 → ℤ) (i j : Fin 10) (h : i ≠ j) :
    (∑ a, x a ^ 2) - ∑ a, x a * x (Equiv.swap i j a) = (x i - x j) ^ 2 := by
  have he (a : Fin 10) : x a ^ 2 - x a * x (Equiv.swap i j a) =
      (if a = i then x i ^ 2 - x i * x j else 0) +
      (if a = j then x j ^ 2 - x j * x i else 0) := by
    by_cases hi : a = i
    · subst a
      simp [h]
    by_cases hj : a = j
    · subst a
      simp [h.symm]
    simp [Equiv.swap_apply_def, hi, hj, sq]
  rw [← Finset.sum_sub_distrib]
  simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem variance (x : Fin 10 → ℤ) :
    ∑ i, ∑ j, (x i - x j) ^ 2 = 20 * (∑ i, x i ^ 2) - 2 * (∑ i, x i) ^ 2 := by
  have he (i j : Fin 10) : (x i - x j) ^ 2 = x i ^ 2 + x j ^ 2 - 2 * x i * x j := by ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem nine_equal {x : Fin 10 → ℤ} {d : ℤ}
    (h : 10 * d ^ 2 < (∑ i, x i) ^ 2)
    (hs : ∀ i j, x i ≠ x j → (∑ a, x a * x (Equiv.swap i j a)) ≤ d ^ 2) :
    ∃ k i, ∀ j, j ≠ k → x j = x i := by
  let q := (∑ i, x i ^ 2) - d ^ 2
  let row (i : Fin 10) := ∑ j, (x i - x j) ^ 2
  have hn (i : Fin 10) : 0 ≤ row i := Finset.sum_nonneg fun j _ => sq_nonneg _
  have ht : ∑ i, row i < 20 * q := by
    unfold row q
    rw [variance]
    linarith
  have hq : 0 < q := by
    have := (Finset.sum_nonneg fun i _ => hn i).trans_lt ht
    omega
  obtain ⟨i, hi⟩ : ∃ i, row i < 2 * q := by
    by_contra! hc
    have he := (Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i).trans_lt ht
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
    omega
  let s := Finset.univ.filter fun j => x i ≠ x j
  have hcard : s.card ≤ 1 := by
    have hb : ∑ _j ∈ s, q ≤ row i := by
      unfold s
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro j _
      split
      · rename_i hne
        have hid := swap_identity x i j (ne_of_apply_ne x hne)
        unfold q
        linarith only [hid, hs i j hne]
      · exact sq_nonneg _
    rw [Finset.sum_const, nsmul_eq_mul] at hb
    by_contra! h'
    have hm := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ s.card by omega) hq.le
    exact hi.not_ge (hm.trans hb)
  by_cases h' : s.Nonempty
  · obtain ⟨k, hk⟩ := h'
    exact ⟨k, i, fun j hj => by
      by_contra hn
      exact hj (Finset.card_le_one.mp hcard _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Ne.symm hn⟩) _ hk)⟩
  · refine ⟨i, i, fun j _ => ?_⟩
    by_contra hn
    exact h' ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hn⟩⟩

private theorem size_bounds {d m e : ℤ} (hd : 1 ≤ d) (hm : 0 ≤ m) (he : 0 ≤ e)
    (hr : 560 * d < 177 * (9 * m + e))
    (hm' : 0 < m → 9 * m ^ 2 + e ^ 2 ≤ d ^ 2 + m)
    (he' : 0 < e → 9 * m ^ 2 + e ^ 2 ≤ d ^ 2 + e) :
    0 < m ∧ 0 < e ∧ 9 * m + e ≤ 1011 ∧ m < 112 ∧ e < 112 := by
  have hp : 0 < m := by
    by_contra! hn
    have hv := he' (by omega)
    nlinarith [mul_nonneg (show 0 ≤ e - 1 - d by omega) (show 0 ≤ e - 1 + d by omega)]
  have hq : 0 < e := by
    by_contra! hn
    have hv := hm' hp
    nlinarith [mul_nonneg (show 0 ≤ 3 * m - 1 - d by omega)
      (show 0 ≤ 3 * m - 1 + d by omega)]
  let t := min m e
  let s := 9 * m + e
  let q := 9 * m ^ 2 + e ^ 2
  have ht : 10 * t ≤ s := by omega
  have hu : q ≤ d ^ 2 + t := by
    have := hm' hp
    have := he' hq
    unfold q
    omega
  have hvar : 10 * q - s ^ 2 = 9 * (e - m) ^ 2 := by unfold q s; ring
  have hs : s ^ 2 ≤ 10 * q := by nlinarith [sq_nonneg (e - m)]
  have hsq : (560 * d) ^ 2 < (177 * s) ^ 2 := by
    apply pow_lt_pow_left₀ hr (by omega) (by decide)
  have hs' : s ≤ 1011 := by
    by_contra! hn
    nlinarith only [ht, hu, hs, hsq, mul_pos (show 0 < s by omega)
      (show 0 < 31 * s - 31360 by omega)]
  have heq : (e - m) ^ 2 ≤ 112 := by nlinarith only [ht, hu, hs', hsq, hvar, sq_nonneg s]
  have hab : -10 ≤ e - m ∧ e - m ≤ 10 := by
    constructor
    · by_contra! hl
      nlinarith only [heq, hl, sq_nonneg (e - m + 11)]
    · by_contra! hl
      nlinarith only [heq, hl, sq_nonneg (e - m - 11)]
  exact ⟨hp, hq, hs', by omega, by omega⟩

/-- Triples of inclusive degree bound, common order at nine points, and remaining
order used in the finite interpolation tests. -/
def possibilities : List (ℕ × ℕ × ℕ) :=
  [(6, 2, 1), (3, 1, 1), (22, 7, 7), (41, 13, 13), (60, 19, 19), (79, 25, 25), (139, 44, 44),
    (158, 50, 50), (256, 81, 81)]

private def passes (m e : ℕ) : Bool :=
  let s := 9 * m + e
  let d := (177 * s - 1) / 560
  let q := 9 * m ^ 2 + e ^ 2
  decide (m = 0 ∨ e = 0 ∨ s > 1011 ∨ q > d ^ 2 + min m e ∨
    (m ≠ e ∧ 8 * m ^ 2 + 2 * m * e > d ^ 2)) || possibilities.contains (d, m, e)

private def sweep : ℕ → Bool
  | 0 => true
  | m + 1 => (List.range 112).all (passes m) && sweep m

set_option maxHeartbeats 4000000 in
-- Check the elementary inequalities on the full square of candidate orders.
private theorem checked : sweep 112 = true := by
  decide +kernel

private theorem sweep_spec {n : ℕ} (h : sweep n = true) {m e : ℕ} (hm : m < n) (he : e < 112) :
    passes m e = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sweep, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    rcases Nat.lt_succ_iff.mp hm |>.eq_or_lt with h' | h'
    · subst m
      exact h.1 _ he
    · exact ih h.2 h'

private theorem lookup {d m e : ℕ} (hd : 1 ≤ d)
    (hr : 560 * d < 177 * (9 * m + e))
    (hm : 0 < m → 9 * m ^ 2 + e ^ 2 ≤ d ^ 2 + m)
    (he : 0 < e → 9 * m ^ 2 + e ^ 2 ≤ d ^ 2 + e)
    (hs : m ≠ e → 8 * m ^ 2 + 2 * m * e ≤ d ^ 2) :
    ∃ D, d ≤ D ∧ (D, m, e) ∈ possibilities := by
  obtain ⟨hp, hq, hu, hm', he'⟩ := size_bounds (d := d) (m := m) (e := e)
    (by omega) (by omega) (by omega) (by omega)
    (fun h => by exact_mod_cast hm (by omega)) (fun h => by exact_mod_cast he (by omega))
  let D := (177 * (9 * m + e) - 1) / 560
  have hD : d ≤ D := by omega
  refine ⟨D, hD, ?_⟩
  have h := sweep_spec checked (m := m) (e := e) (by omega) (by omega)
  unfold passes at h
  have hpow := Nat.pow_le_pow_left hD 2
  rw [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  refine h.resolve_left ?_
  rintro (h | h | h | h | ⟨hne, h⟩)
  · omega
  · omega
  · omega
  · have h1 := hm (by omega)
    have h2 := he (by omega)
    change D ^ 2 + min m e < 9 * m ^ 2 + e ^ 2 at h
    omega
  · exact h.not_ge ((hs hne).trans hpow)

private theorem sum_shape {x : Fin 10 → ℕ} {k : Fin 10} {m : ℕ}
    (h : ∀ j, j ≠ k → x j = m) (f : ℕ → ℕ) :
    ∑ j, f (x j) = 9 * f m + f (x k) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  congr 1
  calc
    _ = ∑ _j ∈ Finset.univ.erase k, f m := Finset.sum_congr rfl fun j hj =>
      congrArg f (h j (Finset.mem_erase.mp hj).1)
    _ = _ := by simp [Finset.card_erase_of_mem]

/-- For ten natural orders with sum `s` and positive degree `d`, suppose `560 * d < 177 * s`.
Assume the sum of squares is bounded by `d²` plus any positive order, and swapping any
two unequal orders gives a dot product with the original vector at most `d²`. Then
some `(D, m, e)` in `possibilities` has `d ≤ D`, with order `m` at nine points and
order `e` at the remaining point. -/
theorem possible_orders {x : Fin 10 → ℕ} {d : ℕ} (hd : 1 ≤ d)
    (hr : 560 * d < 177 * ∑ i, x i)
    (hm : ∀ k, 0 < x k → ∑ i, x i ^ 2 ≤ d ^ 2 + x k)
    (hs : ∀ i j, x i ≠ x j → (∑ a, x a * x (Equiv.swap i j a)) ≤ d ^ 2) :
    ∃ (D m e : ℕ) (k : Fin 10), d ≤ D ∧ (D, m, e) ∈ possibilities ∧
      ∀ j, x j = if j = k then e else m := by
  let z (i : Fin 10) := (x i : ℤ)
  have hz (i j : Fin 10) (h : z i ≠ z j) : (∑ a, z a * z (Equiv.swap i j a)) ≤ (d : ℤ) ^ 2 := by
    unfold z
    exact_mod_cast hs i j (fun e => h (congrArg Nat.cast e))
  have hv : 10 * (d : ℤ) ^ 2 < (∑ i, z i) ^ 2 := by
    have h : 560 * (d : ℤ) < 177 * ∑ i, z i := by unfold z; exact_mod_cast hr
    have hh := pow_lt_pow_left₀ h (by omega) (show (2 : ℕ) ≠ 0 by decide)
    nlinarith only [hh, sq_nonneg (d : ℤ)]
  obtain ⟨k, i, h⟩ := nine_equal hv hz
  let m := x i
  let e := x k
  have ha (j : Fin 10) (hjk : j ≠ k) : x j = m := Int.ofNat_inj.mp (h j hjk)
  obtain ⟨l, hl⟩ : ∃ l, l ≠ k := exists_ne k
  have hsum : ∑ j, x j = 9 * m + e := sum_shape ha id
  have hsq : ∑ j, x j ^ 2 = 9 * m ^ 2 + e ^ 2 := sum_shape ha (· ^ 2)
  rw [hsum] at hr
  have hc (h : m ≠ e) : 8 * m ^ 2 + 2 * m * e ≤ d ^ 2 := by
    have hu := hz l k (by unfold z; exact_mod_cast show x l ≠ x k from (ha l hl).symm ▸ h)
    have hw := swap_identity z l k hl
    have hsq' : ∑ j, z j ^ 2 = 9 * (m : ℤ) ^ 2 + (e : ℤ) ^ 2 := by
      unfold z
      exact_mod_cast hsq
    rw [hsq', show z l = m by simp [z, ha l hl], show z k = e from rfl] at hw
    have : 8 * (m : ℤ) ^ 2 + 2 * m * e ≤ (d : ℤ) ^ 2 := by nlinarith only [hw, hu]
    exact_mod_cast this
  obtain ⟨D, hD, hm'⟩ := lookup hd hr
    (fun p => by simpa only [hsq, ha l hl] using hm l ((ha l hl).symm ▸ p))
    (fun p => by simpa only [hsq] using hm k p) hc
  refine ⟨D, m, e, k, hD, hm', fun j => ?_⟩
  split
  · subst j
    rfl
  · exact ha _ ‹_›

end MathlibExt.PlaneInterpolation
