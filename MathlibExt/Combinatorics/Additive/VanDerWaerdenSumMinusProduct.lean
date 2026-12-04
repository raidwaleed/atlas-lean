/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.Combinatorics.Additive.VanDerWaerdenSymmetricFunctions

import Mathlib.Combinatorics.HalesJewett
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.VanDerWaerdenAP

/-!
# Sum-minus-product vanishing modulo prime powers

Over `ZMod (p ^ k)` with `p` prime and `0 < k`, the sum-minus-product family `F_{-1}`
sending a block `(b_1, ..., b_l)` to `∑ i, b i - ∏ i, b i` is vanishing:

- If a sequence contains a long enough window of units, van der Waerden's theorem on a
  coloring by prefix sums, prefix products, and bounded lookahead yields `m` consecutive
  blocks `[t_j + j, t_{j+1} + j + 1)` where the initial segment of length `d` has sum `0`
  and product `1`, so appending one entry makes sum and product coincide.
- Otherwise every window of fixed length contains a multiple of `p`, so every sufficiently
  long block has product `0`, and a monochromatic arithmetic progression of prefix sums
  yields `m` consecutive blocks of equal length with zero sum and zero product.

## References

* Arie Bialostocki and Vladyslav Oles, *On Generalizing the Van Der Waerden Theorem to Some
  Symmetric Functions*, INTEGERS 26 (2026), Article A25, Theorem 4.
-/

@[expose] public section

namespace MetaMathlibExt
namespace sumAddMulProd_neg_one_prime_pow

private def segSum {n : ℕ} (a : ℕ → ZMod n) (s l : ℕ) : ZMod n :=
  ∑ i ∈ Finset.range l, a (s + i)

private def segProd {n : ℕ} (a : ℕ → ZMod n) (s l : ℕ) : ZMod n :=
  ∏ i ∈ Finset.range l, a (s + i)

private theorem segSum_add {n : ℕ} (a : ℕ → ZMod n) (s l r : ℕ) :
    segSum a s (l + r) = segSum a s l + segSum a (s + l) r := by
  simp [segSum, Finset.sum_range_add, Nat.add_assoc]

private theorem segProd_add {n : ℕ} (a : ℕ → ZMod n) (s l r : ℕ) :
    segProd a s (l + r) = segProd a s l * segProd a (s + l) r := by
  simp [segProd, Finset.prod_range_add, Nat.add_assoc]

private theorem segSum_succ {n : ℕ} (a : ℕ → ZMod n) (s l : ℕ) :
    segSum a s (l + 1) = segSum a s l + a (s + l) := by
  simp [segSum, Finset.sum_range_succ]

private theorem segProd_succ {n : ℕ} (a : ℕ → ZMod n) (s l : ℕ) :
    segProd a s (l + 1) = segProd a s l * a (s + l) := by
  simp [segProd, Finset.prod_range_succ]

private theorem family_neg_one_eq {n : ℕ} (a : ℕ → ZMod n) (s l : ℕ) :
    sumAddMulProdFamily (-1) l (fun i => a (s + i)) = segSum a s l - segProd a s l := by
  unfold sumAddMulProdFamily segSum segProd
  rw [Fin.sum_univ_eq_sum_range (fun i => a (s + i)),
    Fin.prod_univ_eq_prod_range (fun i => a (s + i)), neg_one_mul, ← sub_eq_add_neg]

private theorem mono_ap_prefix (κ : Type) [Finite κ] [Nonempty κ] (m : ℕ) :
    ∃ N, ∀ c : ℕ → κ, ∃ s d, 0 < d ∧ s + m * d ≤ N ∧
      ∀ j ≤ m, c (s + j * d) = c s := by
  let _ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  obtain ⟨N, hN⟩ := vanDerWaerden (Fintype.card κ) (m + 1) Fintype.card_pos (by omega)
  refine ⟨N, fun c => ?_⟩
  obtain ⟨s, d, hs, hd, hbound, hmono⟩ := hN (fun k => e (c k.val))
  simp only [Nat.add_sub_cancel] at hbound
  refine ⟨s, d, hd, hbound, fun j hj => e.injective (hmono j (by omega) (by omega) ?_ ?_)⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_right d hj) s).trans hbound
  · exact ⟨hs, (Nat.le_add_right s (m * d)).trans hbound⟩

-- Shift block `j` by `j` so the first `d` entries have sum `0` and product `1`;
-- adding the `(d + 1)`-st entry makes sum and product equal.
private theorem vanishing_of_unit_window {n m N : ℕ} (a : ℕ → ZMod n) (u : ℕ)
    (hN : ∀ c : ℕ → ZMod n × ZMod n × (Fin m → ZMod n),
      ∃ s d, 0 < d ∧ s + m * d ≤ N ∧ ∀ j ≤ m, c (s + j * d) = c s)
    (hu : ∀ i < N + m, IsUnit (a (u + i))) :
    ∃ l, 1 < l ∧ ∃ s, ∀ j < m,
      sumAddMulProdFamily (-1) l (fun i => a (s + j * l + i)) = 0 := by
  let b (i : ℕ) := a (u + i)
  let c (k : ℕ) := (segSum b 0 k, segProd b 0 k, fun i : Fin m => b (k + i))
  obtain ⟨s, d, hd, hbound, hmono⟩ := hN c
  refine ⟨d + 1, by omega, u + s, fun j hj => ?_⟩
  let t (r : ℕ) := s + r * d
  have hstart : u + s + j * (d + 1) = u + (t j + j) := by
    dsimp [t]
    ring
  rw [hstart]
  have hcolor : c (t j) = c (t (j + 1)) :=
    (hmono j hj.le).trans (hmono (j + 1) hj).symm
  have hS : segSum b 0 (t j) = segSum b 0 (t (j + 1)) := by
    simpa only [c] using congrArg Prod.fst hcolor
  have hP : segProd b 0 (t j) = segProd b 0 (t (j + 1)) := by
    simpa only [c] using congrArg (fun x => x.2.1) hcolor
  have htail (i : ℕ) (hi : i < j) : b (t j + i) = b (t (j + 1) + i) := by
    let i' : Fin m := ⟨i, hi.trans hj⟩
    simpa only [c] using congrFun (congrArg (fun x => x.2.2) hcolor) i'
  have hend : t (j + 1) + j = t j + j + d := by
    dsimp [t]
    ring
  have hsum : segSum b (t j + j) d = 0 := by
    have heq : segSum b 0 (t j + j) = segSum b 0 (t j + j + d) := by
      rw [← hend, segSum_add b 0 (t j) j, segSum_add b 0 (t (j + 1)) j,
        hS, zero_add, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun i hi => htail i (Finset.mem_range.mp hi)
    rw [segSum_add b 0 (t j + j) d, zero_add] at heq
    exact add_left_cancel (heq.symm.trans (add_zero _).symm)
  have hunit : IsUnit (segProd b 0 (t j + j)) := by
    unfold segProd
    rw [IsUnit.prod_iff]
    intro i hi
    rw [Finset.mem_range] at hi
    have hlt : t j + j < N + m := by
      dsimp [t]
      have : j * d ≤ m * d := Nat.mul_le_mul_right d hj.le
      omega
    simpa only [b, zero_add] using hu i (hi.trans hlt)
  have hprod : segProd b (t j + j) d = 1 := by
    have heq : segProd b 0 (t j + j) = segProd b 0 (t j + j + d) := by
      rw [← hend, segProd_add b 0 (t j) j, segProd_add b 0 (t (j + 1)) j,
        hP, zero_add, zero_add]
      congr 1
      exact Finset.prod_congr rfl fun i hi => htail i (Finset.mem_range.mp hi)
    rw [segProd_add b 0 (t j + j) d, zero_add] at heq
    exact (hunit.mul_left_cancel ((mul_one _).trans heq)).symm
  have hfn : (fun i : Fin (d + 1) => a (u + (t j + j) + i)) =
      (fun i : Fin (d + 1) => b (t j + j + i)) := by
    funext i
    simp only [b, Nat.add_assoc]
  rw [hfn, family_neg_one_eq, segSum_succ, segProd_succ, hsum, hprod, zero_add, one_mul, sub_self]

private theorem prime_dvd_of_not_isUnit {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (x : ZMod (p ^ k)) (hx : ¬ IsUnit x) : (p : ZMod (p ^ k)) ∣ x := by
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have hdvd : p ∣ x.val := by
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow hp hk, not_not] at hx
    exact hx
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨(q : ZMod (p ^ k)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hq, Nat.cast_mul]

private theorem vanishing_of_nonunit_windows {p k m W : ℕ} (hp : p.Prime) (hk : 0 < k)
    (a : ℕ → ZMod (p ^ k)) (hw : ∀ s, ∃ i < W, ¬ IsUnit (a (s + i))) :
    ∃ l, 1 < l ∧ ∃ s, ∀ j < m,
      sumAddMulProdFamily (-1) l (fun i => a (s + j * l + i)) = 0 := by
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  have hdvdWindow (s : ℕ) : (p : ZMod (p ^ k)) ∣ segProd a s W := by
    obtain ⟨i, hi, hne⟩ := hw s
    have hpi : (p : ZMod (p ^ k)) ∣ a (s + i) := prime_dvd_of_not_isUnit hp hk _ hne
    have hmem : a (s + i) ∣ segProd a s W := by
      unfold segProd
      exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
    exact hpi.trans hmem
  have hdvdMul (t s : ℕ) : (p : ZMod (p ^ k)) ^ t ∣ segProd a s (t * W) := by
    induction t generalizing s with
    | zero => simp [segProd]
    | succ t ih =>
      rw [Nat.succ_mul, segProd_add, pow_succ]
      exact mul_dvd_mul (ih s) (hdvdWindow (s + t * W))
  have hzero (s l : ℕ) (hl : k * W ≤ l) : segProd a s l = 0 := by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hl
    have hkzero : (p : ZMod (p ^ k)) ^ k = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    have hdiv : (0 : ZMod (p ^ k)) ∣ segProd a s (k * W) := by
      simpa only [hkzero] using hdvdMul k s
    rw [segProd_add, zero_dvd_iff.mp hdiv, zero_mul]
  let L := k * W + 2
  obtain ⟨d, hd, s, c, hc⟩ := Combinatorics.exists_mono_homothetic_copy
    (Finset.range (m + 1)) (fun t => segSum a 0 (t * L))
  have hmono (j : ℕ) (hj : j ≤ m) : segSum a 0 (s * L + j * (d * L)) = c := by
    simpa [nsmul_eq_mul, Nat.add_mul, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm,
      Nat.add_comm] using hc j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hL : L ≤ d * L := by
    simpa using Nat.mul_le_mul_right L (Nat.one_le_iff_ne_zero.mpr hd.ne')
  have hLtwo : 1 < L := by dsimp [L]; omega
  have hkW : k * W ≤ L := by dsimp [L]; omega
  refine ⟨d * L, hLtwo.trans_le hL, s * L, fun j hj => ?_⟩
  have hsum := hmono (j + 1) hj
  rw [Nat.succ_mul, ← Nat.add_assoc, segSum_add, zero_add, hmono j hj.le] at hsum
  have hz : segSum a (s * L + j * (d * L)) (d * L) = 0 :=
    add_left_cancel (hsum.trans (add_zero _).symm)
  rw [family_neg_one_eq, hz, hzero _ _ (hkW.trans hL), sub_self]

end sumAddMulProd_neg_one_prime_pow

open sumAddMulProd_neg_one_prime_pow in
/-- **The sum-minus-product family is vanishing modulo prime powers.** Let $p$ be a prime,
$k > 0$ and $n = p^k$, and let $F_{-1}$ be the family over $\mathbb{Z}/n\mathbb{Z}$ sending a
block $(b_1, \dots, b_l)$ to $\sum_i b_i - \prod_i b_i$. Then $F_{-1}$ is vanishing.

Source: Arie Bialostocki and Vladyslav Oles, *On Generalizing the Van Der Waerden Theorem
to Some Symmetric Functions*, INTEGERS 26 (2026), Article A25, Theorem 4
(`integers-2026-A25-thm-4`). -/
public theorem isVanishingFamily_sumAddMulProd_neg_one_prime_pow {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k) :
    IsVanishingFamily (sumAddMulProdFamily (-1 : ZMod (p ^ k))) := by
  classical
  intro m _ a
  have : NeZero (p ^ k) := ⟨(Nat.pow_pos hp.pos).ne'⟩
  obtain ⟨N, hN⟩ := mono_ap_prefix (ZMod (p ^ k) × ZMod (p ^ k) × (Fin m → ZMod (p ^ k))) m
  by_cases hex : ∃ u, ∀ i < N + m, IsUnit (a (u + i))
  · obtain ⟨u, hu⟩ := hex
    exact vanishing_of_unit_window a u hN hu
  · push Not at hex
    exact vanishing_of_nonunit_windows hp hk a hex

end MetaMathlibExt
