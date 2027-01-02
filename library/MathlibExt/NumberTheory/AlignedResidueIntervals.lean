/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sieving half the residues modulo large primes (Erdős Problem 1202)

Erdős Problem 1202: let `ε, η > 0`. Is there `k` such that, given any `k` primes `p₁ < ⋯ < p_k <
n^{1-ε}`, each with a set `Aᵢ` of `(pᵢ - 1)/2` residue classes modulo `pᵢ`, the number of `m ≤ n`
with `m ∉ Aᵢ (mod pᵢ)` for all `i` is at most `ε n`?
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace MathlibExt.NumberTheory.HalfResidueSieveLargePrimesErdosProblem1202Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1202, https://www.erdosproblems.com/1202 (status
SOLVED). UnsolvedMath record UM-30007243 (`EP-1202`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The source's statement (on erdosproblems.com and in the record alike) introduces `η` but never uses
it; the target keeps the stated bound `ε n`, so the same `ε` bounds the primes and the survivors.
The presumably intended two-parameter question (at most `η n` survivors, for all `ε, η > 0`) implies
this one by taking `η = ε`, so this refutation refutes it as well; B. Green's version (Problem 44:
`k = 1000`, primes below `N^{9/10}`, at most `N/10` survivors) has `ε = η = 1/10`. `m` ranges over
`1 ≤ m ≤ n`. Compared with the formal-conjectures statement `ErdosProblems/1202.lean` (equivalent;
no code imported).

This proof makes no claim of independence or priority.
-/

/-- Erdős Problem 1202 (as stated, with the same `ε` in the prime range and in the conclusion):
for every `ε > 0` there is `k` such that for every `n`, all primes `p₁ < ⋯ < p_k < n^{1-ε}` and
all sets `Aᵢ` of `(pᵢ - 1)/2` residue classes modulo `pᵢ`, at most `ε n` integers `m ∈ [1, n]`
avoid every `Aᵢ` modulo `pᵢ`. -/
def halfResidueSieveLeavesFew : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ (n : ℕ) (p : Fin k → ℕ) (A : (i : Fin k) → Finset (ZMod (p i))),
    (∀ i, (p i).Prime) → StrictMono p → (∀ i, (p i : ℝ) < (n : ℝ) ^ (1 - ε)) →
      (∀ i, (A i).card = (p i - 1) / 2) →
        (((Finset.Icc 1 n).filter fun m => ∀ i, (m : ZMod (p i)) ∉ A i).card : ℝ) ≤ ε * n

-- This proof is our own argument and does not follow the construction recorded below.
-- Chebyshev's lower bound gives enough primes to fill one short interval even after
-- we discard the small primes. No estimate for primes in a prescribed interval is needed.
private theorem many_primes (T : ℕ) (hT : 100 ≤ T) :
    3 * T ^ 6 < (Nat.primesLE (T ^ 8)).card := by
  rw [Nat.primesLE_card_eq_primeCounting]
  have hT' : (100 : ℝ) ≤ T := by exact_mod_cast hT
  have hp : (0 : ℝ) < T := by linarith
  have h4 : 4 ≤ T ^ 8 := by
    exact (show 4 ≤ 100 ^ 8 by decide).trans (Nat.pow_le_pow_left hT _)
  have h1 : (1 : ℝ) < ↑(T ^ 8 : ℕ) := by exact_mod_cast (show 1 < T ^ 8 by omega)
  suffices (3 : ℝ) * (T : ℝ) ^ 6 < ((T ^ 8).primeCounting : ℝ) by exact_mod_cast this
  apply lt_of_lt_of_le _ (Chebyshev.pi_ge_of_four_le h4)
  rw [lt_div_iff₀ (Real.log_pos h1), Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by
    simpa using (show (1 : ℝ) / 2 = 1 - 2⁻¹ by norm_num).trans_le
      (Real.one_sub_inv_le_log_of_pos (by norm_num))
  calc
    _ ≤ 3 * (T : ℝ) ^ 6 * (8 * T) := by
      gcongr
      exact (Real.log_le_sub_one_of_pos hp).trans (by linarith)
    _ < (T : ℝ) ^ 8 * (1 / 2) := by
      nlinarith only [mul_pos (show (0 : ℝ) < (T : ℝ) - 48 by linarith) (pow_pos hp 7)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

private theorem prime_cluster (k T : ℕ) (hk : k ≤ T) (hT : 100 ≤ T) :
    ∃ (U : ℕ) (p : Fin k → ℕ), T ^ 6 ≤ U ∧ U < T ^ 9 ∧ StrictMono p ∧
      ∀ i, (p i).Prime ∧ p i ≤ U ∧ U ≤ p i + T ^ 4 := by
  let s := Nat.primesLE (T ^ 8) \ Finset.range (T ^ 6)
  have ht : 1 < T := by omega
  have hD : 0 < T ^ 4 := pow_pos (by omega) _
  have hs : 2 * T ^ 6 < s.card := by
    have h := Finset.le_card_sdiff (Finset.range (T ^ 6)) (Nat.primesLE (T ^ 8))
    rw [Finset.card_range] at h
    exact lt_of_lt_of_le (by have := many_primes T hT; omega) h
  have hm (x : ℕ) (hx : x ∈ s) : x / T ^ 4 ∈ Finset.range (T ^ 4 + 1) := by
    have h := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hx).1).1
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hD]
    nlinarith
  have hcard : (Finset.range (T ^ 4 + 1)).card * k < s.card := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt ((Nat.mul_le_mul_left _ hk).trans ?_) hs
    nlinarith [Nat.pow_le_pow_right ht.le (show 5 ≤ 6 by decide),
      Nat.pow_le_pow_right ht.le (show 1 ≤ 6 by decide)]
  obtain ⟨b, hb, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm hcard
  let U := (b + 1) * T ^ 4
  let F := s.filter fun x => x / T ^ 4 = b
  have info (x : ℕ) (hx : x ∈ F) : x.Prime ∧ T ^ 6 ≤ x ∧ x ≤ U ∧ U ≤ x + T ^ 4 := by
    obtain ⟨hsx, hbx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.mp hsx
    refine ⟨(Nat.mem_primesLE.mp hx₁).2, Nat.le_of_not_gt (mt Finset.mem_range.mpr hx₂), ?_⟩
    unfold U
    rw [← hbx, Nat.add_mul, one_mul]
    have hm' := Nat.div_mul_le_self x (T ^ 4)
    have hu := Nat.lt_mul_div_succ x hD
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (T ^ 4)] at hu
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hc)
  obtain ⟨S, hS, hsize⟩ := Finset.exists_subset_card_eq hc.le
  refine ⟨U, S.orderEmbOfFin hsize, (info x hx).2.1.trans (info x hx).2.2.1, ?_,
    (S.orderEmbOfFin hsize).strictMono, fun i => ?_⟩
  · have hb' := Finset.mem_range.mp hb
    unfold U
    have h₁ := Nat.mul_le_mul_right (T ^ 4) (show b + 1 ≤ T ^ 4 + 1 by omega)
    have h₂ := Nat.pow_le_pow_right ht.le (show 4 ≤ 8 by decide)
    nlinarith [Nat.mul_le_mul_right (T ^ 8) hT, pow_pos (by omega : 0 < T) 8]
  · have h := info _ (hS (S.orderEmbOfFin_mem hsize i))
    exact ⟨h.1, h.2.2⟩

/--
Resolved false: erdosproblems.com/1202 accepts the construction of Price (with GPT-5.4 Pro): for
every `c > 0` and all sufficiently large `n`, if `(n log n)^{1/2} < m ≤ n`,
there are `k ≫_c m²/(n log n)` primes in `(m, 2m]`, with the
`Aᵢ` intervals of residues, leaving at least `(1/2 - c) n` integers of `[1, n]`. Taking
`m = ⌊n^{1-ε}/3⌋` with `0 < ε < 1/2`, so that `2m < n^{1-ε}`, this exceeds any fixed `k`
for large `n` (keeping only `k` of the primes leaves more
survivors), while the survivors exceed `ε n` when `ε < 1/2 - c`. Source: T. F. Bloom, Erdős
Problems, Problem #1202, https://www.erdosproblems.com/1202 (status SOLVED); resolution: L. Price
(with GPT-5.4 Pro), construction posted on Overleaf and recorded on erdosproblems.com/1202; the
problem is Problem 44 of B. Green, 100 open problems, erdosproblems.com/1202: for every c > 0 and
all sufficiently large n, if (n log n)^{1/2} < m ≤ n,
there are k ≫_c m²/(n log n) primes m < p₁ < ⋯ < p_k ≤ 2m with intervals Aᵢ of (pᵢ
- 1)/2 residues leaving at least (1/2 - c) n survivors in [1, n],
https://www.overleaf.com/read/qyhdmrchqnvb.
-/
theorem halfResidueSieveLeavesFew_refuted : ¬ halfResidueSieveLeavesFew := by
  intro h
  obtain ⟨k, hk⟩ := h (1 / 10) (by norm_num)
  let T := k + 100
  have hT : 100 ≤ T := by unfold T; omega
  have ht : 0 < T := by omega
  obtain ⟨U, p, hlo, hhi, hmono, hp⟩ := prime_cluster k T (by unfold T; omega) hT
  have hU : 100 ≤ U := (show 100 ≤ 100 ^ 6 by decide).trans
    ((Nat.pow_le_pow_left hT 6).trans hlo)
  have hu : 0 < U := by omega
  have hprime (i : Fin k) := (hp i).1
  have hsize (i : Fin k) : (p i : ℝ) < (↑(T * U) : ℝ) ^ (1 - (1 : ℝ) / 10) := by
    apply lt_of_pow_lt_pow_left₀ 10 (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity),
      show (1 - (1 : ℝ) / 10) * (↑(10 : ℕ) : ℝ) = ↑(9 : ℕ) by norm_num, Real.rpow_natCast]
    have hn : p i ^ 10 < (T * U) ^ 9 := by
      refine lt_of_le_of_lt (Nat.pow_le_pow_left (hp i).2.1 10) ?_
      rw [pow_succ' U 9, mul_pow]
      exact Nat.mul_lt_mul_of_pos_right hhi (pow_pos hu 9)
    exact_mod_cast hn
  -- Remove residues from the top of each range.
  let A (i : Fin k) := (Finset.range ((p i - 1) / 2)).image fun j =>
    ((p i - 1 - j : ℕ) : ZMod (p i))
  have hA (i : Fin k) : (A i).card = (p i - 1) / 2 := by
    unfold A
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro x hx y hy hxy
    have hx' := Finset.mem_range.mp hx
    have hy' := Finset.mem_range.mp hy
    have e := congrArg ZMod.val hxy
    dsimp only at e
    rw [ZMod.val_natCast_of_lt (by omega : p i - 1 - x < p i),
      ZMod.val_natCast_of_lt (by omega : p i - 1 - y < p i)] at e
    omega
  let S := (Finset.Icc 1 (T * U)).filter fun m => ∀ i, (m : ZMod (p i)) ∉ A i
  have upper : (S.card : ℝ) ≤ 1 / 10 * ↑(T * U) := hk (T * U) p A hprime hmono hsize hA
  -- In each block of length U the first quarter survives all sieves at once.
  let R := Finset.range T ×ˢ Finset.range (U / 4)
  let f (w : ℕ × ℕ) := w.1 * U + (w.2 + 1)
  have hin : Set.MapsTo f R S := by
    rintro ⟨q, r⟩ hw
    obtain ⟨hq, hr⟩ := Finset.mem_product.mp hw
    have hq' : q < T := Finset.mem_range.mp hq
    have hr' : r < U / 4 := Finset.mem_range.mp hr
    change q * U + (r + 1) ∈ S
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · have := Nat.mul_le_mul_right U (show q + 1 ≤ T from hq')
      rw [Nat.add_mul, one_mul] at this
      omega
    intro i hi
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
    have hj' := Finset.mem_range.mp hj
    have h₁ := (hp i).2.1
    have h₂ := (hp i).2.2
    have hb : 8 * (q * (U - p i)) ≤ U := by
      have h₃ := Nat.mul_le_mul hq'.le (show U - p i ≤ T ^ 4 by omega)
      calc
        _ ≤ 8 * (T * T ^ 4) := Nat.mul_le_mul_left _ h₃
        _ ≤ T ^ 6 := by
          rw [← pow_succ', pow_succ' T 5]
          exact Nat.mul_le_mul_right _ (by omega)
        _ ≤ U := hlo
    have hpU : 8 * T ^ 4 ≤ U := by
      have h₄ := Nat.pow_le_pow_right (show 1 ≤ T by omega) (show 4 ≤ 5 by decide)
      apply le_trans (Nat.mul_le_mul_left 8 h₄)
      apply le_trans _ hlo
      rw [pow_succ' T 5]
      exact Nat.mul_le_mul_right _ (by omega)
    let w := q * (U - p i) + (r + 1)
    have hw' : 2 * w < p i := by unfold w; omega
    have hd : q * U + (r + 1) = q * p i + w := by
      unfold w
      rw [← Nat.add_assoc (q * p i), ← Nat.mul_add, Nat.add_sub_of_le h₁]
    rw [hd, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add] at he
    have e := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : p i - 1 - j < p i),
      ZMod.val_natCast_of_lt (by omega : w < p i)] at e
    omega
  have hinj : Set.InjOn f R := by
    rintro ⟨q, r⟩ h ⟨q', r'⟩ h' he
    have hr : r < U / 4 := Finset.mem_range.mp (Finset.mem_product.mp h).2
    have hr' : r' < U / 4 := Finset.mem_range.mp (Finset.mem_product.mp h').2
    change q * U + (r + 1) = q' * U + (r' + 1) at he
    have hmod := congrArg (· % U) he
    rw [Nat.mul_comm q U, Nat.mul_comm q' U, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega : r + 1 < U),
      Nat.mod_eq_of_lt (by omega : r' + 1 < U)] at hmod
    have heq : q = q' := Nat.eq_of_mul_eq_mul_right hu (by omega)
    exact Prod.ext heq (show r = r' by omega)
  have lower : T * (U / 4) ≤ S.card := by
    simpa only [R, Finset.card_product, Finset.card_range] using
      Finset.card_le_card_of_injOn f hin hinj
  have strict : T * U < 10 * S.card := by
    have h₁ := Nat.mul_lt_mul_of_pos_left (show U < 10 * (U / 4) by omega) ht
    nlinarith
  have strict' : (↑(T * U) : ℝ) < 10 * S.card := by exact_mod_cast strict
  linarith

end MathlibExt.NumberTheory.HalfResidueSieveLargePrimesErdosProblem1202Wanted
