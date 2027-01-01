/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeCode
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

open Finset Module

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

-- A row is distinguished from all preceding rows by changing its sign at a
-- new coordinate. Subtract the common coordinate to get a triangular matrix.
private theorem independent_breaks {n : ℕ} {K ι : Type*} [Field K] (hK : (1 : K) ≠ -1)
    (v : Fin n → ι → K) (base : ι) (point : Fin n → ι) (hb : ∀ i, v i base = 1)
    (hd : ∀ i, v i (point i) = -1) (ht : ∀ i j, i < j → v i (point j) = 1) :
    LinearIndependent K v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hci
  let S := univ.filter fun j => c j ≠ 0
  have hn : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hci⟩⟩
  let j := S.max' hn
  have hj : c j ≠ 0 := (mem_filter.mp (S.max'_mem hn)).2
  let π : (ι → K) →ₗ[K] K :=
    { toFun := fun f => f base - f (point j)
      map_add' := by intros; simp [add_sub_add_comm]
      map_smul' := by intros; simp [mul_sub] }
  have hsub := congrArg π hc
  rw [map_sum, map_zero] at hsub
  simp only [map_smul, smul_eq_mul] at hsub
  rw [sum_eq_single j] at hsub
  · change c j * (v j base - v j (point j)) = 0 at hsub
    rw [hb, hd] at hsub
    exact hK (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hj))
  · intro k _ hkj
    by_cases hk : c k = 0
    · simp [hk]
    have hle : k ≤ j := le_max' S k (mem_filter.mpr ⟨mem_univ _, hk⟩)
    change c k * (v k base - v k (point j)) = 0
    rw [ht k j (lt_of_le_of_ne hle hkj), hb, sub_self, mul_zero]
  · simp

variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime]

private def idx (p a : ℕ) : Idx p :=
  if h : a.Coprime p then ZMod.unitOfCoprime a h else 1

private theorem idx_coe {a : ℕ} (ha : 0 < a) (ha' : a < p) : (idx p a : ZMod p) = a := by
  rw [idx, dite_eq_left (Nat.coprime_of_lt_prime ha.ne' ha' Fact.out).symm,
    ZMod.coe_unitOfCoprime]

private theorem test_sign {a b : Idx p} {u v j : ℕ} (ha : (a : ZMod p) = u)
    (hb : (b : ZMod p) = v) (hj : 0 < j) (hjp : j < p) (hu : u * j < p) (hv : v * j < p) :
    (signWord a b (idx p j)⁻¹ : ZMod l) = if u * j + v * j < p then 1 else -1 := by
  simp only [signWord, div_inv_eq_mul, Units.val_mul, ha, hb, idx_coe hj hjp, ← Nat.cast_mul,
    ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv]
  split <;> simp

private theorem signs_distinct (hl : 3 ≤ l) : (1 : ZMod l) ≠ -1 := by
  intro he
  have h : (2 : ZMod l) = 0 := by rw [← one_add_one_eq_two, eq_neg_iff_add_eq_zero.mp he]
  have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using h))
  omega

-- The parameter a indexes the carry of 1 and a-1. For each small a use the
-- first break j; for small j use the first a that breaks there.
private def param (p s i : ℕ) := if i < s then i + 2 else p / (2 * s + 1 - i) + 1
private def cut (p s i : ℕ) := if i < s then p / (i + 2) + 1 else 2 * s + 1 - i

omit [Fact p.Prime] in
private theorem small_sqrt {s : ℕ} (hp : 29 ≤ p) (hs : (s + 1) ^ 2 ≤ p) : s + 1 < p := by
  by_cases h : s = 0
  · omega
  nlinarith

omit [Fact p.Prime] in
private theorem quotient_lower {s k : ℕ} (hs : (s + 1) ^ 2 ≤ p) (hk : 0 < k)
    (hks : k ≤ s + 1) : s + 1 ≤ p / k := by
  apply (Nat.le_div_iff_mul_le hk).mpr
  rw [sq] at hs
  exact (Nat.mul_le_mul_left _ hks).trans hs

omit [Fact p.Prime] in
private theorem param_mono {s : ℕ} (hs : (s + 1) ^ 2 ≤ p) {i j : ℕ} (hij : i < j)
    (hj : j < 2 * s) : param p s i < param p s j := by
  unfold param
  split_ifs with hi hj' hj'
  · omega
  · have := quotient_lower hs (by omega : 0 < 2 * s + 1 - j) (by omega)
    omega
  · omega
  · let a := 2 * s + 1 - i
    let b := 2 * s + 1 - j
    have hba : b + 1 ≤ a := by unfold a b; omega
    have has : a ≤ s + 1 := by unfold a; omega
    have hb : 0 < b := by unfold b; omega
    have hq := quotient_lower hs (by omega : 0 < a) has
    have hle : p / a + 1 ≤ p / b := by
      rw [Nat.le_div_iff_mul_le hb]
      have hmul := (Nat.mul_le_mul_left (p / a) hba).trans (Nat.div_mul_le_self p a)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.succ_lt_succ hle

private theorem cut_bounds {s i : ℕ} (hp : 29 ≤ p) (hs : (s + 1) ^ 2 ≤ p) (hi : i < 2 * s) :
    let a := param p s i
    let j := cut p s i
    2 ≤ a ∧ a < p ∧ 0 < j ∧ j < p ∧ (a - 1) * j < p ∧ p ≤ a * j := by
  have hlt := small_sqrt hp hs
  have bound {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ s + 1) : p / k + 1 < p := by
    have := (Nat.div_le_div_left hk (by decide : 0 < 2) (a := p))
    omega
  simp only [param, cut]
  split_ifs with h
  · have hq := quotient_lower hs (by omega : 0 < i + 2) (by omega)
    refine ⟨by omega, by omega, by omega, bound (by omega) (by omega), ?_,
      (Nat.lt_mul_div_succ p (by omega : 0 < i + 2)).le⟩
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le p (i + 2)
    omega
  · let j := 2 * s + 1 - i
    have hj : 2 ≤ j := by unfold j; omega
    have hj' : j ≤ s + 1 := by unfold j; omega
    have hq := quotient_lower hs (by omega : 0 < j) hj'
    refine ⟨by change 2 ≤ p / j + 1; omega, bound hj hj', by omega, by omega, ?_, ?_⟩
    · rw [Nat.add_sub_cancel]
      apply lt_of_le_of_ne (Nat.div_mul_le_self _ _)
      intro he
      have hd : j ∣ p := ⟨p / j, he.symm.trans (mul_comm _ _)⟩
      have := (Nat.dvd_prime (show p.Prime from Fact.out)).mp hd
      omega
    · rw [mul_comm]
      exact (Nat.lt_mul_div_succ _ (by omega)).le

public theorem code_rank (hp : 29 ≤ p) (hl : 3 ≤ l) {s : ℕ} (hs : (s + 1) ^ 2 ≤ p) :
    2 * s ≤ finrank (ZMod l) (code p l) := by
  let a (i : Fin (2 * s)) := param p s i.val
  let j (i : Fin (2 * s)) := cut p s i.val
  let v (i : Fin (2 * s)) (u : Idx p) := (signWord 1 (idx p (a i - 1)) u : ZMod l)
  have hbounds (i : Fin (2 * s)) : 2 ≤ a i ∧ a i < p ∧ 0 < j i ∧ j i < p ∧
      (a i - 1) * j i < p ∧ p ≤ a i * j i := cut_bounds hp hs i.isLt
  have hmem (i : Fin (2 * s)) : v i ∈ code p l := by
    refine Submodule.subset_span ⟨1, idx p (a i - 1), ?_, rfl⟩
    obtain ⟨ha, ha', -⟩ := hbounds i
    rw [Units.val_one, idx_coe (by omega) (by omega), ← Nat.cast_one, ← Nat.cast_add,
      show 1 + (a i - 1) = a i by omega, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) ha'
  have ht (i : Fin (2 * s)) {k : ℕ} (hk : 0 < k) (hk' : k < p) (ha : (a i - 1) * k < p) :
      v i (idx p k)⁻¹ = if a i * k < p then 1 else -1 := by
    obtain ⟨ha1, ha2, -⟩ := hbounds i
    unfold v
    rw [test_sign (by simp : ((1 : Idx p) : ZMod p) = (↑(1 : ℕ) : ZMod p))
      (idx_coe (by omega) (by omega)) hk hk' (by simpa using hk') ha,
      ← add_mul, show 1 + (a i - 1) = a i by omega]
  have hlin : LinearIndependent (ZMod l) v := by
    apply independent_breaks (signs_distinct hl) v (idx p 1)⁻¹ (fun i => (idx p (j i))⁻¹)
    · intro i
      obtain ⟨ha, ha', -⟩ := hbounds i
      rw [ht i (by decide) (by omega) (by rw [mul_one]; omega), mul_one, ite_eq_left ha']
    · intro i
      obtain ⟨-, -, hj, hj', ha, hb⟩ := hbounds i
      rw [ht i hj hj' ha, ite_eq_right hb.not_gt]
    · intro i k hik
      obtain ⟨-, -, hj, hj', ha, -⟩ := hbounds k
      have hlt : a i < a k := param_mono hs hik k.isLt
      have hle := (Nat.mul_le_mul_right (j k) (by omega : a i ≤ a k - 1)).trans_lt ha
      rw [ht i hj hj' ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans_lt hle), ite_eq_left hle]
  let w (i : Fin (2 * s)) : code p l := ⟨v i, hmem i⟩
  have hi : LinearIndependent (ZMod l) w := LinearIndependent.of_comp (code p l).subtype hlin
  simpa using hi.fintype_card_le_finrank

-- Powers of l give a second triangular minor on the dilation orbit of one word.
public theorem orbit_independent (hl : 3 ≤ l) {n : ℕ} (hn : ∀ i : Fin n, 2 * l ^ i.val < p)
    (g : Idx p) (hg : (g : ZMod p) = l) : LinearIndependent (ZMod l)
      (fun i : Fin n => fun j : Idx p => (signWord (g ^ i.val) (g ^ i.val) j : ZMod l)) := by
  let cut' (i : Fin n) := p / (2 * l ^ i.val) + 1
  have hpow (i : Fin n) : ((g ^ i.val : Idx p) : ZMod p) = (↑(l ^ i.val) : ZMod p) := by
    rw [Units.val_pow_eq_pow_val, hg, Nat.cast_pow]
  have hbound (i : Fin n) : 0 < cut' i ∧ cut' i < p ∧
      l ^ i.val * cut' i < p ∧ p ≤ 2 * l ^ i.val * cut' i := by
    have h₁ : 0 < l ^ i.val := by positivity
    have h₂ := hn i
    have h₃ : l ^ i.val * cut' i < p := by
      have h₄ := Nat.mul_div_le p (2 * l ^ i.val)
      rw [mul_assoc] at h₄
      unfold cut'
      rw [Nat.mul_add, Nat.mul_one]
      omega
    refine ⟨Nat.succ_pos _, (Nat.le_mul_of_pos_left _ h₁).trans_lt h₃, h₃, ?_⟩
    exact (Nat.lt_mul_div_succ _ (by positivity)).le
  apply independent_breaks (signs_distinct hl) _ (idx p 1)⁻¹ (fun i => (idx p (cut' i))⁻¹)
  · intro i
    have h := hn i
    have hpos : 0 < l ^ i.val := by positivity
    have h₁ : l ^ i.val * 1 < p := by omega
    rw [test_sign (hpow i) (hpow i) (by decide) (by omega) h₁ h₁, ite_eq_left (by omega)]
  · intro i
    obtain ⟨hj, hj', hcut, hle⟩ := hbound i
    rw [test_sign (hpow i) (hpow i) hj hj' hcut hcut, ← two_mul, ← mul_assoc,
      ite_eq_right hle.not_gt]
  · intro i k hik
    obtain ⟨hj, hj', hcut, -⟩ := hbound k
    have hle : 2 * l ^ i.val ≤ l ^ k.val := by
      calc
        _ ≤ l * l ^ i.val := Nat.mul_le_mul_right _ (by omega)
        _ = l ^ (i.val + 1) := (pow_succ' _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hik
    have hm := (Nat.mul_le_mul_right (cut' k) hle).trans_lt hcut
    rw [mul_assoc] at hm
    have hs : l ^ i.val * cut' k < p := by omega
    rw [test_sign (hpow i) (hpow i) hj hj' hs hs, ← two_mul, ite_eq_left hm]

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
