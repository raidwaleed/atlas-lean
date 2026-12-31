/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import MathlibExt.Algebra.Polynomial.PowerWeightedGeometricSum
public import MathlibExt.Combinatorics.Enumerative.AlternatingBinomialPowerSum
public import MathlibExt.FieldTheory.Finite.DilatedPowerSumPermutationPolynomial
public import MathlibExt.FieldTheory.Finite.MonomialPermutationPolynomial
public import MathlibExt.FieldTheory.Finite.OrderedPartitionCongruence
public import MathlibExt.FieldTheory.Finite.PermutationPolynomial
public import MathlibExt.FieldTheory.Finite.PowerSumCriterion
public import MathlibExt.FieldTheory.Finite.ShiftedPowerSumPermutationPolynomial

/-!
# Ordered partitions into multiples

`MetaMathlibExt.prime_dvd_sum_compositions_mul_prod_pow` proves the Vishwakarma–Singh
congruence by scaling each entry of an ordered partition by the same factor $a$ coprime to
$p - 1$.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

section Helpers

-- Each admissible tuple occurs at exactly one index, its total divided by d.
private theorem sum_by_total {s d b : ℕ} (hs : 0 < s)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 b) (t : ℕ) :
    ∑ j ∈ Icc 1 (b * s / d),
      ∑ ω ∈ (Fintype.piFinset fun _ : Fin s => S).filter (fun ω => ∑ i, ω i = j * d),
        (∏ i, ω i) ^ t =
    ∑ ω ∈ Fintype.piFinset fun _ : Fin s => S,
      if d ∣ ∑ i, ω i then (∏ i, ω i) ^ t else 0 := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun ω hω => ?_
  have hbounds (i : Fin s) := mem_Icc.mp (hS (Fintype.mem_piFinset.mp hω i))
  have hpos : 0 < ∑ i, ω i :=
    sum_pos (fun i _ => (hbounds i).1) ⟨⟨0, hs⟩, mem_univ _⟩
  -- With `d = 0` the index range is empty and `0` divides no positive total.
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ¬ 0 ∣ ∑ i, ω i := fun h => hpos.ne' (Nat.eq_zero_of_zero_dvd h)
    simp [h0]
  have hle : ∑ i, ω i ≤ b * s := calc
    _ ≤ ∑ _ : Fin s, b := sum_le_sum fun i _ => (hbounds i).2
    _ = _ := by simp [Nat.mul_comm]
  by_cases h : d ∣ ∑ i, ω i
  · rw [ite_eq_left h]
    obtain ⟨q, hq⟩ := h
    rw [hq, Nat.mul_comm d q] at hpos hle ⊢
    have hmem : q ∈ Icc 1 (b * s / d) :=
      mem_Icc.mpr ⟨Nat.pos_of_mul_pos_right hpos, (Nat.le_div_iff_mul_le hd).2 hle⟩
    simp [Nat.mul_left_inj hd.ne', sum_ite_eq, hmem]
  · have hne (j : ℕ) : ∑ i, ω i ≠ j * d := fun e => h (e ▸ dvd_mul_left d j)
    simp [hne, h]

end Helpers

/-- **Vishwakarma–Singh congruence for ordered partitions into multiples.** Let $p$ be a
prime, let $t$ be a positive integer and let $a, k, s$ be natural numbers with
$\gcd(a, p - 1) = 1$, $s \le p - 2$ and $k \equiv 1 \pmod{p(p-1)}$, such that $p^2 \mid k - 1$
whenever $p - 1 \mid t$. Let
$\mu = \lfloor aks/(p - 1) \rfloor$. Then

$$\sum_{j=1}^{\mu} \sum_{\omega} (\omega_1 \cdots \omega_s)^t \equiv 0 \pmod{p},$$

where for each $j$ the inner sum runs over all $s$-tuples $\omega = (\omega_1, \dots, \omega_s)$
with entries in $\{an : 1 \le n \le k\}$ and $\omega_1 + \cdots + \omega_s = j(p - 1)$.

The source states this with two differences. It assumes $s \not\equiv 0 \pmod{p}$ in place of
$s \le p - 2$; with that hypothesis the claim fails, e.g. for $a = 1$, $p = 3$, $k = 7$, $s = 2$,
$t = 1$. It takes $\mu = \lfloor ks/(p - 1) \rfloor$; with that bound the claim fails for $a > 1$,
e.g. for $p = 5$, $a = 3$, $k = 21$, $s = t = 1$ the sum is $12$. The bound
$\lfloor aks/(p - 1) \rfloor$ covers every multiple of $p - 1$ up to $aks$, the degree of the
$s$-th power of $\sum_{n=1}^{k} (an)^t X^{an}$, to which the proof applies Hermite's criterion.

The source also takes $p$ odd and $a, k, s$ positive; that setting is a special case of this
statement. These assumptions are not needed: for $s = 0$ or $a = 0$ the range of $j$ is empty,
$s \ge 1$ and $s \le p - 2$ force $p$ odd, and $k \equiv 1 \pmod{p(p-1)}$ forces $k \ge 1$.

Source: Chandan Kumar Vishwakarma and Rajesh P. Singh, *A Congruence Identity on Ordered
Partitions Using Permutation Polynomials*, INTEGERS 24 (2024), Article A12, Corollary 4
(`integers-2024-A12-cor-4`). -/
public theorem prime_dvd_sum_compositions_mul_prod_pow {p : ℕ} (hp : p.Prime)
    {a k s t : ℕ} (hap : a.Coprime (p - 1))
    (hsp : s ≤ p - 2) (ht : 0 < t) (hkcong : k ≡ 1 [MOD p * (p - 1)])
    (hcases : (p - 1) ∣ t → p ^ 2 ∣ k - 1) :
    p ∣ ∑ j ∈ Finset.Icc 1 (a * k * s / (p - 1)),
      ∑ ω ∈ (Fintype.piFinset fun _ : Fin s => (Finset.Icc 1 k).image (a * ·)).filter
          (fun ω => ∑ i, ω i = j * (p - 1)),
        (∏ i, ω i) ^ t
    := by
  -- With `s = 0` or `a = 0` the bound `a * k * s / (p - 1)` is `0`, so the sum is empty.
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le hp2.symm
  -- `k ≡ 1 [MOD p * (p - 1)]` with `p * (p - 1) ≥ 6` rules out `k = 0`.
  have hk : 0 < k := by
    refine Nat.pos_of_ne_zero fun hk0 => ?_
    subst hk0
    have h1 : 1 < p * (p - 1) :=
      calc 1 < 3 * 2 := by norm_num
        _ ≤ p * (p - 1) := Nat.mul_le_mul hp3 (by omega)
    have := hkcong
    unfold Nat.ModEq at this
    rw [Nat.zero_mod, Nat.mod_eq_of_lt h1] at this
    omega
  have himage : (Icc 1 k).image (a * ·) ⊆ Icc 1 (a * k) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    obtain ⟨hm₁, hmk⟩ := mem_Icc.mp hm
    exact mem_Icc.mpr ⟨Nat.mul_pos ha hm₁, Nat.mul_le_mul_left a hmk⟩
  have h := prime_dvd_sum_compositions_prod_pow hp hp2 hk hs hsp ht hkcong hcases
  rw [sum_by_total hs (Subset.rfl : Icc 1 k ⊆ Icc 1 k)] at h
  rw [sum_by_total hs himage]
  -- Scaling preserves divisibility of the total and contributes a common weight.
  apply (dvd_mul_of_dvd_right h ((a ^ s) ^ t)).trans
  rw [mul_sum]
  apply dvd_of_eq
  refine sum_bij (fun ω _ i => a * ω i) ?_ ?_ ?_ ?_
  · intro ω hω
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ (Fintype.mem_piFinset.mp hω i)
  · intro ω _ ν _ he
    exact funext fun i => Nat.eq_of_mul_eq_mul_left ha (congrFun he i)
  · intro ν hν
    choose ω hω he using fun i => mem_image.mp (Fintype.mem_piFinset.mp hν i)
    exact ⟨ω, Fintype.mem_piFinset.mpr hω, funext he⟩
  · intro ω _
    simp only [← mul_sum, hap.symm.dvd_mul_left, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin, mul_pow, mul_ite, mul_zero]

end

end MetaMathlibExt
