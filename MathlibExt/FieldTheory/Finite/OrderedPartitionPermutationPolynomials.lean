/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import MathlibExt.FieldTheory.Finite.OrderedPartitionCongruence

/-!
# Vishwakarma–Singh congruence for ordered partitions into multiples

This module proves `prime_dvd_sum_compositions_mul_prod_pow` (Vishwakarma–Singh, *INTEGERS* 24
(2024), Article A12, Corollary 4): for an odd prime $p$ and positive integers $a, k, s, t$ with
$\gcd(a, p - 1) = 1$, $s \le p - 2$, $k \equiv 1 \pmod{p(p - 1)}$, and $p^2 \mid k - 1$ whenever
$p - 1 \mid t$, we have
$$p \;\Big|\; \sum_{j=1}^{\lfloor aks / (p - 1) \rfloor} \sum_{\substack{\omega \in \{a, 2a,
  \dots, ka\}^s \\ \omega_1 + \cdots + \omega_s = j(p - 1)}} (\omega_1 \cdots \omega_s)^t.$$

## Proof overview

Reindexing $\omega_i = a \tau_i$ for $\tau \in \{1, \dots, k\}^s$ and using
$\gcd(a, p - 1) = 1$, the divisibility condition $(p - 1) \mid a \sum_i \tau_i$ is equivalent to
$(p - 1) \mid \sum_i \tau_i$. Hence the double sum equals $a^{st}$ times the undilated sum from
`prime_dvd_sum_compositions_prod_pow`, which is divisible by $p$.

## References

* Chandan Kumar Vishwakarma and Rajesh P. Singh, *A Congruence Identity on Ordered Partitions
  Using Permutation Polynomials*, INTEGERS 24 (2024), Article A12, Corollary 4.
-/

namespace MetaMathlibExt

@[expose] public section

set_option autoImplicit false

open Finset

private lemma sum_ite_eq_mul_Icc {n d B val : ℕ} (hn : 0 < n) (hd : 0 < d) (hB : n ≤ B) :
    ∑ j ∈ Finset.Icc 1 (B / d), (if n = j * d then val else 0) =
      if d ∣ n then val else 0 := by
  by_cases h : d ∣ n
  · obtain ⟨q, rfl⟩ := h
    have hq : q ∈ Finset.Icc 1 (B / d) := by
      refine Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hn, (Nat.le_div_iff_mul_le hd).mpr ?_⟩
      rwa [Nat.mul_comm]
    simp [Nat.mul_comm d q, Nat.mul_left_inj hd.ne', Finset.sum_ite_eq, hq]
  · have hne (j : ℕ) : n ≠ j * d := fun e => h (e ▸ dvd_mul_left d j)
    simp [hne, h]

/-- **Vishwakarma–Singh congruence for ordered partitions into multiples.** Let $p$ be an odd
prime and let $a, k, s, t$ be positive integers with $\gcd(a, p - 1) = 1$, $s \le p - 2$ and
$k \equiv 1 \pmod{p(p-1)}$, such that $p^2 \mid k - 1$ whenever $p - 1 \mid t$. Let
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

Source: Chandan Kumar Vishwakarma and Rajesh P. Singh, *A Congruence Identity on Ordered
Partitions Using Permutation Polynomials*, INTEGERS 24 (2024), Article A12, Corollary 4
(`integers-2024-A12-cor-4`). -/
public theorem prime_dvd_sum_compositions_mul_prod_pow {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {a k s t : ℕ} (ha : 0 < a) (hap : a.Coprime (p - 1)) (hk : 0 < k) (hs : 0 < s)
    (hsp : s ≤ p - 2) (ht : 0 < t) (hkcong : k ≡ 1 [MOD p * (p - 1)])
    (hcases : (p - 1) ∣ t → p ^ 2 ∣ k - 1) :
    p ∣ ∑ j ∈ Finset.Icc 1 (a * k * s / (p - 1)),
      ∑ ω ∈ (Fintype.piFinset fun _ : Fin s => (Finset.Icc 1 k).image (a * ·)).filter
          (fun ω => ∑ i, ω i = j * (p - 1)),
        (∏ i, ω i) ^ t := by
  have hd : 0 < p - 1 := by
    have := hp.two_le
    omega
  let T₁ := Fintype.piFinset fun _ : Fin s => Finset.Icc 1 k
  let Tₐ := Fintype.piFinset fun _ : Fin s => (Finset.Icc 1 k).image (a * ·)
  have h1 :
      ∑ j ∈ Finset.Icc 1 (a * k * s / (p - 1)),
        ∑ ω ∈ Tₐ.filter (fun ω => ∑ i, ω i = j * (p - 1)), (∏ i, ω i) ^ t =
      ∑ ω ∈ Tₐ, if (p - 1) ∣ ∑ i, ω i then (∏ i, ω i) ^ t else 0 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hcoord := Fintype.mem_piFinset.mp hω
    have hpos : 0 < ∑ i, ω i := by
      refine Finset.sum_pos (fun i _ => ?_) ⟨⟨0, hs⟩, Finset.mem_univ _⟩
      obtain ⟨n, hn, hni⟩ := Finset.mem_image.mp (hcoord i)
      rw [← hni]
      exact Nat.mul_pos ha (Finset.mem_Icc.mp hn).1
    have hle : ∑ i, ω i ≤ a * k * s := by
      calc
        ∑ i, ω i ≤ ∑ _ : Fin s, a * k := by
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨n, hn, hni⟩ := Finset.mem_image.mp (hcoord i)
          rw [← hni]
          exact Nat.mul_le_mul_left a (Finset.mem_Icc.mp hn).2
        _ = a * k * s := by simp [Nat.mul_comm]
    exact sum_ite_eq_mul_Icc hpos hd hle
  have h2 :
      ∑ ω ∈ Tₐ, (if (p - 1) ∣ ∑ i, ω i then (∏ i, ω i) ^ t else 0) =
      (a ^ s) ^ t *
        ∑ τ ∈ T₁, (if (p - 1) ∣ ∑ i, τ i then (∏ i, τ i) ^ t else 0) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun τ _ i => a * τ i) ?_ ?_ ?_ ?_
    · intro τ hτ
      refine Fintype.mem_piFinset.mpr fun i => ?_
      exact Finset.mem_image_of_mem (a * ·) (Fintype.mem_piFinset.mp hτ i)
    · intro τ₁ _ τ₂ _ heq
      funext i
      exact Nat.eq_of_mul_eq_mul_left ha (congrFun heq i)
    · intro ω hω
      have hcoord := Fintype.mem_piFinset.mp hω
      choose τ hτ_mem hτ_eq using fun i => Finset.mem_image.mp (hcoord i)
      exact ⟨τ, Fintype.mem_piFinset.mpr hτ_mem, funext hτ_eq⟩
    · intro τ _
      have hsum : ∑ i, a * τ i = a * ∑ i, τ i := (Finset.mul_sum _ _ _).symm
      have hdvd : (p - 1) ∣ a * ∑ i, τ i ↔ (p - 1) ∣ ∑ i, τ i :=
        hap.symm.dvd_mul_left
      have hprod : (∏ i, a * τ i) ^ t = (a ^ s) ^ t * (∏ i, τ i) ^ t := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          mul_pow]
      rw [hsum, hprod]
      by_cases h : (p - 1) ∣ ∑ i, τ i
      · rw [ite_eq_left h, ite_eq_left (hdvd.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (mt hdvd.mp h), mul_zero]
  have h3 :
      ∑ τ ∈ T₁, (if (p - 1) ∣ ∑ i, τ i then (∏ i, τ i) ^ t else 0) =
      ∑ j ∈ Finset.Icc 1 (k * s / (p - 1)),
        ∑ τ ∈ T₁.filter (fun τ => ∑ i, τ i = j * (p - 1)), (∏ i, τ i) ^ t := by
    symm
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have hcoord := Fintype.mem_piFinset.mp hτ
    have hpos : 0 < ∑ i, τ i :=
      Finset.sum_pos (fun i _ => (Finset.mem_Icc.mp (hcoord i)).1)
        ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    have hle : ∑ i, τ i ≤ k * s := by
      calc
        ∑ i, τ i ≤ ∑ _ : Fin s, k :=
          Finset.sum_le_sum fun i _ => (Finset.mem_Icc.mp (hcoord i)).2
        _ = k * s := by simp [Nat.mul_comm]
    exact sum_ite_eq_mul_Icc hpos hd hle
  rw [h1, h2, h3]
  exact dvd_mul_of_dvd_right
    (prime_dvd_sum_compositions_prod_pow hp hp2 hk hs hsp ht hkcong hcases) _

end

end MetaMathlibExt
