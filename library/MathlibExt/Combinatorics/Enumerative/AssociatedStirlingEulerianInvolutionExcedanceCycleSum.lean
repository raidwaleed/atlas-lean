/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Excedance and cycle weights of involutions

This module proves the even and odd weighted enumeration formulas by grouping
involutions according to their number of two-cycles.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 40 (`jis-2025-25.5.7-cor-40`).
-/

namespace MetaMathlibExt

private theorem involution_cycleType {m : ℕ} (σ : Equiv.Perm (Fin m))
    (h : IsRMinusAssociatedCyclePerm 2 m σ) :
    σ.cycleType = Multiset.replicate σ.cycleType.card 2 := by
  apply Multiset.eq_replicate.mpr
  refine ⟨rfl, fun j hj => ?_⟩
  have hl := Equiv.Perm.two_le_of_mem_cycleType hj
  have hu := h.2 j (Multiset.mem_toFinset.mpr hj)
  omega

private theorem involution_weights {m t : ℕ} (σ : Equiv.Perm (Fin m))
    (ht : σ.cycleType = Multiset.replicate t 2) :
    excedanceCount m σ = t ∧ cycleQuotientCount σ = m - t ∧ 2 * t ≤ m := by
  classical
  have hs : σ.supportFinset.card = 2 * t := by
    rw [← σ.sum_cycleType, ht]
    simp [Multiset.sum_replicate, Nat.mul_comm]
  have hb : 2 * t ≤ m := by
    simpa [hs] using σ.supportFinset.card_le_univ
  have hlen : ∀ j ∈ σ.cycleType, j = 2 := (Multiset.eq_replicate.mp ht).2
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hpow : σ ^ 2 = 1 := Equiv.Perm.pow_prime_eq_one_iff.mpr hlen
  have hinv (i : Fin m) : σ (σ i) = i := by
    simpa [pow_two] using congrArg (fun τ : Equiv.Perm (Fin m) => τ i) hpow
  let f (i : Fin m) : ℕ := if i < σ i then 1 else 0
  have hpair (i : Fin m) : f i + f (σ i) = if i ∈ σ.supportFinset then 1 else 0 := by
    simp only [f, hinv, Equiv.Perm.mem_supportFinset_iff]
    split_ifs <;> omega
  have hdouble : (∑ i, f i) + (∑ i, f (σ i)) = 2 * t := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hpair]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id, hs]
  rw [Equiv.sum_comp σ f] at hdouble
  refine ⟨?_, ?_, hb⟩
  · rw [excedanceCount_eq_sum]
    change (∑ i, f i) = t
    omega
  · rw [cycleQuotientCount_eq, σ.card_fixedPoints, ht]
    simp only [Multiset.card_replicate, Multiset.sum_replicate, nsmul_eq_mul,
      Nat.cast_id, Fintype.card_fin]
    omega

private theorem involution_fiber_card (m t : ℕ) (h : 2 * t ≤ m) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
      σ.cycleType = Multiset.replicate t 2)).card : ℚ) =
        (m.factorial : ℚ) / (2 ^ t * (m - 2 * t).factorial * t.factorial) := by
  classical
  apply (eq_div_iff (by positivity)).mpr
  norm_cast
  have hc := Equiv.Perm.card_of_cycleType_mul_eq (Fin m) (Multiset.replicate t 2)
  rw [Multiset.toFinset_replicate] at hc
  by_cases ht : t = 0
  · rw [ite_eq_left ht, Finset.prod_empty] at hc
    simpa [ht] using hc
  · rw [ite_eq_right ht, Finset.prod_singleton] at hc
    rw [Nat.mul_comm] at h
    simpa [ht, Multiset.mem_replicate, Multiset.sum_replicate, Multiset.prod_replicate,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, h] using hc

private theorem involution_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (m n : ℕ) (hlo : 2 * n ≤ m) (hhi : m ≤ 2 * n + 1) :
    (∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm 2 m),
      x ^ excedanceCount m σ * q ^ cycleQuotientCount σ) =
    ∑ k ∈ Finset.range (n + 1),
      ((m.factorial : ℚ) /
        (2 ^ (n - k) * (m - 2 * (n - k)).factorial * (n - k).factorial)) •
          (q ^ (m - (n - k)) * x ^ (n - k)) := by
  classical
  let F := Finset.univ.filter (IsRMinusAssociatedCyclePerm 2 m)
  have hmap : ∀ σ ∈ F, n - σ.cycleType.card ∈ Finset.range (n + 1) :=
    fun _ _ => Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa using hk
  have hf : F.filter (fun σ => n - σ.cycleType.card = k) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
        σ.cycleType = Multiset.replicate (n - k) 2) := by
    ext σ
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hkσ⟩
      have ht := involution_cycleType σ hp
      have hb := (involution_weights σ ht).2.2
      rwa [show n - k = σ.cycleType.card by omega]
    · intro ht
      refine ⟨⟨fun _ _ => by decide, fun j hj => ?_⟩, ?_⟩
      · exact le_of_eq ((Multiset.eq_replicate.mp ht).2 j (Multiset.mem_toFinset.mp hj))
      · rw [ht, Multiset.card_replicate]
        omega
  rw [hf, ← involution_fiber_card m (n - k) (by omega), Nat.cast_smul_eq_nsmul]
  apply Finset.sum_eq_card_nsmul
  intro σ hσ
  have hw := involution_weights σ (Finset.mem_filter.mp hσ).2
  rw [hw.1, hw.2.1, mul_comm]

/-- **Excedances and cycles of involutions.** Let $R$ be a commutative $\mathbb{Q}$-algebra,
$x, q \in R$ and $n \ge 0$. For a permutation $\sigma$ write $e(\sigma)$ for the number of $i$ with
$\sigma(i) > i$ and $c(\sigma)$ for its number of cycles, fixed points included. For each $m$ let
$W(m) = \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)}$, summed over the involutions $\sigma$ of
$\{0, \dots, m-1\}$ (permutations all of whose cycles have length at most $2$). Then
$$W(2n) = \sum_{k=0}^{n} \frac{(2n)!}{2^{n-k} (2k)! (n-k)!} q^{n+k} x^{n-k}$$
and
$$W(2n+1) = \sum_{k=0}^{n} \frac{(2n+1)!}{2^{n-k} (2k+1)! (n-k)!} q^{n+k+1} x^{n-k}.$$

The paper prints the summation index as $j$ while the summands use $k$; the sums are read over
$k$, as forced by Corollary 39: an involution of $2n$ (resp. $2n+1$) points with $n - k$
two-cycles has $2k$ (resp. $2k+1$) fixed points.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 40 (`jis-2025-25.5.7-cor-40`). -/
public theorem involution_excedance_cycle_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) (n : ℕ) :
    (∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm 2 (2 * n)),
        x ^ excedanceCount (2 * n) σ * q ^ cycleQuotientCount σ =
      ∑ k ∈ Finset.range (n + 1),
        (((2 * n).factorial : ℚ) / (2 ^ (n - k) * (2 * k).factorial * (n - k).factorial)) •
          (q ^ (n + k) * x ^ (n - k))) ∧
    ∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm 2 (2 * n + 1)),
        x ^ excedanceCount (2 * n + 1) σ * q ^ cycleQuotientCount σ =
      ∑ k ∈ Finset.range (n + 1),
        (((2 * n + 1).factorial : ℚ) /
            (2 ^ (n - k) * (2 * k + 1).factorial * (n - k).factorial)) •
          (q ^ (n + k + 1) * x ^ (n - k))
    := by
  constructor
  all_goals
    rw [involution_sum x q _ n (by omega) (by omega)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by simpa using hk
    congr <;> omega


end MetaMathlibExt
