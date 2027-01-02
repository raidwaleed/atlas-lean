/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factors
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import MathlibExt.NumberTheory.PrimitivePairs.OneIff

/-!
# Liao–Li–Pu criterion for primitive element sums

We prove `MetaMathlibExt.mem_primitiveSum_of_sixteen_pow_lt` as a direct corollary of the complete
classification `MetaMathlibExt.mem_primitiveSum_one_iff`: every finite field size in the
exceptional set `{2, 3, 4, 5, 7, 9, 13, 25, 121}` fails `2 < q ^ n` or `16 ^ ω(q ^ n - 1) < q ^ n`.
-/

namespace MetaMathlibExt

@[expose] public section

private lemma card_primeFactors_ge_one {k p : ℕ} (hp : Nat.Prime p) (hd : p ∣ k) (hk : k ≠ 0) :
    1 ≤ k.primeFactors.card :=
  Finset.one_le_card.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, hk⟩⟩

private lemma card_primeFactors_ge_two {k p₁ p₂ : ℕ} (h₁ : Nat.Prime p₁) (h₂ : Nat.Prime p₂)
    (hne : p₁ ≠ p₂) (hd₁ : p₁ ∣ k) (hd₂ : p₂ ∣ k) (hk : k ≠ 0) :
    2 ≤ k.primeFactors.card := by
  have hsub : ({p₁, p₂} : Finset ℕ) ⊆ k.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨h₁, hd₁, hk⟩
    · exact Nat.mem_primeFactors.mpr ⟨h₂, hd₂, hk⟩
  calc 2 = ({p₁, p₂} : Finset ℕ).card := (Finset.card_pair hne).symm
    _ ≤ k.primeFactors.card := Finset.card_le_card hsub

private lemma card_primeFactors_ge_three {k : ℕ} (h2 : 2 ∣ k) (h3 : 3 ∣ k) (h5 : 5 ∣ k)
    (hk : k ≠ 0) : 3 ≤ k.primeFactors.card := by
  have hsub : ({2, 3, 5} : Finset ℕ) ⊆ k.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hk⟩
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hk⟩
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hk⟩
  calc 3 = ({2, 3, 5} : Finset ℕ).card := by decide
    _ ≤ k.primeFactors.card := Finset.card_le_card hsub

private lemma not_mem_exceptional_of_sixteen_pow_lt {m : ℕ} (hm : 2 < m)
    (h : 16 ^ (m - 1).primeFactors.card < m) :
    m ∉ ({2, 3, 4, 5, 7, 9, 13, 25, 121} : Finset ℕ) := by
  intro hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · have hc : 1 ≤ (3 - 1).primeFactors.card :=
      card_primeFactors_ge_one (p := 2) Nat.prime_two (by decide) (by omega)
    have hpow : 16 ^ 1 ≤ 16 ^ (3 - 1).primeFactors.card := Nat.pow_le_pow_right (by omega) hc
    omega
  · have hc : 1 ≤ (4 - 1).primeFactors.card :=
      card_primeFactors_ge_one (p := 3) Nat.prime_three (by decide) (by omega)
    have hpow : 16 ^ 1 ≤ 16 ^ (4 - 1).primeFactors.card := Nat.pow_le_pow_right (by omega) hc
    omega
  · have hc : 1 ≤ (5 - 1).primeFactors.card :=
      card_primeFactors_ge_one (p := 2) Nat.prime_two (by decide) (by omega)
    have hpow : 16 ^ 1 ≤ 16 ^ (5 - 1).primeFactors.card := Nat.pow_le_pow_right (by omega) hc
    omega
  · have hc : 1 ≤ (7 - 1).primeFactors.card :=
      card_primeFactors_ge_one (p := 2) Nat.prime_two (by decide) (by omega)
    have hpow : 16 ^ 1 ≤ 16 ^ (7 - 1).primeFactors.card := Nat.pow_le_pow_right (by omega) hc
    omega
  · have hc : 1 ≤ (9 - 1).primeFactors.card :=
      card_primeFactors_ge_one (p := 2) Nat.prime_two (by decide) (by omega)
    have hpow : 16 ^ 1 ≤ 16 ^ (9 - 1).primeFactors.card := Nat.pow_le_pow_right (by omega) hc
    omega
  · have hc : 1 ≤ (13 - 1).primeFactors.card :=
      card_primeFactors_ge_one (p := 2) Nat.prime_two (by decide) (by omega)
    have hpow : 16 ^ 1 ≤ 16 ^ (13 - 1).primeFactors.card := Nat.pow_le_pow_right (by omega) hc
    omega
  · have hc : 2 ≤ (25 - 1).primeFactors.card :=
      card_primeFactors_ge_two (p₁ := 2) (p₂ := 3) Nat.prime_two Nat.prime_three (by omega)
        (by decide) (by decide) (by omega)
    have hpow : 16 ^ 2 ≤ 16 ^ (25 - 1).primeFactors.card := Nat.pow_le_pow_right (by omega) hc
    omega
  · have hc : 3 ≤ (121 - 1).primeFactors.card :=
      card_primeFactors_ge_three (by decide) (by decide) (by decide) (by omega)
    have hpow : 16 ^ 3 ≤ 16 ^ (121 - 1).primeFactors.card := Nat.pow_le_pow_right (by omega) hc
    omega

/-- **Liao–Li–Pu criterion for primitive element sums.** Let $q$ and $n$ be coprime natural numbers
with $q^n > 2$, and let $\omega$ be the number of distinct prime factors of $q^n - 1$. If
$16^\omega < q^n$, that is $q^{n/2} > 2^{2\omega}$, then every finite field $L$ with $q^n$ elements
contains an element $\alpha$ such that both $\alpha$ and $\alpha + \alpha^{-1}$ generate the
multiplicative group $L^\times$.

The hypothesis $q^n > 2$ is added to the source's statement: for $q = 2$ and $n = 1$ the inequality
$16^0 < 2$ holds, but the only generator of $\mathbb{F}_2^\times$ is $1$, and $1 + 1^{-1} = 0$.

Source: Gustav Kjærbye Bagger, *Hybrid Bounds for Prime Divisors*, INTEGERS 26 (2026),
Article A95, Proposition 9 (`integers-2026-A95-prop-9`), quoting Liao, Li and Pu,
Theorem 1.3. -/
public theorem mem_primitiveSum_of_sixteen_pow_lt {q n : ℕ} (hcop : q.Coprime n)
    (h2 : 2 < q ^ n) (h : 16 ^ (q ^ n - 1).primeFactors.card < q ^ n)
    (L : Type) [Field L] [Fintype L] (hL : Fintype.card L = q ^ n) :
    ∃ α : L, IsPrimitiveRoot α (Fintype.card L - 1) ∧
      IsPrimitiveRoot (α + α⁻¹) (Fintype.card L - 1) := by
  have _ := hcop
  exact (mem_primitiveSum_one_iff.mp (not_mem_exceptional_of_sixteen_pow_lt h2 h)) L hL

end

end MetaMathlibExt
