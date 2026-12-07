/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import MathlibExt.Algebra.CirculantDetFourParityValuations
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqBasicMembers
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqDCrossTermsModFour
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqC4SqNormBetaGammaPrimeFactor
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqNormProduct
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqOddMemIntegerGroupDeterminantsC4Sq
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqParity
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductClasses
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductModSixteen
public import MathlibExt.Algebra.IntegerGroupDeterminantsC4SqProductTwoPower
public import MathlibExt.LinearAlgebra.Matrix.CirculantDetFour
public import MathlibExt.LinearAlgebra.Matrix.CirculantDetFourCongruences

/-!
# Integer group determinants for `C₄ × C₄` (Yamaguchi–Yamaguchi)

This file completes the classification of integer group determinants for $C_4 \times C_4$ from
Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for $C_4^2$*, INTEGERS 24 (2024),
Article A30 (arXiv:2211.01597):

* `even_mem_integerGroupDeterminants_c4Sq` (Lemma 14): every even determinant is divisible by
  $2^{15}$, and if $v_2(z) = 15$ then $z = 2^{15} p (2m + 1)$ for some $p \in P$.
* `c4Sq_integerGroupDeterminants_four_factor_members` (Lemma 21): explicit four-factor witnesses
  for the exceptional set $A$.
* `c4Sq_integerGroupDeterminants_two_pow_fifteen` (Lemma 22): explicit witnesses realizing
  $2^{15} p (2m + 1)$ for every $p \in P$ and $m \in \mathbb{Z}$.
* `integerGroupDeterminants_c4Sq` (Theorem 1): full characterization of $S(C_4^2)$.
-/

namespace MetaMathlibExt

@[expose] public section

open Matrix

/-- **The C₄² notation at the indicator of the identity.** Let $\delta$ be the integer-valued
function on $C_4^2 = \mathbb{Z}/4 \times \mathbb{Z}/4$ that is $1$ at $(0, 0)$ and $0$ elsewhere.
For $a = \delta$ the associated integers are $b = c = (1, 0, 0, 0)$ and
$d = (1, 0, 0, 0, 0, 0, 0, 0)$, and the associated Gaussian integers are $\beta = \gamma = 1$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Section 2 (notation after Corollary 2). -/
public theorem c4Sq_notation_single :
    c4SqB (Pi.single (0, 0) 1) = Pi.single 0 1 ∧ c4SqC (Pi.single (0, 0) 1) = Pi.single 0 1 ∧
      c4SqD (Pi.single (0, 0) 1) = Pi.single 0 1 ∧ c4SqBeta (Pi.single (0, 0) 1) = 1 ∧
      c4SqGamma (Pi.single (0, 0) 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> simp [c4SqB]
  · funext i; fin_cases i <;> simp [c4SqC]
  · funext i; fin_cases i <;> simp [c4SqD]
  · ext <;> simp [c4SqBeta, c4SqAlpha, c4SqD, sq]
  · ext <;> simp [c4SqGamma, c4SqAlpha, c4SqD, sq]

/-- **The exceptional set $A$ contains $1625$.** Let $P$ be the set of positive primes
$p \equiv -3 \pmod 8$ and $A$ the set of products $(8k-3)(8l-3)(8m-3)(8n-3)$ with
$k, l, m, n \in \mathbb{Z}$, $8l-3, 8m-3, 8n-3 \in P$ and $k + l \not\equiv m + n \pmod 2$.
Then $1625 \in A$: take $k = l = m = 1$ and $n = 2$, so that $1625 = 5 \cdot 5 \cdot 5 \cdot 13$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Theorem 1 (definition of `A`). -/
public theorem mem_c4SqExceptionalSet_1625 : (1625 : ℤ) ∈ c4SqExceptionalSet :=
  ⟨1, 1, 1, 2, five_thirteen_mem_primesFiveModEight.1, five_thirteen_mem_primesFiveModEight.1,
    five_thirteen_mem_primesFiveModEight.2, by decide, by norm_num⟩

end

namespace IntegerGroupDeterminantsC4SqComplete

open Matrix

private theorem determinant_factorization (a : Fin 4 × Fin 4 → ℤ) :
    (circulant a).det = circulantDetFour (c4SqB a) * circulantDetFour (c4SqC a) *
      (Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a)) := by
  let f (k r : Fin 4) : ℂ := ∑ s : Fin 4, Complex.I ^ (k.val * s.val) * (a (r, s) : ℂ)
  have hf (k : Fin 4) : f k = ![f k 0, f k 1, f k 2, f k 3] := by
    funext i; fin_cases i <;> rfl
  have h0 : f 0 = fun r => (c4SqB a r : ℂ) := by
    funext r; simp [f, Fin.sum_univ_four, c4SqB]; ring
  have h2 : f 2 = fun r => (c4SqC a r : ℂ) := by
    funext r; norm_num [f, Fin.sum_univ_four, c4SqC]; ring
  have h1 : f 1 = fun r => (c4SqAlpha a r : ℂ) := by
    funext r
    fin_cases r <;> norm_num [f, Fin.sum_univ_four, c4SqAlpha, c4SqD,
      GaussianInt.toComplex_def] <;> ring
  have h3 : f 3 = fun r => star (c4SqAlpha a r : ℂ) := by
    funext r
    fin_cases r <;> norm_num [f, Fin.sum_univ_four, c4SqAlpha, c4SqD,
      GaussianInt.toComplex_def] <;> ring
  have h13 : circulantDetFour (f 1) * circulantDetFour (f 3) =
      (Zsqrtd.norm (c4SqBeta a) : ℂ) * (Zsqrtd.norm (c4SqGamma a) : ℂ) := by
    rw [hf 1, hf 3, circulantDetFour_eq, circulantDetFour_eq]
    simp only [h1, h3, c4SqBeta, c4SqGamma, GaussianInt.intCast_complex_norm,
      map_sub, map_add, map_pow]
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    simp only [map_sub, map_add, map_pow, starRingEnd_apply]
    ring
  apply Int.cast_injective (α := ℂ)
  change Int.castRingHom ℂ (circulant a).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_circulant,
    c4Sq_groupDet_eq_prod_circulantDetFour]
  change (∏ k : Fin 4, circulantDetFour (f k)) = _
  rw [Fin.prod_univ_four]
  calc
    _ = circulantDetFour (f 0) * circulantDetFour (f 2) *
        (circulantDetFour (f 1) * circulantDetFour (f 3)) := by ring
    _ = _ := by
      rw [h13, h0, h2]
      simp only [Int.cast_mul, circulantDetFour, Int.cast_det, Matrix.map_circulant]

private theorem circulantDetFour_modEq_sum_two (v : Fin 4 → ℤ) :
    circulantDetFour v ≡ v 0 + v 1 + v 2 + v 3 [ZMOD 2] := by
  have h : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
  conv_lhs => rw [h, circulantDetFour_eq]
  rw [Int.ModEq]
  have h0 := Int.emod_add_mul_ediv (v 0) 2
  have h1 := Int.emod_add_mul_ediv (v 1) 2
  have h2 := Int.emod_add_mul_ediv (v 2) 2
  have h3 := Int.emod_add_mul_ediv (v 3) 2
  have hb0 : 0 ≤ v 0 % 2 ∧ v 0 % 2 < 2 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hb1 : 0 ≤ v 1 % 2 ∧ v 1 % 2 < 2 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hb2 : 0 ≤ v 2 % 2 ∧ v 2 % 2 < 2 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hb3 : 0 ≤ v 3 % 2 ∧ v 3 % 2 < 2 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  rcases (show v 0 % 2 = 0 ∨ v 0 % 2 = 1 by omega) with r0 | r0 <;>
    rcases (show v 1 % 2 = 0 ∨ v 1 % 2 = 1 by omega) with r1 | r1 <;>
    rcases (show v 2 % 2 = 0 ∨ v 2 % 2 = 1 by omega) with r2 | r2 <;>
    rcases (show v 3 % 2 = 0 ∨ v 3 % 2 = 1 by omega) with r3 | r3
  all_goals
    have e0 : v 0 = 2 * (v 0 / 2) + v 0 % 2 := by omega
    have e1 : v 1 = 2 * (v 1 / 2) + v 1 % 2 := by omega
    have e2 : v 2 = 2 * (v 2 / 2) + v 2 % 2 := by omega
    have e3 : v 3 = 2 * (v 3 / 2) + v 3 % 2 := by omega
    rw [e0, e1, e2, e3, r0, r1, r2, r3]
    ring_nf
    omega

private theorem exact_pow_of_mul_exact {D N : ℤ} {a b : ℕ} {t : ℤ}
    (hD : 2 ^ a ∣ D) (hN : 2 ^ b ∣ N) (hDN : D * N = 2 ^ (a + b) * (2 * t + 1)) :
    (∃ t₁ : ℤ, D = 2 ^ a * (2 * t₁ + 1)) ∧
      (∃ t₂ : ℤ, N = 2 ^ b * (2 * t₂ + 1)) := by
  obtain ⟨u, rfl⟩ := hD
  obtain ⟨v, rfl⟩ := hN
  have huv : u * v = 2 * t + 1 := by
    have hpow : (2 : ℤ) ^ (a + b) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpow
    calc
      2 ^ (a + b) * (u * v) = 2 ^ a * u * (2 ^ b * v) := by rw [pow_add]; ring
      _ = 2 ^ (a + b) * (2 * t + 1) := hDN
  have hu : u % 2 = 1 := by
    have : (u * v) % 2 = 1 := by rw [huv]; omega
    rw [Int.mul_emod] at this
    have hu0 := Int.emod_nonneg u (by decide : (2 : ℤ) ≠ 0)
    have hu1 := Int.emod_lt_of_pos u (by decide : (0 : ℤ) < 2)
    have hv0 := Int.emod_nonneg v (by decide : (2 : ℤ) ≠ 0)
    have hv1 := Int.emod_lt_of_pos v (by decide : (0 : ℤ) < 2)
    rcases (show u % 2 = 0 ∨ u % 2 = 1 by omega) with h | h <;>
      rcases (show v % 2 = 0 ∨ v % 2 = 1 by omega) with h' | h' <;> simp [h, h'] at this ⊢
  have hv : v % 2 = 1 := by
    have : (u * v) % 2 = 1 := by rw [huv]; omega
    rw [Int.mul_emod] at this
    have hv0 := Int.emod_nonneg v (by decide : (2 : ℤ) ≠ 0)
    have hv1 := Int.emod_lt_of_pos v (by decide : (0 : ℤ) < 2)
    rcases (show v % 2 = 0 ∨ v % 2 = 1 by omega) with h' | h' <;> simp [hu, h'] at this ⊢
  have hu_div := Int.emod_add_mul_ediv u 2
  have hv_div := Int.emod_add_mul_ediv v 2
  exact ⟨⟨u / 2, by congr 1; omega⟩, ⟨v / 2, by congr 1; omega⟩⟩

private theorem not_exact_pow_of_dvd_succ {z : ℤ} {k : ℕ}
    (hdvd : 2 ^ (k + 1) ∣ z) (hex : ∃ t : ℤ, z = 2 ^ k * (2 * t + 1)) : False := by
  obtain ⟨u, rfl⟩ := hdvd
  obtain ⟨t, ht⟩ := hex
  have h2 : 2 * u = 2 * t + 1 := by
    have hpow : (2 : ℤ) ^ k ≠ 0 := by positivity
    apply mul_left_cancel₀ hpow
    calc
      2 ^ k * (2 * u) = 2 ^ (k + 1) * u := by rw [pow_succ]; ring
      _ = 2 ^ k * (2 * t + 1) := ht
  omega

private theorem exists_sq_add_sq_of_mem_primesFiveModEight {p : ℤ}
    (hp : p ∈ primesFiveModEight) (wantEvenS : Bool) :
    ∃ t s : ℤ, (wantEvenS = true → Even s) ∧ (wantEvenS = false → Odd s) ∧
      (4 * t + 1) ^ 2 + (4 * s + 2) ^ 2 = p := by
  obtain ⟨hp_pos, hp_prime, hp_mod⟩ := hp
  have hp_nat : Nat.Prime p.natAbs := Int.prime_iff_natAbs_prime.mp hp_prime
  have hp_eq : (p.natAbs : ℤ) = p := Int.natAbs_of_nonneg hp_pos.le
  have hmod4 : p.natAbs % 4 ≠ 3 := by omega
  have : Fact p.natAbs.Prime := ⟨hp_nat⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq hmod4
  have habZ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast (by rw [hab]; exact hp_eq)
  have hsq : ∀ x : ℤ, (x % 4 = 0 → x ^ 2 % 8 = 0) ∧ (x % 4 = 1 → x ^ 2 % 8 = 1) ∧
      (x % 4 = 2 → x ^ 2 % 8 = 4) ∧ (x % 4 = 3 → x ^ 2 % 8 = 1) := by
    intro x
    have hx := Int.emod_add_mul_ediv x 4
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have : x = 4 * (x / 4) := by omega
      rw [this]; ring_nf; omega
    · have : x = 4 * (x / 4) + 1 := by omega
      rw [this]; ring_nf; omega
    · have : x = 4 * (x / 4) + 2 := by omega
      rw [this]; ring_nf; omega
    · have : x = 4 * (x / 4) + 3 := by omega
      rw [this]; ring_nf; omega
  have hpar : ∀ x y : ℤ, x ^ 2 + y ^ 2 = p →
      ((x % 4 = 1 ∨ x % 4 = 3) ∧ y % 4 = 2) ∨
        ((y % 4 = 1 ∨ y % 4 = 3) ∧ x % 4 = 2) := by
    intro x y hxy
    have hsum : (x ^ 2 % 8 + y ^ 2 % 8) % 8 = 5 := by
      rw [← Int.add_emod, hxy, hp_mod]
    have hx0 := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
    have hx1 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
    have hy0 := Int.emod_nonneg y (by decide : (4 : ℤ) ≠ 0)
    have hy1 := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 4)
    obtain ⟨hx0', hx1', hx2', hx3'⟩ := hsq x
    obtain ⟨hy0', hy1', hy2', hy3'⟩ := hsq y
    rcases (show x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 by omega) with
      rx | rx | rx | rx <;>
      rcases (show y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 by omega) with
        ry | ry | ry | ry
    all_goals
      simp only [rx, ry, hx0', hx1', hx2', hx3', hy0', hy1', hy2', hy3'] at hsum; omega
  obtain ⟨x, y, hxy, hx_odd, hy_mod⟩ :
      ∃ x y : ℤ, x ^ 2 + y ^ 2 = p ∧ (x % 4 = 1 ∨ x % 4 = 3) ∧ y % 4 = 2 := by
    rcases hpar (a : ℤ) (b : ℤ) habZ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a, b, habZ, h1, h2⟩
    · exact ⟨b, a, by linarith, h1, h2⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (4 * t + 1) ^ 2 = x ^ 2 := by
    rcases hx_odd with h1 | h3
    · exact ⟨x / 4, by rw [show 4 * (x / 4) + 1 = x by omega]⟩
    · exact ⟨(-x) / 4, by rw [show 4 * ((-x) / 4) + 1 = -x by omega, neg_sq]⟩
  let s₀ : ℤ := y / 4
  have hs₀ : 4 * s₀ + 2 = y := by dsimp [s₀]; omega
  cases wantEvenS
  · rcases Int.even_or_odd s₀ with he | ho
    · refine ⟨t, -s₀ - 1, fun h => Bool.noConfusion h, fun _ => ?_, ?_⟩
      · obtain ⟨k, hk⟩ := he; exact ⟨-k - 1, by omega⟩
      · have : (4 * (-s₀ - 1) + 2) ^ 2 = y ^ 2 := by rw [← hs₀]; ring
        rw [ht, this, hxy]
    · exact ⟨t, s₀, fun h => Bool.noConfusion h, fun _ => ho, by rw [ht, hs₀, hxy]⟩
  · rcases Int.even_or_odd s₀ with he | ho
    · exact ⟨t, s₀, fun _ => he, fun h => Bool.noConfusion h, by rw [ht, hs₀, hxy]⟩
    · refine ⟨t, -s₀ - 1, fun _ => ?_, fun h => Bool.noConfusion h, ?_⟩
      · obtain ⟨k, hk⟩ := ho; exact ⟨-k - 1, by omega⟩
      · have : (4 * (-s₀ - 1) + 2) ^ 2 = y ^ 2 := by rw [← hs₀]; ring
        rw [ht, this, hxy]

private def witness (m : ℤ) (b : Fin 4 → Fin 4 → ℤ) (p : Fin 4 × Fin 4) : ℤ :=
  m + b p.1 p.2

private theorem det_witness_int (m : ℤ) (b : Fin 4 → Fin 4 → ℤ) :
    (circulant (witness m b)).det =
      circulantDetFour (c4SqB (witness m b)) * circulantDetFour (c4SqC (witness m b)) *
        (Zsqrtd.norm (c4SqBeta (witness m b)) * Zsqrtd.norm (c4SqGamma (witness m b))) :=
  determinant_factorization (witness m b)

private theorem circulantDetFour_apply_int (v : Fin 4 → ℤ) :
    circulantDetFour v =
      ((v 0 + v 2) ^ 2 - (v 1 + v 3) ^ 2) *
        ((v 0 - v 2) ^ 2 + (v 1 - v 3) ^ 2) := by
  have h : v = ![v 0, v 1, v 2, v 3] := by funext j; fin_cases j <;> rfl
  conv_lhs => rw [h]
  exact circulantDetFour_eq ..

/-- Unified four-factor witness for Lemma 21 and the exceptional set `A` in Theorem 1. -/
private theorem mem_of_four_factors (k : ℤ) (r₀ : ℤ) (hr₀ : r₀ = -3 ∨ r₀ = 5)
    {p₁ p₂ p₃ : ℤ} (hp₁ : p₁ ∈ primesFiveModEight)
    (hp₂ : p₂ ∈ primesFiveModEight) (hp₃ : p₃ ∈ primesFiveModEight)
    (h₁ : r₀ + p₁ ≡ 2 [ZMOD 16]) (h₂₃ : p₂ ≡ p₃ [ZMOD 16]) :
    (16 * k + r₀) * p₁ * p₂ * p₃ ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  obtain ⟨t₁, s₁, hs₁_ev, _, hp₁_eq⟩ :=
    exists_sq_add_sq_of_mem_primesFiveModEight hp₁ true
  obtain ⟨u₁, hu₁⟩ := hs₁_ev rfl
  have hp_mod16 : ∀ t s : ℤ, ((4 * t + 1) ^ 2 + (4 * s + 2) ^ 2) % 16 =
      if t % 2 = 0 then 5 else 13 := by
    intro t s
    have h1 : (4 * t + 1) ^ 2 + (4 * s + 2) ^ 2 =
        16 * (t ^ 2 + s ^ 2 + s) + 8 * t + 5 := by ring
    rw [h1]
    split_ifs with ht <;> omega
  obtain ⟨t₂, s₂₀, hs₂₀_ev, _, hp₂_eq0⟩ :=
    exists_sq_add_sq_of_mem_primesFiveModEight hp₂ true
  obtain ⟨t₃, s₃₀, hs₃₀_ev, _, hp₃_eq0⟩ :=
    exists_sq_add_sq_of_mem_primesFiveModEight hp₃ true
  have hs₂₀_mod : s₂₀ % 2 = 0 := by obtain ⟨a, ha⟩ := hs₂₀_ev rfl; omega
  have hs₃₀_mod : s₃₀ % 2 = 0 := by obtain ⟨a, ha⟩ := hs₃₀_ev rfl; omega
  have ht₂₃ : t₂ % 2 = t₃ % 2 := by
    have h2 := hp_mod16 t₂ s₂₀
    have h3 := hp_mod16 t₃ s₃₀
    rw [hp₂_eq0] at h2
    rw [hp₃_eq0] at h3
    rw [Int.ModEq] at h₂₃
    split_ifs at h2 h3 <;> omega
  have flip_s : ∀ s : ℤ, (4 * (-s - 1) + 2) ^ 2 = (4 * s + 2) ^ 2 := fun s => by ring
  obtain ⟨q₂, hq₂⟩ : ∃ q₂ : ℤ, t₂ = t₃ + 2 * q₂ :=
    ⟨(t₂ - t₃) / 2, by omega⟩
  rcases hr₀ with rfl | rfl
  · -- Case `r₀ = -3`: `t₁ = 2*v₁`, `s₂ = t₃ + 2*u₂`, `s₃ = t₃ + 2*u₃ + 1`.
    have ht₁_ev : t₁ % 2 = 0 := by
      have h := hp_mod16 t₁ s₁
      rw [hp₁_eq] at h; rw [Int.ModEq] at h₁
      split_ifs at h <;> omega
    obtain ⟨v₁, hv₁⟩ : ∃ v₁ : ℤ, t₁ = 2 * v₁ := ⟨t₁ / 2, by omega⟩
    let s₂ : ℤ := if t₃ % 2 = 0 then s₂₀ else -s₂₀ - 1
    let s₃ : ℤ := if t₃ % 2 = 0 then -s₃₀ - 1 else s₃₀
    have hp₂_eq : (4 * t₂ + 1) ^ 2 + (4 * s₂ + 2) ^ 2 = p₂ := by
      dsimp [s₂]; split_ifs <;> simp [flip_s, hp₂_eq0]
    have hp₃_eq : (4 * t₃ + 1) ^ 2 + (4 * s₃ + 2) ^ 2 = p₃ := by
      dsimp [s₃]; split_ifs <;> simp [flip_s, hp₃_eq0]
    obtain ⟨u₂, hu₂⟩ : ∃ u₂ : ℤ, s₂ = t₃ + 2 * u₂ := by
      refine ⟨(s₂ - t₃) / 2, ?_⟩
      dsimp [s₂]; split_ifs <;> omega
    obtain ⟨u₃, hu₃⟩ : ∃ u₃ : ℤ, s₃ = t₃ + 2 * u₃ + 1 := by
      refine ⟨(s₃ - t₃ - 1) / 2, ?_⟩
      dsimp [s₃]; split_ifs <;> omega
    let B : Fin 4 → Fin 4 → ℤ :=
      ![![q₂ - v₁, t₃ + u₂ + u₃ + v₁ + 1, -q₂ - v₁, -t₃ - u₂ - u₃ + v₁ - 1],
        ![q₂ + t₃ + u₁ + u₃ + 1, t₃ - u₁ + u₂,
          -q₂ - t₃ + u₁ - u₃ - 1, -t₃ - u₁ - u₂ - 1],
        ![q₂ + t₃ + v₁, u₂ - u₃ - v₁ - 1, -q₂ - t₃ + v₁, -u₂ + u₃ - v₁],
        ![q₂ - u₁ - u₃ - 1, u₁ + u₂, -q₂ - u₁ + u₃, u₁ - u₂]]
    refine ⟨witness k B, ?_⟩
    dsimp only
    have hb : circulantDetFour (c4SqB (witness k B)) = 16 * k + (-3) := by
      rw [circulantDetFour_apply_int]
      simp [c4SqB, witness, B]
      ring
    have hc : circulantDetFour (c4SqC (witness k B)) = p₁ := by
      rw [circulantDetFour_apply_int, ← hp₁_eq, hv₁, hu₁]
      simp [c4SqC, witness, B]
      ring
    have hβ : Zsqrtd.norm (c4SqBeta (witness k B)) = p₂ := by
      rw [(c4Sq_norm_beta_gamma_eq _).1, ← hp₂_eq, hq₂, hu₂]
      simp [c4SqD, witness, B]
      ring
    have hγ : Zsqrtd.norm (c4SqGamma (witness k B)) = p₃ := by
      rw [(c4Sq_norm_beta_gamma_eq _).2, ← hp₃_eq, hu₃]
      simp [c4SqD, witness, B]
      ring
    rw [det_witness_int, hb, hc, hβ, hγ]
    ring
  · -- Case `r₀ = 5`: `t₁ = 2*v₁ + 1`, `s₂ = t₃ + 2*u₂ + 1`, `s₃ = t₃ + 2*u₃`.
    have ht₁_odd : t₁ % 2 = 1 := by
      have h := hp_mod16 t₁ s₁
      rw [hp₁_eq] at h; rw [Int.ModEq] at h₁
      split_ifs at h <;> omega
    obtain ⟨v₁, hv₁⟩ : ∃ v₁ : ℤ, t₁ = 2 * v₁ + 1 := ⟨(t₁ - 1) / 2, by omega⟩
    let s₂ : ℤ := if t₃ % 2 = 0 then -s₂₀ - 1 else s₂₀
    let s₃ : ℤ := if t₃ % 2 = 0 then s₃₀ else -s₃₀ - 1
    have hp₂_eq : (4 * t₂ + 1) ^ 2 + (4 * s₂ + 2) ^ 2 = p₂ := by
      dsimp [s₂]; split_ifs <;> simp [flip_s, hp₂_eq0]
    have hp₃_eq : (4 * t₃ + 1) ^ 2 + (4 * s₃ + 2) ^ 2 = p₃ := by
      dsimp [s₃]; split_ifs <;> simp [flip_s, hp₃_eq0]
    obtain ⟨u₂, hu₂⟩ : ∃ u₂ : ℤ, s₂ = t₃ + 2 * u₂ + 1 := by
      refine ⟨(s₂ - t₃ - 1) / 2, ?_⟩
      dsimp [s₂]; split_ifs <;> omega
    obtain ⟨u₃, hu₃⟩ : ∃ u₃ : ℤ, s₃ = t₃ + 2 * u₃ := by
      refine ⟨(s₃ - t₃) / 2, ?_⟩
      dsimp [s₃]; split_ifs <;> omega
    let B : Fin 4 → Fin 4 → ℤ :=
      ![![q₂ - v₁, t₃ + u₂ + u₃ + v₁ + 2, -q₂ - v₁, -t₃ - u₂ - u₃ + v₁],
        ![q₂ + t₃ + u₁ + u₃ + 1, t₃ - u₁ + u₂ + 1,
          -q₂ - t₃ + u₁ - u₃, -t₃ - u₁ - u₂ - 1],
        ![q₂ + t₃ + v₁ + 1, u₂ - u₃ - v₁,
          -q₂ - t₃ + v₁ + 1, -u₂ + u₃ - v₁ - 1],
        ![q₂ - u₁ - u₃, u₁ + u₂ + 1, -q₂ - u₁ + u₃, u₁ - u₂]]
    refine ⟨witness k B, ?_⟩
    dsimp only
    have hb : circulantDetFour (c4SqB (witness k B)) = 16 * k + 5 := by
      rw [circulantDetFour_apply_int]
      simp [c4SqB, witness, B]
      ring
    have hc : circulantDetFour (c4SqC (witness k B)) = p₁ := by
      rw [circulantDetFour_apply_int, ← hp₁_eq, hv₁, hu₁]
      simp [c4SqC, witness, B]
      ring
    have hβ : Zsqrtd.norm (c4SqBeta (witness k B)) = p₂ := by
      rw [(c4Sq_norm_beta_gamma_eq _).1, ← hp₂_eq, hq₂, hu₂]
      simp [c4SqD, witness, B]
      ring
    have hγ : Zsqrtd.norm (c4SqGamma (witness k B)) = p₃ := by
      rw [(c4Sq_norm_beta_gamma_eq _).2, ← hp₃_eq, hu₃]
      simp [c4SqD, witness, B]
      ring
    rw [det_witness_int, hb, hc, hβ, hγ]
    ring

end IntegerGroupDeterminantsC4SqComplete

open IntegerGroupDeterminantsC4SqComplete

/-- **Even integer group determinants of $C_4 \times C_4$.** Let $C_4$ be the cyclic group of
order $4$, $S(C_4^2)$ the set of integer group determinants of $C_4 \times C_4$ and $P$ the set
of positive primes $p \equiv -3 \pmod 8$, and let $z \in S(C_4^2)$. If $z$ is even, then
$2^{15} \mid z$. If $z = 2^{15}(2t + 1)$ for some integer $t$, then $z = 2^{15} p (2m + 1)$ for
some $p \in P$ and some integer $m$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 14 (`integers-2024-A30-lem-14`). -/
public theorem even_mem_integerGroupDeterminants_c4Sq {z : ℤ}
    (hz : z ∈ integerGroupDeterminants (Fin 4 × Fin 4)) :
    (2 ∣ z → 2 ^ 15 ∣ z) ∧
      ((∃ t : ℤ, z = 2 ^ 15 * (2 * t + 1)) →
        ∃ p ∈ primesFiveModEight, ∃ m : ℤ, z = 2 ^ 15 * p * (2 * m + 1)) := by
  obtain ⟨a, rfl⟩ := hz
  set b := c4SqB a
  set c := c4SqC a
  set e := c4SqD a
  set D := circulantDetFour b * circulantDetFour c
  set N := Zsqrtd.norm (c4SqBeta a) * Zsqrtd.norm (c4SqGamma a)
  have hfac : (Matrix.circulant a).det = D * N := determinant_factorization a
  -- Helper: prove both conclusions together from `2 ∣ D * N`.
  have hboth : 2 ∣ D * N →
      (2 ^ 15 ∣ D * N) ∧
        ((∃ t : ℤ, D * N = 2 ^ 15 * (2 * t + 1)) →
          ∃ p ∈ primesFiveModEight, ∃ m : ℤ, D * N = 2 ^ 15 * p * (2 * m + 1)) := by
    intro h2
    have hsum2 : b 0 + b 1 + b 2 + b 3 ≡ 0 [ZMOD 2] := by
      have h1 := (c4Sq_groupDet_congr_mod_two a).1
      have h2' := circulantDetFour_modEq_sum_two b
      have h3 : (Matrix.circulant a).det ≡ 0 [ZMOD 2] := by
        rw [Int.ModEq, Int.zero_emod]; exact Int.emod_eq_zero_of_dvd (hfac ▸ h2)
      exact (h3.symm.trans h1).trans h2' |>.symm
    obtain ⟨hD_even, hD_odd, hD_mix, hD_opp⟩ := c4Sq_circulantDetFour_product_two_power a
    obtain ⟨hN_even, hN_opp⟩ := c4Sq_norm_beta_gamma_two_power a
    obtain ⟨hQ_odd, hQ_mix⟩ := c4Sq_cross_sum_mod_four_of_two_power a
    have hbc (i : Fin 4) : b i ≡ c i [ZMOD 2] := by
      simp only [b, c, c4SqB, c4SqC, Int.ModEq]; omega
    -- Helper when `2^16 ∣ D * N`.
    have of_dvd16 (h16 : (2 : ℤ) ^ 16 ∣ D * N) :
        (2 ^ 15 ∣ D * N) ∧
          ((∃ t : ℤ, D * N = 2 ^ 15 * (2 * t + 1)) →
            ∃ p ∈ primesFiveModEight, ∃ m : ℤ, D * N = 2 ^ 15 * p * (2 * m + 1)) :=
      ⟨dvd_trans (by decide : (2 : ℤ) ^ 15 ∣ 2 ^ 16) h16,
        fun hex => (not_exact_pow_of_dvd_succ h16 hex).elim⟩
    -- Split on the parity of `b 0 + b 2` (which equals the parity of `b 1 + b 3`).
    by_cases h02 : (b 0 + b 2) % 2 = 0
    · have hb02 : b 0 + b 2 ≡ 0 [ZMOD 2] := h02
      have hb13 : b 1 + b 3 ≡ 0 [ZMOD 2] := by rw [Int.ModEq] at hsum2 ⊢; omega
      obtain ⟨hN4, hN8⟩ := hN_even hb02 hb13
      have hN_dvd4 : (2 : ℤ) ^ 4 ∣ N := by
        by_cases hsc : b 0 + b 1 + b 2 + b 3 ≡ c 0 + c 1 + c 2 + c 3 [ZMOD 4]
        · exact dvd_trans (by decide : (2 : ℤ) ^ 4 ∣ 2 ^ 8) (hN8 hsc)
        · obtain ⟨t, ht⟩ := hN4 hsc; exact ⟨2 * t + 1, ht⟩
      have hb0eq2 : b 0 ≡ b 2 [ZMOD 2] := by rw [Int.ModEq]; omega
      have hb1eq3 : b 1 ≡ b 3 [ZMOD 2] := by rw [Int.ModEq] at hb13 ⊢; omega
      by_cases h01 : b 0 ≡ b 1 [ZMOD 2]
      · by_cases hb0 : b 0 % 2 = 0
        · -- Subcase A1: all `b i` even.
          have hall : ∀ i, b i ≡ 0 [ZMOD 2] := by
            intro i; fin_cases i
            · exact hb0
            · exact h01.symm.trans hb0
            · exact hb0eq2.symm.trans hb0
            · exact hb1eq3.symm.trans (h01.symm.trans hb0)
          obtain ⟨hlow, hhi⟩ := hD_even hall
          by_cases h24 : b 0 + b 1 + b 2 + b 3 ≡ 2 [ZMOD 4] ∧
              c 0 + c 1 + c 2 + c 3 ≡ 2 [ZMOD 4]
          · obtain ⟨t, ht⟩ := hlow h24
            have hD8 : (2 : ℤ) ^ 8 ∣ D := ⟨2 * t + 1, ht⟩
            have hN8' : (2 : ℤ) ^ 8 ∣ N := hN8 (h24.1.trans h24.2.symm)
            exact of_dvd16 (by convert mul_dvd_mul hD8 hN8' using 1; norm_num)
          · exact of_dvd16 (by convert mul_dvd_mul (hhi h24) hN_dvd4 using 1; norm_num)
        · -- Subcase A2: all `b i` odd.
          have hb0' : b 0 ≡ 1 [ZMOD 2] := by rw [Int.ModEq]; omega
          have hall : ∀ i, b i ≡ 1 [ZMOD 2] := by
            intro i; fin_cases i
            · exact hb0'
            · exact h01.symm.trans hb0'
            · exact hb0eq2.symm.trans hb0'
            · exact hb1eq3.symm.trans (h01.symm.trans hb0')
          obtain ⟨hlow, hhi⟩ := hD_odd hall
          by_cases h24 : b 0 + b 1 + b 2 + b 3 ≡ 2 [ZMOD 4] ∧
              c 0 + c 1 + c 2 + c 3 ≡ 2 [ZMOD 4]
          · obtain ⟨t, ht⟩ := hlow h24
            have hD8 : (2 : ℤ) ^ 8 ∣ D := ⟨2 * t + 1, ht⟩
            have hN8' : (2 : ℤ) ^ 8 ∣ N := hN8 (h24.1.trans h24.2.symm)
            exact of_dvd16 (by convert mul_dvd_mul hD8 hN8' using 1; norm_num)
          · have hD11 : (2 : ℤ) ^ 11 ∣ D := hhi h24
            refine ⟨by convert mul_dvd_mul hD11 hN_dvd4 using 1; norm_num, ?_⟩
            rintro ⟨t, ht⟩
            obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ :=
              exact_pow_of_mul_exact (a := 11) (b := 4) hD11 hN_dvd4 ht
            have hQ2 := hQ_odd hall ⟨t₁, ht₁⟩
            obtain ⟨p, hp, m, hm⟩ :=
              c4Sq_norm_beta_gamma_prime_factor a hb02 hb13 ⟨t₂, ht₂⟩ hQ2
            refine ⟨p, hp, 2 * t₁ * m + t₁ + m, ?_⟩
            change N = _ at hm
            rw [ht₁, hm]; ring
      · -- Subcase A3: `b 0 ≡ b 2`, `b 1 ≡ b 3`, `b 0 ≢ b 1 [ZMOD 2]`.
        obtain ⟨hlow, hhi⟩ := hD_mix hb0eq2 hb1eq3 h01
        by_cases hdiff : b 0 - b 2 ≡ 2 [ZMOD 4] ∧ b 1 - b 3 ≡ 2 [ZMOD 4] ∧
            c 0 - c 2 ≡ 2 [ZMOD 4] ∧ c 1 - c 3 ≡ 2 [ZMOD 4]
        · obtain ⟨t, ht⟩ := hlow hdiff
          have hD10 : (2 : ℤ) ^ 10 ∣ D := ⟨2 * t + 1, ht⟩
          have hsc : b 0 + b 1 + b 2 + b 3 ≡ c 0 + c 1 + c 2 + c 3 [ZMOD 4] := by
            obtain ⟨hd1, hd2, hd3, hd4⟩ := hdiff
            have h0c := hbc 0; have h1c := hbc 1
            have h2c := hbc 2; have h3c := hbc 3
            rw [Int.ModEq] at hd1 hd2 hd3 hd4 h0c h1c h2c h3c hb0eq2 hb1eq3 h01 ⊢
            omega
          have hN8' : (2 : ℤ) ^ 8 ∣ N := hN8 hsc
          have h18 : (2 : ℤ) ^ 18 ∣ D * N := by
            convert mul_dvd_mul hD10 hN8' using 1; norm_num
          exact of_dvd16 (dvd_trans (by decide : (2 : ℤ) ^ 16 ∣ 2 ^ 18) h18)
        · have hD11 : (2 : ℤ) ^ 11 ∣ D := hhi hdiff
          refine ⟨by convert mul_dvd_mul hD11 hN_dvd4 using 1; norm_num, ?_⟩
          rintro ⟨t, ht⟩
          obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ :=
            exact_pow_of_mul_exact (a := 11) (b := 4) hD11 hN_dvd4 ht
          have hQ2 := hQ_mix hb0eq2 hb1eq3 h01 ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
          obtain ⟨p, hp, m, hm⟩ :=
            c4Sq_norm_beta_gamma_prime_factor a hb02 hb13 ⟨t₂, ht₂⟩ hQ2
          refine ⟨p, hp, 2 * t₁ * m + t₁ + m, ?_⟩
          change N = _ at hm
          rw [ht₁, hm]; ring
    · -- Subcase B: `b 0 + b 2 ≡ 1 [ZMOD 2]` and `b 1 + b 3 ≡ 1 [ZMOD 2]`.
      have hb02 : b 0 + b 2 ≡ 1 [ZMOD 2] := by rw [Int.ModEq]; omega
      have hb13 : b 1 + b 3 ≡ 1 [ZMOD 2] := by rw [Int.ModEq] at hsum2 ⊢; omega
      obtain ⟨hDlow, hDhi⟩ := hD_opp hb02 hb13
      obtain ⟨hN7, hN8⟩ := hN_opp hb02 hb13
      let d := ((e 0 + e 2) * (e 5 + e 7) + (e 4 + e 6) * (e 1 + e 3)) *
        ((e 0 - e 2) * (e 1 - e 3) + (e 4 - e 6) * (e 5 - e 7))
      have hd_even : d % 2 = 0 := by
        have he02 : (e 0 + e 2 + e 4 + e 6) % 2 = 1 := by
          have : b 0 + b 2 - (e 0 + e 2 + e 4 + e 6) =
              2 * (a (0, 2) + a (0, 3) + a (2, 2) + a (2, 3)) := by
            simp only [b, e, c4SqB, c4SqD]; norm_num; ring
          rw [Int.ModEq] at hb02; omega
        have he13 : (e 1 + e 3 + e 5 + e 7) % 2 = 1 := by
          have : b 1 + b 3 - (e 1 + e 3 + e 5 + e 7) =
              2 * (a (1, 2) + a (1, 3) + a (3, 2) + a (3, 3)) := by
            simp only [b, e, c4SqB, c4SqD]; norm_num; ring
          rw [Int.ModEq] at hb13; omega
        dsimp only [d]
        have hA0 := Int.emod_add_mul_ediv (e 0 + e 2) 2
        have hA1 := Int.emod_add_mul_ediv (e 1 + e 3) 2
        have hA4 := Int.emod_add_mul_ediv (e 4 + e 6) 2
        have hA5 := Int.emod_add_mul_ediv (e 5 + e 7) 2
        have hB0 : (e 0 - e 2) = (e 0 + e 2) - 2 * e 2 := by ring
        have hB1 : (e 1 - e 3) = (e 1 + e 3) - 2 * e 3 := by ring
        have hB4 : (e 4 - e 6) = (e 4 + e 6) - 2 * e 6 := by ring
        have hB5 : (e 5 - e 7) = (e 5 + e 7) - 2 * e 7 := by ring
        rw [hB0, hB1, hB4, hB5]
        have r0 : (e 0 + e 2) % 2 = 0 ∨ (e 0 + e 2) % 2 = 1 := by omega
        have r1 : (e 1 + e 3) % 2 = 0 ∨ (e 1 + e 3) % 2 = 1 := by omega
        rcases r0 with r0 | r0 <;> rcases r1 with r1 | r1
        all_goals
          have q0 : e 0 + e 2 = 2 * ((e 0 + e 2) / 2) + (e 0 + e 2) % 2 := by omega
          have q1 : e 1 + e 3 = 2 * ((e 1 + e 3) / 2) + (e 1 + e 3) % 2 := by omega
          have q4 : e 4 + e 6 = 2 * ((e 4 + e 6) / 2) + (1 - (e 0 + e 2) % 2) := by omega
          have q5 : e 5 + e 7 = 2 * ((e 5 + e 7) / 2) + (1 - (e 1 + e 3) % 2) := by omega
          rw [q0, q1, q4, q5, r0, r1]; ring_nf; omega
      have hD8 : (2 : ℤ) ^ 8 ∣ D := by
        by_cases hcond :
            ((b 0 + b 2) * (b 1 + b 3) ≡ 3 [ZMOD 8] ∨
              (b 0 + b 2) * (b 1 + b 3) ≡ -3 [ZMOD 8]) ∧
            ((c 0 + c 2) * (c 1 + c 3) ≡ 3 [ZMOD 8] ∨
              (c 0 + c 2) * (c 1 + c 3) ≡ -3 [ZMOD 8])
        · obtain ⟨t, ht⟩ := hDlow hcond; exact ⟨2 * t + 1, ht⟩
        · exact dvd_trans (by decide : (2 : ℤ) ^ 8 ∣ 2 ^ 9) (hDhi hcond)
      by_cases hd0 : d % 4 = 0
      · exact of_dvd16 (by convert mul_dvd_mul hD8 (hN8 hd0) using 1; norm_num)
      · have hd2 : d ≡ 2 [ZMOD 4] := by rw [Int.ModEq]; omega
        obtain ⟨t₂, ht₂⟩ := hN7 hd2
        have hN7' : (2 : ℤ) ^ 7 ∣ N := ⟨2 * t₂ + 1, ht₂⟩
        by_cases hcond :
            ((b 0 + b 2) * (b 1 + b 3) ≡ 3 [ZMOD 8] ∨
              (b 0 + b 2) * (b 1 + b 3) ≡ -3 [ZMOD 8]) ∧
            ((c 0 + c 2) * (c 1 + c 3) ≡ 3 [ZMOD 8] ∨
              (c 0 + c 2) * (c 1 + c 3) ≡ -3 [ZMOD 8])
        · obtain ⟨t₁, ht₁⟩ := hDlow hcond
          refine ⟨by convert mul_dvd_mul hD8 hN7' using 1; norm_num, fun _ => ?_⟩
          exact c4Sq_groupDet_factors_prime_factor a hb02 hb13 ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        · exact of_dvd16 (by convert mul_dvd_mul (hDhi hcond) hN7' using 1; norm_num)
  dsimp only
  rw [hfac]
  exact ⟨fun h2 => (hboth h2).1, fun hex =>
    (hboth (by
      obtain ⟨t, ht⟩ := hex
      exact ⟨2 ^ 14 * (2 * t + 1), by rw [ht]; ring⟩)).2 hex⟩

/-- **Four-factor integer group determinants of $C_4^2$.** Let
$P$ be the set of positive primes $p \equiv 5 \pmod 8$, and let $k, l, m, n$ be integers such
that $16l - 3$, $16l + 5$, $16m - 3$, $16m + 5$, $16n - 3$ and $16n + 5$ all lie in $P$. Then
the four integers $(16k - 3)(16l + 5)(16m - 3)(16n - 3)$,
$(16k - 3)(16l + 5)(16m + 5)(16n + 5)$, $(16k + 5)(16l - 3)(16m - 3)(16n - 3)$ and
$(16k + 5)(16l - 3)(16m + 5)(16n + 5)$ all lie in the set $S(C_4^2)$ of integer group
determinants of $C_4^2 = \mathbb{Z}/4 \times \mathbb{Z}/4$.

All six membership hypotheses are assumed for each of the four conclusions, as in the paper's
shared hypothesis list.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 21 (`integers-2024-A30-lem-21`). -/
public theorem c4Sq_integerGroupDeterminants_four_factor_members (k l m n : ℤ)
    (hl₃ : 16 * l - 3 ∈ primesFiveModEight) (hl₅ : 16 * l + 5 ∈ primesFiveModEight)
    (hm₃ : 16 * m - 3 ∈ primesFiveModEight) (hm₅ : 16 * m + 5 ∈ primesFiveModEight)
    (hn₃ : 16 * n - 3 ∈ primesFiveModEight) (hn₅ : 16 * n + 5 ∈ primesFiveModEight) :
    (16 * k - 3) * (16 * l + 5) * (16 * m - 3) * (16 * n - 3) ∈
        integerGroupDeterminants (Fin 4 × Fin 4) ∧
      (16 * k - 3) * (16 * l + 5) * (16 * m + 5) * (16 * n + 5) ∈
        integerGroupDeterminants (Fin 4 × Fin 4) ∧
      (16 * k + 5) * (16 * l - 3) * (16 * m - 3) * (16 * n - 3) ∈
        integerGroupDeterminants (Fin 4 × Fin 4) ∧
      (16 * k + 5) * (16 * l - 3) * (16 * m + 5) * (16 * n + 5) ∈
        integerGroupDeterminants (Fin 4 × Fin 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [sub_eq_add_neg] using
      mem_of_four_factors k (-3) (Or.inl rfl) hl₅ hm₃ hn₃
        (by rw [Int.ModEq]; omega) (by rw [Int.ModEq]; omega)
  · simpa only [sub_eq_add_neg] using
      mem_of_four_factors k (-3) (Or.inl rfl) hl₅ hm₅ hn₅
        (by rw [Int.ModEq]; omega) (by rw [Int.ModEq]; omega)
  · exact mem_of_four_factors k 5 (Or.inr rfl) hl₃ hm₃ hn₃
      (by rw [Int.ModEq]; omega) (by rw [Int.ModEq]; omega)
  · exact mem_of_four_factors k 5 (Or.inr rfl) hl₃ hm₅ hn₅
      (by rw [Int.ModEq]; omega) (by rw [Int.ModEq]; omega)

/-- **Integer group determinants of $C_4^2$ of the form $2^{15} p (2m + 1)$.** Let $P$ be
the set of positive primes $p \equiv 5 \pmod 8$. For every integer $m$ and every $p \in P$, the
integer $2^{15} p (2m + 1)$ lies in the set $S(C_4^2)$ of integer group determinants of
$C_4^2 = \mathbb{Z}/4 \times \mathbb{Z}/4$.

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Lemma 22 (`integers-2024-A30-lem-22`). -/
public theorem c4Sq_integerGroupDeterminants_two_pow_fifteen (m p : ℤ)
    (hp : p ∈ primesFiveModEight) :
    2 ^ 15 * p * (2 * m + 1) ∈ integerGroupDeterminants (Fin 4 × Fin 4) := by
  obtain ⟨t, s₀, hs₀_ev, _, hp_eq0⟩ := exists_sq_add_sq_of_mem_primesFiveModEight hp true
  have hs₀_mod : s₀ % 2 = 0 := by obtain ⟨a, ha⟩ := hs₀_ev rfl; omega
  have flip_s : ∀ s : ℤ, (4 * (-s - 1) + 2) ^ 2 = (4 * s + 2) ^ 2 := fun s => by ring
  rcases Int.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
  · -- `m = 2 * q`, so `2 * m + 1 = 4 * q + 1`.
    let s : ℤ := if t % 2 = 0 then s₀ else -s₀ - 1
    have hp_eq : (4 * t + 1) ^ 2 + (4 * s + 2) ^ 2 = p := by
      dsimp [s]; split_ifs <;> simp [flip_s, hp_eq0]
    obtain ⟨w, hw⟩ : ∃ w : ℤ, s = t + 2 * w := by
      refine ⟨(s - t) / 2, ?_⟩; dsimp [s]; split_ifs <;> omega
    let B : Fin 4 → Fin 4 → ℤ :=
      ![![t + w, -w, -t - w - 1, w],
        ![-w, -t - w, w + 1, t + w],
        ![-t - w, w, t + w + 1, -w],
        ![w + 1, t + w + 1, -w + 1, -t - w]]
    refine ⟨witness q B, ?_⟩
    dsimp only
    have hb : circulantDetFour (c4SqB (witness q B)) = -128 * (4 * q + 1) := by
      rw [circulantDetFour_apply_int]
      simp [c4SqB, witness, B]
      ring
    have hc : circulantDetFour (c4SqC (witness q B)) = -16 := by
      rw [circulantDetFour_apply_int]
      simp [c4SqC, witness, B]
      ring
    have hβ : Zsqrtd.norm (c4SqBeta (witness q B)) = 4 := by
      rw [(c4Sq_norm_beta_gamma_eq _).1]
      simp [c4SqD, witness, B]
      ring
    have hγ : Zsqrtd.norm (c4SqGamma (witness q B)) = 4 * p := by
      rw [(c4Sq_norm_beta_gamma_eq _).2, ← hp_eq, hw]
      simp [c4SqD, witness, B]
      ring
    rw [det_witness_int, hb, hc, hβ, hγ, hq]
    ring
  · -- `m = 2 * q + 1`, so `2 * m + 1 = 4 * (q + 1) - 1 = -(4 * (-q - 1) + 1)`.
    let s : ℤ := if t % 2 = 0 then -s₀ - 1 else s₀
    have hp_eq : (4 * t + 1) ^ 2 + (4 * s + 2) ^ 2 = p := by
      dsimp [s]; split_ifs <;> simp [flip_s, hp_eq0]
    obtain ⟨w, hw⟩ : ∃ w : ℤ, s = t + 2 * w + 1 := by
      refine ⟨(s - t - 1) / 2, ?_⟩; dsimp [s]; split_ifs <;> omega
    let B : Fin 4 → Fin 4 → ℤ :=
      ![![t + w + 2, -w, -t - w, w + 1],
        ![-w - 1, -t - w - 1, w + 1, t + w],
        ![-t - w - 1, w + 1, t + w + 1, -w],
        ![w + 1, t + w + 1, -w, -t - w - 1]]
    refine ⟨witness (-q - 1) B, ?_⟩
    dsimp only
    have hb : circulantDetFour (c4SqB (witness (-q - 1) B)) = -128 * (4 * q + 3) := by
      rw [circulantDetFour_apply_int]
      simp [c4SqB, witness, B]
      ring
    have hc : circulantDetFour (c4SqC (witness (-q - 1) B)) = -16 := by
      rw [circulantDetFour_apply_int]
      simp [c4SqC, witness, B]
      ring
    have hβ : Zsqrtd.norm (c4SqBeta (witness (-q - 1) B)) = 4 := by
      rw [(c4Sq_norm_beta_gamma_eq _).1]
      simp [c4SqD, witness, B]
      ring
    have hγ : Zsqrtd.norm (c4SqGamma (witness (-q - 1) B)) = 4 * p := by
      rw [(c4Sq_norm_beta_gamma_eq _).2, ← hp_eq, hw]
      simp [c4SqD, witness, B]
      ring
    rw [det_witness_int, hb, hc, hβ, hγ, hq]
    ring

/-- **Integer group determinants of $C_4 \times C_4$.** Let $C_4$ be the cyclic group of order
$4$, let $S(C_4^2)$ be the set of integer group determinants of $C_4 \times C_4$, let $P$ be the
set of positive primes $p \equiv -3 \pmod 8$, and let $A$ be the set of products
$(8k-3)(8l-3)(8m-3)(8n-3)$ with $k, l, m, n \in \mathbb{Z}$, $8l-3, 8m-3, 8n-3 \in P$ and
$k + l \not\equiv m + n \pmod 2$. Then $A$ is a proper subset of
$\{16m - 7 \mid m \in \mathbb{Z}\}$, and

$$S(C_4^2) = \{16m + 1 \mid m \in \mathbb{Z}\} \cup
\{2^{15} p (2m + 1) \mid p \in P, m \in \mathbb{Z}\} \cup
\{2^{16} m \mid m \in \mathbb{Z}\} \cup A.$$

Source: Yuka Yamaguchi and Naoya Yamaguchi, *Integer Group Determinants for
C_4^2*, INTEGERS 24 (2024), Article A30, Theorem 1 (`integers-2024-A30-thm-1`). -/
public theorem integerGroupDeterminants_c4Sq :
    c4SqExceptionalSet ⊂ {z | ∃ m : ℤ, z = 16 * m - 7} ∧
      integerGroupDeterminants (Fin 4 × Fin 4) =
        {z | ∃ m : ℤ, z = 16 * m + 1} ∪
          {z | ∃ p ∈ primesFiveModEight, ∃ m : ℤ, z = 2 ^ 15 * p * (2 * m + 1)} ∪
          {z | ∃ m : ℤ, z = 2 ^ 16 * m} ∪ c4SqExceptionalSet := by
  constructor
  · rw [Set.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · rintro z ⟨k, l, m, n, _, _, _, hpar, rfl⟩
      have hmod : ((8 * k - 3) * (8 * l - 3) * (8 * m - 3) * (8 * n - 3)) % 16 = 9 := by
        have hexp : (8 * k - 3) * (8 * l - 3) * (8 * m - 3) * (8 * n - 3) =
            16 * (256 * k * l * m * n - 96 * (k * l * m + k * l * n + k * m * n + l * m * n) +
              36 * (k * l + k * m + k * n + l * m + l * n + m * n) -
              14 * (k + l + m + n) + 5) + 8 * (k + l + m + n) + 1 := by ring
        rw [hexp]
        rw [Int.ModEq] at hpar
        omega
      exact ⟨((8 * k - 3) * (8 * l - 3) * (8 * m - 3) * (8 * n - 3) + 7) / 16, by omega⟩
    · intro heq
      have h9 : (9 : ℤ) ∈ c4SqExceptionalSet := by
        rw [heq]; exact ⟨1, by norm_num⟩
      obtain ⟨k, l, m, n, hl, _, _, _, h9eq⟩ := h9
      obtain ⟨hl_pos, hl_prime, hl_mod⟩ := hl
      have hdvd : (8 * l - 3 : ℤ) ∣ 3 * 3 := by
        refine ⟨(8 * k - 3) * (8 * m - 3) * (8 * n - 3), ?_⟩
        linarith
      have hdvd3 : (8 * l - 3 : ℤ) ∣ 3 :=
        (hl_prime.dvd_mul.mp hdvd).elim id id
      have hle3 : 8 * l - 3 ≤ 3 := Int.le_of_dvd (by decide) hdvd3
      omega
  · ext z
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hz
      rcases Int.even_or_odd z with ⟨q, hq⟩ | hodd
      · have h2 : 2 ∣ z := ⟨q, by omega⟩
        obtain ⟨h15, h15p⟩ := even_mem_integerGroupDeterminants_c4Sq hz
        obtain ⟨u, hu⟩ := h15 h2
        rcases Int.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
        · left; right; exact ⟨v, by rw [hu, hv]; ring⟩
        · left; left; right; exact h15p ⟨v, by rw [hu, hv]⟩
      · rcases odd_mem_integerGroupDeterminants_c4Sq hz hodd with hm | hA
        · left; left; left; exact hm
        · right; exact hA
    · rintro (((⟨m, rfl⟩ | ⟨p, hp, m, rfl⟩) | ⟨m, rfl⟩) | hA)
      · exact (c4Sq_integerGroupDeterminants_basic_members m).1
      · exact c4Sq_integerGroupDeterminants_two_pow_fifteen m p hp
      · have h0 := Int.emod_nonneg m (by decide : (4 : ℤ) ≠ 0)
        have h1 := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 4)
        rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with
          r | r | r | r
        · have hm : m = 2 * (2 * (m / 4)) := by omega
          rw [hm]; exact (c4Sq_integerGroupDeterminants_basic_members (2 * (m / 4))).2.2.2
        · have hm : m = 4 * (m / 4) + 1 := by omega
          rw [hm]; exact (c4Sq_integerGroupDeterminants_basic_members (m / 4)).2.1
        · have hm : m = 2 * (2 * (m / 4) + 1) := by omega
          rw [hm]; exact (c4Sq_integerGroupDeterminants_basic_members (2 * (m / 4) + 1)).2.2.2
        · have hm : m = 4 * (m / 4 + 1) - 1 := by omega
          rw [hm]; exact (c4Sq_integerGroupDeterminants_basic_members (m / 4 + 1)).2.2.1
      · -- `z ∈ c4SqExceptionalSet`: permute `(l, m, n)` so `k + l` is odd and `m + n` is even.
        obtain ⟨k, l, m, n, hl, hm, hn, hpar, rfl⟩ := hA
        have step : ∀ (k' l' m' n' : ℤ),
            8 * l' - 3 ∈ primesFiveModEight → 8 * m' - 3 ∈ primesFiveModEight →
            8 * n' - 3 ∈ primesFiveModEight →
            (k' + l') % 2 = 1 → (m' + n') % 2 = 0 →
            (8 * k' - 3) * (8 * l' - 3) * (8 * m' - 3) * (8 * n' - 3) ∈
              integerGroupDeterminants (Fin 4 × Fin 4) := by
          intro k' l' m' n' hl' hm' hn' hkl hmn
          rcases Int.even_or_odd k' with ⟨q, hq⟩ | ⟨q, hq⟩
          · have hk' : 8 * k' - 3 = 16 * q + (-3) := by omega
            rw [hk']
            exact mem_of_four_factors q (-3) (Or.inl rfl) hl' hm' hn'
              (by rw [Int.ModEq]; omega) (by rw [Int.ModEq]; omega)
          · have hk' : 8 * k' - 3 = 16 * q + 5 := by omega
            rw [hk']
            exact mem_of_four_factors q 5 (Or.inr rfl) hl' hm' hn'
              (by rw [Int.ModEq]; omega) (by rw [Int.ModEq]; omega)
        rw [Int.ModEq] at hpar
        by_cases hkl : (k + l) % 2 = 1
        · exact step k l m n hl hm hn hkl (by omega)
        · by_cases hkm : (k + m) % 2 = 1
          · have hrew : (8 * k - 3) * (8 * l - 3) * (8 * m - 3) * (8 * n - 3) =
                (8 * k - 3) * (8 * m - 3) * (8 * l - 3) * (8 * n - 3) := by ring
            rw [hrew]; exact step k m l n hm hl hn hkm (by omega)
          · have hrew : (8 * k - 3) * (8 * l - 3) * (8 * m - 3) * (8 * n - 3) =
                (8 * k - 3) * (8 * n - 3) * (8 * l - 3) * (8 * m - 3) := by ring
            rw [hrew]; exact step k n l m hn hl hm (by omega) (by omega)

end MetaMathlibExt
