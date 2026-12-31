/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy

import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.BalogSzemerediGowersExtraction
import MathlibExt.Combinatorics.Additive.Energy

/-!
# Additive energy to small-doubling bridge in abelian groups

Cauchy–Schwarz lower bounds for additive and multiplicative energy, Balog–Szemerédi–Gowers
extraction of a large low-doubling subset from high energy, and Plünnecke–Ruzsa bounds for
iterated sumsets, assembled into `additive_energy_small_doubling_bridge`. The extraction step
applies `Finset.exists_subset_card_div_le_of_le_mulEnergy`, the popular-products and
popular-quotients counting argument in multiplicative notation, with additive versions generated
by `to_additive`.

Source: T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006), §2.5,
Theorem 2.29 and §6.5, DOI: 10.1017/cbo9780511755149.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.AdditiveEnergySmallDoublingWanted

open Finset
open scoped Pointwise

-- Energy extraction with explicit absolute constants `c₁ = 1/4`, `C₁ = 1`, `C₂ = 2097152`.
@[to_additive]
private lemma extract_poly_mul (H : Type*) [CommGroup H] [DecidableEq H]
    (A : Finset H) (K : ℝ) (hA : A.Nonempty) (hK : 1 ≤ K)
    (hE : (A.card : ℝ) ^ 3 / K ≤ (Finset.mulEnergy A A : ℝ)) :
    ∃ A' : Finset H, A' ⊆ A ∧ A'.Nonempty ∧
      (1 / 4 : ℝ) * K ^ (-(1 : ℝ)) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ((A' / A').card : ℝ) ≤ 2097152 * K ^ (2097152 : ℝ) * (A'.card : ℝ) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨_, U, hUA, hsize, hdiff⟩ := exists_subset_card_div_le_of_le_mulEnergy
    (d := 1 / (2 * K)) (by positivity) hA (by convert hE using 1; field_simp)
  have hAU : (A.card : ℝ) ≤ 4 * K * U.card := by field_simp at hsize; norm_num at hsize; exact hsize
  refine ⟨U, hUA, card_pos.mp ?_, ?_, ?_⟩
  · exact_mod_cast (by positivity : (0 : ℝ) < 1 / (2 * K) * A.card / 2).trans_le hsize
  · convert hsize using 1
    rw [Real.rpow_neg_one]
    field_simp
    norm_num
  · calc
      ((U / U).card : ℝ) ≤ 1024 * A.card / (1 / (2 * K)) ^ 9 := hdiff
      _ = 524288 * K ^ 9 * A.card := by field_simp; norm_num
      _ ≤ 524288 * K ^ 9 * (4 * K * U.card) := by gcongr
      _ = 2097152 * K ^ (10 : ℝ) * U.card := by norm_cast; ring
      _ ≤ 2097152 * K ^ (2097152 : ℝ) * U.card := by gcongr; norm_num

@[to_additive energy_sum_pair]
private lemma energy_product_pair (H : Type*) [CommGroup H] [DecidableEq H]
    (A B : Finset H) (hA : A.Nonempty) (hB : B.Nonempty) :
    (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 / ((A * B).card : ℝ) ≤
      (Finset.mulEnergy A B : ℝ) := by
  have hpos : (0 : ℝ) < (A * B).card := by exact_mod_cast (hA.mul hB).card_pos
  apply (div_le_iff₀ hpos).2
  have h : (A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2 ≤
      ((A * B).card : ℝ) * (Finset.mulEnergy A B : ℝ) := by
    exact_mod_cast Finset.le_card_mul_mul_mulEnergy A B
  simpa only [mul_comm] using h

@[to_additive energy_sum]
private lemma energy_product (H : Type*) [CommGroup H] [DecidableEq H]
    (A : Finset H) (hA : A.Nonempty) :
    (A.card : ℝ) ^ 4 / ((A * A).card : ℝ) ≤ (Finset.mulEnergy A A : ℝ) := by
  simpa only [← pow_add] using energy_product_pair H A A hA hA

@[to_additive energy_difference]
private lemma energy_quotient (H : Type*) [CommGroup H] [DecidableEq H]
    (A : Finset H) (hA : A.Nonempty) :
    (A.card : ℝ) ^ 4 / ((A / A).card : ℝ) ≤ (Finset.mulEnergy A A : ℝ) := by
  simpa only [Finset.card_inv, ← div_eq_mul_inv, Finset.mulEnergy_inv_right, ← pow_add] using
    energy_product_pair H A A⁻¹ hA hA.inv

@[to_additive iterated_difference]
private lemma iterated_quotient (H : Type*) [CommGroup H] [DecidableEq H]
    (A : Finset H) (hA : A.Nonempty) (D : ℝ)
    (hD : ((A / A).card : ℝ) ≤ D * (A.card : ℝ)) (k l : ℕ) :
    (((A ^ k) / (A ^ l)).card : ℝ) ≤ D ^ (k + l) * (A.card : ℝ) := by
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hpr := Finset.pluennecke_ruzsa_inequality_pow_div_pow_div hA A k l
  have hreal : (((A ^ k) / (A ^ l)).card : ℝ) ≤
      (((A / A).card : ℝ) / (A.card : ℝ)) ^ (k + l) * (A.card : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).2 hpr
    simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using hcast
  have hratio : ((A / A).card : ℝ) / (A.card : ℝ) ≤ D :=
    (div_le_iff₀ hcard).2 hD
  exact hreal.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hratio _) (by positivity))

/-- **Additive energy to small-doubling bridge in abelian groups.** There are absolute constants
$c_1, C_1, C_2 > 0$ such that for every abelian group, every finite nonempty set $A$ and every
real $K \ge 1$: the Cauchy–Schwarz bounds $E_+(A) \ge |A|^4 / |A + A|$ and
$E_+(A) \ge |A|^4 / |A - A|$ hold; if $E_+(A) \ge |A|^3 / K$ then some nonempty $A' \subseteq A$
has $|A'| \ge c_1 K^{-C_1} |A|$ and $|A' - A'| \le C_2 K^{C_2} |A'|$, and moreover
$|kA' - lA'| \le (C_2 K^{C_2})^{k+l} |A'|$ for all $k, l \ge 0$. The identical statement holds in
multiplicative notation for $E_\times(A)$, with product, quotient and iterated product/quotient
sets (in particular over $\mathbb{F}_p^\times$). Here `Finset.addEnergy A A` (resp.
`Finset.mulEnergy A A`) counts the page's additive (resp. multiplicative) quadruples up to
relabelling, and `k • A'` (resp. `A' ^ k`) is the $k$-fold sumset (resp. product set) by
`Finset.mem_nsmul` (resp. `Finset.mem_pow`). Finiteness is `Finset`; `DecidableEq` is the usual
formalization requirement for pointwise operations and energy.

Source: T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006), §2.5,
Theorem 2.29 and §6.5, DOI: 10.1017/cbo9780511755149. -/
public theorem additive_energy_small_doubling_bridge :
    ∃ (c₁ C₁ C₂ : ℝ), 0 < c₁ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      (∀ (G : Type*) [AddCommGroup G] [DecidableEq G] (A : Finset G) (K : ℝ),
        A.Nonempty → 1 ≤ K →
        (A.card : ℝ) ^ 4 / ((A + A).card : ℝ) ≤ (Finset.addEnergy A A : ℝ) ∧
        (A.card : ℝ) ^ 4 / ((A - A).card : ℝ) ≤ (Finset.addEnergy A A : ℝ) ∧
        (((A.card : ℝ) ^ 3 / K ≤ (Finset.addEnergy A A : ℝ)) →
          ∃ A' : Finset G, A' ⊆ A ∧ A'.Nonempty ∧
            c₁ * K ^ (-C₁) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
            ((A' - A').card : ℝ) ≤ C₂ * K ^ C₂ * (A'.card : ℝ) ∧
            ∀ k l : ℕ, (((k • A') - (l • A')).card : ℝ) ≤
              (C₂ * K ^ C₂) ^ (k + l) * (A'.card : ℝ))) ∧
      (∀ (H : Type*) [CommGroup H] [DecidableEq H] (A : Finset H) (K : ℝ),
        A.Nonempty → 1 ≤ K →
        (A.card : ℝ) ^ 4 / ((A * A).card : ℝ) ≤ (Finset.mulEnergy A A : ℝ) ∧
        (A.card : ℝ) ^ 4 / ((A / A).card : ℝ) ≤ (Finset.mulEnergy A A : ℝ) ∧
        (((A.card : ℝ) ^ 3 / K ≤ (Finset.mulEnergy A A : ℝ)) →
          ∃ A' : Finset H, A' ⊆ A ∧ A'.Nonempty ∧
            c₁ * K ^ (-C₁) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
            ((A' / A').card : ℝ) ≤ C₂ * K ^ C₂ * (A'.card : ℝ) ∧
            ∀ k l : ℕ, (((A' ^ k) / (A' ^ l)).card : ℝ) ≤
              (C₂ * K ^ C₂) ^ (k + l) * (A'.card : ℝ))) := by
  refine ⟨1 / 4, 1, 2097152, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro G _ _ A K hA hK
    refine ⟨energy_sum G A hA, energy_difference G A hA, fun hE ↦ ?_⟩
    obtain ⟨A', hsub, hne, hsize, hd⟩ := extract_poly_add G A K hA hK hE
    exact ⟨A', hsub, hne, hsize, hd, iterated_difference G A' hne _ hd⟩
  · intro H _ _ A K hA hK
    refine ⟨energy_product H A hA, energy_quotient H A hA, fun hE ↦ ?_⟩
    obtain ⟨A', hsub, hne, hsize, hd⟩ := extract_poly_mul H A K hA hK hE
    exact ⟨A', hsub, hne, hsize, hd, iterated_quotient H A' hne _ hd⟩

end MathlibExt.Combinatorics.AdditiveEnergySmallDoublingWanted
