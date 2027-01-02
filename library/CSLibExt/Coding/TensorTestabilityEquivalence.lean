/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.TensorTestability
public import MathlibExt.Combinatorics.Coding.GoodLTC.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Equivalence of agreement testability and robust testability of tensor codes

For binary linear codes of positive relative distance, agreement testability and robust
testability of their tensor code are equivalent up to positive constants that depend only on the
testability constant and the two relative distances.

A matrix with `n₁` rows has at most `n₁` nonzero entries in each nonzero column, and at least
`δ₁ n₁` if its columns lie in a code of relative distance at least `δ₁`. So the number of nonzero
columns and the weight bound each other, and the same holds for the rows.

## References

* [I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, *Locally testable codes with constant
  rate, distance, and locality* (Lemma 2.9, p. 9, and Appendix A, pp. 36-37)][dinur2021ltc] (not
  read; unverified).
-/

@[expose] public section

namespace Cslib.CodingTheory.LinearCode

open MathlibExt.Combinatorics.GoodLTC

variable {n₁ n₂ : ℕ}

private theorem norm_sub {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingNorm (x - y) = hammingDist x y := by
  simp only [hammingNorm, hammingDist, Pi.sub_apply, ne_eq, sub_eq_zero]

/-- The number of columns in which two matrices differ. -/
private abbrev colDiff (c w : Fin n₁ × Fin n₂ → ZMod 2) : ℕ :=
  (Finset.univ.filter fun j : Fin n₂ => (fun i => c (i, j)) ≠ fun i => w (i, j)).card

/-- The number of rows in which two matrices differ. -/
private abbrev rowDiff (r w : Fin n₁ × Fin n₂ → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n₁ => (fun j => r (i, j)) ≠ fun j => w (i, j)).card

private theorem dist_eq_sum_col (c w : Fin n₁ × Fin n₂ → ZMod 2) :
    hammingDist c w = ∑ j, hammingDist (fun i => c (i, j)) fun i => w (i, j) := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fintype.sum_prod_type_right]

private theorem dist_eq_sum_row (c w : Fin n₁ × Fin n₂ → ZMod 2) :
    hammingDist c w = ∑ i, hammingDist (fun j => c (i, j)) fun j => w (i, j) := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fintype.sum_prod_type]

private theorem dist_le_col (c w : Fin n₁ × Fin n₂ → ZMod 2) :
    hammingDist c w ≤ colDiff c w * n₁ := by
  rw [dist_eq_sum_col, colDiff, Finset.card_filter, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · simpa using hammingDist_le_card_fintype (x := fun i => c (i, j)) (y := fun i => w (i, j))
  · rw [not_not.1 h, hammingDist_self]
    exact Nat.zero_le _

private theorem dist_le_row (c w : Fin n₁ × Fin n₂ → ZMod 2) :
    hammingDist c w ≤ rowDiff c w * n₂ := by
  rw [dist_eq_sum_row, rowDiff, Finset.card_filter, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · simpa using hammingDist_le_card_fintype (x := fun j => c (i, j)) (y := fun j => w (i, j))
  · rw [not_not.1 h, hammingDist_self]
    exact Nat.zero_le _

/-- Two different words of a code of relative distance at least `δ` differ in at least `δ n`
places. -/
private theorem le_dist {n : ℕ} {C : LinearCode (ZMod 2) (Fin n)} {δ : ℝ} (hC : RelDistAtLeast C δ)
    {x y : Fin n → ZMod 2} (hx : x ∈ C) (hy : y ∈ C) (h : x ≠ y) : δ * n ≤ hammingDist x y := by
  rw [hammingDist_eq_hammingNorm]
  exact hC _ (C.add_mem (C.neg_mem hx) hy) fun h0 => h (neg_add_eq_zero.1 h0)

private theorem col_le_dist {C₁ : LinearCode (ZMod 2) (Fin n₁)} {δ : ℝ}
    (hC : RelDistAtLeast C₁ δ) {c w : Fin n₁ × Fin n₂ → ZMod 2}
    (hc : c ∈ columnCode C₁ (Fin n₂)) (hw : w ∈ columnCode C₁ (Fin n₂)) :
    δ * n₁ * colDiff c w ≤ hammingDist c w := by
  rw [dist_eq_sum_col, colDiff, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h
  · rw [mul_one]
    exact le_dist hC (mem_columnCode.1 hc j) (mem_columnCode.1 hw j) h
  · rw [mul_zero]
    exact Nat.cast_nonneg _

private theorem row_le_dist {C₂ : LinearCode (ZMod 2) (Fin n₂)} {δ : ℝ}
    (hC : RelDistAtLeast C₂ δ) {r w : Fin n₁ × Fin n₂ → ZMod 2}
    (hr : r ∈ rowCode (Fin n₁) C₂) (hw : w ∈ rowCode (Fin n₁) C₂) :
    δ * n₂ * rowDiff r w ≤ hammingDist r w := by
  rw [dist_eq_sum_row, rowDiff, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · rw [mul_one]
    exact le_dist hC (mem_rowCode.1 hr i) (mem_rowCode.1 hw i) h
  · rw [mul_zero]
    exact Nat.cast_nonneg _

/-- The distance of a word to a code is attained. -/
private theorem exists_nearest {ι : Type*} [Fintype ι] (D : LinearCode (ZMod 2) ι)
    (f : ι → ZMod 2) : ∃ a ∈ D, (⨅ x : D, (hammingDist f x : ℝ)) = hammingDist f a := by
  obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite (f := fun x : D => (hammingDist f x : ℝ))
  exact ⟨a, a.2, ha.symm⟩

private theorem iInf_le {ι : Type*} [Fintype ι] (D : LinearCode (ZMod 2) ι) (f : ι → ZMod 2)
    {a : ι → ZMod 2} (ha : a ∈ D) : (⨅ x : D, (hammingDist f x : ℝ)) ≤ hammingDist f a :=
  ciInf_le (Set.finite_range fun x : D => (hammingDist f x : ℝ)).bddBelow ⟨a, ha⟩

/-- For matrices without entries, the two numbers of the definition vanish. -/
private theorem diff_eq_zero (h : (n₁ : ℝ) * n₂ = 0) (c r w : Fin n₁ × Fin n₂ → ZMod 2) :
    (colDiff c w : ℝ) / n₂ + (rowDiff r w : ℝ) / n₁ = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · obtain rfl : n₁ = 0 := by exact_mod_cast h
    have : colDiff c w = 0 := by
      rw [colDiff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ => not_not.2 (funext fun i => i.elim0)
    simp [this]
  · obtain rfl : n₂ = 0 := by exact_mod_cast h
    have : rowDiff r w = 0 := by
      rw [rowDiff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun i _ => not_not.2 (funext fun j => j.elim0)
    simp [this]

private theorem agreement_of_robust {δ₁ δ₂ τ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hτ : 0 < τ)
    {C₁ : LinearCode (ZMod 2) (Fin n₁)} {C₂ : LinearCode (ZMod 2) (Fin n₂)}
    (hC₁ : RelDistAtLeast C₁ δ₁) (hC₂ : RelDistAtLeast C₂ δ₂)
    (h : TensorRobustlyTestable C₁ C₂ τ) :
    TensorAgreementTestable C₁ C₂ (1 / (2 * τ * δ₁) + (1 + 1 / (2 * τ)) / δ₂)⁻¹ := by
  intro c hc r hr
  obtain ⟨w, hw, hcw⟩ := exists_nearest (tensorCode C₁ C₂) c
  refine ⟨w, hw, ?_⟩
  rw [norm_sub]
  change _ * ((colDiff c w : ℝ) / n₂ + (rowDiff r w : ℝ) / n₁) ≤ _
  rcases (by positivity : (0 : ℝ) ≤ n₁ * n₂).eq_or_lt with hN | hN
  · rw [diff_eq_zero hN.symm, mul_zero, ← hN, div_zero]
  have hn₁ : (0 : ℝ) < n₁ := lt_of_le_of_ne (Nat.cast_nonneg _) fun h => by simp [← h] at hN
  have hn₂ : (0 : ℝ) < n₂ := lt_of_le_of_ne (Nat.cast_nonneg _) fun h => by simp [← h] at hN
  have hwc : w ∈ columnCode C₁ (Fin n₂) := hw.1
  have hwr : w ∈ rowCode (Fin n₁) C₂ := hw.2
  have h₁ := col_le_dist hC₁ hc hwc
  have h₂ := row_le_dist hC₂ hr hwr
  have h₃ : (hammingDist r w : ℝ) ≤ hammingDist c r + hammingDist c w := by
    exact_mod_cast hammingDist_comm c r ▸ hammingDist_triangle r c w
  have h₄ : 2 * τ * hammingDist c w ≤ hammingDist c r := by
    have h₀ := h c
    have ha := iInf_le (columnCode C₁ (Fin n₂)) c hc
    have hb := iInf_le (rowCode (Fin n₁) C₂) c hr
    rw [hammingDist_self, Nat.cast_zero] at ha
    rw [hcw, ← add_div, div_div, ← mul_div_assoc, div_le_div_iff₀ hN (by positivity)] at h₀
    have h₅ : τ * hammingDist c w * 2 ≤ (⨅ a : columnCode C₁ (Fin n₂), (hammingDist c a : ℝ)) +
        ⨅ b : rowCode (Fin n₁) C₂, (hammingDist c b : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hN
    linarith
  set D : ℝ := (hammingDist c r : ℝ)
  set E : ℝ := (hammingDist c w : ℝ)
  have hE : E ≤ D / (2 * τ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hcol : (colDiff c w : ℝ) / n₂ ≤ 1 / (2 * τ * δ₁) * (D / (n₁ * n₂)) := by
    have : (colDiff c w : ℝ) ≤ D / (2 * τ) / (δ₁ * n₁) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    refine (div_le_div_of_nonneg_right this hn₂.le).trans (le_of_eq ?_)
    field_simp
  have hrow : (rowDiff r w : ℝ) / n₁ ≤ (1 + 1 / (2 * τ)) / δ₂ * (D / (n₁ * n₂)) := by
    have : (rowDiff r w : ℝ) ≤ (D + D / (2 * τ)) / (δ₂ * n₂) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    refine (div_le_div_of_nonneg_right this hn₁.le).trans (le_of_eq ?_)
    field_simp
  have hS : 0 < 1 / (2 * τ * δ₁) + (1 + 1 / (2 * τ)) / δ₂ := by positivity
  rw [inv_mul_le_iff₀ hS, add_mul]
  exact add_le_add hcol hrow

private theorem robust_of_agreement {κ : ℝ} (hκ : 0 < κ)
    {C₁ : LinearCode (ZMod 2) (Fin n₁)} {C₂ : LinearCode (ZMod 2) (Fin n₂)}
    (h : TensorAgreementTestable C₁ C₂ κ) : TensorRobustlyTestable C₁ C₂ (κ / (κ + 1)) := by
  intro f
  rcases (by positivity : (0 : ℝ) ≤ n₁ * n₂).eq_or_lt with hN | hN
  · simp [← hN]
  have hn₁ : (0 : ℝ) < n₁ := lt_of_le_of_ne (Nat.cast_nonneg _) fun h => by simp [← h] at hN
  have hn₂ : (0 : ℝ) < n₂ := lt_of_le_of_ne (Nat.cast_nonneg _) fun h => by simp [← h] at hN
  obtain ⟨c, hc, hfc⟩ := exists_nearest (columnCode C₁ (Fin n₂)) f
  obtain ⟨r, hr, hfr⟩ := exists_nearest (rowCode (Fin n₁) C₂) f
  obtain ⟨w, hw, hcr⟩ := h c hc r hr
  rw [norm_sub] at hcr
  change κ * ((colDiff c w : ℝ) / n₂ + (rowDiff r w : ℝ) / n₁) ≤ _ at hcr
  have hfw := iInf_le (tensorCode C₁ C₂) f hw
  rw [hfc, hfr]
  set A : ℝ := (hammingDist f c : ℝ)
  set B : ℝ := (hammingDist f r : ℝ)
  set T : ℝ := ⨅ x : tensorCode C₁ C₂, (hammingDist f x : ℝ)
  have h₁ : (hammingDist c r : ℝ) ≤ A + B := by
    have := hammingDist_triangle c f r
    rw [hammingDist_comm c f] at this
    exact (Nat.cast_le (α := ℝ).2 this).trans_eq (Nat.cast_add _ _)
  have h₂ : (hammingDist f w : ℝ) ≤ A + hammingDist c w := by
    exact (Nat.cast_le (α := ℝ).2 (hammingDist_triangle f c w)).trans_eq (Nat.cast_add _ _)
  have h₃ : (hammingDist f w : ℝ) ≤ B + hammingDist r w := by
    exact (Nat.cast_le (α := ℝ).2 (hammingDist_triangle f r w)).trans_eq (Nat.cast_add _ _)
  have h₄ : (hammingDist c w : ℝ) ≤ colDiff c w * n₁ := by exact_mod_cast dist_le_col c w
  have h₅ : (hammingDist r w : ℝ) ≤ rowDiff r w * n₂ := by exact_mod_cast dist_le_row r w
  have h₆ : κ * (colDiff c w * n₁ + rowDiff r w * n₂) ≤ hammingDist c r := by
    have : κ * ((colDiff c w : ℝ) / n₂ + (rowDiff r w : ℝ) / n₁) =
        κ * (colDiff c w * n₁ + rowDiff r w * n₂) / (n₁ * n₂) := by
      field_simp
    rwa [this, div_le_div_iff_of_pos_right hN] at hcr
  have h₇ : 2 * T ≤ A + B + (colDiff c w * n₁ + rowDiff r w * n₂) := by linarith
  have h₈ : 2 * (κ * T) ≤ (κ + 1) * (A + B) := by
    have := mul_le_mul_of_nonneg_left h₇ hκ.le
    linarith
  rw [← add_div, div_div, ← mul_div_assoc, div_le_div_iff₀ hN (by positivity)]
  have h₉ : κ / (κ + 1) * T ≤ (A + B) / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have := mul_le_mul_of_nonneg_right h₉ (by positivity : (0 : ℝ) ≤ n₁ * n₂ * 2)
  linarith

/-- **Agreement testability and robust testability of tensor codes are equivalent.** Let
$C_1 \subseteq \mathbb{F}_2^{n_1}$ and $C_2 \subseteq \mathbb{F}_2^{n_2}$ be linear codes whose
relative distances are at least $\delta_1 > 0$ and $\delta_2 > 0$: every nonzero codeword of
$C_i$ has Hamming weight at least $\delta_i n_i$. Then the two notions are equivalent up to
constants depending on $\kappa$ or $\tau$ and the distances:

* for all $\delta_1, \delta_2, \tau > 0$ there is $\kappa > 0$ such that for all such codes, if
  $C_1 \otimes C_2$ is $\tau$-robustly testable then it is $\kappa$-agreement testable;
* for all $\delta_1, \delta_2, \kappa > 0$ there is $\tau > 0$ such that for all such codes, if
  $C_1 \otimes C_2$ is $\kappa$-agreement testable then it is $\tau$-robustly testable.

Agreement testability is `TensorAgreementTestable` and robust testability is
`TensorRobustlyTestable`, in relative Hamming distance.

Sources: [I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes, *Locally testable codes with constant
rate, distance, and locality* (Lemma 2.9, p. 9, proved as Claims A.1 and A.2 in Appendix A, pp.
36-37)][dinur2021ltc]; its refereed version is [I. Dinur, S. Evra, R. Livne, A. Lubotzky, S. Mozes,
*Locally testable codes with constant rate, distance, and locality*, STOC 2022 (pp.
357-374)][dinur2022ltc] (not read; unverified). The source states the two directions with explicit
constants and with $\delta_i$ the relative distance of $C_i$ itself.

Source claims: Lemma 2.9 takes $\delta_i = \mathrm{dist}(C_i)$ and gives
$\kappa^{-1} = \frac{1}{2\delta_1 \tau} + \frac{1 + 1/(2\tau)}{\delta_2}$ in the first direction
and $\tau = \frac{\kappa}{2(\kappa + 1)}$, which depends on $\kappa$ only, in the second. The
source calls the equivalence well known and cites Dinur and Harsha (2009) for it (Section 2,
p. 9). -/
theorem tensorRobustlyTestable_tensorAgreementTestable_equivalent :
    (∀ δ₁ δ₂ τ : ℝ, 0 < δ₁ → 0 < δ₂ → 0 < τ → ∃ κ : ℝ, 0 < κ ∧
      ∀ (n₁ n₂ : ℕ) (C₁ : LinearCode (ZMod 2) (Fin n₁)) (C₂ : LinearCode (ZMod 2) (Fin n₂)),
        RelDistAtLeast C₁ δ₁ → RelDistAtLeast C₂ δ₂ →
          TensorRobustlyTestable C₁ C₂ τ → TensorAgreementTestable C₁ C₂ κ) ∧
    (∀ δ₁ δ₂ κ : ℝ, 0 < δ₁ → 0 < δ₂ → 0 < κ → ∃ τ : ℝ, 0 < τ ∧
      ∀ (n₁ n₂ : ℕ) (C₁ : LinearCode (ZMod 2) (Fin n₁)) (C₂ : LinearCode (ZMod 2) (Fin n₂)),
        RelDistAtLeast C₁ δ₁ → RelDistAtLeast C₂ δ₂ →
          TensorAgreementTestable C₁ C₂ κ → TensorRobustlyTestable C₁ C₂ τ) := by
  refine ⟨fun δ₁ δ₂ τ hδ₁ hδ₂ hτ => ⟨(1 / (2 * τ * δ₁) + (1 + 1 / (2 * τ)) / δ₂)⁻¹, by positivity,
    fun n₁ n₂ C₁ C₂ hC₁ hC₂ h => agreement_of_robust hδ₁ hδ₂ hτ hC₁ hC₂ h⟩,
    fun δ₁ δ₂ κ _ _ hκ => ⟨κ / (κ + 1), by positivity,
      fun n₁ n₂ C₁ C₂ _ _ h => robust_of_agreement hκ h⟩⟩

end Cslib.CodingTheory.LinearCode
