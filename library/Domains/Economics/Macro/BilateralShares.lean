/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Macro.FisherIndex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import MathlibExt.Analysis.Convex.NormalizeWeightsOrZero
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum

/-!
# Bilateral price and quantity indexes

A period has positive prices and a nonnegative, nonzero basket. Price relatives are therefore
positive even for goods not purchased. Logarithms of quantity relatives and logarithmic means
of expenditure shares require strictly positive quantities in both periods.

The classical formulas use `MathlibExt.Economics.Macro.FisherIndex` on the full set of goods.

## References

* Konüs (1939), The Problem of the True Index of the Cost of Living, Econometrica 7, 10–29
  (not read; unverified).
* Diewert (1976), Exact and superlative index numbers, Journal of Econometrics 4, 115–145
  (not read; unverified).
-/

@[expose] public noncomputable section

namespace BilateralShares

open Convexity.StdSimplex MathlibExt.Economics.Macro.FisherIndex

/-- Prices and a basket of goods for one period. Prices are positive and quantities are
nonnegative, with at least one positive quantity, so the set of goods is nonempty. -/
structure Period (I : Type*) where
  p : I → ℝ
  q : I → ℝ
  pos : ∀ i, 0 < p i
  nonneg : ∀ i, 0 ≤ q i
  someGood : ∃ i, 0 < q i

variable {I : Type*} (x y : Period I)

/-- The domain for both Sato–Vartia indexes and for the Törnqvist quantity index:
every good is purchased in strictly positive quantity in both periods. -/
def Strict : Prop := (∀ i, 0 < x.q i) ∧ ∀ i, 0 < y.q i

variable [Fintype I]

/-- Expenditure on good `i` divided by total expenditure in the period. -/
def share (i : I) : ℝ := x.p i * x.q i / (x.p ⬝ᵥ x.q)

/-- The arithmetic mean of the two expenditure shares, allowing either share to vanish. -/
def average (i : I) : ℝ := (share x i + share y i) / 2

/-- A finite nonnegative nonzero basket has positive value at every period's positive prices.
At its own prices, the expenditure shares are nonnegative and sum to one by
`Convexity.StdSimplex.sum_normalizeWeightsOrZero`. -/
theorem share_distribution :
    (∀ z : Period I, 0 < z.p ⬝ᵥ x.q) ∧ (∀ i, 0 ≤ share x i) ∧ ∑ i, share x i = 1 := by
  obtain ⟨i, hi⟩ := x.someGood
  have hv (z : Period I) : 0 < z.p ⬝ᵥ x.q :=
    Finset.sum_pos' (fun j _ => mul_nonneg (z.pos j).le (x.nonneg j))
      ⟨i, Finset.mem_univ _, mul_pos (z.pos i) hi⟩
  refine ⟨hv, fun j => div_nonneg (mul_nonneg (x.pos j).le (x.nonneg j)) (hv x).le, ?_⟩
  simpa only [share, dotProduct, normalizeWeightsOrZero_eq_div] using
    (sum_normalizeWeightsOrZero (w := fun j => x.p j * x.q j) (hv x).ne')

/-- For two periods with positive prices and nonnegative nonzero baskets, the mean shares
are nonnegative, sum to one, and do not depend on which period comes first. -/
theorem average_distribution :
    (∀ i, 0 ≤ average x y i) ∧ ∑ i, average x y i = 1 ∧ average y x = average x y := by
  obtain ⟨_, hx, sx⟩ := share_distribution x
  obtain ⟨_, hy, sy⟩ := share_distribution y
  refine ⟨fun i => div_nonneg (add_nonneg (hx i) (hy i)) (by norm_num), ?_, ?_⟩
  · unfold average
    rw [← Finset.sum_div, Finset.sum_add_distrib, sx, sy]
    norm_num
  · funext i
    simp only [average, add_comm]

/-- The exponential of the weighted sum of log relatives of two strictly positive vectors.
The positivity arguments restrict the domain, rather than using a value for the log of zero. -/
def logIndex (w a b : I → ℝ) (_ha : ∀ i, 0 < a i) (_hb : ∀ i, 0 < b i) : ℝ :=
  Real.exp (∑ i, w i * Real.log (b i / a i))

/-- **Törnqvist price index.** Use mean expenditure shares to weight the log price changes.
Each period has positive prices and a nonnegative nonzero basket; goods may have zero shares.

Source: Diewert (1976), Exact and superlative index numbers, Journal of Econometrics 4,
115–145 (not read; unverified) -/
def tornqvist : ℝ := logIndex (average x y) x.p y.p x.pos y.pos

/-- **Törnqvist quantity index.** Weight log quantity changes by mean expenditure shares.
All quantities in both periods must be strictly positive. -/
def quantityT (h : Strict x y) : ℝ := logIndex (average x y) x.q y.q h.1 h.2

/-- With positive prices and nonnegative nonzero baskets, the Törnqvist price index is
positive and its logarithm is the mean-share weighted sum of log price relatives. These are
`Real.exp_pos` and `Real.log_exp` for the defining weighted sum. -/
theorem tornqvist_formula : 0 < tornqvist x y ∧
    Real.log (tornqvist x y) = ∑ i, (share x i + share y i) / 2 * Real.log (y.p i / x.p i) :=
  ⟨Real.exp_pos _, Real.log_exp _⟩

/-- With positive prices and quantities in both periods the Törnqvist quantity index is
positive and its logarithm is the mean-share weighted sum of log quantity relatives. These
are `Real.exp_pos` and `Real.log_exp` for the defining weighted sum. -/
theorem quantityT_formula (h : Strict x y) : 0 < quantityT x y h ∧
    Real.log (quantityT x y h) = ∑ i, (share x i + share y i) / 2 * Real.log (y.q i / x.q i) :=
  ⟨Real.exp_pos _, Real.log_exp _⟩

/-- A common positive price multiplier is the Törnqvist price index, even when some goods
are absent from either of the nonnegative nonzero baskets. -/
theorem tornqvist_of_price_scale {c : ℝ} (hc : 0 < c) (hp : ∀ i, y.p i = c * x.p i) :
    tornqvist x y = c := by
  have hr (i) : y.p i / x.p i = c := by rw [hp, mul_div_cancel_right₀ _ (x.pos i).ne']
  unfold tornqvist logIndex
  simp only [hr, ← Finset.sum_mul, (average_distribution x y).2.1, one_mul, Real.exp_log hc]

/-- The logarithmic mean of two positive reals. Equal inputs return that common value. -/
def logMean (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) : ℝ :=
  if a = b then a else (a - b) / (Real.log a - Real.log b)

/-- The logarithmic mean is positive and symmetric for all positive inputs, including ties. -/
theorem logMean_pos_comm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < logMean a b ha hb ∧ logMean b a hb ha = logMean a b ha hb := by
  by_cases he : a = b
  · subst b
    simp [logMean, ha]
  simp only [logMean, ite_eq_right he, ite_eq_right (Ne.symm he)]
  constructor
  · rcases lt_or_gt_of_ne he with h | h
    · exact div_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (Real.log_lt_log ha h))
    · exact div_pos (sub_pos.mpr h) (sub_pos.mpr (Real.log_lt_log hb h))
  · rw [← neg_sub a b, ← neg_sub (Real.log a) (Real.log b), neg_div_neg_eq]

/-- The logarithmic mean of one good's shares in two periods with positive quantities. -/
def meanShare (h : Strict x y) (i : I) : ℝ :=
  logMean (share x i) (share y i)
    (div_pos (mul_pos (x.pos i) (h.1 i)) ((share_distribution x).1 x))
    (div_pos (mul_pos (y.pos i) (h.2 i)) ((share_distribution y).1 y))

/-- **Sato–Vartia weights.** For strictly positive quantities, normalize the logarithmic
means of the expenditure shares by their sum. This sum is strictly positive. -/
def weight (h : Strict x y) : I → ℝ := normalizeWeightsOrZero (meanShare x y h)

/-- For positive prices and quantities in both periods the logarithmic means have positive
total. The normalized weights are positive, sum to one and are unchanged by swapping periods.
Normalization uses `Convexity.StdSimplex.sum_normalizeWeightsOrZero`. -/
theorem weight_distribution (h : Strict x y) :
    0 < ∑ i, meanShare x y h i ∧ (∀ i, 0 < weight x y h i) ∧
      ∑ i, weight x y h i = 1 ∧ weight y x h.symm = weight x y h := by
  have hm (i : I) : 0 < meanShare x y h i ∧ meanShare y x h.symm i = meanShare x y h i :=
    logMean_pos_comm _ _
  obtain ⟨j, _⟩ := x.someGood
  have ht : 0 < ∑ i, meanShare x y h i :=
    Finset.sum_pos (fun i _ => (hm i).1) ⟨j, Finset.mem_univ j⟩
  refine ⟨ht, fun i => ?_, sum_normalizeWeightsOrZero ht.ne', ?_⟩
  · rw [weight, normalizeWeightsOrZero_eq_div]
    exact div_pos (hm i).1 ht
  · exact congrArg normalizeWeightsOrZero (funext fun i => (hm i).2)

/-- The Sato–Vartia price index weights log price changes by the normalized logarithmic
means of the shares. Quantities must be strictly positive in both periods. -/
def satoVartia (h : Strict x y) : ℝ := logIndex (weight x y h) x.p y.p x.pos y.pos

/-- The Sato–Vartia quantity index uses the same weights for log quantity changes, with
strictly positive quantities in both periods. -/
def quantitySV (h : Strict x y) : ℝ := logIndex (weight x y h) x.q y.q h.1 h.2

/-- **Sato–Vartia price formula.** With positive prices and quantities in both periods,
the price index is positive and its logarithm is the normalized sum of log price relatives
weighted by the logarithmic means of the two shares. -/
theorem satoVartia_formula (h : Strict x y) : 0 < satoVartia x y h ∧
    Real.log (satoVartia x y h) =
      ∑ i, meanShare x y h i / (∑ j, meanShare x y h j) * Real.log (y.p i / x.p i) := by
  refine ⟨Real.exp_pos _, ?_⟩
  simp only [satoVartia, logIndex, Real.log_exp, weight, normalizeWeightsOrZero_eq_div]

/-- **Sato–Vartia quantity formula.** With positive prices and quantities in both periods,
the quantity index is positive and its logarithm is the normalized sum of log quantity
relatives weighted by the logarithmic means of the two shares. -/
theorem quantitySV_formula (h : Strict x y) : 0 < quantitySV x y h ∧
    Real.log (quantitySV x y h) =
      ∑ i, meanShare x y h i / (∑ j, meanShare x y h j) * Real.log (y.q i / x.q i) := by
  refine ⟨Real.exp_pos _, ?_⟩
  simp only [quantitySV, logIndex, Real.log_exp, weight, normalizeWeightsOrZero_eq_div]

private theorem logIndex_reverse (w a b : I → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    logIndex w b a hb ha = (logIndex w a b ha hb)⁻¹ := by
  unfold logIndex
  rw [← Real.exp_neg, ← Finset.sum_neg_distrib]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_div (ha i).ne' (hb i).ne', Real.log_div (hb i).ne' (ha i).ne',
    ← mul_neg, neg_sub]

/-- Swapping two periods inverts the Törnqvist price index, including for nonnegative
nonzero baskets with some zero components. -/
theorem tornqvist_reverse : tornqvist y x = (tornqvist x y)⁻¹ := by
  unfold tornqvist
  rw [(average_distribution x y).2.2]
  exact logIndex_reverse _ _ _ _ _

/-- For positive quantities and prices in both periods, swapping the periods inverts both
Sato–Vartia indexes and the Törnqvist quantity index. -/
theorem strict_reverse (h : Strict x y) :
    satoVartia y x h.symm = (satoVartia x y h)⁻¹ ∧
    quantityT y x h.symm = (quantityT x y h)⁻¹ ∧
    quantitySV y x h.symm = (quantitySV x y h)⁻¹ := by
  unfold satoVartia quantityT quantitySV
  rw [(weight_distribution x y h).2.2.2, (average_distribution x y).2.2]
  exact ⟨logIndex_reverse _ _ _ _ _, logIndex_reverse _ _ _ _ _, logIndex_reverse _ _ _ _ _⟩

/-! ### Classical indexes and the product test -/

/-- **Classical bilateral formulas.** For positive prices and nonnegative nonzero baskets,
`laspeyres`, `paasche` and `fisherIndex` on all goods give the price ratios and their
geometric mean. With prices and quantities exchanged they give the quantity ratios at base
and current prices and their geometric mean. Both statements use the definitions in
`MathlibExt.Economics.Macro.FisherIndex` and `dotProduct_comm`. -/
theorem classical_formulas :
    laspeyres x.p y.p x.q Finset.univ = (y.p ⬝ᵥ x.q) / (x.p ⬝ᵥ x.q) ∧
    paasche x.p y.p y.q Finset.univ = (y.p ⬝ᵥ y.q) / (x.p ⬝ᵥ y.q) ∧
    fisherIndex x.p y.p x.q y.q Finset.univ =
      Real.sqrt ((y.p ⬝ᵥ x.q) / (x.p ⬝ᵥ x.q) * ((y.p ⬝ᵥ y.q) / (x.p ⬝ᵥ y.q))) ∧
    laspeyres x.q y.q x.p Finset.univ = (x.p ⬝ᵥ y.q) / (x.p ⬝ᵥ x.q) ∧
    paasche x.q y.q y.p Finset.univ = (y.p ⬝ᵥ y.q) / (y.p ⬝ᵥ x.q) ∧
    fisherIndex x.q y.q x.p y.p Finset.univ =
      Real.sqrt ((x.p ⬝ᵥ y.q) / (x.p ⬝ᵥ x.q) * ((y.p ⬝ᵥ y.q) / (y.p ⬝ᵥ x.q))) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [dotProduct_comm x.p y.q, dotProduct_comm x.p x.q]
    rfl
  · rw [dotProduct_comm y.p y.q, dotProduct_comm y.p x.q]
    rfl
  · rw [dotProduct_comm x.p y.q, dotProduct_comm x.p x.q, dotProduct_comm y.p y.q,
      dotProduct_comm y.p x.q]
    rfl

/-- **Fisher product test.** For any two periods with positive prices and nonnegative
nonzero baskets, the Fisher price index times its quantity counterpart equals current
expenditure divided by base expenditure. Individual quantities may vanish.

Source: Diewert (1976), Exact and superlative index numbers, Journal of Econometrics 4,
115–145 (not read; unverified) -/
theorem fisher_product :
    fisherIndex x.p y.p x.q y.q Finset.univ * fisherIndex x.q y.q x.p y.p Finset.univ =
      (y.p ⬝ᵥ y.q) / (x.p ⬝ᵥ x.q) := by
  obtain ⟨_, _, hp, _, _, hq⟩ := classical_formulas x y
  have h₀₀ := (share_distribution x).1 x
  have h₁₀ := (share_distribution x).1 y
  have h₀₁ := (share_distribution y).1 x
  have h₁₁ := (share_distribution y).1 y
  have hp' := mul_pos (div_pos h₁₀ h₀₀) (div_pos h₁₁ h₀₁)
  rw [hp, hq, ← Real.sqrt_mul hp'.le, mul_comm ((x.p ⬝ᵥ y.q) / (x.p ⬝ᵥ x.q)),
    mul_mul_mul_comm, div_mul_div_cancel₀' h₁₀.ne', div_mul_div_cancel₀ h₀₁.ne',
    Real.sqrt_mul_self (div_pos h₁₁ h₀₀).le]

end BilateralShares
