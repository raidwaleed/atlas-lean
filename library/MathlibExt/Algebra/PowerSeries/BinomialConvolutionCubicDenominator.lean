/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PowerSeries.BinomialProductGeometric
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Binomial products with a common cubic denominator

Expand the two series in geometric series, then group the binomial product by diagonal and
complementary pairs of roots. The complementary pair omitting `α i` has sum `-A - α i`,
which accounts for the factor `1 / (1 + A * X)`.
-/

namespace MetaMathlibExt

open PowerSeries

namespace BinomialConvolutionCubicDenominator

variable {K : Type*} [Field K]

private noncomputable def factor (a : K) : K⟦X⟧ := 1 - C a * X

private noncomputable def polyFactor (a : K) : Polynomial K :=
  1 - Polynomial.C a * Polynomial.X

private theorem coe_polyFactor (a : K) : (polyFactor a : K⟦X⟧) = factor a := by
  simp [polyFactor, factor]

private theorem constantCoeff_factor (a : K) : constantCoeff (factor a) = 1 := by
  simp [factor]

private noncomputable def geomSum (a w : Fin 3 → K) : K⟦X⟧ :=
  ∑ i, C (w i) * (factor (a i))⁻¹

private noncomputable def numerator (a w : Fin 3 → K) : Polynomial K :=
  Polynomial.C (w 0) * polyFactor (a 1) * polyFactor (a 2) +
  Polynomial.C (w 1) * polyFactor (a 0) * polyFactor (a 2) +
  Polynomial.C (w 2) * polyFactor (a 0) * polyFactor (a 1)

private theorem natDegree_polyFactor (a : K) : (polyFactor a).natDegree ≤ 1 := by
  unfold polyFactor
  exact Polynomial.natDegree_sub_le_of_le (m := 1) (n := 1) (by simp)
    (Polynomial.natDegree_mul_le.trans (by simp))

private theorem natDegree_numerator (a w : Fin 3 → K) : (numerator a w).natDegree ≤ 2 := by
  have h (x y z : K) : (Polynomial.C x * polyFactor y * polyFactor z).natDegree ≤ 2 :=
    Polynomial.natDegree_mul_le.trans
      (add_le_add (Polynomial.natDegree_mul_le.trans (by simpa using natDegree_polyFactor y))
        (natDegree_polyFactor z))
  exact Polynomial.natDegree_add_le_of_le
    (Polynomial.natDegree_add_le_of_le (h ..) (h ..)) (h ..)

/-- Over a field, if $d = (1 - aX)bc$ for power series $b,c,d$ and a scalar $a$, multiplying
$w/(1 - aX)$ by $d$ gives $wbc$ for any scalar $w$. -/
private theorem weighted_geom_mul {a w : K} {b c d : K⟦X⟧} (hd : d = factor a * b * c) :
    C w * (factor a)⁻¹ * d = C w * b * c := by
  rw [hd, ← mul_assoc, ← mul_assoc, mul_assoc (C w) _ (factor a),
    PowerSeries.inv_mul_cancel _ (by simp [constantCoeff_factor]), mul_one]

private theorem geomSum_mul (a w : Fin 3 → K) :
    geomSum a w * (∏ i, factor (a i)) = (numerator a w : K⟦X⟧) := by
  rw [geomSum, Fin.sum_univ_three, Fin.prod_univ_three]
  simp only [numerator, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, coe_polyFactor,
    add_mul]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals
    apply weighted_geom_mul
    ac_rfl

private theorem geomSum_eq_mul_inv (a w : Fin 3 → K) :
    geomSum a w = (numerator a w : K⟦X⟧) * (∏ i, factor (a i))⁻¹ := by
  rw [← geomSum_mul, mul_assoc, PowerSeries.mul_inv_cancel, mul_one]
  simp [constantCoeff_factor, Fin.prod_univ_three]

private theorem exists_geomSum (a : Fin 3 → K)
    (hinj : Function.Injective a) (p : Polynomial K) (hp : p.degree < 3) (f : K⟦X⟧)
    (hf : f * ∏ i, factor (a i) = (p : K⟦X⟧)) : ∃ w, f = geomSum a w := by
  have h01 : a 0 - a 1 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h02 : a 0 - a 2 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h12 : a 1 - a 2 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h10 : a 1 - a 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h20 : a 2 - a 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have h21 : a 2 - a 1 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  -- Lagrange weights; a zero root is allowed (its factor is then `1`).
  let r (t : K) := p.coeff 0 * t ^ 2 + p.coeff 1 * t + p.coeff 2
  let weight (i j k : Fin 3) := r (a i) / ((a i - a j) * (a i - a k))
  let w := ![weight 0 1 2, weight 1 0 2, weight 2 0 1]
  have hn : numerator a w = p := by
    have hdeg : p.natDegree ≤ 2 := by
      by_cases h : p = 0
      · simp [h]
      exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt h).2 hp)
    apply (Polynomial.ext_iff_natDegree_le (natDegree_numerator a w) hdeg).2
    intro i hi
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals
      simp [numerator, polyFactor, w, weight, r, mul_sub, ← mul_assoc, Polynomial.coeff_mul_C]
      field_simp
      ring
  refine ⟨w, ?_⟩
  apply mul_right_cancel₀ (b := ∏ i, factor (a i))
  · exact fun h ↦ by
      have h0 := congrArg constantCoeff h
      simp [Fin.prod_univ_three, constantCoeff_factor] at h0
  · rw [hf, geomSum_mul, hn]

private theorem cubic_expansion (a b c : K) :
    factor a * factor b * factor c =
      1 - C (a + b + c) * X + C (a * b + a * c + b * c) * X ^ 2 -
        C (a * b * c) * X ^ 3 := by
  simp only [factor, map_add, map_mul]
  ring

private theorem binomialProduct_add_left (f g h : K⟦X⟧) :
    binomialProduct (f + g) h = binomialProduct f h + binomialProduct g h := by
  ext n
  simp only [coeff_binomialProduct, map_add, add_mul, mul_add, Finset.sum_add_distrib]

private theorem binomialProduct_add_right (f g h : K⟦X⟧) :
    binomialProduct f (g + h) = binomialProduct f g + binomialProduct f h := by
  ext n
  simp only [coeff_binomialProduct, map_add, mul_add, Finset.sum_add_distrib]

private theorem coeff_inv_factor (a : K) (n : ℕ) : coeff n (factor a)⁻¹ = a ^ n := by
  have h : (mk fun j ↦ a ^ j) * (1 - C a * X) = 1 := by
    simpa [rescale_mk, Pi.one_apply] using
      congrArg (rescale a) (mk_one_mul_one_sub_eq_one K)
  rw [factor, (inv_eq_iff_mul_eq_one (by simp)).2 h, coeff_mk]

private theorem binomialProduct_weighted_geom (a b x y : K) :
    binomialProduct (C x * (factor a)⁻¹) (C y * (factor b)⁻¹) =
      C (x * y) * (factor (a + b))⁻¹ := by
  ext n
  simp only [coeff_binomialProduct, coeff_C_mul, coeff_inv_factor, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem binomialProduct_geomSum (a x y : Fin 3 → K) (A : K)
    (hA : A = -(a 0 + a 1 + a 2)) :
    binomialProduct (geomSum a x) (geomSum a y) =
      geomSum (fun i ↦ 2 * a i) (fun i ↦ x i * y i) +
        binomialProduct (factor (-A))⁻¹
          (geomSum (fun i ↦ -a i)
            ![x 1 * y 2 + x 2 * y 1, x 0 * y 2 + x 2 * y 0, x 0 * y 1 + x 1 * y 0]) := by
  rw [← one_mul ((factor (-A))⁻¹), ← (map_one (C : K →+* K⟦X⟧))]
  have h01 : -A + -a 2 = a 0 + a 1 := by rw [hA]; ring
  have h02 : -A + -a 1 = a 0 + a 2 := by rw [hA]; ring
  have h12 : -A + -a 0 = a 1 + a 2 := by rw [hA]; ring
  simp only [geomSum, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, binomialProduct_add_left,
    binomialProduct_add_right,
    binomialProduct_weighted_geom, one_mul, h01, h02, h12, two_mul, map_add, add_mul]
  rw [add_comm (a 1) (a 0), add_comm (a 2) (a 0), add_comm (a 2) (a 1)]
  ring

end BinomialConvolutionCubicDenominator

open BinomialConvolutionCubicDenominator

/-- **Binomial products of series with a cubic denominator.** Let $K$ be a field (of any
characteristic), let $A, B, C \in K$, and let $D(x) = 1 + Ax + Bx^2 + Cx^3$. Suppose that
$D(x) = \prod_{i=1}^{3} (1 - \alpha_i x)$ with pairwise distinct
$\alpha_1, \alpha_2, \alpha_3 \in K$ (some $\alpha_i$ may be $0$). Let $r$ and $s$ be power
series over $K$ such that $r D$ and $s D$ are polynomials of degree less than $3$.
Then there are polynomials $u$, $v$ over $K$ of degree at most $2$ such that

$$r \odot s = \frac{u(x)}{D(2x)} + \frac{1}{1 + Ax} \odot \frac{v(x)}{D(-x)},$$

where $\odot$ is the binomial product.

The second term uses the factor $1/(1 + Ax)$; with $1/(1 - Ax)$ in its place the statement already
fails for the tribonacci series $x/(1 - x - x^2 - x^3)$, where $A = -1$.

Gessel and Kar state this for a field of characteristic $0$ with $C \ne 0$ and
$2\alpha_i \ne \alpha_j + \alpha_k$ whenever $i, j, k \in \{1, 2, 3\}$ are not all equal (which
forces the $\alpha_i$ to be distinct); that case is a special case of the statement here.

Source: Ira M. Gessel and Ishan Kar, *Binomial Convolutions for Rational Power Series*,
Journal of Integer Sequences 27 (2024), Article 24.1.3, Theorem 12 (`jis-2024-24.1.3-thm-12`). -/
public theorem binomialProduct_cubic_denominator {K : Type*} [Field K]
    (A B C' : K) (α : Fin 3 → K)
    (hD : 1 + C A * X + C B * X ^ 2 + C C' * X ^ 3 = ∏ i, (1 - C (α i) * X))
    (hα : Function.Injective α)
    (r s : PowerSeries K) (pr ps : Polynomial K) (hpr : pr.degree < 3) (hps : ps.degree < 3)
    (hr : r * (1 + C A * X + C B * X ^ 2 + C C' * X ^ 3) = (pr : PowerSeries K))
    (hs : s * (1 + C A * X + C B * X ^ 2 + C C' * X ^ 3) = (ps : PowerSeries K)) :
    ∃ u v : Polynomial K, u.natDegree ≤ 2 ∧ v.natDegree ≤ 2 ∧
      binomialProduct r s =
        (u : PowerSeries K) * (1 + C (2 * A) * X + C (4 * B) * X ^ 2 + C (8 * C') * X ^ 3)⁻¹ +
          binomialProduct (1 + C A * X)⁻¹
            ((v : PowerSeries K) * (1 - C A * X + C B * X ^ 2 - C C' * X ^ 3)⁻¹) := by
  have hFac : 1 + C A * X + C B * X ^ 2 + C C' * X ^ 3 = ∏ i, factor (α i) := hD
  have hExp := hFac
  rw [Fin.prod_univ_three, cubic_expansion] at hExp
  have hCoeff (n : ℕ) := congrArg (coeff n) hExp
  simp only [map_add (coeff _), map_sub (coeff _), coeff_C_mul, coeff_X, coeff_X_pow,
    coeff_one] at hCoeff
  have hA : A = -(α 0 + α 1 + α 2) := by simpa using hCoeff 1
  have hB : B = α 0 * α 1 + α 0 * α 2 + α 1 * α 2 := by simpa using hCoeff 2
  have hC' : C' = -(α 0 * α 1 * α 2) := by simpa using hCoeff 3
  obtain ⟨x, hx⟩ := exists_geomSum α hα pr hpr r (hFac ▸ hr)
  obtain ⟨y, hy⟩ := exists_geomSum α hα ps hps s (hFac ▸ hs)
  have hDouble : (∏ i, factor (2 * α i)) =
      1 + C (2 * A) * X + C (4 * B) * X ^ 2 + C (8 * C') * X ^ 3 := by
    rw [Fin.prod_univ_three, cubic_expansion, hA, hB, hC']
    simp only [map_add, map_mul, map_neg, map_ofNat]
    ring
  have hNeg : (∏ i, factor (-α i)) = 1 - C A * X + C B * X ^ 2 - C C' * X ^ 3 := by
    rw [Fin.prod_univ_three, cubic_expansion, hA, hB, hC']
    simp only [map_add, map_mul, map_neg]
    ring
  have hShift : factor (-A) = 1 + C A * X := by simp [factor, sub_eq_add_neg]
  rw [hx, hy, binomialProduct_geomSum α x y A hA, geomSum_eq_mul_inv,
    geomSum_eq_mul_inv (fun i ↦ -α i), hDouble, hNeg, hShift]
  exact ⟨_, _, natDegree_numerator .., natDegree_numerator .., rfl⟩

end MetaMathlibExt
