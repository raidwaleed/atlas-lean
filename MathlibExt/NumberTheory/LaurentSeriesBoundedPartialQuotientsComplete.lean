/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LaurentSeriesConvergentProperties
public import Mathlib.Algebra.Polynomial.FieldDivision
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsFrobenius
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLaurentSubConvergentOrder
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLaurentMobiusOrderIdentities
public import MathlibExt.NumberTheory.LaurentSeriesCloseApproximations
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLasjauniasPartialQuotientBound
public import MathlibExt.NumberTheory.LaurentSeriesBoundedPartialQuotientsLasjauniasUnboundedPartialQuotientsOfSmall
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.LaurentSeries

/-!
# Formal Laurent series with bounded partial quotients

Proofs of 5 theorems from Chaichana, Chitmung, and Laohakosol, *Certain Algebraic Formal
Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57:
- `baumSweet_cubic_boundedPartialQuotients` (Theorem 1),
- `baumSweet_unboundedPartialQuotients` (Theorem 2),
- `baumSweet_exists_root_continuedFraction` (Theorem 3),
- `ayadi_cubic_boundedPartialQuotients` (Corollary 1),
- `baumSweet_x_cubic_partialQuotient_degree_le_two` (Corollary 2).
-/

namespace MetaMathlibExt

@[expose] public noncomputable section

section LaurentContinuedFraction

variable {K : Type*} [Field K]

/-! ### Shared helpers -/

private theorem order_add_eq_left {a b : LaurentSeries K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : a.order < b.order) : (a + b).order = a.order := by
  have htop : a.orderTop < b.orderTop := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero ha, ← HahnSeries.order_eq_orderTop_of_ne_zero hb]
    exact_mod_cast hlt
  have h1 := HahnSeries.orderTop_add_eq_left htop
  have hab : a + b ≠ 0 := by
    intro h0
    rw [h0, HahnSeries.orderTop_zero] at h1
    exact HahnSeries.orderTop_ne_top.mpr ha h1.symm
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hab,
    ← HahnSeries.order_eq_orderTop_of_ne_zero ha] at h1
  exact WithTop.coe_injective h1

private theorem order_sub_eq_left {a b : LaurentSeries K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : a.order < b.order) : (a - b).order = a.order := by
  rw [sub_eq_add_neg]
  exact order_add_eq_left ha (neg_ne_zero.mpr hb) (by rwa [HahnSeries.order_neg])

private theorem order_sub_eq_right {a b : LaurentSeries K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : b.order < a.order) : (a - b).order = b.order := by
  rw [← HahnSeries.order_neg, neg_sub]
  exact order_sub_eq_left hb ha hlt

private theorem order_le_of_coeff_ne_zero {a : LaurentSeries K} {m : ℤ} (hm : a.coeff m ≠ 0) :
    a.order ≤ m := by
  have htop : a.orderTop ≤ (m : WithTop ℤ) := HahnSeries.orderTop_le_of_coeff_ne_zero hm
  have ha : a ≠ 0 := fun h0 => hm (by simp [h0])
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero ha] at htop
  exact WithTop.coe_le_coe.mp htop

private theorem order_add_ge_min {a b : LaurentSeries K} (hab : a + b ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) : min a.order b.order ≤ (a + b).order := by
  have htop := HahnSeries.min_orderTop_le_orderTop_add (x := a) (y := b)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero ha, ← HahnSeries.order_eq_orderTop_of_ne_zero hb,
    ← HahnSeries.order_eq_orderTop_of_ne_zero hab, ← WithTop.coe_min] at htop
  exact WithTop.coe_le_coe.mp htop

private theorem coeff_order_ne_zero {a : LaurentSeries K} (ha : a ≠ 0) :
    a.coeff a.order ≠ 0 :=
  mt HahnSeries.coeff_order_eq_zero.mp ha

private theorem ofPowerSeries_coeff_neg (f : PowerSeries (ZMod 2)) {m : ℤ} (hm : m < 0) :
    (HahnSeries.ofPowerSeries ℤ (ZMod 2) f).coeff m = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩
  simp only [Nat.castOrderEmbedding_apply] at hn
  omega

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries K) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

private theorem order_inv {a : LaurentSeries K} (ha : a ≠ 0) : a⁻¹.order = -a.order := by
  have h := HahnSeries.order_mul ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, HahnSeries.order_one] at h
  omega

private theorem order_pow {a : LaurentSeries K} (ha : a ≠ 0) (k : ℕ) :
    (a ^ k).order = (k : ℤ) * a.order := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, HahnSeries.order_mul (pow_ne_zero k ha) ha, ih]
    push_cast; ring

private theorem order_div {a b : LaurentSeries K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a / b).order = a.order - b.order := by
  rw [div_eq_mul_inv, HahnSeries.order_mul ha (inv_ne_zero hb), order_inv hb]
  ring

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem polyToLaurentInv_pow (P : Polynomial K) (k : ℕ) :
    polyToLaurentInv (P ^ k) = polyToLaurentInv P ^ k := by
  induction k with
  | zero => simp [polyToLaurentInv_one]
  | succ k ih => rw [pow_succ, pow_succ, polyToLaurentInv_mul, ih]

private theorem charTwo_add_self (a : LaurentSeries (ZMod 2)) : a + a = 0 := by
  ext m
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero]
  exact CharTwo.add_self_eq_zero (a.coeff m)

private theorem charTwo_sub_eq_add (a b : LaurentSeries (ZMod 2)) : a - b = a + b := by
  rw [sub_eq_add_neg]
  congr 1
  ext m
  simp only [HahnSeries.coeff_neg]
  exact CharTwo.neg_eq (b.coeff m)

private theorem charTwo_poly_add_self (P : Polynomial (ZMod 2)) : P + P = 0 :=
  CharTwo.add_self_eq_zero P

private theorem charTwo_poly_sub_eq_add (P Q : Polynomial (ZMod 2)) : P - Q = P + Q :=
  CharTwo.sub_eq_add P Q

private theorem poly_add_pow_two_pow (P Q : Polynomial (ZMod 2)) (k : ℕ) :
    (P + Q) ^ (2 ^ k) = P ^ (2 ^ k) + Q ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, pow_two, mul_add, add_mul, add_mul, ← pow_two, ← pow_two,
      ← pow_mul, ← pow_mul, mul_comm (Q ^ (2 ^ k))]
    have h0 : P ^ (2 ^ k) * Q ^ (2 ^ k) + P ^ (2 ^ k) * Q ^ (2 ^ k) = 0 :=
      CharTwo.add_self_eq_zero _
    calc
      P ^ (2 ^ k * 2) + P ^ (2 ^ k) * Q ^ (2 ^ k) +
          (P ^ (2 ^ k) * Q ^ (2 ^ k) + Q ^ (2 ^ k * 2))
        = P ^ (2 ^ k * 2) + (P ^ (2 ^ k) * Q ^ (2 ^ k) + P ^ (2 ^ k) * Q ^ (2 ^ k)) +
            Q ^ (2 ^ k * 2) := by ring
      _ = P ^ (2 ^ k * 2) + Q ^ (2 ^ k * 2) := by rw [h0, add_zero]

private theorem laurent_add_pow_two_pow (a b : LaurentSeries (ZMod 2)) (k : ℕ) :
    (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, pow_two, mul_add, add_mul, add_mul, ← pow_two, ← pow_two,
      ← pow_mul, ← pow_mul, mul_comm (b ^ (2 ^ k))]
    have h0 : a ^ (2 ^ k) * b ^ (2 ^ k) + a ^ (2 ^ k) * b ^ (2 ^ k) = 0 := charTwo_add_self _
    calc
      a ^ (2 ^ k * 2) + a ^ (2 ^ k) * b ^ (2 ^ k) +
          (a ^ (2 ^ k) * b ^ (2 ^ k) + b ^ (2 ^ k * 2))
        = a ^ (2 ^ k * 2) + (a ^ (2 ^ k) * b ^ (2 ^ k) + a ^ (2 ^ k) * b ^ (2 ^ k)) +
            b ^ (2 ^ k * 2) := by ring
      _ = a ^ (2 ^ k * 2) + b ^ (2 ^ k * 2) := by rw [h0, add_zero]

private theorem laurentPartialQuotient_pow_two_pow (α : LaurentSeries (ZMod 2)) (k n : ℕ) :
    laurentPartialQuotient (α ^ (2 ^ k)) n = laurentPartialQuotient α n ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcard : Fintype.card (ZMod 2) = 2 := rfl
    have hstep := (laurentPartialQuotient_pow_card (α ^ (2 ^ k)) n).1
    rw [hcard] at hstep
    rw [pow_succ, pow_mul, hstep, ih, ← pow_mul]

private theorem polyToLaurentInv_neg_one_pow (n : ℕ) :
    polyToLaurentInv ((-1 : Polynomial K) ^ n) = (-1 : LaurentSeries K) ^ n := by
  induction n with
  | zero => simp [polyToLaurentInv_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, polyToLaurentInv_mul, ih,
      show (-1 : Polynomial K) = 0 - 1 by ring, polyToLaurentInv_sub, polyToLaurentInv_zero,
      polyToLaurentInv_one, zero_sub]

private theorem coprime_convergent (α : LaurentSeries K)
    (hα : LaurentIsIrrational α) (n : ℕ) :
    ∃ P Q : Polynomial K, IsCoprime P Q ∧ Q ≠ 0 ∧
      polyToLaurentInv P * laurentConvDen α (n + 1) =
        polyToLaurentInv Q * laurentConvNum α (n + 1) ∧
      (laurentConvDen α (n + 1)).order = -(Q.natDegree : ℤ) := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_polyToLaurentInv_eq_laurentConvNum α (n + 1)
  obtain ⟨Q₀, hQ₀⟩ := exists_polyToLaurentInv_eq_laurentConvDen α (n + 1)
  have hQ₀ne : Q₀ ≠ 0 := by
    intro hz
    have hne := (LaurentConvergent.denominator_step α hα n).1
    exact hne (by rw [← hQ₀, hz, polyToLaurentInv_zero])
  let g := EuclideanDomain.gcd P₀ Q₀
  have hgne : g ≠ 0 := fun hz => hQ₀ne (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_right P₀ Q₀))
  let P := P₀ / g
  let Q := Q₀ / g
  have hPg : P₀ = g * P :=
    (EuclideanDomain.mul_div_cancel' hgne (EuclideanDomain.gcd_dvd_left P₀ Q₀)).symm
  have hQg : Q₀ = g * Q :=
    (EuclideanDomain.mul_div_cancel' hgne (EuclideanDomain.gcd_dvd_right P₀ Q₀)).symm
  have hQne : Q ≠ 0 := fun hz => hQ₀ne (by rw [hQg, hz, mul_zero])
  have hcop : IsCoprime P Q := by
    obtain ⟨u, v, huv⟩ : ∃ u v : Polynomial K, P₀ * u + Q₀ * v = g :=
      ⟨EuclideanDomain.gcdA P₀ Q₀, EuclideanDomain.gcdB P₀ Q₀,
        (EuclideanDomain.gcd_eq_gcd_ab P₀ Q₀).symm⟩
    refine ⟨u, v, ?_⟩
    apply mul_left_cancel₀ hgne
    calc
      g * (u * P + v * Q) = (g * P) * u + (g * Q) * v := by ring
      _ = P₀ * u + Q₀ * v := by rw [← hPg, ← hQg]
      _ = g * 1 := by rw [huv, mul_one]
  -- Actually `P₀, Q₀` are already coprime (since `P₀ * Q_{n-1} - Q₀ * P_{n-1} = ±1`),
  -- so `g` is a unit, hence `Q.natDegree = Q₀.natDegree`.
  have hdeg : Q.natDegree = Q₀.natDegree := by
    -- From `laurentConvergent_properties`, `Q_{n+1}` and `P_{n+1}` satisfy `P_n Q_{n-1} - Q_n
    -- P_{n-1} = ±1`.
    -- Even simpler: prove `g` is a unit by checking `IsCoprime P₀ Q₀` via
    -- `laurentConvergent_properties`!
    obtain ⟨P₁, hP₁⟩ := exists_polyToLaurentInv_eq_laurentConvNum α n
    obtain ⟨Q₁, hQ₁⟩ := exists_polyToLaurentInv_eq_laurentConvDen α n
    have hdet := (laurentConvergent_properties α hα).2.1 n
    have hdet' : polyToLaurentInv (P₀ * Q₁ - Q₀ * P₁) = (-1 : LaurentSeries K) ^ (n + 1) := by
      rw [polyToLaurentInv_sub, polyToLaurentInv_mul, polyToLaurentInv_mul, hP₀, hQ₀, hP₁, hQ₁,
        mul_comm (laurentConvDen α (n + 1)) (laurentConvNum α n)]
      exact hdet
    have h1 : P₀ * Q₁ - Q₀ * P₁ = (-1 : Polynomial K) ^ (n + 1) := by
      apply polyToLaurentInv_injective
      rw [hdet', polyToLaurentInv_neg_one_pow]
    have hgdvd : g ∣ (-1 : Polynomial K) ^ (n + 1) := by
      rw [← h1]
      exact dvd_sub (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left P₀ Q₀) Q₁)
        (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right P₀ Q₀) P₁)
    have hgunit : IsUnit g := isUnit_of_dvd_unit hgdvd (isUnit_neg_one.pow (n + 1))
    have hgd0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hgunit
    rw [hQg, Polynomial.natDegree_mul hgne hQne, hgd0, zero_add]
  refine ⟨P, Q, hcop, hQne, ?_, ?_⟩
  · rw [← hP₀, ← hQ₀, hPg, hQg, polyToLaurentInv_mul, polyToLaurentInv_mul]
    ring
  · rw [← hQ₀, order_polyToLaurentInv, hdeg]

private theorem laurentPolyPart_add (a b : LaurentSeries K) :
    laurentPolyPart (a + b) = laurentPolyPart a + laurentPolyPart b := by
  ext m
  simp only [HahnSeries.coeff_add, laurentPolyPart_coeff]
  split_ifs <;> simp

private theorem laurentPolyPart_polyToLaurentInv (P : Polynomial K) :
    laurentPolyPart (polyToLaurentInv P) = polyToLaurentInv P := by
  ext m
  rw [laurentPolyPart_coeff]
  split_ifs with hm
  · rfl
  · symm
    -- `polyToLaurentInv P` has zero coefficients for `m > 0`.
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [polyToLaurentInv_add, HahnSeries.coeff_add, hp, hq, add_zero]
    | monomial k c =>
      have hmon : polyToLaurentInv (Polynomial.monomial k c) =
          HahnSeries.single (-(k : ℤ)) c := by
        rw [Polynomial.C_mul_X_pow_eq_monomial.symm, polyToLaurentInv_mul, polyToLaurentInv_C,
          polyToLaurentInv_pow, polyToLaurentInv_X, laurentInvVar, HahnSeries.single_pow, one_pow,
          HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
        simp
      rw [hmon, HahnSeries.coeff_single]
      split_ifs with hmk
      · omega
      · rfl

private theorem laurentPolyPart_of_pos_order {a : LaurentSeries K} (ha : ∀ m : ℤ,
  m ≤ 0 → a.coeff m = 0) :
    laurentPolyPart a = 0 := by
  ext m
  rw [laurentPolyPart_coeff, HahnSeries.coeff_zero]
  split_ifs with hm
  · exact ha m hm
  · rfl

private theorem poly_eq_sq_of_derivative_eq_zero (P : Polynomial (ZMod 2))
    (hderiv : Polynomial.derivative P = 0) :
    ∃ Q : Polynomial (ZMod 2), P = Q ^ 2 := by
  let Q : Polynomial (ZMod 2) :=
    ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (P.coeff (2 * i))
  refine ⟨Q, ?_⟩
  ext m
  have hQ2 : (Q ^ 2).coeff m = if Even m then P.coeff m else 0 := by
    have hsq : Q ^ 2 = ∑ i ∈ Finset.range (P.natDegree + 1),
        Polynomial.monomial (2 * i) (P.coeff (2 * i)) := by
      have hsum_sq : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (ZMod 2)),
          (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            show (f a + ∑ i ∈ s, f i) ^ 2 = (f a + ∑ i ∈ s, f i) ^ (2 ^ 1) by simp,
            poly_add_pow_two_pow, pow_one, ih]
      rw [hsum_sq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_two, Polynomial.monomial_mul_monomial, show i + i = 2 * i by omega]
      congr 1
      rcases zmod2_eq_zero_or_one (P.coeff (2 * i)) with h | h <;> simp [h]
    have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial (ZMod 2)),
        (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    rw [hsq, hcoeff_sum]
    split_ifs with heven
    · obtain ⟨k, hk⟩ := heven
      have hm2k : m = 2 * k := by omega
      rw [hm2k]
      by_cases hklt : k < P.natDegree + 1
      · rw [Finset.sum_eq_single k]
        · simp [Polynomial.coeff_monomial]
        · intro i _ hik
          simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
          split_ifs with h
          · omega
          · rfl
        · intro hkmem; exact absurd (Finset.mem_range.mpr hklt) hkmem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hilt : i < P.natDegree + 1 := Finset.mem_range.mp hi
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs with h
        · omega
        · rfl
    · refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      split_ifs with h
      · exfalso; exact heven ⟨i, by omega⟩
      · rfl
  rw [hQ2]
  split_ifs with heven
  · rfl
  · -- Odd `m`: `m = 2 * k + 1`, so `(derivative P).coeff (2 * k) = (2 * k + 1) * P.coeff m =
    -- P.coeff m`.
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 2 * k + 1 := by
      rcases Nat.even_or_odd m with h | ⟨k, hk⟩
      · exact absurd h heven
      · exact ⟨k, hk⟩
    have hd := congrArg (fun R : Polynomial (ZMod 2) => R.coeff (2 * k)) hderiv
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hd
    have hodd : ((2 * k : ℕ) : ZMod 2) + 1 = 1 := by
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, zero_add]
    rw [hodd, mul_one, ← hk] at hd
    exact hd

/-! ### Part 2: Baum–Sweet unbounded partial quotients for higher degrees (Theorem 2) -/

private theorem baumSweet_root_order_zero {n : ℕ} (hn : 1 ≤ n) {g : Polynomial (ZMod 2)}
    (hg : 1 ≤ g.natDegree) {f : LaurentSeries (ZMod 2)}
    (hf : f ^ (2 ^ n + 1) + (polyToLaurentInv g)⁻¹ * f + 1 = 0) :
    f ≠ 0 ∧ f.order = 0 ∧ f.coeff 0 = 1 := by
  have hgne : g ≠ 0 := fun h0 => by simp [h0] at hg
  have hge : polyToLaurentInv g ≠ 0 := polyToLaurentInv_ne_zero g hgne
  have hginv_ne : (polyToLaurentInv g)⁻¹ ≠ 0 := inv_ne_zero hge
  have hginv_ord : ((polyToLaurentInv g)⁻¹).order = (g.natDegree : ℤ) := by
    rw [order_inv (polyToLaurentInv_ne_zero _ (by assumption)), order_polyToLaurentInv, neg_neg]
  have hfne : f ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity), mul_zero, add_zero, zero_add] at hf
    exact one_ne_zero hf
  have h2n : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    simpa using this
  have hford : f.order = 0 := by
    by_contra hne0
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · -- `f.order < 0`: `f^(2^n+1)` has strictly smallest order.
      have h1 : (f ^ (2 ^ n + 1)).order < ((polyToLaurentInv g)⁻¹ * f).order := by
        rw [order_pow hfne, HahnSeries.order_mul hginv_ne hfne, hginv_ord]
        push_cast; nlinarith
      have h2 : (f ^ (2 ^ n + 1)).order < (1 : LaurentSeries (ZMod 2)).order := by
        rw [order_pow hfne, HahnSeries.order_one]
        push_cast; nlinarith
      have hsum_ne : f ^ (2 ^ n + 1) + (polyToLaurentInv g)⁻¹ * f ≠ 0 := by
        intro h0
        have := congrArg (·.order) (eq_neg_of_add_eq_zero_left h0)
        rw [HahnSeries.order_neg] at this
        omega
      have hord1 : (f ^ (2 ^ n + 1) + (polyToLaurentInv g)⁻¹ * f).order =
          (f ^ (2 ^ n + 1)).order := order_add_eq_left (pow_ne_zero _ hfne)
        (mul_ne_zero hginv_ne hfne) h1
      have hord2 := order_add_eq_left hsum_ne one_ne_zero (by rw [hord1]; exact h2)
      rw [hf, HahnSeries.order_zero, hord1, order_pow hfne] at hord2
      push_cast at hord2; nlinarith
    · -- `f.order > 0`: `1` has strictly smallest order.
      have h1 : (1 : LaurentSeries (ZMod 2)).order < (f ^ (2 ^ n + 1)).order := by
        rw [HahnSeries.order_one, order_pow hfne]
        push_cast; nlinarith
      have h2 : (1 : LaurentSeries (ZMod 2)).order < ((polyToLaurentInv g)⁻¹ * f).order := by
        rw [HahnSeries.order_one, HahnSeries.order_mul hginv_ne hfne, hginv_ord]
        omega
      have h3 : (1 : LaurentSeries (ZMod 2)).order <
          (f ^ (2 ^ n + 1) + (polyToLaurentInv g)⁻¹ * f).order := by
        have hsum_ne : f ^ (2 ^ n + 1) + (polyToLaurentInv g)⁻¹ * f ≠ 0 := by
          intro h0
          rw [h0, zero_add] at hf
          exact one_ne_zero hf
        have hmin := order_add_ge_min hsum_ne (pow_ne_zero _ hfne) (mul_ne_zero hginv_ne hfne)
        omega
      have hsum_ne : f ^ (2 ^ n + 1) + (polyToLaurentInv g)⁻¹ * f ≠ 0 := by
        intro h0; rw [h0, zero_add] at hf; exact one_ne_zero hf
      have hord := order_add_eq_left one_ne_zero hsum_ne h3
      rw [add_comm, hf, HahnSeries.order_zero, HahnSeries.order_one] at hord
      -- Wait: `1.order = 0 = 0.order`, so check `coeff 0` instead!
      have hc1 : (f ^ (2 ^ n + 1)).coeff 0 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (by rw [order_pow hfne]; push_cast; nlinarith)
      have hc2 : ((polyToLaurentInv g)⁻¹ * f).coeff 0 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order
          (by rw [HahnSeries.order_mul hginv_ne hfne, hginv_ord]; omega)
      have hc := congrArg (fun s : LaurentSeries (ZMod 2) => s.coeff 0) hf
      simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero, HahnSeries.coeff_one,
        ite_true, hc1, hc2, zero_add] at hc
      exact one_ne_zero hc
  have hc0 : f.coeff 0 = 1 := by
    have hne := coeff_order_ne_zero hfne
    rw [hford] at hne
    rcases zmod2_eq_zero_or_one (f.coeff 0) with h | h
    · exact absurd h hne
    · exact h
  exact ⟨hfne, hford, hc0⟩

private theorem baumSweet_root_irrational {n : ℕ} (hn : 1 ≤ n) {g : Polynomial (ZMod 2)}
    (hg : 1 ≤ g.natDegree) {f : LaurentSeries (ZMod 2)}
    (hf : f ^ (2 ^ n + 1) + (polyToLaurentInv g)⁻¹ * f + 1 = 0) :
    LaurentIsIrrational f := by
  obtain ⟨hfne, hford, _⟩ := baumSweet_root_order_zero hn hg hf
  have hgne : g ≠ 0 := fun h0 => by simp [h0] at hg
  have hge : polyToLaurentInv g ≠ 0 := polyToLaurentInv_ne_zero g hgne
  intro P₀ Q₀ hQ₀ heq
  classical
  -- Reduce to coprime `P, Q`.
  let d := EuclideanDomain.gcd P₀ Q₀
  have hdne : d ≠ 0 := fun hz => hQ₀ (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_right P₀ Q₀))
  let P := P₀ / d
  let Q := Q₀ / d
  have hPd : P₀ = d * P :=
    (EuclideanDomain.mul_div_cancel' hdne (EuclideanDomain.gcd_dvd_left P₀ Q₀)).symm
  have hQd : Q₀ = d * Q :=
    (EuclideanDomain.mul_div_cancel' hdne (EuclideanDomain.gcd_dvd_right P₀ Q₀)).symm
  have hQne : Q ≠ 0 := fun hz => hQ₀ (by rw [hQd, hz, mul_zero])
  have hcop : IsCoprime P Q := by
    obtain ⟨u, v, huv⟩ : ∃ u v : Polynomial (ZMod 2), P₀ * u + Q₀ * v = d :=
      ⟨EuclideanDomain.gcdA P₀ Q₀, EuclideanDomain.gcdB P₀ Q₀,
        (EuclideanDomain.gcd_eq_gcd_ab P₀ Q₀).symm⟩
    refine ⟨u, v, ?_⟩
    apply mul_left_cancel₀ hdne
    calc
      d * (u * P + v * Q) = (d * P) * u + (d * Q) * v := by ring
      _ = P₀ * u + Q₀ * v := by rw [← hPd, ← hQd]
      _ = d * 1 := by rw [huv, mul_one]
  have hfeq : polyToLaurentInv Q * f = polyToLaurentInv P := by
    apply mul_left_cancel₀ (polyToLaurentInv_ne_zero d hdne)
    rw [← mul_assoc, ← polyToLaurentInv_mul, ← hQd, heq, hPd, polyToLaurentInv_mul]
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, polyToLaurentInv_zero] at hfeq
    exact (mul_ne_zero (polyToLaurentInv_ne_zero Q hQne) hfne) hfeq
  -- Multiply `g * f^(2^n+1) + f + g = 0` by `Q^(2^n+1)`:
  -- `g * P^(2^n+1) + P * Q^(2^n) + g * Q^(2^n+1) = 0`.
  have hpoly : g * P ^ (2 ^ n + 1) + P * Q ^ (2 ^ n) + g * Q ^ (2 ^ n + 1) = 0 := by
    apply polyToLaurentInv_injective
    simp only [polyToLaurentInv_add, polyToLaurentInv_mul, polyToLaurentInv_pow,
      polyToLaurentInv_zero]
    have hmul : polyToLaurentInv g * f ^ (2 ^ n + 1) + f + polyToLaurentInv g = 0 := by
      have := congrArg (polyToLaurentInv g * ·) hf
      rw [mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hge, one_mul, mul_one, mul_zero] at this
      exact this
    have hmul2 := congrArg (polyToLaurentInv Q ^ (2 ^ n + 1) * ·) hmul
    rw [mul_zero] at hmul2
    have h1 : polyToLaurentInv Q ^ (2 ^ n + 1) * f ^ (2 ^ n + 1) =
        polyToLaurentInv P ^ (2 ^ n + 1) := by rw [← mul_pow, hfeq]
    have h2 : polyToLaurentInv Q ^ (2 ^ n + 1) * f =
        polyToLaurentInv P * polyToLaurentInv Q ^ (2 ^ n) := by
      rw [pow_succ, mul_assoc, hfeq, mul_comm]
    linear_combination hmul2 - polyToLaurentInv g * h1 - h2
  -- From `hpoly`, `P ∣ g * Q^(2^n+1)` and `Q ∣ g * P^(2^n+1)`, so `P ∣ g` and `Q ∣ g`.
  have hPg : P ∣ g := by
    have hdvd : P ∣ g * Q ^ (2 ^ n + 1) := by
      have h1 : g * Q ^ (2 ^ n + 1) = P * (g * P ^ (2 ^ n) + Q ^ (2 ^ n)) := by
        rw [← add_zero (g * Q ^ (2 ^ n + 1)), ← hpoly]
        have h0 : g * Q ^ (2 ^ n + 1) + g * Q ^ (2 ^ n + 1) = 0 := CharTwo.add_self_eq_zero _
        calc
          g * Q ^ (2 ^ n + 1) + (g * P ^ (2 ^ n + 1) + P * Q ^ (2 ^ n) + g * Q ^ (2 ^ n + 1))
            = g * P ^ (2 ^ n + 1) + P * Q ^ (2 ^ n) +
                (g * Q ^ (2 ^ n + 1) + g * Q ^ (2 ^ n + 1)) := by ring
          _ = g * P ^ (2 ^ n + 1) + P * Q ^ (2 ^ n) := by rw [h0, add_zero]
          _ = P * (g * P ^ (2 ^ n) + Q ^ (2 ^ n)) := by rw [pow_succ]; ring
      exact ⟨g * P ^ (2 ^ n) + Q ^ (2 ^ n), h1⟩
    exact (hcop.pow_right (n := 2 ^ n + 1)).dvd_of_dvd_mul_right hdvd
  have hQg : Q ∣ g := by
    have hdvd : Q ∣ g * P ^ (2 ^ n + 1) := by
      have h1 : g * P ^ (2 ^ n + 1) = Q * (P * Q ^ (2 ^ n - 1) + g * Q ^ (2 ^ n)) := by
        have h2n1 : 2 ^ n = (2 ^ n - 1) + 1 :=
          (Nat.sub_add_cancel (Nat.one_le_pow n 2 (by decide))).symm
        rw [← add_zero (g * P ^ (2 ^ n + 1)), ← hpoly]
        have h0 : g * P ^ (2 ^ n + 1) + g * P ^ (2 ^ n + 1) = 0 := CharTwo.add_self_eq_zero _
        calc
          g * P ^ (2 ^ n + 1) + (g * P ^ (2 ^ n + 1) + P * Q ^ (2 ^ n) + g * Q ^ (2 ^ n + 1))
            = (g * P ^ (2 ^ n + 1) + g * P ^ (2 ^ n + 1)) + P * Q ^ (2 ^ n) +
                g * Q ^ (2 ^ n + 1) := by ring
          _ = P * Q ^ (2 ^ n) + g * Q ^ (2 ^ n + 1) := by rw [h0, zero_add]
          _ = Q * (P * Q ^ (2 ^ n - 1) + g * Q ^ (2 ^ n)) := by
            have hQ2n : Q ^ (2 ^ n) = Q ^ (2 ^ n - 1) * Q := by
              rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow n 2 (by decide))]
            rw [pow_succ Q (2 ^ n), hQ2n]
            ring
      exact ⟨P * Q ^ (2 ^ n - 1) + g * Q ^ (2 ^ n), h1⟩
    exact (hcop.symm.pow_right (n := 2 ^ n + 1)).dvd_of_dvd_mul_right hdvd
  -- Also `g ∣ P * Q^(2^n)`!
  have hgPQ : g ∣ P * Q ^ (2 ^ n) := by
    have h1 : P * Q ^ (2 ^ n) = g * (P ^ (2 ^ n + 1) + Q ^ (2 ^ n + 1)) := by
      rw [← add_zero (P * Q ^ (2 ^ n)), ← hpoly]
      have h0 : P * Q ^ (2 ^ n) + P * Q ^ (2 ^ n) = 0 := CharTwo.add_self_eq_zero _
      calc
        P * Q ^ (2 ^ n) + (g * P ^ (2 ^ n + 1) + P * Q ^ (2 ^ n) + g * Q ^ (2 ^ n + 1))
          = g * P ^ (2 ^ n + 1) + g * Q ^ (2 ^ n + 1) +
              (P * Q ^ (2 ^ n) + P * Q ^ (2 ^ n)) := by ring
        _ = g * (P ^ (2 ^ n + 1) + Q ^ (2 ^ n + 1)) := by rw [h0, add_zero]; ring
    exact ⟨_, h1⟩
  -- Since `f.order = 0`, `P.natDegree = Q.natDegree`.
  have hdegPQ : P.natDegree = Q.natDegree := by
    have hord := congrArg (·.order) hfeq
    rw [HahnSeries.order_mul (polyToLaurentInv_ne_zero Q hQne) hfne, hford, add_zero,
      order_polyToLaurentInv, order_polyToLaurentInv] at hord
    omega
  -- Look at `P + Q`: `g * (P + Q) * (...)`? Even simpler:
  -- `P * Q ^ (2^n) = g * (P^(2^n+1) + Q^(2^n+1))`.
  -- Notice `P + Q` is nonzero: if `P = Q`, then `hpoly` gives `P * P^(2^n) = 0`, impossible!
  -- Wait: `P ∣ g` and `Q ∣ g` and `IsCoprime P Q`, so `P * Q ∣ g`!
  -- Therefore `P.natDegree + Q.natDegree ≤ g.natDegree`.
  -- Meanwhile `P = g / ...` — wait: what if `P = 1, Q = 1`?
  -- If `P = Q = 1`: `hpoly` gives `g + 1 + g = 1 = 0`, contradiction!
  -- In general: from `P * Q ∣ g`, `2 * Q.natDegree ≤ g.natDegree`.
  -- Write `g = P * Q * h`! Plug into `hpoly`:
  -- `P * Q * h * P^(2^n+1) + P * Q^(2^n) + P * Q * h * Q^(2^n+1) = 0`.
  -- Cancel `P * Q`: `h * P^(2^n+1) + Q^(2^n - 1) + h * Q^(2^n+1) = 0`!
  -- Wait: `Q ∣ h * P^(2^n+1)`, and `IsCoprime P Q`, so `Q ∣ h`!
  -- Wait: if `Q = 1`, then `P.natDegree = Q.natDegree = 0`, so `P = 1` too (over `ZMod 2`),
  -- and `hpoly` gives `g + 1 + g = 1 = 0`, contradiction!
  -- If `1 ≤ Q.natDegree`: `Q ∣ h`, write `h = Q * h'`, and `g = P * Q^2 * h'`, still works!
  -- Even simpler: compare degrees in `P * Q^(2^n) = g * (P^(2^n+1) + Q^(2^n+1))`!
  -- Wait: `P + Q` might have smaller degree than `P`, so instead check `P^(2^n+1) + Q^(2^n+1) ≠ 0`
  -- AND `g ∣ P * Q^(2^n)` with `P * Q ∣ g`:
  -- Since `P ∣ g`, write `g = P * g₁`. Then `Q ∣ g = P * g₁` => `Q ∣ g₁` (by coprimality).
  -- Also `P * g₁ = g ∣ P * Q^(2^n)` => `g₁ ∣ Q^(2^n)`!
  -- Wait: `g₁` divides `Q^(2^n)` AND `g = P * g₁`!
  -- Cancel `P` from `hpoly`: `g₁ * P^(2^n+1) + Q^(2^n) + g₁ * Q^(2^n+1) = 0`!
  -- Since `g₁ ∣ Q^(2^n)` and `Q ∣ g₁`, let `q_irr` be an irreducible factor of `Q` (exists if `1 ≤
  -- Q.natDegree`)!
  -- Wait: `P * Q^(2^n) + g * P^(2^n+1) + g * Q^(2^n+1) = 0` means `P^(2^n+1) + Q^(2^n+1)` is
  -- divisible by `P`? No, `g₁ * P^(2^n+1) = Q^(2^n) * (1 + g₁ * Q)`!
  -- LOOK AT THAT: `Q^(2^n) ∣ g₁ * P^(2^n+1)`!
  -- Since `IsCoprime P Q`, `Q^(2^n) ∣ g₁`!!
  -- AND we ALSO had `g₁ ∣ Q^(2^n)`!!
  -- SO `g₁` AND `Q^(2^n)` ARE ASSOCIATES, HENCE `g₁ = Q^(2^n)` (over `ZMod 2`)!!
  -- PLUG `g₁ = Q^(2^n)` INTO `g₁ * P^(2^n+1) + Q^(2^n) + g₁ * Q^(2^n+1) = 0` AND CANCEL `Q^(2^n)`!!
  -- WE GET: `P^(2^n+1) + 1 + Q^(2^n+1) = 0`!!
  -- AND `g = P * Q^(2^n)`, SO `1 ≤ g.natDegree`... WAIT:
  -- If `P^(2^n+1) + Q^(2^n+1) = 1`, then `deg(P + Q) = ...`!
  -- Wait: in `𝔽₂[x]`, if `P = x + 1, Q = x, n = 0`: `(x+1)^2 + x^2 = 1`!! (Aha, `n = 0` HAS
  -- rational roots!)
  -- For `n ≥ 1` (`2^n + 1 ≥ 3`, odd!): take derivative of `P^(2^n+1) + Q^(2^n+1) = 1`!
  -- `(2^n + 1) = 1` in `ZMod 2`, so `P^(2^n) * P' + Q^(2^n) * Q' = 0`!
  -- Since `IsCoprime P Q`, `P^(2^n) ∣ Q'` and `Q^(2^n) ∣ P'`!
  -- Since `deg Q' < deg Q` and `2^n ≥ 2`: `Q' = 0` and `P' = 0`!!
  -- Wait: if `P' = 0` and `Q' = 0` in `𝔽₂[x]`, then `P = P₁^2` and `Q = Q₁^2` are BOTH squares!
  -- Then `P^(2^n+1) + Q^(2^n+1) = (P₁^(2^n+1) + Q₁^(2^n+1))^2 = 1 = 1^2` => `P₁^(2^n+1) +
  -- Q₁^(2^n+1) = 1`!
  -- By infinite descent on `P.natDegree`, `P.natDegree = 0` and `Q.natDegree = 0`!
  -- So `P = 1, Q = 1`, which gives `1 + 1 + 1 = 1 = 0`, CONTRADICTION!!
  obtain ⟨g₁, hg₁⟩ := hPg
  have hpoly1 : g₁ * P ^ (2 ^ n + 1) + Q ^ (2 ^ n) + g₁ * Q ^ (2 ^ n + 1) = 0 := by
    apply mul_left_cancel₀ hPne
    rw [mul_zero]
    calc
      P * (g₁ * P ^ (2 ^ n + 1) + Q ^ (2 ^ n) + g₁ * Q ^ (2 ^ n + 1))
        = (P * g₁) * P ^ (2 ^ n + 1) + P * Q ^ (2 ^ n) + (P * g₁) * Q ^ (2 ^ n + 1) := by ring
      _ = g * P ^ (2 ^ n + 1) + P * Q ^ (2 ^ n) + g * Q ^ (2 ^ n + 1) := by rw [← hg₁]
      _ = 0 := hpoly
  have hQg₁ : Q ^ (2 ^ n) ∣ g₁ := by
    have hdvd : Q ^ (2 ^ n) ∣ g₁ * P ^ (2 ^ n + 1) := by
      have h1 : g₁ * P ^ (2 ^ n + 1) = Q ^ (2 ^ n) * (1 + g₁ * Q) := by
        rw [← add_zero (g₁ * P ^ (2 ^ n + 1)), ← hpoly1]
        have h0 : g₁ * P ^ (2 ^ n + 1) + g₁ * P ^ (2 ^ n + 1) = 0 := CharTwo.add_self_eq_zero _
        calc
          g₁ * P ^ (2 ^ n + 1) + (g₁ * P ^ (2 ^ n + 1) + Q ^ (2 ^ n) + g₁ * Q ^ (2 ^ n + 1))
            = (g₁ * P ^ (2 ^ n + 1) + g₁ * P ^ (2 ^ n + 1)) + Q ^ (2 ^ n) +
                g₁ * Q ^ (2 ^ n + 1) := by ring
          _ = Q ^ (2 ^ n) + g₁ * Q ^ (2 ^ n + 1) := by rw [h0, zero_add]
          _ = Q ^ (2 ^ n) * (1 + g₁ * Q) := by rw [pow_succ]; ring
      exact ⟨1 + g₁ * Q, h1⟩
    exact ((hcop.symm.pow_left (m := 2 ^ n)).pow_right (n := 2 ^ n + 1)).dvd_of_dvd_mul_right hdvd
  have hg₁Q : g₁ ∣ Q ^ (2 ^ n) := by
    obtain ⟨k, hk⟩ := hgPQ
    rw [hg₁, mul_assoc] at hk
    exact ⟨k, mul_left_cancel₀ hPne hk⟩
  have hg₁_eq : g₁ = Q ^ (2 ^ n) := by
    have hass : Associated g₁ (Q ^ (2 ^ n)) := associated_of_dvd_dvd hg₁Q hQg₁
    obtain ⟨u, hu⟩ := hass
    have hu1 : (u : Polynomial (ZMod 2)) = 1 := by
      have hd0 : (u : Polynomial (ZMod 2)).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
      have hne : (u : Polynomial (ZMod 2)) ≠ 0 := u.ne_zero
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hne ⊢
      have hc : (u : Polynomial (ZMod 2)).coeff 0 ≠ 0 := fun h0 => hne (by simp [h0])
      rcases zmod2_eq_zero_or_one ((u : Polynomial (ZMod 2)).coeff 0) with h | h
      · exact absurd h hc
      · rw [h, map_one]
    rw [← hu, hu1, mul_one]
  have hsum1 : P ^ (2 ^ n + 1) + Q ^ (2 ^ n + 1) = 1 := by
    have h2 : Q ^ (2 ^ n) * (P ^ (2 ^ n + 1) + Q ^ (2 ^ n + 1) + 1) = 0 := by
      rw [← hg₁_eq]
      calc
        g₁ * (P ^ (2 ^ n + 1) + Q ^ (2 ^ n + 1) + 1)
          = g₁ * P ^ (2 ^ n + 1) + g₁ + g₁ * Q ^ (2 ^ n + 1) := by ring
        _ = g₁ * P ^ (2 ^ n + 1) + Q ^ (2 ^ n) + g₁ * Q ^ (2 ^ n + 1) := by rw [hg₁_eq]
        _ = 0 := hpoly1
    have h3 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hQne)
    rw [← add_zero (P ^ (2 ^ n + 1) + Q ^ (2 ^ n + 1)), ← h3]
    have h0 : (P ^ (2 ^ n + 1) + Q ^ (2 ^ n + 1)) + (P ^ (2 ^ n + 1) + Q ^ (2 ^ n + 1)) = 0 :=
      CharTwo.add_self_eq_zero _
    calc
      P ^ (2 ^ n + 1) + Q ^ (2 ^ n + 1) + (P ^ (2 ^ n + 1) + Q ^ (2 ^ n + 1) + 1)
        = (P ^ (2 ^ n + 1) + Q ^ (2 ^ n + 1) + (P ^ (2 ^ n + 1) + Q ^ (2 ^ n + 1))) + 1 := by ring
      _ = 1 := by rw [h0, zero_add]
  -- Impossible for `n ≥ 1` by strong induction on `P.natDegree`!
  have hno : ∀ (k : ℕ) (P Q : Polynomial (ZMod 2)), P.natDegree = k → P ≠ 0 → Q ≠ 0 →
      IsCoprime P Q → P ^ (2 ^ n + 1) + Q ^ (2 ^ n + 1) = 1 → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro P Q hPk hPne hQne hcop hsum1
      have h2n : 2 ≤ 2 ^ n := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn; simpa using this
      by_cases hk0 : k = 0
      · have hP1 : P = 1 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero (hPk.trans hk0)] at hPne ⊢
          have hc : P.coeff 0 ≠ 0 := fun h0 => hPne (by simp [h0])
          rcases zmod2_eq_zero_or_one (P.coeff 0) with h | h
          · exact absurd h hc
          · rw [h, map_one]
        rw [hP1, one_pow] at hsum1
        have hQ0 : Q ^ (2 ^ n + 1) = 0 := by
          have := congrArg (1 + ·) hsum1
          rw [← add_assoc, CharTwo.add_self_eq_zero 1, zero_add] at this
          exact this
        exact pow_ne_zero _ hQne hQ0
      · have hkpos : 0 < P.natDegree := by omega
        have hdegPQ : P.natDegree = Q.natDegree := by
          by_contra hne
          have hdeg_sum : (P ^ (2 ^ n + 1) + Q ^ (2 ^ n + 1)).natDegree =
              max ((P ^ (2 ^ n + 1)).natDegree) ((Q ^ (2 ^ n + 1)).natDegree) := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt, max_eq_right]
              · rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow]; nlinarith
              · rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow]; nlinarith
            · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, max_eq_left]
              · rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow]; nlinarith
              · rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow]; nlinarith
          rw [hsum1, Polynomial.natDegree_one, Polynomial.natDegree_pow,
            Polynomial.natDegree_pow] at hdeg_sum
          have : 0 < max ((2 ^ n + 1) * P.natDegree) ((2 ^ n + 1) * Q.natDegree) :=
            lt_max_of_lt_left (by positivity)
          omega
        have hderiv : P ^ (2 ^ n) * Polynomial.derivative P +
            Q ^ (2 ^ n) * Polynomial.derivative Q = 0 := by
          have hd := congrArg Polynomial.derivative hsum1
          rw [map_add, Polynomial.derivative_one, Polynomial.derivative_pow,
            Polynomial.derivative_pow] at hd
          have hodd : ((2 ^ n + 1 : ℕ) : ZMod 2) = 1 := by
            push_cast
            have h2 : (2 : ZMod 2) = 0 := by decide
            rw [h2, zero_pow (by omega), zero_add]
          rw [Nat.add_sub_cancel, hodd, map_one, one_mul, one_mul] at hd
          exact hd
        have hQ_dvd_dP : Q ^ (2 ^ n) ∣ Polynomial.derivative P := by
          have hdvd : Q ^ (2 ^ n) ∣ P ^ (2 ^ n) * Polynomial.derivative P := by
            have h1 : P ^ (2 ^ n) * Polynomial.derivative P =
                Q ^ (2 ^ n) * Polynomial.derivative Q := by
              rw [← add_zero (P ^ (2 ^ n) * Polynomial.derivative P), ← hderiv, ← add_assoc,
                CharTwo.add_self_eq_zero, zero_add]
            exact ⟨Polynomial.derivative Q, h1⟩
          exact ((hcop.symm.pow_left (m := 2 ^ n)).pow_right (n := 2 ^ n)).dvd_of_dvd_mul_left hdvd
        have hP_dvd_dQ : P ^ (2 ^ n) ∣ Polynomial.derivative Q := by
          have hdvd : P ^ (2 ^ n) ∣ Q ^ (2 ^ n) * Polynomial.derivative Q := by
            have h1 : Q ^ (2 ^ n) * Polynomial.derivative Q =
                P ^ (2 ^ n) * Polynomial.derivative P := by
              rw [← add_zero (Q ^ (2 ^ n) * Polynomial.derivative Q), ← hderiv,
                add_comm (P ^ (2 ^ n) * Polynomial.derivative P), ← add_assoc,
                CharTwo.add_self_eq_zero, zero_add]
            exact ⟨Polynomial.derivative P, h1⟩
          exact ((hcop.pow_left (m := 2 ^ n)).pow_right (n := 2 ^ n)).dvd_of_dvd_mul_left hdvd
        have hdP0 : Polynomial.derivative P = 0 := by
          by_contra hne
          have hle := Polynomial.natDegree_le_of_dvd hQ_dvd_dP hne
          have hlt := Polynomial.natDegree_derivative_lt (by omega : P.natDegree ≠ 0)
          rw [Polynomial.natDegree_pow] at hle
          nlinarith
        have hdQ0 : Polynomial.derivative Q = 0 := by
          by_contra hne
          have hle := Polynomial.natDegree_le_of_dvd hP_dvd_dQ hne
          have hlt := Polynomial.natDegree_derivative_lt (by omega : Q.natDegree ≠ 0)
          rw [Polynomial.natDegree_pow] at hle
          nlinarith
        obtain ⟨P₁, hP₁⟩ := poly_eq_sq_of_derivative_eq_zero P hdP0
        obtain ⟨Q₁, hQ₁⟩ := poly_eq_sq_of_derivative_eq_zero Q hdQ0
        have hP₁ne : P₁ ≠ 0 := fun h0 => hPne (by rw [hP₁, h0, zero_pow two_ne_zero])
        have hQ₁ne : Q₁ ≠ 0 := fun h0 => hQne (by rw [hQ₁, h0, zero_pow two_ne_zero])
        have hcop₁ : IsCoprime P₁ Q₁ := by
          rw [hP₁, hQ₁] at hcop
          rw [pow_two, pow_two] at hcop; exact hcop.of_mul_left_left.of_mul_right_left
        have hsum₁ : P₁ ^ (2 ^ n + 1) + Q₁ ^ (2 ^ n + 1) = 1 := by
          have hsq : (P₁ ^ (2 ^ n + 1) + Q₁ ^ (2 ^ n + 1) + 1) ^ 2 = 0 := by
            rw [show (P₁ ^ (2 ^ n + 1) + Q₁ ^ (2 ^ n + 1) + 1) ^ 2 =
                (P₁ ^ (2 ^ n + 1) + Q₁ ^ (2 ^ n + 1) + 1) ^ (2 ^ 1) by simp,
              poly_add_pow_two_pow, poly_add_pow_two_pow, pow_one, one_pow,
              ← pow_mul, ← pow_mul, mul_comm (2 ^ n + 1) 2, pow_mul, pow_mul, ← hP₁, ← hQ₁,
              hsum1, CharTwo.add_self_eq_zero]
          have h0 := eq_zero_of_pow_eq_zero hsq
          rw [← add_zero (P₁ ^ (2 ^ n + 1) + Q₁ ^ (2 ^ n + 1)), ← h0, ← add_assoc,
            CharTwo.add_self_eq_zero, zero_add]
        have hlt : P₁.natDegree < k := by
          rw [hP₁, Polynomial.natDegree_pow] at hPk
          omega
        exact ih P₁.natDegree hlt P₁ Q₁ rfl hP₁ne hQ₁ne hcop₁ hsum₁
  exact hno P.natDegree P Q rfl hPne hQne hcop hsum1

/-- **Baum–Sweet: unbounded partial quotients for higher degrees.** Let $n > 1$ and let
$g \in \mathbb{F}_2[x]$ have degree at least $1$. If $f \in \mathbb{F}_2((x^{-1}))$ satisfies
$f^{2^n+1} + g^{-1} f + 1 = 0$, then $f$ does not have bounded partial quotients.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Theorem 2 (quoting Baum and Sweet, Theorem 5) (`integers-2026-A57-thm-2`). -/
public theorem baumSweet_unboundedPartialQuotients (n : ℕ) (hn : 1 < n)
    (g : Polynomial (ZMod 2)) (hg : 1 ≤ g.natDegree) (f : LaurentSeries (ZMod 2))
    (hf : f ^ (2 ^ n + 1) + (polyToLaurentInv g)⁻¹ * f + 1 = 0) :
    ¬ LaurentHasBoundedPartialQuotients f := by
  classical
  have hn1 : 1 ≤ n := by omega
  have h2n : 4 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ n by omega)
    simpa using this
  obtain ⟨hfne, hford, hfc0⟩ := baumSweet_root_order_zero hn1 hg hf
  have hfirr : LaurentIsIrrational f := baumSweet_root_irrational hn1 hg hf
  have hgne : g ≠ 0 := fun h0 => by simp [h0] at hg
  have hge : polyToLaurentInv g ≠ 0 := polyToLaurentInv_ne_zero g hgne
  have hfeq_g : polyToLaurentInv g * f ^ (2 ^ n + 1) + f + polyToLaurentInv g = 0 := by
    have := congrArg (polyToLaurentInv g * ·) hf
    rw [mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hge, one_mul, mul_one, mul_zero] at this
    exact this
  -- Base convergent `(P, Q) = (1, 1)` has `(f - 1).order = g.natDegree`.
  have hf1_ord : (polyToLaurentInv (1 : Polynomial (ZMod 2)) * f -
      polyToLaurentInv (1 : Polynomial (ZMod 2))).order = (g.natDegree : ℤ) := by
    rw [polyToLaurentInv_one, one_mul, charTwo_sub_eq_add]
    have hf1_ne : f + 1 ≠ 0 := fun h0 => by
      have h1 : f = 1 := by
        rw [← add_zero f, ← h0, ← add_assoc, charTwo_add_self, zero_add]
      exact hfirr 1 1 one_ne_zero (by simp [h1, polyToLaurentInv_one])
    have hf1_pos : 0 < (f + 1).order := by
      have hc0 : (f + 1).coeff 0 = 0 := by
        rw [HahnSeries.coeff_add, hfc0, HahnSeries.coeff_one, ite_eq_left rfl]
        decide
      have hge0 : 0 ≤ (f + 1).order := by
        have hmin := order_add_ge_min hf1_ne hfne one_ne_zero
        rw [hford, HahnSeries.order_one, min_self] at hmin
        exact hmin
      by_contra hle
      have heq0 : (f + 1).order = 0 := by omega
      have hne0 := coeff_order_ne_zero hf1_ne
      rw [heq0] at hne0
      exact hne0 hc0
    -- Write `f + 1 = ε` (`ε.order > 0`); from `f^(2^n+1) + g⁻¹ f + 1 = 0`:
    -- `ε + ε^(2^n) + ε^(2^n+1) = g⁻¹ * f`, whose LHS has order `ε.order` and RHS has order
    -- `g.natDegree`!
    set ε := f + 1
    have hf_eq : f = 1 + ε := by
      dsimp only [ε]
      rw [← add_assoc, add_comm 1 f, add_assoc, charTwo_add_self, add_zero]
    have hε_eq : ε + ε ^ (2 ^ n) + ε ^ (2 ^ n + 1) = (polyToLaurentInv g)⁻¹ * f := by
      have h1 : f ^ (2 ^ n + 1) + 1 = (polyToLaurentInv g)⁻¹ * f := by
        rw [← add_zero (f ^ (2 ^ n + 1) + 1), ← hf]
        have h0 : (f ^ (2 ^ n + 1) + 1) + (f ^ (2 ^ n + 1) + 1) = 0 := charTwo_add_self _
        calc
          f ^ (2 ^ n + 1) + 1 + (f ^ (2 ^ n + 1) + (polyToLaurentInv g)⁻¹ * f + 1)
            = (f ^ (2 ^ n + 1) + 1 + (f ^ (2 ^ n + 1) + 1)) + (polyToLaurentInv g)⁻¹ * f := by
              ring
          _ = (polyToLaurentInv g)⁻¹ * f := by rw [h0, zero_add]
      have h2 : (1 + ε) ^ (2 ^ n + 1) + 1 = ε + ε ^ (2 ^ n) + ε ^ (2 ^ n + 1) := by
        rw [pow_succ, laurent_add_pow_two_pow, one_pow]
        have h0 : (1 : LaurentSeries (ZMod 2)) + 1 = 0 := charTwo_add_self 1
        calc
          (1 + ε ^ 2 ^ n) * (1 + ε) + 1
            = (1 + 1) + ε + ε ^ 2 ^ n + ε ^ 2 ^ n * ε := by ring
          _ = ε + ε ^ 2 ^ n + ε ^ (2 ^ n + 1) := by rw [h0, zero_add, pow_succ]
      rw [← h2, ← hf_eq, h1]
    have hord_lhs : (ε + ε ^ (2 ^ n) + ε ^ (2 ^ n + 1)).order = ε.order := by
      have hne1 : ε ^ (2 ^ n) ≠ 0 := pow_ne_zero _ hf1_ne
      have hne2 : ε ^ (2 ^ n + 1) ≠ 0 := pow_ne_zero _ hf1_ne
      have hlt1 : ε.order < (ε ^ (2 ^ n)).order := by
        rw [order_pow hf1_ne]; push_cast; nlinarith
      have hsum1 : (ε + ε ^ (2 ^ n)).order = ε.order := order_add_eq_left hf1_ne hne1 hlt1
      have hsum1_ne : ε + ε ^ (2 ^ n) ≠ 0 := by
        intro h0
        have := congrArg (·.order) (eq_neg_of_add_eq_zero_left h0)
        rw [HahnSeries.order_neg] at this; omega
      have hlt2 : (ε + ε ^ (2 ^ n)).order < (ε ^ (2 ^ n + 1)).order := by
        rw [hsum1, order_pow hf1_ne]; push_cast; nlinarith
      rw [order_add_eq_left hsum1_ne hne2 hlt2, hsum1]
    rw [← hord_lhs, hε_eq, HahnSeries.order_mul (inv_ne_zero hge) hfne, order_inv hge,
      order_polyToLaurentInv, hford, neg_neg, add_zero]
  -- Inductive step: from any coprime `(P, Q)` with `Q ≠ 0`, `P.natDegree = Q.natDegree`,
  -- and `(Q * f - P).order = Q.natDegree + d` with `g.natDegree ≤ d`,
  -- produce coprime `(P', Q')` with `Q' ≠ 0`, `P'.natDegree = Q'.natDegree`,
  -- and `(Q' * f - P').order = Q'.natDegree + d'` where `d + g.natDegree ≤ d'`!
  have hstep : ∀ (P Q : Polynomial (ZMod 2)) (d : ℕ), IsCoprime P Q → Q ≠ 0 →
      P.natDegree = Q.natDegree → g.natDegree ≤ d →
      (polyToLaurentInv Q * f - polyToLaurentInv P).order = (Q.natDegree : ℤ) + (d : ℤ) →
      ∃ (P' Q' : Polynomial (ZMod 2)) (d' : ℕ), IsCoprime P' Q' ∧ Q' ≠ 0 ∧
        P'.natDegree = Q'.natDegree ∧ d + g.natDegree ≤ d' ∧
        (polyToLaurentInv Q' * f - polyToLaurentInv P').order = (Q'.natDegree : ℤ) + (d' : ℤ) := by
    intro P Q d hcop hQne hdegPQ hgd hord
    let Q₁ : Polynomial (ZMod 2) := g * P ^ (2 ^ n) + Q ^ (2 ^ n)
    let P₁ : Polynomial (ZMod 2) := g * Q ^ (2 ^ n)
    have hPne : P ≠ 0 := by
      intro h0
      rw [h0, polyToLaurentInv_zero, sub_zero,
        HahnSeries.order_mul (polyToLaurentInv_ne_zero Q hQne) hfne, order_polyToLaurentInv,
        hford, add_zero] at hord
      omega
    have hQ₁_deg : Q₁.natDegree = g.natDegree + 2 ^ n * Q.natDegree := by
      have hlt : (Q ^ (2 ^ n)).natDegree < (g * P ^ (2 ^ n)).natDegree := by
        rw [Polynomial.natDegree_mul hgne (pow_ne_zero _ hPne), Polynomial.natDegree_pow,
          Polynomial.natDegree_pow, hdegPQ]
        omega
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
        Polynomial.natDegree_mul hgne (pow_ne_zero _ hPne), Polynomial.natDegree_pow, hdegPQ]
    have hQ₁ne : Q₁ ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hQ₁_deg; omega
    have hP₁_deg : P₁.natDegree = g.natDegree + 2 ^ n * Q.natDegree := by
      rw [Polynomial.natDegree_mul hgne (pow_ne_zero _ hQne), Polynomial.natDegree_pow]
    have hident : polyToLaurentInv Q₁ * f - polyToLaurentInv P₁ =
        polyToLaurentInv g * f * (polyToLaurentInv Q * f - polyToLaurentInv P) ^ (2 ^ n) := by
      rw [charTwo_sub_eq_add, charTwo_sub_eq_add, laurent_add_pow_two_pow, mul_pow]
      simp only [Q₁, P₁, polyToLaurentInv_add, polyToLaurentInv_mul, polyToLaurentInv_pow]
      have hfg : f + polyToLaurentInv g = polyToLaurentInv g * f ^ (2 ^ n + 1) := by
        rw [← add_zero (f + polyToLaurentInv g), ← hfeq_g]
        have h0 : (f + polyToLaurentInv g) + (f + polyToLaurentInv g) = 0 := charTwo_add_self _
        calc
          f + polyToLaurentInv g + (polyToLaurentInv g * f ^ (2 ^ n + 1) + f + polyToLaurentInv g)
            = polyToLaurentInv g * f ^ (2 ^ n + 1) +
                ((f + polyToLaurentInv g) + (f + polyToLaurentInv g)) := by ring
          _ = polyToLaurentInv g * f ^ (2 ^ n + 1) := by rw [h0, add_zero]
      calc
        (polyToLaurentInv g * polyToLaurentInv P ^ 2 ^ n + polyToLaurentInv Q ^ 2 ^ n) * f +
            polyToLaurentInv g * polyToLaurentInv Q ^ 2 ^ n
          = polyToLaurentInv g * polyToLaurentInv P ^ 2 ^ n * f +
              polyToLaurentInv Q ^ 2 ^ n * (f + polyToLaurentInv g) := by ring
        _ = polyToLaurentInv g * polyToLaurentInv P ^ 2 ^ n * f +
              polyToLaurentInv Q ^ 2 ^ n * (polyToLaurentInv g * f ^ (2 ^ n + 1)) := by rw [hfg]
        _ = polyToLaurentInv g * f *
              (polyToLaurentInv Q ^ 2 ^ n * f ^ 2 ^ n + polyToLaurentInv P ^ 2 ^ n) := by
            rw [pow_succ]; ring
    have hord₁ : (polyToLaurentInv Q₁ * f - polyToLaurentInv P₁).order =
        -(g.natDegree : ℤ) + (2 ^ n : ℤ) * ((Q.natDegree : ℤ) + (d : ℤ)) := by
      have hne_sub : polyToLaurentInv Q * f - polyToLaurentInv P ≠ 0 :=
        sub_ne_zero.mpr (hfirr P Q hQne)
      rw [hident, HahnSeries.order_mul (mul_ne_zero hge hfne) (pow_ne_zero _ hne_sub),
        HahnSeries.order_mul hge hfne, order_polyToLaurentInv, hford, add_zero,
        order_pow hne_sub, hord]
      push_cast; ring
    -- Reduce `(P₁, Q₁)` by `h = gcd P₁ Q₁`.
    let h := EuclideanDomain.gcd P₁ Q₁
    have hhne : h ≠ 0 :=
      fun hz => hQ₁ne (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_right P₁ Q₁))
    let P' := P₁ / h
    let Q' := Q₁ / h
    have hPh : P₁ = h * P' :=
      (EuclideanDomain.mul_div_cancel' hhne (EuclideanDomain.gcd_dvd_left P₁ Q₁)).symm
    have hQh : Q₁ = h * Q' :=
      (EuclideanDomain.mul_div_cancel' hhne (EuclideanDomain.gcd_dvd_right P₁ Q₁)).symm
    have hQ'ne : Q' ≠ 0 := fun hz => hQ₁ne (by rw [hQh, hz, mul_zero])
    have hP₁ne : P₁ ≠ 0 := mul_ne_zero hgne (pow_ne_zero _ hQne)
    have hP'ne : P' ≠ 0 := fun hz => hP₁ne (by rw [hPh, hz, mul_zero])
    have hcop' : IsCoprime P' Q' := by
      obtain ⟨u, v, huv⟩ : ∃ u v : Polynomial (ZMod 2), P₁ * u + Q₁ * v = h :=
        ⟨EuclideanDomain.gcdA P₁ Q₁, EuclideanDomain.gcdB P₁ Q₁,
          (EuclideanDomain.gcd_eq_gcd_ab P₁ Q₁).symm⟩
      refine ⟨u, v, ?_⟩
      apply mul_left_cancel₀ hhne
      calc
        h * (u * P' + v * Q') = (h * P') * u + (h * Q') * v := by ring
        _ = P₁ * u + Q₁ * v := by rw [← hPh, ← hQh]
        _ = h * 1 := by rw [huv, mul_one]
    have hdegP'Q' : P'.natDegree = Q'.natDegree := by
      have h1 : P₁.natDegree = h.natDegree + P'.natDegree := by
        rw [hPh, Polynomial.natDegree_mul hhne hP'ne]
      have h2 : Q₁.natDegree = h.natDegree + Q'.natDegree := by
        rw [hQh, Polynomial.natDegree_mul hhne hQ'ne]
      omega
    have hord' : (polyToLaurentInv Q' * f - polyToLaurentInv P').order =
        (Q'.natDegree : ℤ) + 2 * (h.natDegree : ℤ) + (2 ^ n : ℤ) * (d : ℤ) -
          2 * (g.natDegree : ℤ) := by
      have hmul : polyToLaurentInv Q₁ * f - polyToLaurentInv P₁ =
          polyToLaurentInv h * (polyToLaurentInv Q' * f - polyToLaurentInv P') := by
        rw [hPh, hQh, polyToLaurentInv_mul, polyToLaurentInv_mul]; ring
      have hne_sub : polyToLaurentInv Q' * f - polyToLaurentInv P' ≠ 0 :=
        sub_ne_zero.mpr (hfirr P' Q' hQ'ne)
      rw [hmul, HahnSeries.order_mul (polyToLaurentInv_ne_zero h hhne) hne_sub,
        order_polyToLaurentInv] at hord₁
      have hQ₁d : Q₁.natDegree = h.natDegree + Q'.natDegree := by
        rw [hQh, Polynomial.natDegree_mul hhne hQ'ne]
      have hQ₁dZ : (Q₁.natDegree : ℤ) = (h.natDegree : ℤ) + (Q'.natDegree : ℤ) := by
        exact_mod_cast hQ₁d
      have hQ₁degZ : (Q₁.natDegree : ℤ) = (g.natDegree : ℤ) + (2 ^ n : ℤ) * (Q.natDegree : ℤ) := by
        exact_mod_cast hQ₁_deg
      linarith
    let d' : ℕ := 2 * h.natDegree + 2 ^ n * d - 2 * g.natDegree
    have hd'_ge : d + g.natDegree ≤ d' := by
      dsimp only [d']
      have : 2 * g.natDegree ≤ 2 ^ n * d := by nlinarith
      have : d + 3 * g.natDegree ≤ 2 ^ n * d := by nlinarith
      omega
    refine ⟨P', Q', d', hcop', hQ'ne, hdegP'Q', hd'_ge, ?_⟩
    rw [hord']
    have hle2 : 2 * g.natDegree ≤ 2 * h.natDegree + 2 ^ n * d := by nlinarith
    have hd'Z : (d' : ℤ) = 2 * (h.natDegree : ℤ) +
      (2 ^ n : ℤ) * (d : ℤ) - 2 * (g.natDegree : ℤ) := by
      dsimp only [d']
      have h1 : (2 * h.natDegree + 2 ^ n * d - 2 * g.natDegree : ℕ) + 2 * g.natDegree =
          2 * h.natDegree + 2 ^ n * d := Nat.sub_add_cancel hle2
      have h2 : ((2 * h.natDegree + 2 ^ n * d - 2 * g.natDegree : ℕ) : ℤ) + 2 * (g.natDegree : ℤ) =
          2 * (h.natDegree : ℤ) + (2 ^ n : ℤ) * (d : ℤ) := by exact_mod_cast h1
      linarith
    linarith
  -- Iterate `hstep` from `(1, 1, g.natDegree)`.
  have hiter : ∀ k : ℕ, ∃ (P Q : Polynomial (ZMod 2)) (d : ℕ), IsCoprime P Q ∧ Q ≠ 0 ∧
      P.natDegree = Q.natDegree ∧ (k + 1) * g.natDegree ≤ d ∧
      (polyToLaurentInv Q * f - polyToLaurentInv P).order = (Q.natDegree : ℤ) + (d : ℤ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, 1, g.natDegree, isCoprime_one_left, one_ne_zero, rfl, by simp, ?_⟩
      simpa using hf1_ord
    | succ k ih =>
      obtain ⟨P, Q, d, hcop, hQne, hdeg, hd, hord⟩ := ih
      have hgd : g.natDegree ≤ d := le_trans (by nlinarith) hd
      obtain ⟨P', Q', d', hcop', hQ'ne, hdeg', hd', hord'⟩ :=
        hstep P Q d hcop hQne hdeg hgd hord
      refine ⟨P', Q', d', hcop', hQ'ne, hdeg', ?_, hord'⟩
      have : (k + 1 + 1) * g.natDegree = (k + 1) * g.natDegree + g.natDegree := by ring
      omega
  rintro ⟨B, hB⟩
  let k : ℕ := (B + 1).toNat
  obtain ⟨P, Q, d, hcop, hQne, _, hd, hord⟩ := hiter k
  have hd1 : 1 ≤ d := by nlinarith
  obtain ⟨m, _, _, _, _, hbm⟩ :=
    (laurent_eq_convergent_of_order f hfirr P Q hcop hQne).1 d hd1 (by rw [hord]; ring)
  have hord_lt : (laurentPartialQuotient f (m + 1)).order < -B := by
    have hk : B + 1 ≤ (k : ℤ) := Int.self_le_toNat _
    have hdg : (k + 1 : ℤ) ≤ (d : ℤ) := by
      have : k + 1 ≤ (k + 1) * g.natDegree := Nat.le_mul_of_pos_right _ hg
      omega
    omega
  have hne : laurentPartialQuotient f (m + 1) ≠ 0 := by
    intro h0
    have hdrop := (LaurentConvergent.denominator_step f hfirr m).2.2
    rw [h0, HahnSeries.order_zero] at hdrop
    omega
  exact coeff_order_ne_zero hne (hB (m + 1) _ hord_lt)

/-! ### Part 3: Baum–Sweet explicit continued fractions of roots (Theorem 3) -/

/-- Strong-recursion constructor for `h ∈ PowerSeries (ZMod 2)` satisfying `h + u * h^(N) = u`
when `u` has positive order. -/
private def baumSweetPowerSeriesCoeff (u : LaurentSeries (ZMod 2)) (N : ℕ) (k : ℕ) : ZMod 2 :=
  u.coeff (k : ℤ) +
    (u * (∑ j ∈ Finset.range k,
      HahnSeries.single (j : ℤ) (if _ : j < k then baumSweetPowerSeriesCoeff u N j else 0)) ^
        N).coeff (k : ℤ)
termination_by k

private theorem baumSweetPowerSeriesCoeff_eq (u : LaurentSeries (ZMod 2)) (N k : ℕ) :
    baumSweetPowerSeriesCoeff u N k =
      u.coeff (k : ℤ) +
        (u * (∑ j ∈ Finset.range k,
          HahnSeries.single (j : ℤ) (baumSweetPowerSeriesCoeff u N j)) ^ N).coeff (k : ℤ) := by
  rw [baumSweetPowerSeriesCoeff]
  congr 2
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [dite_eq_left (Finset.mem_range.mp hj)]

private theorem exists_powerSeries_root_add_mul_pow (u : LaurentSeries (ZMod 2)) (N : ℕ)
    (hu_supp : ∀ m : ℤ, m ≤ 0 → u.coeff m = 0) :
    ∃ h : LaurentSeries (ZMod 2),
      (∀ m : ℤ, m ≤ 0 → h.coeff m = 0) ∧
      h + u * h ^ N = u := by
  let c := baumSweetPowerSeriesCoeff u N
  let h : LaurentSeries (ZMod 2) := HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.mk c)
  have hh_neg : ∀ m : ℤ, m < 0 → h.coeff m = 0 := by
    intro m hm
    dsimp only [h]
    rw [ofPowerSeries_coeff_neg _ hm]
  have hh_nat : ∀ k : ℕ, h.coeff (k : ℤ) = c k := by
    intro k
    dsimp only [h]
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  have hcoeff_ge : ∀ (a : LaurentSeries (ZMod 2)) (n : ℤ),
      (∀ m : ℤ, m < n → a.coeff m = 0) →
      ∀ (b : LaurentSeries (ZMod 2)) (r : ℤ),
      (∀ m : ℤ, m < r → b.coeff m = 0) →
      ∀ m : ℤ, m < n + r → (a * b).coeff m = 0 := by
    intro a n ha b r hb m hm
    by_cases hab : a * b = 0
    · simp [hab]
    · have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
      have hna : n ≤ a.order := by
        by_contra hlt
        exact coeff_order_ne_zero ha0 (ha a.order (by omega))
      have hrb : r ≤ b.order := by
        by_contra hlt
        exact coeff_order_ne_zero hb0 (hb b.order (by omega))
      exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [HahnSeries.order_mul ha0 hb0]; omega)
  have hpow_ge : ∀ (a : LaurentSeries (ZMod 2)) (m : ℕ),
      (∀ i : ℤ, i < 0 → a.coeff i = 0) → ∀ i : ℤ, i < 0 → (a ^ m).coeff i = 0 := by
    intro a m ha
    induction m with
    | zero =>
      intro i hi
      rw [pow_zero, HahnSeries.coeff_one, ite_eq_right (by omega)]
    | succ m ih =>
      intro i hi
      rw [pow_succ]
      exact hcoeff_ge (a ^ m) 0 ih a 0 ha i (by omega)
  have hh0 : ∀ m : ℤ, m ≤ 0 → h.coeff m = 0 := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · exact hh_neg m hlt
    · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, hh_nat 0]
      dsimp only [c]
      rw [baumSweetPowerSeriesCoeff_eq]
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, hu_supp 0 le_rfl, zero_add]
      exact hcoeff_ge u 1 (fun i hi => hu_supp i (by omega)) ((0 : LaurentSeries (ZMod 2)) ^ N) 0
        (fun i hi => hpow_ge 0 N (fun _ _ => by simp) i hi) 0 (by omega)
  refine ⟨h, hh0, ?_⟩
  ext m
  rw [HahnSeries.coeff_add]
  by_cases hm : m < 0
  · rw [hh_neg m hm, zero_add, hu_supp m (by omega)]
    exact hcoeff_ge u 1 (fun i hi => hu_supp i (by omega)) (h ^ N) 0
      (hpow_ge h N hh_neg) m (by omega)
  · lift m to ℕ using (by omega)
    let trunc : LaurentSeries (ZMod 2) :=
      ∑ j ∈ Finset.range m, HahnSeries.single (j : ℤ) (c j)
    have htrunc_neg : ∀ i : ℤ, i < 0 → trunc.coeff i = 0 := by
      intro i hi
      dsimp only [trunc]
      rw [coeff_finset_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
    have hdiff_lt : ∀ i : ℤ, i < (m : ℤ) → (h - trunc).coeff i = 0 := by
      intro i hi
      rw [HahnSeries.coeff_sub]
      by_cases hi0 : i < 0
      · rw [hh_neg i hi0, htrunc_neg i hi0, sub_self]
      · lift i to ℕ using (by omega)
        rw [hh_nat i]
        have htr : trunc.coeff (i : ℤ) = c i := by
          dsimp only [trunc]
          rw [coeff_finset_sum, Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
          · intro hmem
            exact absurd (Finset.mem_range.mpr (by omega)) hmem
        rw [htr, sub_self]
    have hpow_diff : ∀ i : ℤ, i < (m : ℤ) → (h ^ N - trunc ^ N).coeff i = 0 := by
      intro i hi
      have hfac : h ^ N - trunc ^ N =
          (h - trunc) * ∑ j ∈ Finset.range N, h ^ j * trunc ^ (N - 1 - j) := by
        rw [mul_comm, geom_sum₂_mul]
      rw [hfac]
      refine hcoeff_ge (h - trunc) m hdiff_lt _ 0 (fun r hr => ?_) i (by omega)
      rw [coeff_finset_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      exact hcoeff_ge (h ^ j) 0 (hpow_ge h j hh_neg) (trunc ^ (N - 1 - j)) 0
        (hpow_ge trunc (N - 1 - j) htrunc_neg) r (by omega)
    have hu_diff : (u * (h ^ N - trunc ^ N)).coeff (m : ℤ) = 0 :=
      hcoeff_ge u 1 (fun i hi => hu_supp i (by omega)) (h ^ N - trunc ^ N) m hpow_diff m (by omega)
    have hmul_eq : (u * h ^ N).coeff (m : ℤ) = (u * trunc ^ N).coeff (m : ℤ) := by
      rw [mul_sub, HahnSeries.coeff_sub] at hu_diff
      exact sub_eq_zero.mp hu_diff
    rw [hh_nat m, hmul_eq]
    dsimp only [c]
    rw [baumSweetPowerSeriesCoeff_eq, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **Baum–Sweet: explicit continued fractions of roots.** Let $n \ge 0$ and let
$P, Q \in \mathbb{F}_2[x]$ with $P + Q^{2^n} \ne 0$ and $P + Q^{2^n} \ne 1$. Then some
$f \in \mathbb{F}_2((x^{-1}))$ satisfies $f^{2^n+1} + Q f^{2^n} + P f + QP + 1 = 0$ and has partial
quotients $b_0 = Q$ and $b_k = P^{2^{(k-1)n}} + Q^{2^{kn}}$ for all $k \ge 1$, that is,
$f = [Q; P + Q^{2^n}, P^{2^n} + Q^{2^{2n}}, P^{2^{2n}} + Q^{2^{3n}}, \dots]$.

The paper also claims that this root is unique, which fails: for $n = 0$, $P = x$ and $Q = 0$ the
equation $f(f + x) = 1$ has the two roots $[0; x, x, \dots]$ and $[x; x, x, \dots]$.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Theorem 3 (quoting Baum and Sweet) (`integers-2026-A57-thm-3`). -/
public theorem baumSweet_exists_root_continuedFraction (n : ℕ)
    (P Q : Polynomial (ZMod 2)) (h0 : P + Q ^ (2 ^ n) ≠ 0) (h1 : P + Q ^ (2 ^ n) ≠ 1) :
    ∃ f : LaurentSeries (ZMod 2),
      f ^ (2 ^ n + 1) + polyToLaurentInv Q * f ^ (2 ^ n) + polyToLaurentInv P * f +
          polyToLaurentInv Q * polyToLaurentInv P + 1 = 0 ∧
        laurentPartialQuotient f 0 = polyToLaurentInv Q ∧
        ∀ k, 1 ≤ k → laurentPartialQuotient f k =
          polyToLaurentInv (P ^ (2 ^ ((k - 1) * n)) + Q ^ (2 ^ (k * n))) := by
  let R : Polynomial (ZMod 2) := P + Q ^ (2 ^ n)
  have hRdeg : 1 ≤ R.natDegree := by
    by_contra hlt
    have hd0 : R.natDegree = 0 := by omega
    have hR0 : R ≠ 0 := h0
    have hR1 : R ≠ 1 := h1
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hR0 hR1
    rcases zmod2_eq_zero_or_one (R.coeff 0) with hc | hc
    · exact hR0 (by simp [hc])
    · exact hR1 (by simp [hc])
  have hRe : polyToLaurentInv R ≠ 0 := polyToLaurentInv_ne_zero R h0
  let u : LaurentSeries (ZMod 2) := (polyToLaurentInv R)⁻¹
  have hu_ne : u ≠ 0 := inv_ne_zero hRe
  have hu_ord : u.order = (R.natDegree : ℤ) := by
    rw [order_inv (polyToLaurentInv_ne_zero _ (by assumption)), order_polyToLaurentInv, neg_neg]
  have hu_supp : ∀ m : ℤ, m ≤ 0 → u.coeff m = 0 := fun m hm =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [hu_ord]; omega)
  obtain ⟨h, hh_supp, hheq⟩ := exists_powerSeries_root_add_mul_pow u (2 ^ n + 1) hu_supp
  have hh_ne : h ≠ 0 :=
    fun hz => hu_ne (by rw [← hheq, hz, zero_pow (by positivity), mul_zero, add_zero])
  have hRh : polyToLaurentInv R * h + h ^ (2 ^ n + 1) = 1 := by
    have := congrArg (polyToLaurentInv R * ·) hheq
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hRe, one_mul] at this
    exact this
  let f : LaurentSeries (ZMod 2) := polyToLaurentInv Q + h
  let g : LaurentSeries (ZMod 2) := h⁻¹
  have hf_eq : f ^ (2 ^ n + 1) + polyToLaurentInv Q * f ^ (2 ^ n) + polyToLaurentInv P * f +
      polyToLaurentInv Q * polyToLaurentInv P + 1 = 0 := by
    have hR_eq : polyToLaurentInv R = polyToLaurentInv P + polyToLaurentInv Q ^ (2 ^ n) := by
      simp [R, polyToLaurentInv_add, polyToLaurentInv_pow]
    dsimp only [f]
    rw [pow_succ, laurent_add_pow_two_pow]
    have h1 : (polyToLaurentInv Q ^ 2 ^ n + h ^ 2 ^ n) * (polyToLaurentInv Q + h) +
        polyToLaurentInv Q * (polyToLaurentInv Q ^ 2 ^ n + h ^ 2 ^ n) =
        (polyToLaurentInv Q ^ 2 ^ n + h ^ 2 ^ n) * h := by
      have h0 := charTwo_add_self ((polyToLaurentInv Q ^ 2 ^ n + h ^ 2 ^ n) * polyToLaurentInv Q)
      calc
        (polyToLaurentInv Q ^ 2 ^ n + h ^ 2 ^ n) * (polyToLaurentInv Q + h) +
            polyToLaurentInv Q * (polyToLaurentInv Q ^ 2 ^ n + h ^ 2 ^ n)
          = (polyToLaurentInv Q ^ 2 ^ n + h ^ 2 ^ n) * h +
              ((polyToLaurentInv Q ^ 2 ^ n + h ^ 2 ^ n) * polyToLaurentInv Q +
                (polyToLaurentInv Q ^ 2 ^ n + h ^ 2 ^ n) * polyToLaurentInv Q) := by ring
        _ = (polyToLaurentInv Q ^ 2 ^ n + h ^ 2 ^ n) * h := by rw [h0, add_zero]
    have h2 : polyToLaurentInv P * (polyToLaurentInv Q + h) +
        polyToLaurentInv Q * polyToLaurentInv P = polyToLaurentInv P * h := by
      have h0 := charTwo_add_self (polyToLaurentInv P * polyToLaurentInv Q)
      calc
        polyToLaurentInv P * (polyToLaurentInv Q + h) + polyToLaurentInv Q * polyToLaurentInv P
          = polyToLaurentInv P * h +
              (polyToLaurentInv P * polyToLaurentInv Q +
                polyToLaurentInv P * polyToLaurentInv Q) := by ring
        _ = polyToLaurentInv P * h := by rw [h0, add_zero]
    rw [h1, add_assoc ((polyToLaurentInv Q ^ 2 ^ n + h ^ 2 ^ n) * h), h2]
    have h3 : (polyToLaurentInv Q ^ 2 ^ n + h ^ 2 ^ n) * h + polyToLaurentInv P * h =
        polyToLaurentInv R * h + h ^ (2 ^ n + 1) := by
      rw [hR_eq, pow_succ]; ring
    rw [h3, hRh, charTwo_add_self]
  have hb0 : laurentPartialQuotient f 0 = polyToLaurentInv Q := by
    rw [(laurentPartialQuotient_zero _).1, laurentPolyPart_add, laurentPolyPart_polyToLaurentInv,
      laurentPolyPart_of_pos_order hh_supp, add_zero]
  have hc1 : laurentCompleteQuotient f 1 = g := by
    rw [(laurentPartialQuotient_zero f).2]
    change (f - laurentPartialQuotient f 0)⁻¹ = g
    rw [hb0]
    dsimp only [f, g]
    rw [add_sub_cancel_left]
  -- `g = polyToLaurentInv R + (g^(2^n))⁻¹`.
  have hg_eq : g = polyToLaurentInv R + (g ^ (2 ^ n))⁻¹ := by
    have := congrArg (· * g) hRh
    rw [add_mul, mul_assoc, mul_inv_cancel₀ hh_ne, mul_one, pow_succ, mul_assoc,
      mul_inv_cancel₀ hh_ne, mul_one, one_mul] at this
    rw [show (g ^ (2 ^ n))⁻¹ = h ^ (2 ^ n) by dsimp only [g]; rw [inv_pow, inv_inv]]
    exact this.symm
  have hh_ord_pos : 1 ≤ h.order := by
    by_contra hlt
    exact coeff_order_ne_zero hh_ne (hh_supp h.order (by omega))
  have hcomp : ∀ j : ℕ, laurentCompleteQuotient f (j + 1) = g ^ (2 ^ (j * n)) := by
    intro j
    induction j with
    | zero => simpa using hc1
    | succ j ih =>
      rw [laurentCompleteQuotient, ih]
      have hpow_eq : (g ^ (2 ^ (j * n))) =
          polyToLaurentInv (R ^ (2 ^ (j * n))) + (g ^ (2 ^ ((j + 1) * n)))⁻¹ := by
        conv_lhs => rw [hg_eq]
        rw [laurent_add_pow_two_pow, polyToLaurentInv_pow, inv_pow, ← pow_mul, ← pow_add,
          show n + j * n = (j + 1) * n by ring]
      have hrem_supp : ∀ m : ℤ, m ≤ 0 → ((g ^ (2 ^ ((j + 1) * n)))⁻¹).coeff m = 0 := by
        intro m hm
        have hne : (g ^ (2 ^ ((j + 1) * n)))⁻¹ ≠ 0 :=
          inv_ne_zero (pow_ne_zero _ (inv_ne_zero hh_ne))
        have hord : ((g ^ (2 ^ ((j + 1) * n)))⁻¹).order =
            (2 ^ ((j + 1) * n) : ℤ) * h.order := by
          rw [inv_pow, inv_inv, order_pow hh_ne]
          push_cast; rfl
        have hpos : 1 ≤ ((g ^ (2 ^ ((j + 1) * n)))⁻¹).order := by
          rw [hord]
          have : (1 : ℤ) ≤ 2 ^ ((j + 1) * n) := by
            exact_mod_cast Nat.one_le_pow ((j + 1) * n) 2 (by decide)
          nlinarith
        exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
      have hpp : laurentPolyPart (g ^ (2 ^ (j * n))) = polyToLaurentInv (R ^ (2 ^ (j * n))) := by
        rw [hpow_eq, laurentPolyPart_add, laurentPolyPart_polyToLaurentInv,
          laurentPolyPart_of_pos_order hrem_supp, add_zero]
      rw [hpp, hpow_eq, add_sub_cancel_left, inv_inv]
  refine ⟨f, hf_eq, hb0, ?_⟩
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [laurentPartialQuotient, hcomp j]
  have hpow_eq : g ^ (2 ^ (j * n)) =
      polyToLaurentInv (R ^ (2 ^ (j * n))) + (g ^ (2 ^ ((j + 1) * n)))⁻¹ := by
    conv_lhs => rw [hg_eq]
    rw [laurent_add_pow_two_pow, polyToLaurentInv_pow, inv_pow, ← pow_mul, ← pow_add,
      show n + j * n = (j + 1) * n by ring]
  have hrem_supp : ∀ m : ℤ, m ≤ 0 → ((g ^ (2 ^ ((j + 1) * n)))⁻¹).coeff m = 0 := by
    intro m hm
    have hord : ((g ^ (2 ^ ((j + 1) * n)))⁻¹).order = (2 ^ ((j + 1) * n) : ℤ) * h.order := by
      rw [inv_pow, inv_inv, order_pow hh_ne]
      push_cast; rfl
    have hpos : 1 ≤ ((g ^ (2 ^ ((j + 1) * n)))⁻¹).order := by
      rw [hord]
      have : (1 : ℤ) ≤ 2 ^ ((j + 1) * n) := by
        exact_mod_cast Nat.one_le_pow ((j + 1) * n) 2 (by decide)
      nlinarith
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  rw [hpow_eq, laurentPolyPart_add, laurentPolyPart_polyToLaurentInv,
    laurentPolyPart_of_pos_order hrem_supp, add_zero]
  congr 1
  dsimp only [R]
  rw [poly_add_pow_two_pow, ← pow_mul, ← pow_add, show n + j * n = (j + 1) * n by ring,
    Nat.add_sub_cancel]

/-! ### Part 4: Baum–Sweet cubic partial quotients of degree at most 2 (Corollary 2) -/

/-- **Baum–Sweet cubic: partial quotients of degree at most 2.** If
$\alpha \in \mathbb{F}_2((x^{-1}))$ satisfies $x\alpha^3 + \alpha + x = 0$, then every partial
quotient $b_n$ of $\alpha$, $n \ge 0$, has degree at most $2$ in $x$.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Corollary 2 (`integers-2026-A57-cor-2`). -/
public theorem baumSweet_x_cubic_partialQuotient_degree_le_two
    (α : LaurentSeries (ZMod 2))
    (hroot : laurentInvVar (ZMod 2) * α ^ 3 + α + laurentInvVar (ZMod 2) = 0) :
    ∀ n : ℕ, ∀ m : ℤ, m < -2 → (laurentPartialQuotient α n).coeff m = 0 := by
  classical
  have hXne : (Polynomial.X : Polynomial (ZMod 2)) ≠ 0 := Polynomial.X_ne_zero
  have hXe : laurentInvVar (ZMod 2) ≠ 0 := by
    rw [← polyToLaurentInv_X]
    exact polyToLaurentInv_ne_zero _ hXne
  have hf : α ^ (2 ^ 1 + 1) + (polyToLaurentInv (Polynomial.X : Polynomial (ZMod 2)))⁻¹ * α +
    1 = 0 := by
    rw [polyToLaurentInv_X]
    have := congrArg ((laurentInvVar (ZMod 2))⁻¹ * ·) hroot
    rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hXe, one_mul, mul_zero] at this
    simpa [pow_one] using this
  obtain ⟨hαne, hαord, _⟩ := baumSweet_root_order_zero le_rfl (by simp) hf
  have hαirr : LaurentIsIrrational α := baumSweet_root_irrational le_rfl (by simp) hf
  -- Write `α = (0 * α^2 + x) / (x * α^2 + 1)`.
  let A : Polynomial (ZMod 2) := 0
  let B : Polynomial (ZMod 2) := Polynomial.X
  let C : Polynomial (ZMod 2) := Polynomial.X
  let D : Polynomial (ZMod 2) := 1
  have hΔ : A * D - B * C ≠ 0 := by
    simp only [A, B, C, D, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero hXne hXne
  have hΔdeg : (A * D - B * C).natDegree = 2 := by
    simp only [A, B, C, D, zero_mul, zero_sub, Polynomial.natDegree_neg, ← pow_two,
      Polynomial.natDegree_X_pow]
  have hden_ne : polyToLaurentInv C * α ^ Fintype.card (ZMod 2) + polyToLaurentInv D ≠ 0 := by
    intro h0
    have h1 := congrArg (· * α) h0
    rw [zero_mul] at h1
    simp only [C, D, polyToLaurentInv_X, polyToLaurentInv_one, ZMod.card 2] at h1
    have h2 : laurentInvVar (ZMod 2) * α ^ 3 + α = 0 := by
      calc
        laurentInvVar (ZMod 2) * α ^ 3 + α
          = (laurentInvVar (ZMod 2) * α ^ 2 + 1) * α := by ring
        _ = 0 := h1
    rw [h2, zero_add] at hroot
    exact hXe hroot
  have hfix : α = (polyToLaurentInv A * α ^ Fintype.card (ZMod 2) + polyToLaurentInv B) /
      (polyToLaurentInv C * α ^ Fintype.card (ZMod 2) + polyToLaurentInv D) := by
    rw [eq_div_iff hden_ne]
    simp only [A, B, C, D, polyToLaurentInv_zero, zero_mul, zero_add, polyToLaurentInv_X,
      polyToLaurentInv_one, ZMod.card 2]
    have h0 := charTwo_add_self (laurentInvVar (ZMod 2))
    calc
      α * (laurentInvVar (ZMod 2) * α ^ 2 + 1)
        = (laurentInvVar (ZMod 2) * α ^ 3 + α + laurentInvVar (ZMod 2)) +
            laurentInvVar (ZMod 2) := by
          rw [add_assoc, h0, add_zero]; ring
      _ = laurentInvVar (ZMod 2) := by rw [hroot, zero_add]
  -- Key lemma: if `-(laurentPartialQuotient α (n + 1)).order ≥ 2` and `(P, Q)` is the `n`-th
  -- coprime convergent, then `X ∣ P`, `P = T₂^2`, `P / X + Q = T₁^2`, and
  -- `2 * (T₂ * α - T₁).order = 2 * T₂.natDegree - (laurentPartialQuotient α (n + 1)).order`.
  have hkey : ∀ (n : ℕ) (P Q : Polynomial (ZMod 2)), IsCoprime P Q → Q ≠ 0 →
      polyToLaurentInv P * laurentConvDen α (n + 1) =
        polyToLaurentInv Q * laurentConvNum α (n + 1) →
      2 ≤ -(laurentPartialQuotient α (n + 1)).order →
      Polynomial.X ∣ P ∧ ∃ T₁ T₂ : Polynomial (ZMod 2),
        T₂ ≠ 0 ∧ IsCoprime T₁ T₂ ∧ ∃ gd : ℕ, 1 ≤ gd ∧ gd ≤ 2 ∧
        2 * (polyToLaurentInv T₂ * α - polyToLaurentInv T₁).order =
          2 * (T₂.natDegree : ℤ) + 2 * (gd : ℤ) - 2 - (laurentPartialQuotient α (n + 1)).order ∧
        (gd = 1 → Polynomial.X ∣ T₂) ∧ T₂.natDegree < Q.natDegree := by
    intro n P Q hPQ hQ hconv hge2
    have hclose : (α - polyToLaurentInv A / polyToLaurentInv C).order <
        (α - polyToLaurentInv P / polyToLaurentInv Q).order := by
      have hAC : polyToLaurentInv A / polyToLaurentInv C = 0 := by
        simp [A, polyToLaurentInv_zero]
      rw [hAC, sub_zero]
      have hfrac : polyToLaurentInv P / polyToLaurentInv Q =
          laurentConvNum α (n + 1) / laurentConvDen α (n + 1) :=
        (div_eq_div_iff (polyToLaurentInv_ne_zero Q hQ)
          (LaurentConvergent.denominator_step α hαirr n).1).mpr
          (by rw [mul_comm (laurentConvNum _ _)]; exact hconv)
      rw [hfrac]
      exact (laurent_sub_convergent_order α hαirr).1 (by omega) n
    let R := D * P - B * Q
    let S := -C * P + A * Q
    let g := gcd R S
    have hR_eq : R = P + Polynomial.X * Q := by
      simp only [R, D, B, one_mul, charTwo_poly_sub_eq_add]
    have hS_eq : S = Polynomial.X * P := by
      simp only [S, C, A, zero_mul, add_zero, neg_mul]
      exact CharTwo.neg_eq _
    -- By `lasjaunias_partialQuotient_bound`, both `R / g` and `S / g` must be squares!
    have hnot_hpow : ¬ ((¬ ∃ T : Polynomial (ZMod 2), R / g = T ^ Fintype.card (ZMod 2)) ∨
        ¬ ∃ T : Polynomial (ZMod 2), S / g = T ^ Fintype.card (ZMod 2)) := by
      intro hpow
      have hlt := lasjaunias_partialQuotient_bound A B C D hΔ hXne α hαirr hfix n P Q hPQ hQ
        hconv hclose hpow
      rw [hΔdeg] at hlt
      omega
    push Not at hnot_hpow
    obtain ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩ := hnot_hpow
    simp only [ZMod.card 2] at hT₁ hT₂
    have hPne : P ≠ 0 := by
      intro h0
      rw [h0, polyToLaurentInv_zero, zero_mul] at hconv
      have h1 : laurentConvNum α (n + 1) = 0 :=
        (mul_eq_zero.mp hconv.symm).resolve_left (polyToLaurentInv_ne_zero Q hQ)
      -- Contradicts `α.order = 0` since `b_0 = 1`, wait: `n = 0` gives `P_0 = b_0 = 1 ≠ 0`,
      -- and `P_n / Q_n` has order `α.order = 0`!
      have hsub := (laurent_sub_convergent_order α hαirr).1 (by omega) n
      rw [h1, zero_div, sub_zero] at hsub
      exact lt_irrefl _ hsub
    have hSne : S ≠ 0 := by rw [hS_eq]; exact mul_ne_zero hXne hPne
    have hgne : g ≠ 0 := fun h0 => hSne (zero_dvd_iff.mp (h0 ▸ gcd_dvd_right R S))
    have hRg : R = g * (R / g) := (EuclideanDomain.mul_div_cancel' hgne (gcd_dvd_left R S)).symm
    have hSg : S = g * (S / g) := (EuclideanDomain.mul_div_cancel' hgne (gcd_dvd_right R S)).symm
    -- Show `g ∣ X^2` (since `g ∣ X * P` and `g ∣ P + X * Q`, so `g ∣ X * (P + X * Q) + X * P = X^2
    -- * Q`).
    have hg_dvd_X2 : g ∣ Polynomial.X ^ 2 := by
      have h1 : g ∣ Polynomial.X * P := hS_eq ▸ gcd_dvd_right R S
      have h2 : g ∣ P + Polynomial.X * Q := hR_eq ▸ gcd_dvd_left R S
      have h3 : g ∣ Polynomial.X ^ 2 * Q := by
        have heq : Polynomial.X ^ 2 * Q = Polynomial.X * (P + Polynomial.X * Q) +
          Polynomial.X * P := by
          have h0 := CharTwo.add_self_eq_zero (Polynomial.X * P)
          calc
            Polynomial.X ^ 2 * Q = Polynomial.X ^ 2 * Q + (Polynomial.X * P +
              Polynomial.X * P) := by
              rw [h0, add_zero]
            _ = Polynomial.X * (P + Polynomial.X * Q) + Polynomial.X * P := by ring
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_right h2 Polynomial.X) h1
      have h4 : g ∣ Polynomial.X ^ 2 * P := by
        rw [pow_two, mul_assoc]
        exact dvd_mul_of_dvd_right h1 Polynomial.X
      obtain ⟨u, v, huv⟩ := hPQ
      have h5 : Polynomial.X ^ 2 = u * (Polynomial.X ^ 2 * P) + v * (Polynomial.X ^ 2 * Q) := by
        calc
          Polynomial.X ^ 2 = Polynomial.X ^ 2 * (u * P + v * Q) := by rw [huv, mul_one]
          _ = u * (Polynomial.X ^ 2 * P) + v * (Polynomial.X ^ 2 * Q) := by ring
      rw [h5]
      exact dvd_add (dvd_mul_of_dvd_right h4 u) (dvd_mul_of_dvd_right h3 v)
    -- So `g.natDegree ≤ 2` and `g` is `1`, `X`, or `X^2`.
    have hgd_le2 : g.natDegree ≤ 2 := by
      have := Polynomial.natDegree_le_of_dvd hg_dvd_X2 (pow_ne_zero 2 hXne)
      simpa using this
    have hT₂ne : T₂ ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hT₂
      rw [hT₂, mul_zero] at hSg
      exact hSne hSg
    -- Helper: in `ZMod 2[X]`, `g.natDegree = 0 → g = 1`.
    have hg_ne_deg0 : g.natDegree ≠ 0 := by
      intro hd0
      have hg1 : g = 1 := by
        have hc : g.coeff 0 ≠ 0 := fun h0 => hgne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h0, map_zero])
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
        rcases zmod2_eq_zero_or_one (g.coeff 0) with h | h
        · exact absurd h hc
        · rw [h, map_one]
      rw [hT₂, hg1, one_mul] at hSg
      -- `X * P = T₂ ^ 2`, so `X ∣ T₂^2`, hence `X ∣ T₂`, hence `X^2 ∣ X * P`, hence `X ∣ P`.
      have hX_prime : Prime (Polynomial.X : Polynomial (ZMod 2)) := Polynomial.prime_X
      have hXT₂ : Polynomial.X ∣ T₂ :=
        hX_prime.dvd_of_dvd_pow (by rw [← hSg, hS_eq]; exact dvd_mul_right _ _)
      obtain ⟨U, hU⟩ := hXT₂
      have hXP : Polynomial.X ∣ P := by
        have h1 : Polynomial.X * P = Polynomial.X * (Polynomial.X * U ^ 2) := by
          rw [← hS_eq, hSg, hU]; ring
        exact ⟨U ^ 2, mul_left_cancel₀ hXne h1⟩
      have hXR : Polynomial.X ∣ R := by
        rw [hR_eq]
        exact dvd_add hXP (dvd_mul_right _ _)
      have hXS : Polynomial.X ∣ S := by
        rw [hS_eq]
        exact dvd_mul_right _ _
      have hXg : Polynomial.X ∣ g := dvd_gcd hXR hXS
      rw [hg1] at hXg
      have := Polynomial.natDegree_le_of_dvd hXg one_ne_zero
      simp at this
    -- Thus `1 ≤ g.natDegree`, so `X ∣ g` (since `g ∣ X^2`), hence `X ∣ R = P + X * Q`, hence `X ∣
    -- P`!
    have hXg : Polynomial.X ∣ g := by
      have hX_prime : Prime (Polynomial.X : Polynomial (ZMod 2)) := Polynomial.prime_X
      -- Since `g ∣ X^2` and `1 ≤ g.natDegree`, `g` is not a unit, so some prime divides `g`,
      -- and that prime divides `X^2`, hence is associated to `X`.
      obtain ⟨q, hq_irr, hqg⟩ := WfDvdMonoid.exists_irreducible_factor
        (fun hu => hg_ne_deg0 (Polynomial.natDegree_eq_zero_of_isUnit hu)) hgne
      have hqX2 : q ∣ Polynomial.X ^ 2 := hqg.trans hg_dvd_X2
      have hqX : q ∣ Polynomial.X :=
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr).dvd_of_dvd_pow hqX2
      have hass : Associated q Polynomial.X :=
        hq_irr.associated_of_dvd hX_prime.irreducible hqX
      exact hass.symm.dvd.trans hqg
    have hXP : Polynomial.X ∣ P := by
      have hXR : Polynomial.X ∣ P + Polynomial.X * Q := hXg.trans (hR_eq ▸ gcd_dvd_left R S)
      have heq : P = (P + Polynomial.X * Q) + Polynomial.X * Q := by
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [heq]
      exact dvd_add hXR (dvd_mul_right _ _)
    -- Also `IsCoprime T₁ T₂` since `R/g` and `S/g` are coprime!
    have hcopT : IsCoprime T₁ T₂ := by
      have hcopRS : IsCoprime (R / g) (S / g) := by
        obtain ⟨u, v, huv⟩ : ∃ u v : Polynomial (ZMod 2), R * u + S * v = g := by
          -- Use `EuclideanDomain.gcd` associated to `g`.
          have hass : Associated (EuclideanDomain.gcd R S) g :=
            associated_of_dvd_dvd (dvd_gcd (EuclideanDomain.gcd_dvd_left R S)
              (EuclideanDomain.gcd_dvd_right R S))
              (EuclideanDomain.dvd_gcd (gcd_dvd_left R S) (gcd_dvd_right R S))
          obtain ⟨w, hw⟩ := hass
          refine ⟨EuclideanDomain.gcdA R S * (w : Polynomial (ZMod 2)),
            EuclideanDomain.gcdB R S * (w : Polynomial (ZMod 2)), ?_⟩
          calc
            R * (EuclideanDomain.gcdA R S * w) + S * (EuclideanDomain.gcdB R S * w)
              = (R * EuclideanDomain.gcdA R S + S * EuclideanDomain.gcdB R S) * w := by ring
            _ = EuclideanDomain.gcd R S * w := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
            _ = g := hw
        refine ⟨u, v, ?_⟩
        apply mul_left_cancel₀ hgne
        calc
          g * (u * (R / g) + v * (S / g)) = (g * (R / g)) * u + (g * (S / g)) * v := by ring
          _ = R * u + S * v := by rw [← hRg, ← hSg]
          _ = g * 1 := by rw [huv, mul_one]
      rw [hT₁, hT₂] at hcopRS
      rw [pow_two, pow_two] at hcopRS; exact hcopRS.of_mul_left_left.of_mul_right_left
    -- Apply `laurentMobius_order_identities.1` to get the order of `T₂ * α - T₁`!
    have hmob := (laurentMobius_order_identities A B C D hΔ hXne α hαirr hfix n P Q hPQ hQ hconv).1
      hclose
    have hTord : 2 * (polyToLaurentInv T₂ * α - polyToLaurentInv T₁).order =
        2 * (T₂.natDegree : ℤ) + 2 * (g.natDegree : ℤ) - 2 -
          (laurentPartialQuotient α (n + 1)).order := by
      have hmul : polyToLaurentInv S * α ^ 2 - polyToLaurentInv R =
          polyToLaurentInv g * (polyToLaurentInv T₂ * α - polyToLaurentInv T₁) ^ 2 := by
        rw [charTwo_sub_eq_add, charTwo_sub_eq_add,
          show (polyToLaurentInv T₂ * α + polyToLaurentInv T₁) ^ 2 =
            (polyToLaurentInv T₂ * α + polyToLaurentInv T₁) ^ (2 ^ 1) by simp,
          laurent_add_pow_two_pow, pow_one, mul_pow, hRg, hSg, hT₁, hT₂,
          polyToLaurentInv_mul, polyToLaurentInv_mul, polyToLaurentInv_pow, polyToLaurentInv_pow]
        ring
      have hne_sub : polyToLaurentInv T₂ * α - polyToLaurentInv T₁ ≠ 0 :=
        sub_ne_zero.mpr (hαirr T₁ T₂ hT₂ne)
      simp only [ZMod.card 2, hΔdeg] at hmob
      change (polyToLaurentInv S * α ^ 2 - polyToLaurentInv R).order =
        (S.natDegree : ℤ) - 2 - (laurentPartialQuotient α (n + 1)).order at hmob
      rw [hmul, HahnSeries.order_mul (polyToLaurentInv_ne_zero g hgne) (pow_ne_zero 2 hne_sub),
        order_polyToLaurentInv, order_pow hne_sub] at hmob
      have hSdeg : S.natDegree = g.natDegree + 2 * T₂.natDegree := by
        rw [hSg, hT₂, Polynomial.natDegree_mul hgne (pow_ne_zero 2 hT₂ne), Polynomial.natDegree_pow]
      push_cast at hmob
      omega
    have hXT₂_of_g1 : g.natDegree = 1 → Polynomial.X ∣ T₂ := by
      intro hd1
      have hSg_deg : (Polynomial.X * P).natDegree = 1 + 2 * T₂.natDegree := by
        rw [← hS_eq, hSg, hT₂, Polynomial.natDegree_mul hgne (pow_ne_zero 2 hT₂ne),
          Polynomial.natDegree_pow, hd1]
      -- Since `X ∣ g` and `g.natDegree = 1`, `g = X`!
      obtain ⟨c, hc⟩ := hXg
      have hc0 : c.natDegree = 0 := by
        have hcne : c ≠ 0 := fun h0 => hgne (by rw [hc, h0, mul_zero])
        have := congrArg Polynomial.natDegree hc
        rw [Polynomial.natDegree_mul hXne hcne, Polynomial.natDegree_X, hd1] at this
        omega
      have hc1 : c = 1 := by
        have hcne : c ≠ 0 := fun h0 => hgne (by rw [hc, h0, mul_zero])
        have hcc : c.coeff 0 ≠ 0 := fun h0 => hcne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hc0, h0, map_zero])
        rw [Polynomial.eq_C_of_natDegree_eq_zero hc0]
        rcases zmod2_eq_zero_or_one (c.coeff 0) with h | h
        · exact absurd h hcc
        · rw [h, map_one]
      have hgX : g = Polynomial.X := by rw [hc, hc1, mul_one]
      have hPT₂ : P = T₂ ^ 2 := by
        apply mul_left_cancel₀ hXne
        rw [← hS_eq, hSg, hT₂, hgX]
      exact Polynomial.prime_X.dvd_of_dvd_pow (hPT₂ ▸ hXP)
    have hT₂_deg_lt : T₂.natDegree < Q.natDegree := by
      have hdegPQ : P.natDegree = Q.natDegree := by
        have hfrac : polyToLaurentInv P / polyToLaurentInv Q =
            laurentConvNum α (n + 1) / laurentConvDen α (n + 1) :=
          (div_eq_div_iff (polyToLaurentInv_ne_zero Q hQ)
            (LaurentConvergent.denominator_step α hαirr n).1).mpr
            (by rw [mul_comm (laurentConvNum _ _)]; exact hconv)
        have hsub := (laurent_sub_convergent_order α hαirr).1 (by omega) n
        rw [← hfrac] at hsub
        have hPQ_ne : polyToLaurentInv P / polyToLaurentInv Q ≠ 0 :=
          div_ne_zero (polyToLaurentInv_ne_zero P hPne) (polyToLaurentInv_ne_zero Q hQ)
        have hord_eq : (polyToLaurentInv P / polyToLaurentInv Q).order = α.order := by
          have h1 : polyToLaurentInv P / polyToLaurentInv Q =
              α - (α - polyToLaurentInv P / polyToLaurentInv Q) := by ring
          rw [h1]
          exact order_sub_eq_left hαne (sub_ne_zero.mpr (by
            intro h0
            apply hαirr P Q hQ
            have := congrArg (polyToLaurentInv Q * ·) h0
            rw [mul_div_cancel₀ _ (polyToLaurentInv_ne_zero Q hQ)] at this
            exact this)) hsub
        rw [order_div (polyToLaurentInv_ne_zero P hPne) (polyToLaurentInv_ne_zero Q hQ),
          order_polyToLaurentInv, order_polyToLaurentInv, hαord] at hord_eq
        omega
      have hPdeg_pos : 1 ≤ P.natDegree := by
        have := Polynomial.natDegree_le_of_dvd hXP hPne
        simpa using this
      have hSdeg : 1 + P.natDegree = g.natDegree + 2 * T₂.natDegree := by
        have h1 := congrArg Polynomial.natDegree hSg
        rw [hT₂, hS_eq, Polynomial.natDegree_mul hXne hPne, Polynomial.natDegree_X,
          Polynomial.natDegree_mul hgne (pow_ne_zero 2 hT₂ne), Polynomial.natDegree_pow] at h1
        exact h1
      omega
    exact ⟨hXP, T₁, T₂, hT₂ne, hcopT, g.natDegree, by omega, hgd_le2, hTord, hXT₂_of_g1, hT₂_deg_lt⟩
  -- Prove `∀ n, -(laurentPartialQuotient α (n + 1)).order ≤ 2` by strong induction on `n`.
  have hbound : ∀ n : ℕ, -(laurentPartialQuotient α (n + 1)).order ≤ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_contra hgt
      have hge3 : 3 ≤ -(laurentPartialQuotient α (n + 1)).order := by omega
      obtain ⟨P, Q, hPQ, hQ, hconv, hQdeg⟩ := coprime_convergent α hαirr n
      obtain ⟨_, T₁, T₂, hT₂ne, hcopT, gd, hgd1, hgd2, hTord, hXT₂, hT₂lt⟩ :=
        hkey n P Q hPQ hQ hconv (by omega)
      -- From `hTord`, `sZ = (T₂ * α - T₁).order - T₂.natDegree` satisfies `2 * sZ = 2 * gd - 2 -
      -- b_{n+1}.order`.
      set sZ : ℤ := (polyToLaurentInv T₂ * α - polyToLaurentInv T₁).order - (T₂.natDegree : ℤ)
      have hsZ_eq : 2 * sZ = 2 * (gd : ℤ) - 2 - (laurentPartialQuotient α (n + 1)).order := by
        dsimp only [sZ]; omega
      have hsZ_ge2 : 2 ≤ sZ := by omega
      let s : ℕ := sZ.toNat
      have hs_eq : (s : ℤ) = sZ := Int.toNat_of_nonneg (by omega)
      obtain ⟨m, c, hc, hPm, hQm, hbm⟩ :=
        (laurent_eq_convergent_of_order α hαirr T₁ T₂ hcopT hT₂ne).1 s (by omega)
          (by dsimp only [sZ] at hs_eq; omega)
      have hconv_m : polyToLaurentInv T₁ * laurentConvDen α (m + 1) =
          polyToLaurentInv T₂ * laurentConvNum α (m + 1) := by rw [hPm, hQm]; ring
      -- Since `T₂.natDegree < Q.natDegree`, we have `m < n`!
      have hm_lt_n : m < n := by
        have hQm_ord : (laurentConvDen α (m + 1)).order = -(T₂.natDegree : ℤ) := by
          have h1 := congrArg (·.order) hQm
          rw [order_polyToLaurentInv,
            HahnSeries.order_mul (by simp [HahnSeries.C_apply, hc])
              (LaurentConvergent.denominator_step α hαirr m).1,
            HahnSeries.C_apply, HahnSeries.order_single hc, zero_add] at h1
          exact h1.symm
        have hmono : StrictAnti fun k : ℕ => (laurentConvDen α (k + 1)).order :=
          strictAnti_nat_of_succ_lt fun k => (LaurentConvergent.denominator_step α hαirr k).2.2.1
        by_contra hge
        have hle : n ≤ m := Nat.le_of_not_lt hge
        have : (laurentConvDen α (m + 1)).order ≤ (laurentConvDen α (n + 1)).order :=
          hmono.antitone hle
        omega
      rcases (by omega : gd = 1 ∨ gd = 2) with h1 | h2
      · -- `gd = 1`: `X ∣ T₂` and `-(b_{m+1}).order = s ≥ 2`, so `hkey` on `m` gives `X ∣ T₁`,
        -- contradicting `IsCoprime T₁ T₂`!
        have hXT₂' : Polynomial.X ∣ T₂ := hXT₂ h1
        have hXT₁' : Polynomial.X ∣ T₁ :=
          (hkey m T₁ T₂ hcopT hT₂ne hconv_m (by omega)).1
        have hXunit : IsUnit (Polynomial.X : Polynomial (ZMod 2)) :=
          hcopT.isUnit_of_dvd' hXT₁' hXT₂'
        have := Polynomial.natDegree_eq_zero_of_isUnit hXunit
        simp at this
      · -- `gd = 2`: `2 * s = 2 - b_{n+1}.order ≥ 5`, so `s ≥ 3`, contradicting `ih m hm_lt_n`!
        have ihm := ih m hm_lt_n
        omega
  intro n m hm
  cases n with
  | zero =>
    rw [(laurentPartialQuotient_zero _).1, laurentPolyPart_coeff]
    split_ifs with hm0
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hαord]; omega)
    · rfl
  | succ n =>
    have hb := hbound n
    by_cases h0 : laurentPartialQuotient α (n + 1) = 0
    · simp [h0]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

/-! ### Part 5: Baum–Sweet cubics with bounded partial quotients (Theorem 1) -/

/-- Substitution of `u : PowerSeries (ZMod 2)` (with `u.constantCoeff = 0`, `u ≠ 0`) into a
Laurent series `β ∈ (ZMod 2)((x⁻¹))` via `PowerSeries.substAlgHom`, sending `X ↦ u` and
`laurentInvVar (ZMod 2) = X⁻¹ ↦ u⁻¹`. -/
private noncomputable def substLaurent (u : PowerSeries (ZMod 2))
    (hu : PowerSeries.HasSubst u) (β : LaurentSeries (ZMod 2)) : LaurentSeries (ZMod 2) :=
  let k : ℕ := (-β.order).toNat
  (HahnSeries.ofPowerSeries ℤ (ZMod 2) u)⁻¹ ^ k *
    HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.substAlgHom hu (PowerSeries.mk fun n =>
      β.coeff ((n : ℤ) - k)))

private theorem substLaurent_eq_of_ge {u : PowerSeries (ZMod 2)} (hu : PowerSeries.HasSubst u)
    (hu0 : u ≠ 0) (β : LaurentSeries (ZMod 2)) (k : ℕ) (hk : -(k : ℤ) ≤ β.order) :
    substLaurent u hu β =
      (HahnSeries.ofPowerSeries ℤ (ZMod 2) u)⁻¹ ^ k *
        HahnSeries.ofPowerSeries ℤ (ZMod 2)
          (PowerSeries.substAlgHom hu (PowerSeries.mk fun n => β.coeff ((n : ℤ) - k))) := by
  have huL : HahnSeries.ofPowerSeries ℤ (ZMod 2) u ≠ 0 := by
    intro h0; exact hu0 (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm))
  set k₀ : ℕ := (-β.order).toNat
  have hk₀_le : k₀ ≤ k := by dsimp only [k₀]; omega
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k = k₀ + d := ⟨k - k₀, by omega⟩
  have hshift : PowerSeries.mk (fun n => β.coeff ((n : ℤ) - k)) =
      PowerSeries.X ^ d * PowerSeries.mk (fun n => β.coeff ((n : ℤ) - k₀)) := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    split_ifs with hdn
    · rw [PowerSeries.coeff_mk]
      congr 1; omega
    · by_cases hβ : β = 0
      · simp [hβ]
      · exact HahnSeries.coeff_eq_zero_of_lt_order (by dsimp only [k₀] at hd; omega)
  dsimp only [substLaurent]
  rw [hshift, map_mul, map_pow, PowerSeries.substAlgHom_X hu, map_mul, map_pow, hd, pow_add]
  have hcancel : (HahnSeries.ofPowerSeries ℤ (ZMod 2) u)⁻¹ ^ d *
    HahnSeries.ofPowerSeries ℤ (ZMod 2) u ^ d = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ huL, one_pow]
  calc
    (HahnSeries.ofPowerSeries ℤ (ZMod 2) u)⁻¹ ^ k₀ * HahnSeries.ofPowerSeries ℤ (ZMod 2)
        ((PowerSeries.substAlgHom hu) (PowerSeries.mk fun n => β.coeff (↑n - ↑k₀)))
      = (HahnSeries.ofPowerSeries ℤ (ZMod 2) u)⁻¹ ^ k₀ *
          ((HahnSeries.ofPowerSeries ℤ (ZMod 2) u)⁻¹ ^ d *
            HahnSeries.ofPowerSeries ℤ (ZMod 2) u ^ d) *
          HahnSeries.ofPowerSeries ℤ (ZMod 2)
            ((PowerSeries.substAlgHom hu) (PowerSeries.mk fun n => β.coeff (↑n - ↑k₀))) := by
        rw [hcancel, mul_one]
    _ = _ := by ring

private theorem substLaurent_add {u : PowerSeries (ZMod 2)} (hu : PowerSeries.HasSubst u)
    (hu0 : u ≠ 0) (a b : LaurentSeries (ZMod 2)) :
    substLaurent u hu (a + b) = substLaurent u hu a + substLaurent u hu b := by
  let k : ℕ := max (max (-a.order).toNat (-b.order).toNat) (-(a + b).order).toNat
  have hka : -(k : ℤ) ≤ a.order := by dsimp only [k]; omega
  have hkb : -(k : ℤ) ≤ b.order := by dsimp only [k]; omega
  have hkab : -(k : ℤ) ≤ (a + b).order := by dsimp only [k]; omega
  rw [substLaurent_eq_of_ge hu hu0 (a + b) k hkab, substLaurent_eq_of_ge hu hu0 a k hka,
    substLaurent_eq_of_ge hu hu0 b k hkb, ← mul_add, ← map_add, ← map_add]
  congr 3

private theorem substLaurent_zero {u : PowerSeries (ZMod 2)} (hu : PowerSeries.HasSubst u)
    (hu0 : u ≠ 0) : substLaurent u hu 0 = 0 := by
  rw [substLaurent_eq_of_ge hu hu0 0 0 (by simp)]
  have h0 : PowerSeries.mk (fun n : ℕ =>
    (0 : LaurentSeries (ZMod 2)).coeff ((n : ℤ) - ((0 : ℕ) : ℤ))) = 0 := by
    ext n; simp
  rw [h0, map_zero, map_zero, mul_zero]

private theorem substLaurent_mul {u : PowerSeries (ZMod 2)} (hu : PowerSeries.HasSubst u)
    (hu0 : u ≠ 0) (a b : LaurentSeries (ZMod 2)) :
    substLaurent u hu (a * b) = substLaurent u hu a * substLaurent u hu b := by
  by_cases ha : a = 0
  · subst ha; simp [substLaurent_zero hu hu0]
  by_cases hb : b = 0
  · subst hb; simp [substLaurent_zero hu hu0]
  let ka : ℕ := (-a.order).toNat
  let kb : ℕ := (-b.order).toNat
  have hka : -(ka : ℤ) ≤ a.order := by dsimp only [ka]; omega
  have hkb : -(kb : ℤ) ≤ b.order := by dsimp only [kb]; omega
  have hkab : -((ka + kb : ℕ) : ℤ) ≤ (a * b).order := by
    rw [HahnSeries.order_mul ha hb]; push_cast; omega
  rw [substLaurent_eq_of_ge hu hu0 (a * b) (ka + kb) hkab, substLaurent_eq_of_ge hu hu0 a ka hka,
    substLaurent_eq_of_ge hu hu0 b kb hkb]
  have hmk : PowerSeries.mk (fun n => (a * b).coeff ((n : ℤ) - (ka + kb : ℕ))) =
      PowerSeries.mk (fun n => a.coeff ((n : ℤ) - ka)) *
        PowerSeries.mk (fun n => b.coeff ((n : ℤ) - kb)) := by
    have haL : a = HahnSeries.single (-(ka : ℤ)) 1 *
        HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.mk fun n => a.coeff ((n : ℤ) - ka)) := by
      ext m
      rw [show m = (m + (ka : ℤ)) + -(ka : ℤ) by ring, HahnSeries.coeff_single_mul_add, one_mul]
      by_cases hm : m + (ka : ℤ) < 0
      · rw [ofPowerSeries_coeff_neg _ hm]
        exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
      · lift (m + (ka : ℤ)) to ℕ using (by omega) with n hn
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
        congr 1
    have hbL : b = HahnSeries.single (-(kb : ℤ)) 1 *
        HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.mk fun n => b.coeff ((n : ℤ) - kb)) := by
      ext m
      rw [show m = (m + (kb : ℤ)) + -(kb : ℤ) by ring, HahnSeries.coeff_single_mul_add, one_mul]
      by_cases hm : m + (kb : ℤ) < 0
      · rw [ofPowerSeries_coeff_neg _ hm]
        exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
      · lift (m + (kb : ℤ)) to ℕ using (by omega) with n hn
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
        congr 1
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_mul]
    have habL : a * b = HahnSeries.single (-((ka + kb : ℕ) : ℤ)) 1 *
        (HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.mk fun n => a.coeff ((n : ℤ) - ka)) *
          HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.mk fun n =>
            b.coeff ((n : ℤ) - kb))) := by
      conv_lhs => rw [haL, hbL]
      have hs : HahnSeries.single (-(ka : ℤ)) (1 : ZMod 2) * HahnSeries.single (-(kb : ℤ)) 1 =
          HahnSeries.single (-((ka + kb : ℕ) : ℤ)) 1 := by
        rw [HahnSeries.single_mul_single, one_mul,
          show -(ka : ℤ) + -(kb : ℤ) = -((ka + kb : ℕ) : ℤ) by push_cast; ring]
      rw [← hs]; ring
    ext m
    by_cases hm : m < 0
    · rw [ofPowerSeries_coeff_neg _ hm,
        ← map_mul, ofPowerSeries_coeff_neg _ hm]
    · lift m to ℕ using (by omega)
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk, habL]
      have h1 := HahnSeries.coeff_single_mul_add (a := (m : ℤ)) (r := (1 : ZMod 2))
        (x := HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.mk fun n => a.coeff ((n : ℤ) - ka)) *
          HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.mk fun n => b.coeff ((n : ℤ) - kb)))
        (b := -((ka + kb : ℕ) : ℤ))
      rw [one_mul, show (m : ℤ) + -((ka + kb : ℕ) : ℤ) = (m : ℤ) - ((ka + kb : ℕ) : ℤ) by ring]
        at h1
      exact h1
  rw [hmk, map_mul, map_mul, pow_add]
  ring

private theorem substLaurent_one {u : PowerSeries (ZMod 2)} (hu : PowerSeries.HasSubst u)
    (hu0 : u ≠ 0) : substLaurent u hu 1 = 1 := by
  rw [substLaurent_eq_of_ge hu hu0 1 0 (by simp)]
  have h1 : PowerSeries.mk (fun n : ℕ =>
      (1 : LaurentSeries (ZMod 2)).coeff ((n : ℤ) - ((0 : ℕ) : ℤ))) = 1 := by
    ext n
    rw [PowerSeries.coeff_mk, Nat.cast_zero, sub_zero, HahnSeries.coeff_one, PowerSeries.coeff_one]
    split_ifs with h1 h2 <;> first | rfl | omega
  rw [h1, pow_zero, one_mul, map_one, map_one]

private theorem substLaurent_inv {u : PowerSeries (ZMod 2)} (hu : PowerSeries.HasSubst u)
    (hu0 : u ≠ 0) (a : LaurentSeries (ZMod 2)) :
    substLaurent u hu a⁻¹ = (substLaurent u hu a)⁻¹ := by
  by_cases ha : a = 0
  · subst ha; simp [substLaurent_zero hu hu0]
  have hmul : substLaurent u hu a * substLaurent u hu a⁻¹ = 1 := by
    rw [← substLaurent_mul hu hu0, mul_inv_cancel₀ ha, substLaurent_one hu hu0]
  have hne : substLaurent u hu a ≠ 0 := fun h0 => one_ne_zero (by rw [← hmul, h0, zero_mul])
  exact eq_inv_of_mul_eq_one_right hmul

private theorem substLaurent_single_neg {u : PowerSeries (ZMod 2)} (hu : PowerSeries.HasSubst u)
    (hu0 : u ≠ 0) (k : ℕ) :
    substLaurent u hu (HahnSeries.single (-(k : ℤ)) 1) = (HahnSeries.ofPowerSeries ℤ
      (ZMod 2) u)⁻¹ ^ k := by
  rw [substLaurent_eq_of_ge hu hu0 _ k (by simp [HahnSeries.order_single])]
  have h1 : PowerSeries.mk (fun n : ℕ =>
      (HahnSeries.single (-(k : ℤ)) (1 : ZMod 2)).coeff ((n : ℤ) - k)) = 1 := by
    ext n
    rw [PowerSeries.coeff_mk, HahnSeries.coeff_single, PowerSeries.coeff_one]
    split_ifs with h1 h2 <;> first | rfl | omega
  rw [h1, map_one, map_one, mul_one]

private theorem substLaurent_pos_order {u : PowerSeries (ZMod 2)} (hu : PowerSeries.HasSubst u)
    (hu0 : u ≠ 0) (huc0 : PowerSeries.constantCoeff u = 0) {a : LaurentSeries (ZMod 2)}
    (ha : ∀ m : ℤ, m ≤ 0 → a.coeff m = 0) :
    ∀ m : ℤ, m ≤ 0 → (substLaurent u hu a).coeff m = 0 := by
  have hge0 : (0 : ℤ) ≤ a.order := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · by_contra hlt
      exact coeff_order_ne_zero ha0 (ha a.order (by omega))
  rw [substLaurent_eq_of_ge hu hu0 a 0 (by simpa using hge0), pow_zero, one_mul]
  intro m hm
  rcases lt_or_eq_of_le hm with hlt | rfl
  · exact ofPowerSeries_coeff_neg _ hlt
  · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_zero_eq_constantCoeff]
    have hX : ∃ f, PowerSeries.mk (fun n : ℕ => a.coeff ((n : ℤ) - ((0 : ℕ) : ℤ))) =
        PowerSeries.X * f := by
      refine ⟨PowerSeries.mk fun n => a.coeff ((n + 1 : ℕ) : ℤ), ?_⟩
      ext n
      cases n with
      | zero => simp [ha 0 le_rfl]
      | succ n =>
        rw [PowerSeries.coeff_mk, mul_comm, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk]
        simp
    obtain ⟨f, hf⟩ := hX
    rw [hf, map_mul, PowerSeries.substAlgHom_X hu, map_mul, huc0, zero_mul]

private def baumSweetCubicCoeff (k : ℕ) : ZMod 2 :=
  if k = 0 then 0
  else
    let t : LaurentSeries (ZMod 2) := HahnSeries.single 1 1
    let tr : LaurentSeries (ZMod 2) :=
      ∑ j ∈ Finset.range k,
        HahnSeries.single (j : ℤ) (if _ : j < k then baumSweetCubicCoeff j else 0)
    t.coeff (k : ℤ) + (t * tr + tr ^ 2 + tr ^ 3).coeff (k : ℤ)
termination_by k

private theorem baumSweetCubicCoeff_zero : baumSweetCubicCoeff 0 = 0 := by
  rw [baumSweetCubicCoeff]; simp

private theorem baumSweetCubicCoeff_succ (k : ℕ) (hk : 1 ≤ k) :
    baumSweetCubicCoeff k =
      (HahnSeries.single (1 : ℤ) (1 : ZMod 2)).coeff (k : ℤ) +
        ((HahnSeries.single (1 : ℤ) (1 : ZMod 2)) *
            (∑ j ∈ Finset.range k, HahnSeries.single (j : ℤ) (baumSweetCubicCoeff j)) +
          (∑ j ∈ Finset.range k, HahnSeries.single (j : ℤ) (baumSweetCubicCoeff j)) ^ 2 +
          (∑ j ∈ Finset.range k, HahnSeries.single (j : ℤ) (baumSweetCubicCoeff j)) ^ 3).coeff
          (k : ℤ) := by
  rw [baumSweetCubicCoeff, ite_eq_right (by omega)]
  have htr : (∑ j ∈ Finset.range k, HahnSeries.single (j : ℤ)
      (if _ : j < k then baumSweetCubicCoeff j else 0)) =
      ∑ j ∈ Finset.range k, HahnSeries.single (j : ℤ) (baumSweetCubicCoeff j) :=
    Finset.sum_congr rfl fun j hj => by rw [dite_eq_left (Finset.mem_range.mp hj)]
  dsimp only
  rw [htr]

/-- **Baum–Sweet: cubics with bounded partial quotients.** Let $p \in \mathbb{F}_2[x]$ have degree
at least $1$. If $f \in \mathbb{F}_2((x^{-1}))$ satisfies $f^3 + p^{-1} f + 1 = 0$, then $f$ has
bounded partial quotients.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Theorem 1 (quoting Baum and Sweet, Corollary 3) (`integers-2026-A57-thm-1`). -/
public theorem baumSweet_cubic_boundedPartialQuotients (p : Polynomial (ZMod 2))
    (hp : 1 ≤ p.natDegree) (f : LaurentSeries (ZMod 2))
    (hf : f ^ 3 + (polyToLaurentInv p)⁻¹ * f + 1 = 0) :
    LaurentHasBoundedPartialQuotients f := by
  have hpne : p ≠ 0 := fun h0 => by simp [h0] at hp
  have hpe : polyToLaurentInv p ≠ 0 := polyToLaurentInv_ne_zero p hpne
  -- Step 1: Construct a root `α` of `x α^3 + α + x = 0` via strong recursion on `h = α + 1`.
  let t : LaurentSeries (ZMod 2) := HahnSeries.single 1 1
  have ht_mul_x : laurentInvVar (ZMod 2) * t = 1 := laurentInvVar_mul_single_one
  have ht_eq : t = (laurentInvVar (ZMod 2))⁻¹ :=
    eq_inv_of_mul_eq_one_right ht_mul_x
  let c : ℕ → ZMod 2 := baumSweetCubicCoeff
  have hc0 : c 0 = 0 := baumSweetCubicCoeff_zero
  have hc_succ : ∀ k : ℕ, 1 ≤ k →
      c k = t.coeff (k : ℤ) +
        (t * (∑ j ∈ Finset.range k, HahnSeries.single (j : ℤ) (c j)) +
          (∑ j ∈ Finset.range k, HahnSeries.single (j : ℤ) (c j)) ^ 2 +
          (∑ j ∈ Finset.range k, HahnSeries.single (j : ℤ) (c j)) ^ 3).coeff (k : ℤ) :=
    baumSweetCubicCoeff_succ
  let h : LaurentSeries (ZMod 2) := HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.mk c)
  have hh_le0 : ∀ m : ℤ, m ≤ 0 → h.coeff m = 0 := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · exact ofPowerSeries_coeff_neg _ hlt
    · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
        PowerSeries.coeff_mk, hc0]
  have hh_nat : ∀ k : ℕ, h.coeff (k : ℤ) = c k := fun k => by
    dsimp only [h]; rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  have hmul_ord : ∀ (a b : LaurentSeries (ZMod 2)) (n r : ℤ),
      (∀ m : ℤ, m < n → a.coeff m = 0) → (∀ m : ℤ, m < r → b.coeff m = 0) →
      ∀ m : ℤ, m < n + r → (a * b).coeff m = 0 := by
    intro a b n r ha hb m hm
    by_cases hab : a * b = 0
    · simp [hab]
    · have ha0 := left_ne_zero_of_mul hab
      have hb0 := right_ne_zero_of_mul hab
      have hna : n ≤ a.order := by
        by_contra hlt; exact coeff_order_ne_zero ha0 (ha a.order (by omega))
      have hrb : r ≤ b.order := by
        by_contra hlt; exact coeff_order_ne_zero hb0 (hb b.order (by omega))
      exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [HahnSeries.order_mul ha0 hb0]; omega)
  have hheq : h + t * h + h ^ 2 + h ^ 3 = t := by
    ext m
    simp only [HahnSeries.coeff_add]
    have ht_le0 : ∀ i : ℤ, i < 1 → t.coeff i = 0 := fun i hi => by
      dsimp only [t]; rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
    have hh_lt1 : ∀ i : ℤ, i < 1 → h.coeff i = 0 := fun i hi => hh_le0 i (by omega)
    by_cases hm : m < 1
    · rw [hh_lt1 m hm, ht_le0 m hm,
        hmul_ord t h 1 1 ht_le0 hh_lt1 m (by omega),
        show h ^ 2 = h * h by ring, hmul_ord h h 1 1 hh_lt1 hh_lt1 m (by omega),
        show h ^ 3 = (h * h) * h by ring,
        hmul_ord (h * h) h 2 1 (hmul_ord h h 1 1 hh_lt1 hh_lt1) hh_lt1 m (by omega)]
      simp
    · lift m to ℕ using (by omega)
      have hm1 : 1 ≤ m := by omega
      let tr : LaurentSeries (ZMod 2) := ∑ j ∈ Finset.range m, HahnSeries.single (j : ℤ) (c j)
      have htr_lt1 : ∀ i : ℤ, i < 1 → tr.coeff i = 0 := by
        intro i hi
        dsimp only [tr]
        rw [coeff_finset_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [HahnSeries.coeff_single]
        split_ifs with hij
        · have hj0 : j = 0 := by omega
          rw [hj0, hc0]
        · rfl
      have hdiff_lt : ∀ i : ℤ, i < (m : ℤ) → (h - tr).coeff i = 0 := by
        intro i hi
        rw [HahnSeries.coeff_sub]
        by_cases hi0 : i < 0
        · rw [hh_le0 i (by omega), htr_lt1 i (by omega), sub_self]
        · lift i to ℕ using (by omega)
          rw [hh_nat i]
          have htr_i : tr.coeff (i : ℤ) = c i := by
            dsimp only [tr]
            rw [coeff_finset_sum, Finset.sum_eq_single i]
            · simp
            · intro j _ hji; rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
            · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
          rw [htr_i, sub_self]
      have h1 : (t * h).coeff (m : ℤ) = (t * tr).coeff (m : ℤ) := by
        have hd := hmul_ord t (h - tr) 1 m ht_le0 hdiff_lt m (by omega)
        rw [mul_sub, HahnSeries.coeff_sub] at hd
        exact sub_eq_zero.mp hd
      have h2 : (h ^ 2).coeff (m : ℤ) = (tr ^ 2).coeff (m : ℤ) := by
        have hfac : h ^ 2 - tr ^ 2 = (h - tr) * (h + tr) := by
          rw [charTwo_sub_eq_add, charTwo_sub_eq_add]
          have h0 := charTwo_add_self (h * tr)
          calc
            h ^ 2 + tr ^ 2 = h ^ 2 + (h * tr + h * tr) + tr ^ 2 := by rw [h0, add_zero]
            _ = (h + tr) * (h + tr) := by ring
        have hsum_lt1 : ∀ i : ℤ, i < 1 → (h + tr).coeff i = 0 := fun i hi => by
          rw [HahnSeries.coeff_add, hh_lt1 i hi, htr_lt1 i hi, add_zero]
        have hd := hmul_ord (h - tr) (h + tr) m 1 hdiff_lt hsum_lt1 m (by omega)
        rw [← hfac, HahnSeries.coeff_sub] at hd
        exact sub_eq_zero.mp hd
      have h3 : (h ^ 3).coeff (m : ℤ) = (tr ^ 3).coeff (m : ℤ) := by
        have hfac : h ^ 3 - tr ^ 3 = (h - tr) * (h ^ 2 + h * tr + tr ^ 2) := by ring
        have hq_lt1 : ∀ i : ℤ, i < 1 → (h ^ 2 + h * tr + tr ^ 2).coeff i = 0 := fun i hi => by
          simp only [HahnSeries.coeff_add, pow_two]
          rw [hmul_ord h h 1 1 hh_lt1 hh_lt1 i (by omega),
            hmul_ord h tr 1 1 hh_lt1 htr_lt1 i (by omega),
            hmul_ord tr tr 1 1 htr_lt1 htr_lt1 i (by omega), add_zero, add_zero]
        have hd := hmul_ord (h - tr) (h ^ 2 + h * tr + tr ^ 2) m 1 hdiff_lt hq_lt1 m (by omega)
        rw [← hfac, HahnSeries.coeff_sub] at hd
        exact sub_eq_zero.mp hd
      rw [hh_nat m, h1, h2, h3, hc_succ m hm1]
      simp only [HahnSeries.coeff_add]
      have h0 := CharTwo.add_self_eq_zero ((t * tr).coeff (m : ℤ) + (tr ^ 2).coeff (m : ℤ) +
        (tr ^ 3).coeff (m : ℤ))
      calc
        t.coeff (m : ℤ) + ((t * tr).coeff (m : ℤ) + (tr ^ 2).coeff (m : ℤ) +
          (tr ^ 3).coeff (m : ℤ)) +
            (t * tr).coeff (m : ℤ) + (tr ^ 2).coeff (m : ℤ) + (tr ^ 3).coeff (m : ℤ)
          = t.coeff (m : ℤ) +
              (((t * tr).coeff (m : ℤ) + (tr ^ 2).coeff (m : ℤ) + (tr ^ 3).coeff (m : ℤ)) +
                ((t * tr).coeff (m : ℤ) + (tr ^ 2).coeff (m : ℤ) + (tr ^ 3).coeff (m : ℤ))) := by
            ring
        _ = t.coeff (m : ℤ) := by rw [h0, add_zero]
  let α : LaurentSeries (ZMod 2) := 1 + h
  have hα_root : laurentInvVar (ZMod 2) * α ^ 3 + α + laurentInvVar (ZMod 2) = 0 := by
    have hα_t : α ^ 3 + t * α + 1 = 0 := by
      dsimp only [α]
      have h1 : (1 + h) ^ 3 = 1 + h + h ^ 2 + h ^ 3 := by
        have h0 := charTwo_add_self h
        have h0' := charTwo_add_self (h ^ 2)
        calc
          (1 + h) ^ 3 = 1 + (h + h + h) + (h ^ 2 + h ^ 2 + h ^ 2) + h ^ 3 := by ring
          _ = 1 + ((h + h) + h) + ((h ^ 2 + h ^ 2) + h ^ 2) + h ^ 3 := by ring
          _ = 1 + h + h ^ 2 + h ^ 3 := by rw [h0, h0', zero_add, zero_add]
      rw [h1, mul_add, mul_one]
      have h01 := charTwo_add_self (1 : LaurentSeries (ZMod 2))
      calc
        1 + h + h ^ 2 + h ^ 3 + (t + t * h) + 1
          = (h + t * h + h ^ 2 + h ^ 3) + t + (1 + 1) := by ring
        _ = t + t + 0 := by rw [hheq, h01]
        _ = 0 := by rw [add_zero, charTwo_add_self]
    have := congrArg (laurentInvVar (ZMod 2) * ·) hα_t
    rw [mul_add, mul_add, ← mul_assoc, ht_mul_x, one_mul, mul_one, mul_zero] at this
    exact this
  -- Step 2: Build `u : PowerSeries (ZMod 2)` with `toLaurent u = (polyToLaurentInv p)⁻¹`.
  have hpinv_ord : ((polyToLaurentInv p)⁻¹).order = (p.natDegree : ℤ) := by
    rw [order_inv (polyToLaurentInv_ne_zero _ (by assumption)), order_polyToLaurentInv, neg_neg]
  let u : PowerSeries (ZMod 2) := PowerSeries.mk fun n => ((polyToLaurentInv p)⁻¹).coeff (n : ℤ)
  have huL : HahnSeries.ofPowerSeries ℤ (ZMod 2) u = (polyToLaurentInv p)⁻¹ := by
    ext m
    by_cases hm : m < 0
    · rw [ofPowerSeries_coeff_neg _ hm]
      symm
      exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hpinv_ord]; omega)
    · lift m to ℕ using (by omega)
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
  have hu0 : u ≠ 0 := fun h0 => inv_ne_zero hpe (by rw [← huL, h0, map_zero])
  have huc0 : PowerSeries.constantCoeff u = 0 := by
    rw [PowerSeries.constantCoeff_mk, Nat.cast_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hpinv_ord]; omega)
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero huc0
  -- Step 3: `f' = substLaurent u hu α` satisfies `f'^3 + p⁻¹ * f' + 1 = 0`, so `f = f'`!
  let f' := substLaurent u hu α
  have hf'_eq : f' ^ 3 + (polyToLaurentInv p)⁻¹ * f' + 1 = 0 := by
    have hα_t : α ^ 3 + t * α + 1 = 0 := by
      have := congrArg (t * ·) hα_root
      rw [mul_add, mul_add, ← mul_assoc, mul_comm t (laurentInvVar (ZMod 2)), ht_mul_x, one_mul,
        mul_zero] at this
      exact this
    have hst : substLaurent u hu t = (polyToLaurentInv p)⁻¹ := by
      rw [ht_eq, substLaurent_inv hu hu0, laurentInvVar,
        show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, substLaurent_single_neg hu hu0 1, pow_one,
        inv_inv, huL]
    have h0 : substLaurent u hu 0 = 0 := substLaurent_zero hu hu0
    have hs := congrArg (substLaurent u hu) hα_t
    rw [substLaurent_add hu hu0, substLaurent_add hu hu0,
      show α ^ 3 = α * (α * α) by ring, substLaurent_mul hu hu0, substLaurent_mul hu hu0,
      substLaurent_mul hu hu0, hst, substLaurent_one hu hu0, h0] at hs
    simpa [f', pow_succ, mul_assoc] using hs
  have hf_eq_f' : f = f' := by
    obtain ⟨_, _, hfc0⟩ := baumSweet_root_order_zero le_rfl hp hf
    obtain ⟨_, _, hf'c0⟩ := baumSweet_root_order_zero le_rfl hp hf'_eq
    have hfac : (f + f') * (f ^ 2 + f * f' + f' ^ 2 + (polyToLaurentInv p)⁻¹) = 0 := by
      have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := by
        rw [show (2 : LaurentSeries (ZMod 2)) = 1 + 1 by ring]
        exact charTwo_add_self 1
      have h0 : (f + f') * (f ^ 2 + f * f' + f' ^ 2 + (polyToLaurentInv p)⁻¹) =
          (f ^ 3 + (polyToLaurentInv p)⁻¹ * f + 1) + (f' ^ 3 + (polyToLaurentInv p)⁻¹ * f' +
            1) := by
        linear_combination (f ^ 2 * f' + f * f' ^ 2 - 1) * h2
      rw [h0, hf, hf'_eq, add_zero]
    have hsec_ne : f ^ 2 + f * f' + f' ^ 2 + (polyToLaurentInv p)⁻¹ ≠ 0 := by
      intro h0
      have hc := congrArg (fun s : LaurentSeries (ZMod 2) => s.coeff 0) h0
      have hord_f : ∀ m : ℤ, m < 0 → f.coeff m = 0 := fun m hm =>
        HahnSeries.coeff_eq_zero_of_lt_order
          (by rw [(baumSweet_root_order_zero le_rfl hp hf).2.1]; exact hm)
      have hord_f' : ∀ m : ℤ, m < 0 → f'.coeff m = 0 := fun m hm =>
        HahnSeries.coeff_eq_zero_of_lt_order
          (by rw [(baumSweet_root_order_zero le_rfl hp hf'_eq).2.1]; exact hm)
      have hmul0 : ∀ (a b : LaurentSeries (ZMod 2)),
          (∀ m : ℤ, m < 0 → a.coeff m = 0) → (∀ m : ℤ, m < 0 → b.coeff m = 0) →
          (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
        intro a b ha hb
        have hpa : a = HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.mk fun n =>
          a.coeff (n : ℤ)) := by
          ext m
          by_cases hm : m < 0
          · rw [ofPowerSeries_coeff_neg _ hm, ha m hm]
          · lift m to ℕ using (by omega)
            rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
        have hpb : b = HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.mk fun n =>
          b.coeff (n : ℤ)) := by
          ext m
          by_cases hm : m < 0
          · rw [ofPowerSeries_coeff_neg _ hm, hb m hm]
          · lift m to ℕ using (by omega)
            rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
        conv_lhs => rw [hpa, hpb, ← map_mul]
        rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
          PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_mk,
          PowerSeries.constantCoeff_mk, Nat.cast_zero]
      have hpinv0 : ((polyToLaurentInv p)⁻¹).coeff 0 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (by rw [hpinv_ord]; omega)
      simp only [HahnSeries.coeff_add, HahnSeries.coeff_zero, pow_two, hpinv0, add_zero] at hc
      rw [hmul0 f f hord_f hord_f, hmul0 f f' hord_f hord_f', hmul0 f' f' hord_f' hord_f',
        hfc0, hf'c0] at hc
      exact absurd hc (by decide)
    have hsum0 := (mul_eq_zero.mp hfac).resolve_right hsec_ne
    rw [← add_zero f, ← hsum0, ← add_assoc, charTwo_add_self, zero_add]
  -- Step 4: `substLaurent` commutes with `laurentPolyPart` and `laurentPartialQuotient`,
  -- so every partial quotient of `f = substLaurent u hu α` has order `≥ -2 * p.natDegree`!
  have hpp_comm : ∀ β : LaurentSeries (ZMod 2),
      laurentPolyPart (substLaurent u hu β) = substLaurent u hu (laurentPolyPart β) := by
    intro β
    have hsplit : β = laurentPolyPart β + (β - laurentPolyPart β) := by ring
    have hrem : ∀ m : ℤ, m ≤ 0 → (β - laurentPolyPart β).coeff m = 0 := fun m hm => by
      rw [HahnSeries.coeff_sub, laurentPolyPart_coeff, ite_eq_left hm, sub_self]
    have hrem_s := substLaurent_pos_order hu hu0 huc0 hrem
    have hpoly_s : laurentPolyPart (substLaurent u hu (laurentPolyPart β)) =
        substLaurent u hu (laurentPolyPart β) := by
      -- `laurentPolyPart β` is a finite sum of `single (-k) c`, which maps to a polynomial in `p`.
      by_cases h0 : laurentPolyPart β = 0
      · rw [h0, substLaurent_zero hu hu0, laurentPolyPart_of_pos_order (fun _ _ => rfl)]
      · set d : ℕ := (-(laurentPolyPart β).order).toNat
        have hpp_eq : laurentPolyPart β =
            ∑ k ∈ Finset.range (d + 1),
              if (laurentPolyPart β).coeff (-(k : ℤ)) = 0 then 0
              else HahnSeries.single (-(k : ℤ)) 1 := by
          ext m
          rw [coeff_finset_sum]
          by_cases hm : m ≤ 0
          · by_cases hlt : m < -(d : ℤ)
            · have hord_le : -(d : ℤ) ≤ (laurentPolyPart β).order := by dsimp only [d]; omega
              rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega)]
              symm
              refine Finset.sum_eq_zero fun k hk => ?_
              have hkle : k < d + 1 := Finset.mem_range.mp hk
              split_ifs
              · simp
              · rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
            · lift (-m) to ℕ using (by omega) with k hk
              have hmk : m = -(k : ℤ) := by omega
              have hklt : k < d + 1 := by omega
              rw [hmk, Finset.sum_eq_single k]
              · split_ifs with hc
                · simpa using hc
                · rw [HahnSeries.coeff_single, ite_eq_left rfl]
                  rcases zmod2_eq_zero_or_one ((laurentPolyPart β).coeff (-(k : ℤ))) with h | h
                  · exact absurd h hc
                  · exact h
              · intro j _ hjk
                split_ifs
                · simp
                · rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
              · intro hmem
                exact absurd (Finset.mem_range.mpr hklt) hmem
          · rw [laurentPolyPart_coeff, ite_eq_right hm]
            symm
            refine Finset.sum_eq_zero fun k _ => ?_
            split_ifs
            · simp
            · rw [HahnSeries.coeff_single, ite_eq_right (by omega)]
        rw [hpp_eq]
        have hsum_s : ∀ (s : Finset ℕ) (g : ℕ → LaurentSeries (ZMod 2)),
            substLaurent u hu (∑ k ∈ s, g k) = ∑ k ∈ s, substLaurent u hu (g k) := by
          intro s g
          classical
          induction s using Finset.induction_on with
          | empty => simp only [Finset.sum_empty, substLaurent_zero hu hu0]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, substLaurent_add hu hu0, ih]
        rw [hsum_s]
        have hpp_sum : ∀ (s : Finset ℕ) (g : ℕ → LaurentSeries (ZMod 2)),
            laurentPolyPart (∑ k ∈ s, g k) = ∑ k ∈ s, laurentPolyPart (g k) := by
          intro s g
          classical
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty]
            exact laurentPolyPart_of_pos_order (fun _ _ => rfl)
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, laurentPolyPart_add, ih]
        rw [hpp_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · rw [substLaurent_zero hu hu0, laurentPolyPart_of_pos_order (fun _ _ => rfl)]
        · rw [substLaurent_single_neg hu hu0 k, huL, inv_inv, ← polyToLaurentInv_pow,
            laurentPolyPart_polyToLaurentInv]
    conv_lhs => rw [hsplit]
    rw [substLaurent_add hu hu0, laurentPolyPart_add, hpoly_s,
      laurentPolyPart_of_pos_order hrem_s, add_zero]
  have hcomp_comm : ∀ n : ℕ,
      laurentCompleteQuotient f' n = substLaurent u hu (laurentCompleteQuotient α n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [laurentCompleteQuotient, laurentCompleteQuotient, ih, hpp_comm,
        charTwo_sub_eq_add, charTwo_sub_eq_add, ← substLaurent_add hu hu0, substLaurent_inv hu hu0]
  have hdeg2 := baumSweet_x_cubic_partialQuotient_degree_le_two α hα_root
  refine ⟨2 * (p.natDegree : ℤ), fun n m hm => ?_⟩
  rw [hf_eq_f', laurentPartialQuotient, hcomp_comm n, hpp_comm, ← laurentPartialQuotient]
  -- `laurentPartialQuotient α n` has order `≥ -2` (by `hdeg2`), so `substLaurent` has order `≥ -2 *
  -- deg p`.
  have hge2 : (-2 : ℤ) ≤ (laurentPartialQuotient α n).order := by
    by_cases h0 : laurentPartialQuotient α n = 0
    · simp [h0]
    · by_contra hlt
      exact coeff_order_ne_zero h0 (hdeg2 n _ (by omega))
  rw [substLaurent_eq_of_ge hu hu0 _ 2 (by simpa using hge2), huL, inv_inv, ← polyToLaurentInv_pow]
  set ps := PowerSeries.substAlgHom hu
    (PowerSeries.mk fun k : ℕ => (laurentPartialQuotient α n).coeff ((k : ℤ) - ((2 : ℕ) : ℤ)))
  by_cases hps0 : ps = 0
  · rw [hps0, map_zero, mul_zero, HahnSeries.coeff_zero]
  · have hps_ne : HahnSeries.ofPowerSeries ℤ (ZMod 2) ps ≠ 0 := fun h0 =>
      hps0 (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (h0.trans (map_zero _).symm))
    have hps_ord : 0 ≤ (HahnSeries.ofPowerSeries ℤ (ZMod 2) ps).order := by
      by_contra hlt
      exact coeff_order_ne_zero hps_ne
        (ofPowerSeries_coeff_neg _ (by omega))
    have hp2_ne : polyToLaurentInv (p ^ 2) ≠ 0 := polyToLaurentInv_ne_zero _ (pow_ne_zero 2 hpne)
    exact HahnSeries.coeff_eq_zero_of_lt_order (by
      rw [HahnSeries.order_mul hp2_ne hps_ne, order_polyToLaurentInv, Polynomial.natDegree_pow]
      push_cast; omega)

/-! ### Part 6: Bounded partial quotients for a cubic of Ayadi et al. (Corollary 1) -/

/-- **Bounded partial quotients for a cubic of Ayadi et al.** Let $\ell \ge 2$ and let
$A \in \mathbb{F}_2[x]$ be a polynomial of degree $2\ell$ whose constant and linear coefficients
are both $1$, that is, $A = x^{2\ell} + \sum_{i=2}^{2\ell-1} e_i x^i + x + 1$ with
$e_i \in \mathbb{F}_2$. If $\alpha \in \mathbb{F}_2((x^{-1}))$ has positive degree in $x$ (the
largest exponent of $x$ occurring in $\alpha$ is positive) and satisfies
$x^\ell \alpha^3 + A \alpha^2 + 1 = 0$, then $\alpha$ has bounded partial quotients.

Source: Tuangrat Chaichana, Natthaphong Chitmung, and Vichian Laohakosol, *Certain Algebraic
Formal Laurent Series with Bounded Partial Quotients*, INTEGERS 26 (2026), Article A57,
Corollary 1 (`integers-2026-A57-cor-1`). -/
public theorem ayadi_cubic_boundedPartialQuotients (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (A : Polynomial (ZMod 2)) (hA : A.natDegree = 2 * ℓ) (hA₁ : A.coeff 1 = 1)
    (hA₀ : A.coeff 0 = 1) (α : LaurentSeries (ZMod 2)) (hdeg : α.order < 0)
    (hroot : laurentInvVar (ZMod 2) ^ ℓ * α ^ 3 + polyToLaurentInv A * α ^ 2 + 1 = 0) :
    LaurentHasBoundedPartialQuotients α := by
  classical
  have hXne : (Polynomial.X : Polynomial (ZMod 2)) ≠ 0 := Polynomial.X_ne_zero
  have hXℓne : (Polynomial.X : Polynomial (ZMod 2)) ^ ℓ ≠ 0 := pow_ne_zero ℓ hXne
  have hAne : A ≠ 0 := fun h0 => by simp [h0] at hA₀
  have hαne : α ≠ 0 := fun h0 => by simp [h0] at hdeg
  have hXe : laurentInvVar (ZMod 2) ≠ 0 := by
    rw [← polyToLaurentInv_X]; exact polyToLaurentInv_ne_zero _ hXne
  have hXℓe : laurentInvVar (ZMod 2) ^ ℓ ≠ 0 := pow_ne_zero ℓ hXe
  have hAe : polyToLaurentInv A ≠ 0 := polyToLaurentInv_ne_zero A hAne
  -- Step 1: `α.order = -ℓ` and `(α - A / x^ℓ).order = 3 * ℓ`.
  have hXℓ_ord : (laurentInvVar (ZMod 2) ^ ℓ).order = -(ℓ : ℤ) := by
    rw [← polyToLaurentInv_X, ← polyToLaurentInv_pow, order_polyToLaurentInv,
      Polynomial.natDegree_X_pow]
  have hA_ord : (polyToLaurentInv A).order = -(2 * (ℓ : ℤ)) := by
    rw [order_polyToLaurentInv, hA]; push_cast; rfl
  have hαord : α.order = -(ℓ : ℤ) := by
    by_contra hne
    have h1 : (laurentInvVar (ZMod 2) ^ ℓ * α ^ 3).order = -(ℓ : ℤ) + 3 * α.order := by
      rw [HahnSeries.order_mul hXℓe (pow_ne_zero 3 hαne), hXℓ_ord, order_pow hαne]
      push_cast; rfl
    have h2 : (polyToLaurentInv A * α ^ 2).order = -(2 * (ℓ : ℤ)) + 2 * α.order := by
      rw [HahnSeries.order_mul hAe (pow_ne_zero 2 hαne), hA_ord, order_pow hαne]
      push_cast; rfl
    have hsum_ne : laurentInvVar (ZMod 2) ^ ℓ * α ^ 3 + polyToLaurentInv A * α ^ 2 ≠ 0 := by
      intro h0; rw [h0, zero_add] at hroot; exact one_ne_zero hroot
    have hmin_lt0 : (laurentInvVar (ZMod 2) ^ ℓ * α ^ 3 +
      polyToLaurentInv A * α ^ 2).order < 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [order_add_eq_left (mul_ne_zero hXℓe (pow_ne_zero 3 hαne))
          (mul_ne_zero hAe (pow_ne_zero 2 hαne)) (by omega), h1]
        omega
      · rw [add_comm, order_add_eq_left (mul_ne_zero hAe (pow_ne_zero 2 hαne))
          (mul_ne_zero hXℓe (pow_ne_zero 3 hαne)) (by omega), h2]
        omega
    have hord :=
      order_add_eq_left hsum_ne one_ne_zero (by rw [HahnSeries.order_one]; exact hmin_lt0)
    rw [hroot, HahnSeries.order_zero] at hord
    omega
  have hα_sub_AC : α - polyToLaurentInv A / polyToLaurentInv (Polynomial.X ^ ℓ) =
      (laurentInvVar (ZMod 2) ^ ℓ * α ^ 2)⁻¹ := by
    rw [polyToLaurentInv_pow, polyToLaurentInv_X, charTwo_sub_eq_add]
    have hmul : laurentInvVar (ZMod 2) ^ ℓ * α ^ 2 *
        (α + polyToLaurentInv A / laurentInvVar (ZMod 2) ^ ℓ) = 1 := by
      have h1 : laurentInvVar (ZMod 2) ^ ℓ * α ^ 2 *
          (α + polyToLaurentInv A / laurentInvVar (ZMod 2) ^ ℓ) =
          laurentInvVar (ZMod 2) ^ ℓ * α ^ 3 + polyToLaurentInv A * α ^ 2 := by
        field_simp [hXℓe]
      rw [h1, ← add_zero (laurentInvVar (ZMod 2) ^ ℓ * α ^ 3 + polyToLaurentInv A * α ^ 2),
        ← hroot, ← add_assoc, charTwo_add_self, zero_add]
    exact eq_inv_of_mul_eq_one_right hmul
  have hα_sub_AC_ord : (α - polyToLaurentInv A / polyToLaurentInv (Polynomial.X ^ ℓ)).order =
      3 * (ℓ : ℤ) := by
    rw [hα_sub_AC, order_inv (mul_ne_zero hXℓe (pow_ne_zero 2 hαne)),
      HahnSeries.order_mul hXℓe (pow_ne_zero 2 hαne), hXℓ_ord,
      order_pow hαne, hαord]
    push_cast; ring
  -- Step 2: `α` is irrational!
  have hαirr : LaurentIsIrrational α := by
    intro P₀ Q₀ hQ₀ heq
    let d := EuclideanDomain.gcd P₀ Q₀
    have hdne : d ≠ 0 := fun hz => hQ₀ (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_right P₀ Q₀))
    let P := P₀ / d
    let Q := Q₀ / d
    have hPd : P₀ = d * P :=
      (EuclideanDomain.mul_div_cancel' hdne (EuclideanDomain.gcd_dvd_left P₀ Q₀)).symm
    have hQd : Q₀ = d * Q :=
      (EuclideanDomain.mul_div_cancel' hdne (EuclideanDomain.gcd_dvd_right P₀ Q₀)).symm
    have hQne : Q ≠ 0 := fun hz => hQ₀ (by rw [hQd, hz, mul_zero])
    have hcop : IsCoprime P Q := by
      obtain ⟨u, v, huv⟩ : ∃ u v : Polynomial (ZMod 2), P₀ * u + Q₀ * v = d :=
        ⟨EuclideanDomain.gcdA P₀ Q₀, EuclideanDomain.gcdB P₀ Q₀,
          (EuclideanDomain.gcd_eq_gcd_ab P₀ Q₀).symm⟩
      refine ⟨u, v, ?_⟩
      apply mul_left_cancel₀ hdne
      calc
        d * (u * P + v * Q) = (d * P) * u + (d * Q) * v := by ring
        _ = P₀ * u + Q₀ * v := by rw [← hPd, ← hQd]
        _ = d * 1 := by rw [huv, mul_one]
    have hfeq : polyToLaurentInv Q * α = polyToLaurentInv P := by
      apply mul_left_cancel₀ (polyToLaurentInv_ne_zero d hdne)
      rw [← mul_assoc, ← polyToLaurentInv_mul, ← hQd, heq, hPd, polyToLaurentInv_mul]
    have hPne : P ≠ 0 := fun h0 =>
      mul_ne_zero (polyToLaurentInv_ne_zero Q hQne) hαne (by rw [hfeq, h0, polyToLaurentInv_zero])
    have hpoly : Polynomial.X ^ ℓ * P ^ 3 + A * P ^ 2 * Q + Q ^ 3 = 0 := by
      apply polyToLaurentInv_injective
      simp only [polyToLaurentInv_add, polyToLaurentInv_mul, polyToLaurentInv_pow,
        polyToLaurentInv_X, polyToLaurentInv_zero]
      have hmul := congrArg (polyToLaurentInv Q ^ 3 * ·) hroot
      rw [mul_zero] at hmul
      have h1 : polyToLaurentInv Q ^ 3 * α ^ 3 = polyToLaurentInv P ^ 3 := by rw [← mul_pow, hfeq]
      have h2 : polyToLaurentInv Q ^ 3 * α ^ 2 = polyToLaurentInv P ^ 2 * polyToLaurentInv Q := by
        rw [show polyToLaurentInv Q ^ 3 * α ^ 2 = (polyToLaurentInv Q * α) ^ 2 * polyToLaurentInv Q
          by ring, hfeq]
      linear_combination hmul - laurentInvVar (ZMod 2) ^ ℓ * h1 - polyToLaurentInv A * h2
    have hPQ3 : P ∣ Q ^ 3 := by
      have h1 : Q ^ 3 = P * (Polynomial.X ^ ℓ * P ^ 2 + A * P * Q) := by
        rw [← add_zero (Q ^ 3), ← hpoly]
        have h0 := CharTwo.add_self_eq_zero (Q ^ 3)
        calc
          Q ^ 3 + (Polynomial.X ^ ℓ * P ^ 3 + A * P ^ 2 * Q + Q ^ 3)
            = Polynomial.X ^ ℓ * P ^ 3 + A * P ^ 2 * Q + (Q ^ 3 + Q ^ 3) := by ring
          _ = P * (Polynomial.X ^ ℓ * P ^ 2 + A * P * Q) := by rw [h0, add_zero]; ring
      exact ⟨_, h1⟩
    have hPunit : IsUnit P := (hcop.pow_right (n := 3)).isUnit_of_dvd' dvd_rfl hPQ3
    have hPdeg0 : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hPunit
    have hord := congrArg (·.order) hfeq
    rw [HahnSeries.order_mul (polyToLaurentInv_ne_zero Q hQne) hαne, order_polyToLaurentInv,
      order_polyToLaurentInv, hαord, hPdeg0] at hord
    omega
  -- Step 3: Möbius representation `α = (A * α^2 + 1) / (X^ℓ * α^2 + 0)`.
  let B : Polynomial (ZMod 2) := 1
  let C : Polynomial (ZMod 2) := Polynomial.X ^ ℓ
  let D : Polynomial (ZMod 2) := 0
  have hΔ : A * D - B * C ≠ 0 := by
    simp only [B, C, D, mul_zero, one_mul, zero_sub, neg_ne_zero]
    exact hXℓne
  have hΔdeg : (A * D - B * C).natDegree = ℓ := by
    simp only [B, C, D, mul_zero, one_mul, zero_sub, Polynomial.natDegree_neg,
      Polynomial.natDegree_X_pow]
  have hfix : α = (polyToLaurentInv A * α ^ Fintype.card (ZMod 2) + polyToLaurentInv B) /
      (polyToLaurentInv C * α ^ Fintype.card (ZMod 2) + polyToLaurentInv D) := by
    have hden_ne : polyToLaurentInv C * α ^ Fintype.card (ZMod 2) + polyToLaurentInv D ≠ 0 := by
      simp only [C, D, polyToLaurentInv_pow, polyToLaurentInv_X, polyToLaurentInv_zero, add_zero,
        ZMod.card 2]
      exact mul_ne_zero hXℓe (pow_ne_zero 2 hαne)
    rw [eq_div_iff hden_ne]
    simp only [B, C, D, polyToLaurentInv_pow, polyToLaurentInv_X, polyToLaurentInv_one,
      polyToLaurentInv_zero, add_zero, ZMod.card 2]
    have h0 := charTwo_add_self (polyToLaurentInv A * α ^ 2 + 1)
    calc
      α * (laurentInvVar (ZMod 2) ^ ℓ * α ^ 2)
        = (laurentInvVar (ZMod 2) ^ ℓ * α ^ 3 + polyToLaurentInv A * α ^ 2 + 1) +
            (polyToLaurentInv A * α ^ 2 + 1) := by
          rw [show (laurentInvVar (ZMod 2) ^ ℓ * α ^ 3 + polyToLaurentInv A * α ^ 2 + 1) +
              (polyToLaurentInv A * α ^ 2 + 1) =
              laurentInvVar (ZMod 2) ^ ℓ * α ^ 3 +
                ((polyToLaurentInv A * α ^ 2 + 1) + (polyToLaurentInv A * α ^ 2 + 1)) by ring,
            h0, add_zero]
          ring
      _ = polyToLaurentInv A * α ^ 2 + 1 := by rw [hroot, zero_add]
  -- Step 4: Strong induction proving `∀ n, -(laurentPartialQuotient α (n + 1)).order ≤ ℓ`
  -- AND if `X ∤ Q_n`, then `-(laurentPartialQuotient α (n + 1)).order ≤ ℓ - 1`!
  -- First prove the `n = 0` bound `-(b_1).order ≤ ℓ - 1` directly from `A.coeff 1 = 1`.
  have hb1_le : -(laurentPartialQuotient α 1).order ≤ (ℓ : ℤ) - 1 := by
    obtain ⟨hres_ne, hres_ord⟩ := LaurentConvergent.residual_order α hαirr 1
    obtain ⟨_, _, _, hstep0⟩ := LaurentConvergent.denominator_step α hαirr 0
    rw [(laurentConv_one α).2, one_mul, (laurentConv_one α).1,
      (laurentPartialQuotient_zero _).1] at hres_ord
    rw [show (0 + 1 : ℕ) = 1 from rfl, (laurentConv_one α).2, HahnSeries.order_one,
      add_zero] at hstep0
    -- `α - laurentPolyPart α = (A % X^ℓ) / X^ℓ + (x^ℓ α^2)⁻¹`.
    let qA : Polynomial (ZMod 2) := A /ₘ Polynomial.X ^ ℓ
    let rA : Polynomial (ZMod 2) := A %ₘ Polynomial.X ^ ℓ
    have hA_div : A = Polynomial.X ^ ℓ * qA + rA := by
      simpa [qA, rA, add_comm] using (Polynomial.modByMonic_add_div A (Polynomial.X ^ ℓ)).symm
    have hrA_deg : rA.natDegree < ℓ := by
      have hmon : (Polynomial.X ^ ℓ : Polynomial (ZMod 2)).Monic := Polynomial.monic_X_pow ℓ
      by_cases hr0 : rA = 0
      · simp [hr0]; omega
      · have hlt := Polynomial.degree_modByMonic_lt A hmon
        rw [Polynomial.degree_X_pow] at hlt
        exact_mod_cast (Polynomial.degree_eq_natDegree hr0 ▸ hlt)
    have hrA_c1 : rA.coeff 1 = 1 := by
      have hc := congrArg (fun R : Polynomial (ZMod 2) => R.coeff 1) hA_div
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', ite_eq_right
        (by omega), zero_add] at hc
      rw [← hc, hA₁]
    have hrAne : rA ≠ 0 := fun h0 => by simp [h0] at hrA_c1
    have hrA_deg1 : 1 ≤ rA.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hrA_c1]; decide)
    have hα_split : α = polyToLaurentInv qA +
        (polyToLaurentInv rA / laurentInvVar (ZMod 2) ^ ℓ +
          (laurentInvVar (ZMod 2) ^ ℓ * α ^ 2)⁻¹) := by
      have h1 := hα_sub_AC
      rw [polyToLaurentInv_pow, polyToLaurentInv_X, charTwo_sub_eq_add] at h1
      have h2 : polyToLaurentInv A / laurentInvVar (ZMod 2) ^ ℓ =
          polyToLaurentInv qA + polyToLaurentInv rA / laurentInvVar (ZMod 2) ^ ℓ := by
        rw [hA_div, polyToLaurentInv_add, polyToLaurentInv_mul, polyToLaurentInv_pow,
          polyToLaurentInv_X, add_div, mul_div_cancel_left₀ _ hXℓe]
      have hsplit_eq : α = (α + polyToLaurentInv A / laurentInvVar (ZMod 2) ^ ℓ) +
          polyToLaurentInv A / laurentInvVar (ZMod 2) ^ ℓ := by
        rw [add_assoc, charTwo_add_self, add_zero]
      conv_lhs => rw [hsplit_eq]
      rw [h1, h2]
      ring
    have hrem1_ord : (polyToLaurentInv rA / laurentInvVar (ZMod 2) ^ ℓ).order =
        (ℓ : ℤ) - (rA.natDegree : ℤ) := by
      rw [order_div (polyToLaurentInv_ne_zero rA hrAne) hXℓe, order_polyToLaurentInv, hXℓ_ord]
      ring
    have hrem2_ord : ((laurentInvVar (ZMod 2) ^ ℓ * α ^ 2)⁻¹).order = 3 * (ℓ : ℤ) := by
      rw [← hα_sub_AC, hα_sub_AC_ord]
    have hrem_ord : (polyToLaurentInv rA / laurentInvVar (ZMod 2) ^ ℓ +
        (laurentInvVar (ZMod 2) ^ ℓ * α ^ 2)⁻¹).order = (ℓ : ℤ) - (rA.natDegree : ℤ) := by
      rw [order_add_eq_left (div_ne_zero (polyToLaurentInv_ne_zero rA hrAne) hXℓe)
        (inv_ne_zero (mul_ne_zero hXℓe (pow_ne_zero 2 hαne))) (by rw [hrem1_ord, hrem2_ord]; omega),
        hrem1_ord]
    have hrem_supp : ∀ m : ℤ, m ≤ 0 →
        (polyToLaurentInv rA / laurentInvVar (ZMod 2) ^ ℓ +
          (laurentInvVar (ZMod 2) ^ ℓ * α ^ 2)⁻¹).coeff m = 0 := fun m hm =>
      HahnSeries.coeff_eq_zero_of_lt_order (by rw [hrem_ord]; omega)
    have hpp : laurentPolyPart α = polyToLaurentInv qA := by
      conv_lhs => rw [hα_split]
      rw [laurentPolyPart_add, laurentPolyPart_polyToLaurentInv,
        laurentPolyPart_of_pos_order hrem_supp, add_zero]
    have hsub_eq : α - laurentPolyPart α =
        polyToLaurentInv rA / laurentInvVar (ZMod 2) ^ ℓ +
          (laurentInvVar (ZMod 2) ^ ℓ * α ^ 2)⁻¹ := by
      rw [hpp]
      conv_lhs => rw [hα_split]
      rw [add_sub_cancel_left]
    rw [hsub_eq, hrem_ord, show (1 + 1 : ℕ) = 0 + 2 from rfl, hstep0] at hres_ord
    omega
  -- Helper: strong induction on `n` for BOTH `-(b_{n+1}).order ≤ ℓ` AND
  -- `(¬ X ∣ Q_n) → -(b_{n+1}).order ≤ ℓ - 1`.
  have hmain : ∀ n : ℕ,
      -(laurentPartialQuotient α (n + 1)).order ≤ (ℓ : ℤ) ∧
      ∀ (P Q : Polynomial (ZMod 2)), IsCoprime P Q → Q ≠ 0 →
        polyToLaurentInv P * laurentConvDen α (n + 1) =
          polyToLaurentInv Q * laurentConvNum α (n + 1) →
        ¬ Polynomial.X ∣ Q → -(laurentPartialQuotient α (n + 1)).order ≤ (ℓ : ℤ) - 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      -- Helper to prove both parts from a single coprime convergent `(P, Q)` of `α` at `n`.
      have hboth : ∀ (P Q : Polynomial (ZMod 2)), IsCoprime P Q → Q ≠ 0 →
          polyToLaurentInv P * laurentConvDen α (n + 1) =
            polyToLaurentInv Q * laurentConvNum α (n + 1) →
          -(laurentPartialQuotient α (n + 1)).order ≤ (ℓ : ℤ) ∧
          (¬ Polynomial.X ∣ Q → -(laurentPartialQuotient α (n + 1)).order ≤ (ℓ : ℤ) - 1) := by
        intro P Q hPQ hQ hconv
        obtain ⟨hQn, _, _, hden_step⟩ := LaurentConvergent.denominator_step α hαirr n
        obtain ⟨hres_ne, hres_ord⟩ := LaurentConvergent.residual_order α hαirr (n + 1)
        -- `Q.natDegree = -(laurentConvDen α (n + 1)).order`.
        have hQdeg : (Q.natDegree : ℤ) = -(laurentConvDen α (n + 1)).order := by
          obtain ⟨P', Q', hPQ', hQ', hconv', hQ'deg⟩ := coprime_convergent α hαirr n
          have hmul : P * Q' = Q * P' := by
            apply polyToLaurentInv_injective
            rw [polyToLaurentInv_mul, polyToLaurentInv_mul]
            apply mul_left_cancel₀ hQn
            calc
              laurentConvDen α (n + 1) * (polyToLaurentInv P * polyToLaurentInv Q')
                = (polyToLaurentInv P * laurentConvDen α (n + 1)) * polyToLaurentInv Q' := by ring
              _ = (polyToLaurentInv Q * laurentConvNum α (n + 1)) * polyToLaurentInv Q' := by
                  rw [hconv]
              _ = polyToLaurentInv Q * (polyToLaurentInv Q' * laurentConvNum α (n + 1)) := by ring
              _ = polyToLaurentInv Q * (polyToLaurentInv P' * laurentConvDen α (n + 1)) := by
                  rw [← hconv']
              _ = laurentConvDen α (n + 1) * (polyToLaurentInv Q * polyToLaurentInv P') := by ring
          have hass : Associated Q Q' := associated_of_dvd_dvd
            (hPQ.symm.dvd_of_dvd_mul_left ⟨P', hmul⟩)
            (hPQ'.symm.dvd_of_dvd_mul_left ⟨P, by linear_combination -hmul⟩)
          obtain ⟨u, hu⟩ := hass
          have hu0 : (u : Polynomial (ZMod 2)).natDegree = 0 :=
            Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
          rw [hQ'deg, ← hu, Polynomial.natDegree_mul hQ u.ne_zero, hu0, add_zero, neg_neg]
        have hQe : polyToLaurentInv Q ≠ 0 := polyToLaurentInv_ne_zero Q hQ
        have hdiff_ord : (α - polyToLaurentInv P / polyToLaurentInv Q).order =
            2 * (Q.natDegree : ℤ) - (laurentPartialQuotient α (n + 1)).order := by
          have hfrac : polyToLaurentInv P / polyToLaurentInv Q =
              laurentConvNum α (n + 1) / laurentConvDen α (n + 1) :=
            (div_eq_div_iff hQe hQn).mpr (by rw [mul_comm (laurentConvNum _ _)]; exact hconv)
          rw [hfrac, show α - laurentConvNum α (n + 1) / laurentConvDen α (n + 1) =
              (laurentConvDen α (n + 1) * α - laurentConvNum α (n + 1)) /
                laurentConvDen α (n + 1) by rw [sub_div, mul_div_cancel_left₀ _ hQn],
            order_div hres_ne hQn, hres_ord, hden_step]
          omega
        -- Split into 3 cases on `(α - P / Q).order` vs `3 * ℓ = (α - A / X^ℓ).order`!
        rcases lt_trichotomy (α - polyToLaurentInv P / polyToLaurentInv Q).order (3 * (ℓ : ℤ))
          with hlt | heq | hgt
        · -- Case 1: `(α - P/Q).order < 3 * ℓ`.
          have hsub_ne : α - polyToLaurentInv P / polyToLaurentInv Q ≠ 0 := by
            intro h0
            apply hαirr P Q hQ
            have := congrArg (polyToLaurentInv Q * ·) h0
            rw [mul_sub, mul_div_cancel₀ _ hQe, mul_zero] at this
            exact sub_eq_zero.mp this
          have hAC_ne : α - polyToLaurentInv A / polyToLaurentInv C ≠ 0 := by
            rw [show C = Polynomial.X ^ ℓ from rfl, hα_sub_AC]
            exact inv_ne_zero (mul_ne_zero hXℓe (pow_ne_zero 2 hαne))
          have hPQ_AC : polyToLaurentInv A / polyToLaurentInv C -
              polyToLaurentInv P / polyToLaurentInv Q =
              (α - polyToLaurentInv P / polyToLaurentInv Q) -
                (α - polyToLaurentInv A / polyToLaurentInv C) := by ring
          have hord_eq : (polyToLaurentInv A / polyToLaurentInv C -
              polyToLaurentInv P / polyToLaurentInv Q).order =
              (α - polyToLaurentInv P / polyToLaurentInv Q).order := by
            rw [hPQ_AC]
            refine order_sub_eq_left hsub_ne hAC_ne ?_
            rw [show C = Polynomial.X ^ ℓ from rfl, hα_sub_AC_ord]
            exact hlt
          have hnum_ne : A * Q - C * P ≠ 0 := by
            intro h0
            have h1 : polyToLaurentInv A / polyToLaurentInv C -
                polyToLaurentInv P / polyToLaurentInv Q = 0 := by
              have h2 := congrArg polyToLaurentInv h0
              simp only [polyToLaurentInv_sub, polyToLaurentInv_mul, polyToLaurentInv_zero] at h2
              rw [div_sub_div _ _ (polyToLaurentInv_ne_zero C hXℓne) hQe, h2, zero_div]
            rw [h1] at hPQ_AC
            have h3 := congrArg (·.order) (sub_eq_zero.mp hPQ_AC.symm)
            rw [show C = Polynomial.X ^ ℓ from rfl, hα_sub_AC_ord] at h3
            omega
          have hord_le : (polyToLaurentInv A / polyToLaurentInv C -
              polyToLaurentInv P / polyToLaurentInv Q).order ≤ (ℓ : ℤ) + (Q.natDegree : ℤ) := by
            rw [div_sub_div _ _ (polyToLaurentInv_ne_zero C hXℓne) hQe,
              ← polyToLaurentInv_mul, ← polyToLaurentInv_mul, ← polyToLaurentInv_sub,
              order_div (polyToLaurentInv_ne_zero _ hnum_ne)
                (mul_ne_zero (polyToLaurentInv_ne_zero C hXℓne) hQe),
              HahnSeries.order_mul (polyToLaurentInv_ne_zero C hXℓne) hQe,
              order_polyToLaurentInv, order_polyToLaurentInv, order_polyToLaurentInv,
              show C.natDegree = ℓ by simp [C]]
            omega
          have hle_deg : (Q.natDegree : ℤ) - (laurentPartialQuotient α (n +
            1)).order ≤ (ℓ : ℤ) := by
            omega
          refine ⟨by omega, fun hXQ => ?_⟩
          by_cases hQ0 : Q.natDegree = 0
          · have hn0 : n = 0 := by
              by_contra hnne
              have hmono : StrictAnti fun k : ℕ => (laurentConvDen α (k + 1)).order :=
                strictAnti_nat_of_succ_lt fun k =>
                  (LaurentConvergent.denominator_step α hαirr k).2.2.1
              have hlt0 := hmono (Nat.pos_of_ne_zero hnne)
              dsimp only at hlt0
              rw [show (0 + 1 : ℕ) = 1 from rfl, (laurentConv_one α).2,
                HahnSeries.order_one] at hlt0
              omega
            rw [hn0]; exact hb1_le
          · omega
        · -- Case 2: `(α - P/Q).order = 3 * ℓ`.
          -- `A * Q - C * P = 0` (otherwise `(A/C - P/Q).order ≥ 3ℓ` and `≤ ℓ + deg Q`, so `deg Q ≥
          -- 2ℓ`, contradicting `2 deg Q + d = 3ℓ`!).
          have hnum0 : A * Q - C * P = 0 := by
            by_contra hnum_ne
            have hsub_ne : α - polyToLaurentInv P / polyToLaurentInv Q ≠ 0 := by
              intro h0
              apply hαirr P Q hQ
              have := congrArg (polyToLaurentInv Q * ·) h0
              rw [mul_sub, mul_div_cancel₀ _ hQe, mul_zero] at this
              exact sub_eq_zero.mp this
            have hAC_ne : α - polyToLaurentInv A / polyToLaurentInv C ≠ 0 := by
              rw [show C = Polynomial.X ^ ℓ from rfl, hα_sub_AC]
              exact inv_ne_zero (mul_ne_zero hXℓe (pow_ne_zero 2 hαne))
            have hPQ_AC : polyToLaurentInv A / polyToLaurentInv C -
                polyToLaurentInv P / polyToLaurentInv Q =
                (α - polyToLaurentInv P / polyToLaurentInv Q) -
                  (α - polyToLaurentInv A / polyToLaurentInv C) := by ring
            have hfrac_ne : polyToLaurentInv A / polyToLaurentInv C -
                polyToLaurentInv P / polyToLaurentInv Q ≠ 0 := by
              rw [div_sub_div _ _ (polyToLaurentInv_ne_zero C hXℓne) hQe,
                ← polyToLaurentInv_mul, ← polyToLaurentInv_mul, ← polyToLaurentInv_sub]
              exact div_ne_zero (polyToLaurentInv_ne_zero _ hnum_ne)
                (mul_ne_zero (polyToLaurentInv_ne_zero C hXℓne) hQe)
            have hge3ℓ : 3 * (ℓ : ℤ) ≤ (polyToLaurentInv A / polyToLaurentInv C -
                polyToLaurentInv P / polyToLaurentInv Q).order := by
              rw [hPQ_AC, sub_eq_add_neg]
              have hmin := order_add_ge_min (by rwa [← sub_eq_add_neg, ← hPQ_AC]) hsub_ne
                (neg_ne_zero.mpr hAC_ne)
              rw [HahnSeries.order_neg, show C = Polynomial.X ^ ℓ from rfl, hα_sub_AC_ord, heq,
                min_self] at hmin
              exact hmin
            have hord_le : (polyToLaurentInv A / polyToLaurentInv C -
                polyToLaurentInv P / polyToLaurentInv Q).order ≤ (ℓ : ℤ) + (Q.natDegree : ℤ) := by
              rw [div_sub_div _ _ (polyToLaurentInv_ne_zero C hXℓne) hQe,
                ← polyToLaurentInv_mul, ← polyToLaurentInv_mul, ← polyToLaurentInv_sub,
                order_div (polyToLaurentInv_ne_zero _ hnum_ne)
                  (mul_ne_zero (polyToLaurentInv_ne_zero C hXℓne) hQe),
                HahnSeries.order_mul (polyToLaurentInv_ne_zero C hXℓne) hQe,
                order_polyToLaurentInv, order_polyToLaurentInv, order_polyToLaurentInv,
                show C.natDegree = ℓ by simp [C]]
              omega
            have hbn_neg : (laurentPartialQuotient α (n + 1)).order < 0 := by
              have := (LaurentConvergent.denominator_step α hαirr n).2.2; omega
            omega
          -- `A * Q = X^ℓ * P` with `IsCoprime P Q` and `IsCoprime A X^ℓ` (`A.coeff 0 = 1`),
          -- so `Q` and `X^ℓ` are associates (`deg Q = ℓ` and `X ∣ Q`)!
          have hcopAC : IsCoprime A C := by
            have hAX : IsCoprime A Polynomial.X := by
              -- `A = 1 + X * A'`, so `1 * A + (-A') * X = 1`!
              let A' : Polynomial (ZMod 2) := A /ₘ Polynomial.X
              have hdiv : A = Polynomial.X * A' + Polynomial.C (A.coeff 0) := by
                have h1 := (Polynomial.modByMonic_add_div A Polynomial.X).symm
                rw [Polynomial.modByMonic_X, ← Polynomial.coeff_zero_eq_eval_zero] at h1
                simpa [A', add_comm] using h1
              refine ⟨1, -A', ?_⟩
              rw [one_mul, hdiv, hA₀, map_one]; ring
            exact hAX.pow_right (n := ℓ)
          have hAQ : A * Q = C * P := sub_eq_zero.mp hnum0
          have hass : Associated Q C := associated_of_dvd_dvd
            (hPQ.symm.dvd_of_dvd_mul_right ⟨A, by linear_combination -hAQ⟩)
            (hcopAC.symm.dvd_of_dvd_mul_right ⟨P, by rw [mul_comm, hAQ]⟩)
          obtain ⟨u, hu⟩ := hass
          have hu0 : (u : Polynomial (ZMod 2)).natDegree = 0 :=
            Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
          have hQdeg_ℓ : Q.natDegree = ℓ := by
            have := congrArg Polynomial.natDegree hu
            rw [Polynomial.natDegree_mul hQ u.ne_zero, hu0, add_zero,
              show C.natDegree = ℓ by simp [C]] at this
            exact this
          have hXQ : Polynomial.X ∣ Q := by
            have hXC : Polynomial.X ∣ C := dvd_pow_self Polynomial.X (by omega)
            exact hXC.trans ⟨(u⁻¹ : (Polynomial (ZMod 2))ˣ), by
              rw [← hu, mul_assoc]; simp⟩
          exact ⟨by omega, fun hnot => absurd hXQ hnot⟩
        · -- Case 3: `3 * ℓ < (α - P/Q).order`, so `hclose` holds!
          have hclose : (α - polyToLaurentInv A / polyToLaurentInv C).order <
              (α - polyToLaurentInv P / polyToLaurentInv Q).order := by
            rw [show C = Polynomial.X ^ ℓ from rfl, hα_sub_AC_ord]; exact hgt
          let R := D * P - B * Q
          let S := -C * P + A * Q
          let g := gcd R S
          have hR_eq : R = Q := by
            simp only [R, D, B, zero_mul, one_mul, zero_sub]
            exact CharTwo.neg_eq Q
          have hS_eq : S = Polynomial.X ^ ℓ * P + A * Q := by
            simp only [S, C, neg_mul]
            congr 1; exact CharTwo.neg_eq _
          by_cases hpow : (¬ ∃ T : Polynomial (ZMod 2), R / g = T ^ Fintype.card (ZMod 2)) ∨
              ¬ ∃ T : Polynomial (ZMod 2), S / g = T ^ Fintype.card (ZMod 2)
          · have hlt := lasjaunias_partialQuotient_bound A B C D hΔ hXℓne α hαirr hfix n P Q hPQ
              hQ hconv hclose hpow
            rw [hΔdeg] at hlt
            exact ⟨by omega, fun _ => by omega⟩
          · push Not at hpow
            obtain ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩ := hpow
            simp only [ZMod.card 2] at hT₁ hT₂
            have hgne : g ≠ 0 := fun h0 => hQ (hR_eq ▸ zero_dvd_iff.mp (h0 ▸ gcd_dvd_left R S))
            have hRg : R = g * (R / g) :=
              (EuclideanDomain.mul_div_cancel' hgne (gcd_dvd_left R S)).symm
            have hSg : S = g * (S / g) :=
              (EuclideanDomain.mul_div_cancel' hgne (gcd_dvd_right R S)).symm
            -- `g ∣ X^ℓ` since `g ∣ Q` and `g ∣ X^ℓ * P + A * Q`, so `g ∣ X^ℓ * P`, and `IsCoprime P
            -- Q`!
            have hg_dvd_Xℓ : g ∣ Polynomial.X ^ ℓ := by
              have h1 : g ∣ Q := hR_eq ▸ gcd_dvd_left R S
              have h2 : g ∣ Polynomial.X ^ ℓ * P + A * Q := hS_eq ▸ gcd_dvd_right R S
              have h3 : g ∣ Polynomial.X ^ ℓ * P := by
                have heq : Polynomial.X ^ ℓ * P = (Polynomial.X ^ ℓ * P + A * Q) + A * Q := by
                  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
                rw [heq]
                exact dvd_add h2 (dvd_mul_of_dvd_right h1 A)
              obtain ⟨u, v, huv⟩ := hPQ
              have h4 : Polynomial.X ^ ℓ = u * (Polynomial.X ^ ℓ * P) +
                v * (Polynomial.X ^ ℓ * Q) := by
                calc
                  Polynomial.X ^ ℓ = Polynomial.X ^ ℓ * (u * P + v * Q) := by rw [huv, mul_one]
                  _ = u * (Polynomial.X ^ ℓ * P) + v * (Polynomial.X ^ ℓ * Q) := by ring
              rw [h4]
              exact dvd_add (dvd_mul_of_dvd_right h3 u) (dvd_mul_of_dvd_right
                (dvd_mul_of_dvd_right h1 _) v)
            -- Since `g ∣ X^ℓ` in `𝔽₂[x]`, `g = X^k` where `k = g.natDegree ≤ ℓ`!
            set k : ℕ := g.natDegree
            have hk_le : k ≤ ℓ := by
              have := Polynomial.natDegree_le_of_dvd hg_dvd_Xℓ hXℓne
              simpa using this
            have hg_eq_Xk : g = Polynomial.X ^ k := by
              -- Every divisor of `X^ℓ` in `𝔽₂[x]` is `X^k`!
              have hdiv_Xpow : ∀ (m : ℕ) (h : Polynomial (ZMod 2)), h ∣ Polynomial.X ^ m →
                  h = Polynomial.X ^ h.natDegree := by
                intro m
                induction m with
                | zero =>
                  intro h hdvd
                  have hne : h ≠ 0 := fun h0 => one_ne_zero (zero_dvd_iff.mp (h0 ▸ hdvd))
                  have hd0 : h.natDegree = 0 := by
                    have := Polynomial.natDegree_le_of_dvd hdvd one_ne_zero; simpa using this
                  have hc : h.coeff 0 ≠ 0 := fun h0 =>
                    hne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h0, map_zero])
                  rw [hd0, pow_zero, Polynomial.eq_C_of_natDegree_eq_zero hd0]
                  rcases zmod2_eq_zero_or_one (h.coeff 0) with h' | h'
                  · exact absurd h' hc
                  · simp [h']
                | succ m ih =>
                  intro h hdvd
                  by_cases hXh : Polynomial.X ∣ h
                  · obtain ⟨h', hh'⟩ := hXh
                    have h'dvd : h' ∣ Polynomial.X ^ m := by
                      obtain ⟨q, hq⟩ := hdvd
                      rw [hh', pow_succ', mul_assoc] at hq
                      exact ⟨q, mul_left_cancel₀ hXne hq⟩
                    have h'eq := ih h' h'dvd
                    have hh'ne : h' ≠ 0 := fun h0 =>
                      pow_ne_zero m hXne (zero_dvd_iff.mp (h0 ▸ h'dvd))
                    rw [hh', Polynomial.natDegree_mul hXne hh'ne, Polynomial.natDegree_X,
                      add_comm, pow_succ', ← h'eq]
                  · have hcopX : IsCoprime h Polynomial.X :=
                      (Polynomial.prime_X.irreducible.coprime_iff_not_dvd.mpr hXh).symm
                    have hdvd1 : h ∣ 1 := by
                      have h1 := (hcopX.pow_right (n := m + 1)).isUnit_of_dvd' dvd_rfl hdvd
                      exact isUnit_iff_dvd_one.mp h1
                    exact ih h (hdvd1.trans (one_dvd _))
              exact hdiv_Xpow ℓ g hg_dvd_Xℓ
            -- Key `coeff 1` lemma: if `k ≤ ℓ - 2`, then `X ∤ T₁` and `X^(ℓ - k) * P + A * T₁^2 =
            -- T₂^2`
            -- contradicts `coeff 1`!
            have hk_ge : ℓ - 1 ≤ k := by
              by_contra hlt_k
              have hk2 : k + 2 ≤ ℓ := by omega
              -- `X ∤ T₁`: if `X ∣ T₁`, then `X^(k+1) ∣ Q = X^k * T₁^2`, and `k + 1 ≤ ℓ`,
              -- so `X^(k+1) ∣ S = X^ℓ * P + A * Q`, hence `X^(k+1) ∣ g = X^k`, impossible!
              have hXT₁ : ¬ Polynomial.X ∣ T₁ := by
                intro hXT₁
                have hXk1_Q : Polynomial.X ^ (k + 1) ∣ Q := by
                  rw [← hR_eq, hRg, hT₁, hg_eq_Xk, pow_succ]
                  exact mul_dvd_mul_left (Polynomial.X ^ k) (hXT₁.trans
                    (dvd_pow_self T₁ two_ne_zero))
                have hXk1_S : Polynomial.X ^ (k + 1) ∣ S := by
                  rw [hS_eq]
                  exact dvd_add
                    (dvd_mul_of_dvd_left (pow_dvd_pow Polynomial.X (by omega)) P)
                    (dvd_mul_of_dvd_right hXk1_Q A)
                have hXk1_g : Polynomial.X ^ (k + 1) ∣ g := dvd_gcd (hR_eq.symm ▸ hXk1_Q) hXk1_S
                have := Polynomial.natDegree_le_of_dvd hXk1_g hgne
                rw [Polynomial.natDegree_X_pow] at this
                omega
              have hT₁c0 : T₁.coeff 0 = 1 := by
                have hc : T₁.coeff 0 ≠ 0 := fun h0 =>
                  hXT₁ (Polynomial.X_dvd_iff.mpr h0)
                rcases zmod2_eq_zero_or_one (T₁.coeff 0) with h | h
                · exact absurd h hc
                · exact h
              -- `X^(ℓ - k) * P + A * T₁^2 = T₂^2`!
              have heq_sq : Polynomial.X ^ (ℓ - k) * P + A * T₁ ^ 2 = T₂ ^ 2 := by
                apply mul_left_cancel₀ (pow_ne_zero k hXne)
                rw [← hg_eq_Xk, ← hT₂, ← hSg, hS_eq, mul_add, hg_eq_Xk, ← mul_assoc, ← pow_add,
                  Nat.add_sub_cancel' hk_le, ← hg_eq_Xk,
                  show g * (A * T₁ ^ 2) = A * (g * T₁ ^ 2) by ring, ← hT₁, ← hRg, hR_eq]
              have hc1 := congrArg (fun R : Polynomial (ZMod 2) => R.coeff 1) heq_sq
              have hsq_c1 : ∀ U : Polynomial (ZMod 2), (U ^ 2).coeff 1 = 0 := fun U => by
                rw [pow_two, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
                  Finset.Nat.antidiagonal_zero, Finset.sum_singleton, mul_comm (U.coeff 1)]
                exact CharTwo.add_self_eq_zero _
              have hsq_c0 : (T₁ ^ 2).coeff 0 = 1 := by
                rw [pow_two, Polynomial.mul_coeff_zero, hT₁c0, mul_one]
              rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', ite_eq_right
                (by omega), zero_add,
                Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
                Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hA₀, hA₁, hsq_c1 T₁, hsq_c0,
                hsq_c1 T₂, mul_zero, zero_add, mul_one] at hc1
              exact one_ne_zero hc1
            -- Also `X ∣ Q` since `1 ≤ ℓ - 1 ≤ k = deg g` and `g ∣ Q`!
            have hXQ : Polynomial.X ∣ Q :=
              (dvd_pow_self Polynomial.X
                (by omega : k ≠ 0)).trans (hg_eq_Xk ▸ hR_eq ▸ gcd_dvd_left R S)
            refine ⟨?_, fun hnot => absurd hXQ hnot⟩
            -- Now prove `-(b_{n+1}).order ≤ ℓ` by strong induction on `m < n`!
            by_contra hgt_ℓ
            have hT₂ne : T₂ ≠ 0 := by
              intro h0
              rw [h0, zero_pow two_ne_zero] at hT₂
              rw [hT₂, mul_zero] at hSg
              -- `S = 0` contradicts `hclose`!
              have hAC : polyToLaurentInv A / polyToLaurentInv C =
                  polyToLaurentInv P / polyToLaurentInv Q := by
                apply (div_eq_div_iff (polyToLaurentInv_ne_zero C hXℓne) hQe).mpr
                have h1 := congrArg polyToLaurentInv (hS_eq ▸ hSg)
                simp only [polyToLaurentInv_add, polyToLaurentInv_mul, polyToLaurentInv_zero] at h1
                rw [← add_zero (polyToLaurentInv A * polyToLaurentInv Q), ← h1,
                  show polyToLaurentInv A * polyToLaurentInv Q +
                    (polyToLaurentInv C * polyToLaurentInv P +
                      polyToLaurentInv A * polyToLaurentInv Q) =
                    polyToLaurentInv C * polyToLaurentInv P +
                      (polyToLaurentInv A * polyToLaurentInv Q +
                        polyToLaurentInv A * polyToLaurentInv Q) by ring,
                  charTwo_add_self, add_zero]
                ring
              rw [hAC] at hclose
              exact lt_irrefl _ hclose
            have hSne : S ≠ 0 := by rw [hSg, hT₂]; exact mul_ne_zero hgne (pow_ne_zero 2 hT₂ne)
            -- `IsCoprime T₁ T₂`.
            have hcopT : IsCoprime T₁ T₂ := by
              have hcopRS : IsCoprime (R / g) (S / g) := by
                obtain ⟨u, v, huv⟩ : ∃ u v : Polynomial (ZMod 2), R * u + S * v = g := by
                  have hass : Associated (EuclideanDomain.gcd R S) g :=
                    associated_of_dvd_dvd
                      (dvd_gcd (EuclideanDomain.gcd_dvd_left R S)
                        (EuclideanDomain.gcd_dvd_right R S))
                      (EuclideanDomain.dvd_gcd (gcd_dvd_left R S) (gcd_dvd_right R S))
                  obtain ⟨w, hw⟩ := hass
                  refine ⟨EuclideanDomain.gcdA R S * (w : Polynomial (ZMod 2)),
                    EuclideanDomain.gcdB R S * (w : Polynomial (ZMod 2)), ?_⟩
                  calc
                    R * (EuclideanDomain.gcdA R S * w) + S * (EuclideanDomain.gcdB R S * w)
                      = (R * EuclideanDomain.gcdA R S + S * EuclideanDomain.gcdB R S) * w := by ring
                    _ = EuclideanDomain.gcd R S * w := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
                    _ = g := hw
                refine ⟨u, v, ?_⟩
                apply mul_left_cancel₀ hgne
                calc
                  g * (u * (R / g) + v * (S / g)) = (g * (R / g)) * u + (g * (S / g)) * v := by ring
                  _ = R * u + S * v := by rw [← hRg, ← hSg]
                  _ = g * 1 := by rw [huv, mul_one]
              rw [hT₁, hT₂] at hcopRS
              rw [pow_two, pow_two] at hcopRS; exact hcopRS.of_mul_left_left.of_mul_right_left
            -- Compute `2 * (T₂ * α - T₁).order` via `laurentMobius_order_identities.1`.
            have hmob := (laurentMobius_order_identities A B C D hΔ hXℓne α hαirr hfix n P Q hPQ
              hQ hconv).1 hclose
            have hTord : 2 * (polyToLaurentInv T₂ * α - polyToLaurentInv T₁).order =
                2 * (T₂.natDegree : ℤ) + 2 * (k : ℤ) - (ℓ : ℤ) -
                  (laurentPartialQuotient α (n + 1)).order := by
              have hmul : polyToLaurentInv S * α ^ 2 - polyToLaurentInv R =
                  polyToLaurentInv g * (polyToLaurentInv T₂ * α - polyToLaurentInv T₁) ^ 2 := by
                rw [charTwo_sub_eq_add, charTwo_sub_eq_add,
                  show (polyToLaurentInv T₂ * α + polyToLaurentInv T₁) ^ 2 =
                    (polyToLaurentInv T₂ * α + polyToLaurentInv T₁) ^ (2 ^ 1) by simp,
                  laurent_add_pow_two_pow, pow_one, mul_pow, hRg, hSg, hT₁, hT₂,
                  polyToLaurentInv_mul, polyToLaurentInv_mul, polyToLaurentInv_pow,
                  polyToLaurentInv_pow]
                ring
              have hne_sub : polyToLaurentInv T₂ * α - polyToLaurentInv T₁ ≠ 0 :=
                sub_ne_zero.mpr (hαirr T₁ T₂ hT₂ne)
              simp only [ZMod.card 2, hΔdeg] at hmob
              change (polyToLaurentInv S * α ^ 2 - polyToLaurentInv R).order =
                (S.natDegree : ℤ) - (ℓ : ℤ) - (laurentPartialQuotient α (n + 1)).order at hmob
              rw [hmul, HahnSeries.order_mul (polyToLaurentInv_ne_zero g hgne)
                (pow_ne_zero 2 hne_sub), order_polyToLaurentInv, order_pow hne_sub]
                at hmob
              have hSdeg : S.natDegree = k + 2 * T₂.natDegree := by
                rw [hSg, hT₂, Polynomial.natDegree_mul hgne (pow_ne_zero 2 hT₂ne),
                  Polynomial.natDegree_pow]
              push_cast at hmob
              omega
            -- Compute `S.natDegree = Q.natDegree - 2 * ℓ`, hence `T₂.natDegree < Q.natDegree`!
            have hT₂_lt_Q : T₂.natDegree < Q.natDegree := by
              have hS_div : polyToLaurentInv S = polyToLaurentInv C * polyToLaurentInv Q *
                  (polyToLaurentInv P / polyToLaurentInv Q -
                    polyToLaurentInv A / polyToLaurentInv C) := by
                rw [hS_eq, charTwo_sub_eq_add, polyToLaurentInv_add, polyToLaurentInv_mul,
                  polyToLaurentInv_mul]
                field_simp [polyToLaurentInv_ne_zero C hXℓne, hQe]
                simp only [C]; ring
              have hsub_ne : α - polyToLaurentInv P / polyToLaurentInv Q ≠ 0 := by
                intro h0
                apply hαirr P Q hQ
                have := congrArg (polyToLaurentInv Q * ·) h0
                rw [mul_sub, mul_div_cancel₀ _ hQe, mul_zero] at this
                exact sub_eq_zero.mp this
              have hAC_ne : α - polyToLaurentInv A / polyToLaurentInv C ≠ 0 := by
                rw [show C = Polynomial.X ^ ℓ from rfl, hα_sub_AC]
                exact inv_ne_zero (mul_ne_zero hXℓe (pow_ne_zero 2 hαne))
              have hdiff_ord' : (polyToLaurentInv P / polyToLaurentInv Q -
                  polyToLaurentInv A / polyToLaurentInv C).order = 3 * (ℓ : ℤ) := by
                have h1 : polyToLaurentInv P / polyToLaurentInv Q -
                    polyToLaurentInv A / polyToLaurentInv C =
                    (α - polyToLaurentInv A / polyToLaurentInv C) -
                      (α - polyToLaurentInv P / polyToLaurentInv Q) := by ring
                rw [h1]
                have := order_sub_eq_left hAC_ne hsub_ne hclose
                rw [show C = Polynomial.X ^ ℓ from rfl, hα_sub_AC_ord] at this
                exact this
              have hdiff_ne' : polyToLaurentInv P / polyToLaurentInv Q -
                  polyToLaurentInv A / polyToLaurentInv C ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hS_div
                exact polyToLaurentInv_ne_zero S hSne hS_div
              have hSord := congrArg (·.order) hS_div
              rw [order_polyToLaurentInv,
                HahnSeries.order_mul (mul_ne_zero (polyToLaurentInv_ne_zero C hXℓne) hQe) hdiff_ne',
                HahnSeries.order_mul (polyToLaurentInv_ne_zero C hXℓne) hQe,
                order_polyToLaurentInv, order_polyToLaurentInv,
                show C.natDegree = ℓ by simp [C], hdiff_ord'] at hSord
              have hSdeg : S.natDegree = k + 2 * T₂.natDegree := by
                rw [hSg, hT₂, Polynomial.natDegree_mul hgne (pow_ne_zero 2 hT₂ne),
                  Polynomial.natDegree_pow]
              omega
            set sZ : ℤ := (polyToLaurentInv T₂ * α - polyToLaurentInv T₁).order - (T₂.natDegree : ℤ)
            have hsZ_pos : 1 ≤ sZ := by dsimp only [sZ]; omega
            let s : ℕ := sZ.toNat
            have hs_eq : (s : ℤ) = sZ := Int.toNat_of_nonneg (by omega)
            obtain ⟨m, c, hc, hPm, hQm, hbm⟩ :=
              (laurent_eq_convergent_of_order α hαirr T₁ T₂ hcopT hT₂ne).1 s (by omega)
                (by dsimp only [sZ] at hs_eq; omega)
            have hconv_m : polyToLaurentInv T₁ * laurentConvDen α (m + 1) =
                polyToLaurentInv T₂ * laurentConvNum α (m + 1) := by rw [hPm, hQm]; ring
            have hm_lt_n : m < n := by
              have hQm_ord : (laurentConvDen α (m + 1)).order = -(T₂.natDegree : ℤ) := by
                have h1 := congrArg (·.order) hQm
                rw [order_polyToLaurentInv,
                  HahnSeries.order_mul (by simp [HahnSeries.C_apply, hc])
                    (LaurentConvergent.denominator_step α hαirr m).1,
                  HahnSeries.C_apply, HahnSeries.order_single hc, zero_add] at h1
                exact h1.symm
              have hmono : StrictAnti fun j : ℕ => (laurentConvDen α (j + 1)).order :=
                strictAnti_nat_of_succ_lt fun j =>
                  (LaurentConvergent.denominator_step α hαirr j).2.2.1
              by_contra hge
              have : (laurentConvDen α (m + 1)).order ≤ (laurentConvDen α (n + 1)).order :=
                hmono.antitone (Nat.le_of_not_lt hge)
              omega
            rcases (by omega : k = ℓ ∨ k = ℓ - 1) with hkℓ | hkℓ1
            · -- `k = ℓ`: `-(b_{n+1}).order = 2 * s - ℓ ≤ 2 * ℓ - ℓ = ℓ`!
              have hbm_le := (ih m hm_lt_n).1
              omega
            · -- `k = ℓ - 1`: `X ∤ T₁` and `X * P + A * T₁^2 = T₂^2`, so `T₂.coeff 0 = 1`, hence `X
              -- ∤ T₂`!
              have hXT₁ : ¬ Polynomial.X ∣ T₁ := by
                intro hXT₁
                have hXℓ_Q : Polynomial.X ^ ℓ ∣ Q := by
                  rw [← hR_eq, hRg, hT₁, hg_eq_Xk, show ℓ = k + 1 by omega, pow_succ]
                  exact mul_dvd_mul_left (Polynomial.X ^ k) (hXT₁.trans
                    (dvd_pow_self T₁ two_ne_zero))
                have hXℓ_S : Polynomial.X ^ ℓ ∣ S := by
                  rw [hS_eq]
                  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hXℓ_Q A)
                have hXℓ_g : Polynomial.X ^ ℓ ∣ g := dvd_gcd (hR_eq.symm ▸ hXℓ_Q) hXℓ_S
                have := Polynomial.natDegree_le_of_dvd hXℓ_g hgne
                rw [Polynomial.natDegree_X_pow] at this
                omega
              have hT₁c0 : T₁.coeff 0 = 1 := by
                have hc0 : T₁.coeff 0 ≠ 0 := fun h0 => hXT₁ (Polynomial.X_dvd_iff.mpr h0)
                rcases zmod2_eq_zero_or_one (T₁.coeff 0) with h | h
                · exact absurd h hc0
                · exact h
              have heq_sq : Polynomial.X * P + A * T₁ ^ 2 = T₂ ^ 2 := by
                apply mul_left_cancel₀ (pow_ne_zero k hXne)
                rw [← hg_eq_Xk, ← hT₂, ← hSg, hS_eq, mul_add, hg_eq_Xk, ← mul_assoc, ← pow_succ,
                  show k + 1 = ℓ by omega, ← hg_eq_Xk,
                  show g * (A * T₁ ^ 2) = A * (g * T₁ ^ 2) by ring, ← hT₁, ← hRg, hR_eq]
              have hc0 := congrArg (fun R : Polynomial (ZMod 2) => R.coeff 0) heq_sq
              rw [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, zero_add,
                Polynomial.mul_coeff_zero, hA₀, one_mul, pow_two, Polynomial.mul_coeff_zero, hT₁c0,
                mul_one, pow_two, Polynomial.mul_coeff_zero] at hc0
              have hXT₂ : ¬ Polynomial.X ∣ T₂ := by
                intro hXT₂
                rw [Polynomial.X_dvd_iff.mp hXT₂, mul_zero] at hc0
                exact one_ne_zero hc0
              have hbm_le := (ih m hm_lt_n).2 T₁ T₂ hcopT hT₂ne hconv_m hXT₂
              omega
      obtain ⟨P₀, Q₀, hPQ₀, hQ₀, hconv₀, _⟩ := coprime_convergent α hαirr n
      exact ⟨(hboth P₀ Q₀ hPQ₀ hQ₀ hconv₀).1, fun P Q hPQ hQ hconv hXQ =>
        (hboth P Q hPQ hQ hconv).2 hXQ⟩
  refine ⟨(ℓ : ℤ), fun n m hm => ?_⟩
  cases n with
  | zero =>
    rw [(laurentPartialQuotient_zero _).1, laurentPolyPart_coeff]
    split_ifs with hm0
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hαord]; omega)
    · rfl
  | succ n =>
    have hb := (hmain n).1
    by_cases h0 : laurentPartialQuotient α (n + 1) = 0
    · simp [h0]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

end LaurentContinuedFraction

end

end MetaMathlibExt


