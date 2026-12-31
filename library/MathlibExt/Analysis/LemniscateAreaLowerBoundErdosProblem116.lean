/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import MathlibExt.Analysis.Complex.LemniscateComponentZero
import MathlibExt.Analysis.Normed.Algebra.ExponentialLimit

/-!
# Polynomial lower bound for the area of lemniscates (Erdős Problem 116)

Let `p(w) = ∏ (w - zᵢ)` have degree `n ≥ 1` and all its zeros in the closed unit disc. This module
proves `lemniscateAreaPolynomialLowerBound_holds`: the area of `{w : |p(w)| < 1}` is at least
`c n^{-C}` with absolute constants `c > 0` and `C`. The proof gives `C = 10`, which is weaker than
the exponent `4` that follows from Pommerenke's work, but it is elementary:

1. By the pigeonhole principle some `β` on the unit circle has distance at least `1 / (2n)` from
   every `zᵢ ^ n`. The product of `|p|` over the `n`-th roots of `β` is `∏ |zᵢ ^ n - β| ≤ 2 ^ n`, so
   `|p(ζ)| < 3` for some `ζ` with `ζ ^ n = β`, and `|ζ - zᵢ| ≥ 1 / (2n²)` for every `i`.
2. The component of `{|p| < 3}` containing `ζ` contains a zero `zᵢ`. Being connected, it meets every
   circle about `zᵢ` of radius at most `1 / (2n²)`.
3. Lagrange interpolation of `p` at points of that component at distance `j² / (2n⁴)` from `zᵢ`, for
   `j = 0, …, n`, gives `|p(w)| ≤ 36 n⁵ |w - zᵢ|` near `zᵢ`. So `|p| < 1` on the disc of radius
   `1 / (36 n⁵)` about `zᵢ`.

## Source

T. F. Bloom, Erdős Problems, Problem #116, https://www.erdosproblems.com/116. Area is Lebesgue
measure on `ℂ`, and `> n^{-O(1)}` is read as `≥ c n^{-C}` for all `n ≥ 1` with constants `c > 0` and
`C`.
-/

@[expose] public section

namespace MathlibExt.Analysis.LemniscateAreaLowerBoundErdosProblem116Wanted

open MeasureTheory

/-- Erdős Problem 116, main question: there are `c > 0` and `C` such that for every `n ≥ 1` and
all `z₁, …, zₙ` in the closed unit disc, `{w : |∏ (w - zᵢ)| < 1}` has area at least `c n^{-C}`. -/
def lemniscateAreaPolynomialLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ ≤ 1) →
    ENNReal.ofReal (c / (n : ℝ) ^ C) ≤ volume {w : ℂ | ‖∏ i, (w - z i)‖ < 1}

section Helpers

open Polynomial
open scoped Nat

/-! ### A point of the unit circle where the polynomial is small, far from the zeros -/

private lemma exists_unit_far {n : ℕ} (hn : 0 < n) (w : Fin n → ℂ) :
    ∃ β : ℂ, ‖β‖ = 1 ∧ ∀ i, 1 / (2 * (n : ℝ)) ≤ ‖β - w i‖ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let b : Fin (n + 1) → ℂ := fun k =>
    ⟨((k : ℕ) : ℝ) / n, √(1 - (((k : ℕ) : ℝ) / n) ^ 2)⟩
  have hb : ∀ k, ‖b k‖ = 1 := by
    intro k
    have hk : ((k : ℕ) : ℝ) / n ≤ 1 := by
      rw [div_le_one hn']
      exact_mod_cast Nat.lt_succ_iff.mp k.2
    have hk0 : 0 ≤ ((k : ℕ) : ℝ) / n := by positivity
    have h1 : 0 ≤ 1 - (((k : ℕ) : ℝ) / n) ^ 2 := by nlinarith
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk,
      Real.mul_self_sqrt h1]
    ring
  by_contra! h
  choose j hj using fun k => h (b k) (hb k)
  obtain ⟨k, l, hkl, hjkl⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by simp)
  have h1 := hj k
  have h2 := hj l
  rw [← hjkl] at h2
  have h3 : ‖b k - b l‖ < 1 / n := by
    calc ‖b k - b l‖ = ‖(b k - w (j k)) - (b l - w (j k))‖ := by congr 1; ring
      _ ≤ ‖b k - w (j k)‖ + ‖b l - w (j k)‖ := norm_sub_le _ _
      _ < 1 / (2 * n) + 1 / (2 * n) := add_lt_add h1 h2
      _ = 1 / n := by field_simp; norm_num
  have h4 : |(((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) / n| ≤ ‖b k - b l‖ := by
    have h := Complex.abs_re_le_norm (b k - b l)
    have h5 : (b k - b l).re = (((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)) / n := by simp [b, sub_div]
    rwa [h5] at h
  have h6 : (1 : ℝ) ≤ |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)| := by
    have h : (1 : ℤ) ≤ |((k : ℕ) : ℤ) - ((l : ℕ) : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr fun h => hkl (Fin.ext (by exact_mod_cast h)))
    exact_mod_cast h
  rw [abs_div, abs_of_pos hn'] at h4
  have h7 : 1 / (n : ℝ) ≤ |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)| / n := by gcongr
  linarith

private lemma prod_norm_prod_comm {n : ℕ} (z : Fin n → ℂ) (R : Multiset ℂ) :
    (R.map fun ζ => ‖∏ i, (ζ - z i)‖).prod = ∏ i, ‖(R.map fun ζ => z i - ζ).prod‖ := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_sub_rev]

private lemma three_pow_card_le_prod (f : ℂ → ℝ) (R : Multiset ℂ) (h : ∀ a ∈ R, 3 ≤ f a) :
    3 ^ Multiset.card R ≤ (R.map f).prod := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    have ha := h a (Multiset.mem_cons_self a R)
    exact mul_le_mul ha (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)) (by positivity)
      (by linarith)

private lemma exists_norm_prod_lt_three {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ ζ : ℂ, ‖∏ i, (ζ - z i)‖ < 3 ∧ ∀ i, 1 / (2 * (n : ℝ) ^ 2) ≤ ‖ζ - z i‖ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨β, hβ, hβz⟩ := exists_unit_far hn fun i => z i ^ n
  have hmon : (X ^ n - C β : ℂ[X]).Monic := monic_X_pow_sub_C β hn.ne'
  have hsp : (X ^ n - C β : ℂ[X]).Splits := IsAlgClosed.splits _
  have hcard : Multiset.card (X ^ n - C β : ℂ[X]).roots = n := by
    rw [← hsp.natDegree_eq_card_roots, natDegree_X_pow_sub_C]
  have hroot : ∀ ζ ∈ (X ^ n - C β : ℂ[X]).roots, ζ ^ n = β := by
    intro ζ h
    have h' := isRoot_of_mem_roots h
    simpa [IsRoot, sub_eq_zero] using h'
  have hprod : ((X ^ n - C β : ℂ[X]).roots.map fun ζ => ‖∏ i, (ζ - z i)‖).prod ≤ 2 ^ n := by
    rw [prod_norm_prod_comm]
    calc ∏ i, ‖((X ^ n - C β : ℂ[X]).roots.map fun ζ => z i - ζ).prod‖
        ≤ ∏ _i : Fin n, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
          rw [← hsp.eval_eq_prod_roots_of_monic hmon (z i)]
          simp only [eval_sub, eval_pow, eval_X, eval_C]
          have h1 : ‖z i ^ n‖ ≤ 1 := by
            rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg _) (hz i)
          linarith [norm_sub_le (z i ^ n) β]
      _ = 2 ^ n := by simp
  have hex : ∃ ζ ∈ (X ^ n - C β : ℂ[X]).roots, ‖∏ i, (ζ - z i)‖ < 3 := by
    by_contra! h
    have h1 := (three_pow_card_le_prod _ _ h).trans hprod
    rw [hcard] at h1
    exact absurd h1 (not_le.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) hn.ne'))
  obtain ⟨ζ, hζR, hζ⟩ := hex
  refine ⟨ζ, hζ, fun i => ?_⟩
  have hζn := hroot ζ hζR
  have hζ1 : ‖ζ‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp ?_
    rw [← norm_pow, hζn, hβ]
  have h1 := NormedSpace.norm_pow_sub_pow_le ζ (z i) n
  rw [hζn, hζ1, max_eq_left (hz i), one_pow, mul_one] at h1
  have h2 := (hβz i).trans h1
  calc 1 / (2 * (n : ℝ) ^ 2) = 1 / (2 * (n : ℝ)) / n := by field_simp
    _ ≤ ‖ζ - z i‖ := by rwa [div_le_iff₀' hn']

/-! ### Small values on every small circle about some zero -/

private lemma exists_zero_circles {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ i₀, ∀ t : ℝ, 0 ≤ t → t ≤ 1 / (2 * (n : ℝ) ^ 2) →
      ∃ x : ℂ, ‖x - z i₀‖ = t ∧ ‖∏ i, (x - z i)‖ ≤ 3 := by
  obtain ⟨ζ, hζ, hζz⟩ := exists_norm_prod_lt_three hn z hz
  have hPe : ∀ w, (∏ i, (X - C (z i)) : ℂ[X]).eval w = ∏ i, (w - z i) := by
    intro w
    simp [eval_prod]
  have hdeg : 0 < (∏ i, (X - C (z i)) : ℂ[X]).natDegree := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
    exact hn
  have hζS : ζ ∈ {w : ℂ | ‖(∏ i, (X - C (z i)) : ℂ[X]).eval w‖ < 3} := by
    rw [Set.mem_ofPred_eq, hPe]
    exact hζ
  obtain ⟨z₀, hz₀, hz₀'⟩ := exists_eval_eq_zero_of_mem_componentsIn hdeg ⟨ζ, hζS, rfl⟩
  rw [hPe, Finset.prod_eq_zero_iff] at hz₀'
  obtain ⟨i, -, hi⟩ := hz₀'
  rw [sub_eq_zero.mp hi] at hz₀
  refine ⟨i, fun t ht0 ht => ?_⟩
  have hcont : Continuous fun x : ℂ => ‖x - z i‖ := by fun_prop
  obtain ⟨x, hx, hxt⟩ := isPreconnected_connectedComponentIn.intermediate_value hz₀
    (mem_connectedComponentIn hζS) hcont.continuousOn
    (show t ∈ Set.Icc ‖z i - z i‖ ‖ζ - z i‖ from ⟨by simpa using ht0, ht.trans (hζz i)⟩)
  refine ⟨x, hxt, ?_⟩
  have h := connectedComponentIn_subset _ _ hx
  rw [Set.mem_ofPred_eq, hPe] at h
  exact h.le

/-! ### The interpolation weights for quadratically spaced nodes -/

private lemma factorial_sq_le (k : ℕ) : ∀ m : ℕ, (m + k)! ^ 2 ≤ m ! * (m + 2 * k)! := by
  induction k with
  | zero => intro m; simp [sq]
  | succ k ih =>
    intro m
    have h := ih (m + 1)
    have e1 : m + (k + 1) = m + 1 + k := by ring
    have e2 : m + 2 * (k + 1) = (m + 1 + 2 * k) + 1 := by ring
    rw [e1, e2, Nat.factorial_succ (m + 1 + 2 * k)]
    calc (m + 1 + k)! ^ 2 ≤ (m + 1)! * (m + 1 + 2 * k)! := h
      _ = m ! * ((m + 1) * (m + 1 + 2 * k)!) := by rw [Nat.factorial_succ]; ring
      _ ≤ m ! * ((m + 1 + 2 * k + 1) * (m + 1 + 2 * k)!) := by gcongr; omega

private lemma node_prod_base (a : ℕ) :
    (∏ j ∈ Finset.range a, (if j = a then (1 : ℝ) else
      ((j : ℝ) + 1) ^ 2 / |((a : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2|)) =
      (a ! : ℝ) * a ! / (a ! * ((a + 1 + 1).ascFactorial a : ℕ)) := by
  have h1 : ∀ j ∈ Finset.range a, (if j = a then (1 : ℝ) else
      ((j : ℝ) + 1) ^ 2 / |((a : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2|) =
      (((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) /
        (((a - j : ℕ) : ℝ) * ((a + 1 + 1 + j : ℕ) : ℝ)) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h : (0 : ℝ) < (a : ℝ) - j := by
      rw [sub_pos]
      exact_mod_cast hj'
    have h2 : ((a : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2 =
        ((a : ℝ) - j) * ((a + 1 + 1 + j : ℕ) : ℝ) := by
      push_cast
      ring
    rw [ite_eq_right hj'.ne, Nat.cast_sub hj'.le, h2, abs_of_pos (mul_pos h (by positivity))]
    push_cast
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, ← Nat.cast_prod, ← Nat.cast_prod, ← Nat.cast_prod,
    Finset.prod_range_add_one_eq_factorial, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_self, ← Nat.ascFactorial_eq_prod_range]

private lemma node_prod_eq (a b : ℕ) :
    (∏ j ∈ Finset.range (a + 1 + b), (if j = a then (1 : ℝ) else
      ((j : ℝ) + 1) ^ 2 / |((a : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2|)) *
      ((b ! : ℝ) * ((a + 1 + b + (a + 1))! : ℕ)) = 2 * ((a + 1 + b)! : ℝ) ^ 2 := by
  induction b with
  | zero =>
    rw [add_zero, Finset.prod_range_succ, ite_eq_left rfl, mul_one, node_prod_base]
    have h2 : ((a + 1)! : ℝ) * ((a + 1 + 1).ascFactorial a : ℕ) = ((a + 1 + a)! : ℕ) := by
      exact_mod_cast Nat.factorial_mul_ascFactorial (a + 1) a
    have h3 : ((a + 1 + (a + 1))! : ℝ) = ((a : ℝ) + 1 + a + 1) * ((a + 1 + a)! : ℕ) := by
      exact_mod_cast Nat.factorial_succ (a + 1 + a)
    have h4 : ((a + 1)! : ℝ) = ((a : ℝ) + 1) * a ! := by
      exact_mod_cast Nat.factorial_succ a
    have hA : (((a + 1 + 1).ascFactorial a : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ascFactorial_pos (a + 1) a).ne'
    have hB : (a ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
    rw [h3, ← h2, h4, Nat.factorial_zero, Nat.cast_one]
    generalize (((a + 1 + 1).ascFactorial a : ℕ) : ℝ) = A at hA
    field_simp
    ring
  | succ b ih =>
    have key : ∀ Q s u v B D : ℝ, u ≠ 0 → v ≠ 0 →
        Q * (s ^ 2 / (u * v)) * ((u * B) * (v * D)) = s ^ 2 * (Q * (B * D)) := by
      intro Q s u v B D hu hv
      field_simp
    have h1 : |((a : ℝ) + 1) ^ 2 - (((a + 1 + b : ℕ) : ℝ) + 1) ^ 2| =
        ((b + 1 : ℕ) : ℝ) * ((a + 1 + b + (a + 1) + 1 : ℕ) : ℝ) := by
      have h : ((a : ℝ) + 1) ^ 2 - (((a + 1 + b : ℕ) : ℝ) + 1) ^ 2 =
          -(((b + 1 : ℕ) : ℝ) * ((a + 1 + b + (a + 1) + 1 : ℕ) : ℝ)) := by
        push_cast
        ring
      rw [h, abs_neg, abs_of_nonneg (by positivity)]
    have h2 : a + 1 + (b + 1) + (a + 1) = a + 1 + b + (a + 1) + 1 := by ring
    rw [h2, ← add_assoc (a + 1) b 1, Finset.prod_range_succ, ite_eq_right (by omega), h1,
      Nat.factorial_succ b, Nat.factorial_succ (a + 1 + b + (a + 1)),
      Nat.factorial_succ (a + 1 + b), Nat.cast_mul (b + 1), Nat.cast_mul (a + 1 + b + (a + 1) + 1),
      Nat.cast_mul (a + 1 + b + 1),
      key _ _ _ _ _ _ (by exact_mod_cast Nat.succ_ne_zero b)
        (by exact_mod_cast Nat.succ_ne_zero (a + 1 + b + (a + 1))),
      ih]
    push_cast
    ring

private lemma node_prod_le {n a : ℕ} (han : a < n) :
    ∏ j ∈ Finset.range n, (if j = a then (1 : ℝ) else
      ((j : ℝ) + 1) ^ 2 / |((a : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2|) ≤ 2 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt han)
  have h := node_prod_eq a b
  have h1 : (((a + 1 + b)! : ℕ) : ℝ) ^ 2 ≤ (b ! : ℝ) * ((a + 1 + b + (a + 1))! : ℕ) := by
    have h2 := factorial_sq_le (a + 1) b
    rw [show b + (a + 1) = a + 1 + b by ring,
      show b + 2 * (a + 1) = a + 1 + b + (a + 1) by ring] at h2
    exact_mod_cast h2
  have hpos : (0 : ℝ) < (b ! : ℝ) * ((a + 1 + b + (a + 1))! : ℕ) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  exact h.trans_le (mul_le_mul_of_nonneg_left h1 zero_le_two)

private lemma prod_erase_succ (F : ℕ → ℝ) {n a : ℕ} (han : a < n) :
    ∏ j ∈ (Finset.range (n + 1)).erase (a + 1), F j =
      (∏ j ∈ Finset.range n, if j = a then 1 else F (j + 1)) * F 0 := by
  have h1 : ∏ j ∈ (Finset.range (n + 1)).erase (a + 1), F j =
      ∏ j ∈ Finset.range (n + 1), if j = a + 1 then 1 else F j := by
    rw [← Finset.mul_prod_erase (Finset.range (n + 1)) (fun j => if j = a + 1 then 1 else F j)
      (Finset.mem_range.mpr (by omega : a + 1 < n + 1)), ite_eq_left rfl, one_mul]
    exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.ne_of_mem_erase hj)).symm
  rw [h1, Finset.prod_range_succ', ite_eq_right (by omega)]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by simp

/-! ### Interpolation near the zero -/

private lemma factor_bound {n a j : ℕ} (han : a < n) (hj : j < n) (hja : j ≠ a) {x : ℕ → ℂ}
    {c w : ℂ} {d : ℝ} (hd : 0 < d) (hx : ∀ j ≤ n, ‖x j - c‖ = d * (j : ℝ) ^ 2)
    (hw : ‖w - c‖ ≤ d / n) :
    ‖(x (a + 1) - x (j + 1))⁻¹ * (w - x (j + 1))‖ ≤
      (1 + 1 / (n : ℝ)) * (((j : ℝ) + 1) ^ 2 / |((a : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2|) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le a).trans_lt han
  have hsq : ((a : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2 ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    rw [sq_eq_sq₀ (by positivity) (by positivity)] at h
    exact hja (by exact_mod_cast (add_right_cancel h).symm)
  have habs : 0 < |((a : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2| := abs_pos.mpr hsq
  have h1 := hx (a + 1) (by omega)
  have h2 := hx (j + 1) (by omega)
  have hlow : d * |((a : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2| ≤ ‖x (a + 1) - x (j + 1)‖ := by
    have h3 := abs_norm_sub_norm_le (x (a + 1) - c) (x (j + 1) - c)
    rw [h1, h2, sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos hd] at h3
    push_cast at h3
    exact h3
  have hup : ‖w - x (j + 1)‖ ≤ d * ((1 + 1 / (n : ℝ)) * ((j : ℝ) + 1) ^ 2) := by
    have h3 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [j.cast_nonneg (α := ℝ)])
    have h4 : d / n ≤ d / n * ((j : ℝ) + 1) ^ 2 := le_mul_of_one_le_right (by positivity) h3
    push_cast at h2
    calc ‖w - x (j + 1)‖ = ‖(w - c) - (x (j + 1) - c)‖ := by congr 1; ring
      _ ≤ ‖w - c‖ + ‖x (j + 1) - c‖ := norm_sub_le _ _
      _ ≤ d / n * ((j : ℝ) + 1) ^ 2 + d * ((j : ℝ) + 1) ^ 2 := by
        rw [h2]
        linarith
      _ = d * ((1 + 1 / (n : ℝ)) * ((j : ℝ) + 1) ^ 2) := by ring
  rw [norm_mul, norm_inv, inv_mul_eq_div]
  calc ‖w - x (j + 1)‖ / ‖x (a + 1) - x (j + 1)‖
      ≤ (d * ((1 + 1 / (n : ℝ)) * ((j : ℝ) + 1) ^ 2)) /
          (d * |((a : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2|) :=
        div_le_div₀ (by positivity) hup (by positivity) hlow
    _ = _ := by rw [mul_div_mul_left _ _ hd.ne', mul_div_assoc]

private lemma basis_bound {n a : ℕ} (han : a < n) {x : ℕ → ℂ} {c w : ℂ} {d : ℝ} (hd : 0 < d)
    (hx : ∀ j ≤ n, ‖x j - c‖ = d * (j : ℝ) ^ 2) (hw : ‖w - c‖ ≤ d / n) :
    ‖∏ j ∈ (Finset.range (n + 1)).erase (a + 1), ((x (a + 1) - x j)⁻¹ * (w - x j))‖ ≤
      6 * (‖w - c‖ / d) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le a).trans_lt han
  have hx0 : x 0 = c := by
    have h := hx 0 (Nat.zero_le n)
    simpa [sub_eq_zero] using h
  rw [norm_prod, prod_erase_succ (fun j => ‖(x (a + 1) - x j)⁻¹ * (w - x j)‖) han]
  have hzero : ‖(x (a + 1) - x 0)⁻¹ * (w - x 0)‖ ≤ ‖w - c‖ / d := by
    rw [hx0, norm_mul, norm_inv, hx (a + 1) (by omega), inv_mul_eq_div]
    refine div_le_div_of_nonneg_left (norm_nonneg _) hd ?_
    refine le_mul_of_one_le_right hd.le (one_le_pow₀ ?_)
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le a)
  have hrest : (∏ j ∈ Finset.range n, if j = a then (1 : ℝ) else
      ‖(x (a + 1) - x (j + 1))⁻¹ * (w - x (j + 1))‖) ≤ 6 := by
    calc (∏ j ∈ Finset.range n, if j = a then (1 : ℝ) else
          ‖(x (a + 1) - x (j + 1))⁻¹ * (w - x (j + 1))‖)
        ≤ ∏ j ∈ Finset.range n, ((1 + 1 / (n : ℝ)) * (if j = a then (1 : ℝ) else
            ((j : ℝ) + 1) ^ 2 / |((a : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2|)) := by
          refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j hj => ?_
          · split_ifs
            exacts [zero_le_one, norm_nonneg _]
          · by_cases hja : j = a
            · rw [ite_eq_left hja, ite_eq_left hja, mul_one]
              have h : (0 : ℝ) ≤ 1 / n := by positivity
              linarith
            · rw [ite_eq_right hja, ite_eq_right hja]
              exact factor_bound han (Finset.mem_range.mp hj) hja hd hx hw
      _ = (1 + 1 / (n : ℝ)) ^ n * ∏ j ∈ Finset.range n, (if j = a then (1 : ℝ) else
            ((j : ℝ) + 1) ^ 2 / |((a : ℝ) + 1) ^ 2 - ((j : ℝ) + 1) ^ 2|) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ 3 * 2 := by
          refine mul_le_mul ?_ (node_prod_le han) (Finset.prod_nonneg fun j _ => ?_) (by norm_num)
          · have h : -(n : ℝ) ≤ 1 := by linarith
            exact (Real.one_add_div_pow_le_exp h).trans Real.exp_one_lt_three.le
          · split_ifs <;> positivity
      _ = 6 := by norm_num
  exact mul_le_mul hrest hzero (norm_nonneg _) (by norm_num)

private lemma norm_prod_le_of_nodes {n : ℕ} (z : Fin n → ℂ) {x : ℕ → ℂ} {c w : ℂ} {d : ℝ}
    (hd : 0 < d) (hx : ∀ j ≤ n, ‖x j - c‖ = d * (j : ℝ) ^ 2)
    (hb : ∀ j ≤ n, ‖∏ i, (x j - z i)‖ ≤ 3) (h0 : ∏ i, (c - z i) = 0) (hw : ‖w - c‖ ≤ d / n) :
    ‖∏ i, (w - z i)‖ ≤ 18 * n * (‖w - c‖ / d) := by
  obtain ⟨P, hP⟩ : ∃ P : ℂ[X], P = ∏ i, (X - C (z i)) := ⟨_, rfl⟩
  have hPe : ∀ u, P.eval u = ∏ i, (u - z i) := by
    intro u
    simp [hP, eval_prod]
  have hx0 : x 0 = c := by
    have h := hx 0 (Nat.zero_le n)
    simpa [sub_eq_zero] using h
  have hinj : Set.InjOn x (Finset.range (n + 1) : Set ℕ) := by
    intro j hj k hk hjk
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hj))
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hk))
    have h : d * (j : ℝ) ^ 2 = d * (k : ℝ) ^ 2 := by rw [← hx j hj', ← hx k hk', hjk]
    have h' := mul_left_cancel₀ hd.ne' h
    rw [sq_eq_sq₀ (by positivity) (by positivity)] at h'
    exact_mod_cast h'
  have hdeg : P.degree < (Finset.range (n + 1)).card := by
    refine degree_le_natDegree.trans_lt ?_
    rw [hP, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin,
      Finset.card_range]
    exact_mod_cast Nat.lt_succ_self n
  have hL : P.eval w = ∑ k ∈ Finset.range (n + 1), P.eval (x k) *
      ∏ j ∈ (Finset.range (n + 1)).erase k, ((x k - x j)⁻¹ * (w - x j)) := by
    conv_lhs => rw [Lagrange.eq_interpolate hinj hdeg]
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, Lagrange.basis,
      eval_prod, Lagrange.basisDivisor, eval_sub, eval_X]
  rw [← hPe, hL, Finset.sum_range_succ', hx0, hPe c, h0, zero_mul, add_zero]
  calc _ ≤ ∑ _a ∈ Finset.range n, 3 * (6 * (‖w - c‖ / d)) := by
        refine norm_sum_le_of_le _ fun a ha => ?_
        have ha' := Finset.mem_range.mp ha
        rw [norm_mul, hPe]
        exact mul_le_mul (hb _ (by omega)) (basis_bound ha' hd hx hw) (norm_nonneg _)
          (by norm_num)
    _ = 18 * n * (‖w - c‖ / d) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

private lemma exists_ball_subset {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ c : ℂ, Metric.ball c (1 / (36 * (n : ℝ) ^ 5)) ⊆ {w : ℂ | ‖∏ i, (w - z i)‖ < 1} := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨i₀, hi₀⟩ := exists_zero_circles hn z hz
  have hnode : ∀ j : ℕ, ∃ x : ℂ, j ≤ n → ‖x - z i₀‖ = 1 / (2 * (n : ℝ) ^ 4) * (j : ℝ) ^ 2 ∧
      ‖∏ i, (x - z i)‖ ≤ 3 := by
    intro j
    by_cases hj : j ≤ n
    · have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
      obtain ⟨x, hx⟩ := hi₀ (1 / (2 * (n : ℝ) ^ 4) * (j : ℝ) ^ 2) (by positivity) (by
        calc 1 / (2 * (n : ℝ) ^ 4) * (j : ℝ) ^ 2 ≤ 1 / (2 * (n : ℝ) ^ 4) * (n : ℝ) ^ 2 := by gcongr
          _ = 1 / (2 * (n : ℝ) ^ 2) := by field_simp)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose x hx using hnode
  refine ⟨z i₀, fun w hw => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hw' : ‖w - z i₀‖ ≤ 1 / (2 * (n : ℝ) ^ 4) / n := by
    refine hw.le.trans ?_
    rw [div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
    calc 2 * (n : ℝ) ^ 4 * n = 2 * (n : ℝ) ^ 5 := by ring
      _ ≤ 36 * (n : ℝ) ^ 5 := by linarith
  have h := norm_prod_le_of_nodes z (by positivity) (fun j hj => (hx j hj).1)
    (fun j hj => (hx j hj).2) (Finset.prod_eq_zero (Finset.mem_univ i₀) (sub_self _)) hw'
  rw [Set.mem_ofPred_eq]
  refine h.trans_lt ?_
  rw [lt_div_iff₀ (by positivity)] at hw
  calc 18 * (n : ℝ) * (‖w - z i₀‖ / (1 / (2 * (n : ℝ) ^ 4))) =
        ‖w - z i₀‖ * (36 * (n : ℝ) ^ 5) := by
        rw [div_div_eq_mul_div, div_one]
        ring
    _ < 1 := hw

end Helpers

/--
Resolved true: the lower bound `≫ n^{-4}` for all `n ≥ 1` follows from a result of Pommerenke
(1961), and plby/lean-proofs has a formal proof of this statement (as formal-conjectures'
`erdos_116`); erdosproblems.com/116 lists the problem as proved. Source: T. F. Bloom, Erdős
Problems, Problem #116, https://www.erdosproblems.com/116 (status PROVED (LEAN)); resolution: C.
Pommerenke, On metric properties of complex polynomials, Michigan Math. J. 8 (1961), 97-115; M.
Krishnapur, E. Lundberg and K. Ramachandran, On the area of polynomial lemniscates, arXiv:2503.18270
(2025), area ≫ n^{-4} for all n ≥ 1 from Pommerenke's result (erdosproblems.com/116; formal proof
plby/lean-proofs src/latest/ErdosProblems/Erdos116.lean); Krishnapur-Lundberg-Ramachandran, Theorem
1: c / log n ≤ the minimal area for all large n, https://arxiv.org/abs/2503.18270.
-/
public theorem lemniscateAreaPolynomialLowerBound_holds : lemniscateAreaPolynomialLowerBound := by
  refine ⟨1 / 1296, by norm_num, 10, fun n hn z hz => ?_⟩
  obtain ⟨c, hc⟩ := exists_ball_subset hn z hz
  refine le_trans ?_ (measure_mono hc)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ENNReal) ≤ (NNReal.pi : ENNReal) := by
    have h : (1 : NNReal) ≤ NNReal.pi := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_real_pi]
      linarith [Real.two_le_pi]
    exact_mod_cast h
  have h2 : (1 / 1296 : ℝ) / (n : ℝ) ^ 10 = (1 / (36 * (n : ℝ) ^ 5)) ^ 2 := by
    field_simp
    norm_num
  rw [Complex.volume_ball, h2, ENNReal.ofReal_pow (by positivity)]
  exact le_mul_of_one_le_right' h1

end MathlibExt.Analysis.LemniscateAreaLowerBoundErdosProblem116Wanted
