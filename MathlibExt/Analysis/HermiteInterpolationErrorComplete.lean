/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Polynomial.Lagrange
public import MathlibExt.Analysis.Polynomial.InterpolationError
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section

open scoped Polynomial

namespace Lagrange

/-- **Derivative of a Lagrange basis polynomial.** For real nodes `y` and an index `k`, the value
at `t` of the polynomial derivative of the `k`-th Lagrange basis polynomial for these nodes. At
`t = y k` this is `ℓₖ'(y k)` in the Hermite-Lagrange formula. -/
noncomputable def evalBasisDeriv {m : ℕ} (y : Fin m → ℝ) (k : Fin m) (t : ℝ) : ℝ :=
  Polynomial.eval t (Polynomial.derivative (Lagrange.basis Finset.univ y k))

end Lagrange

namespace MathlibExt.Analysis.Numerical

/-- **Hermite interpolant in Lagrange form.** For nodes `y`, a function `f`, derivative values `fp`
at the nodes, and a point `t`, the value
`∑ i, f (y i) * (1 + 2 * ℓᵢ'(y i) * (y i - t)) * ℓᵢ(t)^2 + ∑ i, fp i * (t - y i) * ℓᵢ(t)^2`, where
`ℓᵢ = Lagrange.evalBasis y i`. Levy, *Introduction to Numerical Analysis* (4 January 2021), §3.9.2,
equation (3.50), gives this formula for pairwise distinct nodes with first-derivative data. -/
noncomputable def evalHermiteInterpolant {n : ℕ} (y : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (fp : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  (∑ i, f (y i) * (1 + 2 * Lagrange.evalBasisDeriv y i (y i) * (y i - t)) *
    (Lagrange.evalBasis y i t) ^ 2)
  + (∑ i, fp i * (t - y i) * (Lagrange.evalBasis y i t) ^ 2)

section Helpers

open scoped Topology ContDiff
open Set Polynomial

private theorem repeatedRolle {a b : ℝ} {m : ℕ} (F : ℕ → ℝ → ℝ)
    (hc : ∀ j ≤ m, ContinuousOn (F j) (Icc a b))
    (hd : ∀ j < m, ∀ x ∈ Ioo a b, F (j + 1) x = deriv (F j) x)
    (u : Fin (m + 1) → ℝ) (hu : StrictMono u)
    (hi : ∀ i, u i ∈ Icc a b) (hz : ∀ i, F 0 (u i) = 0)
    (hfirst : m = 0 → u 0 ∈ Ioo a b) : ∃ ξ ∈ Ioo a b, F m ξ = 0 := by
  induction m generalizing F with
  | zero => exact ⟨u 0, hfirst rfl, hz 0⟩
  | succ m ih =>
    have hR (i : Fin (m + 1)) :
        ∃ z ∈ Ioo (u i.castSucc) (u i.succ), deriv (F 0) z = 0 := by
      have hs : Icc (u i.castSucc) (u i.succ) ⊆ Icc a b :=
        Icc_subset_Icc (hi i.castSucc).1 (hi i.succ).2
      exact exists_deriv_eq_zero (hu Fin.castSucc_lt_succ)
        ((hc 0 (Nat.zero_le _)).mono hs) ((hz _).trans (hz _).symm)
    choose v hv hv0 using hR
    have hvI (i : Fin (m + 1)) : v i ∈ Ioo a b :=
      ⟨(hi i.castSucc).1.trans_lt (hv i).1, (hv i).2.trans_le (hi i.succ).2⟩
    have hmono : StrictMono v := by
      intro i j hij
      have hij' : i.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr hij
      exact (hv i).2.trans ((hu.monotone hij').trans_lt (hv j).1)
    obtain ⟨ξ, hξ, h0⟩ := ih (fun j => F (j + 1))
      (fun j hj => hc (j + 1) (Nat.succ_le_succ hj))
      (fun j hj => hd (j + 1) (Nat.succ_lt_succ hj)) v hmono
      (fun i => Ioo_subset_Icc_self (hvI i))
      (fun i => (hd 0 (Nat.zero_lt_succ _) _ (hvI i)).trans (hv0 i))
      (fun _ => hvI 0)
    exact ⟨ξ, hξ, h0⟩

private theorem iteratedDeriv_eval (p : ℝ[X]) (m : ℕ) :
    iteratedDeriv m p.eval = (Polynomial.derivative^[m] p).eval := by
  induction m generalizing p with
  | zero => simp only [iteratedDeriv_zero, Function.iterate_zero, id_eq]
  | succ m ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    rw [show deriv p.eval = p.derivative.eval from funext fun x => (p.hasDerivAt x).deriv]
    exact ih p.derivative

private theorem iteratedDeriv_eval_top (p : ℝ[X]) (k : ℕ) (hk : p.natDegree ≤ k) (x : ℝ) :
    iteratedDeriv k p.eval x = (k.factorial : ℝ) * p.coeff k := by
  rw [iteratedDeriv_eval]
  have heq : Polynomial.derivative^[k] p = C ((k.factorial : ℝ) * p.coeff k) := by
    ext m
    rw [coeff_iterate_derivative]
    cases m with
    | zero => simp [Nat.descFactorial_self, nsmul_eq_mul]
    | succ m =>
      rw [coeff_eq_zero_of_natDegree_lt (p := p) (by omega)]
      simp
  rw [heq]
  exact eval_C

private lemma sq_sub_C_dvd_of_eval_and_deriv {r : ℝ[X]} {x₀ : ℝ}
    (h0 : r.eval x₀ = 0) (h1 : r.derivative.eval x₀ = 0) :
    (X - C x₀) ^ 2 ∣ r := by
  obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  have hs0 : s.eval x₀ = 0 := by
    have hd := congrArg (fun p : ℝ[X] => p.derivative.eval x₀) hs
    simp only [h1, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
      one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
    exact hd.symm
  obtain ⟨t, ht⟩ := Polynomial.dvd_iff_isRoot.mpr hs0
  refine ⟨t, ?_⟩
  rw [hs, ht]
  ring

private lemma isCoprime_X_sub_C_sq {u v : ℝ} (huv : u ≠ v) :
    IsCoprime ((X - C u) ^ 2) ((X - C v) ^ 2) := by
  have h1 : IsCoprime (X - C u) (X - C v) := by
    refine ⟨C (v - u)⁻¹, -C (v - u)⁻¹, ?_⟩
    have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    calc C (v - u)⁻¹ * (X - C u) + -C (v - u)⁻¹ * (X - C v)
        = C (v - u)⁻¹ * C (v - u) := by rw [map_sub]; ring
      _ = C ((v - u)⁻¹ * (v - u)) := C_mul.symm
      _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
  exact h1.pow

private lemma prod_sq_dvd_of_eval_and_deriv {n : ℕ} {y : Fin (n + 1) → ℝ}
    (hy : Function.Injective y) {r : ℝ[X]}
    (h0 : ∀ i, r.eval (y i) = 0) (h1 : ∀ i, r.derivative.eval (y i) = 0) :
    (∏ i : Fin (n + 1), (X - C (y i)) ^ 2) ∣ r := by
  refine Finset.prod_dvd_of_coprime ?_ (fun i _ => sq_sub_C_dvd_of_eval_and_deriv (h0 i) (h1 i))
  intro i _ j _ hij
  exact isCoprime_X_sub_C_sq (fun h => hij (hy h))

private lemma natDegree_lagrange_basis_le {n : ℕ} (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (Lagrange.basis Finset.univ y i).natDegree ≤ n := by
  classical
  have hcard : (Finset.univ.erase i).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  rw [Lagrange.basis]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ j ∈ Finset.univ.erase i, (Lagrange.basisDivisor (y i) (y j)).natDegree
      ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Lagrange.basisDivisor]
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          (by rw [Polynomial.natDegree_X_sub_C])
    _ = (Finset.univ.erase i).card := by simp
    _ = n := hcard

private lemma natDegree_hermite_poly_le {n : ℕ} (y : Fin (n + 1) → ℝ) (f : ℝ → ℝ)
    (fp : Fin (n + 1) → ℝ) :
    ((∑ i : Fin (n + 1), C (f (y i)) *
        (1 + C (2 * Lagrange.evalBasisDeriv y i (y i)) * (C (y i) - X)) *
        (Lagrange.basis Finset.univ y i) ^ 2) +
      (∑ i : Fin (n + 1), C (fp i) * (X - C (y i)) *
        (Lagrange.basis Finset.univ y i) ^ 2)).natDegree ≤ 2 * n + 1 := by
  have hℓ2 (i : Fin (n + 1)) :
      ((Lagrange.basis Finset.univ y i) ^ 2).natDegree ≤ 2 * n := by
    calc ((Lagrange.basis Finset.univ y i) ^ 2).natDegree
        ≤ 2 * (Lagrange.basis Finset.univ y i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (natDegree_lagrange_basis_le y i)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    have hlin : (1 + C (2 * Lagrange.evalBasisDeriv y i (y i)) * (C (y i) - X)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have hmul1 : (C (f (y i)) *
        (1 + C (2 * Lagrange.evalBasisDeriv y i (y i)) * (C (y i) - X))).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans hlin
    calc (C (f (y i)) *
          (1 + C (2 * Lagrange.evalBasisDeriv y i (y i)) * (C (y i) - X)) *
          (Lagrange.basis Finset.univ y i) ^ 2).natDegree
        ≤ (C (f (y i)) *
          (1 + C (2 * Lagrange.evalBasisDeriv y i (y i)) * (C (y i) - X))).natDegree +
          ((Lagrange.basis Finset.univ y i) ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + 2 * n := Nat.add_le_add hmul1 (hℓ2 i)
      _ = 2 * n + 1 := by omega
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i _ => ?_⟩
    have hmul1 : (C (fp i) * (X - C (y i))).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_sub_C])
    calc (C (fp i) * (X - C (y i)) * (Lagrange.basis Finset.univ y i) ^ 2).natDegree
        ≤ (C (fp i) * (X - C (y i))).natDegree +
          ((Lagrange.basis Finset.univ y i) ^ 2).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + 2 * n := Nat.add_le_add hmul1 (hℓ2 i)
      _ = 2 * n + 1 := by omega

end Helpers

/-- **Error of Hermite interpolation.** Let `a < b` and let `f` have `2 * n + 2` continuous
derivatives on `[a, b]`. Given `n + 1` distinct nodes `y` in that interval, there exists a
polynomial `p` of degree at most `2 * n + 1` matching `f` in value and in first derivative at each
node, unique among such degree-bounded polynomials, whose evaluation is the Hermite-Lagrange
formula `evalHermiteInterpolant` built from `Lagrange.evalBasis`. Moreover, for every such
interpolant `q` and each `x ∈ [a, b]`, the error `f x - q.eval x` is the product of the squared
differences `(x - y i) ^ 2` times the `(2 * n + 2)`-nd derivative of `f` at some interior point,
divided by `(2 * n + 2)! `.

The derivative matching uses the polynomial derivative `p.derivative.eval` for `p'` and the
derivative within the interval `derivWithin f (Set.Icc a b)` for `f'`; at an endpoint this is the
one-sided derivative, and inside it agrees with `deriv f`. The ordinary iterated derivative in the
conclusion is appropriate because `ξ` is interior.

Source: D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics,
University of Maryland, version of 4 January 2021, Section 3.9.2, the Lagrange form (3.50), and
Theorem 3.20 with its proof, https://www.math.umd.edu/~dlevy/resources/notes.pdf. -/
theorem exists_hermite_interpolation_error_eq {n : ℕ} {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * n + 2 : ℕ) f (Set.Icc a b))
    (y : Fin (n + 1) → ℝ) (hy : Function.Injective y) (hyn : ∀ i, y i ∈ Set.Icc a b) :
    ∃ p : ℝ[X], p.natDegree ≤ 2 * n + 1 ∧
      (∀ i, p.eval (y i) = f (y i)) ∧
      (∀ i, p.derivative.eval (y i) = derivWithin f (Set.Icc a b) (y i)) ∧
      (∀ t : ℝ, p.eval t = evalHermiteInterpolant y f
        (fun i => derivWithin f (Set.Icc a b) (y i)) t) ∧
      (∀ q : ℝ[X], q.natDegree ≤ 2 * n + 1 → (∀ i, q.eval (y i) = f (y i)) →
        (∀ i, q.derivative.eval (y i) = derivWithin f (Set.Icc a b) (y i)) → q = p) ∧
      (∀ q : ℝ[X], q.natDegree ≤ 2 * n + 1 → (∀ i, q.eval (y i) = f (y i)) →
        (∀ i, q.derivative.eval (y i) = derivWithin f (Set.Icc a b) (y i)) →
        ∀ x ∈ Set.Icc a b, ∃ ξ ∈ Set.Ioo a b, f x - q.eval x =
          (iteratedDeriv (2 * n + 2) f ξ / ((2 * n + 2).factorial : ℝ)) *
            ∏ i, (x - y i) ^ 2) := by
  classical
  open Polynomial in
  open scoped Topology ContDiff in
  let fp : Fin (n + 1) → ℝ := fun i => derivWithin f (Set.Icc a b) (y i)
  let ℓ : Fin (n + 1) → ℝ[X] := fun i => Lagrange.basis Finset.univ y i
  let p : ℝ[X] :=
    (∑ i : Fin (n + 1), Polynomial.C (f (y i)) *
      (1 + Polynomial.C (2 * Lagrange.evalBasisDeriv y i (y i)) * (Polynomial.C (y i) - X)) *
      (ℓ i) ^ 2) +
    (∑ i : Fin (n + 1), Polynomial.C (fp i) * (X - Polynomial.C (y i)) * (ℓ i) ^ 2)
  have hp_deg : p.natDegree ≤ 2 * n + 1 := natDegree_hermite_poly_le y f fp
  have hp_eval : ∀ t : ℝ, p.eval t = evalHermiteInterpolant y f fp t := fun t => by
    simp only [p, ℓ, evalHermiteInterpolant, Lagrange.evalBasis, Polynomial.eval_add,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  have hℓ_self (j : Fin (n + 1)) : (ℓ j).eval (y j) = 1 :=
    Lagrange.eval_basis_self (s := Finset.univ) (v := y) (fun i _ k _ h => hy h) (Finset.mem_univ j)
  have hℓ_ne {i j : Fin (n + 1)} (hij : i ≠ j) : (ℓ i).eval (y j) = 0 :=
    Lagrange.eval_basis_of_ne (s := Finset.univ) (v := y) hij (Finset.mem_univ j)
  have hp_val : ∀ j, p.eval (y j) = f (y j) := fun j => by
    rw [hp_eval]
    unfold evalHermiteInterpolant
    have hsum1 : (∑ i : Fin (n + 1),
        f (y i) * (1 + 2 * Lagrange.evalBasisDeriv y i (y i) * (y i - y j)) *
          (Lagrange.evalBasis y i (y j)) ^ 2) = f (y j) := by
      rw [Finset.sum_eq_single j]
      · have h1 : Lagrange.evalBasis y j (y j) = 1 := hℓ_self j
        rw [h1]
        ring
      · intro i _ hij
        have h0 : Lagrange.evalBasis y i (y j) = 0 := hℓ_ne hij
        rw [h0]
        ring
      · simp
    have hsum2 : (∑ i : Fin (n + 1),
        fp i * (y j - y i) * (Lagrange.evalBasis y i (y j)) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hij : i = j
      · subst hij; ring
      · have h0 : Lagrange.evalBasis y i (y j) = 0 := hℓ_ne hij
        rw [h0]
        ring
    rw [hsum1, hsum2, add_zero]
  have hp_deriv : ∀ j, p.derivative.eval (y j) = fp j := fun j => by
    have hd : p.derivative =
        (∑ i : Fin (n + 1),
          (Polynomial.C (f (y i)) *
            (1 + Polynomial.C (2 * Lagrange.evalBasisDeriv y i (y i)) *
              (Polynomial.C (y i) - X)) * (ℓ i) ^ 2).derivative) +
        (∑ i : Fin (n + 1),
          (Polynomial.C (fp i) * (X - Polynomial.C (y i)) * (ℓ i) ^ 2).derivative) := by
      simp only [p, Polynomial.derivative_add, Polynomial.derivative_sum]
    rw [hd, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    have hsum1 : (∑ i : Fin (n + 1),
        (Polynomial.C (f (y i)) *
          (1 + Polynomial.C (2 * Lagrange.evalBasisDeriv y i (y i)) *
            (Polynomial.C (y i) - X)) * (ℓ i) ^ 2).derivative.eval (y j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_sub,
        Polynomial.derivative_C, Polynomial.derivative_one, Polynomial.derivative_X,
        Polynomial.derivative_pow, Nat.cast_ofNat, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_pow, Polynomial.eval_zero]
      by_cases hij : i = j
      · subst hij
        rw [hℓ_self i]
        change (0 * _ + f (y i) * (0 + (0 * (y i - y i) +
          2 * (ℓ i).derivative.eval (y i) * (0 - 1)))) * 1 ^ 2 +
          f (y i) * (1 + 2 * (ℓ i).derivative.eval (y i) * (y i - y i)) *
            (2 * 1 ^ (2 - 1) * (ℓ i).derivative.eval (y i)) = 0
        ring
      · rw [hℓ_ne hij]
        ring
    have hsum2 : (∑ i : Fin (n + 1),
        (Polynomial.C (fp i) * (X - Polynomial.C (y i)) * (ℓ i) ^ 2).derivative.eval (y j)) =
        fp j := by
      rw [Finset.sum_eq_single j]
      · simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_C,
          Polynomial.derivative_X, Polynomial.derivative_pow, Nat.cast_ofNat,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_zero,
          hℓ_self j]
        ring
      · intro i _ hij
        simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_C,
          Polynomial.derivative_X, Polynomial.derivative_pow, Nat.cast_ofNat,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow,
          hℓ_ne hij]
        ring
      · simp
    rw [hsum1, hsum2, zero_add]
  -- Nodal squared polynomial W2 = ∏ i, (X - C (y i)) ^ 2
  let W2 : ℝ[X] := ∏ i : Fin (n + 1), (X - Polynomial.C (y i)) ^ 2
  have hW2_eval (z : ℝ) : W2.eval z = ∏ i : Fin (n + 1), (z - y i) ^ 2 := by
    simp only [W2, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
  have hW2_monic : W2.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C (y i)).pow 2
  have hW2_deg : W2.natDegree = 2 * n + 2 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C (y i)).pow 2]
    have hterm (i : Fin (n + 1)) : ((X - Polynomial.C (y i)) ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hW2_coeff : W2.coeff (2 * n + 2) = 1 := by
    rw [← hW2_deg, Polynomial.coeff_natDegree]
    exact hW2_monic
  have hW2_root (i : Fin (n + 1)) : W2.eval (y i) = 0 := by
    rw [hW2_eval]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
  have hW2_deriv_root (i : Fin (n + 1)) : W2.derivative.eval (y i) = 0 := by
    have hdvd : (X - Polynomial.C (y i)) ^ 2 ∣ W2 :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rcases hdvd with ⟨s, hs⟩
    rw [hs, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C]
    simp
  have huniq : ∀ q : ℝ[X], q.natDegree ≤ 2 * n + 1 → (∀ i, q.eval (y i) = f (y i)) →
      (∀ i, q.derivative.eval (y i) = fp i) → q = p := by
    intro q hq_deg hq_val hq_deriv
    by_contra hne
    have hr_ne : q - p ≠ 0 := sub_ne_zero.mpr hne
    have hr_deg : (q - p).natDegree ≤ 2 * n + 1 :=
      (Polynomial.natDegree_sub_le q p).trans (max_le hq_deg hp_deg)
    have hdvd : W2 ∣ q - p := prod_sq_dvd_of_eval_and_deriv hy
      (fun i => by simp [hq_val i, hp_val i])
      (fun i => by simp [hq_deriv i, hp_deriv i])
    have hle : W2.natDegree ≤ (q - p).natDegree := Polynomial.natDegree_le_of_dvd hdvd hr_ne
    omega
  refine ⟨p, hp_deg, hp_val, hp_deriv, hp_eval, huniq, ?_⟩
  intro q hq_deg hq_val hq_deriv x hx
  let nodes := Finset.univ.image y
  by_cases hnode : x ∈ nodes
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hnode
    obtain ⟨ξ, hξ⟩ := Set.nonempty_Ioo.mpr hab
    exact ⟨ξ, hξ, by rw [hq_val, sub_self, ← hW2_eval, hW2_root, mul_zero]⟩
  have hwx : W2.eval x ≠ 0 := by
    rw [hW2_eval]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero 2 (sub_ne_zero.mpr fun hi => ?_)
    exact hnode (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩)
  let c := (f x - q.eval x) / W2.eval x
  let Q := q + Polynomial.C c * W2
  let g : ℝ → ℝ := fun z => f z - Q.eval z
  have hQc (m : ℕ∞ω) : ContDiff ℝ m Q.eval := by
    simpa only [fun t : ℝ => congrFun (Polynomial.coe_aeval_eq_eval t) Q] using
      Q.contDiff_aeval (𝕜 := ℝ) m
  have hxc : c * W2.eval x = f x - q.eval x := div_mul_cancel₀ _ hwx
  have hgx : g x = 0 := by
    simp only [g, Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hxc]
    ring
  have hgy (i : Fin (n + 1)) : g (y i) = 0 := by
    simp [g, Q, hW2_root, hq_val]
  have huD := uniqueDiffOn_Icc hab
  have hg : ContDiffOn ℝ (2 * n + 2 : ℕ) g (Set.Icc a b) :=
    hf.sub ((hQc _).contDiffOn)
  have hgy' (i : Fin (n + 1)) : derivWithin g (Set.Icc a b) (y i) = 0 := by
    have hfd : DifferentiableWithinAt ℝ f (Set.Icc a b) (y i) :=
      (hf.differentiableOn (by norm_cast)) (y i) (hyn i)
    have hQd : HasDerivWithinAt Q.eval (Q.derivative.eval (y i)) (Set.Icc a b) (y i) :=
      (Q.hasDerivAt (y i)).hasDerivWithinAt
    have hQdw : derivWithin Q.eval (Set.Icc a b) (y i) = Q.derivative.eval (y i) :=
      hQd.derivWithin (huD (y i) (hyn i))
    have hgd : derivWithin g (Set.Icc a b) (y i) =
        derivWithin f (Set.Icc a b) (y i) - derivWithin Q.eval (Set.Icc a b) (y i) :=
      derivWithin_fun_sub hfd hQd.differentiableWithinAt
    rw [hgd, hQdw]
    have hQd_eq : Q.derivative.eval (y i) = fp i := by
      simp [Q, hq_deriv i, hW2_deriv_root i]; rfl
    rw [hQd_eq]
    exact sub_self _
  -- Step 1: n + 2 zeros of g give n + 1 interior zeros v k of g' strictly between consecutive nodes
  let allNodes := insert x nodes
  have hcard_all : allNodes.card = n + 2 := by
    dsimp only [allNodes]
    rw [Finset.card_insert_of_notMem hnode, Finset.card_image_of_injective _ hy]
    simp
  let u := allNodes.orderEmbOfFin hcard_all
  have hu_mem (k : Fin (n + 2)) : u k ∈ allNodes := Finset.orderEmbOfFin_mem _ _ _
  have hu_Icc (k : Fin (n + 2)) : u k ∈ Set.Icc a b := by
    rcases Finset.mem_insert.mp (hu_mem k) with hk | hk
    · rwa [hk]
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk
      exact hj ▸ hyn j
  have hu_zero (k : Fin (n + 2)) : g (u k) = 0 := by
    rcases Finset.mem_insert.mp (hu_mem k) with hk | hk
    · rwa [hk]
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk
      exact hj ▸ hgy j
  have hRolle1 (k : Fin (n + 1)) :
      ∃ z ∈ Set.Ioo (u k.castSucc) (u k.succ), deriv g z = 0 := by
    have hs : Set.Icc (u k.castSucc) (u k.succ) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (hu_Icc k.castSucc).1 (hu_Icc k.succ).2
    exact exists_deriv_eq_zero (u.strictMono Fin.castSucc_lt_succ)
      (hg.continuousOn.mono hs) ((hu_zero _).trans (hu_zero _).symm)
  choose v hv hv0 using hRolle1
  have hv_Ioo (k : Fin (n + 1)) : v k ∈ Set.Ioo a b :=
    ⟨(hu_Icc k.castSucc).1.trans_lt (hv k).1, (hv k).2.trans_le (hu_Icc k.succ).2⟩
  have hv_strictMono : StrictMono v := by
    intro i j hij
    have hij' : i.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr hij
    exact (hv i).2.trans ((u.strictMono.monotone hij').trans_lt (hv j).1)
  have hv_not_allNodes (k : Fin (n + 1)) : v k ∉ allNodes := by
    intro hmem
    have hmem' : v k ∈ Set.range u := by
      rw [Finset.range_orderEmbOfFin]
      exact hmem
    obtain ⟨m, hm⟩ := hmem'
    have hlt1 : k.castSucc < m := u.strictMono.lt_iff_lt.mp (hm.symm ▸ (hv k).1)
    have hlt2 : m < k.succ := u.strictMono.lt_iff_lt.mp (hm.symm ▸ (hv k).2)
    have : k.val < m.val := hlt1
    have : m.val < k.val + 1 := hlt2
    omega
  -- Step 2: Combine the n + 1 nodes y i and the n + 1 Rolle points v k into 2n + 2 zeros of g'
  let vSet := Finset.univ.image v
  have hdisj : Disjoint nodes vSet := by
    rw [Finset.disjoint_left]
    intro z hz hvz
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hvz
    exact hv_not_allNodes k (Finset.mem_insert_of_mem hz)
  let zeroSet := nodes ∪ vSet
  have hcard_zero : zeroSet.card = 2 * n + 2 := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hy,
      Finset.card_image_of_injective _ hv_strictMono.injective]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  let w := zeroSet.orderEmbOfFin hcard_zero
  have hw_mem (k : Fin (2 * n + 2)) : w k ∈ zeroSet := Finset.orderEmbOfFin_mem _ _ _
  have hw_Icc (k : Fin (2 * n + 2)) : w k ∈ Set.Icc a b := by
    rcases Finset.mem_union.mp (hw_mem k) with hk | hk
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk
      exact hj ▸ hyn j
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk
      exact hj ▸ Set.Ioo_subset_Icc_self (hv_Ioo j)
  have hw_zero (k : Fin (2 * n + 2)) : derivWithin g (Set.Icc a b) (w k) = 0 := by
    rcases Finset.mem_union.mp (hw_mem k) with hk | hk
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk
      exact hj ▸ hgy' j
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk
      rw [← hj, derivWithin_of_mem_nhds (Icc_mem_nhds (hv_Ioo j).1 (hv_Ioo j).2)]
      exact hv0 j
  -- Step 3: Apply repeatedRolle 2n + 1 times to g' to obtain ξ ∈ (a, b) with g^{(2n+2)}(ξ) = 0
  obtain ⟨ξ, hξ, hzero⟩ := repeatedRolle (m := 2 * n + 1) (a := a) (b := b)
    (fun j => iteratedDerivWithin (j + 1) g (Set.Icc a b))
    (fun j hj => hg.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.succ_le_succ hj) huD)
    (fun j _ z hz => by
      rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)])
    w w.strictMono hw_Icc
    (fun k => by simpa only [zero_add, iteratedDerivWithin_one] using hw_zero k)
    (by omega)
  have hnξ : Set.Icc a b ∈ nhds ξ := Icc_mem_nhds hξ.1 hξ.2
  have hgc := (hg ξ (Set.Ioo_subset_Icc_self hξ)).contDiffAt hnξ
  have hfc := (hf ξ (Set.Ioo_subset_Icc_self hξ)).contDiffAt hnξ
  rw [iteratedDerivWithin_eq_iteratedDeriv huD hgc (Set.Ioo_subset_Icc_self hξ)] at hzero
  have hQdeg : Q.natDegree ≤ 2 * n + 2 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (hq_deg.trans (by omega))
        ((Polynomial.natDegree_C_mul_le _ _).trans_eq hW2_deg))
  have hqcoeff : q.coeff (2 * n + 2) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hQcoeff : Q.coeff (2 * n + 2) = c := by
    simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul, hqcoeff, hW2_coeff,
      mul_one, zero_add]
  have hder : iteratedDeriv (2 * n + 2) f ξ = ((2 * n + 2).factorial : ℝ) * c := by
    rw [show g = fun t => f t - Q.eval t from rfl,
      iteratedDeriv_fun_sub hfc (hQc _).contDiffAt,
      iteratedDeriv_eval_top Q _ hQdeg, hQcoeff] at hzero
    exact sub_eq_zero.mp hzero
  have hfac : ((2 * n + 2).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero _)
  refine ⟨ξ, hξ, ?_⟩
  rw [← hW2_eval, hder, mul_comm ((2 * n + 2).factorial : ℝ) c, mul_div_cancel_right₀ _ hfac]
  exact hxc.symm

end MathlibExt.Analysis.Numerical
