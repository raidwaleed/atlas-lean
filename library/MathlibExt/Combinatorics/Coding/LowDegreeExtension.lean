/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import MathlibExt.Combinatorics.Coding.RectangularGridExtension

/-!
# Low-degree extensions with individual degree `|H| - 1`

Let `H` be a nonempty finite subset of a field `F`. `lowDegreeExtension_individual_degree` treats
the low-degree extension `f̂` of a table `f : H^m → F`, given by the Lagrange formula
`f̂(x) = ∑_{u ∈ H^m} f(u) ∏_i ∏_{b ∈ H, b ≠ u_i} (x_i - b) / (u_i - b)`: it is a polynomial
function of degree at most `|H| - 1` in each variable and of total degree at most `m (|H| - 1)`, it
agrees with `f` on `H^m`, the extension of a constant table is that constant, and for a finite
field with `m (|H| - 1) < |F| - 1` the values of `f̂` at the points `u τ + a`, `u ∈ F^×`, of a
line through a grid point `a` sum to `-f(a)`.

The last identity holds since `c ↦ f̂(c τ + a)` is a polynomial of degree less than `|F| - 1`, so
its values over `F` sum to `0`; the term `c = 0` is `f(a)`.

The proofs are derived here; the uniqueness of the extension is `RectangularGridExtension.uniform`.
-/

@[expose] public section

open MvPolynomial Finset

namespace MathlibExt.Combinatorics.Coding

variable {F : Type*} [Field F] [DecidableEq F] {m : ℕ}

/-- The product of the `(X_i - b) / (a - b)` over the `b ∈ H` other than `a`. For `a ∈ H` this is
the Lagrange polynomial of the node `a` in the variable `X_i`. -/
private noncomputable def node (H : Finset F) (i : Fin m) (a : F) : MvPolynomial (Fin m) F :=
  ∏ b ∈ H.erase a, C (a - b)⁻¹ * (X i - C b)

/-- The extension as a polynomial. -/
private noncomputable def poly (H : Finset F) (f : (Fin m → H) → F) : MvPolynomial (Fin m) F :=
  ∑ u : Fin m → H, C (f u) * ∏ i, node H i (u i)

private theorem eval_poly (H : Finset F) (f : (Fin m → H) → F) (x : Fin m → F) :
    eval x (poly H f) =
      ∑ u : Fin m → H, f u * ∏ i, ∏ b ∈ H.erase (u i : F), (x i - b) / ((u i : F) - b) := by
  simp only [poly, node, map_sum, map_mul, map_prod, eval_C, map_sub, eval_X]
  exact sum_congr rfl fun u _ => congrArg _ (prod_congr rfl fun i _ =>
    prod_congr rfl fun b _ => by rw [div_eq_mul_inv, mul_comm])

private theorem degreeOf_node_le {H : Finset F} (i j : Fin m) {a : F} (ha : a ∈ H) :
    degreeOf j (node H i a) ≤ if j = i then H.card - 1 else 0 := by
  have h (b : F) : degreeOf j (C (a - b)⁻¹ * (X i - C b)) ≤ if j = i then 1 else 0 := by
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_sub_le _ _ _).trans ?_)
    rw [degreeOf_X, degreeOf_C]
    simp
  refine (degreeOf_prod_le _ _ _).trans ((sum_le_sum fun b _ => h b).trans ?_)
  rw [sum_const, card_erase_of_mem ha]
  split_ifs <;> simp

private theorem degreeOf_poly_le (H : Finset F) (f : (Fin m → H) → F) (j : Fin m) :
    degreeOf j (poly H f) ≤ H.card - 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun u _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  refine (sum_le_sum fun i _ => degreeOf_node_le i j (u i).2).trans ?_
  simp

/-- The Lagrange formula takes the value of the table at a grid point. -/
private theorem eval_poly_grid (H : Finset F) (f : (Fin m → H) → F) (a : Fin m → H) :
    eval (fun i => (a i : F)) (poly H f) = f a := by
  rw [eval_poly, sum_eq_single a]
  · have h : ∏ i, ∏ b ∈ H.erase (a i : F), ((a i : F) - b) / ((a i : F) - b) = 1 :=
      prod_eq_one fun i _ => prod_eq_one fun b hb =>
        div_self (sub_ne_zero.mpr (ne_of_mem_erase hb).symm)
    rw [h, mul_one]
  · intro u _ hu
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    have h : ∏ b ∈ H.erase (u i : F), ((a i : F) - b) / ((u i : F) - b) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨fun h => hi (Subtype.ext h.symm), (a i).2⟩) (by simp)
    rw [prod_eq_zero (mem_univ i) h, mul_zero]
  · simp

/-- **Low-degree extensions with individual degree `|H| - 1`.** Let `F` be a field, `H ⊆ F` a
nonempty finite set, `m` a natural number and `f : H^m → F`. The page states the case `m ≥ 1`; this
theorem also allows `m = 0`. The low-degree extension of `f` is the function
`f̂(x) = ∑_{u ∈ H^m} f(u) ∏_i ∏_{b ∈ H, b ≠ u_i} (x_i - b) / (u_i - b)` on `F^m`.

1. `f̂` is the evaluation of a polynomial in `m` variables of degree at most `|H| - 1` in each
   variable and of total degree at most `m (|H| - 1)`.
2. `f̂(a) = f(a)` for every `a ∈ H^m`.
3. If `f` is constant with value `c`, then so is `f̂`.
4. If `F` is finite and `m (|H| - 1) < |F| - 1`, then `∑_{u ∈ F^×} f̂(u τ + a) = -f(a)` for every
   `a ∈ H^m` and every `τ ∈ F^m`.

Sources: O. Goldreich, *Computational Complexity: A Conceptual Perspective*, public draft (2007),
Chapters 7-8 (not read; unverified); L. Babai, L. Fortnow, L. A. Levin and M. Szegedy, *Checking
Computations in Polylogarithmic Time*, STOC (1991) (not read; unverified); S. Arora and B. Barak,
*Computational Complexity: A Modern Approach*, Cambridge University Press (2009) (not read;
unverified); R. Williams, *Simulating Time With Square-Root Space*, STOC (2025) (not read;
unverified). The proofs are derived here. -/
theorem lowDegreeExtension_individual_degree (H : Finset F) (hH : H.Nonempty)
    (f : (Fin m → H) → F) :
    let fhat : (Fin m → F) → F := fun x =>
      ∑ u : Fin m → H, f u * ∏ i, ∏ b ∈ H.erase (u i : F), (x i - b) / ((u i : F) - b)
    (∃ p : MvPolynomial (Fin m) F, (∀ x, eval x p = fhat x) ∧
      (∀ i, degreeOf i p ≤ H.card - 1) ∧ p.totalDegree ≤ m * (H.card - 1)) ∧
    (∀ a : Fin m → H, fhat (fun i => (a i : F)) = f a) ∧
    (∀ c, (∀ u, f u = c) → ∀ x, fhat x = c) ∧
    ∀ [Fintype F], m * (H.card - 1) < Fintype.card F - 1 →
      ∀ (a : Fin m → H) (τ : Fin m → F),
        ∑ u : Fˣ, fhat (fun i => (u : F) * τ i + (a i : F)) = -f a := by
  intro fhat
  have hev (x : Fin m → F) : eval x (poly H f) = fhat x := eval_poly H f x
  have hcard : 0 < H.card := card_pos.mpr hH
  obtain ⟨huniq, htot⟩ := RectangularGridExtension.uniform H hH f
  have hdeg := degreeOf_poly_le H f
  have hlt (i : Fin m) : degreeOf i (poly H f) < H.card := by
    have := hdeg i
    omega
  have hgrid (a : Fin m → H) : fhat (fun i => (a i : F)) = f a :=
    (hev _).symm.trans (eval_poly_grid H f a)
  refine ⟨⟨poly H f, hev, hdeg, htot _ hlt⟩, hgrid, fun c hc x => ?_, ?_⟩
  · have h : poly H f = C c := huniq.unique ⟨hlt, eval_poly_grid H f⟩
      ⟨fun i => by rw [degreeOf_C]; exact hcard, fun x => by rw [eval_C, hc]⟩
    rw [← hev, h, eval_C]
  · intro _ hq a τ
    -- the restriction to the line is a polynomial in one variable of small degree
    let Q : Polynomial F := aeval (fun i => Polynomial.C (τ i) * Polynomial.X +
      Polynomial.C (a i : F)) (poly H f)
    have hQ (c : F) : Q.eval c = fhat fun i => c * τ i + (a i : F) := by
      rw [← hev]
      have h : (Polynomial.evalRingHom c).comp (aeval fun i => Polynomial.C (τ i) * Polynomial.X +
          Polynomial.C (a i : F)).toRingHom = eval fun i => c * τ i + (a i : F) :=
        ringHom_ext (fun r => by simp) fun i => by simp [mul_comm c]
      exact RingHom.congr_fun h (poly H f)
    have hQd : Q.natDegree < Fintype.card F - 1 := by
      have h := aeval_natDegree_le (poly H f) (htot _ hlt) (fun i => Polynomial.C (τ i) *
        Polynomial.X + Polynomial.C (a i : F)) (n := 1) fun i => Polynomial.natDegree_linear_le
      rw [mul_one] at h
      exact h.trans_lt hq
    have hsum : ∑ c : F, Q.eval c = 0 := by
      simp only [Polynomial.eval_eq_sum_range]
      rw [sum_comm]
      refine sum_eq_zero fun i hi => ?_
      rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one F i
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hi)) hQd), mul_zero]
    have hsplit : ∑ c : F, Q.eval c = Q.eval 0 + ∑ u : Fˣ, Q.eval (u : F) := by
      rw [← add_sum_erase univ (fun c => Q.eval c) (mem_univ 0)]
      congr 1
      refine (sum_bij (fun (u : Fˣ) _ => (u : F)) (by simp) (by simp [Units.ext_iff]) ?_
        fun _ _ => rfl).symm
      intro b hb
      exact ⟨Units.mk0 b (ne_of_mem_erase hb), mem_univ _, rfl⟩
    have h0 : Q.eval 0 = f a := by
      rw [hQ, ← hgrid a]
      simp
    simp only [hQ] at hsum hsplit h0
    rw [hsplit, h0] at hsum
    exact eq_neg_of_add_eq_zero_right hsum

end MathlibExt.Combinatorics.Coding
