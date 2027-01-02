/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Polynomial.Vieta
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import MathlibExt.LinearAlgebra.Matrix.PencilDiscriminantDegree

/-!
# The Stickelberger–Swan theorem over the field with two elements

Let `F` be a monic polynomial with integer coefficients, and let `f` be its reduction modulo two. If
`f` has no repeated root, the discriminant of `F` modulo eight tells whether the number of
irreducible factors of `f` has the parity of the degree of `f`.

The proof has three steps. The discriminant of `F` is `s ^ 2 - 4 * w`, where the integers `s` and
`w` are the values of two symmetric polynomials at the roots of `F`. At the roots of `f` in its
splitting field the same two polynomials take the value `1` and the number of inversions of the
permutation of the roots by squaring. The cycles of this permutation correspond to the irreducible
factors of `f`, so their number determines its sign.

## Main results

* `Polynomial.card_irreducible_dvd_modEq_natDegree_iff`: the parity of the number of factors.

## References

* [A. W. Bluher, *A Swan-like Theorem* (§2, p. 3)][bluher2006swan]
-/

public section

open Finset Polynomial

namespace Polynomial

variable {n : ℕ}

section Symmetric

/-- At the roots of a monic integer polynomial a symmetric polynomial with integer coefficients
takes the value of one integer, in every ring where the polynomial is a product of linear factors.
-/
private theorem exists_int_eq_aeval {p : MvPolynomial (Fin n) ℤ} (hp : p.IsSymmetric) (F : ℤ[X]) :
    ∃ c : ℤ, ∀ (A : Type) [CommRing A] (x : Fin n → A),
      F.map (Int.castRingHom A) = ∏ i, (X - C (x i)) → MvPolynomial.aeval x p = (c : A) := by
  let q := (MvPolynomial.esymmAlgEquiv (Fin n) ℤ (Fintype.card_fin n)).symm ⟨p, hp⟩
  have hq : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1)) q = p := by
    have h1 : ((MvPolynomial.esymmAlgEquiv (Fin n) ℤ (Fintype.card_fin n)) q).val = p := by
      simp [q, AlgEquiv.apply_symm_apply]
    rw [← MvPolynomial.esymmAlgHom_apply]
    exact h1
  refine ⟨MvPolynomial.aeval (fun i : Fin n => (-1) ^ ((i : ℕ) + 1) * F.coeff (n - (i + 1))) q,
    fun A _ x hx => ?_⟩
  have h1 (i : Fin n) : MvPolynomial.aeval x (MvPolynomial.esymm (Fin n) ℤ (i + 1)) =
      algebraMap ℤ A ((-1) ^ ((i : ℕ) + 1) * F.coeff (n - (i + 1))) := by
    have h2 := congrArg (fun P : A[X] => P.coeff (n - (i + 1))) hx
    have h3 : ∏ i, (X - C (x i)) = ((univ.val.map x).map fun t => X - C t).prod := by
      rw [Multiset.map_map]; rfl
    have hc : Multiset.card (univ.val.map x) = n := by simp
    simp only [coeff_map, h3] at h2
    rw [Multiset.prod_X_sub_C_coeff _ (by rw [hc]; omega), hc,
      show n - (n - ((i : ℕ) + 1)) = i + 1 by omega] at h2
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, map_mul, map_pow, map_neg, map_one]
    change _ = _ * (Int.castRingHom A) _
    rw [h2, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [← hq, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp only [h1]
  exact MvPolynomial.aeval_algebraMap_apply _ _ _

/-- The unordered pairs of different indices. -/
private def pairs (n : ℕ) : Finset (Sym2 (Fin n)) := {e | ¬ e.IsDiag}

/-- The sum of the two values of `x` on an unordered pair. -/
private def pairAdd {A : Type*} [CommRing A] (x : Fin n → A) : Sym2 (Fin n) → A :=
  Sym2.lift ⟨fun i j => x i + x j, fun _ _ => add_comm _ _⟩

/-- The product of the two values of `x` on an unordered pair. -/
private def pairMul {A : Type*} [CommRing A] (x : Fin n → A) : Sym2 (Fin n) → A :=
  Sym2.lift ⟨fun i j => x i * x j, fun _ _ => mul_comm _ _⟩

@[to_additive]
private theorem prod_pairs {A : Type*} [CommMonoid A] (G : Sym2 (Fin n) → A) :
    ∏ e ∈ pairs n, G e = ∏ i, ∏ j ∈ Ioi i, G s(i, j) := by
  rw [prod_sigma']
  symm
  refine prod_bij (fun x _ => s(x.1, x.2)) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun e he => ?_)
    fun _ _ => rfl
  · rw [pairs, mem_filter_univ, Sym2.mk_isDiag_iff]
    exact (mem_Ioi.1 (mem_sigma.1 hx).2).ne
  · obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    have h1 : a < b := mem_Ioi.1 (mem_sigma.1 hx).2
    have h2 : c < d := mem_Ioi.1 (mem_sigma.1 hy).2
    rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · dsimp only at h3 h4; subst h3 h4; rfl
    · dsimp only at h3 h4; subst h3 h4; exact absurd h1 h2.asymm
  · induction e with
    | _ i j =>
      rw [pairs, mem_filter_univ, Sym2.mk_isDiag_iff] at he
      rcases lt_or_gt_of_ne he with h | h
      · exact ⟨⟨i, j⟩, by simpa using h, rfl⟩
      · exact ⟨⟨j, i⟩, by simpa using h, Sym2.eq_swap⟩

@[to_additive]
private theorem prod_pairs_map {A : Type*} [CommMonoid A] (τ : Equiv.Perm (Fin n))
    (G : Sym2 (Fin n) → A) : ∏ e ∈ pairs n, G (e.map τ) = ∏ e ∈ pairs n, G e := by
  refine prod_nbij' (Sym2.map τ) (Sym2.map τ.symm) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro e he
    rw [pairs, mem_filter_univ] at he ⊢
    rwa [Sym2.isDiag_map τ.injective]
  · intro e he
    rw [pairs, mem_filter_univ] at he ⊢
    rwa [Sym2.isDiag_map τ.symm.injective]
  · intro e _
    rw [Sym2.map_map, Equiv.symm_comp_self, Sym2.map_id, id]
  · intro e _
    rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id]

private theorem prod_sub_four_mul {ι A : Type*} [DecidableEq ι] [CommRing A] (s : Finset ι)
    (a b : ι → A) : ∃ u, ∏ e ∈ s, (a e - 4 * b e) =
      ∏ e ∈ s, a e - 4 * (∑ e ∈ s, b e * ∏ e' ∈ s.erase e, a e' + 4 * u) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert e₀ s h ih =>
    obtain ⟨u, hu⟩ := ih
    have h1 : ∑ e ∈ s, b e * ∏ e' ∈ (insert e₀ s).erase e, a e' =
        a e₀ * ∑ e ∈ s, b e * ∏ e' ∈ s.erase e, a e' := by
      rw [mul_sum]
      refine sum_congr rfl fun e he => ?_
      have hne : e₀ ≠ e := fun h' => h (h' ▸ he)
      rw [erase_insert_of_ne hne, prod_insert (fun h' => h (mem_of_mem_erase h'))]
      ring
    refine ⟨a e₀ * u - b e₀ * (∑ e ∈ s, b e * ∏ e' ∈ s.erase e, a e' + 4 * u), ?_⟩
    rw [prod_insert h, prod_insert h, sum_insert h, erase_insert h, h1, hu]
    ring

private theorem isSymmetric_prod_pairs (G : (Fin n → MvPolynomial (Fin n) ℤ) → Sym2 (Fin n) →
      MvPolynomial (Fin n) ℤ)
    (hG : ∀ (τ : Equiv.Perm (Fin n)) (e : Sym2 (Fin n)),
      MvPolynomial.rename τ (G MvPolynomial.X e) = G MvPolynomial.X (e.map τ)) :
    (∏ e ∈ pairs n, G MvPolynomial.X e).IsSymmetric := by
  intro τ
  rw [map_prod]
  simp only [hG]
  exact prod_pairs_map τ (G MvPolynomial.X)

/-- **Stickelberger's congruence.** The discriminant of a monic integer polynomial is `s ^ 2 - 4 w`,
where the integers `s` and `w` come from symmetric polynomials in the roots, in every ring. -/
private theorem exists_int_sq_sub_four_mul (n : ℕ) (F : ℤ[X]) : ∃ s w : ℤ,
    ∀ (A : Type) [CommRing A] (x : Fin n → A), F.map (Int.castRingHom A) = ∏ i, (X - C (x i)) →
      (s : A) = ∏ i, ∏ j ∈ Ioi i, (x i + x j) ∧
      (∏ i, ∏ j ∈ Ioi i, (x j - x i)) ^ 2 = (s : A) ^ 2 - 4 * w ∧
      ∃ u : A, (w : A) = ∑ e ∈ pairs n, pairMul x e * ∏ e' ∈ (pairs n).erase e, pairAdd x e' ^ 2 +
        4 * u := by
  let Y : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
  obtain ⟨u, hu⟩ := prod_sub_four_mul (pairs n) (fun e => pairAdd Y e ^ 2) (pairMul Y)
  set W := ∑ e ∈ pairs n, pairMul Y e * ∏ e' ∈ (pairs n).erase e, pairAdd Y e' ^ 2 + 4 * u with hW
  have hA (τ : Equiv.Perm (Fin n)) (e : Sym2 (Fin n)) :
      MvPolynomial.rename τ (pairAdd Y e) = pairAdd Y (e.map τ) := by
    induction e with
    | _ i j => simp [pairAdd, Y]
  have hM (τ : Equiv.Perm (Fin n)) (e : Sym2 (Fin n)) :
      MvPolynomial.rename τ (pairMul Y e) = pairMul Y (e.map τ) := by
    induction e with
    | _ i j => simp [pairMul, Y]
  have h1 : (∏ e ∈ pairs n, pairAdd Y e).IsSymmetric := isSymmetric_prod_pairs pairAdd hA
  have h2 : (∏ e ∈ pairs n, (pairAdd Y e ^ 2 - 4 * pairMul Y e)).IsSymmetric :=
    isSymmetric_prod_pairs (fun Y e => pairAdd Y e ^ 2 - 4 * pairMul Y e) fun τ e => by
      rw [map_sub, map_mul, map_pow]
      change _ = pairAdd Y (e.map τ) ^ 2 - 4 * pairMul Y (e.map τ)
      rw [← hA, ← hM, map_ofNat]
  have h3 : W.IsSymmetric := by
    intro τ
    have h4 : (4 : MvPolynomial (Fin n) ℤ) * W =
        (∏ e ∈ pairs n, pairAdd Y e) ^ 2 - ∏ e ∈ pairs n, (pairAdd Y e ^ 2 - 4 * pairMul Y e) := by
      rw [hu, prod_pow]; ring
    have h5 := congrArg (MvPolynomial.rename τ) h4
    rw [map_mul, map_ofNat, map_sub, map_pow, h1 τ, h2 τ, ← h4] at h5
    exact mul_left_cancel₀ (by norm_num) h5
  obtain ⟨s, hs⟩ := exists_int_eq_aeval h1 F
  obtain ⟨w, hw⟩ := exists_int_eq_aeval h3 F
  refine ⟨s, w, fun A _ x hx => ?_⟩
  have hA' (e : Sym2 (Fin n)) : MvPolynomial.aeval x (pairAdd Y e) = pairAdd x e := by
    induction e with
    | _ i j => simp [pairAdd, Y]
  have hM' (e : Sym2 (Fin n)) : MvPolynomial.aeval x (pairMul Y e) = pairMul x e := by
    induction e with
    | _ i j => simp [pairMul, Y]
  have hs' : (s : A) = ∏ e ∈ pairs n, pairAdd x e := by
    rw [← hs A x hx, map_prod]
    exact prod_congr rfl fun e _ => hA' e
  have hw' : (w : A) = ∑ e ∈ pairs n, pairMul x e * ∏ e' ∈ (pairs n).erase e, pairAdd x e' ^ 2 +
      4 * MvPolynomial.aeval x u := by
    rw [← hw A x hx, hW, map_add, map_sum, map_mul, map_ofNat]
    simp only [map_mul, map_prod, map_pow, hA', hM']
  refine ⟨hs'.trans (prod_pairs _), ?_, _, hw'⟩
  have h4 := congrArg (MvPolynomial.aeval x) hu
  rw [map_sub, map_mul, map_ofNat, hw A x hx] at h4
  simp only [map_prod, map_sub, map_mul, map_pow, map_ofNat, hA', hM'] at h4
  rw [prod_pow, ← hs', prod_pairs] at h4
  rw [← h4, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_pow]
  exact prod_congr rfl fun j _ => by simp only [pairAdd, pairMul, Sym2.lift_mk]; ring

end Symmetric

section Roots

/-- A monic polynomial that splits is a product over `Fin n`. -/
private theorem exists_eq_prod_X_sub_C {L : Type*} [Field L] {P : L[X]} (hm : P.Monic)
    (hs : P.Splits) (hn : P.natDegree = n) : ∃ x : Fin n → L, P = ∏ i, (X - C (x i)) := by
  obtain ⟨l, hl⟩ := Quot.exists_rep P.roots
  have h1 : l.length = n := by
    rw [← hn, hs.natDegree_eq_card_roots, ← hl]
    exact (Multiset.coe_card l).symm
  subst h1
  refine ⟨l.get, ?_⟩
  conv_lhs => rw [hs.eq_prod_roots_of_monic hm, ← hl]
  change (Multiset.map _ (l : Multiset L)).prod = _
  rw [Multiset.map_coe, Multiset.prod_coe]
  exact (Fin.prod_univ_fun_getElem l fun a => X - C a).symm

/-- The discriminant of a product of linear factors. -/
private theorem discr_prod_X_sub_C {L : Type*} [Field L] (x : Fin n → L) :
    (∏ i, (X - C (x i))).discr = (∏ i, ∏ j ∈ Ioi i, (x j - x i)) ^ 2 := by
  rw [← Matrix.charpoly_diagonal, (Matrix.charpoly_discr_eq_det_trace_powers _).1,
    ← Matrix.det_vandermonde, pow_two]
  have h : (Matrix.vandermonde x).det * (Matrix.vandermonde x).det =
      ((Matrix.vandermonde x).transpose * Matrix.vandermonde x).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
  rw [h]
  congr 1
  ext i j
  rw [Matrix.vandermonde_transpose_mul_vandermonde, Matrix.of_apply, Matrix.diagonal_pow,
    Matrix.trace_diagonal]
  rfl

/-- The discriminant of a monic polynomial commutes with ring homomorphisms. -/
private theorem discr_map_of_monic {A B : Type*} [CommRing A] [CommRing B] [Nontrivial B]
    (φ : A →+* B) {P : A[X]} (hP : P.Monic) : (P.map φ).discr = φ P.discr := by
  have hd := hP.natDegree_map φ
  rcases Nat.eq_zero_or_pos P.natDegree with h | h
  · obtain rfl := hP.natDegree_eq_zero.1 h
    rw [Polynomial.map_one, ← C_1, ← C_1, discr_C, discr_C, map_one]
  have h1 := resultant_deriv (f := P) (natDegree_pos_iff_degree_pos.1 h)
  have h2 := resultant_deriv (f := P.map φ) (natDegree_pos_iff_degree_pos.1 (hd ▸ h))
  rw [hd, derivative_map, resultant_map_map, h1] at h2
  simp only [hP.leadingCoeff, (hP.map φ).leadingCoeff, mul_one, map_mul, map_pow, map_neg,
    map_one] at h2
  exact ((isUnit_one.neg).pow _).mul_left_cancel h2.symm

private theorem discr_prod_ne_zero_iff {L : Type*} [Field L] (x : Fin n → L) :
    (∏ i, (X - C (x i))).discr ≠ 0 ↔ Function.Injective x := by
  rw [discr_prod_X_sub_C, pow_ne_zero_iff two_ne_zero, ← Matrix.det_vandermonde,
    Matrix.det_vandermonde_ne_zero_iff]

end Roots

section Inversions

variable {A : Type*} [Field A] [CharP A 2] {y : Fin n → A}

/-- The number of pairs `i < j` that `π` does not keep in order. -/
private def inversions (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i, ∑ j ∈ Ioi i, if π i < π j then 0 else 1

private theorem sign_eq_neg_one_pow_inversions (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign π = (-1) ^ inversions π := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, inversions, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun j _ => by split_ifs <;> simp

private theorem add_ne_zero_of_injective (hy : Function.Injective y) {i j : Fin n} (h : i ≠ j) :
    y i + y j ≠ 0 := fun h1 => h (hy (CharTwo.add_eq_zero.1 h1))

/-- If squaring permutes the family `y` by `π`, this sum counts the inversions of `π`. -/
private theorem sum_pairs_eq_inversions (hy : Function.Injective y) {π : Equiv.Perm (Fin n)}
    (hπ : ∀ i, y (π i) = y i ^ 2) :
    ∑ e ∈ pairs n, pairMul y e / pairAdd y e ^ 2 = (inversions π : A) := by
  let a (i j : Fin n) : A := y i / (y i + y j)
  have ha {i j : Fin n} (h : i ≠ j) : a i j = a j i + 1 := by
    have h1 := add_ne_zero_of_injective hy h
    have h2 := add_ne_zero_of_injective hy h.symm
    have h3 : a i j + a j i = 1 := by
      simp only [a]
      rw [add_comm (y j) (y i), ← add_div, div_self h1]
    rw [← h3, ← add_assoc, add_comm (a j i), add_assoc, CharTwo.add_self_eq_zero, add_zero]
  let G : Sym2 (Fin n) → A :=
    Sym2.lift ⟨fun i j => a (min i j) (max i j), fun i j => by
      change a (min i j) (max i j) = a (min j i) (max j i)
      rw [min_comm, max_comm]⟩
  have hG {i j : Fin n} (h : i < j) : G s(i, j) = a i j := by
    change a (min i j) (max i j) = _
    rw [min_eq_left h.le, max_eq_right h.le]
  have h1 : ∑ e ∈ pairs n, G e ^ 2 = ∑ e ∈ pairs n, G e + inversions π := by
    rw [← sum_pairs_map π G, sum_pairs, sum_pairs, inversions, Nat.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hij := mem_Ioi.1 hj
    have h2 : a i j ^ 2 = a (π i) (π j) := by
      simp only [a]
      rw [hπ, hπ, div_pow, CharTwo.add_sq]
    rw [hG hij, h2, Sym2.map_mk]
    split_ifs with h
    · rw [hG h, Nat.cast_zero, add_zero]
    · have h3 : π j < π i := lt_of_le_of_ne (not_lt.1 h) fun h' => hij.ne' (π.injective h')
      rw [Sym2.eq_swap, hG h3, Nat.cast_one]
      exact ha h3.ne'
  have h2 : ∑ e ∈ pairs n, pairMul y e / pairAdd y e ^ 2 = ∑ e ∈ pairs n, (G e + G e ^ 2) := by
    rw [sum_pairs, sum_pairs]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    have hij := mem_Ioi.1 hj
    have h3 := add_ne_zero_of_injective hy hij.ne
    rw [hG hij]
    change y i * y j / (y i + y j) ^ 2 = y i / (y i + y j) + (y i / (y i + y j)) ^ 2
    have h4 : y i / (y i + y j) = y i * (y i + y j) / (y i + y j) ^ 2 := by field_simp
    rw [div_pow, h4, ← add_div]
    congr 1
    linear_combination -(y i ^ 2) * (CharTwo.two_eq_zero : (2 : A) = 0)
  rw [h2, sum_add_distrib, h1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end Inversions

section Factors

variable {f : (ZMod 2)[X]} {K : Type*} [Field K] [Algebra (ZMod 2) K] [Finite K] {y : Fin n → K}

/-- Squaring permutes the roots, and its cycles correspond to the monic irreducible factors. -/
private theorem exists_perm_sq (hf : f.map (algebraMap (ZMod 2) K) = ∏ i, (X - C (y i)))
    (hy : Function.Injective y) : ∃ π : Equiv.Perm (Fin n), (∀ i, y (π i) = y i ^ 2) ∧
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid π)) =
        Nat.card {g : (ZMod 2)[X] // g.Monic ∧ Irreducible g ∧ g ∣ f} := by
  have hroot (z : K) : aeval z f = 0 ↔ ∃ i, y i = z := by
    rw [aeval_def, ← eval_map, hf, eval_prod, prod_eq_zero_iff]
    simp only [mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero, eq_comm]
  let φ : K ≃ₐ[ZMod 2] K := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K
  have hφ (z : K) : φ z = z ^ 2 := by
    change z ^ Fintype.card (ZMod 2) = _
    rw [ZMod.card]
  have h1 (i : Fin n) : ∃ j, y j = y i ^ 2 := by
    rw [← hroot, ← hφ, aeval_algEquiv, AlgHom.comp_apply, (hroot _).2 ⟨i, rfl⟩]
    exact map_zero φ
  choose g hg using h1
  have hginj : Function.Injective g := fun i j h => hy (φ.injective (by
    rw [hφ, hφ, ← hg, ← hg, h]))
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj)
  have hπ (i : Fin n) : y (π i) = φ (y i) := (hg i).trans (hφ _).symm
  have hpow (k : ℕ) (i : Fin n) : y ((π ^ k) i) = (φ ^ k) (y i) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hπ, ih, pow_succ', AlgEquiv.mul_apply]
  have hcyc (i j : Fin n) : π.SameCycle i j ↔ minpoly (ZMod 2) (y i) = minpoly (ZMod 2) (y j) := by
    constructor
    · intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [← hk, hpow]
      exact (minpoly.algEquiv_eq (φ ^ k) (y i)).symm
    · intro h
      have : Normal (ZMod 2) K := inferInstance
      obtain ⟨σ, hσ⟩ := (isConjRoot_iff_exists_algEquiv (K := ZMod 2) (x := y i) (y := y j)).1 h
      obtain ⟨k, hk⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod 2) K).2 σ
      have h2 : (π ^ (k : ℕ)) j = i := hy (by rw [hpow, ← hσ, ← hk])
      exact Equiv.Perm.SameCycle.symm ⟨(k : ℕ), by rw [zpow_natCast, h2]⟩
  refine ⟨π, fun i => (hπ i).trans (hφ _), Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun i => ⟨minpoly (ZMod 2) (y i), minpoly.monic (.of_finite _ _),
      minpoly.irreducible (.of_finite _ _), minpoly.dvd _ _ ((hroot _).2 ⟨i, rfl⟩)⟩)
      fun i j h => Subtype.ext ((hcyc i j).1 h)) ⟨?_, ?_⟩)⟩
  · intro p q
    induction p using Quotient.inductionOn with
    | h i =>
      induction q using Quotient.inductionOn with
      | h j => exact fun h => Quotient.sound ((hcyc i j).2 (congrArg Subtype.val h))
  · rintro ⟨g, hm, hi, hd⟩
    have hs : (g.map (algebraMap (ZMod 2) K)).Splits := by
      refine Splits.of_dvd (g := f.map (algebraMap (ZMod 2) K)) ?_ ?_ (Polynomial.map_dvd _ hd)
      · rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C _
      · rw [hf]; exact (monic_prod_X_sub_C _ _).ne_zero
    obtain ⟨z, hz⟩ := hs.exists_eval_eq_zero (by
      rw [degree_map]; exact hi.degree_pos.ne')
    have hz' : aeval z g = 0 := by rwa [aeval_def, ← eval_map]
    obtain ⟨i, rfl⟩ := (hroot z).1 (by
      obtain ⟨h, rfl⟩ := hd
      rw [map_mul, hz', zero_mul])
    exact ⟨Quotient.mk _ i, Subtype.ext (minpoly.eq_of_irreducible_of_monic hi hz' hm).symm⟩

end Factors

/-- **Factor parity from the discriminant of a monic lift.** Let `F` be a monic polynomial with
integer coefficients, and let `f` be its reduction modulo two.

1. The discriminant of `f` is nonzero if and only if that of `F` is odd.
2. The discriminant of `f` is nonzero if and only if `f` has no repeated root in an algebraic
   closure of the field with two elements.
3. If the discriminant of `f` is nonzero, let `t` be the number of monic irreducible polynomials
   over the field with two elements that divide `f`. Then `t` is congruent to the degree of `f`
   modulo two if and only if the discriminant of `F` is congruent to `1` modulo eight.

For a monic polynomial with the roots `r i`, counted with multiplicity, the discriminant is the
product of the `(r i - r j) ^ 2` over `i < j`.

Source: [A. W. Bluher, *A Swan-like Theorem* (§2, p. 3, where the Stickelberger–Swan theorem is
recalled and attributed to Swan, Corollary 3)][bluher2006swan]. Part 1 and the proof are derived
here. -/
theorem card_irreducible_dvd_modEq_natDegree_iff {F : ℤ[X]} (hF : F.Monic) {f : (ZMod 2)[X]}
    (hf : F.map (Int.castRingHom (ZMod 2)) = f) :
    (f.discr ≠ 0 ↔ Odd F.discr) ∧
      (f.discr ≠ 0 ↔ (f.aroots (AlgebraicClosure (ZMod 2))).Nodup) ∧
      (f.discr ≠ 0 → (Nat.card {g : (ZMod 2)[X] // g.Monic ∧ Irreducible g ∧ g ∣ f} ≡
        f.natDegree [MOD 2] ↔ F.discr ≡ 1 [ZMOD 8])) := by
  have hfm : f.Monic := hf ▸ hF.map _
  have hmap (K : Type) [Field K] [Algebra (ZMod 2) K] :
      F.map (Int.castRingHom K) = f.map (algebraMap (ZMod 2) K) := by
    rw [← hf, Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  refine ⟨?_, ?_, fun hd => ?_⟩
  · rw [← hf, discr_map_of_monic _ hF, eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Nat.cast_ofNat, ← even_iff_two_dvd, Int.not_even_iff_odd]
  · obtain ⟨z, hz⟩ := exists_eq_prod_X_sub_C (n := f.natDegree) (hfm.map (algebraMap (ZMod 2)
      (AlgebraicClosure (ZMod 2)))) (IsAlgClosed.splits _) (hfm.natDegree_map _)
    rw [aroots_def, hz, ← _root_.map_ne_zero (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))),
      ← discr_map_of_monic _ hfm, hz, discr_prod_ne_zero_iff]
    rw [show ∏ i, (X - C (z i)) = ((univ.val.map z).map fun t => X - C t).prod by
      rw [Multiset.map_map]; rfl, roots_multiset_prod_X_sub_C]
    refine ⟨fun h => univ.nodup.map h, fun h i j hij => ?_⟩
    exact Multiset.inj_on_of_nodup_map h i (mem_univ i) j (mem_univ j) hij
  · have : Finite f.SplittingField := Module.finite_of_finite (ZMod 2)
    have : CharP f.SplittingField 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) f.SplittingField).injective 2
    obtain ⟨y, hy⟩ := exists_eq_prod_X_sub_C (hfm.map (algebraMap (ZMod 2) f.SplittingField))
      (SplittingField.splits f) (hfm.natDegree_map _)
    have hinj : Function.Injective y := by
      rw [← discr_prod_ne_zero_iff, ← hy, discr_map_of_monic _ hfm]
      exact (_root_.map_ne_zero _).2 hd
    obtain ⟨z, hz⟩ := exists_eq_prod_X_sub_C (n := f.natDegree) (hF.map (Int.castRingHom ℂ))
      (IsAlgClosed.splits _) (by rw [hF.natDegree_map, ← hf, hF.natDegree_map])
    obtain ⟨s, w, h⟩ := exists_int_sq_sub_four_mul f.natDegree F
    -- over `ℂ` the two integers give the discriminant
    have h1 : F.discr = s ^ 2 - 4 * w := by
      have h2 := discr_prod_X_sub_C z
      rw [← hz, discr_map_of_monic _ hF, (h ℂ z hz).2.1, eq_intCast] at h2
      exact_mod_cast h2
    -- over the splitting field of `f` they are `1` and the number of inversions
    obtain ⟨h4, -, u, h5⟩ := h f.SplittingField y ((hmap _).trans hy)
    obtain ⟨π, hπ, hcard⟩ := exists_perm_sq hy hinj
    have h7 : (s : f.SplittingField) ≠ 0 := by
      rw [h4]
      exact prod_ne_zero_iff.2 fun i _ => prod_ne_zero_iff.2 fun j hj =>
        add_ne_zero_of_injective hinj (mem_Ioi.1 hj).ne
    obtain ⟨c, hc⟩ : Odd s := by
      by_contra h
      obtain ⟨c, rfl⟩ := Int.not_odd_iff_even.1 h
      exact h7 (by rw [Int.cast_add, CharTwo.add_self_eq_zero])
    have htwo : (2 : f.SplittingField) = 0 := CharTwo.two_eq_zero
    have h8 : (s : f.SplittingField) = 1 := by
      rw [hc]; push_cast; rw [htwo, zero_mul, zero_add]
    have h9 : (w : f.SplittingField) = (inversions π : f.SplittingField) := by
      rw [h5, ← sum_pairs_eq_inversions hinj hπ,
        show (4 : f.SplittingField) = 2 * 2 by norm_num, htwo, zero_mul, zero_mul, add_zero]
      refine sum_congr rfl fun e he => ?_
      have h10 : pairAdd y e ^ 2 * ∏ e' ∈ (pairs f.natDegree).erase e, pairAdd y e' ^ 2 = 1 := by
        rw [mul_prod_erase _ (fun e' => pairAdd y e' ^ 2) he, prod_pow, prod_pairs]
        change (∏ i, ∏ j ∈ Ioi i, (y i + y j)) ^ 2 = 1
        rw [← h4, h8, one_pow]
      rw [eq_div_iff (left_ne_zero_of_mul_eq_one h10), mul_assoc, mul_comm _ (pairAdd y e ^ 2), h10,
        mul_one]
    have h11 : w ≡ (inversions π : ℤ) [ZMOD 2] :=
      (CharP.intCast_eq_intCast f.SplittingField 2).1 (by rw [h9, Int.cast_natCast])
    have h12 : Even (inversions π) ↔
        Even (f.natDegree + Nat.card {g : (ZMod 2)[X] // g.Monic ∧ Irreducible g ∧ g ∣ f}) := by
      have h13 := sign_eq_neg_one_pow_inversions π
      rw [MetaMathlibExt.sign_eq_neg_one_pow_card_add_cycleQuotientCount, Fintype.card_fin,
        MetaMathlibExt.cycleQuotientCount, hcard] at h13
      rw [← neg_one_pow_eq_one_iff_even (R := ℤˣ) (by decide), ← h13,
        neg_one_pow_eq_one_iff_even (by decide)]
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self c
    have h14 : F.discr = 8 * r + 1 - 4 * w := by
      rw [h1, hc]; linear_combination 4 * hr
    rw [Nat.even_iff, Nat.even_iff] at h12
    unfold Nat.ModEq Int.ModEq at *
    omega

end Polynomial
