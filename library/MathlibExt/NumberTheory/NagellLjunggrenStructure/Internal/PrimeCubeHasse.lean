/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring

open Finset Module Polynomial

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {k ι : Type*} [Field k] [Fintype ι] {N J : ℕ}

-- Vanishing of the first coefficients in the expansion at a point gives
-- divisibility by the corresponding power of the linear factor.
private theorem factor_dvd {P : k[X]} {a : k}
    (h : ∀ j < J, (taylor a P).coeff j = 0) : (X - C a) ^ J ∣ P := by
  obtain ⟨g, hg⟩ := X_pow_dvd_iff.mpr h
  refine ⟨taylor (-a) g, ?_⟩
  have h' := congrArg (taylor (-a)) hg
  simpa only [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_pow, taylor_X,
    map_neg, sub_eq_add_neg] using h'

-- Use Hasse derivatives, so the shift orders may reach and exceed the
-- characteristic of k.
private theorem hasse_rows {y : ι → k} (hy : Function.Injective y)
    (hN : N ≤ Fintype.card ι * (J + 1)) :
    LinearIndependent k (fun n : Fin N => fun z : ι × Fin (J + 1) =>
      (n.val.choose z.2.val : k) * y z.1 ^ (n.val - z.2.val)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  let P : k[X] := ∑ n : Fin N, monomial n.val (a n)
  have hdiv (u : ι) : (X - C (y u)) ^ (J + 1) ∣ P := by
    apply factor_dvd
    intro j hj
    rw [taylor_coeff]
    unfold P
    rw [map_sum, eval_finsetSum]
    let π : (ι × Fin (J + 1) → k) →ₗ[k] k :=
      { toFun := fun f => f (u, ⟨j, hj⟩)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have he := congrArg π ha
    rw [map_sum, map_zero] at he
    refine Eq.trans ?_ he
    apply sum_congr rfl
    intro n _
    rw [hasseDeriv_monomial, eval_monomial, map_smul, smul_eq_mul]
    change _ = a n * (↑(n.val.choose j) * y u ^ (n.val - j))
    ring
  have hprod : ∏ u, (X - C (y u)) ^ (J + 1) ∣ P :=
    prod_dvd_of_coprime (fun u _ v _ huv => (pairwise_coprime_X_sub_C hy huv).pow) fun u _ =>
      hdiv u
  have hzero : P = 0 := by
    by_contra hn
    have hdeg := natDegree_le_of_dvd hprod hn
    rw [natDegree_prod_of_monic _ _ (fun u _ => (monic_X_sub_C (y u)).pow _)] at hdeg
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, card_univ, smul_eq_mul] at hdeg
    have hupper : P.natDegree ≤ N - 1 :=
      natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (by omega)
    have := i.isLt
    omega
  have hi : P.coeff i.val = a i := by
    unfold P
    rw [finsetSum_coeff, sum_eq_single i]
    · simp [coeff_monomial]
    · intro j _ hji
      simp [coeff_monomial, Fin.val_ne_of_ne hji]
    · simp
  rw [← hi, hzero, coeff_zero]

omit [Fintype ι] in
private theorem extract_columns [Finite ι] {A : Matrix (Fin N) ι k}
    (h : LinearIndependent k A.row) : ∃ b : Fin N → ι, (A.submatrix id b).det ≠ 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  obtain ⟨κ, a, ha, hspan, hi⟩ := exists_linearIndependent' k A.col
  let : Finite κ := Finite.of_injective a ha
  let : Fintype κ := Fintype.ofFinite _
  have hc := linearIndependent_iff_card_eq_finrank_span.mp hi
  have hcols : finrank k (Submodule.span k (Set.range A.col)) = Fintype.card (Fin N) := by
    simpa only [Matrix.rank_eq_finrank_span_cols] using h.rank_matrix
  rw [Set.finrank, hspan, hcols, Fintype.card_fin] at hc
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨a ∘ e, ?_⟩
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
    Matrix.mulVec_injective_iff]
  exact hi.comp e e.injective

public theorem hasse_minor {y : ι → k} (hy : Function.Injective y)
    (hN : N ≤ Fintype.card ι * (J + 1)) :
    ∃ b : Fin N → ι × Fin (J + 1),
      (Matrix.of fun n i : Fin N =>
        (n.val.choose (b i).2.val : k) * y (b i).1 ^ (n.val - (b i).2.val)).det ≠ 0 := by
  let A : Matrix (Fin N) (ι × Fin (J + 1)) k := Matrix.of fun n z =>
    (n.val.choose z.2.val : k) * y z.1 ^ (n.val - z.2.val)
  exact extract_columns (A := A) (hasse_rows hy hN)

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
