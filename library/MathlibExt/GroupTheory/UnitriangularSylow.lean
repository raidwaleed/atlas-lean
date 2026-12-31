/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The upper unitriangular Sylow subgroup

The upper triangular matrices with diagonal entries all equal to `1` form a Sylow
`p`-subgroup of `GL (Fin n) (ZMod p)` for prime `p`. The entries strictly above the
diagonal are free, and their number is the multiplicity of `p` in the ambient order.

## References

* J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
  version 4.01 (2025), Example 5.3, PDF pp. 78–79.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {p n : ℕ}

/-- The subgroup of invertible matrices over `ZMod p` that are upper triangular with every
diagonal entry equal to `1`. -/
@[expose] def upperUnitriangular (p n : ℕ) [Fact p.Prime] : Subgroup (GL (Fin n) (ZMod p)) := by
  let U : Submonoid (GL (Fin n) (ZMod p)) :=
    { carrier := { A | (A : Matrix (Fin n) (Fin n) (ZMod p)).IsUpperTriangular ∧
        ∀ i, (A : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1 }
      one_mem' := by
        change (1 : Matrix (Fin n) (Fin n) (ZMod p)).IsUpperTriangular ∧
          ∀ i, (1 : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1
        exact ⟨Matrix.blockTriangular_one, fun i => by simp⟩
      mul_mem' := by
        rintro A B ⟨hA, dA⟩ ⟨hB, dB⟩
        refine ⟨Matrix.BlockTriangular.mul hA hB, fun i => ?_⟩
        change ((A : Matrix (Fin n) (Fin n) (ZMod p)) *
          (B : Matrix (Fin n) (Fin n) (ZMod p))) i i = 1
        rw [Matrix.mul_apply]
        calc
          _ = (A : Matrix (Fin n) (Fin n) (ZMod p)) i i *
              (B : Matrix (Fin n) (Fin n) (ZMod p)) i i := by
            refine Finset.sum_eq_single i ?_ ?_
            · intro k _ hki
              rcases lt_or_gt_of_ne hki with hki | hik
              · rw [hA (i := i) (j := k) hki, zero_mul]
              · rw [hB (i := k) (j := i) hik, mul_zero]
            · exact fun hi => (hi (Finset.mem_univ i)).elim
          _ = 1 := by rw [dA i, dB i, one_mul] }
  exact
    { U with
      inv_mem' := by
        intro A hA
        change A⁻¹ ∈ U
        change A ∈ U at hA
        have hInv : A ^ (orderOf A - 1) = A⁻¹ := by
          calc
            A ^ (orderOf A - 1) = A ^ orderOf A * (A ^ (1 : ℕ))⁻¹ :=
              pow_sub A (orderOf_pos A)
            _ = A⁻¹ := by rw [pow_orderOf_eq_one, pow_one, one_mul]
        rw [← hInv]
        exact pow_mem hA _ }

@[simp]
theorem mem_upperUnitriangular [Fact p.Prime] {A : GL (Fin n) (ZMod p)} :
    A ∈ upperUnitriangular p n ↔
      (A : Matrix (Fin n) (Fin n) (ZMod p)).IsUpperTriangular ∧
      ∀ i, (A : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1 :=
  Iff.rfl

private def unitriangularMatrix (x : (Σ j : Fin n, Fin j.val) → ZMod p) :
    Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j => if h : i < j then x ⟨j, ⟨i.val, h⟩⟩ else if i = j then 1 else 0

private def upperUnitriangularEquiv (p n : ℕ) [Fact p.Prime] :
    upperUnitriangular p n ≃ ((Σ j : Fin n, Fin j.val) → ZMod p) where
  toFun A c := A.val ⟨c.2.val, c.2.isLt.trans c.1.isLt⟩ c.1
  invFun x := by
    have hx : (unitriangularMatrix x).IsUpperTriangular := fun i j (hij : j < i) => by
      simp [unitriangularMatrix, not_lt_of_gt hij, ne_of_gt hij]
    have hd (i) : unitriangularMatrix x i i = 1 := by simp [unitriangularMatrix]
    exact ⟨mkOfDetNeZero (unitriangularMatrix x) (by simp [Matrix.det_of_isUpperTriangular hx, hd]),
      mem_upperUnitriangular.mpr ⟨hx, hd⟩⟩
  left_inv A := by
    refine Subtype.ext (Matrix.GeneralLinearGroup.ext fun i j => ?_)
    have hA := mem_upperUnitriangular.mp A.property
    change unitriangularMatrix (fun c => A.val ⟨c.2.val, c.2.isLt.trans c.1.isLt⟩ c.1) i j =
      A.val i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [unitriangularMatrix, hij]
    · simp [unitriangularMatrix, hA.2]
    · simpa [unitriangularMatrix, not_lt_of_gt hji, ne_of_gt hji] using (hA.1 hji).symm
  right_inv x := by
    funext ⟨j, i⟩
    exact dite_eq_left (show (⟨i.val, i.isLt.trans j.isLt⟩ : Fin n) < j from i.isLt)

private lemma sum_fin_val (n : ℕ) : (∑ i : Fin n, i.val) = n * (n - 1) / 2 :=
  (Fin.sum_univ_eq_sum_range (fun i => i) n).trans (Finset.sum_range_id n)

private lemma card_upperUnitriangular (p n : ℕ) [Fact p.Prime] :
    Nat.card (upperUnitriangular p n) = p ^ (n * (n - 1) / 2) := by
  classical
  rw [Nat.card_congr (upperUnitriangularEquiv p n), Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_fin_val]

private lemma factorization_pow_sub_pow (hp : p.Prime) {i n : ℕ} (hi : i < n) :
    p ^ n - p ^ i ≠ 0 ∧ (p ^ n - p ^ i).factorization p = i := by
  have hndvd : ¬ p ∣ p ^ (n - i) - 1 := by
    rw [Nat.dvd_sub_iff_right (pow_pos hp.pos _) (dvd_pow_self p (Nat.sub_pos_of_lt hi).ne')]
    exact hp.not_dvd_one
  have hne : p ^ (n - i) - 1 ≠ 0 := fun h => hndvd (h.symm ▸ dvd_zero p)
  have hi₀ : p ^ i ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [show p ^ n - p ^ i = p ^ i * (p ^ (n - i) - 1) by
    rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' hi.le]]
  refine ⟨mul_ne_zero hi₀ hne, ?_⟩
  rw [Nat.factorization_mul hi₀ hne, Finsupp.add_apply, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

private lemma factorization_glOrderProduct (hp : p.Prime) (n : ℕ) :
    (∏ i : Fin n, (p ^ n - p ^ i.val)).factorization p = n * (n - 1) / 2 := by
  rw [Nat.factorization_prod fun i _ => (factorization_pow_sub_pow hp i.isLt).1,
    Finsupp.finsetSum_apply]
  exact (Finset.sum_congr rfl fun i _ => (factorization_pow_sub_pow hp i.isLt).2).trans
    (sum_fin_val n)

/-- For prime `p` and `n : ℕ`, the order of `GL (Fin n) (ZMod p)` is the finite-field
product `∏ i : Fin n, (p ^ n - p ^ i.val)`, with `p`-multiplicity `n * (n - 1) / 2`.
The upper unitriangular subgroup has order `p ^ (n * (n - 1) / 2)` and is the
underlying subgroup of a `Sylow p` of this general linear group. -/
theorem upperUnitriangular_sylow (p n : ℕ) [Fact p.Prime] :
    Nat.card (GL (Fin n) (ZMod p)) = (∏ i : Fin n, (p ^ n - p ^ i.val)) ∧
      (Nat.card (GL (Fin n) (ZMod p))).factorization p = n * (n - 1) / 2 ∧
      Nat.card (upperUnitriangular p n) = p ^ (n * (n - 1) / 2) ∧
      ∃ P : Sylow p (GL (Fin n) (ZMod p)),
        (P : Subgroup (GL (Fin n) (ZMod p))) = upperUnitriangular p n := by
  have hcard : Nat.card (GL (Fin n) (ZMod p)) = ∏ i : Fin n, (p ^ n - p ^ i.val) := by
    simpa only [ZMod.card] using (Matrix.card_GL_field (𝔽 := ZMod p) n)
  have hmult := hcard ▸ factorization_glOrderProduct Fact.out n
  have hsubgroup := card_upperUnitriangular p n
  exact ⟨hcard, hmult, hsubgroup, Sylow.ofCard _ (by rw [hmult, hsubgroup]), Sylow.coe_ofCard _ _⟩

end Matrix.GeneralLinearGroup
