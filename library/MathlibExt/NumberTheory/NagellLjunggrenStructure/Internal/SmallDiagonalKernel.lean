/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

open Matrix Finset Function

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

variable {R ι : Type*} [CommRing R] {h : ℕ}

private theorem minor_bound {k : ℕ} (A : Matrix (Fin k) (Fin k) R) (ψ : R →+* ℂ)
    (ha : ∀ i j, ‖ψ (A i j)‖ = 1) : ‖ψ A.det‖ ≤ (k.factorial : ℝ) := by
  rw [det_apply', map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), (1 : ℝ) := by
      apply sum_le_sum
      intro σ _
      rw [map_mul, map_prod, norm_mul, norm_prod]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, ha]
    _ = _ := by simp [Fintype.card_perm]

-- Append any row to a maximal nonvanishing minor, and expand in that row.
private theorem cofactor_relation {k : ℕ} (M : Matrix ι (Fin (h + 1)) R)
    (u : Fin k → ι) (v : Fin (k + 1) → Fin (h + 1))
    (hv : Injective v) (hminor : (M.submatrix u (v ∘ Fin.succ)).det ≠ 0)
    (hdet : ∀ x : ι, (M.submatrix (Fin.cons x u) v).det = 0) :
    ∃ A : Fin (h + 1) → R, A ≠ 0 ∧
      (∀ ψ : R →+* ℂ, (∀ i j, ‖ψ (M i j)‖ = 1) → ∀ i, ‖ψ (A i)‖ ≤ (k.factorial : ℝ)) ∧
      ∀ x, ∑ i, A i * M x i = 0 := by
  let c (j : Fin (k + 1)) := (-1 : R) ^ j.val * (M.submatrix u (v ∘ j.succAbove)).det
  let A : Fin (h + 1) → R := extend v c 0
  have hvA (j : Fin (k + 1)) : A (v j) = c j := hv.extend_apply _ _ j
  have hzero (i) (hi : i ∉ Set.range v) : A i = 0 :=
    extend_apply' (f := v) c (0 : Fin (h + 1) → R) i hi
  refine ⟨A, ?_, ?_, ?_⟩
  · intro h
    have hn := hvA 0
    rw [h, Pi.zero_apply] at hn
    apply hminor
    simpa only [c, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero] using hn.symm
  · intro ψ hψ i
    by_cases hi : i ∈ Set.range v
    · obtain ⟨j, rfl⟩ := hi
      rw [hvA]
      unfold c
      rw [map_mul, map_pow, map_neg, map_one, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul]
      exact minor_bound _ ψ fun a b ↦ hψ _ _
    · rw [hzero i hi, map_zero, norm_zero]
      exact Nat.cast_nonneg _
  · intro x
    rw [← Fintype.sum_of_injective v hv (fun j ↦ c j * M x (v j)) (fun i ↦ A i * M x i)
      (fun i hi ↦ by rw [hzero i hi, zero_mul]) (fun j ↦ by rw [hvA])]
    rw [← hdet x, det_succ_row_zero]
    apply sum_congr rfl
    intro j _
    rw [submatrix_submatrix, Fin.cons_comp_succ, submatrix_apply, Fin.cons_zero]
    unfold c
    ring

-- The same integral relation works under every embedding, including for deficient row rank.
public theorem diagonal_kernel [Nontrivial R] [Fintype ι] (hcard : Fintype.card ι = h)
    (M : Matrix ι (Fin (h + 1)) R) : ∃ A : Fin (h + 1) → R, A ≠ 0 ∧
      (∀ ψ : R →+* ℂ, (∀ i j, ‖ψ (M i j)‖ = 1) → ∀ i, ‖ψ (A i)‖ ≤ (h.factorial : ℝ)) ∧
      ∀ x, ∑ i, A i * M x i = 0 := by
  classical
  let P (k : ℕ) := ∃ (u : Fin k → ι) (v : Fin k → Fin (h + 1)), (M.submatrix u v).det ≠ 0
  have h0 : P 0 := ⟨Fin.elim0, Fin.elim0, by rw [det_isEmpty]; exact one_ne_zero⟩
  let k := Nat.findGreatest P (h + 1)
  obtain ⟨u, v, hm⟩ := (show P k from Nat.findGreatest_spec (Nat.zero_le _) h0)
  have hu : Injective u := by
    intro i j hij
    by_contra hne
    apply hm
    apply det_zero_of_row_eq hne
    ext a
    simp [hij]
  have hk : k ≤ h := by
    simpa only [Fintype.card_fin, hcard] using Fintype.card_le_of_injective u hu
  have hv : Injective v := by
    intro i j hij
    by_contra hne
    exact hm (det_zero_of_column_eq hne (by simp [hij]))
  have hns : ¬ Surjective v := by
    intro h
    have := Fintype.card_le_of_surjective v h
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨i, hi⟩ := not_forall.mp hns
  let w : Fin (k + 1) → Fin (h + 1) := Fin.cons i v
  have hw : Injective w := Fin.cons_injective_iff.mpr ⟨hi, hv⟩
  have hdet (x : ι) : (M.submatrix (Fin.cons x u) w).det = 0 := by
    by_contra hne
    have hnext : P (k + 1) := ⟨Fin.cons x u, w, hne⟩
    exact Nat.not_succ_le_self k (Nat.le_findGreatest (by omega : k + 1 ≤ h + 1) hnext)
  obtain ⟨A, hA, hB, he⟩ := cofactor_relation M u w hw (by rwa [show w ∘ Fin.succ = v from
    Fin.cons_comp_succ i v]) hdet
  exact ⟨A, hA, fun ψ hψ j ↦ (hB ψ hψ j).trans (by exact_mod_cast Nat.factorial_le hk), he⟩

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
