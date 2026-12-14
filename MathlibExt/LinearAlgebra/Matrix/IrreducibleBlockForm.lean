/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Irreducible
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Set

/-! # Support Irreducibility and Permuted Block Upper Triangular Forms

A real or complex $n \times n$ matrix $A$ ($n \ge 1$) is support-irreducible if and only if no
permutation matrix $P_\sigma$ conjugates $A$ into block upper triangular form with two
positive-size diagonal blocks:
$$P_\sigma A P_\sigma^\top = \begin{pmatrix} A_{11} & A_{12} \\ 0 & A_{22} \end{pmatrix},
  \qquad 0 < k < n.$$

The proof reduces $(P_\sigma A P_\sigma^\top)_{ij} = A_{\sigma(i), \sigma(j)}$ and connects to
the cut characterization `isSupportIrreducible_iff_cut` via a `Fin k ⊕ Fin (n - k) ≃ Fin n`
permutation relabeling any nonempty proper cut $S \subset \mathrm{Fin}\ n$ to the first
$k = |S|$ indices.

Sources: J. W. Demmel, Math 221 (Fall 2024), Lecture 12, definition before Theorem 2;
Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §4.2.3,
proof of Theorem 4.7.
-/

@[expose] public section

namespace MetaMathlibExt.Matrix

private lemma permMatrix_mul_mul_transpose_apply {𝕜 : Type*} [Semiring 𝕜] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin n) :
    (σ.permMatrix 𝕜 * A * (σ.permMatrix 𝕜).transpose) i j = A (σ i) (σ j) := by
  rw [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, id_eq, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact (h (Finset.mem_univ _)).elim

set_option linter.unusedVariables false in
/-- **Support irreducibility and permuted block upper triangular forms, as a statement.**
A real or complex square matrix of positive dimension is support-irreducible exactly when
no permutation matrix makes it block upper triangular with two positive-size diagonal blocks.
The split `0 < k < n` gives blocks of sizes `k` and `n - k`. The reused support predicate means
that every vertex reaches every other along nonzero off-diagonal entries directed from row to
column, allowing paths of length zero; in particular every one-dimensional matrix qualifies.
The `RCLike` scalar interface includes both real and complex matrices, and `hn` retains the
source's nonempty finite dimension.

Sources: J. W. Demmel, Math 221 (Fall 2024), Lecture 12 (12 November), definition before
Theorem 2, <https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt>;
Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §4.2.3,
proof of Theorem 4.7, <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>. -/
public theorem isSupportIrreducible_iff_no_permuted_zero_lower_block
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    IsSupportIrreducible A ↔
      ¬ ∃ (σ : Equiv.Perm (Fin n)) (k : ℕ), 0 < k ∧ k < n ∧
        ∀ i j : Fin n, k ≤ i.val → j.val < k →
          (σ.permMatrix 𝕜 * A * (σ.permMatrix 𝕜).transpose) i j = 0 := by
  classical
  rw [isSupportIrreducible_iff_cut]
  constructor
  · rintro hcut ⟨σ, k, hk0, hkn, hzero⟩
    let s : Set (Fin n) := {x | (σ⁻¹ x).val < k}
    have hs : s.Nonempty := ⟨σ ⟨0, by omega⟩, by simp [s, hk0]⟩
    have hsc : sᶜ.Nonempty := ⟨σ ⟨k, hkn⟩, by simp [s]⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hcut s hs hsc
    have hi : k ≤ (σ⁻¹ u).val := Nat.le_of_not_lt hu
    have hj : (σ⁻¹ v).val < k := hv
    have h0 := hzero (σ⁻¹ u) (σ⁻¹ v) hi hj
    rw [permMatrix_mul_mul_transpose_apply] at h0
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h0
    exact huv h0
  · intro hno s hs hsc
    by_contra hcross
    push Not at hcross
    let S : Finset (Fin n) := Finset.univ.filter (· ∈ s)
    let k : ℕ := S.card
    have hk0 : 0 < k := by
      obtain ⟨a, ha⟩ := hs
      exact Finset.card_pos.mpr ⟨a, by simp [S, ha]⟩
    have hkn : k < n := by
      obtain ⟨b, hb⟩ := hsc
      have hsub : S ⊂ Finset.univ := by
        refine Finset.ssubset_univ_iff.mpr fun heq => ?_
        have hmem : b ∈ S := heq ▸ Finset.mem_univ b
        exact hb (Finset.mem_filter.mp hmem).2
      simpa [k] using Finset.card_lt_card hsub
    have hcard_s : Fintype.card s = k := by
      rw [← Set.toFinset_card]
      congr 1
      ext x
      simp [S]
    have hcard_sc : Fintype.card (sᶜ : Set (Fin n)) = n - k := by
      have h := Fintype.card_subtype_compl (fun x : Fin n => x ∈ s)
      rw [Fintype.card_fin] at h
      rw [← hcard_s]
      exact h
    let e1 : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
    let e2 : Fin (n - k) ≃ (sᶜ : Set (Fin n)) := (Fintype.equivFinOfCardEq hcard_sc).symm
    let eSum : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' (le_of_lt hkn)))
    let σ : Equiv.Perm (Fin n) :=
      eSum.symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.Set.sumCompl s))
    apply hno
    refine ⟨σ, k, hk0, hkn, fun i j hi hj => ?_⟩
    rw [permMatrix_mul_mul_transpose_apply]
    have hi_sc : σ i ∉ s := by
      have he : eSum.symm i = Sum.inr ⟨i.val - k, by omega⟩ := by
        apply eSum.injective
        simp only [Equiv.apply_symm_apply, eSum, Equiv.trans_apply, finSumFinEquiv_apply_right,
          finCongr_apply, Fin.ext_iff, Fin.val_cast, Fin.val_natAdd]
        omega
      simp only [σ, Equiv.trans_apply, he, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.Set.sumCompl_apply_inr]
      exact (e2 ⟨i.val - k, by omega⟩).2
    have hj_s : σ j ∈ s := by
      have he : eSum.symm j = Sum.inl ⟨j.val, hj⟩ := by
        apply eSum.injective
        simp only [Equiv.apply_symm_apply, eSum, Equiv.trans_apply, finSumFinEquiv_apply_left,
          finCongr_apply, Fin.ext_iff, Fin.val_cast, Fin.val_castAdd]
      simp only [σ, Equiv.trans_apply, he, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.Set.sumCompl_apply_inl]
      exact (e1 ⟨j.val, hj⟩).2
    exact hcross (σ i) hi_sc (σ j) hj_s

end MetaMathlibExt.Matrix
