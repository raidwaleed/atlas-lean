/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The square of the trace against the rank and the Frobenius norm

For a real square matrix $M$ of rank $r$, the square of the trace is at most $r$ times the sum of
the squares of the entries:

$$(\operatorname{tr} M)^2 \le \operatorname{rank}(M) \, \|M\|_F^2.$$

The form used for the proof applies to any family of columns lying in a subspace $W$: the square
of the sum of the diagonal entries is at most $\dim W$ times the sum of the squared entries.

* `sq_sum_diag_le_finrank_mul`: the subspace form.
* `trace_sq_le_rank_mul`: the rank form.

## References

* D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*, Journal of
  Machine Learning Research 17 (2016), Section 6.2, Fact 10, in substance.
-/

@[expose] public section

open Module

namespace MathlibExt.LinearAlgebra.TraceSqLeRankFrobenius

/-- **For a finite index set $\iota$, a subspace $W$ of $\mathbb{R}^\iota$ and vectors $c_j \in W$
for $j \in \iota$, $(\sum_j c_j(j))^2 \le \dim W \sum_j \sum_l c_j(l)^2$.**

Expand each $c_j$ in an orthonormal basis $u_1, \dots, u_r$ of $W$:
$c_j(j) = \sum_k u_k(j) \langle u_k, c_j \rangle$, and apply the Cauchy–Schwarz inequality over the
pairs $(j, k)$, with $\sum_{j,k} u_k(j)^2 = r$ and $\sum_k \langle u_k, c_j \rangle^2 = \|c_j\|^2$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.2, Fact 10, in substance. Derived here:
the form for columns in a subspace, and the proof above. -/
theorem sq_sum_diag_le_finrank_mul {ι : Type*} [Fintype ι] (W : Submodule ℝ (ι → ℝ))
    (c : ι → ι → ℝ) (hc : ∀ j, c j ∈ W) :
    (∑ j, c j j) ^ 2 ≤ finrank ℝ W * ∑ j, ∑ l, c j l ^ 2 := by
  let e : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let W' : Submodule ℝ (EuclideanSpace ℝ ι) := W.map e.toLinearMap
  have hr : finrank ℝ W' = finrank ℝ W := LinearEquiv.finrank_map_eq e W
  let u := stdOrthonormalBasis ℝ W'
  have hmem : ∀ j, e (c j) ∈ W' := fun j => Submodule.mem_map_of_mem (hc j)
  set x : ι × Fin (finrank ℝ W') → ℝ := fun p => (u p.2 : EuclideanSpace ℝ ι) p.1 with hx
  set y : ι × Fin (finrank ℝ W') → ℝ := fun p =>
    inner ℝ (u p.2 : EuclideanSpace ℝ ι) (e (c p.1)) with hy
  -- each diagonal entry is a sum over the orthonormal basis
  have hdiag : ∀ j, c j j = ∑ k, x (j, k) * y (j, k) := by
    intro j
    have h := u.sum_repr' ⟨e (c j), hmem j⟩
    have h' := congrArg (fun v : W' => (v : EuclideanSpace ℝ ι) j) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h'
    rw [show c j j = (e (c j)).ofLp j from rfl, ← h']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    rfl
  -- the squared norms of the basis vectors sum to the dimension
  have hxx : ∑ p, x p ^ 2 = finrank ℝ W' := by
    rw [Fintype.sum_prod_type_right]
    have : ∀ k, ∑ j, x (j, k) ^ 2 = 1 := by
      intro k
      have h1 : ‖(u k : EuclideanSpace ℝ ι)‖ = 1 := u.orthonormal.1 k
      have h2 := EuclideanSpace.real_norm_sq_eq (u k : EuclideanSpace ℝ ι)
      rw [h1] at h2
      simpa [hx] using h2.symm
    simp [this]
  -- Parseval in the subspace
  have hyy : ∀ j, ∑ k, y (j, k) ^ 2 = ∑ l, c j l ^ 2 := by
    intro j
    have h := u.sum_inner_mul_inner ⟨e (c j), hmem j⟩ ⟨e (c j), hmem j⟩
    have hn : ‖(⟨e (c j), hmem j⟩ : W')‖ ^ 2 = ∑ l, c j l ^ 2 :=
      EuclideanSpace.real_norm_sq_eq (e (c j))
    rw [real_inner_self_eq_norm_sq, hn] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_comm, sq]
    rfl
  calc (∑ j, c j j) ^ 2 = (∑ p, x p * y p) ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp only [hdiag]
    _ ≤ (∑ p, x p ^ 2) * ∑ p, y p ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = finrank ℝ W * ∑ j, ∑ l, c j l ^ 2 := by
        rw [hxx, Fintype.sum_prod_type]
        simp only [hyy]
        rw [hr]

/-- **For a real square matrix $M$ over a finite index set,
$(\operatorname{tr} M)^2 \le \operatorname{rank}(M) \sum_{k,j} M_{kj}^2$.**

The columns of $M$ lie in its column space, of dimension $\operatorname{rank}(M)$.

Source: D. Russo and B. Van Roy, *An Information-Theoretic Analysis of Thompson Sampling*,
Journal of Machine Learning Research 17 (2016), Section 6.2, Fact 10, in substance. -/
theorem trace_sq_le_rank_mul {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    M.trace ^ 2 ≤ M.rank * ∑ k, ∑ j, M k j ^ 2 := by
  have h := sq_sum_diag_le_finrank_mul (LinearMap.range M.mulVecLin) (fun j k => M k j)
    fun j => by
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j, rfl⟩
  rw [Finset.sum_comm, M.finrank_range_mulVecLin] at h
  exact h

end MathlibExt.LinearAlgebra.TraceSqLeRankFrobenius
