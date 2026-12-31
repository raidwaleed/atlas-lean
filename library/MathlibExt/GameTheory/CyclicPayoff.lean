/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import MathlibExt.GameTheory.ZeroSumBestResponse

/-!
# Payoff signs for monocyclic games

Each column can contribute positively only to its successor row. Holding that column's
weight fixed, increasing any of the other weights cannot improve the successor row.
This comparison works at a missing coordinate and at either extremum of a ratio.
-/

open Matrix Convexity
open MathlibExt.GameTheory.ZeroSumBestResponse (single_weights_dotProduct)

namespace CyclicPayoff

variable {n : ℕ} [NeZero n]

/-- The entries outside the cyclic successor positions are nonpositive. No condition is
imposed on the entry in row $j+1$ of column $j$, with indices taken modulo $n$. -/
@[expose] public def CycleBound (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, i ≠ j + 1 → A i j ≤ 0

private lemma successor_row_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : CycleBound A)
    {x y : Fin n → ℝ} (hle : ∀ k, x k ≤ y k) {j : Fin n} (he : x j = y j) :
    (A *ᵥ y) (j + 1) ≤ (A *ᵥ x) (j + 1) := by
  rw [mulVec_apply_eq_sum, mulVec_apply_eq_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : j = k
  · subst k
    rw [he]
  · exact mul_le_mul_of_nonpos_left (hle k) (hA _ _ fun h => hk (add_right_cancel h))

private lemma cycleBound_of_diag {A : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, A i i = 0)
    (ho : ∀ i j, i ≠ j → i ≠ j + 1 → A i j ≤ 0) : CycleBound A := by
  intro i j hij
  rcases eq_or_ne i j with rfl | hne
  · exact (hd i).le
  · exact ho i j hne hij

open scoped Fin.NatCast in
/-- For a real matrix with nonpositive entries outside the cyclic successor positions, let
$b$ be nonnegative with a zero coordinate and satisfy the replicator rest equations. Then
$b^\mathsf{T}Ab=\sum_i b_i(Ab)_i\le 0$, even without normalizing $b$. -/
public theorem boundary_payoff_nonpos (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (hA : CycleBound A) (hb : ∀ i, 0 ≤ b i)
    (hrest : ∀ i, b i * ((A *ᵥ b) i - b ⬝ᵥ (A *ᵥ b)) = 0) (hzero : ∃ i, b i = 0) :
    b ⬝ᵥ (A *ᵥ b) = (∑ i, b i * (A *ᵥ b) i) ∧ b ⬝ᵥ (A *ᵥ b) ≤ 0 := by
  refine ⟨rfl, le_of_not_gt fun hv => ?_⟩
  -- With positive mean payoff, a missing strategy forces its successor to be absent too.
  have step (j : Fin n) (hj : b j = 0) : b (j + 1) = 0 := by
    have hrow := successor_row_le hA (x := 0) (y := b) hb (j := j) hj.symm
    rw [mulVec_zero, Pi.zero_apply] at hrow
    exact (mul_eq_zero.mp (hrest _)).resolve_right (sub_ne_zero.mpr (hrow.trans_lt hv).ne)
  obtain ⟨j, hj⟩ := hzero
  have hz (k : ℕ) : b (j + (k : Fin n)) = 0 := by
    induction k with
    | zero => simpa using hj
    | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact step _ ih
  have he : b = 0 := by
    funext i
    simpa only [Fin.cast_val_eq_self, add_sub_cancel, Pi.zero_apply] using hz (i - j).val
  simp [he] at hv

/-- **Mean payoff at a boundary rest point of a monocyclic game.** Let $n\ge2$ and
index a real square matrix modulo $n$. Its diagonal is zero, $A_{j+1,j}>0$ for every $j$,
and all remaining entries are nonpositive. If a probability vector $b$ has a zero coordinate
and satisfies $b_i((Ab)_i-b^\mathsf{T}Ab)=0$ for every $i$, then the mean payoff
$b^\mathsf{T}Ab=\sum_i b_i(Ab)_i$ is nonpositive. This includes pure strategies and $n=2$.
The sign bound is derived here. It needs neither normalization, strict positivity on the
cycle, nor the lower bound on $n$ beyond a nonempty index set.

Source: J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc.
40 (2003), 479–519, Theorem 6 (not read; unverified), for monocyclic matrices only. -/
public theorem boundary_payoff_nonpos_of_monocyclic (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (_hn : 2 ≤ n) (hd : ∀ i, A i i = 0) (_hs : ∀ j, 0 < A (j + 1) j)
    (ho : ∀ i j, i ≠ j → i ≠ j + 1 → A i j ≤ 0) (hb : ∀ i, 0 ≤ b i) (_hsum : ∑ i, b i = 1)
    (hrest : ∀ i, b i * ((A *ᵥ b) i - b ⬝ᵥ (A *ᵥ b)) = 0) (hzero : ∃ i, b i = 0) :
    b ⬝ᵥ (A *ᵥ b) = (∑ i, b i * (A *ᵥ b) i) ∧ b ⬝ᵥ (A *ᵥ b) ≤ 0 :=
  boundary_payoff_nonpos A b (cycleBound_of_diag hd ho) hb hrest hzero

/-- For a real matrix with nonpositive entries outside the cyclic successor positions, let
$z$ be positive and satisfy the replicator rest equations, and let $v=z^\mathsf{T}Az$.
If $v>0$, some probability row with full support earns strictly positive payoff against
every pure column. If $v\le 0$, some probability row earns nonpositive payoff against
every pure column. The coordinates of $z$ need not sum to one. -/
public theorem mixed_payoff_of_interior_rest (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ)
    (hA : CycleBound A) (hz : ∀ i, 0 < z i)
    (hrest : ∀ i, z i * ((A *ᵥ z) i - z ⬝ᵥ (A *ᵥ z)) = 0) :
    let v := z ⬝ᵥ (A *ᵥ z)
    (0 < v → ∃ p : StdSimplex ℝ (Fin n), (∀ i, 0 < p.weights i) ∧ ∀ j, 0 < (p.weights ᵥ* A) j) ∧
    (v ≤ 0 → ∃ p : StdSimplex ℝ (Fin n), ∀ j, (p.weights ᵥ* A) j ≤ 0) := by
  let v := z ⬝ᵥ (A *ᵥ z)
  have heq (i : Fin n) : (A *ᵥ z) i = v :=
    sub_eq_zero.mp ((mul_eq_zero.mp (hrest i)).resolve_left (hz i).ne')
  constructor
  · intro hv
    obtain ⟨p, q, hp, hq⟩ := matrixGame_exists_isSaddlePointOn_of_fintype A
    obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun k => q.weights k / z k) Finset.univ_nonempty
    let M := q.weights j / z j
    have hle (k : Fin n) : q.weights k ≤ (M • z) k :=
      (div_le_iff₀ (hz k)).mp (hmax k (Finset.mem_univ k))
    have hM : 0 < M := by
      obtain ⟨k, hk⟩ := q.support_weights_nonempty
      have hk' : 0 < q.weights k := (q.weights_nonneg k).lt_of_ne
        (Finsupp.mem_support_iff.mp hk).symm
      exact (div_pos hk' (hz k)).trans_le (hmax k (Finset.mem_univ k))
    have hrow : 0 < (A *ᵥ q.weights) (j + 1) := by
      have he : q.weights j = (M • z) j := (div_mul_cancel₀ _ (hz j).ne').symm
      refine lt_of_lt_of_le ?_ (successor_row_le hA hle he)
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, heq]
      exact mul_pos hM hv
    have hwin (k : Fin n) : 0 < (p.weights ᵥ* A) k := by
      have h := (hp (StdSimplex.single (j + 1))).trans (hq (StdSimplex.single k))
      rw [single_weights_dotProduct, dotProduct_mulVec, dotProduct_comm,
        single_weights_dotProduct] at h
      exact hrow.trans_le h
    refine ⟨p, ?_, hwin⟩
    -- A missing weight at i would leave no positive contribution in column i - 1.
    intro i
    refine (p.weights_nonneg i).lt_of_ne fun hi => (hwin (i - 1)).not_ge ?_
    rw [vecMul_apply_eq_sum]
    refine Finset.sum_nonpos fun k _ => ?_
    by_cases hk : k = i
    · rw [hk, ← hi, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (p.weights_nonneg k) (hA _ _ (by simpa using hk))
  · intro hv
    obtain ⟨p, q, hp, hq⟩ := exists_loss_saddle A
    obtain ⟨j, _, hmin⟩ := Finset.exists_min_image Finset.univ
      (fun k => q.weights k / z k) Finset.univ_nonempty
    let m := q.weights j / z j
    have hle (k : Fin n) : (m • z) k ≤ q.weights k :=
      (le_div_iff₀ (hz k)).mp (hmin k (Finset.mem_univ k))
    have hrow : (A *ᵥ q.weights) (j + 1) ≤ 0 := by
      have he : (m • z) j = q.weights j := div_mul_cancel₀ _ (hz j).ne'
      refine (successor_row_le hA hle he).trans ?_
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, heq]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (q.weights_nonneg j) (hz j).le) hv
    refine ⟨p, fun k => ?_⟩
    have h := (hp (StdSimplex.single k)).trans (hq (StdSimplex.single (j + 1)))
    rw [single_weights_dotProduct, dotProduct_mulVec, dotProduct_comm,
      single_weights_dotProduct] at h
    exact h.trans hrow

/-- **Mixed payoff certificates from an interior monocyclic rest point.** Let $n\ge2$ and
index a real square matrix modulo $n$. Its diagonal is zero, $A_{j+1,j}>0$ for every $j$,
and all remaining entries are nonpositive. Let $z$ be a positive probability vector
satisfying $z_i((Az)_i-v)=0$ for every $i$, with $v=z^\mathsf{T}Az$. If $v>0$, there is a
positive probability row $p$ with $(p^\mathsf{T}A)_j>0$ for every column $j$. If $v\le0$,
including $v=0$, there is a probability row $p$ with $(p^\mathsf{T}A)_j\le0$ for every $j$,
without a full-support requirement. Both statements are derived here. They need neither
normalization of $z$, strict positivity on the cycle, nor the lower bound on $n$ beyond a
nonempty index set.

Source: J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc.
40 (2003), 479–519, Theorem 6 (not read; unverified), for monocyclic matrices only. -/
public theorem mixed_payoff_of_interior_rest_of_monocyclic (A : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → ℝ) (_hn : 2 ≤ n) (hd : ∀ i, A i i = 0) (_hs : ∀ j, 0 < A (j + 1) j)
    (ho : ∀ i j, i ≠ j → i ≠ j + 1 → A i j ≤ 0) (hz : ∀ i, 0 < z i) (_hsum : ∑ i, z i = 1)
    (hrest : ∀ i, z i * ((A *ᵥ z) i - z ⬝ᵥ (A *ᵥ z)) = 0) :
    let v := z ⬝ᵥ (A *ᵥ z)
    (0 < v → ∃ p : StdSimplex ℝ (Fin n), (∀ i, 0 < p.weights i) ∧ ∀ j, 0 < (p.weights ᵥ* A) j) ∧
    (v ≤ 0 → ∃ p : StdSimplex ℝ (Fin n), ∀ j, (p.weights ᵥ* A) j ≤ 0) :=
  mixed_payoff_of_interior_rest A z (cycleBound_of_diag hd ho) hz hrest

end CyclicPayoff
