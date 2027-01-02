/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Edge moves on monomials

The exponent of `pᵢₓ` is the entry in row `i` and column `x` of a natural-number matrix.
An occurrence of a variable is a token of color `i` at `x`. The theorem
`SimpleGraph.monomialEquiv_iff_edge_moves` characterizes when these tokens can be rearranged
by exchanges along edges.
-/

open Finset Matrix Relation

namespace SimpleGraph

variable {V : Type*} {d : ℕ} [DecidableEq V] {G : SimpleGraph V}

/-- A single edge move exchanges one occurrence of row `i` at `x` with one of row `j` at
an adjacent vertex `y`, leaving the residual monomial `n` unchanged. -/
@[expose] public def MonomialEdgeMove (G : SimpleGraph V) (m m' : Matrix (Fin d) V ℕ) : Prop :=
  ∃ (n : Matrix (Fin d) V ℕ) (i j : Fin d) (x y : V), G.Adj x y ∧
    m = n + single i x 1 + single j y 1 ∧ m' = n + single i y 1 + single j x 1

private theorem remove_occurrence (n : Matrix (Fin d) V ℕ) (i : Fin d) (x : V)
    (h : 0 < n i x) : ∃ a : Matrix (Fin d) V ℕ, n = a + single i x 1 := by
  refine ⟨Matrix.of fun j y ↦ n j y - single i x (1 : ℕ) j y, ?_⟩
  ext j y
  rw [Matrix.add_apply, Matrix.of_apply, Matrix.single_apply]
  split
  · next he => obtain ⟨rfl, rfl⟩ := he; omega
  · simp

-- The residual table supplies a token at each intermediate vertex, not at the endpoints.
private theorem exchange_along_walk {s : Set V} {x y : s} (p : (G.induce s).Reachable x y)
    (n : Matrix (Fin d) V ℕ) (i j : Fin d)
    (h : ∀ z : s, z ≠ x → z ≠ y → ∃ k, 0 < n k z.val) :
    ReflTransGen G.MonomialEdgeMove (n + single i x.val 1 + single j y.val 1)
      (n + single i y.val 1 + single j x.val 1) := by
  rw [reachable_iff_reflTransGen] at p
  induction p generalizing n i j with
  | refl => exact .refl
  | @tail z y _ hzy ih =>
    by_cases hzx : z = x
    · subst z
      exact .single ⟨n, i, j, x.val, y.val, hzy, rfl, rfl⟩
    obtain ⟨k, hk⟩ := h z hzx hzy.ne
    obtain ⟨a, rfl⟩ := remove_occurrence n k z.val hk
    have cover (l : Fin d) (w : s) (hwx : w ≠ x) (hwz : w ≠ z) :
        ∃ r, 0 < a r w.val + single l y.val (1 : ℕ) r w.val := by
      by_cases hwy : w = y
      · subst w
        exact ⟨l, by simp⟩
      obtain ⟨r, hr⟩ := h w hwx hwy
      have hne : z.val ≠ w.val := fun e ↦ hwz (Subtype.ext e.symm)
      rw [Matrix.add_apply, single_apply_of_col_ne _ _ hne, add_zero] at hr
      exact ⟨r, hr.trans_le (Nat.le_add_right _ _)⟩
    have first := ih (a + single j y.val 1) i k (cover j)
    have last := ih (a + single i y.val 1) k j (cover i)
    have middle : G.MonomialEdgeMove
        (a + single k x.val 1 + single i z.val 1 + single j y.val 1)
        (a + single k x.val 1 + single i y.val 1 + single j z.val 1) :=
      ⟨_, i, j, z.val, y.val, hzy, rfl, rfl⟩
    simp only [add_assoc, add_comm, add_left_comm] at first middle last ⊢
    exact (first.tail middle).trans last

variable [Fintype V]

open scoped Classical in
/-- Two exponent matrices are equivalent when their column sums agree and each row has the
same total on every connected component of the graph induced on the occupied columns of `m`.
Equal column sums give the same occupied columns for `m'`. -/
@[expose] public def MonomialEquiv (G : SimpleGraph V) (m m' : Matrix (Fin d) V ℕ) : Prop :=
  (∀ x, ∑ i, m i x = ∑ i, m' i x) ∧
    ∀ (i : Fin d) (Z : (G.induce {x | 0 < ∑ j, m j x}).ConnectedComponent),
      (∑ x ∈ (Subtype.val '' Z.supp).toFinset, m i x) =
        ∑ x ∈ (Subtype.val '' Z.supp).toFinset, m' i x

private theorem preserve_totals {m n n' : Matrix (Fin d) V ℕ} (h : G.MonomialEquiv m n)
    (p : ReflTransGen G.MonomialEdgeMove n n') : G.MonomialEquiv m n' := by
  classical
  induction p with
  | refl => exact h
  | tail _ step ih =>
    obtain ⟨a, i, j, x, y, hxy, rfl, rfl⟩ := step
    constructor
    · intro z
      rw [ih.1 z]
      simp [Matrix.add_apply, sum_add_distrib, Matrix.single_apply, ite_and, add_right_comm]
    intro k Z
    rw [ih.2 k Z]
    -- The two endpoints lie in the same component of the original occupied graph.
    let s := {z | 0 < ∑ r, m r z}
    have hx : x ∈ s := by
      change 0 < ∑ r, m r x
      rw [ih.1 x]
      simp [Matrix.add_apply, sum_add_distrib, Matrix.single_apply, ite_and]
    have hy : y ∈ s := by
      change 0 < ∑ r, m r y
      rw [ih.1 y]
      simp [Matrix.add_apply, sum_add_distrib, Matrix.single_apply, ite_and]
    have hm (v : s) : v.val ∈ (Subtype.val '' Z.supp).toFinset ↔ v ∈ Z.supp := by
      rw [Set.mem_toFinset]
      exact Subtype.val_injective.mem_set_image
    have he : x ∈ (Subtype.val '' Z.supp).toFinset ↔ y ∈ (Subtype.val '' Z.supp).toFinset :=
      (hm ⟨x, hx⟩).trans ((Z.mem_supp_congr_adj (show (G.induce s).Adj ⟨x, hx⟩ ⟨y, hy⟩ from
        hxy)).trans (hm ⟨y, hy⟩).symm)
    generalize (Subtype.val '' Z.supp).toFinset = t at he ⊢
    by_cases hik : i = k <;> by_cases hjk : j = k <;>
      simp [Matrix.add_apply, sum_add_distrib, Matrix.single_apply, hik, hjk, he]

-- Fill a deficit from a surplus in the same component. Both removed tokens are surplus,
-- so even when the second destination is already full, no other deficit increases.
private theorem improving_exchange {m n : Matrix (Fin d) V ℕ} (h : G.MonomialEquiv m n)
    (i : Fin d) (x : V) (hlt : n i x < m i x) :
    ∃ p : Matrix (Fin d) V ℕ, ReflTransGen G.MonomialEdgeMove n p ∧
      (∑ k, ∑ z, (m k z - p k z)) < ∑ k, ∑ z, (m k z - n k z) := by
  classical
  have hx : 0 < ∑ k, m k x := (Nat.zero_le _).trans_lt
    (hlt.trans_le (single_le_sum (f := fun k ↦ m k x) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)))
  let s := {z | 0 < ∑ k, m k z}
  let X : s := ⟨x, hx⟩
  let Z := (G.induce s).connectedComponentMk X
  let t := (Subtype.val '' Z.supp).toFinset
  have hxZ : X ∈ Z.supp := rfl
  have hxt : x ∈ t := Set.mem_toFinset.mpr ⟨X, hxZ, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, m j x < n j x := by
    by_contra! hle
    exact (h.1 x).symm.not_lt (sum_lt_sum (fun k _ ↦ hle k) ⟨i, mem_univ i, hlt⟩)
  obtain ⟨y, hyt, hy⟩ : ∃ y ∈ t, m i y < n i y := by
    by_contra! hle
    exact (h.2 i Z).symm.not_lt (sum_lt_sum hle ⟨x, hxt, hlt⟩)
  have hxy : x ≠ y := by rintro rfl; omega
  have hij : i ≠ j := by rintro rfl; omega
  obtain ⟨Y, hyZ, rfl⟩ := Set.mem_toFinset.mp hyt
  obtain ⟨a, ha⟩ := remove_occurrence n i Y.val (by omega)
  have hjx : 0 < a j x := by
    have hpos : 0 < n j x := by omega
    simpa [ha, Matrix.single_apply, hij] using hpos
  obtain ⟨c, hc⟩ := remove_occurrence a j x hjx
  rw [hc] at ha
  let p := c + single j Y.val (1 : ℕ) + single i x 1
  refine ⟨p, ?_, ?_⟩
  · rw [ha]
    refine exchange_along_walk (Z.reachable_of_mem_supp hxZ hyZ) c j i ?_
    intro z hzx hzy
    have hpos : 0 < ∑ k, n k z.val := (h.1 z.val) ▸ z.property
    obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hxz : x ≠ z.val := fun e ↦ hzx (Subtype.ext e.symm)
    have hyz : Y.val ≠ z.val := fun e ↦ hzy (Subtype.ext e.symm)
    exact ⟨k, by simpa [ha, Matrix.single_apply, hxz, hyz] using Nat.pos_of_ne_zero hk⟩
  · have hle (k : Fin d) (z : V) : m k z - p k z ≤ m k z - n k z := by
      by_cases h₁ : j = k ∧ x = z
      · obtain ⟨rfl, rfl⟩ := h₁
        rw [ha] at hj ⊢
        simp [p, hxy.symm, hij] at hj ⊢
        omega
      by_cases h₂ : i = k ∧ Y.val = z
      · obtain ⟨rfl, rfl⟩ := h₂
        rw [ha] at hy ⊢
        simp [p, hxy, hij.symm] at hy ⊢
        omega
      rw [ha]
      simp only [p, Matrix.add_apply, Matrix.single_apply, ite_eq_right h₁, ite_eq_right h₂]
      omega
    refine sum_lt_sum (fun k _ ↦ sum_le_sum fun z _ ↦ hle k z) ⟨i, mem_univ i, ?_⟩
    refine sum_lt_sum (fun z _ ↦ hle i z) ⟨x, mem_univ x, ?_⟩
    rw [ha] at hlt ⊢
    simp [p, hij.symm, hxy.symm] at hlt ⊢
    omega

/-- **Edge moves connect equivalent monomials.** On a finite simple graph `G`, let `m` and
`m'` be exponent matrices with `d ≥ 1` rows, indexed from zero. They have equal column sums
and equal row totals on every connected component of the graph induced on the columns of `m`
with positive sum if and only if a finite sequence of edge moves leads from `m` to `m'`.
The positive row count is part of the statement but is not needed in the proof. -/
public theorem monomialEquiv_iff_edge_moves (G : SimpleGraph V) (d : ℕ) (_hd : 1 ≤ d)
    (m m' : Matrix (Fin d) V ℕ) :
    G.MonomialEquiv m m' ↔ ReflTransGen G.MonomialEdgeMove m m' := by
  constructor
  · intro h
    have : Std.Symm (G.MonomialEdgeMove (d := d)) := by
      constructor
      rintro _ _ ⟨n, i, j, x, y, hxy, rfl, rfl⟩
      exact ⟨n, i, j, y, x, hxy.symm, rfl, rfl⟩
    induction hgap : ∑ i, ∑ x, (m i x - m' i x) using Nat.strong_induction_on generalizing m' with
    | ind k ih =>
      by_cases hle : ∀ i x, m i x ≤ m' i x
      · have eq : m = m' := Matrix.ext fun i x ↦
          (sum_eq_sum_iff_of_le (fun j _ ↦ hle j x)).mp (h.1 x) i (mem_univ i)
        subst m'
        exact .refl
      push Not at hle
      obtain ⟨i, x, hlt⟩ := hle
      obtain ⟨p, path, hlt'⟩ := improving_exchange h i x hlt
      rw [hgap] at hlt'
      exact (ih _ hlt' p (preserve_totals h path) rfl).trans (Std.Symm.symm _ _ path)
  · exact preserve_totals ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

end SimpleGraph
