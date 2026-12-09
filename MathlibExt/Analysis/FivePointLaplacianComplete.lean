/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.FivePointLaplacian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Analysis.Numerical.FivePointLaplacian

section Helpers

private def rowMajorEquiv (N : ℕ) (hN : 2 ≤ N) :
    Fin ((N - 1) ^ 2) ≃ ↥(interiorMesh N) where
  toFun i :=
    ⟨(((i.val % (N - 1) : ℕ) : ℤ) + 1, ((i.val / (N - 1) : ℕ) : ℤ) + 1), by
      have hM : 0 < N - 1 := by omega
      have hlt : i.val < (N - 1) * (N - 1) := by simpa [sq] using i.isLt
      have hmod : i.val % (N - 1) < N - 1 := Nat.mod_lt _ hM
      have hdiv : i.val / (N - 1) < N - 1 := Nat.div_lt_of_lt_mul hlt
      have hmod_nn : 0 ≤ ((i.val % (N - 1) : ℕ) : ℤ) := Nat.cast_nonneg _
      have hdiv_nn : 0 ≤ ((i.val / (N - 1) : ℕ) : ℤ) := Nat.cast_nonneg _
      rw [mem_interiorMesh_iff]
      dsimp only
      omega⟩
  invFun p :=
    ⟨(p.val.2 - 1).toNat * (N - 1) + (p.val.1 - 1).toNat, by
      have hp := (mem_interiorMesh_iff N p.val).mp p.property
      have hx : (p.val.1 - 1).toNat < N - 1 := by omega
      have hy : (p.val.2 - 1).toNat < N - 1 := by omega
      have hmul : (p.val.2 - 1).toNat * (N - 1) + (p.val.1 - 1).toNat <
          (N - 1) * (N - 1) := by
        calc
          (p.val.2 - 1).toNat * (N - 1) + (p.val.1 - 1).toNat
              < (p.val.2 - 1).toNat * (N - 1) + (N - 1) := Nat.add_lt_add_left hx _
          _ = ((p.val.2 - 1).toNat + 1) * (N - 1) := by ring
          _ ≤ (N - 1) * (N - 1) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hy)
      simpa [sq] using hmul⟩
  left_inv i := by
    ext
    dsimp only
    have h1 : (((i.val % (N - 1) : ℕ) : ℤ) + 1 - 1).toNat = i.val % (N - 1) := by
      rw [add_sub_cancel_right, Int.toNat_natCast]
    have h2 : (((i.val / (N - 1) : ℕ) : ℤ) + 1 - 1).toNat = i.val / (N - 1) := by
      rw [add_sub_cancel_right, Int.toNat_natCast]
    rw [h1, h2, mul_comm, Nat.div_add_mod]
  right_inv p := by
    ext
    · dsimp only
      have hM : 0 < N - 1 := by omega
      have hp := (mem_interiorMesh_iff N p.val).mp p.property
      have hx : (p.val.1 - 1).toNat < N - 1 := by omega
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx]
      omega
    · dsimp only
      have hM : 0 < N - 1 := by omega
      have hp := (mem_interiorMesh_iff N p.val).mp p.property
      have hx : (p.val.1 - 1).toNat < N - 1 := by omega
      rw [mul_comm _ (N - 1), Nat.mul_add_div hM, Nat.div_eq_of_lt hx, add_zero]
      omega

private lemma dirichletMatrix_entry (N : ℕ) (hN : 2 ≤ N)
    (i j : Fin ((N - 1) ^ 2)) :
    let e := rowMajorEquiv N hN
    let p := (e i).val
    let q := (e j).val
    fivePointLaplacian N (fun r => if r.val = q then 1 else 0) (e i) =
      (if q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨
          q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1) then (N : ℝ) ^ 2
       else if q = p then -4 * (N : ℝ) ^ 2
       else 0) := by
  dsimp only
  rw [fivePointLaplacian_apply]
  set p := (rowMajorEquiv N hN i).val
  set q := (rowMajorEquiv N hN j).val
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv : ∀ x : ℝ, x / (1 / (N : ℝ)) ^ 2 = x * (N : ℝ) ^ 2 := fun x => by
    field_simp [hN0]
  rw [hinv]
  by_cases h1 : q = (p.1 + 1, p.2)
  · have h1' : (p.1 + 1, p.2) = q := h1.symm
    have h2' : (p.1 + (-1), p.2) ≠ q := by rw [h1]; intro h; have := congrArg Prod.fst h; omega
    have h3' : (p.1, p.2 + 1) ≠ q := by rw [h1]; intro h; have := congrArg Prod.fst h; omega
    have h4' : (p.1, p.2 + (-1)) ≠ q := by rw [h1]; intro h; have := congrArg Prod.fst h; omega
    have h5' : p ≠ q := by rw [h1]; intro h; have := congrArg Prod.fst h; omega
    rw [ite_eq_left h1', ite_eq_right h2', ite_eq_right h3', ite_eq_right h4', ite_eq_right h5',
      ite_eq_left (Or.inl h1)]
    ring
  · by_cases h2 : q = (p.1 - 1, p.2)
    · have h1' : (p.1 + 1, p.2) ≠ q := by rw [h2]; intro h; have := congrArg Prod.fst h; omega
      have h2' : (p.1 + (-1), p.2) = q := by rw [h2]; ext <;> omega
      have h3' : (p.1, p.2 + 1) ≠ q := by rw [h2]; intro h; have := congrArg Prod.fst h; omega
      have h4' : (p.1, p.2 + (-1)) ≠ q := by rw [h2]; intro h; have := congrArg Prod.fst h; omega
      have h5' : p ≠ q := by rw [h2]; intro h; have := congrArg Prod.fst h; omega
      rw [ite_eq_right h1', ite_eq_left h2', ite_eq_right h3', ite_eq_right h4', ite_eq_right h5',
        ite_eq_left (Or.inr (Or.inl h2))]
      ring
    · by_cases h3 : q = (p.1, p.2 + 1)
      · have h1' : (p.1 + 1, p.2) ≠ q := by rw [h3]; intro h; have := congrArg Prod.fst h; omega
        have h2' : (p.1 + (-1), p.2) ≠ q := by rw [h3]; intro h; have := congrArg Prod.fst h; omega
        have h3' : (p.1, p.2 + 1) = q := h3.symm
        have h4' : (p.1, p.2 + (-1)) ≠ q := by rw [h3]; intro h; have := congrArg Prod.snd h; omega
        have h5' : p ≠ q := by rw [h3]; intro h; have := congrArg Prod.snd h; omega
        rw [ite_eq_right h1', ite_eq_right h2', ite_eq_left h3', ite_eq_right h4',
          ite_eq_right h5', ite_eq_left (Or.inr (Or.inr (Or.inl h3)))]
        ring
      · by_cases h4 : q = (p.1, p.2 - 1)
        · have h1' : (p.1 + 1, p.2) ≠ q := by
            rw [h4]; intro h; have := congrArg Prod.fst h; omega
          have h2' : (p.1 + (-1), p.2) ≠ q := by
            rw [h4]; intro h; have := congrArg Prod.fst h; omega
          have h3' : (p.1, p.2 + 1) ≠ q := by
            rw [h4]; intro h; have := congrArg Prod.snd h; omega
          have h4' : (p.1, p.2 + (-1)) = q := by rw [h4]; ext <;> omega
          have h5' : p ≠ q := by rw [h4]; intro h; have := congrArg Prod.snd h; omega
          rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h3', ite_eq_left h4',
            ite_eq_right h5', ite_eq_left (Or.inr (Or.inr (Or.inr h4)))]
          ring
        · have h1' : (p.1 + 1, p.2) ≠ q := fun h => h1 h.symm
          have h2' : (p.1 + (-1), p.2) ≠ q := fun h => h2 (by rw [← h]; ext <;> omega)
          have h3' : (p.1, p.2 + 1) ≠ q := fun h => h3 h.symm
          have h4' : (p.1, p.2 + (-1)) ≠ q := fun h => h4 (by rw [← h]; ext <;> omega)
          have hnone : ¬ (q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨
              q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1)) := by tauto
          by_cases h5 : q = p
          · have h5' : p = q := h5.symm
            rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h3', ite_eq_right h4',
              ite_eq_left h5', ite_eq_right hnone, ite_eq_left h5]
            ring
          · have h5' : p ≠ q := fun h => h5 h.symm
            rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h3', ite_eq_right h4',
              ite_eq_right h5', ite_eq_right hnone, ite_eq_right h5]
            ring

private lemma fivePointLaplacian_add (N : ℕ) (v w : ↥(closedMesh N) → ℝ)
    (p : ↥(interiorMesh N)) :
    fivePointLaplacian N (fun q => v q + w q) p =
      fivePointLaplacian N v p + fivePointLaplacian N w p := by
  simp only [fivePointLaplacian_apply]
  ring

private lemma fivePointLaplacian_const_mul (N : ℕ) (c : ℝ) (v : ↥(closedMesh N) → ℝ)
    (p : ↥(interiorMesh N)) :
    fivePointLaplacian N (fun q => c * v q) p = c * fivePointLaplacian N v p := by
  simp only [fivePointLaplacian_apply]
  ring

private lemma fivePointLaplacian_sum {ι : Type*} (N : ℕ) (s : Finset ι)
    (v : ι → ↥(closedMesh N) → ℝ) (p : ↥(interiorMesh N)) :
    fivePointLaplacian N (fun q => ∑ j ∈ s, v j q) p =
      ∑ j ∈ s, fivePointLaplacian N (v j) p := by
  induction s using Finset.cons_induction with
  | empty => simp [fivePointLaplacian_apply]
  | cons a s ha ih =>
    simp only [Finset.sum_cons, fivePointLaplacian_add, ih]

private lemma interior_disjoint_boundary (N : ℕ) (p : ℤ × ℤ) :
    p ∈ interiorMesh N → p ∉ boundaryMesh N := by
  rw [mem_interiorMesh_iff, mem_boundaryMesh_iff]
  omega

private lemma neg_dirichletMatrix_quadForm (N : ℕ) (hN : 2 ≤ N)
    (x : Fin ((N - 1) ^ 2) → ℝ) :
    let e := rowMajorEquiv N hN
    let A : Matrix (Fin ((N - 1) ^ 2)) (Fin ((N - 1) ^ 2)) ℝ :=
      fun i j => fivePointLaplacian N
        (fun q => if q.val = (e j).val then 1 else 0) (e i)
    let u : ℤ × ℤ → ℝ := fun p =>
      if hp : p ∈ interiorMesh N then x (e.symm ⟨p, hp⟩) else 0
    x ⬝ᵥ (-A).mulVec x =
      (N : ℝ) ^ 2 *
        ((∑ a ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1),
            ∑ b ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), (u (a + 1, b) - u (a, b)) ^ 2) +
          (∑ a ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
            ∑ b ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), (u (a, b + 1) - u (a, b)) ^ 2)) := by
  dsimp only
  set e := rowMajorEquiv N hN
  set A : Matrix (Fin ((N - 1) ^ 2)) (Fin ((N - 1) ^ 2)) ℝ :=
    fun i j => fivePointLaplacian N
      (fun q => if q.val = (e j).val then 1 else 0) (e i)
  set u : ℤ × ℤ → ℝ := fun p =>
    if hp : p ∈ interiorMesh N then x (e.symm ⟨p, hp⟩) else 0
  have hu_e : ∀ i, u (e i).val = x i := fun i => by
    simp only [u, (e i).property, ↓reduceDIte]
    rw [Subtype.coe_eta, Equiv.symm_apply_apply]
  have hu_zero : ∀ p, p ∉ interiorMesh N → u p = 0 := fun p hp => by
    simp only [u, hp, ↓reduceDIte]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAx : ∀ i, A.mulVec x i = fivePointLaplacian N (fun q => u q.val) (e i) := by
    intro i
    have hu_sum : (fun q : ↥(closedMesh N) => u q.val) =
        fun q => ∑ j : Fin ((N - 1) ^ 2), x j * (if q.val = (e j).val then 1 else 0) := by
      funext q
      by_cases hq : q.val ∈ interiorMesh N
      · rw [Finset.sum_eq_single (e.symm ⟨q.val, hq⟩)]
        · simp [u, hq, Equiv.apply_symm_apply]
        · intro j _ hj
          have hne : q.val ≠ (e j).val := fun heq =>
            hj (e.eq_symm_apply.mpr (Subtype.ext heq.symm))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [hu_zero q.val hq]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : q.val ≠ (e j).val := fun heq => hq (heq ▸ (e j).property)
        simp [hne]
    rw [hu_sum, fivePointLaplacian_sum]
    simp only [Matrix.mulVec, dotProduct, A]
    refine Finset.sum_congr rfl fun j _ => by
      rw [fivePointLaplacian_const_mul, mul_comm]
  have hlhs : x ⬝ᵥ (-A).mulVec x =
      (N : ℝ) ^ 2 * ∑ p ∈ interiorMesh N,
        u p * (4 * u p - u (p.1 + 1, p.2) - u (p.1 - 1, p.2) -
          u (p.1, p.2 + 1) - u (p.1, p.2 - 1)) := by
    have h1 : x ⬝ᵥ (-A).mulVec x = ∑ i : Fin ((N - 1) ^ 2), -(x i * A.mulVec x i) := by
      simp only [dotProduct, Matrix.neg_mulVec, Pi.neg_apply, mul_neg]
    rw [h1]
    have h2 : (∑ i : Fin ((N - 1) ^ 2), -(x i * A.mulVec x i)) =
        (N : ℝ) ^ 2 * ∑ i : Fin ((N - 1) ^ 2),
          u (e i).val * (4 * u (e i).val - u ((e i).val.1 + 1, (e i).val.2) -
            u ((e i).val.1 - 1, (e i).val.2) - u ((e i).val.1, (e i).val.2 + 1) -
            u ((e i).val.1, (e i).val.2 - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hAx i, fivePointLaplacian_apply_restrict, hu_e i]
      field_simp [hN0]
      ring
    rw [h2]
    congr 1
    rw [← Finset.sum_attach (interiorMesh N)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hlhs]
  congr 1
  -- Horizontal sum by parts
  have hhoriz :
      (∑ a ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1),
        ∑ b ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), (u (a + 1, b) - u (a, b)) ^ 2) =
      ∑ a ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
        ∑ b ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
          u (a, b) * (2 * u (a, b) - u (a + 1, b) - u (a - 1, b)) := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h0 : u (0, b) = 0 := hu_zero (0, b) (by rw [mem_interiorMesh_iff]; omega)
    have hN_b : u ((N : ℤ), b) = 0 := hu_zero ((N : ℤ), b) (by rw [mem_interiorMesh_iff]; omega)
    have hexp : ∀ a : ℤ,
        (u (a + 1, b) - u (a, b)) ^ 2 =
          u (a + 1, b) * (u (a + 1, b) - u (a, b)) + u (a, b) * (u (a, b) - u (a + 1, b)) :=
      fun a => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hshift :
        (∑ a ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), u (a + 1, b) * (u (a + 1, b) - u (a, b))) =
        ∑ a ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), u (a, b) * (u (a, b) - u (a - 1, b)) := by
      have hbi : (∑ a ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1),
          u (a + 1, b) * (u (a + 1, b) - u (a, b))) =
          ∑ a ∈ Finset.Icc (1 : ℤ) (N : ℤ), u (a, b) * (u (a, b) - u (a - 1, b)) := by
        refine Finset.sum_bij (fun a _ => a + 1) ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
        · intro a₁ _ a₂ _ h; omega
        · intro a ha; refine ⟨a - 1, ?_, by ring⟩; rw [Finset.mem_Icc] at ha ⊢; omega
        · intro a _; simp
      rw [hbi]
      have hsplit : Finset.Icc (1 : ℤ) (N : ℤ) =
          insert (N : ℤ) (Finset.Icc (1 : ℤ) ((N : ℤ) - 1)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hN_b, zero_mul,
        zero_add]
    have hdrop0 :
        (∑ a ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), u (a, b) * (u (a, b) - u (a + 1, b))) =
        ∑ a ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), u (a, b) * (u (a, b) - u (a + 1, b)) := by
      have hsplit : Finset.Icc (0 : ℤ) ((N : ℤ) - 1) =
          insert (0 : ℤ) (Finset.Icc (1 : ℤ) ((N : ℤ) - 1)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), h0, zero_mul, zero_add]
    rw [hshift, hdrop0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  -- Vertical sum by parts
  have hvert :
      (∑ a ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
        ∑ b ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), (u (a, b + 1) - u (a, b)) ^ 2) =
      ∑ a ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
        ∑ b ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
          u (a, b) * (2 * u (a, b) - u (a, b + 1) - u (a, b - 1)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have h0 : u (a, 0) = 0 := hu_zero (a, 0) (by rw [mem_interiorMesh_iff]; omega)
    have hN_a : u (a, (N : ℤ)) = 0 := hu_zero (a, (N : ℤ)) (by rw [mem_interiorMesh_iff]; omega)
    have hexp : ∀ b : ℤ,
        (u (a, b + 1) - u (a, b)) ^ 2 =
          u (a, b + 1) * (u (a, b + 1) - u (a, b)) + u (a, b) * (u (a, b) - u (a, b + 1)) :=
      fun b => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hshift :
        (∑ b ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), u (a, b + 1) * (u (a, b + 1) - u (a, b))) =
        ∑ b ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), u (a, b) * (u (a, b) - u (a, b - 1)) := by
      have hbi : (∑ b ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1),
          u (a, b + 1) * (u (a, b + 1) - u (a, b))) =
          ∑ b ∈ Finset.Icc (1 : ℤ) (N : ℤ), u (a, b) * (u (a, b) - u (a, b - 1)) := by
        refine Finset.sum_bij (fun b _ => b + 1) ?_ ?_ ?_ ?_
        · intro b hb; rw [Finset.mem_Icc] at hb ⊢; omega
        · intro b₁ _ b₂ _ h; omega
        · intro b hb; refine ⟨b - 1, ?_, by ring⟩; rw [Finset.mem_Icc] at hb ⊢; omega
        · intro b _; simp
      rw [hbi]
      have hsplit : Finset.Icc (1 : ℤ) (N : ℤ) =
          insert (N : ℤ) (Finset.Icc (1 : ℤ) ((N : ℤ) - 1)) := by
        ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hN_a, zero_mul,
        zero_add]
    have hdrop0 :
        (∑ b ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), u (a, b) * (u (a, b) - u (a, b + 1))) =
        ∑ b ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), u (a, b) * (u (a, b) - u (a, b + 1)) := by
      have hsplit : Finset.Icc (0 : ℤ) ((N : ℤ) - 1) =
          insert (0 : ℤ) (Finset.Icc (1 : ℤ) ((N : ℤ) - 1)) := by
        ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), h0, zero_mul, zero_add]
    rw [hshift, hdrop0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hhoriz, hvert, ← Finset.sum_add_distrib]
  have hint_eq : interiorMesh N =
      Finset.Icc (1 : ℤ) ((N : ℤ) - 1) ×ˢ Finset.Icc (1 : ℤ) ((N : ℤ) - 1) := by
    ext p
    simp only [mem_interiorMesh_iff, Finset.mem_product, Finset.mem_Icc, and_assoc]
  rw [hint_eq, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

end Helpers

open Classical in
/-- **The five-point Laplacian and its discrete Dirichlet matrix.** For `N ≥ 2`,
the existing meshes represent points `(m / N, n / N)` of the unit square with
mesh width `h = 1 / N`; the boundary mesh excludes the four corners. The existing
`fivePointLaplacian` adds the four axial neighbor values, subtracts four times
the center value, and divides by `h²`, the sum of the second differences in
the two coordinate directions.

There is a row-by-row enumeration `e` of the interior mesh, with the horizontal
coordinate varying fastest. Applying the stencil to each interior coordinate
function, zero on the boundary, gives a matrix `A` with `(N - 1)^2` rows and
columns. It is symmetric and negative definite, vanishes outside the three
adjacent block diagonals of block size `N - 1`, and has at most five nonzero
entries per row. Here negative definiteness is expressed as `(-A).PosDef`.
For arbitrary interior forcing `f`, boundary data `g`, and closed-mesh function
`u`, the discrete Dirichlet problem is exactly the boundary condition together
with this matrix system for the interior values. The boundary-only extension
`b` contributes `fivePointLaplacian N b` with a minus sign on the right-hand side.

Source: D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential
Equations*, University of Minnesota, MATH 8445–8446, 2017–2018 version, last
modified 22 March 2018, Chapter 2, Section 1: the meshes, problem (2.2),
five-point stencil, and matrix properties,
https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf. -/
theorem exists_rowMajor_dirichletMatrix (N : ℕ) (hN : 2 ≤ N) :
    ∃ e : Fin ((N - 1) ^ 2) ≃ ↥(interiorMesh N),
      (∀ i, (e i).val =
        (((i.val % (N - 1) : ℕ) : ℤ) + 1,
          ((i.val / (N - 1) : ℕ) : ℤ) + 1)) ∧
      (let A : Matrix (Fin ((N - 1) ^ 2)) (Fin ((N - 1) ^ 2)) ℝ :=
        fun i j => fivePointLaplacian N
          (fun q => if q.val = (e j).val then 1 else 0) (e i)
       A.IsSymm ∧ (-A).PosDef ∧
        (∀ i j : Fin ((N - 1) ^ 2),
          i.val / (N - 1) + 1 < j.val / (N - 1) ∨
            j.val / (N - 1) + 1 < i.val / (N - 1) → A i j = 0) ∧
        (∀ i, (Finset.univ.filter (fun j => A i j ≠ 0)).card ≤ 5) ∧
        (∀ (f : ↥(interiorMesh N) → ℝ) (g : ↥(boundaryMesh N) → ℝ)
            (u : ↥(closedMesh N) → ℝ),
          let b : ↥(closedMesh N) → ℝ :=
            fun q => if hq : q.val ∈ boundaryMesh N then g ⟨q.val, hq⟩ else 0
          IsDiscreteDirichletSolution N f g u ↔
            (∀ p : ↥(boundaryMesh N),
              u ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inr p.property)⟩ = g p) ∧
            A.mulVec
              (fun j => u ⟨(e j).val,
                (mem_closedMesh_iff N (e j).val).mpr (.inl (e j).property)⟩) =
              fun i => f (e i) - fivePointLaplacian N b (e i))) := by
  refine ⟨rowMajorEquiv N hN, fun _ => rfl, ?_⟩
  dsimp only
  set e := rowMajorEquiv N hN
  set A : Matrix (Fin ((N - 1) ^ 2)) (Fin ((N - 1) ^ 2)) ℝ :=
    fun i j => fivePointLaplacian N
      (fun q => if q.val = (e j).val then 1 else 0) (e i)
  have hSymm : A.IsSymm := by
    ext i j
    change A j i = A i j
    simp only [A]
    rw [dirichletMatrix_entry N hN j i, dirichletMatrix_entry N hN i j]
    set p := (e i).val
    set q := (e j).val
    have hadj :
        (p = (q.1 + 1, q.2) ∨ p = (q.1 - 1, q.2) ∨ p = (q.1, q.2 + 1) ∨ p = (q.1, q.2 - 1)) ↔
        (q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1)) := by
      constructor <;> rintro (h | h | h | h)
      · right; left; exact Prod.ext (by have := congrArg Prod.fst h; omega)
          (by have := congrArg Prod.snd h; omega)
      · left; exact Prod.ext (by have := congrArg Prod.fst h; omega)
          (by have := congrArg Prod.snd h; omega)
      · right; right; right; exact Prod.ext (by have := congrArg Prod.fst h; omega)
          (by have := congrArg Prod.snd h; omega)
      · right; right; left; exact Prod.ext (by have := congrArg Prod.fst h; omega)
          (by have := congrArg Prod.snd h; omega)
      · right; left; exact Prod.ext (by have := congrArg Prod.fst h; omega)
          (by have := congrArg Prod.snd h; omega)
      · left; exact Prod.ext (by have := congrArg Prod.fst h; omega)
          (by have := congrArg Prod.snd h; omega)
      · right; right; right; exact Prod.ext (by have := congrArg Prod.fst h; omega)
          (by have := congrArg Prod.snd h; omega)
      · right; right; left; exact Prod.ext (by have := congrArg Prod.fst h; omega)
          (by have := congrArg Prod.snd h; omega)
    have heq_iff : (p = q) ↔ (q = p) := eq_comm
    simp only [hadj, heq_iff]
  have hPosDef : (-A).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
               exact hSymm.neg,
      fun x hx => ?_⟩
    simp only [star_trivial]
    rw [neg_dirichletMatrix_quadForm N hN x]
    set u : ℤ × ℤ → ℝ := fun p =>
      if hp : p ∈ interiorMesh N then x (e.symm ⟨p, hp⟩) else 0
    have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hS1_nn : 0 ≤ ∑ a ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1),
        ∑ b ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), (u (a + 1, b) - u (a, b)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hS2_nn : 0 ≤ ∑ a ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1),
        ∑ b ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1), (u (a, b + 1) - u (a, b)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine mul_pos hN2_pos ?_
    by_contra hle
    push Not at hle
    have hS1_zero : ∑ a ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1),
        ∑ b ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), (u (a + 1, b) - u (a, b)) ^ 2 = 0 := by linarith
    have hdiff_zero : ∀ a ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1),
        ∀ b ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), u (a + 1, b) = u (a, b) := by
      intro a ha b hb
      have houter := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hS1_zero a ha
      have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp houter b hb
      have hsq : u (a + 1, b) - u (a, b) = 0 := sq_eq_zero_iff.mp hinner
      linarith
    have hall_zero : ∀ k : ℕ, k ≤ N - 1 →
        ∀ b ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1), u ((k : ℤ), b) = 0 := by
      intro k
      induction k with
      | zero =>
        intro _ b _
        have hnot : ((0 : ℤ), b) ∉ interiorMesh N := by rw [mem_interiorMesh_iff]; omega
        simp only [Nat.cast_zero, u, hnot, ↓reduceDIte]
      | succ k ih =>
        intro hk b hb
        have hmem : (k : ℤ) ∈ Finset.Icc (0 : ℤ) ((N : ℤ) - 1) := by
          rw [Finset.mem_Icc]; omega
        have heq := hdiff_zero (k : ℤ) hmem b hb
        have hprev := ih (by omega) b hb
        simpa [Nat.cast_succ] using heq.trans hprev
    apply hx
    funext i
    have hi := (mem_interiorMesh_iff N (e i).val).mp (e i).property
    have hb : (e i).val.2 ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - 1) := by
      rw [Finset.mem_Icc]; omega
    have hu_i := hall_zero (e i).val.1.toNat (by omega) (e i).val.2 hb
    have hcast : ((e i).val.1.toNat : ℤ) = (e i).val.1 := by omega
    rw [hcast] at hu_i
    simpa [u, (e i).property] using hu_i
  have hTri : ∀ i j : Fin ((N - 1) ^ 2),
      i.val / (N - 1) + 1 < j.val / (N - 1) ∨
        j.val / (N - 1) + 1 < i.val / (N - 1) → A i j = 0 := by
    intro i j hgap
    simp only [A]
    rw [dirichletMatrix_entry N hN i j]
    have hyi : (rowMajorEquiv N hN i).val.2 = ((i.val / (N - 1) : ℕ) : ℤ) + 1 := rfl
    have hyj : (rowMajorEquiv N hN j).val.2 = ((j.val / (N - 1) : ℕ) : ℤ) + 1 := rfl
    split_ifs with h1 h2
    · exfalso; rcases h1 with h | h | h | h <;> have := congrArg Prod.snd h <;> omega
    · exfalso; have := congrArg Prod.snd h2; omega
    · rfl
  have hCard : ∀ i, (Finset.univ.filter (fun j => A i j ≠ 0)).card ≤ 5 := by
    intro i
    let p := (e i).val
    let S : Finset (ℤ × ℤ) :=
      {p, (p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)}
    have hle : (Finset.univ.filter (fun j => A i j ≠ 0)).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun j => (e j).val) ?_ ?_
      · intro j hj
        have hne : A i j ≠ 0 := (Finset.mem_filter.mp hj).2
        simp only [A] at hne
        rw [dirichletMatrix_entry N hN i j] at hne
        dsimp only [S, p, e]
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨h0, h1, h2, h3, h4⟩
        split_ifs at hne with ha
        · rcases ha with h | h | h | h
          · exact h1 h
          · exact h2 h
          · exact h3 h
          · exact h4 h
        · exact hne rfl
      · intro j₁ _ j₂ _ heq
        exact e.injective (Subtype.ext heq)
    refine hle.trans ?_
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))))
  refine ⟨hSymm, hPosDef, hTri, hCard, ?_⟩
  intro f g u
  set b : ↥(closedMesh N) → ℝ :=
    fun q => if hq : q.val ∈ boundaryMesh N then g ⟨q.val, hq⟩ else 0
  rw [isDiscreteDirichletSolution_iff]
  constructor
  · intro ⟨hLap, hBdy⟩
    refine ⟨hBdy, ?_⟩
    funext i
    have hu_decomp : u = fun q =>
        (∑ j : Fin ((N - 1) ^ 2),
          u ⟨(e j).val, (mem_closedMesh_iff N (e j).val).mpr (.inl (e j).property)⟩ *
            (if q.val = (e j).val then 1 else 0)) + b q := by
      funext q
      rcases (mem_closedMesh_iff N q.val).mp q.property with hq_int | hq_bdy
      · have hnot : q.val ∉ boundaryMesh N := interior_disjoint_boundary N q.val hq_int
        have hb0 : b q = 0 := by simp only [b, hnot, ↓reduceDIte]
        rw [hb0, add_zero, Finset.sum_eq_single (e.symm ⟨q.val, hq_int⟩)]
        · simp
        · intro j _ hj
          have hne : q.val ≠ (e j).val := fun heq =>
            hj (e.eq_symm_apply.mpr (Subtype.ext heq.symm))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hnot : q.val ∉ interiorMesh N :=
          fun hint => interior_disjoint_boundary N q.val hint hq_bdy
        have hsum0 : (∑ j : Fin ((N - 1) ^ 2),
            u ⟨(e j).val, (mem_closedMesh_iff N (e j).val).mpr (.inl (e j).property)⟩ *
              (if q.val = (e j).val then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : q.val ≠ (e j).val := fun heq => hnot (heq ▸ (e j).property)
          simp [hne]
        rw [hsum0, zero_add]
        simp only [b, hq_bdy, ↓reduceDIte]
        exact hBdy ⟨q.val, hq_bdy⟩
    have hL := hLap (e i)
    conv_lhs at hL => rw [hu_decomp]
    rw [fivePointLaplacian_add, fivePointLaplacian_sum] at hL
    have hmul : A.mulVec (fun j =>
        u ⟨(e j).val, (mem_closedMesh_iff N (e j).val).mpr (.inl (e j).property)⟩) i =
        ∑ j : Fin ((N - 1) ^ 2),
          fivePointLaplacian N
            (fun q => u ⟨(e j).val, (mem_closedMesh_iff N (e j).val).mpr (.inl (e j).property)⟩ *
              (if q.val = (e j).val then 1 else 0)) (e i) := by
      simp only [Matrix.mulVec, dotProduct, A, fivePointLaplacian_const_mul]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hmul]
    linarith
  · intro ⟨hBdy, hMat⟩
    refine ⟨?_, hBdy⟩
    intro p
    have hu_decomp : u = fun q =>
        (∑ j : Fin ((N - 1) ^ 2),
          u ⟨(e j).val, (mem_closedMesh_iff N (e j).val).mpr (.inl (e j).property)⟩ *
            (if q.val = (e j).val then 1 else 0)) + b q := by
      funext q
      rcases (mem_closedMesh_iff N q.val).mp q.property with hq_int | hq_bdy
      · have hnot : q.val ∉ boundaryMesh N := interior_disjoint_boundary N q.val hq_int
        have hb0 : b q = 0 := by simp only [b, hnot, ↓reduceDIte]
        rw [hb0, add_zero, Finset.sum_eq_single (e.symm ⟨q.val, hq_int⟩)]
        · simp
        · intro j _ hj
          have hne : q.val ≠ (e j).val := fun heq =>
            hj (e.eq_symm_apply.mpr (Subtype.ext heq.symm))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hnot : q.val ∉ interiorMesh N :=
          fun hint => interior_disjoint_boundary N q.val hint hq_bdy
        have hsum0 : (∑ j : Fin ((N - 1) ^ 2),
            u ⟨(e j).val, (mem_closedMesh_iff N (e j).val).mpr (.inl (e j).property)⟩ *
              (if q.val = (e j).val then 1 else 0)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : q.val ≠ (e j).val := fun heq => hnot (heq ▸ (e j).property)
          simp [hne]
        rw [hsum0, zero_add]
        simp only [b, hq_bdy, ↓reduceDIte]
        exact hBdy ⟨q.val, hq_bdy⟩
    have hrow := congrFun hMat (e.symm p)
    rw [Equiv.apply_symm_apply] at hrow
    conv_lhs => rw [hu_decomp]
    rw [fivePointLaplacian_add, fivePointLaplacian_sum]
    have hmul : A.mulVec (fun j =>
        u ⟨(e j).val, (mem_closedMesh_iff N (e j).val).mpr (.inl (e j).property)⟩) (e.symm p) =
        ∑ j : Fin ((N - 1) ^ 2),
          fivePointLaplacian N
            (fun q => u ⟨(e j).val, (mem_closedMesh_iff N (e j).val).mpr (.inl (e j).property)⟩ *
              (if q.val = (e j).val then 1 else 0)) p := by
      simp only [Matrix.mulVec, dotProduct, A, Equiv.apply_symm_apply, fivePointLaplacian_const_mul]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hmul] at hrow
    linarith

end MathlibExt.Analysis.Numerical.FivePointLaplacian
