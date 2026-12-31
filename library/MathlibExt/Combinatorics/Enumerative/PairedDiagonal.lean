/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.HadamardProduct
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# The paired diagonal of a product in disjoint variables

For a positive number `d` of variables, take two formal power series over the complex numbers.
Renaming them into the left and right copies of `Fin d` separates their variables. The coefficient
of their product at the same exponent vector in both copies is the corresponding coefficient of
the Hadamard product.

Source: Pemantle, Wilson and Melczer, *Analytic Combinatorics in Several Variables*, 2nd ed.,
§2.4.1, Example 2.31 (not read; unverified).
-/

namespace MathlibExt.Combinatorics

open Finsupp MvPowerSeries Finset Function.Embedding

private theorem split_exponent {ι : Type*} (a b : ι →₀ ℕ) :
    embDomain inl a + embDomain inr b = a.sumElim b := by
  ext i
  cases i with
  | inl i =>
    change embDomain inl a (inl i) + embDomain inr b (Sum.inl i) = _
    rw [embDomain_apply_self, embDomain_of_notMem_range _ _ _ (by rintro ⟨x,h⟩; cases h),
      add_zero, sumElim_inl]
  | inr i =>
    change embDomain inl a (Sum.inr i) + embDomain inr b (inr i) = _
    rw [embDomain_apply_self, embDomain_of_notMem_range _ _ _ (by rintro ⟨x,h⟩; cases h),
      zero_add, sumElim_inr]

private theorem iterate {d : ℕ} (k : Fin d →₀ ℕ) (c : (Fin d →₀ ℕ) → ℂ)
    (L : List (Fin d)) (m : Fin d →₀ ℕ) :
    L.foldl (fun g i => fun v => g (v.update i (k i))) c m =
      c (L.foldr (fun i v => v.update i (k i)) m) := by
  induction L generalizing c with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, List.foldr_cons, ih]

private theorem copied {d : ℕ} (k : Fin d →₀ ℕ) (L : List (Fin d)) (j : Fin d) (hj : j ∈ L) :
    (L.foldr (fun i v => v.update i (k i)) (0 : Fin d →₀ ℕ)) j = k j := by
  induction L with
  | nil => simp at hj
  | cons i l ih =>
    rw [List.foldr_cons]
    by_cases h : j = i
    · subst j; simp
    · simp [Finsupp.update_apply, h, ih ((List.mem_cons.mp hj).resolve_left h)]

/-- **Hadamard product as a paired diagonal.** For two complex formal power series `F,G` in
`d ≥ 1` variables, the coefficient at every exponent vector `k` of `hadamardProduct d hd F G`
is the coefficient at `(k,k)` of `F(z) G(y)` in two disjoint blocks of `d` variables. The two
renamings use the left and right inclusions, and `k.sumElim k` repeats `k` on both blocks.
Equivalently, for fixed `k` in the left block, take the elementary diagonals in index order:
each step fixes one right exponent to the matching left exponent in the coefficient function.
Evaluating the remaining function at zero gives the same coefficient.

Source: Pemantle, Wilson and Melczer, *Analytic Combinatorics in Several Variables*, 2nd ed.,
§2.4.1, Example 2.31 (not read; unverified). -/
public theorem hadamard_product_paired_diagonal (d : ℕ) (hd : 1 ≤ d)
    (F G : MvPowerSeries (Fin d) ℂ) (k : Fin d →₀ ℕ) :
    let H := rename (inl : Fin d ↪ Fin d ⊕ Fin d) F * rename inr G
    let c := fun m : Fin d →₀ ℕ => coeff (k.sumElim m) H
    coeff k (hadamardProduct d hd F G) = coeff (k.sumElim k) H ∧
      coeff k (hadamardProduct d hd F G) =
        (List.finRange d).foldl (fun g i => fun m => g (m.update i (k i))) c 0 := by
  classical
  intro H c
  have he : (List.finRange d).foldr (fun i v => v.update i (k i)) (0 : Fin d →₀ ℕ) = k := by
    ext j
    exact copied k _ j (by simp)
  rw [iterate, he]
  suffices h : coeff k (hadamardProduct d hd F G) = coeff (k.sumElim k) H from ⟨h,h⟩
  unfold H
  let a : Fin d ⊕ Fin d →₀ ℕ := embDomain inl k
  let b : Fin d ⊕ Fin d →₀ ℕ := embDomain inr k
  have hab : (a,b) ∈ antidiagonal (k.sumElim k) := mem_antidiagonal.mpr (split_exponent k k)
  rw [coeff_hadamardProduct, coeff_mul, sum_eq_single_of_mem (a,b) hab]
  · exact (congrArg₂ (· * ·) (coeff_embDomain_rename inl F k)
      (coeff_embDomain_rename inr G k)).symm
  rintro ⟨x,y⟩ hxy hne
  by_cases hx : x ∈ Set.range (mapDomain (inl : Fin d ↪ Fin d ⊕ Fin d))
  · by_cases hy : y ∈ Set.range (mapDomain (inr : Fin d ↪ Fin d ⊕ Fin d))
    · obtain ⟨u,rfl⟩ := hx
      obtain ⟨v,rfl⟩ := hy
      have h := mem_antidiagonal.mp hxy
      change mapDomain (inl : Fin d ↪ Fin d ⊕ Fin d) u + mapDomain inr v = k.sumElim k at h
      rw [← embDomain_eq_mapDomain, ← embDomain_eq_mapDomain, split_exponent] at h
      have hu : u = k := by
        ext i
        simpa only [sumElim_inl] using DFunLike.congr_fun h (Sum.inl i)
      have hv : v = k := by
        ext i
        simpa only [sumElim_inr] using DFunLike.congr_fun h (Sum.inr i)
      subst u; subst v
      exact (hne (by simp only [a, b, embDomain_eq_mapDomain])).elim
    · exact mul_eq_zero_of_right _ (coeff_rename_eq_zero _ G hy)
  · exact mul_eq_zero_of_left (coeff_rename_eq_zero _ F hx) _

end MathlibExt.Combinatorics
