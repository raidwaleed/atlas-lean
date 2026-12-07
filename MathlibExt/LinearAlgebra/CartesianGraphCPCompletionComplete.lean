/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import MathlibExt.LinearAlgebra.CartesianGraphCPCompletion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cartesian-product graph regularization for CP completion

This file proves the two main results for Cartesian-product graph-regularized order-three
canonical polyadic (CP) completion:

* `cartesian_lapMatrix_and_cp_energy`: the Laplacian of the three-axis Cartesian product graph
  `Gx □ (Gy □ Gp)` is the Kronecker sum of the three axis Laplacians, and the Dirichlet energy of
  a CP fit `fit A B C` equals the sum over component pairs of three Hadamard products of factor
  Gram matrices.
* `cp_block_derivative_and_update`: exact entrywise derivatives of the half-energy and masked
  regularized objective with respect to the first factor `A`, nonnegativity and complementary
  slackness of the multiplicative update, and non-increase of the objective under a full block
  update.

## References

* Z. Li, T. Song, J. Yong and R. Kuang, *Imputation of spatially-resolved transcriptomes
  by graph-regularized tensor completion*, PLOS Computational Biology 17 (2021), e1008218,
  Proposition 1, equations (1)–(13), and S1 File.
-/

@[expose] public section

open Matrix
open scoped BigOperators Kronecker

namespace CartesianGraphCPCompletion

section BoxProductLaplacian

open Classical in
private lemma boxProd_adjMatrix {α β : Type*}
    (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) :
    (G₁ □ G₂).adjMatrix ℝ =
      G₁.adjMatrix ℝ ⊗ₖ (1 : Matrix β β ℝ) + (1 : Matrix α α ℝ) ⊗ₖ G₂.adjMatrix ℝ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [SimpleGraph.adjMatrix_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, SimpleGraph.boxProd_adj]
  by_cases ha : a₁ = a₂
  · subst ha
    by_cases hb : G₂.Adj b₁ b₂ <;> simp [hb]
  · by_cases hb : b₁ = b₂
    · subst hb
      by_cases ha' : G₁.Adj a₁ a₂ <;> simp [ha, ha']
    · simp [ha, hb]

private lemma boxProd_degree_eq {α β : Type*}
    (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) (a : α) (b : β)
    [Fintype ((G₁ □ G₂).neighborSet (a, b))] [Fintype (G₁.neighborSet a)]
    [Fintype (G₂.neighborSet b)] :
    (G₁ □ G₂).degree (a, b) = G₁.degree a + G₂.degree b := by
  classical
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]
  rw [← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨a', b'⟩, h⟩ =>
        if h1 : G₁.Adj a a' then Sum.inl ⟨a', h1⟩
        else Sum.inr ⟨b', (h.resolve_left (fun h' => h1 h'.1)).1⟩
      invFun := Sum.elim (fun ⟨a', h⟩ => ⟨(a', b), Or.inl ⟨h, rfl⟩⟩)
        (fun ⟨b', h⟩ => ⟨(a, b'), Or.inr ⟨h, rfl⟩⟩)
      left_inv := fun ⟨⟨a', b'⟩, h⟩ => by
        rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · dsimp only at h1 h2
          subst h2
          simp [h1]
        · dsimp only at h1 h2
          subst h1
          simp
      right_inv := fun s => by
        rcases s with ⟨a', h1⟩ | ⟨b', h2⟩
        · have h1' : G₁.Adj a a' := h1
          simp [h1']
        · simp }

open Classical in
private lemma three_boxProd_degMatrix {p y x : ℕ} (Gp : SimpleGraph (Fin p))
    (Gy : SimpleGraph (Fin y)) (Gx : SimpleGraph (Fin x)) :
    (Gx □ (Gy □ Gp)).degMatrix ℝ =
      Gx.degMatrix ℝ ⊗ₖ ((1 : Matrix (Fin y) (Fin y) ℝ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
      (1 : Matrix (Fin x) (Fin x) ℝ) ⊗ₖ (Gy.degMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
      (1 : Matrix (Fin x) (Fin x) ℝ) ⊗ₖ ((1 : Matrix (Fin y) (Fin y) ℝ) ⊗ₖ Gp.degMatrix ℝ) := by
  ext ⟨c₁, b₁, a₁⟩ ⟨c₂, b₂, a₂⟩
  simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c₁ = c₂
  · subst hc
    by_cases hb : b₁ = b₂
    · subst hb
      by_cases ha : a₁ = a₂
      · subst ha
        simp only [and_self, ↓reduceIte, mul_one, one_mul]
        norm_cast
        have h1 : (Gx □ (Gy □ Gp)).degree (c₁, b₁, a₁) =
            Gx.degree c₁ + (Gy □ Gp).degree (b₁, a₁) :=
          boxProd_degree_eq Gx (Gy □ Gp) c₁ (b₁, a₁)
        have h2 : (Gy □ Gp).degree (b₁, a₁) = Gy.degree b₁ + Gp.degree a₁ :=
          boxProd_degree_eq Gy Gp b₁ a₁
        convert h1.trans (by omega : Gx.degree c₁ + (Gy □ Gp).degree (b₁, a₁) =
          Gx.degree c₁ + Gy.degree b₁ + Gp.degree a₁)
      · simp [ha]
    · simp [hb]
  · simp [hc]

open Classical in
private lemma three_boxProd_adjMatrix {p y x : ℕ} (Gp : SimpleGraph (Fin p))
    (Gy : SimpleGraph (Fin y)) (Gx : SimpleGraph (Fin x)) :
    (Gx □ (Gy □ Gp)).adjMatrix ℝ =
      Gx.adjMatrix ℝ ⊗ₖ ((1 : Matrix (Fin y) (Fin y) ℝ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
      (1 : Matrix (Fin x) (Fin x) ℝ) ⊗ₖ (Gy.adjMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
      (1 : Matrix (Fin x) (Fin x) ℝ) ⊗ₖ ((1 : Matrix (Fin y) (Fin y) ℝ) ⊗ₖ Gp.adjMatrix ℝ) := by
  rw [boxProd_adjMatrix Gx (Gy □ Gp), boxProd_adjMatrix Gy Gp]
  ext ⟨c₁, b₁, a₁⟩ ⟨c₂, b₂, a₂⟩
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hc : c₁ = c₂ <;> by_cases hb : b₁ = b₂ <;> by_cases ha : a₁ = a₂ <;>
    simp [hc, hb, ha]

open Classical in
private lemma three_boxProd_lapMatrix {p y x : ℕ} (Gp : SimpleGraph (Fin p))
    (Gy : SimpleGraph (Fin y)) (Gx : SimpleGraph (Fin x)) :
    (Gx □ (Gy □ Gp)).lapMatrix ℝ =
      Gx.lapMatrix ℝ ⊗ₖ ((1 : Matrix (Fin y) (Fin y) ℝ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
      (1 : Matrix (Fin x) (Fin x) ℝ) ⊗ₖ (Gy.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
      (1 : Matrix (Fin x) (Fin x) ℝ) ⊗ₖ ((1 : Matrix (Fin y) (Fin y) ℝ) ⊗ₖ Gp.lapMatrix ℝ) := by
  simp only [SimpleGraph.lapMatrix, three_boxProd_degMatrix, three_boxProd_adjMatrix]
  ext ⟨c₁, b₁, a₁⟩ ⟨c₂, b₂, a₂⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
  ring

end BoxProductLaplacian

section BilinearIdentities

variable {p y x r : ℕ}

/-- General bilinear Kronecker identity for CP fits:
`(fit U B C) ⬝ᵥ ((Kx ⊗ₖ (Ky ⊗ₖ Kp)) *ᵥ (fit V B C))` equals the sum over component pairs `(s, t)`
of `(Uᵀ * (Kp * V)) s t * (Bᵀ * (Ky * B)) s t * (Cᵀ * (Kx * C)) s t`. -/
private lemma fit_dot_kronecker_mulVec (Kx : Matrix (Fin x) (Fin x) ℝ)
    (Ky : Matrix (Fin y) (Fin y) ℝ) (Kp : Matrix (Fin p) (Fin p) ℝ)
    (U V : Factor p r) (B : Factor y r) (C : Factor x r) :
    fit U B C ⬝ᵥ ((Kx ⊗ₖ (Ky ⊗ₖ Kp)) *ᵥ fit V B C) =
      ∑ s : Fin r, ∑ t : Fin r,
        (Uᵀ * (Kp * V)) s t * (Bᵀ * (Ky * B)) s t * (Cᵀ * (Kx * C)) s t := by
  have hL : fit U B C ⬝ᵥ ((Kx ⊗ₖ (Ky ⊗ₖ Kp)) *ᵥ fit V B C) =
      ∑ s : Fin r, ∑ t : Fin r,
        ∑ c₁ : Fin x, ∑ c₂ : Fin x, ∑ b₁ : Fin y, ∑ b₂ : Fin y, ∑ a₁ : Fin p, ∑ a₂ : Fin p,
          (U a₁ s * Kp a₁ a₂ * V a₂ t) * (B b₁ s * Ky b₁ b₂ * B b₂ t) *
            (C c₁ s * Kx c₁ c₂ * C c₂ t) := by
    simp only [dotProduct, Matrix.mulVec, fit, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type]
    -- Pull `∑ s` out of the left factor and `∑ t` out of the right factor:
    have h1 : ∀ c₁ b₁ a₁,
        (∑ s, U a₁ s * B b₁ s * C c₁ s) *
          (∑ c₂, ∑ b₂, ∑ a₂, Kx c₁ c₂ * (Ky b₁ b₂ * Kp a₁ a₂) *
            ∑ t, V a₂ t * B b₂ t * C c₂ t) =
        ∑ s, ∑ t, ∑ c₂, ∑ b₂, ∑ a₂,
          (U a₁ s * Kp a₁ a₂ * V a₂ t) * (B b₁ s * Ky b₁ b₂ * B b₂ t) *
            (C c₁ s * Kx c₁ c₂ * C c₂ t) := by
      intro c₁ b₁ a₁
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp_rw [Finset.mul_sum]
      trans ∑ c₂, ∑ b₂, ∑ t, ∑ a₂,
          (U a₁ s * Kp a₁ a₂ * V a₂ t) * (B b₁ s * Ky b₁ b₂ * B b₂ t) *
            (C c₁ s * Kx c₁ c₂ * C c₂ t)
      · refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a₂ _ => by ring
      · trans ∑ c₂, ∑ t, ∑ b₂, ∑ a₂,
            (U a₁ s * Kp a₁ a₂ * V a₂ t) * (B b₁ s * Ky b₁ b₂ * B b₂ t) *
              (C c₁ s * Kx c₁ c₂ * C c₂ t)
        · refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_comm
        · exact Finset.sum_comm
    simp_rw [h1]
    -- Move `∑ s, ∑ t` to the outside:
    trans ∑ c₁, ∑ b₁, ∑ s, ∑ a₁, ∑ t, ∑ c₂, ∑ b₂, ∑ a₂,
        (U a₁ s * Kp a₁ a₂ * V a₂ t) * (B b₁ s * Ky b₁ b₂ * B b₂ t) *
          (C c₁ s * Kx c₁ c₂ * C c₂ t)
    · refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
    · trans ∑ c₁, ∑ s, ∑ b₁, ∑ a₁, ∑ t, ∑ c₂, ∑ b₂, ∑ a₂,
          (U a₁ s * Kp a₁ a₂ * V a₂ t) * (B b₁ s * Ky b₁ b₂ * B b₂ t) *
            (C c₁ s * Kx c₁ c₂ * C c₂ t)
      · refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        trans ∑ c₁, ∑ b₁, ∑ t, ∑ a₁, ∑ c₂, ∑ b₂, ∑ a₂,
            (U a₁ s * Kp a₁ a₂ * V a₂ t) * (B b₁ s * Ky b₁ b₂ * B b₂ t) *
              (C c₁ s * Kx c₁ c₂ * C c₂ t)
        · refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
        · trans ∑ c₁, ∑ t, ∑ b₁, ∑ a₁, ∑ c₂, ∑ b₂, ∑ a₂,
              (U a₁ s * Kp a₁ a₂ * V a₂ t) * (B b₁ s * Ky b₁ b₂ * B b₂ t) *
                (C c₁ s * Kx c₁ c₂ * C c₂ t)
          · refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c₁ _ => ?_
            trans ∑ b₁, ∑ c₂, ∑ a₁, ∑ b₂, ∑ a₂,
                (U a₁ s * Kp a₁ a₂ * V a₂ t) * (B b₁ s * Ky b₁ b₂ * B b₂ t) *
                  (C c₁ s * Kx c₁ c₂ * C c₂ t)
            · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun b₁ _ =>
                Finset.sum_comm
  rw [hL]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  have hfac : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (X Y : Factor n r),
      (Xᵀ * (M * Y)) s t = ∑ i : Fin n, ∑ j : Fin n, X i s * M i j * Y j t := by
    intro n M X Y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hfac p Kp U V, hfac y Ky B B, hfac x Kx C C]
  simp only [Finset.sum_mul, Finset.mul_sum]

/-- Bilinear form of a Kronecker sum of three symmetric matrices expressed via `graphPart`. -/
private lemma fit_dot_kronecker_sum_eq_sum_graphPart
    (Kp : Matrix (Fin p) (Fin p) ℝ) (Ky : Matrix (Fin y) (Fin y) ℝ)
    (Kx : Matrix (Fin x) (Fin x) ℝ)
    (hKy : Ky.IsSymm) (hKx : Kx.IsSymm)
    (U A : Factor p r) (B : Factor y r) (C : Factor x r) :
    let Φy := Bᵀ * B
    let Φx := Cᵀ * C
    let graphPart :=
      A * (Φx ⊙ (Bᵀ * (Ky * B)) + Φy ⊙ (Cᵀ * (Kx * C))) + (Kp * A) * (Φx ⊙ Φy)
    fit U B C ⬝ᵥ
        ((Kx ⊗ₖ ((1 : Matrix (Fin y) (Fin y) ℝ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
          (1 : Matrix (Fin x) (Fin x) ℝ) ⊗ₖ (Ky ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) +
          (1 : Matrix (Fin x) (Fin x) ℝ) ⊗ₖ ((1 : Matrix (Fin y) (Fin y) ℝ) ⊗ₖ Kp)) *ᵥ
          fit A B C) =
      ∑ a : Fin p, ∑ k : Fin r, U a k * graphPart a k := by
  intro Φy Φx graphPart
  simp only [Matrix.add_mulVec, dotProduct_add]
  rw [fit_dot_kronecker_mulVec Kx 1 1 U A B C,
    fit_dot_kronecker_mulVec 1 Ky 1 U A B C,
    fit_dot_kronecker_mulVec 1 1 Kp U A B C]
  simp only [Matrix.one_mul]
  have hΦy_symm : ∀ s t, Φy s t = Φy t s := fun s t => by
    have := congrFun (congrFun (Matrix.transpose_mul Bᵀ B) t) s
    simpa [Φy] using this
  have hΦx_symm : ∀ s t, Φx s t = Φx t s := fun s t => by
    have := congrFun (congrFun (Matrix.transpose_mul Cᵀ C) t) s
    simpa [Φx] using this
  have hΘy_symm : ∀ s t, (Bᵀ * (Ky * B)) s t = (Bᵀ * (Ky * B)) t s := fun s t => by
    have h1 : (Bᵀ * (Ky * B))ᵀ = Bᵀ * (Ky * B) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hKy.eq, Matrix.mul_assoc]
    exact (congrFun (congrFun h1 s) t).symm
  have hΘx_symm : ∀ s t, (Cᵀ * (Kx * C)) s t = (Cᵀ * (Kx * C)) t s := fun s t => by
    have h1 : (Cᵀ * (Kx * C))ᵀ = Cᵀ * (Kx * C) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hKx.eq, Matrix.mul_assoc]
    exact (congrFun (congrFun h1 s) t).symm
  have hterm : ∀ (X : Factor p r) (M : Matrix (Fin r) (Fin r) ℝ),
      (∀ s t, M s t = M t s) →
      ∑ s : Fin r, ∑ t : Fin r, (Uᵀ * X) s t * M s t =
        ∑ a : Fin p, ∑ k : Fin r, U a k * (X * M) a k := by
    intro X M hM
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    trans ∑ s, ∑ a, ∑ t, U a s * X a t * M s t
    · refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun t _ => ?_
      rw [hM k t]; ring
  have h1 : ∑ s, ∑ t, (Uᵀ * A) s t * Φy s t * (Cᵀ * (Kx * C)) s t =
      ∑ a, ∑ k, U a k * (A * (Φy ⊙ (Cᵀ * (Kx * C)))) a k := by
    rw [← hterm A (Φy ⊙ (Cᵀ * (Kx * C))) (fun s t => by
      simp [Matrix.hadamard_apply, hΦy_symm s t, hΘx_symm s t])]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    simp [Matrix.hadamard_apply]; ring
  have h2 : ∑ s, ∑ t, (Uᵀ * A) s t * (Bᵀ * (Ky * B)) s t * Φx s t =
      ∑ a, ∑ k, U a k * (A * (Φx ⊙ (Bᵀ * (Ky * B)))) a k := by
    rw [← hterm A (Φx ⊙ (Bᵀ * (Ky * B))) (fun s t => by
      simp [Matrix.hadamard_apply, hΦx_symm s t, hΘy_symm s t])]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    simp [Matrix.hadamard_apply]; ring
  have h3 : ∑ s, ∑ t, (Uᵀ * (Kp * A)) s t * Φy s t * Φx s t =
      ∑ a, ∑ k, U a k * ((Kp * A) * (Φx ⊙ Φy)) a k := by
    rw [← hterm (Kp * A) (Φx ⊙ Φy) (fun s t => by
      simp [Matrix.hadamard_apply, hΦx_symm s t, hΦy_symm s t])]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    simp [Matrix.hadamard_apply]; ring
  rw [h1, h2, h3]
  simp only [graphPart, Matrix.mul_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  ring

end BilinearIdentities

section MainTheorems

variable {p y x r : ℕ}

open Classical in
/-- For finite simple graphs on all three axes, the Cartesian product Laplacian is a Kronecker
sum, and the Dirichlet energy of a CP fit is a sum over *pairs of components* of three Hadamard
products of factor Grams; cross-component terms are retained. These identities of the
regularizer do not require nonnegativity of the factors. The source's two path axes are an
instance. -/
public theorem cartesian_lapMatrix_and_cp_energy (Gp : SimpleGraph (Fin p))
    (Gy : SimpleGraph (Fin y)) (Gx : SimpleGraph (Fin x))
    (A : Factor p r) (B : Factor y r) (C : Factor x r) :
    let G := Gx □ (Gy □ Gp)
    let Lx := Gx.lapMatrix ℝ
    let Ly := Gy.lapMatrix ℝ
    let Lp := Gp.lapMatrix ℝ
    let Ix : Matrix (Fin x) (Fin x) ℝ := 1
    let Iy : Matrix (Fin y) (Fin y) ℝ := 1
    let Ip : Matrix (Fin p) (Fin p) ℝ := 1
    let Φp := Aᵀ * A
    let Φy := Bᵀ * B
    let Φx := Cᵀ * C
    let Θp := Aᵀ * (Lp * A)
    let Θy := Bᵀ * (Ly * B)
    let Θx := Cᵀ * (Lx * C)
    let z := fit A B C
    G.lapMatrix ℝ = Lx ⊗ₖ (Iy ⊗ₖ Ip) + Ix ⊗ₖ (Ly ⊗ₖ Ip) + Ix ⊗ₖ (Iy ⊗ₖ Lp) ∧
      energy G z = ∑ s, ∑ t, (Θp ⊙ Φy ⊙ Φx + Φp ⊙ Θy ⊙ Φx + Φp ⊙ Φy ⊙ Θx) s t := by
  intro G Lx Ly Lp Ix Iy Ip Φp Φy Φx Θp Θy Θx z
  have hlap : G.lapMatrix ℝ = Lx ⊗ₖ (Iy ⊗ₖ Ip) + Ix ⊗ₖ (Ly ⊗ₖ Ip) + Ix ⊗ₖ (Iy ⊗ₖ Lp) :=
    three_boxProd_lapMatrix Gp Gy Gx
  refine ⟨hlap, ?_⟩
  rw [energy, hlap]
  simp only [Matrix.add_mulVec, dotProduct_add]
  rw [fit_dot_kronecker_mulVec Lx Iy Ip A A B C,
    fit_dot_kronecker_mulVec Ix Ly Ip A A B C,
    fit_dot_kronecker_mulVec Ix Iy Lp A A B C]
  simp only [Ix, Iy, Ip, Matrix.one_mul, Matrix.add_apply, Matrix.hadamard_apply,
    Finset.sum_add_distrib]
  ring

private lemma fit_add (U V : Factor p r) (B : Factor y r) (C : Factor x r) :
    fit (U + V) B C = fit U B C + fit V B C := by
  ext u
  simp only [fit, Matrix.add_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma fit_smul (t : ℝ) (U : Factor p r) (B : Factor y r) (C : Factor x r) :
    fit (t • U) B C = t • fit U B C := by
  ext u
  simp only [fit, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Weighted Cauchy–Schwarz inequality: for nonnegative weights `w : ι → ℝ`,
`(∑ k, w k * v k) ^ 2 ≤ (∑ k, w k) * (∑ k, w k * (v k) ^ 2)`. -/
private lemma sq_sum_mul_le {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) :
    (∑ k ∈ s, w k * v k) ^ 2 ≤ (∑ k ∈ s, w k) * (∑ k ∈ s, w k * (v k) ^ 2) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * (v i - v j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (sq_nonneg _)
  have hexp : ∑ i ∈ s, ∑ j ∈ s, w i * w j * (v i - v j) ^ 2 =
      2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * (v i) ^ 2) - (∑ i ∈ s, w i * v i) ^ 2) := by
    have hterm : ∀ i j, w i * w j * (v i - v j) ^ 2 =
        w j * (w i * (v i) ^ 2) - 2 * ((w i * v i) * (w j * v j)) + w i * (w j * (v j) ^ 2) :=
      fun i j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ha : ∑ i ∈ s, ∑ j ∈ s, w j * (w i * v i ^ 2) =
        (∑ i ∈ s, w i) * ∑ i ∈ s, w i * v i ^ 2 := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hb : ∑ i ∈ s, ∑ j ∈ s, 2 * (w i * v i * (w j * v j)) =
        2 * (∑ i ∈ s, w i * v i) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hc : ∑ i ∈ s, ∑ j ∈ s, w i * (w j * v j ^ 2) =
        (∑ i ∈ s, w i) * ∑ i ∈ s, w i * v i ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    linarith [ha, hb, hc]
  linarith

private lemma hasDerivAt_quad (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun t : ℝ => c₀ + c₁ * t + c₂ * t ^ 2) c₁ 0 := by
  have h1 : HasDerivAt (fun t : ℝ => c₀ + c₁ * t + c₂ * t ^ 2)
      (0 + c₁ * 1 + c₂ * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    ((hasDerivAt_const (0 : ℝ) c₀).add ((hasDerivAt_id (0 : ℝ)).const_mul c₁)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c₂)
  convert h1 using 1
  norm_num

open Classical in
/-- Energy is at most twice the degree quadratic form:
`energy G v ≤ 2 * (v ⬝ᵥ (G.degMatrix ℝ *ᵥ v))`. -/
private lemma energy_le_two_mul_degForm (G : SimpleGraph (Vertex p y x)) (v : Vertex p y x → ℝ) :
    energy G v ≤ 2 * (v ⬝ᵥ (G.degMatrix ℝ *ᵥ v)) := by
  rw [energy_eq_sum_adj]
  have hstep : ∑ u, ∑ w, (if G.Adj u w then (v u - v w) ^ 2 else 0) ≤
      ∑ u, ∑ w, (if G.Adj u w then 2 * ((v u) ^ 2 + (v w) ^ 2) else 0) := by
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · nlinarith [sq_nonneg (v u + v w)]
    · exact le_rfl
  have hsum : ∑ u, ∑ w, (if G.Adj u w then 2 * ((v u) ^ 2 + (v w) ^ 2) else 0) =
      4 * (v ⬝ᵥ (G.degMatrix ℝ *ᵥ v)) := by
    have h1 : ∀ u w, (if G.Adj u w then 2 * ((v u) ^ 2 + (v w) ^ 2) else 0) =
        (if G.Adj u w then 2 * (v u) ^ 2 else 0) + (if G.Adj u w then 2 * (v w) ^ 2 else 0) := by
      intro u w; split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib]
    have hsym : ∑ u, ∑ w, (if G.Adj u w then 2 * (v w) ^ 2 else 0) =
        ∑ u, ∑ w, (if G.Adj u w then 2 * (v u) ^ 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      rw [G.adj_comm]
    rw [hsym]
    have hdeg : ∀ u, ∑ w, (if G.Adj u w then 2 * (v u) ^ 2 else 0) =
        2 * (G.degree u : ℝ) * (v u) ^ 2 := by
      intro u
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun w => G.Adj u w).card = G.degree u := by
        rw [SimpleGraph.degree]
        congr 1
        ext w
        simp [SimpleGraph.mem_neighborFinset]
      rw [hcard]; ring
    simp_rw [hdeg]
    have hquad : v ⬝ᵥ (G.degMatrix ℝ *ᵥ v) = ∑ u, (G.degree u : ℝ) * (v u) ^ 2 := by
      simp only [dotProduct, SimpleGraph.degMatrix, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hquad, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  linarith

open Classical in
/-- Fix two CP factors and update the remaining factor. The two derivatives are those of the
actual half-energy and masked regularized objective along a single matrix entry. Their formulas
use only the individual graphs, factor matrices and observed entries. In particular the positive
and negative terms come from the degree and adjacency matrices, respectively, not from taking
the positive and negative parts of the *already subtracted* gradient.

For nonnegative inputs the ratio, where its denominator is positive, stays nonnegative. A fixed
entry is exactly one satisfying complementary slackness; this does not assert dual feasibility
at a zero entry. Updating a whole block with defined ratios cannot increase the objective when
the other two factors are held fixed. The updated axis is arbitrary: permuting the data, mask,
graphs and factors together gives the other two block rules. No ratio at zero denominator or
convergence of the factors is specified. -/
public theorem cp_block_derivative_and_update (Gp : SimpleGraph (Fin p))
    (Gy : SimpleGraph (Fin y)) (Gx : SimpleGraph (Fin x)) (Ω : Finset (Vertex p y x))
    (T : Vertex p y x → ℝ) (A : Factor p r) (B : Factor y r) (C : Factor x r) (μ : ℝ) :
    let z := fit A B C
    let J₂ (U : Factor p r) := energy (Gx □ (Gy □ Gp)) (fit U B C) / 2
    let J (U : Factor p r) := objective Gp Gy Gx Ω T μ U B C
    let Φy := Bᵀ * B
    let Φx := Cᵀ * C
    let graphPart (Kp : Matrix (Fin p) (Fin p) ℝ) (Ky : Matrix (Fin y) (Fin y) ℝ)
        (Kx : Matrix (Fin x) (Fin x) ℝ) :=
      A * (Φx ⊙ (Bᵀ * (Ky * B)) + Φy ⊙ (Cᵀ * (Kx * C))) + (Kp * A) * (Φx ⊙ Φy)
    let dataPart (v : Vertex p y x → ℝ) : Factor p r := Matrix.of fun a k =>
      ∑ u ∈ Ω, if u.2.2 = a then v u * C u.1 k * B u.2.1 k else 0
    let regGrad := graphPart (Gp.lapMatrix ℝ) (Gy.lapMatrix ℝ) (Gx.lapMatrix ℝ)
    let posPart := dataPart z + μ • graphPart (Gp.degMatrix ℝ) (Gy.degMatrix ℝ) (Gx.degMatrix ℝ)
    let negPart := dataPart T + μ • graphPart (Gp.adjMatrix ℝ) (Gy.adjMatrix ℝ) (Gx.adjMatrix ℝ)
    let step : Factor p r := Matrix.of fun a k => A a k * negPart a k / posPart a k
    (∀ a k, HasDerivAt (fun t : ℝ => J₂ (A + Matrix.single a k t)) (regGrad a k) 0) ∧
      (∀ a k, HasDerivAt (fun t : ℝ => J (A + Matrix.single a k t))
        (posPart a k - negPart a k) 0) ∧
      (0 ≤ μ → (∀ u ∈ Ω, 0 ≤ T u) → (∀ a k, 0 ≤ A a k) → (∀ b k, 0 ≤ B b k) →
        (∀ c k, 0 ≤ C c k) →
        (∀ u, 0 ≤ z u) ∧ (∀ a k, 0 ≤ posPart a k ∧ 0 ≤ negPart a k) ∧
        (∀ a k, 0 < posPart a k → 0 ≤ step a k ∧
          (step a k = A a k ↔ A a k * deriv (fun t : ℝ => J (A + Matrix.single a k t)) 0 = 0)) ∧
        ((∀ a k, 0 < posPart a k) → J step ≤ J A)) := by
  intro z J₂ J Φy Φx graphPart dataPart regGrad posPart negPart step
  let G := Gx □ (Gy □ Gp)
  -- Helper: quadratic expansion of `J₂ (A + Δ) - J₂ A` for any perturbation `Δ : Factor p r`:
  have hJ₂_quad : ∀ Δ : Factor p r,
      J₂ (A + Δ) = J₂ A + (∑ a, ∑ k, Δ a k * regGrad a k) + J₂ Δ := by
    intro Δ
    have hfit : fit (A + Δ) B C = z + fit Δ B C := fit_add A Δ B C
    have hsym : (G.lapMatrix ℝ).IsSymm := G.isSymm_lapMatrix ℝ
    have hcross : z ⬝ᵥ (G.lapMatrix ℝ *ᵥ fit Δ B C) =
        fit Δ B C ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm]
    have hlin : fit Δ B C ⬝ᵥ (G.lapMatrix ℝ *ᵥ z) = ∑ a, ∑ k, Δ a k * regGrad a k := by
      dsimp only [G]
      rw [three_boxProd_lapMatrix Gp Gy Gx]
      exact fit_dot_kronecker_sum_eq_sum_graphPart (Gp.lapMatrix ℝ) (Gy.lapMatrix ℝ)
        (Gx.lapMatrix ℝ) (Gy.isSymm_lapMatrix ℝ) (Gx.isSymm_lapMatrix ℝ) Δ A B C
    dsimp only [J₂]
    change energy G (fit (A + Δ) B C) / 2 =
      energy G z / 2 + (∑ a, ∑ k, Δ a k * regGrad a k) + energy G (fit Δ B C) / 2
    rw [energy, energy, energy, hfit]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    linarith [hcross, hlin]
  -- Helper: quadratic expansion of `dataLoss Ω T (fit (A + Δ) B C)`:
  have hdata_lin : ∀ (v : Vertex p y x → ℝ) (Δ : Factor p r),
      ∑ u ∈ Ω, v u * fit Δ B C u = ∑ a, ∑ k, Δ a k * dataPart v a k := by
    intro v Δ
    have h1 : ∀ u, v u * fit Δ B C u =
        ∑ a : Fin p, ∑ k : Fin r,
          Δ a k * (if u.2.2 = a then v u * C u.1 k * B u.2.1 k else 0) := by
      intro u
      simp only [fit, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single u.2.2]
      · simp only [↓reduceIte]; ring
      · intro a _ ha; simp [ha.symm]
      · intro hu; exact absurd (Finset.mem_univ u.2.2) hu
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [dataPart, Finset.mul_sum]
  have hdata_quad : ∀ Δ : Factor p r,
      dataLoss Ω T (fit (A + Δ) B C) = dataLoss Ω T z +
        (∑ a, ∑ k, Δ a k * (dataPart z a k - dataPart T a k)) +
        (∑ u ∈ Ω, (fit Δ B C u) ^ 2) / 2 := by
    intro Δ
    simp only [dataLoss, fit_add, Pi.add_apply]
    have hexp : ∀ u ∈ Ω, (T u - (z u + fit Δ B C u)) ^ 2 =
        (T u - z u) ^ 2 + 2 * (z u * fit Δ B C u - T u * fit Δ B C u) + (fit Δ B C u) ^ 2 := by
      intro u _; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hdata_lin z Δ, hdata_lin T Δ]
    have hsub : ∑ a, ∑ k, Δ a k * dataPart z a k - ∑ a, ∑ k, Δ a k * dataPart T a k =
        ∑ a, ∑ k, Δ a k * (dataPart z a k - dataPart T a k) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    ring
  -- Helper: `regGrad = graphPart deg - graphPart adj`, hence `posPart - negPart`:
  have hreg_eq : regGrad =
      graphPart (Gp.degMatrix ℝ) (Gy.degMatrix ℝ) (Gx.degMatrix ℝ) -
      graphPart (Gp.adjMatrix ℝ) (Gy.adjMatrix ℝ) (Gx.adjMatrix ℝ) := by
    ext a k
    simp only [regGrad, graphPart, SimpleGraph.lapMatrix, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.hadamard_apply, mul_sub, sub_mul, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hgrad_eq : ∀ a k,
      dataPart z a k - dataPart T a k + μ * regGrad a k = posPart a k - negPart a k := by
    intro a k
    rw [hreg_eq]
    simp only [posPart, negPart, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul]
    ring
  -- Part 1: `HasDerivAt` for `J₂`:
  have hderiv_J₂ : ∀ a k,
      HasDerivAt (fun t : ℝ => J₂ (A + Matrix.single a k t)) (regGrad a k) 0 := by
    intro a k
    have hfun : (fun t : ℝ => J₂ (A + Matrix.single a k t)) =
        fun t : ℝ => J₂ A + regGrad a k * t + J₂ (Matrix.single a k 1) * t ^ 2 := by
      ext t
      have hsingle : Matrix.single a k t = t • Matrix.single a k (1 : ℝ) := by
        ext i j; by_cases hi : i = a <;> by_cases hj : j = k <;>
          simp [Matrix.single, hi, hj]
      rw [hJ₂_quad (Matrix.single a k t), hsingle]
      have hsum : ∑ i, ∑ j, (t • Matrix.single a k (1 : ℝ)) i j * regGrad i j =
          regGrad a k * t := by
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single k]
          · simp [mul_comm]
          · intro j _ hjk; simp [hjk.symm]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · intro i _ hia
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [hia.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hquad : J₂ (t • Matrix.single a k (1 : ℝ)) = J₂ (Matrix.single a k 1) * t ^ 2 := by
        dsimp only [J₂]
        rw [energy, energy, fit_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, smul_eq_mul]
        ring
      rw [hsum, hquad]
    rw [hfun]
    exact hasDerivAt_quad (J₂ A) (regGrad a k) (J₂ (Matrix.single a k 1))
  -- Part 2: `HasDerivAt` for `J`:
  have hderiv_J : ∀ a k,
      HasDerivAt (fun t : ℝ => J (A + Matrix.single a k t)) (posPart a k - negPart a k) 0 := by
    intro a k
    have hfun : (fun t : ℝ => J (A + Matrix.single a k t)) =
        fun t : ℝ =>
          dataLoss Ω T z + (dataPart z a k - dataPart T a k) * t +
            ((∑ u ∈ Ω, (fit (Matrix.single a k 1) B C u) ^ 2) / 2) * t ^ 2 +
            μ * J₂ (A + Matrix.single a k t) := by
      ext t
      dsimp only [J, objective, J₂]
      rw [hdata_quad (Matrix.single a k t)]
      have hsingle : Matrix.single a k t = t • Matrix.single a k (1 : ℝ) := by
        ext i j; by_cases hi : i = a <;> by_cases hj : j = k <;>
          simp [Matrix.single, hi, hj]
      rw [hsingle]
      have hsum : ∑ i, ∑ j,
          (t • Matrix.single a k (1 : ℝ)) i j * (dataPart z i j - dataPart T i j) =
          (dataPart z a k - dataPart T a k) * t := by
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single k]
          · simp [mul_comm]
          · intro j _ hjk; simp [hjk.symm]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · intro i _ hia
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [hia.symm]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hq : (∑ u ∈ Ω, (fit (t • Matrix.single a k (1 : ℝ)) B C u) ^ 2) / 2 =
          ((∑ u ∈ Ω, (fit (Matrix.single a k 1) B C u) ^ 2) / 2) * t ^ 2 := by
        simp only [fit_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        ring
      rw [hsum, hq]
    rw [hfun]
    have h1 := (hasDerivAt_quad (dataLoss Ω T z) (dataPart z a k - dataPart T a k)
      ((∑ u ∈ Ω, (fit (Matrix.single a k 1) B C u) ^ 2) / 2)).add
      ((hderiv_J₂ a k).const_mul μ)
    convert h1 using 1
    exact (hgrad_eq a k).symm
  refine ⟨hderiv_J₂, hderiv_J, ?_⟩
  -- Part 3: Nonnegativity, complementary slackness, and block-update monotonicity:
  intro hμ hT hA hB hC
  have hz_nn : ∀ u, 0 ≤ z u := fun u =>
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hA _ _) (hB _ _)) (hC _ _)
  have hgraph_nn : ∀ (Kp : Matrix (Fin p) (Fin p) ℝ) (Ky : Matrix (Fin y) (Fin y) ℝ)
      (Kx : Matrix (Fin x) (Fin x) ℝ),
      (∀ i j, 0 ≤ Kp i j) → (∀ i j, 0 ≤ Ky i j) → (∀ i j, 0 ≤ Kx i j) →
      ∀ a k, 0 ≤ graphPart Kp Ky Kx a k := by
    intro Kp Ky Kx hKp hKy hKx a k
    have hΦy_nn : ∀ s t, 0 ≤ Φy s t := fun s t => by
      simp only [Φy, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun b _ => mul_nonneg (hB _ _) (hB _ _)
    have hΦx_nn : ∀ s t, 0 ≤ Φx s t := fun s t => by
      simp only [Φx, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (hC _ _) (hC _ _)
    have hKyB_nn : ∀ b t, 0 ≤ (Ky * B) b t := fun b t => by
      simp only [Matrix.mul_apply]
      exact Finset.sum_nonneg fun b' _ => mul_nonneg (hKy _ _) (hB _ _)
    have hKxC_nn : ∀ c t, 0 ≤ (Kx * C) c t := fun c t => by
      simp only [Matrix.mul_apply]
      exact Finset.sum_nonneg fun c' _ => mul_nonneg (hKx _ _) (hC _ _)
    have hKpA_nn : ∀ a' t, 0 ≤ (Kp * A) a' t := fun a' t => by
      simp only [Matrix.mul_apply]
      exact Finset.sum_nonneg fun a'' _ => mul_nonneg (hKp _ _) (hA _ _)
    have hBKyB_nn : ∀ s t, 0 ≤ (Bᵀ * (Ky * B)) s t := fun s t => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun b _ => mul_nonneg (hB _ _) (hKyB_nn _ _)
    have hCKxC_nn : ∀ s t, 0 ≤ (Cᵀ * (Kx * C)) s t := fun s t => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (hC _ _) (hKxC_nn _ _)
    simp only [graphPart, Matrix.add_apply, Matrix.mul_apply, Matrix.hadamard_apply]
    refine add_nonneg (Finset.sum_nonneg fun t _ => mul_nonneg (hA _ _) (add_nonneg
      (mul_nonneg (hΦx_nn _ _) (hBKyB_nn _ _)) (mul_nonneg (hΦy_nn _ _) (hCKxC_nn _ _))))
      (Finset.sum_nonneg fun t _ => mul_nonneg (hKpA_nn _ _)
        (mul_nonneg (hΦx_nn _ _) (hΦy_nn _ _)))
  have hdeg_nn : ∀ {n : ℕ} (H : SimpleGraph (Fin n)) (i j : Fin n),
      0 ≤ H.degMatrix ℝ i j := fun H i j => by
    simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply]
    split_ifs
    · positivity
    · exact le_rfl
  have hadj_nn : ∀ {n : ℕ} (H : SimpleGraph (Fin n)) (i j : Fin n),
      0 ≤ H.adjMatrix ℝ i j := fun H i j => by
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hdata_nn : ∀ (v : Vertex p y x → ℝ), (∀ u ∈ Ω, 0 ≤ v u) →
      ∀ a k, 0 ≤ dataPart v a k := fun v hv a k => by
    simp only [dataPart, Matrix.of_apply]
    refine Finset.sum_nonneg fun u hu => ?_
    split_ifs
    · exact mul_nonneg (mul_nonneg (hv u hu) (hC _ _)) (hB _ _)
    · exact le_rfl
  have hpos_neg_nn : ∀ a k, 0 ≤ posPart a k ∧ 0 ≤ negPart a k := fun a k => by
    refine ⟨add_nonneg (hdata_nn z (fun u _ => hz_nn u) a k)
      (mul_nonneg hμ (hgraph_nn _ _ _ (hdeg_nn Gp) (hdeg_nn Gy) (hdeg_nn Gx) a k)),
      add_nonneg (hdata_nn T hT a k)
      (mul_nonneg hμ (hgraph_nn _ _ _ (hadj_nn Gp) (hadj_nn Gy) (hadj_nn Gx) a k))⟩
  refine ⟨hz_nn, hpos_neg_nn, ?_, ?_⟩
  · intro a k hpos
    refine ⟨div_nonneg (mul_nonneg (hA a k) (hpos_neg_nn a k).2) hpos.le, ?_⟩
    rw [(hderiv_J a k).deriv]
    simp only [step, Matrix.of_apply]
    rw [div_eq_iff hpos.ne']
    constructor
    · intro heq; linarith
    · intro h0; linarith
  · -- Block-update monotonicity `J step ≤ J A`:
    intro hpos_all
    let lam : Factor p r := Matrix.of fun a k => (negPart a k - posPart a k) / posPart a k
    let Δ : Factor p r := Matrix.of fun a k => A a k * lam a k
    have hstep_eq : step = A + Δ := by
      ext a k
      have hp : posPart a k ≠ 0 := (hpos_all a k).ne'
      simp only [step, Δ, lam, Matrix.add_apply, Matrix.of_apply]
      field_simp [hp]
      ring
    -- Expand `J step - J A` via the exact quadratic formulas:
    have hJ_diff : J step - J A =
        (∑ a, ∑ k, Δ a k * (posPart a k - negPart a k)) +
        (∑ u ∈ Ω, (fit Δ B C u) ^ 2) / 2 + μ * (energy G (fit Δ B C) / 2) := by
      rw [hstep_eq]
      dsimp only [J, objective]
      rw [hdata_quad Δ, show energy G (fit (A + Δ) B C) / 2 = J₂ (A + Δ) from rfl,
        hJ₂_quad Δ]
      dsimp only [J₂]
      have hcomb : (∑ a, ∑ k, Δ a k * (dataPart z a k - dataPart T a k)) +
          μ * ∑ a, ∑ k, Δ a k * regGrad a k =
          ∑ a, ∑ k, Δ a k * (posPart a k - negPart a k) := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
        have hg := hgrad_eq a k
        linear_combination Δ a k * hg
      linarith
    -- First-order term equals `-∑ a, ∑ k, posPart a k * A a k * (lam a k) ^ 2`:
    have hfirst : ∑ a, ∑ k, Δ a k * (posPart a k - negPart a k) =
        -∑ a, ∑ k, posPart a k * A a k * (lam a k) ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hp : posPart a k ≠ 0 := (hpos_all a k).ne'
      simp only [Δ, lam, Matrix.of_apply]
      field_simp [hp]
      ring
    -- Pointwise weighted Cauchy–Schwarz on `fit Δ B C u`:
    let U₂ : Factor p r := Matrix.of fun a k => A a k * (lam a k) ^ 2
    have hcs_pt : ∀ u : Vertex p y x, (fit Δ B C u) ^ 2 ≤ z u * fit U₂ B C u := by
      intro u
      have h1 : fit Δ B C u = ∑ k : Fin r, (A u.2.2 k * B u.2.1 k * C u.1 k) * lam u.2.2 k := by
        simp only [fit, Δ, Matrix.of_apply]
        refine Finset.sum_congr rfl fun k _ => by ring
      have h2 : fit U₂ B C u =
          ∑ k : Fin r, (A u.2.2 k * B u.2.1 k * C u.1 k) * (lam u.2.2 k) ^ 2 := by
        simp only [fit, U₂, Matrix.of_apply]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2]
      exact sq_sum_mul_le Finset.univ (fun k => A u.2.2 k * B u.2.1 k * C u.1 k)
        (fun k => lam u.2.2 k) (fun k _ => mul_nonneg (mul_nonneg (hA _ _) (hB _ _)) (hC _ _))
    -- Data quadratic bound:
    have hdata_bd : (∑ u ∈ Ω, (fit Δ B C u) ^ 2) / 2 ≤
        ∑ a, ∑ k, dataPart z a k * A a k * (lam a k) ^ 2 := by
      have h1 : ∑ u ∈ Ω, (fit Δ B C u) ^ 2 ≤ ∑ u ∈ Ω, z u * fit U₂ B C u :=
        Finset.sum_le_sum fun u _ => hcs_pt u
      rw [hdata_lin z U₂] at h1
      have h2 : ∑ a, ∑ k, U₂ a k * dataPart z a k =
          ∑ a, ∑ k, dataPart z a k * A a k * (lam a k) ^ 2 :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by
          simp only [U₂, Matrix.of_apply]; ring
      rw [h2] at h1
      have hnn : 0 ≤ ∑ a, ∑ k, dataPart z a k * A a k * (lam a k) ^ 2 :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (hdata_nn z (fun u _ => hz_nn u) a k) (hA a k)) (sq_nonneg _)
      linarith
    -- Graph energy quadratic bound via `energy ≤ 2 * degForm` and Cauchy–Schwarz:
    have hgraph_bd : energy G (fit Δ B C) / 2 ≤
        ∑ a, ∑ k, graphPart (Gp.degMatrix ℝ) (Gy.degMatrix ℝ) (Gx.degMatrix ℝ) a k *
          A a k * (lam a k) ^ 2 := by
      have h1 := energy_le_two_mul_degForm G (fit Δ B C)
      have h2 : fit Δ B C ⬝ᵥ (G.degMatrix ℝ *ᵥ fit Δ B C) ≤
          fit U₂ B C ⬝ᵥ (G.degMatrix ℝ *ᵥ z) := by
        simp only [dotProduct, SimpleGraph.degMatrix, Matrix.mulVec_diagonal]
        refine Finset.sum_le_sum fun u _ => ?_
        have hstep_u : ∀ d : ℕ, fit Δ B C u * ((d : ℝ) * fit Δ B C u) ≤
            fit U₂ B C u * ((d : ℝ) * z u) := fun d => by
          have hmul := mul_le_mul_of_nonneg_left (hcs_pt u) (Nat.cast_nonneg (α := ℝ) d)
          linarith [show fit Δ B C u * ((d : ℝ) * fit Δ B C u) =
              (d : ℝ) * (fit Δ B C u) ^ 2 by ring,
            show fit U₂ B C u * ((d : ℝ) * z u) = (d : ℝ) * (z u * fit U₂ B C u) by ring]
        exact hstep_u _
      have h3 : fit U₂ B C ⬝ᵥ (G.degMatrix ℝ *ᵥ z) =
          ∑ a, ∑ k, graphPart (Gp.degMatrix ℝ) (Gy.degMatrix ℝ) (Gx.degMatrix ℝ) a k *
            A a k * (lam a k) ^ 2 := by
        rw [three_boxProd_degMatrix Gp Gy Gx]
        have hdeg_symm : ∀ {n : ℕ} (H : SimpleGraph (Fin n)), (H.degMatrix ℝ).IsSymm := fun H =>
          Matrix.isSymm_diagonal _
        rw [fit_dot_kronecker_sum_eq_sum_graphPart (Gp.degMatrix ℝ) (Gy.degMatrix ℝ)
          (Gx.degMatrix ℝ) (hdeg_symm Gy) (hdeg_symm Gx) U₂ A B C]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [U₂, Matrix.of_apply]; ring
      linarith
    -- Combine data and graph bounds:
    have htotal : (∑ u ∈ Ω, (fit Δ B C u) ^ 2) / 2 + μ * (energy G (fit Δ B C) / 2) ≤
        ∑ a, ∑ k, posPart a k * A a k * (lam a k) ^ 2 := by
      have hμ_bd := mul_le_mul_of_nonneg_left hgraph_bd hμ
      have hsum_eq : (∑ a, ∑ k, dataPart z a k * A a k * (lam a k) ^ 2) +
          μ * ∑ a, ∑ k, graphPart (Gp.degMatrix ℝ) (Gy.degMatrix ℝ) (Gx.degMatrix ℝ) a k *
            A a k * (lam a k) ^ 2 =
          ∑ a, ∑ k, posPart a k * A a k * (lam a k) ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [posPart, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      linarith
    linarith

end MainTheorems

end CartesianGraphCPCompletion
