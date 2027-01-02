/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.PolynomialResolution
public import MathlibExt.LinearAlgebra.BoundedMatrix.LaurentMatrix
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
/-!
# Bounded invertible integer matrices over products of the line

Over a locally finite family in a product of `m ≥ 1` real lines, every bounded integer matrix with
a bounded two-sided inverse becomes a finite product of bounded elementary matrices after adding an
identity block over another locally finite family and applying a bounded column permutation.
The vanishing of the negative K-groups of the integers is due to H. Bass, *Algebraic K-theory*;
bounded matrices over Euclidean spaces go back to E. K. Pedersen, *On the K₋ᵢ-functors*, J. Algebra
90 (1984). The matrix statement is formalized here.
-/

@[expose] public section

open Set Function

namespace MathlibExt.LinearAlgebra.BoundedMatrix

open Internal

private theorem bmul_eq_mul {ι κ μ R : Type*} [Fintype κ] [Ring R] (A : Matrix ι κ R)
    (B : Matrix κ μ R) : bmul A B = A * B := by
  ext i m
  rw [Matrix.mul_apply]
  exact finsum_eq_sum_of_fintype _

private theorem indicatorMatrix_mulVecLin {R : Type*} [CommRing R] {J : Type*} [Fintype J]
    (S : Set J) (x : J → R) (j : J) [Decidable (j ∈ S)] :
    (indicatorMatrix R S).mulVecLin x j = if j ∈ S then x j else 0 := by
  classical
  have h1 : (indicatorMatrix R S).mulVecLin x j = (if j ∈ S then 1 else 0) * x j := by
    rw [Matrix.mulVecLin_apply]
    unfold indicatorMatrix
    convert Matrix.mulVec_diagonal (fun i => if i ∈ S then (1 : R) else 0) x j
  rw [h1]
  split_ifs <;> simp

-- A matrix is conjugate to a coordinate projection if some isomorphism of its free module with a
-- product of two finite free modules turns it into the projection onto the first factor.
private theorem exists_conj_indicator {R : Type} [CommRing R] [Nontrivial R] {J : Type} [Fintype J]
    [DecidableEq J] (E : Matrix J J R) {a b : ℕ} (u : (J → R) ≃ₗ[R] (Fin a → R) × (Fin b → R))
    (hu : ∀ x, u (E.mulVecLin x) = ((u x).1, 0)) :
    ∃ (S : Set J) (U V : Matrix J J R), U * V = 1 ∧ V * U = 1 ∧
      U * E * V = indicatorMatrix R S := by
  classical
  let e₁ := u.trans (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) R R).symm
  have hcard : Fintype.card J = Fintype.card (Fin a ⊕ Fin b) := by
    have h1 := e₁.finrank_eq
    simpa using h1
  let σ : J ≃ Fin a ⊕ Fin b := Fintype.equivOfCardEq hcard
  let e₂ : (J → R) ≃ₗ[R] (J → R) := e₁.trans (LinearEquiv.funCongrLeft R R σ)
  let S : Set J := {j | (σ j).isLeft}
  have hkey : ∀ x, e₂ (E.mulVecLin x) = (indicatorMatrix R S).mulVecLin (e₂ x) := by
    intro x
    funext j
    rw [indicatorMatrix_mulVecLin]
    change (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) R R).symm
        (u (E.mulVecLin x)) (σ j) = if (σ j).isLeft then
      (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) R R).symm (u x) (σ j) else 0
    rw [hu]
    cases σ j <;> rfl
  refine ⟨S, LinearMap.toMatrix' e₂.toLinearMap, LinearMap.toMatrix' e₂.symm.toLinearMap, ?_, ?_,
    ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · rw [← LinearMap.toMatrix'_comp]
    simp
  · have h4 : LinearMap.toMatrix' e₂.toLinearMap * E = indicatorMatrix R S * LinearMap.toMatrix'
        e₂.toLinearMap := by
      have h5 : e₂.toLinearMap ∘ₗ E.mulVecLin = (indicatorMatrix R S).mulVecLin ∘ₗ e₂.toLinearMap :=
        LinearMap.ext hkey
      have h6 := congrArg LinearMap.toMatrix' h5
      rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply',
        ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin'] at h6
    rw [h4, mul_assoc, ← LinearMap.toMatrix'_comp]
    simp

-- Over a point, stable triviality follows if finitely generated projective modules are stably
-- free.
private theorem idempotents_point (R : Type) [CommRing R]
    (h : ∀ (P : Type) [AddCommGroup P] [Module R P], Module.Finite R P → Module.Projective R P →
      ∃ m k : ℕ, Nonempty ((P × (Fin k → R)) ≃ₗ[R] (Fin m → R))) :
    IdempotentsStablyTrivial Unit R := by
  classical
  intro ι p e hp he hee
  have hbd : ∀ {κ μ : Type} (q : κ → Unit) (r : μ → Unit) (A : Matrix κ μ R),
      IsBoundedMatrix q r A :=
    fun q r A => ⟨0, fun i k _ => by simp⟩
  have : Finite ι := by
    have h1 := hp () 0
    have h2 : {i | dist (p i) () ≤ 0} = univ := by
      ext i
      simp
    rw [h2] at h1
    exact finite_univ_iff.1 h1
  have := Fintype.ofFinite ι
  rcases subsingleton_or_nontrivial R with hR | hR
  · refine ⟨Empty, fun x => x.elim, ∅, ∅, 1, 1, fun _ _ => toFinite _, hbd _ _ _, hbd _ _ _,
      Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [bmul_eq_mul] at hee
  -- the range and the kernel are finitely generated projective
  have hid : IsIdempotentElem e.mulVecLin := by
    change e.mulVecLin.comp e.mulVecLin = e.mulVecLin
    rw [← Matrix.mulVecLin_mul, hee]
  have hc := LinearMap.IsIdempotentElem.isCompl hid
  have hP : Module.Projective R (LinearMap.range e.mulVecLin) :=
    Module.Projective.of_split _ _ (Submodule.projectionOnto_comp_subtype hc)
  have hQ : Module.Projective R (LinearMap.ker e.mulVecLin) :=
    Module.Projective.of_split _ _ (Submodule.projectionOnto_comp_subtype hc.symm)
  have hPf : Module.Finite R (LinearMap.range e.mulVecLin) := inferInstance
  have hQf : Module.Finite R (LinearMap.ker e.mulVecLin) :=
    Module.Finite.of_surjective _ (Submodule.projectionOnto_surjective hc.symm)
  obtain ⟨a, k, ⟨f⟩⟩ := h _ hPf hP
  obtain ⟨b, l, ⟨g⟩⟩ := h _ hQf hQ
  let κ := Fin k ⊕ Fin l
  let T : Set κ := range Sum.inl
  let E : Matrix (ι ⊕ κ) (ι ⊕ κ) R := Matrix.fromBlocks e 0 0 (indicatorMatrix R T)
  -- the splitting into range and kernel, each completed to a finite free module
  let s := (Submodule.prodEquivOfIsCompl _ _ hc).symm
  have hs (x : ι → R) : s (e.mulVecLin x) = ((s x).1, 0) := by
    have hx : e.mulVecLin x = ((s x).1 : ι → R) := by
      simp only [s, Submodule.prodEquivOfIsCompl_symm_apply, Submodule.coe_projectionOnto_apply]
      exact DFunLike.congr_fun (LinearMap.IsIdempotentElem.eq_projection hid) x
    rw [hx]
    exact Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hc _
  let u := (LinearEquiv.sumArrowLequivProdArrow ι κ R R).trans
    ((s.prodCongr (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin l) R R)).trans
      ((LinearEquiv.prodProdProdComm R _ _ _ _).trans (f.prodCongr g)))
  have hu : ∀ x, u (E.mulVecLin x) = ((u x).1, 0) := by
    intro x
    have hE : E.mulVecLin x = Sum.elim (e.mulVecLin (x ∘ Sum.inl))
        (Sum.elim (x ∘ Sum.inr ∘ Sum.inl) 0) := by
      rw [Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec]
      simp only [Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVecLin_apply]
      congr 1
      funext j
      rw [← Matrix.mulVecLin_apply, indicatorMatrix_mulVecLin]
      cases j <;> simp [T]
    rw [hE]
    change (f ((s (e.mulVecLin (x ∘ Sum.inl))).1, x ∘ Sum.inr ∘ Sum.inl),
      g ((s (e.mulVecLin (x ∘ Sum.inl))).2, 0)) =
      (f ((s (x ∘ Sum.inl)).1, x ∘ Sum.inr ∘ Sum.inl), 0)
    rw [hs]
    exact Prod.ext rfl (map_zero g)
  obtain ⟨S, U, V, hUV, hVU, hS⟩ := exists_conj_indicator E u hu
  refine ⟨κ, fun _ => (), T, S, U, V, fun _ _ => toFinite _, hbd _ _ _, hbd _ _ _, ?_, ?_, ?_⟩
  · rw [bmul_eq_mul]
    convert hUV
  · rw [bmul_eq_mul]
    convert hVU
  · rw [bmul_eq_mul, bmul_eq_mul]
    exact hS

/-- The ring of Laurent polynomials in $m$ variables over the integers, built by adding one variable
at a time. -/
noncomputable def LaurentTower : ℕ → (R : Type) × CommRing R
  | 0 => ⟨ℤ, inferInstance⟩
  | m + 1 => ⟨@LaurentPolynomial (LaurentTower m).1 (LaurentTower m).2.toSemiring,
      letI := (LaurentTower m).2; inferInstance⟩

private theorem laurentTower_resolved (m : ℕ) :
    @MathlibExt.Algebra.AllResolved (LaurentTower m).1 (LaurentTower m).2 := by
  induction m with
  | zero => exact MathlibExt.Algebra.allResolved_of_isPrincipalIdealRing (R := ℤ)
  | succ m ih =>
    let _ := (LaurentTower m).2
    exact ih.laurentPolynomial

-- Finitely generated projective modules over the iterated Laurent polynomial rings over the
-- integers are stably free.
private theorem stablyFree_laurentTower (m : ℕ) :
    let _ := (LaurentTower m).2
    ∀ (P : Type) [AddCommGroup P] [Module (LaurentTower m).1 P],
      Module.Finite (LaurentTower m).1 P → Module.Projective (LaurentTower m).1 P →
        ∃ a b : ℕ, Nonempty ((P × (Fin b → (LaurentTower m).1)) ≃ₗ[(LaurentTower m).1]
          (Fin a → (LaurentTower m).1)) := by
  intro _ P _ _ hP hP'
  obtain ⟨d, hd⟩ := laurentTower_resolved m P hP
  exact hd.exists_prod_equiv hP'

/-- The product of a point and $m$ copies of the real line, with the maximum metric, built by adding
one line at a time. -/
noncomputable def LineTower : ℕ → (X : Type) × PseudoMetricSpace X
  | 0 => ⟨Unit, inferInstance⟩
  | m + 1 => ⟨(LineTower m).1 × ℝ, letI := (LineTower m).2; inferInstance⟩

/-- **Bounded idempotents.** Let $m$ and $k$ be natural numbers. Every bounded idempotent matrix
over a locally finite family of points of the product of $m$ copies of the real line, with entries
in the ring of Laurent polynomials in $k$ variables over the integers, is conjugate by a bounded
unit to a coordinate projection after adjoining a coordinate projection over another locally finite
family in the same space. -/
theorem idempotents_tower (m : ℕ) : ∀ k : ℕ,
    @IdempotentsStablyTrivial (LineTower m).1 (LineTower m).2 (LaurentTower k).1
      (LaurentTower k).2.toRing := by
  induction m with
  | zero =>
    intro k
    let _ := (LaurentTower k).2
    exact idempotents_point _ (stablyFree_laurentTower k)
  | succ m ih =>
    intro k
    let _ := (LaurentTower k).2
    let _ := (LineTower m).2
    exact idempotentsStablyTrivial_of_laurentPolynomial (X := (LineTower m).1 × ℝ)
      (R := (LaurentTower k).1) (unitsStablyMonomial_prod_real (X := (LineTower m).1)
        (R := LaurentPolynomial (LaurentTower k).1) (ih (k + 1)))

/-- **Bounded invertible integer matrices.** Let $p$ be a locally finite family of points of the
product of $m+1$ copies of the real line, for a natural number $m$, and let $A$ be a bounded integer
matrix over $p$ that has a bounded two-sided inverse. Then $A$ is stably monomial: after adding an
identity block over another locally finite family in the same space and permuting the columns by a
permutation of bounded displacement, it is a finite product of bounded elementary matrices. -/
theorem units_tower (m : ℕ) :
    @UnitsStablyMonomial (LineTower (m + 1)).1 (LineTower (m + 1)).2 ℤ _ :=
  let _ := (LineTower m).2
  unitsStablyMonomial_prod_real (X := (LineTower m).1) (R := ℤ) (idempotents_tower m 0)

end MathlibExt.LinearAlgebra.BoundedMatrix
