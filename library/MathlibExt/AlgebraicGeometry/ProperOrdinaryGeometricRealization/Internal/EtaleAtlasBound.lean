/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# A uniform bound on the fibres of an affine étale map

Write the idempotent of the diagonal as a finite sum of elementary tensors. On any list of
distinct field-valued points in one fibre, evaluation gives the identity matrix, which thus
factors through a free module of rank at most the number of summands.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Algebra.FormallyUnramified
open scoped TensorProduct AlgebraicGeometry

universe u

section Algebra

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S]
    {K : Type*} [Field K] [Algebra R K]

private theorem diagonal (f g : S →ₐ[R] K) [Decidable (f = g)] :
    equalizerIdempotent f g = if f = g then 1 else 0 := by
  split
  · exact equalizerIdempotent_eq_one_iff.mpr (by assumption)
  · exact (isIdempotentElem_equalizerIdempotent f g).eq_zero_or_one.resolve_right
      (fun h => by apply ‹f ≠ g›; exact equalizerIdempotent_eq_one_iff.mp h)

private theorem rank_bound {n : ℕ} (a b : Fin n → S)
    (he : elem R S = ∑ j, a j ⊗ₜ[R] b j)
    {m : ℕ} (f : Fin m → S →ₐ[R] K) (hf : Function.Injective f) : m ≤ n := by
  classical
  let A : Matrix (Fin m) (Fin n) K := Matrix.of fun i j => f i (a j)
  let B : Matrix (Fin n) (Fin m) K := Matrix.of fun j i => f i (b j)
  have h : A * B = 1 := by
    ext i k
    have d := diagonal (f i) (f k)
    rw [equalizerIdempotent, he, map_sum] at d
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, A, B,
      Algebra.TensorProduct.productMap_apply_tmul, hf.eq_iff] using d
  have h' := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rwa [h, Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at h'

end Algebra

section Rings

variable {R S : Type u} [CommRing R] [CommRing S] (p : R →+* S) (hp : p.Etale)

include hp in
private theorem ring_bound : ∃ n : ℕ, ∀ (K : Type u) [Field K] (x : R →+* K) (m : ℕ)
    (f : Fin m → S →+* K), (∀ i, (f i).comp p = x) → Function.Injective f → m ≤ n := by
  let := p.toAlgebra
  have h := hp.toAlgebra
  obtain ⟨n, a, b, e⟩ := TensorProduct.exists_sum_tmul_eq (elem R S)
  refine ⟨n, ?_⟩
  intro K _ x m f hx hf
  let := x.toAlgebra
  let g (i : Fin m) : S →ₐ[R] K :=
    { toRingHom := f i, commutes' := fun r => congrArg (fun t => t r) (hx i) }
  exact rank_bound a b e g (fun i j h => hf (congrArg AlgHom.toRingHom h))

end Rings

variable {X Y : Scheme.{u}} (p : X ⟶ Y)

/- At most `n` distinct field-valued points of `X` lie over a given point. -/
def Bounded (n : ℕ) : Prop := ∀ (K : Type u) [Field K] (x : Spec (.of K) ⟶ Y) (m : ℕ)
    (f : Fin m → (Spec (.of K) ⟶ X)), (∀ i, f i ≫ p = x) → Function.Injective f → m ≤ n

/- An étale map of affine schemes has fibres of bounded size. -/
theorem bounded [IsAffine X] [IsAffine Y] [Etale p] : ∃ n, Bounded p n := by
  have h : p.appTop.hom.Etale := HasRingHomProperty.appTop (P := @Etale) p inferInstance
  obtain ⟨n, hn⟩ := ring_bound p.appTop.hom h
  refine ⟨n, ?_⟩
  intro K _ x m f hx hf
  let t := (Scheme.ΓSpecIso (.of K)).hom
  let g (i : Fin m) := ((f i).appTop ≫ t).hom
  refine hn K (x.appTop ≫ t).hom m g ?_ ?_
  · intro i
    have he : p.appTop ≫ (f i).appTop ≫ t = x.appTop ≫ t := by
      rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hx]
    exact congrArg CommRingCat.Hom.hom he
  · intro i j he
    apply hf
    apply _root_.AlgebraicGeometry.ext_of_isAffine
    rw [← cancel_mono t]
    ext r
    exact congrArg (fun k => k r) he

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.EtaleAtlas
