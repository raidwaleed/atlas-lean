/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.BoundedMatrix.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.Tactic.Abel
/-!
# Geometric modules

A geometric module over a metric space is a free abelian group with a basis whose elements have
positions in the space, such that every bounded set contains only finitely many positions. A bounded
map moves the basis elements a bounded distance. Every bounded map has an adjoint.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix

-- A geometric module over `X`.
@[nolint docBlame]
structure Geo (X : Type) [PseudoMetricSpace X] (M : Type) [AddCommGroup M] where
  /-- The index set of the basis. -/
  ι : Type
  /-- The basis. -/
  basis : Basis ι ℤ M
  /-- The positions of the basis elements. -/
  pos : ι → X
  lf : LocallyFiniteFamily pos

variable {X : Type} [PseudoMetricSpace X] {M N L : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup L]

namespace Geo

open Classical in
-- The scalar product for which the basis is orthonormal.
@[nolint docBlame]
noncomputable def dot (A : Geo X M) : M →ₗ[ℤ] M →ₗ[ℤ] ℤ := A.basis.toDual

-- The scalar product of a basis vector with a vector is the coefficient.
theorem dot_basis_left (A : Geo X M) (i : A.ι) (y : M) : A.dot (A.basis i) y =
    A.basis.repr y i := by classical exact A.basis.toDual_apply_right i y

-- The scalar product of a vector with a basis vector is the coefficient.
theorem dot_basis_right (A : Geo X M) (x : M) (i : A.ι) : A.dot x (A.basis i) =
    A.basis.repr x i := by classical exact A.basis.toDual_apply_left x i

-- The scalar product is symmetric.
theorem dot_comm (A : Geo X M) (x y : M) : A.dot x y = A.dot y x := by
  have h : A.dot = A.dot.flip := A.basis.ext fun i => A.basis.ext fun k => by
    rw [LinearMap.flip_apply, dot_basis_left, dot_basis_right]
  exact congrArg (fun f : M →ₗ[ℤ] M →ₗ[ℤ] ℤ => f x y) h

-- An element is determined by its scalar products.
theorem ext_dot (A : Geo X M) {x y : M} (h : ∀ z, A.dot x z = A.dot y z) : x = y := by
  classical exact A.basis.toDual_injective (LinearMap.ext h)

-- The product of two geometric modules.
@[nolint docBlame]
noncomputable abbrev prod (A : Geo X M) (B : Geo X N) : Geo X (M × N) where
  ι := A.ι ⊕ B.ι
  basis := A.basis.prod B.basis
  pos := Sum.elim A.pos B.pos
  lf := A.lf.sumElim B.lf

-- The basis vectors of the first factor of a product.
theorem prod_basis_inl (A : Geo X M) (B : Geo X N) (i : A.ι) : (A.prod B).basis
    (Sum.inl i) = (A.basis i, 0) :=
  Prod.ext (Basis.prod_apply_inl_fst _ _ _) (Basis.prod_apply_inl_snd _ _ _)

-- The basis vectors of the second factor of a product.
theorem prod_basis_inr (A : Geo X M) (B : Geo X N) (i : B.ι) : (A.prod B).basis
    (Sum.inr i) = (0, B.basis i) :=
  Prod.ext (Basis.prod_apply_inr_fst _ _ _) (Basis.prod_apply_inr_snd _ _ _)

-- The scalar product of a product.
theorem dot_prod (A : Geo X M) (B : Geo X N) (x y : M × N) :
    (A.prod B).dot x y = A.dot x.1 y.1 + B.dot x.2 y.2 := by
  classical
  have h : (A.prod B).dot = (A.dot.compl₁₂ (LinearMap.fst ℤ M N) (LinearMap.fst ℤ M N)) +
      B.dot.compl₁₂ (LinearMap.snd ℤ M N) (LinearMap.snd ℤ M N) :=
    (A.prod B).basis.ext fun i => (A.prod B).basis.ext fun k => by
      rw [dot_basis_left, Basis.repr_self, Finsupp.single_apply]
      rcases i with i | i <;> rcases k with k | k <;>
        simp [dot_basis_left, Finsupp.single_apply]
  rw [h]
  rfl

end Geo

-- A map between geometric modules that moves basis elements a bounded distance.
@[nolint docBlame]
def IsBdd (A : Geo X M) (B : Geo X N) (f : M →ₗ[ℤ] N) : Prop :=
  ∃ d : ℝ, ∀ i k, B.basis.repr (f (A.basis i)) k ≠ 0 → dist (A.pos i) (B.pos k) ≤ d

-- The identity is bounded.
theorem isBdd_id (A : Geo X M) : IsBdd A A LinearMap.id := ⟨0, fun i k h => by
  classical
  rw [LinearMap.id_apply, Basis.repr_self, Finsupp.single_apply] at h
  obtain rfl : i = k := by
    by_contra h1
    exact h (ite_eq_right (Ne.symm h1))
  exact (dist_self _).le⟩

-- The zero map is bounded.
theorem isBdd_zero {A : Geo X M} {B : Geo X N} : IsBdd A B 0 := ⟨0, fun i k h => absurd (by simp) h⟩

section Bdd

variable {A : Geo X M} {B : Geo X N} {C : Geo X L}

-- The sum of two bounded maps is bounded.
theorem IsBdd.add {f g : M →ₗ[ℤ] N} (hf : IsBdd A B f) (hg : IsBdd A B g) : IsBdd A B (f + g) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨d', hd'⟩ := hg
  refine ⟨max d d', fun i k h => ?_⟩
  by_cases h1 : B.basis.repr (f (A.basis i)) k = 0
  · refine (hd' i k fun h2 => h ?_).trans (le_max_right _ _)
    rw [LinearMap.add_apply, map_add, Finsupp.add_apply, h1, h2, add_zero]
  · exact (hd i k h1).trans (le_max_left _ _)

-- The negative of a bounded map is bounded.
theorem IsBdd.neg {f : M →ₗ[ℤ] N} (hf : IsBdd A B f) : IsBdd A B (-f) := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨d, fun i k h => hd i k fun h1 =>
    h (by rw [LinearMap.neg_apply, map_neg, Finsupp.neg_apply, h1, neg_zero])⟩

-- An integer multiple of a bounded map is bounded.
theorem IsBdd.zsmul {f : M →ₗ[ℤ] N} (hf : IsBdd A B f) (n : ℤ) : IsBdd A B (n • f) := by
  obtain ⟨d, hd⟩ := hf
  exact ⟨d, fun i k h => hd i k fun h1 => h (by
    rw [LinearMap.smul_apply, map_zsmul, Finsupp.smul_apply, h1, smul_zero])⟩

-- The composition of two bounded maps is bounded.
theorem IsBdd.comp {g : N →ₗ[ℤ] L} {f : M →ₗ[ℤ] N} (hg : IsBdd B C g) (hf : IsBdd A B f) :
    IsBdd A C (g ∘ₗ f) := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨d', hd'⟩ := hg
  refine ⟨d + d', fun i k h => ?_⟩
  by_contra! h1
  refine h ?_
  rw [LinearMap.comp_apply, ← B.basis.linearCombination_repr (f (A.basis i)),
    Finsupp.linearCombination_apply, Finsupp.sum, _root_.map_sum, _root_.map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [map_zsmul, map_zsmul, Finsupp.smul_apply]
  by_contra h2
  have h3 := hd i j (Finsupp.mem_support_iff.1 hj)
  have h4 := hd' j k fun h5 => h2 (by rw [h5, smul_zero])
  linarith [dist_triangle (A.pos i) (B.pos j) (C.pos k)]

-- The inclusion of the first factor is bounded.
theorem isBdd_inl : IsBdd A (A.prod B) (LinearMap.inl ℤ M N) := by
  classical
  refine ⟨0, fun i k h => ?_⟩
  rw [LinearMap.inl_apply, ← Geo.prod_basis_inl A B, Basis.repr_self, Finsupp.single_apply] at h
  obtain rfl : Sum.inl i = k := by
    by_contra h1
    exact h (ite_eq_right (Ne.symm h1))
  exact (dist_self _).le

-- The inclusion of the second factor is bounded.
theorem isBdd_inr : IsBdd B (A.prod B) (LinearMap.inr ℤ M N) := by
  classical
  refine ⟨0, fun i k h => ?_⟩
  rw [LinearMap.inr_apply, ← Geo.prod_basis_inr A B, Basis.repr_self, Finsupp.single_apply] at h
  obtain rfl : Sum.inr i = k := by
    by_contra h1
    exact h (ite_eq_right (Ne.symm h1))
  exact (dist_self _).le

-- The projection to the first factor is bounded.
theorem isBdd_fst : IsBdd (A.prod B) A (LinearMap.fst ℤ M N) := by
  classical
  refine ⟨0, fun i k h => ?_⟩
  rcases i with i | i
  · rw [Geo.prod_basis_inl, LinearMap.fst_apply, Basis.repr_self, Finsupp.single_apply] at h
    obtain rfl : i = k := by
      by_contra h1
      exact h (ite_eq_right (Ne.symm h1))
    exact (dist_self _).le
  · rw [Geo.prod_basis_inr, LinearMap.fst_apply, _root_.map_zero] at h
    exact absurd rfl h

-- The projection to the second factor is bounded.
theorem isBdd_snd : IsBdd (A.prod B) B (LinearMap.snd ℤ M N) := by
  classical
  refine ⟨0, fun i k h => ?_⟩
  rcases i with i | i
  · rw [Geo.prod_basis_inl, LinearMap.snd_apply, _root_.map_zero] at h
    exact absurd rfl h
  · rw [Geo.prod_basis_inr, LinearMap.snd_apply, Basis.repr_self, Finsupp.single_apply] at h
    obtain rfl : i = k := by
      by_contra h1
      exact h (ite_eq_right (Ne.symm h1))
    exact (dist_self _).le

end Bdd

-- A bounded map between geometric modules together with its adjoint.
@[nolint docBlame]
structure BHom (A : Geo X M) (B : Geo X N) where
  /-- The underlying map. -/
  toFun : M →ₗ[ℤ] N
  /-- The adjoint map. -/
  adj : N →ₗ[ℤ] M
  bdd : IsBdd A B toFun
  bdd_adj : IsBdd B A adj
  adjoint : ∀ x y, B.dot (toFun x) y = A.dot x (adj y)

namespace BHom

variable {A : Geo X M} {B : Geo X N} {C : Geo X L}

instance instCoeFunBHom : CoeFun (BHom A B) fun _ => M → N := ⟨fun f => f.toFun⟩

-- Two bounded maps with the same values are equal.
@[ext] theorem ext {f g : BHom A B} (h : ∀ x, f x = g x) : f = g := by
  obtain ⟨f, f', hf, hf', h1⟩ := f
  obtain ⟨g, g', hg, hg', h2⟩ := g
  obtain rfl : f = g := LinearMap.ext h
  obtain rfl : f' = g' := LinearMap.ext fun y => A.ext_dot fun z => by
    rw [A.dot_comm, ← h1, h2, A.dot_comm]
  rfl

-- The adjoint of a bounded map.
@[nolint docBlame]
def star (f : BHom A B) : BHom B A := ⟨f.adj, f.toFun, f.bdd_adj, f.bdd, fun x y => by
  rw [A.dot_comm, ← f.adjoint, B.dot_comm]⟩

-- The adjoint of the adjoint is the map.
@[simp] theorem star_star (f : BHom A B) : f.star.star = f := rfl

-- The adjoint moves a map from the first argument of the scalar product to the second one.
theorem dot_left (f : BHom A B) (x : M) (y : N) : B.dot (f x) y = A.dot x (f.star y) :=
    f.adjoint x y

-- The adjoint moves a map from the second argument of the scalar product to the first one.
theorem dot_right (f : BHom A B) (x : M) (y : N) : B.dot y (f x) = A.dot (f.star y) x := by
  rw [B.dot_comm, dot_left, A.dot_comm]

-- Bounded maps are additive.
@[simp] theorem map_add (f : BHom A B) (x y : M) : f (x + y) = f x + f y := f.toFun.map_add x y

-- Bounded maps are compatible with the negative.
@[simp] theorem map_neg (f : BHom A B) (x : M) : f (-x) = -f x := f.toFun.map_neg x

-- Bounded maps are compatible with differences.
@[simp] theorem map_sub (f : BHom A B) (x y : M) : f (x - y) = f x - f y := f.toFun.map_sub x y

-- Bounded maps send zero to zero.
@[simp] theorem map_zero (f : BHom A B) : f 0 = 0 := f.toFun.map_zero

-- Bounded maps are compatible with integer multiples.
theorem map_zsmul (f : BHom A B) (n : ℤ) (x : M) : f (n • x) = n • f x :=
    f.toFun.map_smul n x

-- The identity.
@[nolint docBlame]
def id (A : Geo X M) : BHom A A := ⟨LinearMap.id, LinearMap.id, isBdd_id A, isBdd_id A, fun _ _ =>
    rfl⟩

-- The composition.
@[nolint docBlame]
def comp (g : BHom B C) (f : BHom A B) : BHom A C :=
    ⟨g.toFun ∘ₗ f.toFun, f.adj ∘ₗ g.adj, g.bdd.comp f.bdd,
  f.bdd_adj.comp g.bdd_adj, fun _ _ => (g.adjoint _ _).trans (f.adjoint _ _)⟩

instance instZeroBHom : Zero (BHom A B) := ⟨⟨0, 0, isBdd_zero, isBdd_zero, fun _ _ => by simp⟩⟩

instance instAddBHom : Add (BHom A B) :=
    ⟨fun f g => ⟨f.toFun + g.toFun, f.adj + g.adj, f.bdd.add g.bdd, f.bdd_adj.add g.bdd_adj,
  fun x y => by simp only [LinearMap.add_apply, _root_.map_add, f.adjoint, g.adjoint]⟩⟩

instance instNegBHom : Neg (BHom A B) := ⟨fun f => ⟨-f.toFun, -f.adj, f.bdd.neg, f.bdd_adj.neg,
  fun _ _ => by simp only [LinearMap.neg_apply, _root_.map_neg, f.adjoint]⟩⟩

instance instSMulIntBHom : SMul ℤ (BHom A B) :=
    ⟨fun n f => ⟨n • f.toFun, n • f.adj, f.bdd.zsmul n, f.bdd_adj.zsmul n,
  fun x y => by simp only [LinearMap.smul_apply, _root_.map_zsmul, f.adjoint]⟩⟩

instance instSubBHom : Sub (BHom A B) := ⟨fun f g => f + -g⟩

-- The value of the identity.
@[simp] theorem id_apply (x : M) : BHom.id A x = x := rfl
-- The value of a composition.
@[simp] theorem comp_apply (g : BHom B C) (f : BHom A B) (x : M) : g.comp f x = g (f x) := rfl
-- The value of the zero map.
@[simp] theorem zero_apply (x : M) : (0 : BHom A B) x = 0 := rfl
-- The value of a sum of maps.
@[simp] theorem add_apply (f g : BHom A B) (x : M) : (f + g) x = f x + g x := rfl
-- The value of the negative of a map.
@[simp] theorem neg_apply (f : BHom A B) (x : M) : (-f) x = -f x := rfl
-- The value of an integer multiple of a map.
@[simp] theorem zsmul_apply (n : ℤ) (f : BHom A B) (x : M) : (n • f) x = n • f x := rfl
-- The value of a difference of maps.
@[simp] theorem sub_apply (f g : BHom A B) (x : M) : (f - g) x = f x - g x :=
    (sub_eq_add_neg _ _).symm
-- The adjoint of a difference of maps.
@[simp] theorem star_sub (f g : BHom A B) : (f - g).star = f.star - g.star := rfl
-- The adjoint of the identity is the identity.
@[simp] theorem star_id : (BHom.id A).star = BHom.id A := rfl
-- The adjoint of a composition.
@[simp] theorem star_comp (g : BHom B C) (f : BHom A B) : (g.comp f).star = f.star.comp g.star :=
    rfl
-- The adjoint of the zero map is the zero map.
@[simp] theorem star_zero : (0 : BHom A B).star = 0 := rfl
-- The adjoint of a sum of maps.
@[simp] theorem star_add (f g : BHom A B) : (f + g).star = f.star + g.star := rfl
-- The adjoint of the negative of a map.
@[simp] theorem star_neg (f : BHom A B) : (-f).star = -f.star := rfl
-- The adjoint of an integer multiple of a map.
@[simp] theorem star_zsmul (n : ℤ) (f : BHom A B) : (n • f).star = n • f.star := rfl

-- The inclusion of the first factor.
@[nolint docBlame]
noncomputable def inl (A : Geo X M) (B : Geo X N) : BHom A (A.prod B) :=
    ⟨LinearMap.inl ℤ M N, LinearMap.fst ℤ M N, isBdd_inl, isBdd_fst,
  fun x y => by simp [Geo.dot_prod]⟩

-- The inclusion of the second factor.
@[nolint docBlame]
noncomputable def inr (A : Geo X M) (B : Geo X N) : BHom B (A.prod B) :=
    ⟨LinearMap.inr ℤ M N, LinearMap.snd ℤ M N, isBdd_inr, isBdd_snd,
  fun x y => by simp [Geo.dot_prod]⟩

-- The projection to the first factor.
@[nolint docBlame]
noncomputable def fst (A : Geo X M) (B : Geo X N) : BHom (A.prod B) A := (inl A B).star

-- The projection to the second factor.
@[nolint docBlame]
noncomputable def snd (A : Geo X M) (B : Geo X N) : BHom (A.prod B) B := (inr A B).star

-- The value of the inclusion of the first factor.
@[simp] theorem inl_apply (x : M) : inl A B x = (x, 0) := rfl
-- The value of the inclusion of the second factor.
@[simp] theorem inr_apply (x : N) : inr A B x = (0, x) := rfl
-- The value of the projection to the first factor.
@[simp] theorem fst_apply (x : M × N) : fst A B x = x.1 := rfl
-- The value of the projection to the second factor.
@[simp] theorem snd_apply (x : M × N) : snd A B x = x.2 := rfl
-- The adjoint of the inclusion of the first factor is the projection.
@[simp] theorem star_inl : (inl A B).star = fst A B := rfl
-- The adjoint of the inclusion of the second factor is the projection.
@[simp] theorem star_inr : (inr A B).star = snd A B := rfl
-- The adjoint of the projection to the first factor is the inclusion.
@[simp] theorem star_fst : (fst A B).star = inl A B := rfl
-- The adjoint of the projection to the second factor is the inclusion.
@[simp] theorem star_snd : (snd A B).star = inr A B := rfl

-- The map with four given blocks.
@[nolint docBlame]
noncomputable def blocks {M' N' : Type} [AddCommGroup M'] [AddCommGroup N'] {A' : Geo X M'}
    {B' : Geo X N'} (a : BHom A A') (b : BHom B A')
    (c : BHom A B') (d : BHom B B') : BHom (A.prod B) (A'.prod B') :=
  (inl A' B').comp (a.comp (fst A B) + b.comp (snd A B)) + (inr A' B').comp
    (c.comp (fst A B) + d.comp (snd A B))

-- The value of a map given by four blocks.
@[simp] theorem blocks_apply {M' N' : Type} [AddCommGroup M'] [AddCommGroup N'] {A' : Geo X M'}
    {B' : Geo X N'}
    (a : BHom A A') (b : BHom B A') (c : BHom A B') (d : BHom B B') (x : M × N) :
    blocks a b c d x = (a x.1 + b x.2, c x.1 + d x.2) := by
  simp [blocks]

-- The adjoint of a map given by four blocks.
@[simp] theorem star_blocks {M' N' : Type} [AddCommGroup M'] [AddCommGroup N'] {A' : Geo X M'}
    {B' : Geo X N'}
    (a : BHom A A') (b : BHom B A') (c : BHom A B') (d : BHom B B') :
    (blocks a b c d).star = blocks a.star c.star b.star d.star := by
  ext x <;> simp [blocks]

end BHom

end MathlibExt.Topology.Annulus.Internal
