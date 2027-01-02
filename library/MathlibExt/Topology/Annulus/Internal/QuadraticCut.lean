/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.QuadraticSwindle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Geometric modules on subsets of a basis

A subset of the basis of a geometric module gives a geometric module with a bounded inclusion, whose
adjoint is the restriction of the coefficients. The module is the sum of the parts for a subset and
for its complement. We also show that a summand of a nonsingular orthogonal sum is nonsingular.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A : Geo X M} {B : Geo X N} {ε : ℤ}

-- The geometric module on a subset of the basis.
@[nolint docBlame]
noncomputable abbrev Geo.sub (A : Geo X M) (S : Set A.ι) : Geo X (S →₀ ℤ) where
  ι := S
  basis := Finsupp.basisSingleOne
  pos i := A.pos i
  lf := A.lf.comp_injective Subtype.val_injective

-- The scalar product with a basis vector of the submodule of a set of indices is the
-- coefficient.
theorem Geo.dot_sub (A : Geo X M) (S : Set A.ι) (i : S) (f : S →₀ ℤ) : (A.sub S).dot
    (Finsupp.single i 1) f = f i := by
  have h := (A.sub S).dot_basis_left i f
  simpa using h

-- The inclusion of the module on a subset of the basis.
@[nolint docBlame]
noncomputable def BHom.incl (A : Geo X M) (S : Set A.ι) : BHom (A.sub S) A where
  toFun := Finsupp.linearCombination ℤ fun i : S => A.basis i
  adj := (Finsupp.lsubtypeDomain S).comp A.basis.repr.toLinearMap
  bdd := by
    classical
    refine ⟨0, fun i k h => ?_⟩
    have h1 : A.basis.repr (A.basis i) k ≠ 0 := by simpa using h
    rw [Basis.repr_self, Finsupp.single_apply] at h1
    obtain rfl : (i : A.ι) = k := by
      by_contra h2
      exact h1 (ite_eq_right (Ne.symm h2))
    exact (dist_self _).le
  bdd_adj := by
    classical
    refine ⟨0, fun i k h => ?_⟩
    have h1 : A.basis.repr (A.basis i) k ≠ 0 := h
    rw [Basis.repr_self, Finsupp.single_apply] at h1
    obtain rfl : i = k := by
      by_contra h2
      exact h1 (ite_eq_right (Ne.symm h2))
    exact (dist_self _).le
  adjoint x y := by
    have h : (A.dot.flip y) ∘ₗ (Finsupp.linearCombination ℤ fun i : S => A.basis i) =
        (A.sub S).dot.flip ((Finsupp.lsubtypeDomain S).comp A.basis.repr.toLinearMap y) :=
      Finsupp.lhom_ext' fun i => LinearMap.ext_ring (by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, Finsupp.lsingle_apply,
          Finsupp.linearCombination_single, one_smul]
        rw [Geo.dot_basis_left, Geo.dot_sub]
        rfl)
    exact congrArg (fun F : (S →₀ ℤ) →ₗ[ℤ] ℤ => F x) h

-- The adjoint of the inclusion of a set of basis vectors is the restriction of the coefficients.
theorem BHom.star_incl_apply (S : Set A.ι) (x : M) (i : S) : (BHom.incl A S).star x i =
    A.basis.repr x i := rfl

-- The value of the inclusion of a set of basis vectors at a basis vector.
theorem BHom.incl_single (S : Set A.ι) (i : S) : BHom.incl A S (Finsupp.single i 1) =
    A.basis i := by
  change Finsupp.linearCombination ℤ (fun i : S => A.basis i) (Finsupp.single i 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

-- Bounded maps out of the module on a subset are determined by the values on the basis.
theorem BHom.ext_sub {S : Set A.ι} {f g : BHom (A.sub S) B}
    (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) :
    f = g := by
  refine BHom.ext fun x => congrArg (fun F : (S →₀ ℤ) →ₗ[ℤ] N => F x) (?_ : f.toFun = g.toFun)
  exact Finsupp.lhom_ext' fun i => LinearMap.ext_ring (h i)

-- The restriction to a set of basis vectors inverts the inclusion.
theorem BHom.star_incl_incl (S : Set A.ι) (x : S →₀ ℤ) : (BHom.incl A S).star (BHom.incl A S x) =
    x := by
  classical
  have h : (BHom.incl A S).star.comp (BHom.incl A S) = BHom.id _ := BHom.ext_sub fun i => by
    rw [BHom.comp_apply, BHom.incl_single, BHom.id_apply]
    refine Finsupp.ext fun k => ?_
    rw [BHom.star_incl_apply, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    simp only [Subtype.ext_iff]
  exact congrArg (fun F : BHom (A.sub S) (A.sub S) => F x) h

-- The restriction to a set of basis vectors vanishes on the span of a disjoint set.
theorem star_incl_of_disjoint {S T : Set A.ι} (h : Disjoint S T) (x : T →₀ ℤ) :
    (BHom.incl A S).star (BHom.incl A T x) = 0 := by
  classical
  have h1 : (BHom.incl A S).star.comp (BHom.incl A T) = 0 := BHom.ext_sub fun i =>
      Finsupp.ext fun k => by
    rw [BHom.comp_apply, BHom.incl_single, BHom.star_incl_apply, Basis.repr_self,
      Finsupp.single_apply,
      ite_eq_right fun h2 : (k : A.ι) = i => h.le_bot ⟨k.2, h2.symm ▸ i.2⟩]
    rfl
  exact congrArg (fun F : BHom (A.sub T) (A.sub S) => F x) h1

-- The restriction to a set of basis vectors vanishes on the span of the other ones.
theorem BHom.star_incl_incl_compl (S : Set A.ι) (x : ↥Sᶜ →₀ ℤ) : (BHom.incl A S).star
    (BHom.incl A Sᶜ x) = 0 := star_incl_of_disjoint disjoint_compl_right x

-- The restriction to the other basis vectors vanishes on the span of the given ones.
theorem BHom.star_incl_compl_incl (S : Set A.ι) (x : S →₀ ℤ) : (BHom.incl A Sᶜ).star
    (BHom.incl A S x) = 0 := star_incl_of_disjoint disjoint_compl_left x

-- A vector is the sum of its parts for a set of basis vectors and for its complement.
theorem BHom.incl_add_incl (S : Set A.ι) (x : M) :
    BHom.incl A S ((BHom.incl A S).star x) + BHom.incl A Sᶜ ((BHom.incl A Sᶜ).star x) = x := by
  classical
  have h : (BHom.incl A S).toFun ∘ₗ (BHom.incl A S).adj + (BHom.incl A Sᶜ).toFun ∘ₗ
      (BHom.incl A Sᶜ).adj = LinearMap.id :=
    A.basis.ext fun i => by
      by_cases hi : i ∈ S
      · have h1 := BHom.star_incl_incl (A := A) S (Finsupp.single ⟨i, hi⟩ 1)
        have h2 := BHom.star_incl_compl_incl (A := A) S (Finsupp.single ⟨i, hi⟩ 1)
        rw [BHom.incl_single] at h1 h2
        change BHom.incl A S ((BHom.incl A S).star (A.basis i)) + BHom.incl A Sᶜ
          ((BHom.incl A Sᶜ).star (A.basis i)) = _
        rw [h1, h2, BHom.map_zero, add_zero, BHom.incl_single]
        rfl
      · have h1 := BHom.star_incl_incl (A := A) Sᶜ (Finsupp.single ⟨i, hi⟩ 1)
        have h2 := BHom.star_incl_incl_compl (A := A) S (Finsupp.single ⟨i, hi⟩ 1)
        rw [BHom.incl_single] at h1 h2
        change BHom.incl A S ((BHom.incl A S).star (A.basis i)) + BHom.incl A Sᶜ
          ((BHom.incl A Sᶜ).star (A.basis i)) = _
        rw [h1, h2, BHom.map_zero, zero_add, BHom.incl_single]
        rfl
  exact congrArg (fun F : M →ₗ[ℤ] M => F x) h

-- The second summand of a nonsingular orthogonal sum is nonsingular.
theorem IsNonsing.of_osum_right {θ : BHom A A} {θ' : BHom B B}
    (h : IsNonsing ε (Internal.osum θ θ')) : IsNonsing ε θ' := by
  obtain ⟨ν, h1, h2⟩ := h
  refine ⟨(BHom.snd A B).comp (ν.comp (BHom.inr A B)), fun x => ?_, fun x => ?_⟩
  · have h3 := congrArg Prod.snd (h1 (0, x))
    rw [lam_osum, osum_apply] at h3
    exact h3
  · have h3 := congrArg Prod.snd (h2 (0, x))
    rw [lam_osum, osum_apply, BHom.map_zero] at h3
    exact h3

end MathlibExt.Topology.Annulus.Internal
