/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Mix
public import MathlibExt.AlgebraicGeometry.PrimeToEllAlterations
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import MathlibExt.AlgebraicGeometry.CoherentEuler.Projection
import MathlibExt.AlgebraicGeometry.CoherentEuler.StalkMultiplicity
import MathlibExt.AlgebraicGeometry.CoherentEuler.SupportComponents
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-!
# The degree formula for finite morphisms

Let `π : X' ⟶ X` be a finite morphism of integral schemes, which maps the generic point to the
generic point, where `X` is proper over a field and has dimension at most `d`. The intersection
number of the pullbacks `π^* L₁, …, π^* L_d` of line bundles on `X` is the degree of `π` times the
intersection number of `L₁, …, L_d`
(`MathlibExt.AlgebraicGeometry.ModulesCohomology.mix_pullback_of_isFinite`).

By the projection formula (`mix_pushforward`), the first number is the mixed difference of the
direct image `π_* 𝒪_X'` in `L₁, …, L_d`. This sheaf is coherent, as `π` is finite. On an integral
scheme of dimension at most `d`, the mixed difference of a coherent sheaf is its rank at the generic
point times the mixed difference of the structure sheaf, by the formula with the components of the
support (`mix_support_components`). The rank of `π_* 𝒪_X'` is the degree of `π`.

## References

* [The Stacks project authors, *The Stacks project* (Lemma 33.45.7, Tag 0BET)][stacks-project], for
  all morphisms of proper schemes over a field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.PrimeToEllAlterations
open scoped TensorProduct nonZeroDivisors

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

variable {X X' : Scheme.{u}}

/-! ### Mixed differences on an integral scheme -/

section Rank

variable [IsIntegral X] {K : Type u} [Field K] (f : X ⟶ Spec (.of K)) [IsProper f] {d : ℕ}

-- On an integral scheme of dimension at most `d`, the mixed difference of a coherent sheaf is its
-- rank at the generic point times the mixed difference of the structure sheaf.
private theorem mix_eq_rank_mul (hd : topologicalKrullDim X ≤ d) (L : Fin d → X.Modules)
    (hL : ∀ i, IsLineBundle (L i)) {F : X.Modules} (hF : IsCoh F) {U : X.Opens}
    (hU : IsAffineOpen U) (hη : genericPoint X ∈ U) :
    mix f d L F =
      ((mult (⟨genericPoint X, hη⟩ : U) F).toNat : ℤ) * mix f d L (structureModule X) := by
  have := isLocallyNoetherian_of_locallyOfFiniteType f
  have hd' : topologicalKrullDim (Set.univ : Set X) ≤ d :=
    (topologicalKrullDim_subspace_le X Set.univ).trans hd
  obtain ⟨hS, -, h⟩ := mix_support_components f L hL hF isClosed_univ (suppIn_univ F) hd'
  obtain ⟨-, -, h₀⟩ := mix_support_components f L hL isCoh_structureModule isClosed_univ
    (suppIn_univ _) hd'
  have key : ∀ x ∈ {x : X | x ∈ (Set.univ : Set X) ∧ topologicalKrullDim (closure {x}) = d},
      x = genericPoint X := by
    rintro x ⟨-, hx⟩
    by_contra hne
    have h₁ : closure {x} ≠ Set.univ := fun h ↦ hne
      ((genericPoint_specializes x).antisymm (specializes_iff_mem_closure.2
        (h.ge (Set.mem_univ _)))).eq.symm
    have h₂ := (IrreducibleSpace.isIrreducible_univ
      X).topologicalKrullDim_add_one_le_of_isClosed_of_ne isClosed_closure (Set.subset_univ _) h₁
    rw [hx] at h₂
    exact (show (d : WithBot ℕ∞) < d + 1 by exact_mod_cast Nat.lt_succ_self d).not_ge (h₂.trans hd')
  have hfield : IsSimpleModule X.functionField X.functionField := inferInstance
  have h₁ : mult (⟨genericPoint X, hη⟩ : U) (structureModule X) = 1 :=
    (mult_structureModule _).trans (Module.length_eq_one X.functionField X.functionField)
  let := hS.fintype
  rw [h, h₀, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ ?_
  obtain rfl := key x hx
  dsimp only
  rw [← Internal.mult_eq_length_stalk hF.isQC hU ⟨_, hη⟩,
    ← Internal.mult_eq_length_stalk isQC_structureModule hU ⟨_, hη⟩, h₁, ENat.toNat_one,
    Nat.cast_one, one_mul]

end Rank

/-! ### The rank of the direct image of the structure sheaf -/

section Degree

variable (π : X' ⟶ X)

-- The germ at a point only depends on the point.
private theorem germ_eqToHom {x y : X} (h : x = y) {U : X.Opens} (hx : x ∈ U) (hy : y ∈ U) :
    X.presheaf.germ U x hx ≫ eqToHom (congrArg (fun x : X ↦ X.presheaf.stalk x) h) =
      X.presheaf.germ U y hy := by
  subst h
  simp

variable [IsIntegral X] [IsIntegral X'] (h : π (genericPoint X') = genericPoint X) {U : X.Opens}
  (hη : genericPoint X ∈ U)

-- The map of function fields extends the map of the sections over an open subset.
private theorem germ_genericFieldMap (hη' : genericPoint X' ∈ π ⁻¹ᵁ U) :
    X.presheaf.germ U (genericPoint X) hη ≫ genericFieldMap π h =
      π.app U ≫ X'.presheaf.germ (π ⁻¹ᵁ U) (genericPoint X') hη' := by
  unfold genericFieldMap
  rw [← Category.assoc, germ_eqToHom h.symm hη (h.symm ▸ hη), Scheme.Hom.germ_stalkMap]

private theorem mult_pushforward_structureModule [IsFinite π] (hU : IsAffineOpen U) :
    (mult (⟨genericPoint X, hη⟩ : U)
      ((Scheme.Modules.pushforward π).obj (structureModule X'))).toNat = genericDegree π h := by
  have hη' : genericPoint X' ∈ π ⁻¹ᵁ U := by
    change π (genericPoint X') ∈ U
    rwa [h]
  have hU' : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
  have : Nonempty U := ⟨⟨_, hη⟩⟩
  have : Nonempty (π ⁻¹ᵁ U : X'.Opens) := ⟨⟨_, hη'⟩⟩
  let A := Γ(X, U)
  let B := Γ(X', π ⁻¹ᵁ U)
  let : Algebra A B := (π.app U).hom.toAlgebra
  let : Algebra X.functionField X'.functionField := (genericFieldMap π h).hom.toAlgebra
  let : Algebra A X'.functionField :=
    ((algebraMap B X'.functionField).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B X'.functionField := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A X.functionField X'.functionField := IsScalarTower.of_algebraMap_eq fun a ↦
    (ConcreteCategory.congr_hom (germ_genericFieldMap π h hη hη') a).symm
  have : IsFractionRing A X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsFractionRing B X'.functionField := functionField_isFractionRing_of_isAffineOpen X' _ hU'
  have : Module.Finite A B := π.finite_app U hU
  change (Module.length X.functionField (X.functionField ⊗[A] B)).toNat =
    Module.finrank X.functionField X'.functionField
  have : IsLocalizedModule A⁰ (TensorProduct.mk A X.functionField B 1) :=
    (isLocalizedModule_iff_isBaseChange A⁰ X.functionField _).2
      (TensorProduct.isBaseChange A B X.functionField)
  rw [Module.length_eq_finrank, ENat.toNat_natCast, IsFractionRing.finrank_right_eq A,
    IsLocalizedModule.finrank_eq A⁰ (TensorProduct.mk A X.functionField B 1) le_rfl,
    IsFractionRing.finrank_eq A X.functionField B X'.functionField]

/-- **Degree formula for finite morphisms.** Let `π : X' ⟶ X` be a finite morphism of integral
schemes which maps the generic point of `X'` to the generic point of `X`. Let `X` be proper over a
field and of dimension at most `d`, and let `L₁, …, L_d` be line bundles on `X`. The intersection
number of the pullbacks `π^* L₁, …, π^* L_d` on `X'` is the degree of `π` times the intersection
number of `L₁, …, L_d` on `X`. The degree of `π` is the degree of the extension of the function
fields (`genericDegree`), and the intersection numbers are the mixed differences of the Euler
characteristics of the structure sheaves (`mix`).

Source: [The Stacks project authors, *The Stacks project* (Lemma 33.45.7, Tag
0BET)][stacks-project], for all morphisms of proper schemes; formalized here for finite
morphisms. -/
theorem mix_pullback_of_isFinite [IsFinite π] {K : Type u} [Field K] (f : X ⟶ Spec (.of K))
    [IsProper f] {d : ℕ} (hd : topologicalKrullDim X ≤ d) (L : Fin d → X.Modules)
    (hL : ∀ i, IsLineBundle (L i)) :
    mix (π ≫ f) d (fun i ↦ (Scheme.Modules.pullback π).obj (L i)) (structureModule X') =
      genericDegree π h * mix f d L (structureModule X) := by
  have := isLocallyNoetherian_of_locallyOfFiniteType f
  have := isLocallyNoetherian_of_locallyOfFiniteType (π ≫ f)
  obtain ⟨_, ⟨U, hU, rfl⟩, hη, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint X)) isOpen_univ
  rw [mix_pushforward π _ f d L hL isQC_structureModule,
    mix_eq_rank_mul f hd L hL (isCoh_structureModule.pushforward π) hU hη,
    mult_pushforward_structureModule π h hη hU]

end Degree

end MathlibExt.AlgebraicGeometry.ModulesCohomology
