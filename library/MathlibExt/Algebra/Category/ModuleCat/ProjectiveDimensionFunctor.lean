/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Projective-dimension transport through exact module functors

Let R,S be rings with independent scalar and module universes, and assume R-Mod_{vR} has
enough projectives. A functor F:R-Mod_{vR}→S-Mod_{vS} preserving monomorphisms, finite colimits
and projective objects carries pd(M)≤n to pd(FM)≤n. It also carries strict bounds, including
pd(M)<0, which denotes the zero object. F need not be additive: preserving finite colimits, it
preserves the zero object and zero morphisms. An additive functor preserving finite limits,
finite colimits and projective objects, with R representable in vR (which gives enough
projectives), is a special case.

For an equivalence of module categories, assume only that R-Mod_{vR} has enough projectives. The
equivalence carries this to S-Mod_{vS}, and exactness and projective preservation follow from the
equivalence; neither additivity of the forward functor nor representability of either ring is
needed, so equivalences between representable rings with an additive forward functor are a
special case. Applying the transport in both directions identifies each strict and non-strict
dimension bound and gives pd(E(M))=pd(M) in ℕ∞ with its extra bottom value for zero objects. No
commutativity assumption on the rings is required.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe vR vS uR uS

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

section ExactFunctor

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S] [EnoughProjectives (ModuleCat.{vR} R)]
variable (F : ModuleCat.{vR} R ⥤ ModuleCat.{vS} S)
variable [F.PreservesMonomorphisms] [PreservesFiniteColimits F] [F.PreservesProjectiveObjects]

/-- Let R,S be rings in independent universes uR,uS, with module universes vR,vS. Assume
R-Mod_{vR} has enough projectives, and F:R-Mod_{vR}→S-Mod_{vS} preserves monomorphisms and finite
colimits and sends projective objects to projective objects. For M in R-Mod_{vR}, n∈ℕ and
pd(M)≤n, one has pd(FM)≤n. An epimorphism from a projective object onto M, with its kernel, is a
short exact projective presentation. F keeps it short exact, as it preserves the kernel
inclusion's monomorphism and the cokernel, and projective preservation carries its middle term
to a projective. F need not be additive. An additive F that preserves finite limits and finite
colimits, with R representable in vR, is a special case. -/
theorem hasProjectiveDimensionLE_map
    (M : ModuleCat.{vR} R) (n : ℕ) (hM : HasProjectiveDimensionLE M n) :
    HasProjectiveDimensionLE (F.obj M) n := by
  have : F.PreservesZeroMorphisms := F.preservesZeroMorphisms_of_preserves_initial_object
  induction n generalizing M with
  | zero =>
      have hP : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr hM
      exact (projective_iff_hasProjectiveDimensionLE_zero (F.obj M)).mp
        (F.projective_obj_of_projective hP)
  | succ n ih =>
      let T : ShortComplex (ModuleCat.{vR} R) :=
        ShortComplex.mk (kernel.ι (Projective.π M)) (Projective.π M) (kernel.condition _)
      have hT : T.ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _))
          (inferInstance : Mono (kernel.ι (Projective.π M)))
          (inferInstance : Epi (Projective.π M))
      have hKernel : HasProjectiveDimensionLE T.X₁ n :=
        (hT.hasProjectiveDimensionLT_X₃_iff n
          (inferInstance : Projective (Projective.over M))).mp hM
      have hMappedKernel : HasProjectiveDimensionLE (F.obj T.X₁) n :=
        ih T.X₁ hKernel
      have hMappedRow : (T.map F).ShortExact :=
        ShortComplex.ShortExact.mk'
          (hT.exact.map_of_epi_of_preservesCokernel F hT.epi_g inferInstance)
          (F.map_mono T.f) (F.map_epi T.g)
      have hMappedProjective : Projective (T.map F).X₂ :=
        F.projective_obj_of_projective (inferInstance : Projective (Projective.over M))
      exact (hMappedRow.hasProjectiveDimensionLT_X₃_iff n hMappedProjective).mpr hMappedKernel

/-- Let R,S be rings in independent universes uR,uS, with module universes vR,vS. Assume
R-Mod_{vR} has enough projectives, and F:R-Mod_{vR}→S-Mod_{vS} preserves monomorphisms and finite
colimits and sends projective objects to projective objects. For M in R-Mod_{vR}, n∈ℕ and
pd(M)<n, one has pd(FM)<n. At n=0 the source object is zero, and F carries it to zero because
preserving finite colimits makes it preserve the initial object and zero morphisms. At n=d+1
this is the corresponding non-strict bound pd(M)≤d. An additive F that preserves finite limits
and finite colimits, with R representable in vR, is a special case. -/
theorem hasProjectiveDimensionLT_map
    (M : ModuleCat.{vR} R) (n : ℕ) (hM : HasProjectiveDimensionLT M n) :
    HasProjectiveDimensionLT (F.obj M) n := by
  have : F.PreservesZeroMorphisms := F.preservesZeroMorphisms_of_preserves_initial_object
  cases n with
  | zero =>
      let : HasProjectiveDimensionLT M 0 := hM
      exact (F.map_isZero (isZero_of_hasProjectiveDimensionLT_zero M)).hasProjectiveDimensionLT_zero
  | succ n =>
      exact hasProjectiveDimensionLE_map F M n hM

end ExactFunctor

section AdditiveEquivalence

variable {R : Type uR} {S : Type uS} [Ring R] [Ring S]
variable [EnoughProjectives (ModuleCat.{vR} R)]
variable (E : ModuleCat.{vR} R ≌ ModuleCat.{vS} S)

/-- Let R,S be rings in universes uR,uS, with module universes vR,vS, and assume R-Mod_{vR} has
enough projectives. Let E:R-Mod_{vR}≅S-Mod_{vS} be an equivalence.
For M in R-Mod_{vR} and n∈ℕ, pd(E(M))<n if and only if pd(M)<n. The equivalence carries enough
projectives to S-Mod_{vS}, the forward and inverse functors preserve monomorphisms, finite
colimits and projectives, and the equivalence unit identifies the twice-transported module with
M. Rings representable in their module universes, with an additive forward functor, are a
special case. -/
theorem hasProjectiveDimensionLT_equivalence_iff (M : ModuleCat.{vR} R) (n : ℕ) :
    HasProjectiveDimensionLT (E.functor.obj M) n ↔ HasProjectiveDimensionLT M n := by
  have : EnoughProjectives (ModuleCat.{vS} S) :=
    (Equivalence.enoughProjectives_iff E).mp inferInstance
  constructor
  · intro hM
    have hInverse : HasProjectiveDimensionLT (E.inverse.obj (E.functor.obj M)) n :=
      hasProjectiveDimensionLT_map E.inverse (E.functor.obj M) n hM
    let : HasProjectiveDimensionLT ((E.functor ⋙ E.inverse).obj M) n := hInverse
    exact hasProjectiveDimensionLT_of_iso (E.unitIso.app M).symm n
  · intro hM
    exact hasProjectiveDimensionLT_map E.functor M n hM

/-- Let R,S be rings in universes uR,uS, with module universes vR,vS, and assume R-Mod_{vR} has
enough projectives. Let E:R-Mod_{vR}≅S-Mod_{vS} be an equivalence.
For M in R-Mod_{vR} and n∈ℕ, pd(E(M))≤n if and only if pd(M)≤n. This is the strict-bound
comparison at n+1, with the same module and equivalence data. Rings representable in their
module universes, with an additive forward functor, are a special case. -/
theorem hasProjectiveDimensionLE_equivalence_iff (M : ModuleCat.{vR} R) (n : ℕ) :
    HasProjectiveDimensionLE (E.functor.obj M) n ↔ HasProjectiveDimensionLE M n :=
  hasProjectiveDimensionLT_equivalence_iff E M (n + 1)

/-- Let R,S be rings in universes uR,uS, with module universes vR,vS, and assume R-Mod_{vR} has
enough projectives. Let E:R-Mod_{vR}≅S-Mod_{vS} be an equivalence.
For M in R-Mod_{vR}, the numeric projective dimensions satisfy pd(E(M))=pd(M). The equality is
in the extended naturals with an extra bottom value, so it retains finite dimensions, infinite
dimension and the zero-object bottom value. Rings representable in their module universes, with
an additive forward functor, are a special case. -/
theorem projectiveDimension_equivalence (M : ModuleCat.{vR} R) :
    projectiveDimension (E.functor.obj M) = projectiveDimension M := by
  simp only [projectiveDimension]
  congr! 5
  exact hasProjectiveDimensionLT_equivalence_iff E M _

end AdditiveEquivalence

end ModuleCat

end
