/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import MathlibExt.Algebra.Homology.HomologicalComplex.SplitExact

/-!
# Geometric leg of an ordinary realization, part 2 of 3: affine schemes and the atlas

This is the first file of part 2 (steps 4 to 8) of the proof mapped at the top of
`MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization`, which comes with part 3. Part 1
starts with `DGHomCohomology`, part 3 with `CentralCone`.

Part 2 proves the change of coefficients on an affine scheme flat over the base, for the structure
sheaf (`line_comparison`) and then for perfect complexes (`affine_of_strict`, by the covering
resolutions of `affine_resolutions`). It proves that the structure sheaf of an affine scheme is
compact in the localizing subcategory it generates (`affine_compact`), and that on an affine chart
it generates the complexes perfect there (`generated_on_spectrum`) and, after a change of base,
their pullbacks, such as the tests (`generated_on_change`). As an atlas has a bounded number of
lifts (`width`), every complex is built from finitely many charts of tuples of lifts to it
(`TupleDeletion.built`, applied in part 3). An object to which the pullbacks of perfect complexes
have no map is zero under two conditions on each level of the filtration by the number of distinct
lifts (`EtaleAtlas.detection`).

From part 1 it mainly takes the restriction to charts and the comparison maps on them
(`OrdinaryCharts`, `OrdinaryChartComparison`), copowers by complexes of scalars
(`DGCopowerInvariance`), coproducts in derived categories (`DerivedSum`) and the compactness
condition on the tests (`CompactOnBuilt`). Part 3 checks the two conditions on each level.
-/

/-!
# Augmented alternating complexes from a projection

Iterating an endofunctor equipped with a projection gives an augmented alternating complex
after applying any functor into a preadditive category. Its differential is the first face
minus the differential on the remaining factors. A natural section of the first face then
contracts the augmented complex.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringComplex

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v

variable {C A : Type*} [Category* C] [Category* A] [Preadditive A]
    (T : C ⥤ C) (π : T ⟶ 𝟭 C) (X : C)

/- The `n`-th iterate of `T` on `X`. -/
abbrev obj (n : ℕ) : C := Nat.rec X (fun _ V => T.obj V) n

variable {T}

/- The differential of the covering complex of `F`. -/
def d (F : C ⥤ A) (n : ℕ) : F.obj (obj T X (n + 1)) ⟶ F.obj (obj T X n) :=
  match n with
  | 0 => F.map (π.app X)
  | n + 1 => Sub.sub (F.map (π.app (obj T X (n + 1)))) (d (T ⋙ F) n)

/- The recursive formula for the differential `d`. -/
theorem d_succ (F : C ⥤ A) (n : ℕ) : d π X F (n + 1) =
    F.map (π.app (obj T X (n + 1))) -
      (show F.obj (T.obj (obj T X (n + 1))) ⟶ F.obj ((𝟭 C).obj (obj T X (n + 1))) from
        d π X (T ⋙ F) n) := rfl

/- The differentials `d` are natural in the functor. -/
theorem natural {F G : C ⥤ A} (a : F ⟶ G) (n : ℕ) :
    d π X F n ≫ a.app (obj T X n) = a.app (obj T X (n + 1)) ≫ d π X G n := by
  induction n generalizing F G with
  | zero => exact a.naturality (π.app X)
  | succ n ih =>
    rw [d_succ, d_succ, Preadditive.sub_comp, Preadditive.comp_sub]
    exact congrArg₂ (· - ·) (a.naturality (π.app (obj T X (n + 1))))
      (ih (Functor.whiskerLeft T a))

/- Two consecutive differentials of the covering complex compose to zero. -/
theorem square (F : C ⥤ A) (n : ℕ) : d π X F (n + 1) ≫ d π X F n = 0 := by
  induction n generalizing F with
  | zero =>
    rw [d_succ, Preadditive.sub_comp, sub_eq_zero]
    exact (natural π X (Functor.whiskerRight π F) 0).symm
  | succ n ih =>
    rw [d_succ π X F (n + 1), Preadditive.sub_comp, sub_eq_zero]
    have e : F.map (π.app (obj T X (n + 2))) ≫ d π X F (n + 1) =
        d π X (T ⋙ F) (n + 1) ≫ F.map (π.app (obj T X (n + 1))) :=
      (natural π X (Functor.whiskerRight π F) (n + 1)).symm
    rw [e, d_succ π X F n, Preadditive.comp_sub, ih, sub_zero]

variable (F : C ⥤ A)

/- Two consecutive differentials of the covering complex, as a short complex. -/
def short (n : ℕ) := ShortComplex.mk _ _ (square π X F n)

/- Additive functors commute with the differentials `d`. -/
theorem d_map {B : Type*} [Category* B] [Preadditive B] (G : A ⥤ B) [G.Additive] (n : ℕ) :
    G.map (d π X F n) = d π X (F ⋙ G) n := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih => rw [d_succ, G.map_sub, ih, d_succ π X (F ⋙ G)]; rfl

variable (s : F ⟶ T ⋙ F) (hs : ∀ V : C, s.app V ≫ F.map (π.app V) = 𝟙 _)

include hs in
private theorem contract (n : ℕ) :
    (s.app (obj T X (n + 1)) ≫ d π X F (n + 1)) +
      (show F.obj (obj T X (n + 1)) ⟶ F.obj (obj T X (n + 1)) from
        d π X F n ≫ s.app (obj T X n)) = 𝟙 _ := by
  rw [d_succ, Preadditive.comp_sub, hs, natural, sub_add_cancel]

include hs in
/- If `s` splits `F.map π`, the differential in degree `0` is an epimorphism. -/
theorem epi : Epi (d π X F 0) := epi_of_epi_fac (hs X)

/- If `s` splits `F.map π`, the covering complex of `F` is exact. -/
theorem exact {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D)
    (s : F ⟶ T ⋙ F) (hs : ∀ V : C, s.app V ≫ F.map (π.app V) = 𝟙 _) (n : ℕ) :
    (short π X F n).Exact :=
  ShortComplex.exact_of_middle_contraction _ (s.app (obj T X (n + 1))) (s.app (obj T X n))
    (contract π X F s hs n)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringComplex
