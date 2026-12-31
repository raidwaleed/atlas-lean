/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeInjectiveSingleComputation
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeSingleShortExactTriangle
import Mathlib.Tactic

/-!
# The original right-derived connecting sequence from native single triangles

The native bounded-below right-derived functor maps the distinguished single triangle of
an original short exact sequence to a distinguished triangle. Its homology sequence is
transported through the original injective single computations to ordinary right derived
functors. The connecting map, its zero composite and its exactness are constructed together.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u₁ u₂ v₁ v₂

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasInjectiveResolutions C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- Every original short exact sequence has the actual ordinary right-derived
right connecting sequence, with a constructed zero composite and exactness. -/
theorem nativeRightDerivedExactRight (F : C ⥤ D) [F.Additive]
    (n : ℕ) (S : ShortComplex C) (hS : S.ShortExact) :
    ∃ δ : (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁,
      ∃ w : (F.rightDerived n).map S.g ≫ δ = 0, (ShortComplex.mk _ _ w).Exact := by
  let _ : HasDerivedCategory C := HasDerivedCategory.standard C
  let _ : HasDerivedCategory D := HasDerivedCategory.standard D
  let _ : EnoughInjectives C := CategoryTheory.enoughInjectivesOfResolutions
  let T := hS.nativeSingleTrianglePlus
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙
    DerivedCategory.homologyFunctor D 0
  have hT : T ∈ distTriang (DerivedCategory.Plus C) :=
    hS.nativeSingleTrianglePlus_distinguished
  have hn : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by omega
  let δH := H.homologySequenceδ T (n : ℤ) ((n + 1 : ℕ) : ℤ) hn
  have hz : (H.shift (n : ℤ)).map T.mor₂ ≫ δH = 0 :=
    H.comp_homologySequenceδ T hT (n : ℤ) ((n + 1 : ℕ) : ℤ) hn
  let B := ShortComplex.mk _ _ hz
  have hB : B.Exact :=
    H.homologySequence_exact₃ T hT (n : ℤ) ((n + 1 : ℕ) : ℤ) hn
  let I₁ := injectiveResolution S.X₁
  let I₂ := injectiveResolution S.X₂
  let I₃ := injectiveResolution S.X₃
  let e₁ : (H.shift ((n + 1 : ℕ) : ℤ)).obj T.obj₁ ≅ (F.rightDerived (n + 1)).obj S.X₁ :=
    InjectiveResolution.nativeSingleComputation F I₁ (n + 1)
  let e₂ : (H.shift (n : ℤ)).obj T.obj₂ ≅ (F.rightDerived n).obj S.X₂ :=
    InjectiveResolution.nativeSingleComputation F I₂ n
  let e₃ : (H.shift (n : ℤ)).obj T.obj₃ ≅ (F.rightDerived n).obj S.X₃ :=
    InjectiveResolution.nativeSingleComputation F I₃ n
  let φ := InjectiveResolution.desc S.g I₃ I₂
  have hφ := InjectiveResolution.desc_commutes_zero S.g I₃ I₂
  let fH := (H.shift (n : ℤ)).map T.mor₂
  let fR := (F.rightDerived n).map S.g
  have hm : fH ≫ e₃.hom = e₂.hom ≫ fR :=
    InjectiveResolution.nativeSingleComputation_hom_naturality F S.g I₂ I₃ φ hφ n
  let δ := e₃.inv ≫ δH ≫ e₁.hom
  have hc : e₃.hom ≫ δ = δH ≫ e₁.hom := e₃.hom_inv_id_assoc (δH ≫ e₁.hom)
  have w : fR ≫ δ = 0 := by
    apply (cancel_epi e₂.hom).1
    calc
      _ = (e₂.hom ≫ fR) ≫ δ := (Category.assoc e₂.hom fR δ).symm
      _ = (fH ≫ e₃.hom) ≫ δ := congrArg (fun k => k ≫ δ) hm.symm
      _ = fH ≫ e₃.hom ≫ δ := Category.assoc fH e₃.hom δ
      _ = fH ≫ δH ≫ e₁.hom := congrArg (fun k => fH ≫ k) hc
      _ = (fH ≫ δH) ≫ e₁.hom := (Category.assoc fH δH e₁.hom).symm
      _ = 0 ≫ e₁.hom := congrArg (fun k => k ≫ e₁.hom) hz
      _ = 0 := zero_comp
      _ = _ := comp_zero.symm
  let A := ShortComplex.mk _ _ w
  have e : B ≅ A := ShortComplex.isoMk e₂ e₃ e₁ hm.symm hc
  exact ⟨δ, w, ShortComplex.exact_of_iso e hB⟩

end CategoryTheory.Functor
