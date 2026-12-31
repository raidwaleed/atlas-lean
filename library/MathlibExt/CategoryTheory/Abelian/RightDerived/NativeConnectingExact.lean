/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeConnectingCoefficients
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeSingleTriangleNaturality
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-! # Exactness of the original native right-derived connecting map -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Functor

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasInjectiveResolutions A] [EnoughInjectives A]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- The original native right-derived connecting map kills the original short-exact projection. -/
@[reassoc (attr := simp)]
theorem nativeRightDerivedConnecting_zero (F : A ⥤ B) [F.Additive]
    (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact) :
    (F.rightDerived n).map S.g ≫ nativeRightDerivedConnecting F n S hS = 0 := by
  let Q := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let T := Q.mapTriangle.obj hS.nativeSingleTrianglePlus
  let H := DerivedCategory.homologyFunctor B 0
  have hT : T ∈ distTriang (DerivedCategory B) :=
    Q.map_distinguished _ hS.nativeSingleTrianglePlus_distinguished
  let δH := H.homologySequenceδ T (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  have hz : (H.shift (n : ℤ)).map T.mor₂ ≫ δH = 0 :=
    H.comp_homologySequenceδ T hT _ _ (by omega)
  let I₂ := injectiveResolution S.X₂
  let I₃ := injectiveResolution S.X₃
  let e₂ : (H.shift (n : ℤ)).obj T.obj₂ ≅ (F.rightDerived n).obj S.X₂ :=
    InjectiveResolution.nativeSingleComputation F I₂ n
  let e₃ : (H.shift (n : ℤ)).obj T.obj₃ ≅ (F.rightDerived n).obj S.X₃ :=
    InjectiveResolution.nativeSingleComputation F I₃ n
  let e₁ : (H.shift ((n + 1 : ℕ) : ℤ)).obj T.obj₁ ≅ (F.rightDerived (n + 1)).obj S.X₁ :=
    InjectiveResolution.nativeSingleComputation F (injectiveResolution S.X₁) (n + 1)
  let fH := (H.shift (n : ℤ)).map T.mor₂
  let fR := (F.rightDerived n).map S.g
  have hm : fH ≫ e₃.hom = e₂.hom ≫ fR :=
    InjectiveResolution.nativeSingleComputation_hom_naturality
      F S.g I₂ I₃ (InjectiveResolution.desc S.g I₃ I₂)
      (InjectiveResolution.desc_commutes_zero S.g I₃ I₂) n
  let δ := nativeRightDerivedConnecting F n S hS
  have hδ : δ = e₃.inv ≫ δH ≫ e₁.hom := rfl
  have hc : e₃.hom ≫ δ = δH ≫ e₁.hom :=
    (congrArg (fun k => e₃.hom ≫ k) hδ).trans (e₃.hom_inv_id_assoc (δH ≫ e₁.hom))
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

/-- The original right-derived projection and native connecting map form a short complex. -/
def nativeRightDerivedConnectingShortComplex (F : A ⥤ B) [F.Additive]
    (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact) : ShortComplex B :=
  ShortComplex.mk _ _ (nativeRightDerivedConnecting_zero F n S hS)

/-- The actual native connecting short complex is exact by the mapped distinguished
single triangle and the original injective-resolution model comparisons. -/
theorem nativeRightDerivedConnecting_exact (F : A ⥤ B) [F.Additive]
    (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact) :
    (nativeRightDerivedConnectingShortComplex F n S hS).Exact := by
  let Q := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let T := Q.mapTriangle.obj hS.nativeSingleTrianglePlus
  let H := DerivedCategory.homologyFunctor B 0
  have hT : T ∈ distTriang (DerivedCategory B) :=
    Q.map_distinguished _ hS.nativeSingleTrianglePlus_distinguished
  let δH := H.homologySequenceδ T (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  let hz := H.comp_homologySequenceδ T hT (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  let T₀ := ShortComplex.mk _ _ hz
  have hT₀ : T₀.Exact := H.homologySequence_exact₃ T hT _ _ (by omega)
  let I₂ := injectiveResolution S.X₂
  let I₃ := injectiveResolution S.X₃
  let e₂ : (H.shift (n : ℤ)).obj T.obj₂ ≅ (F.rightDerived n).obj S.X₂ :=
    InjectiveResolution.nativeSingleComputation F I₂ n
  let e₃ : (H.shift (n : ℤ)).obj T.obj₃ ≅ (F.rightDerived n).obj S.X₃ :=
    InjectiveResolution.nativeSingleComputation F I₃ n
  let e₁ : (H.shift ((n + 1 : ℕ) : ℤ)).obj T.obj₁ ≅ (F.rightDerived (n + 1)).obj S.X₁ :=
    InjectiveResolution.nativeSingleComputation F (injectiveResolution S.X₁) (n + 1)
  let fH := (H.shift (n : ℤ)).map T.mor₂
  let fR := (F.rightDerived n).map S.g
  have hm : fH ≫ e₃.hom = e₂.hom ≫ fR :=
    InjectiveResolution.nativeSingleComputation_hom_naturality
      F S.g I₂ I₃ (InjectiveResolution.desc S.g I₃ I₂)
      (InjectiveResolution.desc_commutes_zero S.g I₃ I₂) n
  let δ := nativeRightDerivedConnecting F n S hS
  have hδ : δ = e₃.inv ≫ δH ≫ e₁.hom := rfl
  have hc : e₃.hom ≫ δ = δH ≫ e₁.hom :=
    (congrArg (fun k => e₃.hom ≫ k) hδ).trans (e₃.hom_inv_id_assoc (δH ≫ e₁.hom))
  let e : T₀ ≅ nativeRightDerivedConnectingShortComplex F n S hS :=
    ShortComplex.isoMk e₂ e₃ e₁ hm.symm hc
  exact ShortComplex.exact_of_iso e hT₀

/-- The actual native connecting map is natural for every original short-exact
diagram morphism, using its original first and third components. -/
theorem nativeRightDerivedConnecting_naturality (F : A ⥤ B) [F.Additive]
    (n : ℕ) {S T : ShortComplex A} (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T) :
    (F.rightDerived n).map f.τ₃ ≫ nativeRightDerivedConnecting F n T hT =
      nativeRightDerivedConnecting F n S hS ≫ (F.rightDerived (n + 1)).map f.τ₁ := by
  let Q := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let T₁ := Q.mapTriangle.obj hS.nativeSingleTrianglePlus
  let T₂ := Q.mapTriangle.obj hT.nativeSingleTrianglePlus
  let a := Q.mapTriangle.map (ShortComplex.ShortExact.nativeSingleTrianglePlusMap hS hT f)
  let H := DerivedCategory.homologyFunctor B 0
  let δS := H.homologySequenceδ T₁ (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  let δT := H.homologySequenceδ T₂ (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  let I₃ := injectiveResolution S.X₃
  let J₃ := injectiveResolution T.X₃
  let I₁ := injectiveResolution S.X₁
  let J₁ := injectiveResolution T.X₁
  let eS₃ : (H.shift (n : ℤ)).obj T₁.obj₃ ≅ (F.rightDerived n).obj S.X₃ :=
    InjectiveResolution.nativeSingleComputation F I₃ n
  let eT₃ : (H.shift (n : ℤ)).obj T₂.obj₃ ≅ (F.rightDerived n).obj T.X₃ :=
    InjectiveResolution.nativeSingleComputation F J₃ n
  let eS₁ : (H.shift ((n + 1 : ℕ) : ℤ)).obj T₁.obj₁ ≅ (F.rightDerived (n + 1)).obj S.X₁ :=
    InjectiveResolution.nativeSingleComputation F I₁ (n + 1)
  let eT₁ : (H.shift ((n + 1 : ℕ) : ℤ)).obj T₂.obj₁ ≅ (F.rightDerived (n + 1)).obj T.X₁ :=
    InjectiveResolution.nativeSingleComputation F J₁ (n + 1)
  have ha₃ : a.hom₃ = Q.map ((DerivedCategory.Plus.singleFunctor A 0).map f.τ₃) :=
    congrArg Q.map (ShortComplex.ShortExact.nativeSingleTrianglePlusMap_hom₃ hS hT f)
  have ha₁ : a.hom₁ = Q.map ((DerivedCategory.Plus.singleFunctor A 0).map f.τ₁) :=
    congrArg Q.map (ShortComplex.ShortExact.nativeSingleTrianglePlusMap_hom₁ hS hT f)
  let b₃ := (H.shift (n : ℤ)).map a.hom₃
  let b₁ := (H.shift ((n + 1 : ℕ) : ℤ)).map a.hom₁
  let m₃ := (F.rightDerived n).map f.τ₃
  let m₁ := (F.rightDerived (n + 1)).map f.τ₁
  have hm₃ : b₃ ≫ eT₃.hom = eS₃.hom ≫ m₃ :=
    (congrArg (fun k => (H.shift (n : ℤ)).map k ≫ eT₃.hom) ha₃).trans
      (InjectiveResolution.nativeSingleComputation_hom_naturality
        F f.τ₃ I₃ J₃ (InjectiveResolution.desc f.τ₃ J₃ I₃)
        (InjectiveResolution.desc_commutes_zero f.τ₃ J₃ I₃) n)
  have hm₁ : b₁ ≫ eT₁.hom = eS₁.hom ≫ m₁ :=
    (congrArg (fun k => (H.shift ((n + 1 : ℕ) : ℤ)).map k ≫ eT₁.hom) ha₁).trans
      (InjectiveResolution.nativeSingleComputation_hom_naturality
        F f.τ₁ I₁ J₁ (InjectiveResolution.desc f.τ₁ J₁ I₁)
        (InjectiveResolution.desc_commutes_zero f.τ₁ J₁ I₁) (n + 1))
  have hi₃ : m₃ ≫ eT₃.inv = eS₃.inv ≫ b₃ := by
    calc
      _ = eS₃.inv ≫ eS₃.hom ≫ m₃ ≫ eT₃.inv := (eS₃.inv_hom_id_assoc (m₃ ≫ eT₃.inv)).symm
      _ = eS₃.inv ≫ (eS₃.hom ≫ m₃) ≫ eT₃.inv :=
        congrArg (fun k => eS₃.inv ≫ k) (Category.assoc eS₃.hom m₃ eT₃.inv).symm
      _ = eS₃.inv ≫ (b₃ ≫ eT₃.hom) ≫ eT₃.inv :=
        congrArg (fun k => eS₃.inv ≫ k ≫ eT₃.inv) hm₃.symm
      _ = eS₃.inv ≫ b₃ ≫ eT₃.hom ≫ eT₃.inv :=
        congrArg (fun k => eS₃.inv ≫ k) (Category.assoc b₃ eT₃.hom eT₃.inv)
      _ = eS₃.inv ≫ b₃ ≫ 𝟙 _ := congrArg (fun k => eS₃.inv ≫ b₃ ≫ k) eT₃.hom_inv_id
      _ = _ := congrArg (fun k => eS₃.inv ≫ k) (Category.comp_id b₃)
  have hd : b₃ ≫ δT = δS ≫ b₁ :=
    H.homologySequenceδ_naturality a (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  have hδS : nativeRightDerivedConnecting F n S hS = eS₃.inv ≫ δS ≫ eS₁.hom := rfl
  have hδT : nativeRightDerivedConnecting F n T hT = eT₃.inv ≫ δT ≫ eT₁.hom := rfl
  calc
    _ = m₃ ≫ eT₃.inv ≫ δT ≫ eT₁.hom := congrArg (fun k => m₃ ≫ k) hδT
    _ = (m₃ ≫ eT₃.inv) ≫ δT ≫ eT₁.hom :=
      (Category.assoc m₃ eT₃.inv (δT ≫ eT₁.hom)).symm
    _ = (eS₃.inv ≫ b₃) ≫ δT ≫ eT₁.hom := congrArg (fun k => k ≫ δT ≫ eT₁.hom) hi₃
    _ = eS₃.inv ≫ b₃ ≫ δT ≫ eT₁.hom := Category.assoc eS₃.inv b₃ (δT ≫ eT₁.hom)
    _ = eS₃.inv ≫ (b₃ ≫ δT) ≫ eT₁.hom :=
      congrArg (fun k => eS₃.inv ≫ k) (Category.assoc b₃ δT eT₁.hom).symm
    _ = eS₃.inv ≫ (δS ≫ b₁) ≫ eT₁.hom := congrArg (fun k => eS₃.inv ≫ k ≫ eT₁.hom) hd
    _ = eS₃.inv ≫ δS ≫ b₁ ≫ eT₁.hom :=
      congrArg (fun k => eS₃.inv ≫ k) (Category.assoc δS b₁ eT₁.hom)
    _ = eS₃.inv ≫ δS ≫ eS₁.hom ≫ m₁ := congrArg (fun k => eS₃.inv ≫ δS ≫ k) hm₁
    _ = eS₃.inv ≫ (δS ≫ eS₁.hom) ≫ m₁ :=
      congrArg (fun k => eS₃.inv ≫ k) (Category.assoc δS eS₁.hom m₁).symm
    _ = (eS₃.inv ≫ δS ≫ eS₁.hom) ≫ m₁ :=
      (Category.assoc eS₃.inv (δS ≫ eS₁.hom) m₁).symm
    _ = _ := congrArg (fun k => k ≫ m₁) hδS.symm

/-- The degree-zero connecting map starts at the original coefficient object through
the canonical right-derived unit. -/
def nativeRightDerivedZeroConnecting (F : A ⥤ B) [F.Additive]
    (S : ShortComplex A) (hS : S.ShortExact) :
    F.obj S.X₃ ⟶ (F.rightDerived 1).obj S.X₁ :=
  F.toRightDerivedZero.app S.X₃ ≫ nativeRightDerivedConnecting F 0 S hS

/-- The normalized degree-zero connecting map kills the same original projection. -/
@[reassoc (attr := simp)]
theorem nativeRightDerivedZeroConnecting_zero (F : A ⥤ B) [F.Additive]
    (S : ShortComplex A) (hS : S.ShortExact) :
    F.map S.g ≫ nativeRightDerivedZeroConnecting F S hS = 0 := by
  calc
    _ = (F.map S.g ≫ F.toRightDerivedZero.app S.X₃) ≫
        nativeRightDerivedConnecting F 0 S hS := (Category.assoc _ _ _).symm
    _ = (F.toRightDerivedZero.app S.X₂ ≫ (F.rightDerived 0).map S.g) ≫
        nativeRightDerivedConnecting F 0 S hS := by
      rw [F.toRightDerivedZero.naturality]
    _ = _ := by rw [Category.assoc, nativeRightDerivedConnecting_zero, comp_zero]

/-- The normalized degree-zero obstruction preserves the same short-exact diagrams. -/
theorem nativeRightDerivedZeroConnecting_naturality (F : A ⥤ B) [F.Additive]
    {S T : ShortComplex A} (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T) :
    F.map f.τ₃ ≫ nativeRightDerivedZeroConnecting F T hT =
      nativeRightDerivedZeroConnecting F S hS ≫ (F.rightDerived 1).map f.τ₁ := by
  calc
    _ = (F.map f.τ₃ ≫ F.toRightDerivedZero.app T.X₃) ≫
        nativeRightDerivedConnecting F 0 T hT := (Category.assoc _ _ _).symm
    _ = (F.toRightDerivedZero.app S.X₃ ≫ (F.rightDerived 0).map f.τ₃) ≫
        nativeRightDerivedConnecting F 0 T hT := by rw [F.toRightDerivedZero.naturality]
    _ = F.toRightDerivedZero.app S.X₃ ≫
        (nativeRightDerivedConnecting F 0 S hS ≫ (F.rightDerived 1).map f.τ₁) := by
      rw [Category.assoc, nativeRightDerivedConnecting_naturality]
    _ = _ := (Category.assoc _ _ _).symm

/-- The normalized degree-zero projection and connecting map form their original short complex. -/
def nativeRightDerivedZeroConnectingShortComplex (F : A ⥤ B) [F.Additive]
    (S : ShortComplex A) (hS : S.ShortExact) : ShortComplex B :=
  ShortComplex.mk _ _ (nativeRightDerivedZeroConnecting_zero F S hS)

/-- Left exactness identifies the degree-zero endpoint with the original coefficient functor. -/
theorem nativeRightDerivedZeroConnecting_exact (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex A) (hS : S.ShortExact) :
    (nativeRightDerivedZeroConnectingShortComplex F S hS).Exact := by
  let e₂ := F.rightDerivedZeroIsoSelf.app S.X₂
  let e₃ := F.rightDerivedZeroIsoSelf.app S.X₃
  let e : nativeRightDerivedConnectingShortComplex F 0 S hS ≅
      nativeRightDerivedZeroConnectingShortComplex F S hS :=
    ShortComplex.isoMk e₂ e₃ (Iso.refl _) (F.rightDerivedZeroIsoSelf.hom.naturality S.g).symm
      (by
        let d := nativeRightDerivedConnecting F 0 S hS
        let u := F.toRightDerivedZero.app S.X₃
        have hu : e₃.hom ≫ u = 𝟙 _ := F.rightDerivedZeroIsoSelf_hom_inv_id_app S.X₃
        change e₃.hom ≫ (u ≫ d) = d ≫ 𝟙 _
        exact (Category.assoc e₃.hom u d).symm.trans
          ((congrArg (fun k => k ≫ d) hu).trans
            ((Category.id_comp d).trans (Category.comp_id d).symm)))
  exact ShortComplex.exact_of_iso e (nativeRightDerivedConnecting_exact F 0 S hS)

/-- The original projection is epic exactly when its normalized connecting obstruction vanishes. -/
theorem epi_map_iff_nativeRightDerivedZeroConnecting_eq_zero (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex A) (hS : S.ShortExact) :
    Epi (F.map S.g) ↔ nativeRightDerivedZeroConnecting F S hS = 0 := by
  constructor
  · intro h
    let _ : Epi (F.map S.g) := h
    apply (cancel_epi (F.map S.g)).1
    rw [nativeRightDerivedZeroConnecting_zero, comp_zero]
  · intro h
    exact (ShortComplex.exact_iff_epi
      (nativeRightDerivedZeroConnectingShortComplex F S hS) h).1
      (nativeRightDerivedZeroConnecting_exact F S hS)

/-- The original coefficient projection maps to the actual kernel of the normalized obstruction. -/
def nativeRightDerivedZeroConnectingKernelProjection (F : A ⥤ B) [F.Additive]
    (S : ShortComplex A) (hS : S.ShortExact) :
    F.obj S.X₂ ⟶ Limits.kernel (nativeRightDerivedZeroConnecting F S hS) :=
  Limits.kernel.lift _ (F.map S.g) (nativeRightDerivedZeroConnecting_zero F S hS)

/-- Left exactness makes the original projection onto this native obstruction kernel epic. -/
instance nativeRightDerivedZeroConnectingKernelProjection_epi (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex A) (hS : S.ShortExact) :
    Epi (nativeRightDerivedZeroConnectingKernelProjection F S hS) :=
  (ShortComplex.exact_iff_epi_kernel_lift
    (nativeRightDerivedZeroConnectingShortComplex F S hS)).1
    (nativeRightDerivedZeroConnecting_exact F S hS)

/-- A projective test object lifts through the original projection when its
actual obstruction is zero. -/
def nativeRightDerivedZeroConnectingLift (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex A) (hS : S.ShortExact) {Z : B} [Projective Z]
    (x : Z ⟶ F.obj S.X₃) (hx : x ≫ nativeRightDerivedZeroConnecting F S hS = 0) :
    Z ⟶ F.obj S.X₂ :=
  Projective.factorThru (Limits.kernel.lift _ x hx)
    (nativeRightDerivedZeroConnectingKernelProjection F S hS)

/-- The projective lift has the specified original coefficient projection. -/
theorem nativeRightDerivedZeroConnectingLift_projection (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex A) (hS : S.ShortExact) {Z : B} [Projective Z]
    (x : Z ⟶ F.obj S.X₃) (hx : x ≫ nativeRightDerivedZeroConnecting F S hS = 0) :
    nativeRightDerivedZeroConnectingLift F S hS x hx ≫ F.map S.g = x := by
  let δ := nativeRightDerivedZeroConnecting F S hS
  let p := nativeRightDerivedZeroConnectingKernelProjection F S hS
  let k := Limits.kernel.ι δ
  let y := Limits.kernel.lift δ x hx
  let _ : Epi p := nativeRightDerivedZeroConnectingKernelProjection_epi F S hS
  have hp : p ≫ k = F.map S.g :=
    Limits.kernel.lift_ι δ (F.map S.g) (nativeRightDerivedZeroConnecting_zero F S hS)
  have hy : Projective.factorThru y p ≫ p = y := Projective.factorThru_comp y p
  have hk : y ≫ k = x := Limits.kernel.lift_ι δ x hx
  change Projective.factorThru y p ≫ F.map S.g = x
  calc
    _ = Projective.factorThru y p ≫ p ≫ k :=
      congrArg (fun t => Projective.factorThru y p ≫ t) hp.symm
    _ = (Projective.factorThru y p ≫ p) ≫ k := (Category.assoc _ _ _).symm
    _ = y ≫ k := congrArg (fun t => t ≫ k) hy
    _ = x := hk

/-- The actual normalized obstruction is the precise lifting criterion for a
projective test object. -/
theorem exists_lift_iff_nativeRightDerivedZeroConnecting_eq_zero (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex A) (hS : S.ShortExact) {Z : B} [Projective Z]
    (x : Z ⟶ F.obj S.X₃) :
    (∃ y : Z ⟶ F.obj S.X₂, y ≫ F.map S.g = x) ↔
      x ≫ nativeRightDerivedZeroConnecting F S hS = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [Category.assoc, nativeRightDerivedZeroConnecting_zero, comp_zero]
  · intro hx
    exact ⟨nativeRightDerivedZeroConnectingLift F S hS x hx,
      nativeRightDerivedZeroConnectingLift_projection F S hS x hx⟩

end CategoryTheory.Functor
