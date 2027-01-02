/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModelContracts
public import MathlibExt.CategoryTheory.DGPerfectExtension.GeneratorLifts
public import MathlibExt.CategoryTheory.DGQuasiEquivalenceTwoOfThree

/-!
# Elementwise criteria for trivial fibrations of DG categories

A degreewise surjective morphism of cochain complexes of modules is a quasi-isomorphism as soon as
its kernel is acyclic, a condition stated here on elements. A DG functor which is surjective on
objects and on homogeneous morphisms and has acyclic kernels is a trivial fibration.

The second half of the file treats homotopy equivalences in a DG category: precomposition with a
homotopy equivalence has an acyclic cone on the kernels of any DG functor.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex

universe v u

namespace MathlibExt.DGSource

variable {R : Type v} [CommRing R]

/-- A degreewise surjective morphism of cochain complexes of modules is a quasi-isomorphism as soon
as every cocycle of its kernel is the coboundary of an element of its kernel. The converse is
`MathlibExt.DGPerfectExtension.kernel_primitive`. -/
theorem quasiIso_of_acyclic_kernel {K L : CochainComplex (ModuleCat.{v} R) ℤ} (φ : K ⟶ L)
    (hφ : ∀ n, Function.Surjective (φ.f n))
    (h : ∀ (n : ℤ) (x : K.X n), K.d n (n + 1) x = 0 → φ.f n x = 0 →
      ∃ y : K.X (n - 1), φ.f (n - 1) y = 0 ∧ K.d (n - 1) n y = x) : QuasiIso φ := by
  have comm (i j : ℤ) (x : K.X i) : φ.f j (K.d i j x) = L.d i j (φ.f i x) := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, φ.comm]
  have dd (i j l : ℤ) (x : K.X i) : K.d j l (K.d i j x) = 0 := by
    rw [← ModuleCat.comp_apply, K.d_comp_d]
    rfl
  rw [MathlibExt.CategoryTheory.DGFibrations.quasiIso_iff_elements]
  intro a b c hab hbc
  have h' (m n : ℤ) (e : m + 1 = n) (x : K.X n) (hx : K.d n (n + 1) x = 0) (hx' : φ.f n x = 0) :
      ∃ y : K.X m, φ.f m y = 0 ∧ K.d m n y = x := by
    obtain rfl : m = n - 1 := by omega
    exact h n x hx hx'
  subst hbc
  refine ⟨fun z hz ↦ ?_, fun x y hx hxy ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hφ b z
    obtain ⟨y, hy, hy'⟩ := h' b (b + 1) rfl (K.d b (b + 1) x) (dd _ _ _ _) ((comm _ _ _).trans hz)
    exact ⟨x - y, 0, (map_sub _ _ _).trans (sub_eq_zero.2 hy'.symm),
      ((map_sub _ _ _).trans (congrArg (φ.f b x - ·) hy)).trans (by simp)⟩
  · obtain ⟨w, rfl⟩ := hφ a y
    obtain ⟨t, -, ht⟩ := h' a b hab (x - K.d a b w)
      ((map_sub _ _ _).trans ((congrArg₂ (· - ·) hx (dd _ _ _ _)).trans (sub_self _)))
      ((map_sub _ _ _).trans (sub_eq_zero.2 (hxy.trans (comm _ _ _).symm)))
    exact ⟨t + w, (map_add _ _ _).trans ((congrArg (· + K.d a b w) ht).trans
      (sub_add_cancel _ _))⟩

/-- Closedness can be tested with any name of the successor degree. -/
theorem dgDifferential_eq_zero_iff {C : Type u} [DGCategory R C] {x y : C} {n m : ℤ}
    (e : n + 1 = m) (f : DGHom R n x y) :
    dgDifferential R n f = 0 ↔ ((dgHomComplex R x y).d n m).hom f = 0 := by
  subst e
  rfl

end MathlibExt.DGSource

/-! ### Cones of homotopy equivalences -/

namespace MathlibExt.CategoryTheory.DGFibrations.IsHomotopyEquiv

open MathlibExt.DGSource

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C] {x y z : C}

/-- A homotopy equivalence `ψ` has a homotopy inverse `χ` with compatible homotopies: `ξ` from the
identity to `ψ χ` and `ζ` from the identity to `χ ψ`, such that `ξ ψ - ψ ζ` is a coboundary. -/
theorem exists_coherent {ψ : DGHom R 0 x y} (hψ : IsHomotopyEquiv ψ) :
    ∃ (χ : DGHom R 0 y x) (ξ : DGHom R (-1) x x) (ζ : DGHom R (-1) y y) (κ : DGHom R (-2) x y),
      ((dgHomComplex R y x).d 0 1).hom χ = 0 ∧
      ((dgHomComplex R x x).d (-1) 0).hom ξ = dgComp R ψ χ (add_zero 0) - dgId R x ∧
      ((dgHomComplex R y y).d (-1) 0).hom ζ = dgComp R χ ψ (add_zero 0) - dgId R y ∧
      ((dgHomComplex R x y).d (-2) (-1)).hom κ =
        dgComp R ξ ψ (by omega) - dgComp R ψ ζ (by omega) := by
  obtain ⟨hψ₀, χ, hχ, ⟨ξ, hξ⟩, ⟨ζ, hζ⟩⟩ := isHomotopyEquiv_iff.1 hψ
  replace hξ := eq_sub_of_add_eq' hξ.symm
  replace hζ := eq_sub_of_add_eq' hζ.symm
  have hν : ((dgHomComplex R x y).d (-1) 0).hom (dgComp R ξ ψ (by omega) -
      dgComp R ψ ζ (by omega)) = 0 := by
    rw [map_sub, dgHomComplex_d_dgComp R (p := -1) (q := 0) (n := -1) (p' := 0) (q' := 1) (n' := 0)
        (by norm_num) (by norm_num) (by norm_num),
      dgHomComplex_d_dgComp R (p := 0) (q := -1) (n := -1) (p' := 1) (q' := 0) (n' := 0)
        (by norm_num) (by norm_num) (by norm_num), hξ, hζ, hψ₀]
    simp only [dgComp_zero, zero_dgComp, smul_zero, add_zero, zero_add, Int.negOnePow_zero,
      one_smul, sub_eq_add_neg, add_dgComp, neg_dgComp, dgComp_add, dgComp_neg, dgId_dgComp,
      dgComp_dgId]
    rw [dgComp_assoc R ψ χ ψ (add_zero 0) (add_zero 0) (by omega)]
    abel
  set ν : DGHom R (-1) x y := dgComp R ξ ψ (by omega) - dgComp R ψ ζ (by omega) with hνdef
  refine ⟨χ, ξ - dgComp R ν χ (by omega), ζ, dgComp R ν ζ (by omega), hχ, ?_, hζ, ?_⟩
  · rw [map_sub, dgHomComplex_d_dgComp R (p := -1) (q := 0) (n := -1) (p' := 0) (q' := 1) (n' := 0)
        (by norm_num) (by norm_num) (by norm_num), hν, hχ, hξ]
    simp
  · rw [dgHomComplex_d_dgComp R (p := -1) (q := -1) (n := -2) (p' := 0) (q' := 0) (n' := -1)
        (by norm_num) (by norm_num) (by norm_num), hν, hζ]
    simp only [zero_dgComp, zero_add, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul,
      one_smul, sub_eq_add_neg, add_dgComp, neg_dgComp, dgComp_add, dgComp_neg, dgComp_dgId]
    rw [dgComp_assoc R ν χ ψ (by omega) (add_zero 0) (by omega)]
    rw [neg_add, neg_neg]
    nth_rewrite 2 [hνdef]
    abel

/-- **The cone of a homotopy equivalence is acyclic.** Let `ψ : x ⟶ y` be a homotopy equivalence
and `S` a family of submodules of `Hom(-, z)` stable under left composition. If `β : y ⟶ z` is
closed and `η : x ⟶ z` satisfies `ψ β + d η = 0`, with `β` and `η` in `S`, then `(β, η)` is the
coboundary of a pair in `S`. -/
theorem exists_cone_primitive {ψ : DGHom R 0 x y} (hψ : IsHomotopyEquiv ψ)
    (S : ∀ (t : C) (n : ℤ), Submodule R (DGHom R n t z))
    (hS : ∀ {t t' : C} {p q n : ℤ} (h : p + q = n) (a : DGHom R p t t') {s : DGHom R q t' z},
      s ∈ S t' q → dgComp R a s h ∈ S t n)
    {n m l : ℤ} (hn : m + 1 = n) (hm : l + 1 = m) {β : DGHom R n y z} {η : DGHom R m x z}
    (hβ : β ∈ S y n) (hη : η ∈ S x m) (hdβ : ((dgHomComplex R y z).d n (n + 1)).hom β = 0)
    (hdη : dgComp R ψ β (zero_add n) + ((dgHomComplex R x z).d m n).hom η = 0) :
    ∃ β' ∈ S y m, ∃ η' ∈ S x l, ((dgHomComplex R y z).d m n).hom β' = β ∧
      dgComp R ψ β' (zero_add m) + ((dgHomComplex R x z).d l m).hom η' = -η := by
  subst hm hn
  obtain ⟨χ, ξ, ζ, κ, hχ, hξ, hζ, hκ⟩ := hψ.exists_coherent
  refine ⟨-dgComp R χ η (by omega) - dgComp R ζ β (by omega),
    sub_mem (neg_mem (hS _ _ hη)) (hS _ _ hβ),
    dgComp R ξ η (by omega) - dgComp R κ β (by omega), sub_mem (hS _ _ hη) (hS _ _ hβ), ?_, ?_⟩
  · rw [map_sub, map_neg, dgHomComplex_d_dgComp R (p := 0) (p' := 1) (q' := l + 1 + 1)
        (by norm_num) rfl rfl,
      dgHomComplex_d_dgComp R (p := -1) (p' := 0) (q' := l + 1 + 1 + 1) (by norm_num) rfl rfl, hdβ,
      hχ, hζ, eq_neg_of_add_eq_zero_right hdη]
    simp only [dgComp_zero, zero_dgComp, smul_zero, add_zero, zero_add, Int.negOnePow_zero,
      one_smul, sub_eq_add_neg, add_dgComp, neg_dgComp, dgComp_neg, dgId_dgComp]
    rw [dgComp_assoc R χ ψ β (add_zero 0) (zero_add _) (by omega)]
    abel
  · rw [map_sub,
      dgHomComplex_d_dgComp R (p := -1) (p' := 0) (q' := l + 1 + 1) (by norm_num) rfl rfl,
      dgHomComplex_d_dgComp R (p := -2) (p' := -1) (q' := l + 1 + 1 + 1) (by norm_num) rfl rfl, hdβ,
      hξ, hκ, eq_neg_of_add_eq_zero_right hdη]
    simp only [dgComp_zero, smul_zero, add_zero, Int.negOnePow_neg, Int.negOnePow_one,
      Units.neg_smul, one_smul, sub_eq_add_neg, add_dgComp, neg_dgComp, dgComp_add, dgComp_neg,
      dgId_dgComp, neg_neg]
    rw [dgComp_assoc R ψ χ η (qr := l + 1) (add_zero 0) (by omega) (by omega),
      dgComp_assoc R ξ ψ β (by omega) (zero_add _) (by omega),
      dgComp_assoc R ψ ζ β (qr := l + 1) (by omega) (by omega) (by omega)]
    abel

end MathlibExt.CategoryTheory.DGFibrations.IsHomotopyEquiv

/-! ### Trivial fibrations -/

namespace MathlibExt.DGSource

open MathlibExt.CategoryTheory.DGModelContracts

variable {k : Type u} [CommRing k]

/-- **Elementwise criterion for a trivial fibration of DG categories.** A DG functor which is
surjective on objects and on homogeneous morphisms, and on whose kernels every cocycle is a
coboundary, is a trivial fibration. -/
theorem isTrivialFibration_of_acyclic_kernel {C D : DGCat k} (p : C ⟶ D)
    (hobj : ∀ y : D, ∃ x : C, p.obj x = y)
    (hhom : ∀ (x x' : C) (n : ℤ) (b : DGHom k n (p.obj x) (p.obj x')), ∃ a : DGHom k n x x',
      EnrichedFunctor.dgMap p n a = b)
    (hker : ∀ (x x' : C) (n : ℤ) (a : DGHom k n x x'), dgDifferential k n a = 0 →
      EnrichedFunctor.dgMap p n a = 0 → ∃ a' : DGHom k (n - 1) x x',
        EnrichedFunctor.dgMap p (n - 1) a' = 0 ∧
          ((dgHomComplex k x x').d (n - 1) n).hom a' = a) :
    IsTrivialFibration p := by
  have hsurj : ∀ (x x' : C) (n : ℤ), Function.Surjective ((p.map x x').f n) := fun x x' n b ↦ by
    obtain ⟨a, ha⟩ := hhom x x' n b
    exact ⟨a, (EnrichedFunctor.dgMap_apply p a).symm.trans ha⟩
  have hq (x x' : C) : QuasiIso (p.map x x') :=
    quasiIso_of_acyclic_kernel (p.map x x') (hsurj x x') fun n a ha ha' ↦ by
      obtain ⟨a', h₁, h₂⟩ := hker x x' n a ha ((EnrichedFunctor.dgMap_apply p a).trans ha')
      exact ⟨a', (EnrichedFunctor.dgMap_apply p a').symm.trans h₁, h₂⟩
  have hp : EnrichedFunctor.IsQuasiEquivalence p :=
    MathlibExt.CategoryTheory.DGFibrations.isQuasiEquivalence_iff.2 ⟨hq, fun y ↦ by
      obtain ⟨x, hx⟩ := hobj y
      exact ⟨x, ⟨eqToIso (congrArg (DGHomotopyCategory.of k) hx)⟩⟩⟩
  refine ⟨⟨hsurj, fun x y e ↦ ?_⟩, hp⟩
  obtain ⟨x', hx'⟩ := hobj (DGHomotopyCategory.underlying k y)
  have hy : p.mapDGHomotopyCategory.obj (DGHomotopyCategory.of k x') = y :=
    congrArg (DGHomotopyCategory.of k) hx'
  have := hp.isQuasiFullyFaithful.full_mapDGHomotopyCategory
  have := hp.isQuasiFullyFaithful.faithful_mapDGHomotopyCategory
  refine ⟨DGHomotopyCategory.of k x',
    p.mapDGHomotopyCategory.preimageIso (e ≪≫ eqToIso hy.symm), hy, ?_⟩
  ext
  simp

/-- A quasi-equivalence which is surjective on homogeneous morphisms has acyclic kernels. -/
theorem exists_primitive_of_isQuasiEquivalence {C D : DGCat k} (p : C ⟶ D)
    (hp : EnrichedFunctor.IsQuasiEquivalence p)
    (hhom : ∀ (x x' : C) (n : ℤ) (b : DGHom k n (p.obj x) (p.obj x')), ∃ a : DGHom k n x x',
      EnrichedFunctor.dgMap p n a = b) {x x' : C} {n : ℤ} (a : DGHom k n x x')
    (ha : dgDifferential k n a = 0) (ha' : EnrichedFunctor.dgMap p n a = 0) :
    ∃ a' : DGHom k (n - 1) x x', EnrichedFunctor.dgMap p (n - 1) a' = 0 ∧
      ((dgHomComplex k x x').d (n - 1) n).hom a' = a := by
  have hsurj (n : ℤ) : Function.Surjective ((p.map x x').f n) := fun b ↦ by
    obtain ⟨a, ha⟩ := hhom x x' n b
    exact ⟨a, (EnrichedFunctor.dgMap_apply p a).symm.trans ha⟩
  obtain ⟨a', h₁, h₂⟩ := MathlibExt.DGPerfectExtension.kernel_primitive (p.map x x')
    ((MathlibExt.CategoryTheory.DGFibrations.isQuasiEquivalence_iff.1 hp).1 x x') hsurj (n - 1) n
    (by omega) a ((EnrichedFunctor.dgMap_apply p a).symm.trans ha') ha
  exact ⟨a', (EnrichedFunctor.dgMap_apply p a').trans h₁, h₂⟩

end MathlibExt.DGSource
