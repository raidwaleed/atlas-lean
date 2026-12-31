/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.WittDiscTorsorModels
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.RingHom.Flat

/-!
# Maps of fpqc torsors over an affine base

Let `G` be an affine group scheme over a commutative ring `E`, and let `A` be an `E`-algebra.

* `affineTest`: the object `Spec R → Spec A` of the fpqc site of `Spec A`, for a ring map `A → R`.
* `hom_ext_of_injective_tests`: two equivariant maps between fpqc `G`-torsors over `Spec A` are
  equal if they agree at one section over each member of a family of affine tests `Spec C → Spec A`
  whose ring maps `A → C` have no common nonzero element in their kernels. No flatness or covering
  condition is imposed on the family.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.FpqcTorsorMorphisms

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme
open MathlibExt.CategoryTheory.SheafTorsorGroupoids
open WittDiscTorsorModels TensorProduct

/-! ### Sections of actions -/

section Actions

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}
  {X Y : Action J G} {T U : Cᵒᵖ}

private def act (X : Action J G) (x : X.sheaf.obj.obj T) (g : (groupSets J G).obj.obj T) :
    X.sheaf.obj.obj T := X.action.app T (x, g)

private def ev (a : X ⟶ Y) (x : X.sheaf.obj.obj T) : Y.sheaf.obj.obj T := a.val.hom.app T x

private def res (X : Action J G) (f : T ⟶ U) (x : X.sheaf.obj.obj T) : X.sheaf.obj.obj U :=
  X.sheaf.obj.map f x

private theorem ev_act (a : X ⟶ Y) (x : X.sheaf.obj.obj T) (g : (groupSets J G).obj.obj T) :
    ev a (act X x g) = act Y (ev a x) g := a.property T x g

private theorem ev_res (a : X ⟶ Y) (f : T ⟶ U) (x : X.sheaf.obj.obj T) :
    ev a (res X f x) = res Y f (ev a x) :=
  congrArg (fun k ↦ k x) (a.val.hom.naturality f)

private theorem res_act (f : T ⟶ U) (x : X.sheaf.obj.obj T) (g : (groupSets J G).obj.obj T) :
    res X f (act X x g) = act X (res X f x) ((groupSets J G).obj.map f g) :=
  (congrArg (fun k ↦ k (x, g)) (X.action.naturality f)).symm

private theorem actionPair_bijective (h : IsIso (actionPair J G X)) (T : Cᵒᵖ) :
    Function.Bijective fun x : X.sheaf.obj.obj T × (groupSets J G).obj.obj T ↦
      (x.1, act X x.1 x.2) :=
  ConcreteCategory.bijective_of_isIso ((actionPair J G X).app T)

private theorem exists_act_eq (h : IsIso (actionPair J G X)) (x y : X.sheaf.obj.obj T) :
    ∃ g, act X x g = y := by
  obtain ⟨⟨x', g⟩, hg⟩ := (actionPair_bijective h T).2 (x, y)
  obtain ⟨rfl, hy⟩ := Prod.ext_iff.1 hg
  exact ⟨g, hy⟩

/-- Acting on `x` by `g` fixes `x` exactly when `g = 1`, if the action-to-pair map of `X` is an
isomorphism. -/
private theorem act_eq_self_iff (h : IsIso (actionPair J G X)) {x : X.sheaf.obj.obj T}
    {g : (groupSets J G).obj.obj T} : act X x g = x ↔ g = 1 := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg ▸ X.unit T x⟩
  have he : (x, g) = (x, 1) :=
    (actionPair_bijective h T).1 (Prod.ext rfl (hg.trans (X.unit T x).symm))
  exact (Prod.ext_iff.1 he).2

-- Equivariant maps that agree at one section agree on all sections over every refinement.
private theorem ev_eq_of_eq (h : IsIso (actionPair J G X)) (a b : X ⟶ Y) (f : T ⟶ U)
    {x : X.sheaf.obj.obj T} (hx : ev a x = ev b x) (y : X.sheaf.obj.obj U) : ev a y = ev b y := by
  obtain ⟨g, rfl⟩ := exists_act_eq h (res X f x) y
  rw [ev_act, ev_act, ev_res, ev_res, hx]

end Actions

/-! ### Affine tests and their group points -/

section Points

variable {E : Type} [CommRing E] (G : Over (Spec (.of E))) [GrpObj G]
  {A R R' : CommRingCat.{0}} (α : CommRingCat.of E ⟶ A)

/-- The affine test `Spec R → Spec A` of the fpqc site of `Spec A`: for a commutative ring `E`, an
`E`-algebra `A` with structure map `α` and a ring map `φ : A → R`, the scheme `Spec R` over
`Spec E` through `α` and `φ`, with its map `Spec φ` to `Spec A`. -/
abbrev affineTest (φ : A ⟶ R) : Site E (Over.mk (Spec.map α)) :=
  Over.mk (Over.homMk (Spec.map φ) rfl : Over.mk (Spec.map φ ≫ Spec.map α) ⟶ Over.mk (Spec.map α))

private abbrev Points (φ : A ⟶ R) :=
  (groupSets (topology E (Over.mk (Spec.map α))) (groupSheaf E G _)).obj.obj (op (affineTest α φ))

private abbrev Sections (N : Action (topology E (Over.mk (Spec.map α))) (groupSheaf E G _))
    (φ : A ⟶ R) := N.sheaf.obj.obj (op (affineTest α φ))

private def testMap {φ : A ⟶ R} {φ' : A ⟶ R'} (ψ : R ⟶ R') (h : φ ≫ ψ = φ') :
    affineTest α φ' ⟶ affineTest α φ :=
  Over.homMk (Over.homMk (Spec.map ψ) (by
    change Spec.map ψ ≫ Spec.map φ ≫ Spec.map α = Spec.map φ' ≫ Spec.map α
    rw [← Category.assoc, ← Spec.map_comp, h])) (by
    apply Over.OverMorphism.ext
    change Spec.map ψ ≫ Spec.map φ = Spec.map φ'
    rw [← Spec.map_comp, h])

variable {G α}

private abbrev resPoint {φ : A ⟶ R} {φ' : A ⟶ R'} (ψ : R ⟶ R') (h : φ ≫ ψ = φ')
    (g : Points G α φ) : Points G α φ' :=
  (groupSets (topology E (Over.mk (Spec.map α))) (groupSheaf E G _)).obj.map (testMap α ψ h).op g

private def toHom {φ : A ⟶ R} (g : Points G α φ) : Over.mk (Spec.map φ ≫ Spec.map α) ⟶ G :=
  ULift.down (α := Over.mk (Spec.map φ ≫ Spec.map α) ⟶ G) g

private theorem resPoint_one {φ : A ⟶ R} {φ' : A ⟶ R'} (ψ : R ⟶ R') (h : φ ≫ ψ = φ') :
    resPoint ψ h (1 : Points G α φ) = 1 :=
  map_one ((groupSheaf E G _).obj.map (testMap α ψ h).op).hom

-- The ring map of a group point over an affine test.
private def coord [IsAffine G.left] {φ : A ⟶ R} (g : Points G α φ) : Γ(G.left, ⊤) ⟶ R :=
  Spec.preimage ((toHom g).left ≫ G.left.isoSpec.hom)

private theorem coord_resPoint [IsAffine G.left] {φ : A ⟶ R} {φ' : A ⟶ R'} (ψ : R ⟶ R')
    (h : φ ≫ ψ = φ') (g : Points G α φ) : coord (resPoint ψ h g) = coord g ≫ ψ := by
  apply Spec.map_injective
  rw [Spec.map_comp, coord, coord, Spec.map_preimage, Spec.map_preimage, ← Category.assoc]
  rfl

private theorem coord_injective [IsAffine G.left] {φ : A ⟶ R} :
    Function.Injective (coord : Points G α φ → _) := by
  intro g g' h
  apply ULift.down_injective (α := Over.mk (Spec.map φ ≫ Spec.map α) ⟶ G)
  apply Over.OverMorphism.ext
  rw [← cancel_mono G.left.isoSpec.hom]
  exact Spec.preimage_injective h

/-- Two equivariant maps `a, b : N → N'` agree over a closed subscheme. Let `G` be an affine group
scheme over a commutative ring `E`, `A` an `E`-algebra, `N` and `N'` sheaves with `G`-action over
`Spec A` whose action-to-pair maps are isomorphisms, and `x` a section of `N` over `Spec R`, for a
ring map `φ : A → R`. Then there is an ideal `I` of `R` such that, for every ring map `ψ : R → R'`
and every section `y` of `N` over `Spec R'`, taken over `Spec A` through `φ` and `ψ`, the maps `a`
and `b` agree at `y` exactly when `ψ` vanishes on `I`. -/
private theorem exists_agreement_ideal [IsAffine G.left]
    {N N' : Action (topology E (Over.mk (Spec.map α))) (groupSheaf E G _)}
    (hN : IsIso (actionPair _ _ N)) (hN' : IsIso (actionPair _ _ N')) (a b : N ⟶ N')
    {φ : A ⟶ R} (x : Sections G α N φ) :
    ∃ I : Ideal R, ∀ {R' : CommRingCat.{0}} {φ' : A ⟶ R'} (ψ : R ⟶ R') (_ : φ ≫ ψ = φ')
      (y : Sections G α N φ'), ev a y = ev b y ↔ ∀ r ∈ I, ψ r = 0 := by
  obtain ⟨g, hg⟩ := exists_act_eq hN' (ev a x) (ev b x)
  refine ⟨Ideal.span (Set.range fun o ↦ coord g o - coord (1 : Points G α φ) o),
    fun {R' φ'} ψ h y ↦ ?_⟩
  have hy : ev a y = ev b y ↔
      ev a (res N (testMap α ψ h).op x) = ev b (res N (testMap α ψ h).op x) :=
    ⟨fun e ↦ ev_eq_of_eq hN a b (𝟙 _) e _, fun e ↦ ev_eq_of_eq hN a b (𝟙 _) e _⟩
  rw [hy, ev_res, ev_res, ← hg, res_act, eq_comm]
  refine (act_eq_self_iff hN').trans ?_
  change resPoint ψ h g = 1 ↔ Ideal.span _ ≤ RingHom.ker ψ.hom
  rw [← coord_injective.eq_iff, ← resPoint_one ψ h, coord_resPoint, coord_resPoint,
    Ideal.span_le, Set.range_subset_iff, CommRingCat.hom_ext_iff, RingHom.ext_iff]
  refine forall_congr' fun o ↦ ?_
  change ψ (coord g o) = ψ (coord (1 : Points G α φ) o) ↔
    ψ (coord g o - coord (1 : Points G α φ) o) = 0
  rw [map_sub, sub_eq_zero]

end Points

/-! ### Ideals on a flat cover -/

section FlatCover

variable {A ι : Type*} [CommRing A] [Finite ι] (R : ι → Type*) [∀ j, CommRing (R j)]
  [∀ j, Algebra A (R j)] [∀ j, Module.Flat A (R j)]
  (hs : ∀ 𝔭 : PrimeSpectrum A, ∃ j, 𝔭 ∈ Set.range (PrimeSpectrum.comap (algebraMap A (R j))))

include hs in
private theorem faithfullyFlat_pi : Module.FaithfullyFlat A (∀ j, R j) := by
  classical
  cases nonempty_fintype ι
  have : Module.Flat A (∀ j, R j) :=
    .of_linearEquiv (DirectSum.linearEquivFunOnFintype A ι R).symm
  apply Module.FaithfullyFlat.of_comap_surjective
  intro 𝔭
  obtain ⟨j, 𝔮, rfl⟩ := hs 𝔭
  exact ⟨PrimeSpectrum.comap (Pi.evalRingHom R j) 𝔮, rfl⟩

include hs in
-- Ideals `I j` on the members of a finite flat cover of `Spec A` are zero if they glue and vanish
-- on each member `C i` of a jointly injective family of `A`-algebras.
private theorem ideal_eq_bot_of_flat_cover (I : ∀ j, Ideal (R j))
    (glue : ∀ j k, ∀ x ∈ I k, (x ⊗ₜ 1 : R k ⊗[A] (R j ⧸ I j)) = 0)
    {κ : Type*} (C : κ → Type*) [∀ i, CommRing (C i)] [∀ i, Algebra A (C i)]
    (vanish : ∀ i j, ∀ x ∈ I j, (x ⊗ₜ 1 : R j ⊗[A] C i) = 0)
    (inj : ∀ a : A, (∀ i, algebraMap A (C i) a = 0) → a = 0) (k : ι) : I k = ⊥ := by
  classical
  cases nonempty_fintype ι
  have := faithfullyFlat_pi R hs
  have small (a : A) (ha : ∀ j, algebraMap A (R j) a ∈ I j) : a = 0 := by
    refine inj a fun i ↦ ?_
    apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := ∀ j, R j) (C i)
    apply (TensorProduct.piLeft A (C i) R).injective
    ext j
    have h := vanish i j _ (ha j)
    rw [Algebra.algebraMap_eq_smul_one, smul_tmul, ← Algebra.algebraMap_eq_smul_one] at h
    simpa using h
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  let φ : A →ₗ[A] ∀ j, R j ⧸ I j := LinearMap.pi fun j ↦ Algebra.linearMap A (R j ⧸ I j)
  have hφ : Function.Injective φ :=
    (injective_iff_map_eq_zero φ).2 fun a ha ↦ small a fun j ↦
      Ideal.Quotient.eq_zero_iff_mem.1 (congrFun ha j)
  have h : (x ⊗ₜ 1 : R k ⊗[A] A) = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := R k) φ hφ
    apply (TensorProduct.piRight A A (R k) fun j ↦ R j ⧸ I j).injective
    ext j
    rw [LinearMap.lTensor_tmul, map_zero, map_zero, piRight_apply, piRightHom_tmul]
    have : φ 1 j = 1 := map_one (algebraMap A (R j ⧸ I j))
    beta_reduce
    rw [this, glue j k x hx]
    rfl
  simpa using congrArg (TensorProduct.rid A (R k)) h

end FlatCover

/-! ### Comparison on a trivializing cover -/

section Cover

-- Every fpqc cover of an affine scheme is refined by a finite flat affine cover.
private theorem exists_finite_flat_cover {A : CommRingCat.{0}} {S : Sieve (Spec A)}
    (h : S ∈ fpqcTopology (Spec A)) :
    ∃ (ι : Type 1) (_ : Finite ι) (R : ι → CommRingCat.{0}) (φ : ∀ j, A ⟶ R j),
      (∀ j, (φ j).hom.Flat) ∧
      (∀ 𝔭 : PrimeSpectrum A, ∃ j, 𝔭 ∈ Set.range (PrimeSpectrum.comap (φ j).hom)) ∧
      (∀ j, S (Spec.map (φ j))) ∧
      Sieve.ofArrows (fun j ↦ Spec (R j)) (fun j ↦ Spec.map (φ j)) ∈ fpqcTopology (Spec A) := by
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at h
  obtain ⟨P, hP, hle⟩ := h
  obtain ⟨U, hU, rfl⟩ := mem_propQCPrecoverage_iff_exists_quasiCompactCover.1 hP
  obtain ⟨V, f, hV, -⟩ := QuasiCompactCover.exists_hom U
  have hf (j) : Spec.map (Spec.preimage (V.f j)) = V.f j := Spec.map_preimage _
  refine ⟨V.I₀, hV, V.X, fun j ↦ Spec.preimage (V.f j), fun j ↦ ?_, fun 𝔭 ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [← Flat.SpecMap_iff, hf]
    exact V.map_prop j
  · obtain ⟨𝔮, h𝔮⟩ := V.covers 𝔭
    refine ⟨V.idx 𝔭, 𝔮, ?_⟩
    rw [← hf] at h𝔮
    exact h𝔮
  · have h : S (f.h₀ j ≫ U.f (f.s₀ j)) := S.downward_closed (hle _ _ ⟨f.s₀ j⟩) _
    have he : f.h₀ j ≫ U.f (f.s₀ j) = V.f j := f.w₀ j
    rwa [hf, ← he]
  · simp only [hf]
    exact Precoverage.generate_mem_toGrothendieck
      (mem_propQCPrecoverage_iff_exists_quasiCompactCover.2 ⟨V.cover, inferInstance, rfl⟩)

variable {E : Type} [CommRing E] {G : Over (Spec (.of E))} [GrpObj G]
  {A : CommRingCat.{0}} {α : CommRingCat.of E ⟶ A}
  {N N' : Action (topology E (Over.mk (Spec.map α))) (groupSheaf E G _)}

/-- For a group scheme `G` over a commutative ring `E` and an `E`-algebra `A`, an fpqc `G`-torsor
`N` over `Spec A` has sections over every member of some finite, flat and jointly surjective family
of affine schemes over `Spec A`, and this family covers the terminal object of the fpqc site of
`Spec A`. -/
private theorem exists_trivializing_cover
    (hN : IsTorsor _ _ N) :
    ∃ (ι : Type 1) (_ : Finite ι) (R : ι → CommRingCat.{0}) (φ : ∀ j, A ⟶ R j),
      (∀ j, (φ j).hom.Flat) ∧
      (∀ 𝔭 : PrimeSpectrum A, ∃ j, 𝔭 ∈ Set.range (PrimeSpectrum.comap (φ j).hom)) ∧
      (∀ j, Nonempty (Sections G α N (φ j))) ∧
      (topology E (Over.mk (Spec.map α))).CoversTop fun j ↦ affineTest α (φ j) := by
  let I : Site E (Over.mk (Spec.map α)) := Over.mk (𝟙 (Over.mk (Spec.map α)))
  have hs : Sheaf.IsLocallySurjective (terminal.from N.sheaf) :=
    (Sheaf.isLocallySurjective_iff_epi _).2 hN.1
  let t : (⊤_ Sheaf (topology E (Over.mk (Spec.map α))) (Type 1)).obj.obj (op I) :=
    (terminal.from (Sheaf.terminal (topology E (Over.mk (Spec.map α)))
      Types.isTerminalPUnit.{1})).hom.app (op I) PUnit.unit
  have hS := Presheaf.imageSieve_mem (topology E (Over.mk (Spec.map α)))
    (terminal.from N.sheaf).hom t
  rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff] at hS
  obtain ⟨ι, hι, R, φ, hφ, hsurj, hmem, hgen⟩ := exists_finite_flat_cover hS
  refine ⟨ι, hι, R, φ, hφ, hsurj, fun j ↦ ?_, ?_⟩
  · have h := hmem j
    rw [Sieve.overEquiv_iff, Sieve.overEquiv_iff] at h
    obtain ⟨x, -⟩ := h
    exact ⟨N.sheaf.obj.map (Over.homMk (𝟙 _) (by simp) : affineTest α (φ j) ⟶ _).op x⟩
  · rw [GrothendieckTopology.coversTop_iff_of_isTerminal _ I Over.mkIdTerminal]
    have hT : Sieve.ofArrows (fun j ↦ affineTest α (φ j))
        (fun j ↦ (Over.homMk (affineTest α (φ j)).hom (Category.comp_id _) : _ ⟶ I)) ∈
          topology E (Over.mk (Spec.map α)) I := by
      rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows,
        GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
      exact hgen
    refine GrothendieckTopology.superset_covering _ (fun Z f hf ↦ ?_) hT
    obtain ⟨j, v, -⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hf
    exact ⟨j, ⟨v⟩⟩

private theorem ev_eq_of_flat_cover [IsAffine G.left] (hN : IsIso (actionPair _ _ N))
    (hN' : IsIso (actionPair _ _ N')) (a b : N ⟶ N')
    {ι : Type*} [Finite ι] (R : ι → CommRingCat.{0}) (φ : ∀ j, A ⟶ R j)
    (hφ : ∀ j, (φ j).hom.Flat)
    (hs : ∀ 𝔭 : PrimeSpectrum A, ∃ j, 𝔭 ∈ Set.range (PrimeSpectrum.comap (φ j).hom))
    (x : ∀ j, Sections G α N (φ j))
    {κ : Type*} (C : κ → CommRingCat.{0}) (ψ : ∀ i, A ⟶ C i)
    (inj : ∀ r : A, (∀ i, ψ i r = 0) → r = 0)
    (test : ∀ i, ∃ y : Sections G α N (ψ i), ev a y = ev b y) (j : ι) :
    ev a (x j) = ev b (x j) := by
  choose I hI using fun j ↦ exists_agreement_ideal hN hN' a b (x j)
  let (j : ι) : Algebra A (R j) := (φ j).hom.toAlgebra
  let (i : κ) : Algebra A (C i) := (ψ i).hom.toAlgebra
  have (j : ι) : Module.Flat A (R j) := hφ j
  have vanish (B : Type) [CommRing B] [Algebra A B]
      (y : Sections G α N (CommRingCat.ofHom (algebraMap A B))) (hy : ev a y = ev b y) (k : ι)
      (r : R k) (hr : r ∈ I k) : (r ⊗ₜ 1 : R k ⊗[A] B) = 0 := by
    let u : CommRingCat.of B ⟶ .of (R k ⊗[A] B) :=
      CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom
    let v : R k ⟶ .of (R k ⊗[A] B) := CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
    have huv : φ k ≫ v = CommRingCat.ofHom (algebraMap A B) ≫ u :=
      CommRingCat.hom_ext Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
    refine (hI k v huv (res N (testMap α u rfl).op y)).1 ?_ r hr
    rw [ev_res, ev_res, hy]
  have key : I j = ⊥ := by
    refine ideal_eq_bot_of_flat_cover (A := A) (fun j ↦ R j) hs I (fun j ↦ ?_)
      (fun i ↦ C i) (fun i ↦ ?_) inj j
    · let q : R j ⟶ .of (R j ⧸ I j) := CommRingCat.ofHom (Ideal.Quotient.mk (I j))
      exact vanish (R j ⧸ I j) (res N (testMap α q rfl).op (x j))
        ((hI j q rfl _).2 fun r ↦ Ideal.Quotient.eq_zero_iff_mem.2)
    · obtain ⟨y, hy⟩ := test i
      exact vanish (C i) y hy
  exact (hI j (𝟙 _) (Category.comp_id _) _).2 fun r hr ↦ by simpa [key] using hr

/-- **Maps of fpqc torsors are detected by injective families of affine tests.** Let `E` be a
commutative ring, `G` an affine group scheme over `E`, `A` an `E`-algebra with structure map `α`,
and `N`, `N'` two fpqc `G`-torsors over `Spec A`. Let `ψ i : A → C i` be a family of ring maps such
that only `0` lies in all their kernels. If for every `i` two equivariant maps `a, b : N → N'` agree
at some section of `N` over `Spec (C i)`, then `a = b`. -/
theorem hom_ext_of_injective_tests [IsAffineHom G.hom]
    {N N' : Action (topology E (Over.mk (Spec.map α))) (groupSheaf E G (Over.mk (Spec.map α)))}
    (hN : IsTorsor _ _ N) (hN' : IsTorsor _ _ N') (a b : N ⟶ N')
    {κ : Type*} (C : κ → CommRingCat.{0}) (ψ : ∀ i, A ⟶ C i)
    (inj : ∀ r : A, (∀ i, ψ i r = 0) → r = 0)
    (test : ∀ i, ∃ y : N.sheaf.obj.obj (op (affineTest α (ψ i))),
      a.val.hom.app (op (affineTest α (ψ i))) y = b.val.hom.app (op (affineTest α (ψ i))) y) :
    a = b := by
  have : IsAffine G.left := isAffine_of_isAffineHom G.hom
  obtain ⟨ι, _, R, φ, hφ, hs, hx, hcov⟩ := exists_trivializing_cover hN
  have h := ev_eq_of_flat_cover hN.2 hN'.2 a b R φ hφ hs (fun j ↦ (hx j).some) C ψ inj test
  apply Subtype.ext
  apply Sheaf.hom_ext
  ext Y y
  refine (((isSheaf_iff_isSheaf_of_type _ _).1 N'.sheaf.property).isSeparated _
    (hcov Y.unop)).ext fun Z f ⟨j, ⟨u⟩⟩ ↦ ?_
  have he := ev_eq_of_eq hN.2 a b u.op (h j) (res N f.op y)
  rwa [ev_res, ev_res] at he

end Cover

end MathlibExt.AlgebraicGeometry.FpqcTorsorMorphisms
