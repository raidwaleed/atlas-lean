/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PDivisibleHodgeTateRealizationModels
import MathlibExt.AlgebraicGeometry.PDivisibleGeometricTate
import MathlibExt.AlgebraicGeometry.PDivisibleHodgeTateRealization
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The geometric Hodge–Tate map

The integral Hodge–Tate map has the prescribed finite Cartier dlogs at all levels.
Its scalar extension to the generic field has the prescribed values on pure tensors.

Sources, carried over from the original statement and its definitions:
Scholze--Weinstein, arXiv:1211.6357v2, Sections 1--3 and 5.1 (not read; unverified);
Messing, The crystals associated to Barsotti--Tate groups, Chapter II (not read; unverified);
Tate, p-divisible groups (1967) (not read; unverified).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace WantedExt.AlgebraicGeometry.PDivisibleHodgeTateRealization

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open AlgebraicallyClosedPadicTests PDivisibleGroupSchemes PDivisibleCartierTowerModels
open PDivisibleLieModels PDivisibleFormalCartierCotangentModels PDivisibleHodgeTateRealizationModels
open PDivisibleTangentTests FiniteCartierCharacterModels
open scoped _root_.CategoryTheory.MonObj

section Integral

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
  {G : PDivisibleGroup (Spec (.of R)) p} {D : CartierDualTower p R G}
  {L : LieModel p R D.group} (B : CotangentBridge p R G D L)

open PDivisibleFiniteTangentModels PDivisibleGeometricTateModels PDivisibleGeometricTate in
private theorem tangent_range (H : PDivisibleGroup (Spec (.of R)) p) (n : ℕ) (T : Test p R) :
    Function.Injective ((tangentInclusion p R H n).app T) ∧
      ∀ x, (p ^ n : ℕ) • x = 0 ↔ ∃ y, (tangentInclusion p R H n).app T y = x := by
  let u := PDivisibleFiniteTangentModels.evaluation p R H n
  let v := Functor.whiskerRight (PDivisibleLieModels.evaluation p R H) CommGrpCat.toAddCommGrp
  let i := extensionInclusion p R H n
  let j := baseInclusion p R H n
  have hi : Function.Injective (i.app T) := fun _ _ h =>
    (finite_to_torsion_bijective p _ H (extensionScheme p R T) n).1 (Subtype.ext h)
  have hj : Function.Injective (j.app T) := fun _ _ h =>
    (finite_to_torsion_bijective p _ H (baseScheme p R T) n).1 (Subtype.ext h)
  have hu := (AddCommGrpCat.mono_iff_injective ((kernel.ι u).app T)).mp (by infer_instance)
  have hv := (AddCommGrpCat.mono_iff_injective ((kernel.ι v).app T)).mp (by infer_instance)
  have comm (y : (kernel u).obj T) :
      (kernel.ι v).app T ((tangentInclusion p R H n).app T y) = i.app T ((kernel.ι u).app T y) := by
    have h : tangentInclusion p R H n ≫ kernel.ι v = kernel.ι u ≫ i := kernel.lift_ι _ _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h T) y
  constructor
  · intro x y h
    apply hu
    apply hi
    rw [← comm, ← comm, h]
  intro x
  constructor
  · intro hx
    let z : TorsionLevel p _ H (extensionScheme p R T) n :=
      ⟨(kernel.ι v).app T x, AddSubgroup.torsionBy.nsmul_iff.mpr
        ((map_nsmul ((kernel.ι v).app T).hom (p ^ n) x).symm.trans
          ((congrArg ((kernel.ι v).app T).hom hx).trans (map_zero _)))⟩
    obtain ⟨w, hw⟩ := (finite_to_torsion_bijective p _ H (extensionScheme p R T) n).2 z
    have hw' : i.app T w = (kernel.ι v).app T x := congrArg Subtype.val hw
    have hw0 : u.app T w = 0 := by
      apply hj
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (augmentation_square p R H n) T) w
      change v.app T (i.app T w) = j.app T (u.app T w) at h
      rw [← h, hw', map_zero]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (kernel.condition v) T) x
    let E := (evaluation (Test p R) AddCommGrpCat.{0}).obj T
    let a : (u.app T).hom.ker := ⟨w, hw0⟩
    let b := (AddCommGrpCat.kernelIsoKer (u.app T)).inv a
    refine ⟨(PreservesKernel.iso E u).inv b, hv ?_⟩
    rw [comm, ← hw']
    apply congrArg (i.app T)
    exact (ConcreteCategory.congr_hom (PreservesKernel.iso_inv_ι E u) b).trans
      (ConcreteCategory.congr_hom (AddCommGrpCat.kernelIsoKer_inv_comp_ι (u.app T)) a)
  · rintro ⟨y, rfl⟩
    apply hv
    rw [map_nsmul, comm, ← map_nsmul, map_zero]
    exact (congrArg (i.app T) (finite_point_torsion p _ H (extensionScheme p R T) n
      ((kernel.ι u).app T y))).trans (map_zero _)

private theorem projection_test (n k : ℕ) (M : Type) [AddCommGroup M] [Module R M]
    (hM : Module.IsTorsionBySet R M (Ideal.span {(p : R)} ^ k : Ideal R)) :
    Function.Injective (fun f : DualFiniteCotangent p R G n →ₗ[R] M => f.comp (B.projection n)) ∧
      ∀ f : L.cotangent →ₗ[R] M, (p ^ n : ℕ) • f = 0 ↔
        ∃ g : DualFiniteCotangent p R G n →ₗ[R] M, g.comp (B.projection n) = f := by
  let I := Ideal.span {(p : R)} ^ k
  let _ := hM.module
  let T : Test p R :=
    { algebra := CommAlgCat.of R (R ⧸ I)
      module := ModuleCat.of (R ⧸ I) M
      nilpotent := by
        refine ⟨k, ?_⟩
        change (p : R ⧸ I) ^ k = 0
        rw [← map_natCast (Ideal.Quotient.mk I), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) _ }
  obtain ⟨hi, hr⟩ := tangent_range D.group n T
  have hL := ConcreteCategory.bijective_of_isIso (L.representation.hom.app T)
  have hB := ConcreteCategory.bijective_of_isIso ((B.finite n).hom.app T)
  constructor
  · intro f g hfg
    have he := hi ((B.tangent_normalization n T f).symm.trans
      ((congrArg (fun a : L.cotangent →ₗ[R] M => L.representation.hom.app T (ModuleCat.ofHom a))
        hfg).trans (B.tangent_normalization n T g)))
    exact congrArg ModuleCat.Hom.hom (hB.1 he)
  intro f
  let a : (cotangentFunctor p R L.cotangent).obj T := ModuleCat.ofHom f
  have he : (p ^ n : ℕ) • f = 0 ↔ (p ^ n : ℕ) • (L.representation.hom.app T a) = 0 := by
    rw [← map_nsmul, ← map_zero (L.representation.hom.app T).hom, hL.1.eq_iff]
    constructor
    · intro h
      exact ModuleCat.hom_ext h
    · intro h
      exact congrArg ModuleCat.Hom.hom h
  rw [he, hr]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := hB.2 y
    refine ⟨ModuleCat.Hom.hom g, ?_⟩
    exact congrArg ModuleCat.Hom.hom (hL.1 ((B.tangent_normalization n T _).trans hy))
  · rintro ⟨g, rfl⟩
    exact ⟨_, (B.tangent_normalization n T g).symm⟩

private theorem projection_spec [IsAdicComplete (Ideal.span {(p : R)}) R] (n : ℕ) :
    Function.Surjective (B.projection n) ∧
      LinearMap.ker (B.projection n) = Ideal.span {(p : R)} ^ n • ⊤ := by
  let I := Ideal.span {(p : R)}
  let W := DualFiniteCotangent p R G n
  let π := B.projection n
  have hfin : Module.Finite R W := by
    let A := dualAugmentedAlgebra R (Coordinate R (finiteLevel p R G n))
    have : Module.Finite R A.ring := by
      change Module.Finite R (MathlibExt.ConvolutionDual R (Coordinate R (finiteLevel p R G n)))
      infer_instance
    let u : A.ring →ₗ[R] A.ideal R :=
      (LinearMap.id - (Algebra.linearMap R A.ring).comp A.augmentation.toLinearMap).codRestrict
        ((A.ideal R).restrictScalars R) (by
          intro x
          change A.augmentation (x - algebraMap R A.ring (A.augmentation x)) = 0
          rw [map_sub, A.augmentation.commutes, Algebra.algebraMap_self_apply, sub_self])
    have hu : Function.Surjective u := by
      intro x
      refine ⟨x.val, Subtype.ext ?_⟩
      change x.val - algebraMap R A.ring (A.augmentation x.val) = x.val
      rw [show A.augmentation x.val = 0 from x.property, map_zero, sub_zero]
    have := Module.Finite.of_surjective u hu
    exact Module.Finite.of_surjective ((A.ideal R).toCotangent.restrictScalars R)
      (A.ideal R).toCotangent_surjective
  -- The reduction modulo p^(n+1) of W is killed by p^n. Nakayama removes the reduction.
  have ht : Module.IsTorsionBySet R W (I ^ n : Ideal R) := by
    let N := (I ^ (n + 1) • ⊤ : Submodule R W)
    obtain ⟨hi, hr⟩ := projection_test B n (n + 1) _
      (Module.isTorsionBySet_quotient_ideal_smul W (I ^ (n + 1)))
    have he : (p ^ n : ℕ) • N.mkQ = 0 := by
      apply hi
      have h := (hr (N.mkQ.comp π)).mpr ⟨N.mkQ, rfl⟩
      exact h
    have hle : (I ^ n • ⊤ : Submodule R W) ≤ I • (I ^ n • ⊤ : Submodule R W) := by
      rw [← mul_smul, ← pow_succ']
      apply Submodule.smul_le.mpr
      intro r hr w _
      rw [show I ^ n = Ideal.span {(p : R) ^ n} from Ideal.span_singleton_pow _ _] at hr
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hr
      rw [mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
      apply (Submodule.Quotient.mk_eq_zero N).mp
      change N.mkQ _ = 0
      rw [map_nsmul]
      exact DFunLike.congr_fun he (b • w)
    have hfg : I.FG := Submodule.fg_span_singleton _
    have hb := Submodule.eq_bot_of_le_smul_of_le_jacobson I _
      (Submodule.FG.smul (Ideal.FG.pow hfg) hfin.fg_top) hle (IsAdicComplete.le_jacobson I)
    intro w r
    exact (show r.val • w ∈ (⊥ : Submodule R W) from hb ▸
      Submodule.smul_mem_smul r.property (Submodule.mem_top : w ∈ (⊤ : Submodule R W)))
  let K := (I ^ n • ⊤ : Submodule R L.cotangent)
  have hk : K ≤ LinearMap.ker π := by
    apply Submodule.smul_le.mpr
    intro r hr w _
    rw [LinearMap.mem_ker, map_smul]
    exact @ht (π w) ⟨r, hr⟩
  obtain ⟨f, hf⟩ := (projection_test B n n _
    (Module.isTorsionBySet_quotient_ideal_smul L.cotangent (I ^ n))).2 K.mkQ |>.mp (by
      ext x
      change (p ^ n : ℕ) • K.mkQ x = 0
      rw [← map_nsmul]
      apply (Submodule.Quotient.mk_eq_zero K).mpr
      rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) _)
        trivial)
  have hπ : (K.liftQ π hk).comp f = LinearMap.id := by
    apply (projection_test B n n W ht).1
    change ((K.liftQ π hk).comp f).comp π = LinearMap.id.comp π
    rw [LinearMap.comp_assoc, show f.comp π = K.mkQ from hf]
    rfl
  constructor
  · intro w
    obtain ⟨x, hx⟩ := K.mkQ_surjective (f w)
    exact ⟨x, (congrArg (K.liftQ π hk) hx).trans (DFunLike.congr_fun hπ w)⟩
  · apply le_antisymm _ hk
    intro x hx
    apply (Submodule.Quotient.mk_eq_zero K).mp
    change K.mkQ x = 0
    rw [← hf, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]

open MathlibExt MathlibExt.FiniteLocallyFreeCommAffineGroupSchemeCat in
private theorem point_naturality {X Y : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)}
    (f : X ⟶ Y) (x : BaseTest R ⟶ X.obj.obj.X) :
    (coordinatePointHom R Y (x ≫ (finiteForget R).map f)).ofConv =
      (coordinatePointHom R X x).ofConv.comp
        (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordinateMap R X f)).toAlgHom := by
  let E := commHopfAlgCatOpEquivAffineGroupSchemeCat (.of R)
  let F := (affineGroupSchemeProperty (.of R)).ι
  let α := commHopfAlgCatOpEquivAffineGroupSchemeCat.functorCompιIso (.of R)
  let A := (finiteLocallyFreeCommAffineGroupSchemeProperty (.of R)).ι
  open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
    let β := inverseCompιIso R
  let γ := Functor.whiskerRight (Functor.whiskerLeft A E.counitIso.inv) F ≫
    Functor.whiskerLeft (A ⋙ E.inverse) α.hom ≫ Functor.whiskerRight β.inv (hopfSpec (.of R))
  have he (Z : FiniteLocallyFreeCommAffineGroupSchemeCat (.of R)) :
      (coordinateSchemeIso R Z).inv = γ.app Z := by
    simp only [coordinateSchemeIso, hopfSpecCoordinateHopfAlgebraIso, Iso.trans_inv,
      Iso.symm_inv, Functor.mapIso_inv, Functor.preimageIso_inv, Functor.map_preimage,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [AffineGroupSchemeCat.hopfSpecCoordinateHopfAlgebraIso, Iso.trans_inv,
      Functor.mapIso_inv, Iso.symm_inv, Category.assoc]
    rfl
  have hn : f.hom.hom ≫ (coordinateSchemeIso R Y).inv =
      (coordinateSchemeIso R X).inv ≫ (hopfSpec (.of R)).map (coordinateMap R X f).hom.op := by
    rw [he, he]
    exact γ.naturality f
  let a := (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordinateMap R X f)).toAlgHom
  apply WithConv.toConv_injective
  apply (Spec.mapMulEquiv (R := R) (S := Coordinate R Y) (T := R)).injective
  change Spec.mapMulEquiv (coordinatePointAt R Y R (x ≫ (finiteForget R).map f)) = _
  rw [coordinate_point_recovers, Category.assoc]
  have h := congrArg (fun t => (Grp.forget _).map t) hn
  simp only [Functor.map_comp] at h
  change x ≫ (Grp.forget _).map f.hom.hom ≫ (Grp.forget _).map (coordinateSchemeIso R Y).inv = _
  rw [h, ← Category.assoc]
  change (x ≫ (coordinateSchemeIso R X).inv.hom.hom) ≫ _ = _
  rw [← coordinate_point_recovers R X R x]
  apply Over.OverMorphism.ext
  exact (Spec.map_comp (CommRingCat.ofHom a.toRingHom)
    (CommRingCat.ofHom (coordinatePointHom R X x).ofConv.toRingHom)).symm

private theorem dlog_transition (n m : ℕ) (h : n ≤ m) (x : BaseTest R ⟶ G.levels.obj m) :
    finiteCotangentTransition p R G n m h (geometricFiniteDlog p R G m (Additive.ofMul x)) =
      geometricFiniteDlog p R G n (Additive.ofMul (x ≫ divisionBetween (G := G) n m h)) := by
  let A := dualAugmentedAlgebra R (Coordinate R (finiteLevel p R G m))
  let B' := dualAugmentedAlgebra R (Coordinate R (finiteLevel p R G n))
  let f := finiteDivisionBetween (G := G) n m h
  let φ := MathlibExt.FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
    (coordinateMap R (finiteLevel p R G m) f)
  let u := dualAugmentedMap R _ _ φ
  let y := x ≫ divisionBetween (G := G) n m h
  let a := rootCharacter R _ p m (finiteCoordinateRoots p R G m x)
  let b := rootCharacter R _ p n (finiteCoordinateRoots p R G n y)
  change Ideal.mapCotangent (A.ideal R) (B'.ideal R) u.map (u.ideal_compatible R)
      ((A.ideal R).toCotangent (IntegralRootDlogModels.basedOrigin p R A m a)) =
    (B'.ideal R).toCotangent (IntegralRootDlogModels.basedOrigin p R B' n b)
  rw [Ideal.mapCotangent_toCotangent]
  apply congrArg (B'.ideal R).toCotangent
  apply Subtype.ext
  change u.map ((a.val : A.ring) - 1) = (b.val : B'.ring) - 1
  rw [map_sub, map_one]
  apply congrArg (· - 1)
  change MathlibExt.ConvolutionDual.map R φ (pointCharacter R _
      (coordinatePointHom R (finiteLevel p R G m) x)).val =
    (pointCharacter R _ (coordinatePointHom R (finiteLevel p R G n) y)).val
  apply WithConv.ofConv_injective
  apply LinearMap.ext
  intro z
  rw [MathlibExt.ConvolutionDual.map_apply_apply]
  exact (DFunLike.congr_fun (point_naturality f x) z).symm

private theorem complete_cotangent (I : Ideal R) [IsAdicComplete I R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    IsAdicComplete I M := by
  obtain ⟨n, f, g, _, hg, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let e := AdicCompletion.piEquivOfFintype I (fun _ : Fin n => R)
  have hb : Function.Bijective (AdicCompletion.of I (Fin n → R)) := by
    apply (Function.Bijective.of_comp_iff' e.bijective _).mp
    have he : e ∘ AdicCompletion.of I (Fin n → R) =
        Pi.map (fun _ : Fin n => AdicCompletion.of I R) := by
      funext x i
      simp [e, AdicCompletion.pi, AdicCompletion.map_of]
    rw [he]
    exact Function.Bijective.piMap fun _ => AdicCompletion.of_bijective I R
  rw [← AdicCompletion.of_bijective_iff]
  constructor
  · intro x y h
    apply hg
    apply hb.1
    rw [← AdicCompletion.map_of, ← AdicCompletion.map_of, h]
  · intro x
    obtain ⟨y, hy⟩ := hb.2 (AdicCompletion.map I g x)
    refine ⟨f y, ?_⟩
    rw [← AdicCompletion.map_of, hy, AdicCompletion.map_comp_apply, hfg, AdicCompletion.map_id]
    rfl

private theorem lift_values [IsAdicComplete (Ideal.span {(p : R)}) R]
    (d : ∀ n, DualFiniteCotangent p R G n)
    (hd : ∀ n m (h : n ≤ m), finiteCotangentTransition p R G n m h (d m) = d n) :
    ∃! w : L.cotangent, ∀ n, B.projection n w = d n := by
  have := L.finite
  have := L.projective
  have hc := complete_cotangent (Ideal.span {(p : R)}) L.cotangent
  have he (n : ℕ) (x y : L.cotangent) :
      x ≡ y [SMOD Ideal.span {(p : R)} ^ n • (⊤ : Submodule R L.cotangent)] ↔
        B.projection n x = B.projection n y := by
    rw [SModEq.sub_mem, ← (projection_spec B n).2, LinearMap.mem_ker, map_sub, sub_eq_zero]
  choose z hz using fun n => (projection_spec B n).1 (d n)
  obtain ⟨w, hw⟩ := hc.prec (f := z) (by
    intro n m h
    rw [he, hz, ← B.transitions n m h, LinearMap.comp_apply, hz, hd])
  have hw' (n : ℕ) : B.projection n w = d n := ((he n _ _).mp (hw n)).symm.trans (hz n)
  refine ⟨w, hw', fun y hy => ?_⟩
  exact (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(p : R)})).mpr
    fun n => (he n _ _).mpr ((hy n).trans (hw' n).symm)

end Integral

variable {p : ℕ} [Fact p.Prime] {C : FieldTest p} {G : PDivisibleGroup (IntegralScheme p C) p}
  {D : CartierDualTower p (integers p C) G} {L : LieModel p (integers p C) D.group}
  (P : IntegralProjectionSystem p C G) (B : CotangentBridge p (integers p C) G D L)

private theorem integral_map :
    ∃ f : Tate p C G →ₗ[PadicInt p] IntegralTarget p C G D L, ∀ n x,
      B.projection n (f x) =
        geometricFiniteDlog p (integers p C) G n (Additive.ofMul (P.point n x).val) := by
  have := integers_adic_complete p C
  let d (n : ℕ) : Tate p C G →+ DualFiniteCotangent p (integers p C) G n :=
    (geometricFiniteDlog p (integers p C) G n).comp
      { toFun := fun x => Additive.ofMul (P.point n x).val
        map_zero' := congrArg Additive.ofMul (P.zero n)
        map_add' := fun x y => congrArg Additive.ofMul (P.addition n x y) }
  have hu (x : Tate p C G) := lift_values B (fun n => d n x) (by
    intro n m h
    refine (dlog_transition n m h (P.point m x).val).trans ?_
    apply congrArg (geometricFiniteDlog p (integers p C) G n)
    apply congrArg Additive.ofMul
    suffices ∀ k (e : m = k + n), (P.point m x).val ≫
        G.levels.map (homOfLE e.le) ≫ G.divide k n = (P.point n x).val from
      this (m - n) (Nat.sub_add_cancel h).symm
    intro k e
    subst m
    simpa using P.division k n x)
  choose f hf using fun x => (hu x).exists
  let a : Tate p C G →+ IntegralTarget p C G D L :=
    { toFun := f
      map_zero' := (hu 0).unique (hf 0) (fun n => by rw [map_zero, map_zero])
      map_add' := fun x y => (hu (x + y)).unique (hf _)
        (fun n => by rw [map_add, hf, hf, map_add]) }
  refine ⟨{ a with map_smul' := ?_ }, fun n x => hf x n⟩
  intro r x
  apply (hu (r • x)).unique (hf _)
  intro n
  have hz (y : IntegralTarget p C G D L) : B.projection n ((p ^ n : ℕ) • y) = 0 := by
    rw [← LinearMap.mem_ker, (projection_spec B n).2, Ideal.span_singleton_pow]
    change (p ^ n : ℕ) • (show L.cotangent from y) ∈ _
    rw [← Nat.cast_smul_eq_nsmul (integers p C), Nat.cast_pow]
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) trivial
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n r)
  rw [← hf (r • x) n]
  change B.projection n (r • a x) = B.projection n (a (r • x))
  rw [sub_eq_iff_eq_add.mp hs, ← Nat.cast_pow, add_smul, add_smul, mul_smul, mul_smul]
  simp only [Nat.cast_smul_eq_nsmul, map_add, map_nsmul]
  have hz' (y : IntegralTarget p C G D L) : (p ^ n : ℕ) • B.projection n y = 0 := by
    rw [← map_nsmul, hz]
  rw [hz', hz']

/-- The Hodge–Tate map of a $p$-divisible group over $\mathcal{O}_C$: let $p$ be a prime and $C$ an
algebraically closed complete non-archimedean normed field extension of $\mathbb{Q}_p$ whose norm
extends that of $\mathbb{Q}_p$, $G$ a $p$-divisible group over $\mathcal{O}_C$ with a Cartier dual
tower $D$, $L$ a Lie model of $D$ with cotangent module $\omega$, $P$ a system of integral finite
projections of the Tate points of $G$ (`IntegralProjectionSystem`), and $B$ a comparison of $\omega$
with the finite Cartier cotangents (`CotangentBridge`). Then there is a $\mathbb{Z}_p$-linear map
$T_p G \to \omega$ sending each $x$ to an element whose projection at every level $n$ is the finite
dlog of the integral point $P_n(x)$, together with a $C$-linear map
$T_p G \otimes_{\mathbb{Z}_p} C \to \omega \otimes_{\mathcal{O}_C} C$ sending $c \otimes x$ to $c$
times the image of $x$ (`HodgeTateMap`). -/
public def geometricHodgeTateMap
    (p : ℕ) [Fact p.Prime] (C : FieldTest p)
    (G : PDivisibleGroup (IntegralScheme p C) p)
    (D : CartierDualTower p (integers p C) G)
    (L : LieModel p (integers p C) D.group)
    (P : IntegralProjectionSystem p C G)
    (B : CotangentBridge p (integers p C) G D L) : HodgeTateMap p C G D L P B := by
  let f := (integral_map P B).choose
  let X := ModuleCat.of (PadicInt p) (Tate p C G)
  let Y := RationalTarget p C G D L
  let e := (ModuleCat.extendRestrictScalarsAdj (genericPadicScalars p C)).homEquiv X Y
  let g : X ⟶ (ModuleCat.restrictScalars (genericPadicScalars p C)).obj Y :=
    ModuleCat.ofHom f ≫ (ModuleCat.restrictScalars (padicIntegerScalars p C)).map
      ((ModuleCat.extendRestrictScalarsAdj (integerInclusion p C)).unit.app L.cotangent) ≫
      (ModuleCat.restrictScalarsComp (padicIntegerScalars p C) (integerInclusion p C)).inv.app Y
  refine ⟨f, (integral_map P B).choose_spec, (e.symm g).hom, ?_⟩
  intro c x
  rw [map_smul]
  exact congrArg (c • ·) (ConcreteCategory.congr_hom (e.apply_symm_apply g) x)

end WantedExt.AlgebraicGeometry.PDivisibleHodgeTateRealization
