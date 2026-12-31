/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGConeShift
public import MathlibExt.Algebra.Homology.HomotopyCategory.RawCochainCoproduct
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
import MathlibExt.CategoryTheory.DGModuleAcyclicHom

/-!
# Maps out of cofibrant DG modules and detection by representable modules

We give elementwise criteria for quasi-isomorphisms and a cohomological
form of the DG Yoneda calculation. Maps out of cofibrant modules into
pointwise acyclic modules vanish up to homotopy.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCellularAdjoints
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGConeShift
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open CochainComplex CochainComplex.HomComplex

universe v u₁ u₂ w

section Elements

variable {R : Type*} [CommRing R] {K L : CochainComplex (ModuleCat R) ℤ}

/- A chain map of complexes of modules is a quasi-isomorphism if it is injective and surjective
on cohomology, elementwise. -/
theorem quasiIso_of_elements (f : K ⟶ L)
    (inj : ∀ (n : ℤ) (z : K.X (n + 1)), (K.d (n + 1) (n + 1 + 1)).hom z = 0 →
      ∀ w : L.X n, (L.d n (n + 1)).hom w = (f.f (n + 1)).hom z → ∃ v, (K.d n (n + 1)).hom v = z)
    (surj : ∀ (n : ℤ) (w : L.X (n + 1)), (L.d (n + 1) (n + 1 + 1)).hom w = 0 →
      ∃ (z : K.X (n + 1)) (v : L.X n), (K.d (n + 1) (n + 1 + 1)).hom z = 0 ∧
        (f.f (n + 1)).hom z = w + (L.d n (n + 1)).hom v) :
    QuasiIso f := by
  rw [quasiIso_iff_exists]
  rintro n _ _ rfl rfl
  exact ⟨inj n, surj n⟩

/- A quasi-isomorphism of complexes of modules is injective on cohomology, elementwise. -/
theorem elements_injective_of_quasiIso (f : K ⟶ L) (hf : QuasiIso f)
    (n : ℤ) (z : K.X (n + 1)) (hz : (K.d (n + 1) (n + 1 + 1)).hom z = 0)
    (w : L.X n) (hw : (L.d n (n + 1)).hom w = (f.f (n + 1)).hom z) :
    ∃ v, (K.d n (n + 1)).hom v = z :=
  ((quasiIso_iff_exists f).1 hf n _ _ rfl rfl).1 z hz w hw

/- A quasi-isomorphism of complexes of modules is surjective on cohomology, elementwise. -/
theorem elements_surjective_of_quasiIso (f : K ⟶ L) (hf : QuasiIso f)
    (n : ℤ) (w : L.X (n + 1)) (hw : (L.d (n + 1) (n + 1 + 1)).hom w = 0) :
    ∃ (z : K.X (n + 1)) (v : L.X n), (K.d (n + 1) (n + 1 + 1)).hom z = 0 ∧
        (f.f (n + 1)).hom z = w + (L.d n (n + 1)).hom v :=
  ((quasiIso_iff_exists f).1 hf n _ _ rfl rfl).2 w hw

end Elements

section Cochain

variable (R : Type v) [CommRing R] {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear R A]

/- The shift of a cochain complex is a shift in the DG category of cochain complexes. -/
def cochainShift (K : CochainComplex A ℤ) (n n' : ℤ) (hn : n + n' = 0) :
    ObjShift (R := R) (D := CochainComplex A ℤ) K (K⟦n⟧) n n' where
  a := ((Cochain.ofHom (𝟙 (K⟦n⟧))).rightUnshift n (zero_add n) : Cochain (K⟦n⟧) K n)
  b := (n.negOnePow • (Cochain.ofHom (𝟙 K)).rightShift n n' (by omega) : Cochain K (K⟦n⟧) n')
  add := hn
  a_b := by
    rw [dgComp_linearHomComplex, dgId_linearHomComplex]
    refine Cochain.ext _ _ fun p q hpq => ?_
    obtain rfl : p = q := by omega
    obtain rfl : n' = -n := by omega
    rw [Cochain.comp_units_smul, smul_smul, ← Int.negOnePow_add, Cochain.units_smul_v,
      Cochain.comp_v _ _ _ p (p + n) p rfl (by omega),
      Cochain.rightUnshift_v _ n (zero_add n) p (p + n) rfl p (add_zero p),
      Cochain.rightShift_v _ n (-n) (by omega) (p + n) p (by omega) (p + n) (add_zero _)]
    have h : (-(n * n) + n).negOnePow = 1 := by
      rw [show -(n * n) + n = -(n * (n - 1)) by ring, Int.negOnePow_neg]
      exact Int.negOnePow_even _ (Int.even_mul_pred_self n)
    simp [h]
  b_a := by
    rw [dgComp_linearHomComplex, dgId_linearHomComplex]
    refine Cochain.ext _ _ fun p q hpq => ?_
    obtain rfl : p = q := by omega
    obtain rfl : n' = -n := by omega
    rw [Cochain.units_smul_comp, smul_smul, ← Int.negOnePow_add, Cochain.units_smul_v,
      Cochain.comp_v _ _ _ p (p - n) p (by omega) (by omega),
      Cochain.rightUnshift_v _ n (zero_add n) (p - n) p (by omega) (p - n) (add_zero _),
      Cochain.rightShift_v _ n (-n) (by omega) p (p - n) (by omega) p (add_zero _)]
    have h : (-(n * n) + n).negOnePow = 1 := by
      rw [show -(n * n) + n = -(n * (n - 1)) by ring, Int.negOnePow_neg]
      exact Int.negOnePow_even _ (Int.even_mul_pred_self n)
    simp [h]
  d_a := by
    rw [dgDifferential_linearHomComplex, Cochain.δ_rightUnshift _ _ _ _ 1 (by omega)]
    simp
  d_b := by
    rw [dgDifferential_linearHomComplex, δ_units_smul,
      Cochain.δ_rightShift _ n n' (n' + 1) (by omega) 1 (by omega)]
    simp

/- The coproduct of cochain complexes is a direct sum in the DG category of cochain
complexes. -/
def cochainCoproduct {ι : Type w} [HasColimitsOfShape (Discrete ι) A]
    (K : ι → CochainComplex A ℤ) :
    DGCoproduct (R := R) (D := CochainComplex A ℤ) K (∐ K) where
  inj i := (Cochain.ofHom (Sigma.ι K i) : DGHom R 0 (K i) (∐ K))
  d_inj i := by
    rw [dgDifferential_linearHomComplex]
    exact δ_ofHom _
  bij T n := by
    refine Eq.mp (congrArg Function.Bijective ?_) (Cochain.coproductCochainEquiv K T n).bijective
    funext x i
    simp only [dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul]
    rfl

end Cochain

section Bijective

variable {R : Type v} [CommRing R] {C : Type u₁} [DGCategory R C]

/- A morphism whose cone has zero identity class induces bijections on maps out of it. -/
theorem bijective_cls_comp {a b c : C} {f : DGHom R 0 a b} (K : DGCone f c)
    (hc : DGExt.id R c = 0) (g : C) (n : ℤ) :
    Function.Bijective (fun x : DGExt R n b g => K.cls.comp x (zero_add n)) := by
  have h0 {m : ℤ} (y : DGExt R m c g) : y = 0 := by rw [← DGExt.id_comp y, hc, DGExt.zero_comp]
  constructor
  · change Function.Injective (DGExt.compLeft K.cls (zero_add n))
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := K.exists_iota_comp_eq x hx
    rw [h0 y, DGExt.comp_zero]
  · intro x
    exact K.exists_cls_comp_eq rfl x (h0 _)

/- Dually, for maps into its terms: it suffices that the cone receives no maps from `z`. -/
private theorem bijective_comp_cls {a b c : C} {f : DGHom R 0 a b} (K : DGCone f c) (z : C)
    (hc : ∀ (n : ℤ) (x : DGExt R n z c), x = 0) (n : ℤ) :
    Function.Bijective (fun x : DGExt R n z a => x.comp K.cls (add_zero n)) := by
  constructor
  · change Function.Injective (DGExt.compRight K.cls (add_zero n))
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := K.exists_comp_pi_eq (show n - 1 + 1 = n by omega) x hx
    rw [hc _ y, DGExt.zero_comp]
  · intro x
    exact K.exists_comp_eq x (hc _ _)

/- Conversely, if the morphism of a cone induces bijections on maps from `z`, then the cone
receives no maps from `z`. -/
theorem eq_zero_of_bijective {a b c : C} {f : DGHom R 0 a b} (K : DGCone f c) (z : C)
    (h : ∀ n : ℤ, Function.Bijective (fun x : DGExt R n z a => x.comp K.cls (add_zero n)))
    (n : ℤ) (x : DGExt R n z c) : x = 0 := by
  have h1 : x.comp K.pi rfl = 0 := (h (n + 1)).1 (by
    change (x.comp K.pi rfl).comp K.cls _ = (0 : DGExt R (n + 1) z a).comp K.cls _
    rw [DGExt.comp_assoc x _ _ rfl (add_zero 1) (by omega), K.pi_comp, DGExt.comp_zero,
      DGExt.zero_comp])
  obtain ⟨y, rfl⟩ := K.exists_comp_iota_eq rfl x h1
  obtain ⟨y', rfl⟩ := (h n).2 y
  change (y'.comp K.cls _).comp K.iota _ = 0
  rw [DGExt.comp_assoc y' _ _ (add_zero n) (add_zero 0) (by omega), K.comp_iota, DGExt.comp_zero]

variable {D : Type u₂} [DGCategory R D]

/- A DG functor is a quasi-isomorphism on a Hom complex as soon as it is bijective on classes. -/
theorem quasiIso_map_of_bijective (F : EnrichedFunctor (Cochains R) C D) (X Y : C)
    (h : ∀ n : ℤ, Function.Bijective (DGExt.map F : DGExt R n X Y → _)) :
    QuasiIso (F.map X Y) := by
  apply quasiIso_of_elements
  · intro n z hz w hw
    have hw' : dgDifferential R n w = F.dgMap (n + 1) z := hw.trans (F.dgMap_apply z).symm
    have h0 : DGExt.mk z hz = 0 := (h (n + 1)).1 (by
      rw [map_zero, DGExt.map_mk]
      exact (DGExt.mk_eq_zero_iff_exists rfl).2 ⟨w, hw'⟩)
    exact (DGExt.mk_eq_zero_iff_exists rfl).1 h0
  · intro n w hw
    obtain ⟨x, hx⟩ := (h (n + 1)).2 (DGExt.mk w hw)
    obtain ⟨z, hz, rfl⟩ := x.exists_rep
    rw [DGExt.map_mk, DGExt.mk_eq_mk_iff, mem_boundaries_succ] at hx
    obtain ⟨v, hv⟩ := hx
    refine ⟨z, v, hz, ?_⟩
    refine (F.dgMap_apply z).symm.trans ?_
    change F.dgMap (n + 1) z = w + dgDifferential R n v
    rw [hv]
    abel

/- A quasi-isomorphism on a Hom complex is bijective on classes. -/
theorem bijective_map_of_quasiIso (F : EnrichedFunctor (Cochains R) C D) (X Y : C)
    (h : QuasiIso (F.map X Y)) (n : ℤ) :
    Function.Bijective (DGExt.map F : DGExt R n X Y → _) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z, hz, rfl⟩ := x.exists_rep
    rw [DGExt.map_mk, DGExt.mk_eq_zero_iff_exists rfl] at hx
    obtain ⟨w, hw⟩ := hx
    exact (DGExt.mk_eq_zero_iff_exists rfl).2
      (elements_injective_of_quasiIso (F.map X Y) h m z hz w (hw.trans (F.dgMap_apply z)))
  · intro y
    obtain ⟨w, hw, rfl⟩ := y.exists_rep
    obtain ⟨z, v, hz, hv⟩ := elements_surjective_of_quasiIso (F.map X Y) h m w hw
    refine ⟨DGExt.mk z hz, ?_⟩
    rw [DGExt.map_mk, DGExt.mk_eq_mk_iff, mem_boundaries_succ]
    refine ⟨v, ?_⟩
    have hv' : F.dgMap (m + 1) z = w + dgDifferential R m v := (F.dgMap_apply z).trans hv
    rw [hv']
    abel

end Bijective

section Yoneda

variable {R : Type v} [CommRing R] {W : DGCat R}

/- The representable right module of an object. -/
abbrev rep (X : W) : RightModule R W := ⟨dgRepresentable R X⟩

/- Evaluation of a class of maps out of a representable module at the identity: it vanishes
exactly when the value is a boundary. -/
private theorem mk_rep_eq_zero_iff {X : W} {N : RightModule R W} {n m : ℤ} (hm : m + 1 = n)
    (f : DGHom R n (rep X) N) (hf : dgDifferential R n f = 0) :
    DGExt.mk f hf = 0 ↔ ∃ v : (N.toEnrichedFunctor.obj (op X)).X m,
      ((N.toEnrichedFunctor.obj (op X)).d m n).hom v =
        dgRepresentableHomEquiv R X N.toEnrichedFunctor n f := by
  subst hm
  rw [DGExt.mk_eq_zero_iff_exists rfl]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨dgRepresentableHomEquiv R X N.toEnrichedFunctor m g, ?_⟩
    rw [← hg]
    exact (dgRepresentableHomEquiv_dgDifferential R X N.toEnrichedFunctor g).symm
  · rintro ⟨v, hv⟩
    refine ⟨(dgRepresentableHomEquiv R X N.toEnrichedFunctor m).symm v,
      (dgRepresentableHomEquiv R X N.toEnrichedFunctor (m + 1)).injective ?_⟩
    refine (dgRepresentableHomEquiv_dgDifferential R X N.toEnrichedFunctor _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    exact hv

/- A closed element of a module is the value of a closed map out of a representable module. -/
theorem closed_symm {X : W} {N : RightModule R W} {n : ℤ}
    (z : (N.toEnrichedFunctor.obj (op X)).X n)
    (hz : ((N.toEnrichedFunctor.obj (op X)).d n (n + 1)).hom z = 0) :
    dgDifferential R n ((dgRepresentableHomEquiv R X N.toEnrichedFunctor n).symm z) = 0 := by
  apply (dgRepresentableHomEquiv R X N.toEnrichedFunctor (n + 1)).injective
  refine (dgRepresentableHomEquiv_dgDifferential R X N.toEnrichedFunctor _).trans ?_
  rw [LinearEquiv.apply_symm_apply, map_zero]
  exact hz

/- The element of `N` given by a closed morphism from `rep X` is a cycle. -/
theorem closed_apply {X : W} {N : RightModule R W} {n : ℤ} {f : DGHom R n (rep X) N}
    (hf : dgDifferential R n f = 0) :
    ((N.toEnrichedFunctor.obj (op X)).d n (n + 1)).hom
      (dgRepresentableHomEquiv R X N.toEnrichedFunctor n f) = 0 := by
  rw [← dgRepresentableHomEquiv_dgDifferential, hf, map_zero]

/- The value at the identity of a composite with a morphism of degree zero. -/
theorem homEquiv_comp {X : W} {N N' : RightModule R W} {n : ℤ} (f : DGHom R n (rep X) N)
    (g : DGHom R 0 N N') :
    dgRepresentableHomEquiv R X N'.toEnrichedFunctor n (dgComp R f g (add_zero n)) =
      ((DGFunctor.dgApp R 0 (op X) g : Cochain _ _ 0).v n n (add_zero n)).hom
        (dgRepresentableHomEquiv R X N.toEnrichedFunctor n f) := by
  rw [dgRepresentableHomEquiv_apply, dgRepresentableHomEquiv_apply, DGFunctor.dgApp_dgComp,
    dgComp_v R _ _ (add_zero n) 0 n n (zero_add n) (add_zero n), mul_zero, Int.negOnePow_zero,
    one_smul]
  rfl

/- The components of the chain map attached to the closed morphism `g` are those of `g`. -/
theorem moduleComponent_symm_f {N N' : RightModule R W} (g : DGHom R 0 N N')
    (hg : g ∈ dgCycles R N N') (x : Wᵒᵖ) (n : ℤ) :
    (moduleComponent ((DGFunctor.homEquivDGCycles R N N').symm ⟨g, hg⟩) x).f n =
      (DGFunctor.dgApp R 0 x g : Cochain _ _ 0).v n n (add_zero n) := by
  rw [DGModuleAcyclicHom.moduleComponent_f_eq, DGModuleConeShiftModels.moduleCycle,
    Equiv.apply_symm_apply]

/- A pointwise quasi-isomorphism is bijective on maps out of representable modules. -/
theorem bijective_comp_of_quasiIso {X : W} {N N' : RightModule R W} (g : DGHom R 0 N N')
    (hg : g ∈ dgCycles R N N')
    (hq : QuasiIso (moduleComponent ((DGFunctor.homEquivDGCycles R N N').symm ⟨g, hg⟩) (op X)))
    (n : ℤ) : Function.Bijective (fun x : DGExt R n (rep X) N =>
      x.comp (DGExt.mk g ((mem_dgCycles R).1 hg)) (add_zero n)) := by
  let φ := moduleComponent ((DGFunctor.homEquivDGCycles R N N').symm ⟨g, hg⟩) (op X)
  have hφ (n : ℤ) : φ.f n = (DGFunctor.dgApp R 0 (op X) g : Cochain _ _ 0).v n n (add_zero n) :=
    moduleComponent_symm_f g hg (op X) n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · change Function.Injective (DGExt.compRight (DGExt.mk g ((mem_dgCycles R).1 hg)) (add_zero _))
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, hf, rfl⟩ := x.exists_rep
    rw [DGExt.compRight_apply, DGExt.mk_comp_mk, mk_rep_eq_zero_iff rfl, homEquiv_comp,
      ← hφ] at hx
    obtain ⟨v, hv⟩ := hx
    exact (mk_rep_eq_zero_iff rfl f hf).2
      (elements_injective_of_quasiIso φ hq m _ (closed_apply hf) v hv)
  · intro y
    obtain ⟨f, hf, rfl⟩ := y.exists_rep
    obtain ⟨z, v, hz, hv⟩ := elements_surjective_of_quasiIso φ hq m _ (closed_apply hf)
    refine ⟨DGExt.mk _ (closed_symm z hz), ?_⟩
    change (DGExt.mk _ _).comp (DGExt.mk g _) _ = _
    rw [DGExt.mk_comp_mk, ← sub_eq_zero, sub_eq_add_neg, DGExt.mk_neg, DGExt.mk_add,
      mk_rep_eq_zero_iff rfl]
    refine ⟨v, ?_⟩
    rw [map_add, map_neg, homEquiv_comp, LinearEquiv.apply_symm_apply, ← hφ, hv]
    abel

end Yoneda

section ConeExists

variable {R : Type v} [CommRing R]

/- Closed morphisms of cochain complexes have strict cones, given by mapping cones. -/
def closedCochainCone {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear R A]
    [HasBinaryBiproducts A] {K L : CochainComplex A ℤ} (z : DGHom R 0 K L)
    (hz : dgDifferential R 0 z = 0) :
    Σ f : K ⟶ L, DGCone (R := R) (C := CochainComplex A ℤ) z (mappingCone f) :=
  let f : K ⟶ L := Cocycle.homOf (Cocycle.mk (z : Cochain K L 0) 1 (by omega)
    ((dgDifferential_linearHomComplex R 0 z).symm.trans hz))
  have h : (Cochain.ofHom f : Cochain K L 0) = z := Cocycle.cochain_ofHom_homOf_eq_coe _
  ⟨f, h ▸ cochainCone R f⟩

/- Closed morphisms of right DG modules have strict cones. -/
theorem exists_moduleCone {W : DGCat R} {N N' : RightModule R W} (φ : DGHom R 0 N N')
    (hφ : dgDifferential R 0 φ = 0) : ∃ C : RightModule R W, Nonempty (DGCone φ C) := by
  have h (x : Wᵒᵖ) : dgDifferential R 0 (DGFunctor.dgApp R 0 x φ) = 0 := by
    rw [← DGFunctor.dgApp_dgDifferential, hφ, map_zero]
  exact ⟨coneFunctor φ fun x => (closedCochainCone _ (h x)).2, ⟨functorCone φ _⟩⟩

end ConeExists

section Cofibrant

variable {R : Type v} [CommRing R] {W : DGCat R}

/- A right DG module without cohomology at any object. -/
def PtAcyclic (Z : RightModule R W) : Prop :=
  ∀ (X : W) (n : ℤ) (x : DGExt R n (rep X) Z), x = 0

private theorem PtAcyclic.exists_primitive {Z : RightModule R W} (hZ : PtAcyclic Z) (X : W) {m : ℤ}
    (z : (Z.toEnrichedFunctor.obj (op X)).X (m + 1))
    (hz : ((Z.toEnrichedFunctor.obj (op X)).d (m + 1) (m + 1 + 1)).hom z = 0) :
    ∃ v, ((Z.toEnrichedFunctor.obj (op X)).d m (m + 1)).hom v = z := by
  obtain ⟨v, hv⟩ := (mk_rep_eq_zero_iff rfl _ (closed_symm z hz)).1 (hZ X (m + 1) _)
  exact ⟨v, hv.trans (LinearEquiv.apply_symm_apply _ _)⟩

/- **Maps from a cofibrant module to an acyclic module vanish in cohomology.** -/
theorem eq_zero_of_cofibrant {N Z : RightModule R W} (hN : IsCofibrantModule N)
    (hZ : PtAcyclic Z) {n : ℤ} (x : DGExt R n N Z) : x = 0 := by
  have hac : DGModuleAcyclicHom.Acyclic Z := fun i => by
    rw [acyclic_iff_exists_d_eq]
    rintro m _ _ rfl rfl
    exact hZ.exists_primitive i.unop
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨f, hf, rfl⟩ := x.exists_rep
  exact (DGExt.mk_eq_zero_iff_exists rfl).2 ((acyclic_iff_exists_d_eq _).1
    (DGModuleAcyclicHom.acyclic_dgHomComplex hN hac) m _ _ rfl rfl f hf)

/- Postcomposition with a pointwise quasi-isomorphism is bijective on maps out of a cofibrant
module. -/
theorem bijective_comp_of_cofibrant {N V V' : RightModule R W} (hN : IsCofibrantModule N)
    (g : DGHom R 0 V V') (hg : g ∈ dgCycles R V V')
    (hq : ∀ x, QuasiIso (moduleComponent ((DGFunctor.homEquivDGCycles R V V').symm ⟨g, hg⟩) x))
    (n : ℤ) : Function.Bijective (fun x : DGExt R n N V =>
      x.comp (DGExt.mk g ((mem_dgCycles R).1 hg)) (add_zero n)) := by
  obtain ⟨Z, ⟨K⟩⟩ := exists_moduleCone g ((mem_dgCycles R).1 hg)
  have hZ : PtAcyclic Z := fun X m y =>
    eq_zero_of_bijective K (rep X) (fun k => bijective_comp_of_quasiIso g hg (hq (op X)) k) m y
  exact bijective_comp_cls K N (fun m y => eq_zero_of_cofibrant hN hZ y) n

end Cofibrant

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection

end
