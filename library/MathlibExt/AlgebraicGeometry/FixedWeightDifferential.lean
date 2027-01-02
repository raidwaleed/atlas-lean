/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MultiplicativeGroupIntegerCharacter
public import MathlibExt.AlgebraicGeometry.VirtualLocalizationModels

/-!
# Equivariant maps preserve the fixed summands

On the fixed scheme, the section of the torus with coordinate `2` separates a trivial
character from a nontrivial character. Their values differ by a unit on every open, so
vanishing of the corresponding block of an equivariant map needs no reducedness assumption.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry AlgebraicWeightBundleModels EquivariantCharacterSources
open IntegralChowChernModels TorusFixedSchemeModels LinearizedLineBundles

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.FixedWeightDifferential

private theorem scalar_naturality {Y : Scheme.{0}} {E F : Y.Modules} (r : Γ(Y, ⊤)) (f : E ⟶ F) :
    scalarEnd Y E r ≫ f = f ≫ scalarEnd Y F r := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  exact Scheme.Modules.Hom.app_smul f (Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r) s

private theorem scalar_pull {X Y : Scheme.{0}} (f : X ⟶ Y) (M : Y.Modules) (r : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback f).map (scalarEnd Y M r) =
      scalarEnd X ((Scheme.Modules.pullback f).obj M) (f.appTop r) := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (a.homEquiv _ _).injective
  rw [a.homEquiv_unit, a.homEquiv_unit]
  have h := a.unit.naturality (scalarEnd Y M r)
  dsimp only [CategoryTheory.Functor.id_map, CategoryTheory.Functor.comp_map] at h
  rw [← h]
  refine (scalar_naturality (Y := Y) (E := M)
    (F := (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj M)) r
    (a.unit.app M)).trans ?_
  apply congrArg (a.unit.app M ≫ ·)
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  let i := homOfLE (show U ≤ ⊤ from le_top)
  have eq : f.app U (Y.presheaf.map i.op r) =
      X.presheaf.map (homOfLE (show f ⁻¹ᵁ U ≤ ⊤ from le_top)).op (f.appTop r) :=
    ConcreteCategory.congr_hom (f.naturality i.op) r
  exact congrArg (fun z : Γ(X, f ⁻¹ᵁ U) => z •
    (show Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U) from x)) eq

private theorem scalar_cancel {Y : Scheme.{0}} {M N : Y.Modules}
    (r s : Γ(Y, ⊤)) (hu : IsUnit (r - s)) (m : M ⟶ N)
    (h : scalarEnd Y M r ≫ m = scalarEnd Y M s ≫ m) : m = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  let ρ := (Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op).hom
  have e := congrArg (fun u : M ⟶ N => u.app U x) h
  change m.app U (ρ r • x) = m.app U (ρ s • x) at e
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul] at e
  change m.app U x = 0
  have ee : ρ (r - s) • m.app U x = 0 := by
    rw [map_sub, sub_smul, sub_eq_zero]
    exact e
  exact (hu.map ρ).smul_eq_zero.mp ee

private theorem separated_pull {X Y : Scheme.{0}} (f : X ⟶ Y) (σ : Y ⟶ X)
    (hs : σ ≫ f = 𝟙 _) {M N : Y.Modules} (m : M ⟶ N)
    (r s : Γ(X, ⊤)) (hr : IsUnit (σ.appTop r - σ.appTop s))
    (h : scalarEnd X ((Scheme.Modules.pullback f).obj M) r ≫ (Scheme.Modules.pullback f).map m =
      scalarEnd X ((Scheme.Modules.pullback f).obj M) s ≫ (Scheme.Modules.pullback f).map m) :
    m = 0 := by
  have e := congrArg (Scheme.Modules.pullback σ).map h
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    scalar_pull, scalar_pull] at e
  have h0 := scalar_cancel _ _ hr _ e
  let t := Scheme.Modules.pullbackComp σ f ≪≫ Scheme.Modules.pullbackCongr hs ≪≫
    Scheme.Modules.pullbackId Y
  have k := t.hom.naturality m
  rw [CategoryTheory.Functor.comp_map, h0, zero_comp, CategoryTheory.Functor.id_map] at k
  exact (cancel_epi (t.hom.app M)).mp (k.symm.trans comp_zero.symm)

private abbrev two : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
private abbrev atTwo := ComplexTorusTorsors.pointOfUnit two
private abbrev evalTwo : Γ(Gm.left, ⊤) →+* ℂ :=
  (Scheme.ΓSpecIso (.of ℂ)).hom.hom.comp atTwo.left.appTop.hom

private lemma torus_coordinate :
    (Scheme.ΓSpecIso (.of (LaurentPolynomial ℂ))).hom (gmUnit : Γ(Gm.left, ⊤)) =
      LaurentPolynomial.T 1 := by
  let c := Scheme.ΓSpecIso (.of (LaurentPolynomial ℂ))
  change c.hom (c.inv ((LaurentPolynomial.isUnit_T (R := ℂ) 1).unit : LaurentPolynomial ℂ)) = _
  exact (ConcreteCategory.congr_hom c.inv_hom_id _).trans
    (LaurentPolynomial.isUnit_T (R := ℂ) 1).unit_spec

private lemma two_T : evalTwo (gmUnit : Γ(Gm.left, ⊤)) = 2 := by
  let k := LaurentPolynomial.eval₂ (RingHom.id ℂ) two
  let c := Scheme.ΓSpecIso (.of (LaurentPolynomial ℂ))
  have h : evalTwo (gmUnit : Γ(Gm.left, ⊤)) = k (c.hom (gmUnit : Γ(Gm.left, ⊤))) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom k)) _
  rw [h, torus_coordinate]
  change LaurentPolynomial.eval₂ (RingHom.id ℂ) two (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.eval₂_T, zpow_one]
  rfl

private lemma char_value (chi : Character Gm) :
    evalTwo (chi.map.left.appTop (gmUnit⁻¹ : Γ(Gm.left, ⊤)ˣ)) =
      (2 : ℂ) ^ (-(actual_integer_character chi).weight) := by
  let w := (actual_integer_character chi).weight
  let f := chi.map.left.appTop.hom
  have he : Units.map f.toMonoidHom gmUnit = gmUnit ^ w :=
    Units.ext (actual_integer_character chi).normalized
  have e : Units.map f.toMonoidHom (gmUnit⁻¹) = gmUnit ^ (-w) := by
    rw [map_inv, he, zpow_neg]
  change evalTwo ((Units.map f.toMonoidHom (gmUnit⁻¹) : Γ(Gm.left, ⊤)ˣ) : Γ(Gm.left, ⊤)) = _
  rw [e]
  have h : Units.map evalTwo.toMonoidHom gmUnit = two := Units.ext two_T
  have q := congrArg (fun z : ℂˣ => (z : ℂ)) (map_zpow (Units.map evalTwo.toMonoidHom) gmUnit (-w))
  rw [h, Units.val_zpow_eq_zpow_val] at q
  exact q

private lemma distinct (n m : ℤ) (h : n ≠ m) : (2 : ℂ) ^ n ≠ (2 : ℂ) ^ m := by
  have hi : (2 : ℝ) ^ n ≠ (2 : ℝ) ^ m :=
    (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective.ne h
  intro e
  apply hi
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using e

open LaurentPolynomial in
private lemma laurent_agree (a b : LaurentPolynomial ℂ →+* LaurentPolynomial ℂ)
    (hc : ∀ x : ℂ, a (LaurentPolynomial.C x) = b (LaurentPolynomial.C x))
    (ht : a (T 1) = b (T 1)) : a = b := by
  have hm : a (T (-1)) = b (T (-1)) := by
    apply ((isUnit_T (R := ℂ) 1).map a).mul_right_cancel
    conv_rhs => rw [ht, ← map_mul, ← T_add]
    rw [← map_mul, ← T_add]
    simp
  apply RingHom.ext
  intro x
  induction x using LaurentPolynomial.induction_on with
  | h_C x => exact hc x
  | h_add hx hy => rw [map_add, map_add, hx, hy]
  | h_C_mul_T n r ih => rw [T_add, ← _root_.mul_assoc, map_mul, map_mul b, ih, ht]
  | h_C_mul_T_Z n r ih => rw [sub_eq_add_neg, T_add, ← _root_.mul_assoc, map_mul, map_mul b, ih, hm]

private lemma agree (f g : Gm ⟶ Gm)
    (h : f.left.appTop (gmUnit : Γ(Gm.left, ⊤)) = g.left.appTop (gmUnit : Γ(Gm.left, ⊤))) :
    f = g := by
  apply (Over.forget base).map_injective
  change f.left = g.left
  obtain ⟨a, ha⟩ := Spec.map_surjective (R := .of (LaurentPolynomial ℂ))
    (S := .of (LaurentPolynomial ℂ)) f.left
  obtain ⟨b, hb⟩ := Spec.map_surjective (R := .of (LaurentPolynomial ℂ))
    (S := .of (LaurentPolynomial ℂ)) g.left
  have baseEq : Spec.map a ≫ Gm.hom = Spec.map b ≫ Gm.hom := by rw [ha, hb, Over.w, Over.w]
  let k := CommRingCat.ofHom (algebraMap ℂ (LaurentPolynomial ℂ))
  change Spec.map a ≫ Spec.map k = Spec.map b ≫ Spec.map k at baseEq
  rw [← Spec.map_comp, ← Spec.map_comp] at baseEq
  have c := Spec.map_injective baseEq
  rw [← ha, ← hb] at h
  let L := CommRingCat.of (LaurentPolynomial ℂ)
  have coord (r : L ⟶ L) : (Scheme.ΓSpecIso L).hom
      ((Spec.map r).appTop (gmUnit : Γ(Gm.left, ⊤))) = r.hom (LaurentPolynomial.T 1) := by
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality r)
      (gmUnit : Γ(Gm.left, ⊤))).trans (congrArg r.hom torus_coordinate)
  have ht' : a.hom (LaurentPolynomial.T 1) = b.hom (LaurentPolynomial.T 1) := by
    rw [← coord a, ← coord b]
    exact congrArg (fun v : Γ(Spec L, ⊤) => (Scheme.ΓSpecIso L).hom v) h
  have heq : a = b := CommRingCat.hom_ext
    (laurent_agree a.hom b.hom (fun x => ConcreteCategory.congr_hom c x) ht')
  exact ha.symm.trans ((congrArg Spec.map heq).trans hb)

private lemma weights_distinct (c d : Character Gm) (hc : IsTrivialCharacter c)
    (hd : ¬ IsTrivialCharacter d) :
    evalTwo (c.map.left.appTop (gmUnit⁻¹ : Γ(Gm.left, ⊤)ˣ)) ≠
    evalTwo (d.map.left.appTop (gmUnit⁻¹ : Γ(Gm.left, ⊤)ˣ)) := by
  rw [char_value, char_value]
  apply distinct
  intro h
  apply hd
  have hh := neg_injective h
  have he := agree c.map d.map ((actual_integer_character c).normalized.trans
    ((congrArg (fun z : ℤ => ((gmUnit ^ z : Γ(Gm.left, ⊤)ˣ) : Γ(Gm.left, ⊤))) hh).trans
      (actual_integer_character d).normalized.symm))
  exact he.symm.trans hc

private lemma eval_separate (F : Over base) (c d : Character Gm) (hc : IsTrivialCharacter c)
    (hd : ¬ IsTrivialCharacter d) :
    ∃ s : F.left ⟶ (Gm ⊗ F).left, s ≫ (snd Gm F).left = 𝟙 _ ∧
      IsUnit (s.appTop (inverseCharacterFunction c F) -
        s.appTop (inverseCharacterFunction d F)) := by
  let t : F ⟶ ComplexTorusTorsors.Point := Over.homMk F.hom (by simp [ComplexTorusTorsors.Point])
  let s := lift (t ≫ atTwo) (𝟙 F)
  refine ⟨s.left, congrArg Over.Hom.left (lift_snd _ _), ?_⟩
  let r := t.left.appTop.hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom
  have e (b : Character Gm) : s.left.appTop (inverseCharacterFunction b F) =
      r (evalTwo (b.map.left.appTop (gmUnit⁻¹ : Γ(Gm.left, ⊤)ˣ))) := by
    let a := b.map.left.appTop (gmUnit⁻¹ : Γ(Gm.left, ⊤)ˣ)
    have he : s.left ≫ (fst Gm F).left = t.left ≫ atTwo.left :=
      congrArg Over.Hom.left (lift_fst _ _)
    change s.left.appTop ((fst Gm F).left.appTop a) = _
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, he, Scheme.Hom.comp_appTop]
    change t.left.appTop (atTwo.left.appTop a) = t.left.appTop
      ((Scheme.ΓSpecIso (.of ℂ)).inv ((Scheme.ΓSpecIso (.of ℂ)).hom (atTwo.left.appTop a)))
    exact congrArg (fun v => t.left.appTop v)
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id (atTwo.left.appTop a)).symm
  rw [e c, e d, ← map_sub]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (weights_distinct c d hc hd))).map r

-- Recover the equation for projections from the one for inclusions.
private theorem projection_eigen {Y : Scheme.{0}} {N : Y.Modules}
    {J : Type} [Fintype J] (D : J → Y.Modules)
    (inc : ∀ j, D j ⟶ N) (pr : ∀ j, N ⟶ D j)
    (tot : ∑ j, pr j ≫ inc j = 𝟙 N)
    (ret : ∀ j, inc j ≫ pr j = 𝟙 _)
    (orth : ∀ j k, j ≠ k → inc j ≫ pr k = 0)
    {X : Scheme.{0}} (f : X ⟶ Y)
    (g : (Scheme.Modules.pullback f).obj N ⟶ (Scheme.Modules.pullback f).obj N)
    (r : J → Γ(X, ⊤))
    (eig : ∀ j, (Scheme.Modules.pullback f).map (inc j) ≫ g =
      scalarEnd X ((Scheme.Modules.pullback f).obj (D j)) (r j) ≫
        (Scheme.Modules.pullback f).map (inc j))
    (j : J) : g ≫ (Scheme.Modules.pullback f).map (pr j) =
      (Scheme.Modules.pullback f).map (pr j) ≫
        scalarEnd X ((Scheme.Modules.pullback f).obj (D j)) (r j) := by
  let L := Scheme.Modules.pullback f
  have t : ∑ k, L.map (pr k) ≫ L.map (inc k) = 𝟙 _ := by
    simp_rw [← CategoryTheory.Functor.map_comp]
    rw [← L.map_sum, tot, L.map_id]
  apply (cancel_epi (𝟙 _)).mp
  rw [← t, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Category.assoc, Category.assoc]
  congr 1
  rw [← Category.assoc, eig, Category.assoc,
    ← Category.assoc ((Scheme.Modules.pullback f).map (inc k))]
  by_cases e : k = j
  · subst k
    simp only [← CategoryTheory.Functor.map_comp, ret, CategoryTheory.Functor.map_id,
      Category.comp_id, Category.id_comp]
  · simp only [← CategoryTheory.Functor.map_comp, orth _ _ e, CategoryTheory.Functor.map_zero,
      zero_comp, comp_zero]

variable {X F : Over base} [ModObj Gm X] {E K : X.left.Modules}
    {A : Linearization Gm X E} {B : Linearization Gm X K}
    {i : F ⟶ X} {hi : FixedPoint Gm X i}
    (D : WeightDecomposition A i hi) (D' : WeightDecomposition B i hi) (d : E ⟶ K)

set_option maxHeartbeats 650000 in
-- Elaborating both pullback comparison isomorphisms unfolds the two base-change squares.
private theorem intertwine (hd : IsLinearizedMap A B d) :
    (Scheme.Modules.pullback (snd Gm F).left).map ((Scheme.Modules.pullback i.left).map d) ≫
        (fixedComparison B i hi).hom =
      (fixedComparison A i hi).hom ≫
        (Scheme.Modules.pullback (snd Gm F).left).map ((Scheme.Modules.pullback i.left).map d) := by
  let f := (Gm ◁ i).left
  let e := Scheme.Modules.pullbackComp (snd Gm F).left i.left ≪≫
    Scheme.Modules.pullbackCongr (congrArg Over.Hom.left hi).symm ≪≫
    (Scheme.Modules.pullbackComp f (action Gm X)).symm
  let t := Scheme.Modules.pullbackComp f (projection Gm X) ≪≫
    Scheme.Modules.pullbackCongr (congrArg Over.Hom.left (whiskerLeft_snd Gm i)) ≪≫
    (Scheme.Modules.pullbackComp (snd Gm F).left i.left).symm
  have u := e.hom.naturality d
  have v := t.hom.naturality d
  simp only [CategoryTheory.Functor.comp_map] at u v
  have hd' := congrArg (Scheme.Modules.pullback f).map hd
  simp only [CategoryTheory.Functor.map_comp] at hd'
  change _ ≫ e.hom.app K ≫ (Scheme.Modules.pullback f).map B.comparison.hom ≫ t.hom.app K =
    (e.hom.app E ≫ (Scheme.Modules.pullback f).map A.comparison.hom ≫ t.hom.app E) ≫ _
  rw [← Category.assoc, u, Category.assoc, ← Category.assoc ((Scheme.Modules.pullback f).map _),
    hd', Category.assoc, v, Category.assoc, Category.assoc]

private theorem off_diagonal (hd : IsLinearizedMap A B d)
    (j : Fin D.count) (k : Fin D'.count)
    (hc : IsTrivialCharacter (D.character j)) (hn : ¬ IsTrivialCharacter (D'.character k)) :
    D.inclusion j ≫ (Scheme.Modules.pullback i.left).map d ≫ D'.projection k = 0 := by
  let p := (snd Gm F).left
  let L := Scheme.Modules.pullback p
  let u := (Scheme.Modules.pullback i.left).map d
  let r := inverseCharacterFunction (D.character j) F
  let s := inverseCharacterFunction (D'.character k) F
  have hpr := projection_eigen D'.bundle D'.inclusion D'.projection D'.complete D'.retract
    D'.orthogonal p (fixedComparison B i hi).hom
    (fun k => inverseCharacterFunction (D'.character k) F) D'.eigen k
  obtain ⟨σ, hσ, hv⟩ := eval_separate F _ _ hc hn
  apply separated_pull p σ hσ _ r s hv
  rw [scalar_naturality s, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  change scalarEnd _ (L.obj (D.bundle j)) r ≫
      L.map (D.inclusion j) ≫ L.map u ≫ L.map (D'.projection k) =
    (L.map (D.inclusion j) ≫ L.map u ≫ L.map (D'.projection k)) ≫ scalarEnd _ _ s
  have hι : L.map (D.inclusion j) ≫ (fixedComparison A i hi).hom =
      scalarEnd _ (L.obj (D.bundle j)) r ≫ L.map (D.inclusion j) := D.eigen j
  have hw : L.map u ≫ (fixedComparison B i hi).hom = (fixedComparison A i hi).hom ≫ L.map u :=
    intertwine (i := i) (hi := hi) d hd
  have hπ : (fixedComparison B i hi).hom ≫ L.map (D'.projection k) =
      L.map (D'.projection k) ≫ scalarEnd _ _ s := hpr
  rw [← Category.assoc, ← hι, Category.assoc, ← Category.assoc (fixedComparison A i hi).hom,
    ← hw, Category.assoc, hπ, Category.assoc, Category.assoc]

/-- The restriction of a linearized map to the fixed summands commutes with their
inclusions into the pulled-back modules, even when the fixed scheme is nonreduced. -/
public theorem fixed_inclusion (hd : IsLinearizedMap A B d) :
    fixedDifferential D D' d ≫ D'.fixedInclusion =
      D.fixedInclusion ≫ (Scheme.Modules.pullback i.left).map d := by
  classical
  let p := fun k => IsTrivialCharacter (D'.character k)
  let _ := Fintype.ofFinite {j : Fin D.count // IsTrivialCharacter (D.character j)}
  let _ := Fintype.ofFinite {k : Fin D'.count // p k}
  let u := (Scheme.Modules.pullback i.left).map d
  have aux (j : Fin D.count) (hj : IsTrivialCharacter (D.character j)) :
      D.inclusion j ≫ u ≫ D'.fixedProjection ≫ D'.fixedInclusion = D.inclusion j ≫ u := by
    let w := fun k : Fin D'.count => D.inclusion j ≫ u ≫ D'.projection k ≫ D'.inclusion k
    have h : ∑ k : {k // p k}, w k = ∑ k, w k := by
      rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) w]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hn => ?_
      have hn' : ¬p k := fun he => hn (Finset.mem_filter.mpr ⟨hk, he⟩)
      unfold w
      rw [← Category.assoc u, ← Category.assoc, off_diagonal D D' d hd j k hj hn', zero_comp]
    unfold WeightDecomposition.fixedProjection WeightDecomposition.fixedInclusion
    rw [biproduct.lift_desc, Preadditive.comp_sum, Preadditive.comp_sum]
    refine h.trans ?_
    unfold w
    rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, D'.complete, Category.comp_id]
  unfold fixedDifferential
  rw [Category.assoc, Category.assoc]
  unfold WeightDecomposition.fixedInclusion
  apply biproduct.hom_ext'
  intro j
  rw [biproduct.ι_desc_assoc, biproduct.ι_desc_assoc]
  exact aux j.val j.property

end MathlibExt.AlgebraicGeometry.FixedWeightDifferential
