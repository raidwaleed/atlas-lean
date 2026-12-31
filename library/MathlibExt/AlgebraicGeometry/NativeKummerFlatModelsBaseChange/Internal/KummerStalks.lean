/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.GhostStalks
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.SaturatedPushout
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.SmallCharts
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.StalkLocality
public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.StrictPullback

/-!
# Kummer stalks from Kummer charts

Let `f : W ⟶ Y` be a log morphism to a fine saturated log scheme with a Kummer chart on strict
neighbourhoods `V ⟶ W` and `T ⟶ Y`. Then `f` induces Kummer maps of geometric characteristic monoids
at the geometric points in the image of `V`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LogStructures EtaleLogSchemes EtaleLogDiagrams SmallEtaleGeometry EtaleLogNativeCategory
open KatoChartCoefficientModels GeometricLogGhosts NativeKummerFlatModels

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

section Monoids

universe w

/- A local chart map is injective up to units. -/
private theorem IsChartMap.exists_eq_mul_unit {N M : Type*} [CommMonoid N] [CommMonoid M]
    {g : N →* M} (h : IsChartMap g) (hl : ∀ n, IsUnit (g n) → IsUnit n) {n₁ n₂ : N} {u : Mˣ}
    (e : g n₁ = g n₂ * u) : ∃ v : Nˣ, n₁ = n₂ * v := by
  obtain ⟨k, l, hk, hkl, e'⟩ := h.inj n₁ n₂ u e
  obtain ⟨k, rfl⟩ := hl k hk
  obtain ⟨l, rfl⟩ := hl l (hkl ▸ hk.mul u.isUnit)
  exact ⟨l * k⁻¹, by rw [Units.val_mul, ← mul_assoc, ← e', Units.mul_inv_cancel_right]⟩

/- A homomorphism of stalks with local chart maps to a homomorphism that has a Kummer chart is
Kummer up to units. -/
private theorem isKummerModUnits_of_chart {NY NT MW MV : Type*} {R S : Type w} [CommMonoid NY]
    [CommMonoid NT] [CommMonoid MW] [CommMonoid MV] [CommMonoid R] [CommMonoid S] {g : NY →* MW}
    {σ : NY →* NT} {κ : NT →* MV} {ρ : MW →* MV} {φ : R →* NT} {ψ : S →* MV} {b : R →* S}
    (hsq : ∀ y, κ (σ y) = ρ (g y)) (hφψ : ∀ r, κ (φ r) = ψ (b r))
    (hσ : IsChartMap σ) (hσl : ∀ n, IsUnit (σ n) → IsUnit n)
    (hρ : IsChartMap ρ) (hρl : ∀ n, IsUnit (ρ n) → IsUnit n)
    (hκl : ∀ n, IsUnit (κ n) → IsUnit n) (hφ : IsChartMap φ) (hψ : IsChartMap ψ)
    (hb : IsKummerMonoidMap (CommMonCat.ofHom b)) [IsCancelMul NY] (hY : HasRoots NY) :
    IsKummerModUnits g where
  exists_pow m := by
    obtain ⟨s, u, hs⟩ := hψ.surj (ρ m)
    obtain ⟨n, hn, r, hr : b r = s ^ n⟩ := hb.2 s
    obtain ⟨y, v, hy⟩ := hσ.surj (φ r)
    have e : ρ (m ^ n) = ρ (g y) * (Units.map κ v * u ^ n : MVˣ) := by
      rw [map_pow, ← hs, mul_pow, ← map_pow, ← hr, ← hφψ, ← hy, map_mul, hsq, Units.val_mul,
        Units.val_pow_eq_pow_val, mul_assoc]
      rfl
    obtain ⟨w, hw⟩ := hρ.exists_eq_mul_unit hρl e
    exact ⟨n, hn, y, w, hw.symm⟩
  inj y₁ y₂ u hu := by
    obtain ⟨r₁, v₁, h₁⟩ := hφ.surj (σ y₁)
    obtain ⟨r₂, v₂, h₂⟩ := hφ.surj (σ y₂)
    have e₁ : ψ (b r₁) * κ v₁ = ψ (b r₂) * κ v₂ * ρ u := by
      rw [← hφψ, ← hφψ, ← map_mul, ← map_mul, h₁, h₂, hsq, hsq, hu, map_mul]
    have e₂ : ψ (b r₁) =
        ψ (b r₂) * (Units.map κ v₂ * Units.map ρ u * (Units.map κ v₁)⁻¹ : MVˣ) := by
      rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc]
      exact (Units.eq_mul_inv_iff_mul_eq _).mpr e₁
    obtain ⟨k, l, hk, hkl, e₃⟩ := hψ.inj _ _ _ e₂
    have hl : IsUnit (ψ l) := hkl ▸ hk.mul (Units.isUnit _)
    obtain ⟨n, hn, k', hk' : b k' = k ^ n⟩ := hb.2 k
    obtain ⟨m, hm, l', hl' : b l' = l ^ m⟩ := hb.2 l
    have e₄ : r₁ ^ (n * m) * k' ^ m = r₂ ^ (n * m) * l' ^ n := by
      apply hb.1
      change b _ = b _
      rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hk', hl', ← pow_mul, ← pow_mul,
        mul_comm m n, ← mul_pow, ← mul_pow, e₃]
    have hk'' : IsUnit (φ (k' ^ m)) := by
      apply hκl
      rw [hφψ, map_pow, hk', ← pow_mul, map_pow]
      exact hk.pow _
    have hl'' : IsUnit (φ (l' ^ n)) := by
      apply hκl
      rw [hφψ, map_pow, hl', ← pow_mul, map_pow]
      exact hl.pow _
    obtain ⟨a, ha⟩ := hk''
    obtain ⟨c, hc⟩ := hl''
    have e₅ : φ r₁ ^ (n * m) * a = φ r₂ ^ (n * m) * c := by
      rw [ha, hc, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e₄]
    have e₆ : σ (y₁ ^ (n * m)) =
        σ (y₂ ^ (n * m)) * (c * a⁻¹ * (v₂ ^ (n * m))⁻¹ * v₁ ^ (n * m) : NTˣ) := by
      have e₇ : φ r₁ ^ (n * m) = φ r₂ ^ (n * m) * (c * a⁻¹ : NTˣ) := by
        rw [Units.val_mul, ← mul_assoc]
        exact (Units.eq_mul_inv_iff_mul_eq _).mpr e₅
      rw [map_pow, map_pow, ← h₁, ← h₂, mul_pow, mul_pow, e₇, Units.val_mul _ (v₁ ^ (n * m)),
        Units.val_mul _ (v₂ ^ (n * m))⁻¹, Units.val_pow_eq_pow_val v₁]
      have e₈ : (v₂ : NT) ^ (n * m) * ((v₂ ^ (n * m))⁻¹ : NTˣ) = 1 := by
        rw [← Units.val_pow_eq_pow_val, Units.mul_inv]
      calc φ r₂ ^ (n * m) * (c * a⁻¹ : NTˣ) * (v₁ : NT) ^ (n * m) =
            φ r₂ ^ (n * m) * ((v₂ : NT) ^ (n * m) * ((v₂ ^ (n * m))⁻¹ : NTˣ)) *
              (c * a⁻¹ : NTˣ) * (v₁ : NT) ^ (n * m) := by rw [e₈, mul_one]
        _ = _ := by ac_rfl
    obtain ⟨w, hw⟩ := hσ.exists_eq_mul_unit hσl e₆
    obtain ⟨z, rfl⟩ := hY y₁ y₂ w (n * m) (Nat.mul_pos hn hm) hw
    rw [mul_pow] at hw
    have hz : IsUnit z := by
      refine (isUnit_pow_iff (Nat.mul_pos hn hm).ne').mp ?_
      rw [mul_left_cancel hw]
      exact w.isUnit
    exact ⟨hz.unit, rfl⟩

end Monoids

section Stalks

variable (D : RegularSectionComparisons)

section Chart

variable {X : LogScheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]

/- A geometric point as a point of the identity étale neighbourhood. -/
private def identityPoint {S : Scheme.{0}} (x : Spec (.of Ω) ⟶ S) :
    (point x).fiber.obj (identityEtale S) :=
  Over.homMk x (Category.comp_id _)

/- The homomorphism from the monoid of a small chart to a stalk. -/
private def chartStalk (C : SmallChart X) (x : Spec (.of Ω) ⟶ X.scheme) :
    C.monoid →* stalk (point x) (logSheaf X) :=
  (germ (point x) (logSheaf X) (identityPoint x)).hom.comp (chartHom C)

private theorem isChartMap_chartStalk (C : SmallChart X) (x : Spec (.of Ω) ⟶ X.scheme) :
    IsChartMap (chartStalk C x) :=
  (isChartOver_logGenerator C Ω x (identityPoint x)).comp_bijective
    (e := (MulEquiv.ulift.symm : C.monoid ≃* ULift.{1} C.monoid).toMonoidHom)
      (MulEquiv.ulift.symm : C.monoid ≃* ULift.{1} C.monoid).bijective

end Chart

variable [InverseImageTheory.{0}] [N : NativeCategoryModel.{0}]

include D in
private theorem isUnit_of_isUnit_stalkHomOf {X Y : LogScheme.{0}} (f : X ⟶ Y) {Ω : Type} [Field Ω]
    [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X.scheme) (y : Spec (.of Ω) ⟶ Y.scheme)
    (h : x ≫ f.map = y) (m : stalk (point y) (logSheaf Y)) (hm : IsUnit (stalkHomOf f x y h m)) :
    IsUnit m := by
  subst h
  exact isUnit_of_isUnit_stalkHom D f x m hm

private theorem stalkHomOf_chartStalk {V T : LogScheme.{0}} {q : V ⟶ T} {CV : SmallChart V}
    {CT : SmallChart T} (M : ChartMorphism D q CV CT) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ V.scheme) (y : Spec (.of Ω) ⟶ T.scheme) (h : x ≫ q.map = y)
    (r : CT.monoid) :
    stalkHomOf q x y h (chartStalk CT y r) = chartStalk CV x (M.monoidMap r) :=
  (stalkHomOf_germ q x y h (identityPoint y) (identityPoint x) q.map (identityEtale_condition q)
    h _).trans (congrArg (germ (point x) (logSheaf V) (identityPoint x))
      (chartMorphism_globalPull D M r))

variable {W Y V T : LogScheme.{0}} (f : W ⟶ Y) {r : V ⟶ W} {s : T ⟶ Y} {q : V ⟶ T}
  (e : q ≫ s = r ≫ f) (hr : IsStrict r) (hs : IsStrict s) (hY : Y.IsFineSaturated)
  {CV : SmallChart V} {CT : SmallChart T} (M : ChartMorphism D q CV CT)
  (hM : IsKummerMonoidMap (CommMonCat.ofHom M.monoidMap))

include e hr hs hY hM

/- A log morphism with a Kummer chart on strict covers is Kummer up to units on stalks. -/
private theorem isKummerModUnits_stalkHom {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ V.scheme) (w : Spec (.of Ω) ⟶ W.scheme) (hw : x ≫ r.map = w) :
    IsKummerModUnits (stalkHom f w).hom := by
  subst hw
  have h₀ : (x ≫ q.map) ≫ s.map = (x ≫ r.map) ≫ f.map := by
    rw [Category.assoc, Category.assoc, ← comp_map, ← comp_map, e]
  have h₁ : x ≫ (q ≫ s).map = (x ≫ r.map) ≫ f.map := by rw [comp_map, ← h₀, Category.assoc]
  have h₂ : x ≫ (r ≫ f).map = (x ≫ r.map) ≫ f.map := by rw [comp_map, Category.assoc]
  have e₁ := stalkHomOf_comp q s x _ _ rfl h₀ h₁
  have e₂ := stalkHomOf_comp r f x _ _ rfl rfl h₂
  have e₃ : stalkHomOf f (x ≫ r.map) _ rfl = stalkHom f (x ≫ r.map) := Category.id_comp _
  have e₄ : stalkHomOf (q ≫ s) x _ h₁ = stalkHomOf (r ≫ f) x _ h₂ := by simp only [e]
  have hsq := e₁.symm.trans (e₄.trans e₂)
  rw [e₃] at hsq
  obtain ⟨_, hY'⟩ := stalk_of_isFineSaturated hY ((x ≫ r.map) ≫ f.map)
  exact isKummerModUnits_of_chart (fun y ↦ ConcreteCategory.congr_hom hsq y)
    (stalkHomOf_chartStalk D M x _ rfl) ((isStrict_iff_stalkHomOf s).mp hs Ω _ _ h₀)
    (isUnit_of_isUnit_stalkHomOf D s _ _ h₀) ((isStrict_iff_stalkHomOf r).mp hr Ω x _ rfl)
    (isUnit_of_isUnit_stalkHomOf D r x _ rfl) (isUnit_of_isUnit_stalkHomOf D q x _ rfl)
    (isChartMap_chartStalk CT _) (isChartMap_chartStalk CV x) hM hY'

/- A log morphism with a Kummer chart on strict covers is Kummer at the geometric points above
the image of the cover. -/
theorem isKummerMonoidMap_of_exists {K : Type} [Field K] [IsSepClosed K]
    (x : Spec (.of K) ⟶ W.scheme) (v : V.scheme) (hv : r.map v = x default) :
    IsKummerMonoidMap (geometricGhostMap W Y f K x).map := by
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := x) (g := r.map) default v
    hv.symm
  let P := pullback x r.map
  let L := SeparableClosure (P.residueField z)
  let t : Spec (.of L) ⟶ P := (Scheme.SpecToEquivOfField L P).symm
    ⟨z, CommRingCat.ofHom (algebraMap (P.residueField z) _)⟩
  let i : CommRingCat.of K ⟶ CommRingCat.of L := Spec.preimage (t ≫ pullback.fst _ _)
  have hi : Spec.map i = t ≫ pullback.fst _ _ := Spec.map_preimage _
  refine isKummerMonoidMap_of_fieldExtension f i.hom x ((t ≫ pullback.snd _ _) ≫ r.map) ?_ ?_
  · refine (congrArg (· ≫ x) hi).trans ?_
    rw [Category.assoc, Category.assoc, pullback.condition]
  · exact isKummerMonoidMap_geometricGhostMap f _
      (isKummerModUnits_stalkHom D f e hr hs hY M hM (t ≫ pullback.snd _ _) _ rfl)

end Stalks

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
