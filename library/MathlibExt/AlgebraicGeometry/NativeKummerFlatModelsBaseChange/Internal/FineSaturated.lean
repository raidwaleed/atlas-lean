/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.ChartStalks

/-!
# Fine saturated log schemes

A log scheme has local charts with a given property if and only if every geometric point has an
étale neighbourhood with such a chart. This property passes to the source of a strict morphism.
The sections of a fine saturated log scheme over any étale neighbourhood form a cancellative
monoid that contains the roots of its elements.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open LogStructures EtaleLogSchemes EtaleLogDiagrams SmallEtaleGeometry EtaleLogNativeCategory
open KatoChartCoefficientModels GeometricLogGhosts

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

section Monoids

variable {P : CommMonCat.{1}}

theorem isIntegralMonoid_iff : IsIntegralMonoid P ↔ IsCancelMul P :=
  ⟨fun h ↦ h.isCancelMul _ (map_mul Algebra.GrothendieckGroup.of),
    fun _ ↦ Algebra.GrothendieckGroup.of_injective⟩

theorem hasRoots_of_isSaturatedMonoid (h : IsSaturatedMonoid P) : HasRoots P := by
  intro x y z n hn e
  obtain ⟨w, hw⟩ := h.2 (Algebra.GrothendieckGroup.of x / Algebra.GrothendieckGroup.of y) n hn
    ⟨z, by rw [div_pow, ← map_pow, ← map_pow, e, map_mul, mul_div_cancel_left]⟩
  refine ⟨w, h.1 ?_⟩
  rw [map_mul, hw, mul_div_cancel]

theorem isSaturatedMonoid_of_hasRoots [IsCancelMul P] (h : HasRoots P) : IsSaturatedMonoid P := by
  refine ⟨isIntegralMonoid_iff.mpr inferInstance, fun g n hn ⟨p, hp⟩ ↦ ?_⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := (Localization.monoidOf (⊤ : Submonoid P)).surj g
  have hg : g = Algebra.GrothendieckGroup.of x / Algebra.GrothendieckGroup.of (y : P) :=
    eq_div_iff_mul_eq'.mpr hxy
  obtain ⟨w, rfl⟩ := h x y p n hn (Algebra.GrothendieckGroup.of_injective (by
    rw [map_pow, map_mul, map_pow, hp, hg, div_pow, mul_div_cancel]))
  exact ⟨w, by rw [hg, map_mul, mul_div_cancel_left]⟩

end Monoids

section LocalCharts

variable {X : LogScheme.{0}} {P : CommMonCat.{1}}

/- The restriction of a homomorphism to the sections. -/
abbrev restrictHom {U V : X.scheme.Etale} (φ : P ⟶ Sections X U) (a : V ⟶ U) : P ⟶ Sections X V :=
  φ ≫ (logSheaf X).obj.map a.op

theorem IsChartOver.restrict {U V : X.scheme.Etale} {φ : P ⟶ Sections X U} (h : IsChartOver φ)
    (a : V ⟶ U) : IsChartOver (restrictHom φ a) := by
  intro Ω _ _ x v
  have e : restrictHom φ a ≫ germ (point x) (logSheaf X) v =
      φ ≫ germ (point x) (logSheaf X) ((point x).fiber.map a v) := by
    rw [Category.assoc]
    exact congrArg (φ ≫ ·) ((point x).toPresheafFiber_w a v (logSheaf X).obj)
  rw [e]
  exact h Ω x _

/- Local charts with a given property exist if and only if every geometric point has a
neighbourhood with such a chart. -/
theorem hasCharts_iff (condition : CommMonCat.{1} → Prop) :
    HasCharts X.scheme.smallEtaleTopology X.log condition ↔
      ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X.scheme),
        ∃ (V : X.scheme.Etale) (_ : (point x).fiber.obj V) (P : CommMonCat.{1})
          (φ : P ⟶ Sections X V), condition P ∧ IsChartOver φ := by
  constructor
  · intro h Ω _ _ x
    obtain ⟨I, V, f, hcov, hc⟩ := h (identityEtale X.scheme)
    obtain ⟨W, g, ⟨Z, a, b, ⟨i⟩, rfl⟩, w, -⟩ := (point x).jointly_surjective _ hcov
      (Over.homMk x (Category.comp_id _))
    obtain ⟨P, hP, ⟨C⟩⟩ := hc i
    exact ⟨V i, (point x).fiber.map a w, P, chartSections C, hP, isChartOver_chartSections C⟩
  · intro h U
    let I : Type 1 := {W : Σ V : X.scheme.Etale, V ⟶ U //
      ∃ P : CommMonCat.{1}, condition P ∧ Nonempty (Chart X.scheme.smallEtaleTopology X.log W.1 P)}
    refine ⟨I, fun i ↦ i.1.1, fun i ↦ i.1.2, ?_, fun i ↦ i.2⟩
    refine detectsCovers_isGeometricPoint X.scheme _ ?_
    rintro Φ ⟨Ω, _, _, x, rfl⟩ u
    obtain ⟨V, v, P, φ, hP, hφ⟩ := h Ω x
    obtain ⟨W, a, b, w, rfl, rfl⟩ := exists_common_neighborhood (point x) u v
    obtain ⟨C, -⟩ := exists_chart _ (hφ.restrict b)
    let i : I := ⟨⟨W, a⟩, P, hP, ⟨C⟩⟩
    exact ⟨W, a, ⟨W, 𝟙 W, a, ⟨i⟩, Category.id_comp a⟩, w, rfl⟩

end LocalCharts

section Strict

variable [InverseImageTheory.{0}] {X Y : LogScheme.{0}} {f : EtaleLogSchemes.Hom X Y}
  {P : CommMonCat.{1}}

/- Charts pull back along strict morphisms. -/
theorem IsChartOver.pull (hf : IsStrict f) {V : Y.scheme.Etale} {φ : P ⟶ Sections Y V}
    (h : IsChartOver φ) {W : X.scheme.Etale} (c : W.left ⟶ V.left)
    (hc : c ≫ V.hom = W.hom ≫ f.map) :
    IsChartOver (P := P) (φ ≫ CommMonCat.ofHom (Internal.pull f c hc)) := by
  intro Ω _ _ x w
  let a : (point (x ≫ f.map)).fiber.obj V := Over.homMk (w.left ≫ c) (by
    have hw : w.left ≫ W.hom = x := Over.w w
    refine (Category.assoc _ _ _).trans ((congrArg (w.left ≫ ·) hc).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.map) hw))
  have e : (φ ≫ CommMonCat.ofHom (Internal.pull f c hc)) ≫ germ (point x) (logSheaf X) w =
      (φ ≫ germ (point (x ≫ f.map)) (logSheaf Y) a) ≫ stalkHom f x := by
    ext p
    exact (stalkHom_germ f x a w c hc rfl (φ p)).symm
  rw [e]
  exact ((isStrict_iff_isChartMap f).mp hf Ω x).comp (h Ω (x ≫ f.map) a)

/- Local charts with a given property pull back along strict morphisms. -/
private theorem hasCharts_of_isStrict (hf : IsStrict f) {condition : CommMonCat.{1} → Prop}
    (h : HasCharts Y.scheme.smallEtaleTopology Y.log condition) :
    HasCharts X.scheme.smallEtaleTopology X.log condition := by
  rw [hasCharts_iff] at h ⊢
  intro Ω _ _ x
  obtain ⟨V, v, P, φ, hP, hφ⟩ := h Ω (x ≫ f.map)
  exact ⟨(etaleBaseChange f.map).obj V, geometricLift f.map x V v, P, _, hP,
    hφ.pull hf (projection f.map V) (projection_comp_hom f.map V)⟩

/- The source of a strict morphism to a fine saturated log scheme is fine and saturated. -/
theorem isFineSaturated_of_isStrict (hf : IsStrict f) (hY : Y.IsFineSaturated) :
    X.IsFineSaturated :=
  hasCharts_of_isStrict hf hY

end Strict

section Sections

variable {X : LogScheme.{0}}

/- The stalks of a fine saturated log scheme are cancellative and contain the roots of their
elements. -/
theorem stalk_of_isFineSaturated (hX : X.IsFineSaturated) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ X.scheme) : IsCancelMul (stalk (point x) (logSheaf X)) ∧
      HasRoots (stalk (point x) (logSheaf X)) := by
  obtain ⟨V, v, P, φ, hP, hφ⟩ := (hasCharts_iff _).mp hX Ω x
  have : IsCancelMul P := isIntegralMonoid_iff.mp hP.1.1
  exact ⟨(hφ Ω x v).isCancelMul, (hφ Ω x v).hasRoots (hasRoots_of_isSaturatedMonoid hP.2)⟩

/- Sections with the same germs are equal. -/
private theorem section_ext {U : X.scheme.Etale} {m n : Sections X U}
    (h : ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X.scheme)
      (u : (point x).fiber.obj U),
        germ (point x) (logSheaf X) u m = germ (point x) (logSheaf X) u n) : m = n := by
  refine Sheaf.isSeparated (logSheaf X) U _ (detectsCovers_isGeometricPoint X.scheme
    (Presheaf.equalizerSieve (F := (logSheaf X).obj) (X := op U) m n) ?_) m n fun V a ha ↦ ha
  rintro Φ ⟨Ω, _, _, x, rfl⟩ u
  obtain ⟨V, a, v, hv, e⟩ := (germ_eq_iff _ _ _ _ _).mp (h Ω x u)
  exact ⟨V, a, e, v, hv⟩

theorem isCancelMul_sections (hX : X.IsFineSaturated) (U : X.scheme.Etale) :
    IsCancelMul (Sections X U) := by
  refine @CommMagma.IsLeftCancelMul.toIsCancelMul _ _ ⟨fun a b c e ↦ section_ext ?_⟩
  intro Ω _ _ x u
  have := (stalk_of_isFineSaturated hX x).1
  have e' := congrArg (germ (point x) (logSheaf X) u) e
  exact mul_left_cancel (by simpa only [map_mul] using e')

/- A section that is divisible by another one at every geometric point is divisible by it. -/
private theorem exists_eq_mul (hX : X.IsFineSaturated) {U : X.scheme.Etale} (m n : Sections X U)
    (h : ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X.scheme)
      (u : (point x).fiber.obj U), ∃ w,
        germ (point x) (logSheaf X) u m = germ (point x) (logSheaf X) u n * w) :
    ∃ w, m = n * w := by
  let F := logSheaf X
  let S : Sieve U :=
    { arrows V a := ∃ w : Sections X V, F.obj.map a.op m = F.obj.map a.op n * w
      downward_closed := by
        rintro V W a ⟨w, hw⟩ b
        refine ⟨F.obj.map b.op w, ?_⟩
        rw [op_comp, F.obj.map_comp, CommMonCat.comp_apply, CommMonCat.comp_apply, hw, map_mul] }
  have hS : S ∈ X.scheme.smallEtaleTopology U := by
    refine detectsCovers_isGeometricPoint X.scheme S ?_
    rintro Φ ⟨Ω, _, _, x, rfl⟩ u
    obtain ⟨w, hw⟩ := h Ω x u
    obtain ⟨V, v, w, rfl⟩ := exists_germ_eq _ w
    obtain ⟨W, a, b, t, rfl, rfl⟩ := exists_common_neighborhood (point x) u v
    rw [← germ_map, ← germ_map, ← germ_map, ← map_mul] at hw
    obtain ⟨W', c, t', rfl, e⟩ := (germ_eq_iff _ _ _ _ _).mp hw
    refine ⟨W', c ≫ a, ⟨F.obj.map c.op (F.obj.map b.op w), ?_⟩, t', by simp⟩
    rw [op_comp, F.obj.map_comp, CommMonCat.comp_apply, CommMonCat.comp_apply, e, map_mul]
  have hF := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((sheafCompose X.scheme.smallEtaleTopology (forget CommMonCat.{1})).obj F).property S hS
  let q {V : X.scheme.Etale} (a : V ⟶ U) (ha : S a) : Sections X V := ha.choose
  let t : Presieve.FamilyOfElements (F.obj ⋙ forget CommMonCat.{1}) S.arrows := fun _ a ha ↦ q a ha
  have ht {V : X.scheme.Etale} (a : V ⟶ U) (ha : S a) :
      F.obj.map a.op m = F.obj.map a.op n * q a ha := ha.choose_spec
  have hc : t.Compatible := by
    intro V₁ V₂ W g₁ g₂ a₁ a₂ h₁ h₂ e
    have := isCancelMul_sections hX W
    refine mul_left_cancel (a := F.obj.map (g₁ ≫ a₁).op n) ?_
    have e₁ : F.obj.map (g₁ ≫ a₁).op m =
        F.obj.map (g₁ ≫ a₁).op n * F.obj.map g₁.op (q a₁ h₁) := by
      rw [op_comp, F.obj.map_comp, CommMonCat.comp_apply, CommMonCat.comp_apply, ht a₁ h₁, map_mul]
    have e₂ : F.obj.map (g₂ ≫ a₂).op m =
        F.obj.map (g₂ ≫ a₂).op n * F.obj.map g₂.op (q a₂ h₂) := by
      rw [op_comp, F.obj.map_comp, CommMonCat.comp_apply, CommMonCat.comp_apply, ht a₂ h₂, map_mul]
    rw [← e] at e₂
    exact e₁.symm.trans e₂
  refine ⟨hF.amalgamate t hc, ?_⟩
  refine Sheaf.isSeparated F U S hS _ _ fun V a ha ↦ ?_
  refine Eq.trans ?_ (map_mul (F.obj.map a.op).hom _ _).symm
  refine (ht a ha).trans (congrArg (F.obj.map a.op n * ·) ?_)
  exact (hF.valid_glue hc a ha).symm

/- The sections of a fine saturated log scheme contain the roots of their elements. -/
theorem hasRoots_sections (hX : X.IsFineSaturated) (U : X.scheme.Etale) :
    HasRoots (Sections X U) := by
  intro x y z n hn e
  refine exists_eq_mul hX x y fun Ω _ _ p u ↦ ?_
  refine (stalk_of_isFineSaturated hX p).2 _ _ (germ (point p) (logSheaf X) u z) n hn ?_
  rw [← map_pow, e, map_mul, map_pow]

end Sections

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
