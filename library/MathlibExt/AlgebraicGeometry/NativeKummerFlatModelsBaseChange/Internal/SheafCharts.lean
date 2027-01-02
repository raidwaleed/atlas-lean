/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal.ChartMaps
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import MathlibExt.CategoryTheory.CommMonoidColimits
public import Mathlib.Algebra.Category.MonCat.FilteredColimits
public import Mathlib.Algebra.Category.MonCat.Limits
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.GroupTheory.Congruence.Hom

/-!
# Logification squares of sheaves of monoids, checked at points

Let `α : M ⟶ O` be a map of sheaves of commutative monoids and `υ : G ⟶ M` a sheaf of units.
A map `g : N ⟶ M` makes `M` the logification of `N`, that is, the pushout of `N` and `G` along
the elements of `N` that become units, if and only if at each point of a conservative family
the map induced by `g` is a chart map.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal

universe w

section Monoids

variable {K N G M : CommMonCat.{w}}

/- The congruence on `N × G` whose quotient is the pushout of `N` and `G` along `K`. -/
private def pushoutCon (a : K ⟶ N) (b : K ⟶ G) : Con (N × G) where
  r p q := ∃ k l : K, p.1 * a k = q.1 * a l ∧ p.2 * b l = q.2 * b k
  iseqv := by
    refine ⟨fun p ↦ ⟨1, 1, rfl, rfl⟩, ?_, ?_⟩
    · rintro p q ⟨k, l, h, h'⟩
      exact ⟨l, k, h.symm, h'.symm⟩
    · rintro p q r ⟨k, l, h, h'⟩ ⟨k', l', e, e'⟩
      refine ⟨k * k', l * l', ?_, ?_⟩
      · rw [map_mul, ← mul_assoc, h, mul_right_comm, e, map_mul]
        ac_rfl
      · rw [map_mul, ← mul_assoc, h', mul_right_comm, e', map_mul]
        ac_rfl
  mul' := by
    rintro p q r s ⟨k, l, h, h'⟩ ⟨k', l', e, e'⟩
    refine ⟨k * k', l * l', ?_, ?_⟩
    · calc p.1 * r.1 * a (k * k') = p.1 * a k * (r.1 * a k') := by rw [map_mul]; ac_rfl
        _ = q.1 * s.1 * a (l * l') := by rw [h, e, map_mul]; ac_rfl
    · calc p.2 * r.2 * b (l * l') = p.2 * b l * (r.2 * b l') := by rw [map_mul]; ac_rfl
        _ = q.2 * s.2 * b (k * k') := by rw [h', e', map_mul]; ac_rfl

variable {a : K ⟶ N} {b : K ⟶ G} {i : N ⟶ M} {j : G ⟶ M}

private theorem pushout_presentation (h : IsPushout a b i j) (hG : ∀ t : G, IsUnit t) :
    (∀ m : M, ∃ n t, i n * j t = m) ∧
      ∀ n₁ n₂ t₁ t₂, i n₁ * j t₁ = i n₂ * j t₂ →
        ∃ k l : K, n₁ * a k = n₂ * a l ∧ t₁ * b l = t₂ * b k := by
  let Q := CommMonCat.of (pushoutCon a b).Quotient
  let i' : N ⟶ Q := CommMonCat.ofHom ((pushoutCon a b).mk'.comp (MonoidHom.inl N G))
  let j' : G ⟶ Q := CommMonCat.ofHom ((pushoutCon a b).mk'.comp (MonoidHom.inr N G))
  have hw : a ≫ i' = b ≫ j' := by
    ext k
    exact (pushoutCon a b).eq.mpr ⟨1, k, by simp; rfl, by simp; rfl⟩
  let d : M ⟶ Q := h.desc i' j' hw
  have hd (n : N) (t : G) : d (i n * j t) = (pushoutCon a b).mk' (n, t) := by
    have h₁ : d (i n) = i' n := ConcreteCategory.congr_hom (h.inl_desc i' j' hw) n
    have h₂ : d (j t) = j' t := ConcreteCategory.congr_hom (h.inr_desc i' j' hw) t
    rw [map_mul, h₁, h₂]
    change (pushoutCon a b).mk' (n, 1) * (pushoutCon a b).mk' (1, t) = _
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  have hab (k : K) : i (a k) = j (b k) := ConcreteCategory.congr_hom h.w k
  let e : Q ⟶ M := CommMonCat.ofHom ((pushoutCon a b).lift (i.hom.coprod j.hom) (by
    rintro ⟨n₁, t₁⟩ ⟨n₂, t₂⟩ ⟨k, l, h₁, h₂⟩
    change i n₁ * j t₁ = i n₂ * j t₂
    have h₁' : i n₁ * j (b k) = i n₂ * j (b l) := by
      rw [← hab, ← hab, ← map_mul, ← map_mul]
      exact congrArg i h₁
    have h₂' : j t₁ * j (b l) = j t₂ * j (b k) := by
      rw [← map_mul, ← map_mul]
      exact congrArg j h₂
    refine (((hG (b k)).map j.hom).mul ((hG (b l)).map j.hom)).mul_right_cancel ?_
    change i n₁ * j t₁ * (j (b k) * j (b l)) = i n₂ * j t₂ * (j (b k) * j (b l))
    calc _ = i n₁ * j (b k) * (j t₁ * j (b l)) := by ac_rfl
      _ = i n₂ * j (b l) * (j t₂ * j (b k)) := by rw [h₁', h₂']
      _ = _ := by ac_rfl))
  have hde : d ≫ e = 𝟙 M := by
    apply h.hom_ext
    · rw [Category.comp_id, ← Category.assoc, h.inl_desc]
      ext n
      change i n * j 1 = i n
      rw [map_one, mul_one]
    · rw [Category.comp_id, ← Category.assoc, h.inr_desc]
      ext t
      change i 1 * j t = j t
      rw [map_one, one_mul]
  refine ⟨fun m ↦ ?_, fun n₁ n₂ t₁ t₂ he ↦ ?_⟩
  · obtain ⟨⟨n, t⟩, hq⟩ := Con.mk'_surjective (c := pushoutCon a b) (d m)
    refine ⟨n, t, ?_⟩
    have h₁ : e (d m) = m := ConcreteCategory.congr_hom hde m
    rw [← h₁, ← hq]
    rfl
  · have := congrArg d he
    rw [hd, hd] at this
    exact (pushoutCon a b).eq.mp this

end Monoids

section Sites

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}

instance preservesFilteredColimits_forget :
    PreservesFilteredColimitsOfSize.{0, 0} (forget CommMonCat.{1}) :=
  preservesFilteredColimitsOfSize_shrink.{0, 1, 0, 1} _

instance hasSheafCompose_forget : J.HasSheafCompose (forget CommMonCat.{1}) := by
  have : PreservesLimitsOfSize.{0, 1} (forget CommMonCat.{1}) :=
    preservesLimitsOfSize_shrink.{1, 1, 0, 1} _
  infer_instance

/- The stalk of a sheaf of monoids at a point. -/
abbrev stalk (Φ : GrothendieckTopology.Point.{0} J) (F : Sheaf J CommMonCat.{1}) : CommMonCat.{1} :=
  Φ.sheafFiber.obj F

/- The map of stalks induced by a map of sheaves of monoids. -/
abbrev stalkMap (Φ : GrothendieckTopology.Point.{0} J) {F G : Sheaf J CommMonCat.{1}} (f : F ⟶ G) :
    stalk Φ F ⟶ stalk Φ G :=
  Φ.sheafFiber.map f

/- The germ of a section of a sheaf of monoids at a point of its domain. -/
abbrev germ (Φ : GrothendieckTopology.Point.{0} J) (F : Sheaf J CommMonCat.{1}) {X : C}
    (u : Φ.fiber.obj X) : F.obj.obj (op X) ⟶ stalk Φ F :=
  Φ.toPresheafFiber X u F.obj

theorem exists_germ_eq (Φ : GrothendieckTopology.Point.{0} J) {F : Sheaf J CommMonCat.{1}}
    (t : stalk Φ F) : ∃ (X : C) (u : Φ.fiber.obj X) (s : F.obj.obj (op X)), germ Φ F u s = t :=
  Φ.toPresheafFiber_jointly_surjective (P := F.obj) t

theorem exists_germ_eq₂ (Φ : GrothendieckTopology.Point.{0} J) {F : Sheaf J CommMonCat.{1}}
    (t t' : stalk Φ F) : ∃ (X : C) (u : Φ.fiber.obj X) (s s' : F.obj.obj (op X)),
      germ Φ F u s = t ∧ germ Φ F u s' = t' :=
  Φ.toPresheafFiber_jointly_surjective₂ (P := F.obj) t t'

theorem stalkMap_germ (Φ : GrothendieckTopology.Point.{0} J) {F G : Sheaf J CommMonCat.{1}}
    (f : F ⟶ G) {X : C} (u : Φ.fiber.obj X) (s : F.obj.obj (op X)) :
    stalkMap Φ f (germ Φ F u s) = germ Φ G u (f.hom.app _ s) :=
  Φ.toPresheafFiber_naturality_apply f.hom X u s

theorem germ_map (Φ : GrothendieckTopology.Point.{0} J) (F : Sheaf J CommMonCat.{1}) {X Y : C}
    (g : Y ⟶ X) (v : Φ.fiber.obj Y) (s : F.obj.obj (op X)) :
    germ Φ F v (F.obj.map g.op s) = germ Φ F (Φ.fiber.map g v) s :=
  Φ.toPresheafFiber_w_apply g v F.obj s

/- Two neighbourhoods of a point have a common refinement. -/
theorem exists_common_neighborhood (Φ : GrothendieckTopology.Point.{0} J) {X Y : C}
    (u : Φ.fiber.obj X) (v : Φ.fiber.obj Y) : ∃ (W : C) (a : W ⟶ X) (b : W ⟶ Y)
      (w : Φ.fiber.obj W), Φ.fiber.map a w = u ∧ Φ.fiber.map b w = v :=
  let W := IsCofiltered.min (Φ.fiber.elementsMk X u) (Φ.fiber.elementsMk Y v)
  ⟨W.obj, (IsCofiltered.minToLeft _ _ : W ⟶ Φ.fiber.elementsMk X u).hom,
    (IsCofiltered.minToRight _ _ : W ⟶ Φ.fiber.elementsMk Y v).hom, W.val,
    (IsCofiltered.minToLeft _ _ : W ⟶ Φ.fiber.elementsMk X u).map_val,
    (IsCofiltered.minToRight _ _ : W ⟶ Φ.fiber.elementsMk Y v).map_val⟩

/- Germs of two sections over different neighbourhoods agree if and only if the sections agree
on a common refinement. -/
private theorem germ_eq_germ_iff (Φ : GrothendieckTopology.Point.{0} J) (F : Sheaf J CommMonCat.{1})
    {X Y : C} (u : Φ.fiber.obj X) (v : Φ.fiber.obj Y) (s : F.obj.obj (op X))
    (t : F.obj.obj (op Y)) :
    germ Φ F u s = germ Φ F v t ↔
      ∃ (W : C) (a : W ⟶ X) (b : W ⟶ Y) (w : Φ.fiber.obj W), Φ.fiber.map a w = u ∧
        Φ.fiber.map b w = v ∧ F.obj.map a.op s = F.obj.map b.op t := by
  constructor
  · intro h
    obtain ⟨W, a, b, w, rfl, rfl⟩ := exists_common_neighborhood Φ u v
    rw [← germ_map, ← germ_map] at h
    obtain ⟨W', c, w', rfl, h'⟩ := (Φ.toPresheafFiber_eq_iff' _ _ _ _).mp h
    refine ⟨W', c ≫ a, c ≫ b, w', by simp, by simp, ?_⟩
    simpa only [op_comp, Functor.map_comp, CommMonCat.comp_apply] using h'
  · rintro ⟨W, a, b, w, rfl, rfl, h⟩
    rw [← germ_map, ← germ_map, h]

/- Germs of two sections over the same neighbourhood agree if and only if the sections agree
on a smaller neighbourhood. -/
theorem germ_eq_iff (Φ : GrothendieckTopology.Point.{0} J) (F : Sheaf J CommMonCat.{1})
    {X : C} (u : Φ.fiber.obj X) (s t : F.obj.obj (op X)) :
    germ Φ F u s = germ Φ F u t ↔ ∃ (W : C) (a : W ⟶ X) (w : Φ.fiber.obj W),
      Φ.fiber.map a w = u ∧ F.obj.map a.op s = F.obj.map a.op t :=
  Φ.toPresheafFiber_eq_iff' _ _ _ _

/- A germ that is a unit is the germ of a unit. -/
theorem exists_isUnit_map (Φ : GrothendieckTopology.Point.{0} J) (F : Sheaf J CommMonCat.{1})
    {X : C} (u : Φ.fiber.obj X) (s : F.obj.obj (op X)) (hs : IsUnit (germ Φ F u s)) :
    ∃ (Y : C) (g : Y ⟶ X) (y : Φ.fiber.obj Y), Φ.fiber.map g y = u ∧
      IsUnit (F.obj.map g.op s) := by
  obtain ⟨t, ht⟩ := hs.exists_right_inv
  obtain ⟨Z, v, t, rfl⟩ := exists_germ_eq Φ t
  obtain ⟨W, a, b, w, rfl, rfl⟩ := exists_common_neighborhood Φ u v
  rw [← germ_map, ← germ_map, ← map_mul, ← map_one (germ Φ F w).hom] at ht
  obtain ⟨W', c, w', rfl, h'⟩ := (germ_eq_iff Φ F _ _ _).mp ht
  refine ⟨W', c ≫ a, w', by simp, ?_⟩
  rw [map_mul, map_one] at h'
  rw [op_comp, Functor.map_comp, CommMonCat.comp_apply]
  exact .of_mul_eq_one _ h'

/- A family of points detects covering sieves if a sieve is covering as soon as it is jointly
surjective on the fibres at these points. -/
def DetectsCovers (P : GrothendieckTopology.Point.{0} J → Prop) : Prop :=
  ∀ ⦃X : C⦄ (S : Sieve X), (∀ Φ, P Φ → ∀ x : Φ.fiber.obj X, ∃ (Y : C) (g : Y ⟶ X) (_ : S g)
    (y : Φ.fiber.obj Y), Φ.fiber.map g y = x) → S ∈ J X

/- A map of sheaves of monoids is an isomorphism if it is bijective at enough points. -/
private theorem isIso_of_bijective_fiber {P : GrothendieckTopology.Point.{0} J → Prop}
    (hP : DetectsCovers P) {F G : Sheaf J CommMonCat.{1}} (f : F ⟶ G)
    (hf : ∀ Φ, P Φ → Function.Bijective (stalkMap Φ f)) : IsIso f := by
  rw [← Sheaf.isLocallyBijective_iff_isIso f]
  refine ⟨⟨fun {X} x y h ↦ hP _ fun Φ hΦ u ↦ ?_⟩, ⟨fun {X} s ↦ hP _ fun Φ hΦ u ↦ ?_⟩⟩
  · have h' : germ Φ F u x = germ Φ F u y := by
      apply (hf Φ hΦ).1
      rw [stalkMap_germ, stalkMap_germ]
      exact congrArg _ h
    obtain ⟨Y, g, y', hy, e⟩ := (germ_eq_iff _ _ _ _ _).mp h'
    exact ⟨Y, g, e, y', hy⟩
  · obtain ⟨t, ht⟩ := (hf Φ hΦ).2 (germ Φ G u s)
    obtain ⟨Y, v, t, rfl⟩ := exists_germ_eq Φ t
    rw [stalkMap_germ] at ht
    obtain ⟨W, a, b, w, -, hb, h⟩ := (germ_eq_germ_iff Φ _ _ _ _ _).mp ht
    exact ⟨W, b, ⟨F.obj.map a.op t, (NatTrans.naturality_apply f.hom a.op t).trans h⟩, w, hb⟩

/- The unit part of a sheaf of monoids `M` over a multiplicative sheaf `O`: `G` consists of the
units of `O`, and `υ` identifies `G` with the elements of `M` whose image in `O` is a unit. -/
structure UnitPart {M O G : Sheaf J CommMonCat.{1}} (α : M ⟶ O) (ι : G ⟶ O) (υ : G ⟶ M) :
    Prop where
  fac : υ ≫ α = ι
  isUnit : ∀ (U : Cᵒᵖ) (t : G.obj.obj U), IsUnit t
  injective : ∀ U : Cᵒᵖ, Function.Injective (ι.hom.app U)
  exists_eq : ∀ (U : Cᵒᵖ) (r : O.obj.obj U), IsUnit r → ∃ t, ι.hom.app U t = r
  eq_of_eq : ∀ (U : Cᵒᵖ) (m : M.obj.obj U) (t : G.obj.obj U),
    α.hom.app U m = ι.hom.app U t → m = υ.hom.app U t

namespace UnitPart

variable {M O G : Sheaf J CommMonCat.{1}} {α : M ⟶ O} {ι : G ⟶ O} {υ : G ⟶ M}
  (h : UnitPart α ι υ) (Φ : GrothendieckTopology.Point.{0} J)

include h

private theorem isUnit_stalk (t : stalk Φ G) : IsUnit t := by
  obtain ⟨X, x, t, rfl⟩ := exists_germ_eq Φ t
  exact (h.isUnit _ t).map (germ Φ G x).hom

private theorem exists_eq_stalk (m : stalk Φ M) (hm : IsUnit m) : ∃ t, stalkMap Φ υ t = m := by
  obtain ⟨X, x, m, rfl⟩ := exists_germ_eq Φ m
  obtain ⟨Y, g, y, rfl, hu⟩ := exists_isUnit_map Φ M x m hm
  obtain ⟨t, ht⟩ := h.exists_eq _ _ (hu.map (α.hom.app _).hom)
  refine ⟨germ Φ G y t, ?_⟩
  rw [stalkMap_germ, ← germ_map]
  exact congrArg _ (h.eq_of_eq _ _ _ ht.symm).symm

private theorem injective_stalk : Function.Injective (stalkMap Φ υ) := by
  intro t t' e
  obtain ⟨X, x, t, t', rfl, rfl⟩ := exists_germ_eq₂ Φ t t'
  have e' : germ Φ O x (ι.hom.app _ t) = germ Φ O x (ι.hom.app _ t') := by
    have := congrArg (stalkMap Φ α) e
    rw [stalkMap_germ, stalkMap_germ, stalkMap_germ, stalkMap_germ] at this
    rw [← h.fac]
    exact this
  obtain ⟨Y, g, y, rfl, e₂⟩ := (germ_eq_iff _ _ _ _ _).mp e'
  refine (germ_eq_iff _ _ _ _ _).mpr ⟨Y, g, y, rfl, h.injective _ ?_⟩
  exact (NatTrans.naturality_apply ι.hom g.op t).trans
    (e₂.trans (NatTrans.naturality_apply ι.hom g.op t').symm)

end UnitPart

section Quotient

variable {M O G Q : Sheaf J CommMonCat.{1}} {α : M ⟶ O} {ι : G ⟶ O} {υ : G ⟶ M}

/- The terminal sheaf of monoids has only trivial sections. -/
private theorem terminal_section_eq_one (U : Cᵒᵖ) (t : (⊤_ (Sheaf J CommMonCat.{1})).obj.obj U) :
    t = 1 := by
  let e : (⊤_ (Sheaf J CommMonCat.{1})) ⟶ ⊤_ (Sheaf J CommMonCat.{1}) :=
    ⟨{ app := fun _ ↦ CommMonCat.ofHom 1 }⟩
  exact ConcreteCategory.congr_hom (congrArg (fun q ↦ q.hom.app U)
    (terminal.hom_ext (𝟙 _) e)) t

/- The stalks of the quotient of a sheaf of monoids by its units are the quotients of the stalks
by their units. -/
theorem stalkMap_quotient (h : UnitPart α ι υ) {q : M ⟶ Q} {j : ⊤_ (Sheaf J CommMonCat.{1}) ⟶ Q}
    (hp : IsPushout υ (terminal.from G) q j) (Φ : GrothendieckTopology.Point.{0} J) :
    Function.Surjective (stalkMap Φ q) ∧
      ∀ m n, stalkMap Φ q m = stalkMap Φ q n ↔ ∃ u : (stalk Φ M)ˣ, m = n * u := by
  have ht (t : stalk Φ (⊤_ (Sheaf J CommMonCat.{1}))) : t = 1 := by
    obtain ⟨X, x, t, rfl⟩ := exists_germ_eq Φ t
    exact (congrArg (germ Φ _ x) (terminal_section_eq_one (op X) t)).trans
      (map_one (germ Φ _ x).hom)
  obtain ⟨h₁, h₂⟩ := pushout_presentation (hp.map Φ.sheafFiber) (fun t ↦ ht t ▸ isUnit_one)
  refine ⟨fun e ↦ ?_, fun m n ↦ ⟨fun e ↦ ?_, ?_⟩⟩
  · obtain ⟨m, t, rfl⟩ := h₁ e
    refine ⟨m, ?_⟩
    rw [ht t, map_one, mul_one]
  · obtain ⟨k, l, hkl, -⟩ := h₂ m n 1 1 (by rw [map_one, mul_one, mul_one]; exact e)
    let u := ((h.isUnit_stalk Φ k).map (stalkMap Φ υ).hom).unit
    let v := ((h.isUnit_stalk Φ l).map (stalkMap Φ υ).hom).unit
    have hkl' : m * u = n * v := hkl
    exact ⟨v * u⁻¹, by rw [Units.val_mul, ← mul_assoc, ← hkl', Units.mul_inv_cancel_right]⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨t, ht'⟩ := h.exists_eq_stalk Φ u u.isUnit
    have hw : stalkMap Φ q (stalkMap Φ υ t) = 1 := by
      refine (ConcreteCategory.congr_hom (hp.map Φ.sheafFiber).w t).trans ?_
      exact (congrArg (stalkMap Φ j) (ht _)).trans (map_one (stalkMap Φ j).hom)
    rw [map_mul, ← ht', hw, mul_one]

end Quotient

section Logification

variable {M O G N : Sheaf J CommMonCat.{1}} {α : M ⟶ O} {ι : G ⟶ O} {υ : G ⟶ M}

/- A germ of `N` whose value in `M` is a unit comes from the inverse image of the units. -/
private theorem exists_fst_eq (g : N ⟶ M) (h : UnitPart α ι υ)
    (Φ : GrothendieckTopology.Point.{0} J) (n : stalk Φ N) (hn : IsUnit (stalkMap Φ g n)) :
    ∃ k, stalkMap Φ (pullback.fst (g ≫ α) ι) k = n := by
  obtain ⟨X, x, n, rfl⟩ := exists_germ_eq Φ n
  rw [stalkMap_germ] at hn
  obtain ⟨Y, a, y, rfl, hu⟩ := exists_isUnit_map Φ M x _ hn
  obtain ⟨t, ht⟩ := h.exists_eq _ _ (hu.map (α.hom.app _).hom)
  have hp := ((IsPullback.of_hasPullback (g ≫ α) ι).map (sheafToPresheaf J CommMonCat.{1})).app
    (op Y)
  have hp' := hp.map (forget CommMonCat.{1})
  obtain ⟨k, hk, -⟩ := Types.exists_of_isPullback hp' (N.obj.map a.op n) t (by
    refine Eq.trans ?_ ht.symm
    exact congrArg (α.hom.app _) (NatTrans.naturality_apply g.hom a.op n))
  refine ⟨germ Φ _ y k, ?_⟩
  rw [stalkMap_germ, ← germ_map]
  exact congrArg _ hk

/- If `M` is the logification of `N`, then `N ⟶ M` is a chart map at every point. -/
theorem isChartMap_of_isPushout (g : N ⟶ M) {p : N ⟶ O} (h : UnitPart α ι υ)
    (hp : IsPushout (pullback.fst p ι) (pullback.snd p ι) g υ)
    (Φ : GrothendieckTopology.Point.{0} J) : IsChartMap (stalkMap Φ g).hom := by
  obtain ⟨h₁, h₂⟩ := pushout_presentation (hp.map Φ.sheafFiber) (h.isUnit_stalk Φ)
  refine ⟨fun m ↦ ?_, fun n₁ n₂ u e ↦ ?_⟩
  · obtain ⟨n, t, hm⟩ := h₁ m
    exact ⟨n, ((h.isUnit_stalk Φ t).map (stalkMap Φ υ).hom).unit, hm⟩
  · obtain ⟨t, ht⟩ := h.exists_eq_stalk Φ u u.isUnit
    have hw (k) : stalkMap Φ g (stalkMap Φ (pullback.fst p ι) k) =
        stalkMap Φ υ (stalkMap Φ (pullback.snd p ι) k) :=
      ConcreteCategory.congr_hom (hp.map Φ.sheafFiber).w k
    obtain ⟨k, l, hkl, hkl'⟩ := h₂ n₁ n₂ 1 t (by
      rw [map_one, mul_one]
      exact e.trans (congrArg (stalkMap Φ g n₂ * ·) ht.symm))
    refine ⟨stalkMap Φ (pullback.fst p ι) k, stalkMap Φ (pullback.fst p ι) l,
      ?_, ?_, hkl⟩
    · change IsUnit (stalkMap Φ g _)
      rw [hw]
      exact (h.isUnit_stalk Φ _).map (stalkMap Φ υ).hom
    · change stalkMap Φ g _ = stalkMap Φ g _ * _
      rw [hw, hw, ← ht, ← map_mul, mul_comm _ t]
      rw [one_mul] at hkl'
      exact congrArg _ hkl'

/- If `N ⟶ M` is a chart map at enough points, then `M` is the logification of `N`. -/
theorem isPushout_of_isChartMap {P : GrothendieckTopology.Point.{0} J → Prop}
    (hP : DetectsCovers P) (g : N ⟶ M) {p : N ⟶ O} (hgp : g ≫ α = p) (h : UnitPart α ι υ)
    (hg : ∀ Φ, P Φ → IsChartMap (stalkMap Φ g).hom) :
    IsPushout (pullback.fst p ι) (pullback.snd p ι) g υ := by
  subst hgp
  have hw : pullback.fst (g ≫ α) ι ≫ g = pullback.snd (g ≫ α) ι ≫ υ := by
    ext U k
    exact h.eq_of_eq _ _ _ (ConcreteCategory.congr_hom
      (congrArg (fun q ↦ q.hom.app U) (pullback.condition (f := g ≫ α) (g := ι))) k)
  let c := pushout.desc g υ hw
  have hcl : pushout.inl _ _ ≫ c = g := pushout.inl_desc ..
  have hcr : pushout.inr _ _ ≫ c = υ := pushout.inr_desc ..
  have : IsIso c := by
    apply isIso_of_bijective_fiber hP
    intro Φ hΦ
    have hE := (IsPushout.of_hasPushout (pullback.fst (g ≫ α) ι)
      (pullback.snd (g ≫ α) ι)).map Φ.sheafFiber
    obtain ⟨h₁, -⟩ := pushout_presentation hE (h.isUnit_stalk Φ)
    let i := stalkMap Φ (pushout.inl (pullback.fst (g ≫ α) ι) (pullback.snd (g ≫ α) ι))
    let j := stalkMap Φ (pushout.inr (pullback.fst (g ≫ α) ι) (pullback.snd (g ≫ α) ι))
    let a := stalkMap Φ (pullback.fst (g ≫ α) ι)
    let b := stalkMap Φ (pullback.snd (g ≫ α) ι)
    have hi (n) : stalkMap Φ c (i n) = stalkMap Φ g n := by
      rw [← CommMonCat.comp_apply, ← Functor.map_comp, hcl]
    have hj (t) : stalkMap Φ c (j t) = stalkMap Φ υ t := by
      rw [← CommMonCat.comp_apply, ← Functor.map_comp, hcr]
    have hij (k) : i (a k) = j (b k) := ConcreteCategory.congr_hom hE.w k
    have hgυ (k) : stalkMap Φ g (a k) = stalkMap Φ υ (b k) := by
      rw [← CommMonCat.comp_apply, ← CommMonCat.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp, hw]
    refine ⟨fun e₁ e₂ he ↦ ?_, fun m ↦ ?_⟩
    · obtain ⟨n₁, t₁, rfl⟩ := h₁ e₁
      obtain ⟨n₂, t₂, rfl⟩ := h₁ e₂
      change stalkMap Φ c (i n₁ * j t₁) = stalkMap Φ c (i n₂ * j t₂) at he
      change i n₁ * j t₁ = i n₂ * j t₂
      rw [map_mul, map_mul, hi, hi, hj, hj] at he
      obtain ⟨u₁, hu₁⟩ := (h.isUnit_stalk Φ t₁).map (stalkMap Φ υ).hom
      obtain ⟨u₂, hu₂⟩ := (h.isUnit_stalk Φ t₂).map (stalkMap Φ υ).hom
      change (u₁ : stalk Φ M) = stalkMap Φ υ t₁ at hu₁
      change (u₂ : stalk Φ M) = stalkMap Φ υ t₂ at hu₂
      rw [← hu₁, ← hu₂] at he
      obtain ⟨k, l, hk, hl, hkl⟩ := (hg Φ hΦ).inj n₁ n₂ (u₂ * u₁⁻¹) (by
        rw [Units.val_mul, ← mul_assoc]
        change stalkMap Φ g n₁ = stalkMap Φ g n₂ * u₂ * (u₁⁻¹ : (stalk Φ M)ˣ)
        rw [← he, Units.mul_inv_cancel_right])
      have hl' : IsUnit (stalkMap Φ g l) := by
        change stalkMap Φ g l = _ at hl
        rw [hl]
        exact hk.mul (Units.isUnit _)
      obtain ⟨k, rfl⟩ := exists_fst_eq g h Φ k hk
      obtain ⟨l, rfl⟩ := exists_fst_eq g h Φ l hl'
      have ht : b l * t₁ = t₂ * b k := by
        apply h.injective_stalk Φ
        rw [map_mul, map_mul, ← hgυ, ← hgυ, ← hu₁, ← hu₂]
        change stalkMap Φ g (a l) = stalkMap Φ g (a k) * _ at hl
        rw [hl, Units.val_mul, ← mul_assoc, Units.inv_mul_cancel_right, mul_comm]
      refine ((h.isUnit_stalk Φ (b k)).map j.hom).mul_right_cancel ?_
      change i n₁ * j t₁ * j (b k) = i n₂ * j t₂ * j (b k)
      calc i n₁ * j t₁ * j (b k) = i (n₁ * a k) * j t₁ := by
            rw [map_mul, hij, mul_right_comm]
        _ = i n₂ * j (b l * t₁) := by
            change n₁ * a k = n₂ * a l at hkl
            rw [hkl, map_mul, map_mul, hij, mul_assoc]
        _ = _ := by rw [ht, map_mul, mul_assoc]
    · obtain ⟨n, u, rfl⟩ := (hg Φ hΦ).surj m
      obtain ⟨t, ht⟩ := h.exists_eq_stalk Φ u u.isUnit
      refine ⟨i n * j t, ?_⟩
      rw [map_mul, hi, hj, ht]
  exact IsPushout.of_iso_pushout ⟨hw⟩ (asIso c).symm (by simp [← hcl]) (by simp [← hcr])

end Logification

end Sites

end MathlibExt.AlgebraicGeometry.NativeKummerFlatModelsBaseChange.Internal
