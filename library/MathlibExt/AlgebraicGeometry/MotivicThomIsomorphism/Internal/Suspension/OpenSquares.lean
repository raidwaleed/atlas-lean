/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.SmashSquare
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.Squares
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.SiteSieve

/-!
# Covering squares from two open subsets

Two opens of a smooth scheme, their intersection and their union give a covering square of
represented pointed spaces, and a covering square of Thom spaces for the restrictions of a bundle.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels
open PointedMotivicModels PointedMotivicQuotients GeneralMotivicBundleThom
open MotivicCohomologyProducts MotivicBundleModels PointedMotivicQuotientMaps

variable {k : Type} [Field k]

/- A square of smooth schemes that is, on points with values in smooth schemes, a square of
injections with intersection and a local covering. -/
structure PointSquare {A B₁ B₂ Z : SmoothScheme k} (a₁ : A ⟶ B₁) (a₂ : A ⟶ B₂) (b₁ : B₁ ⟶ Z)
    (b₂ : B₂ ⟶ Z) : Prop where
  comm : a₁ ≫ b₁ = a₂ ≫ b₂
  mono₁ : ∀ ⦃S : SmoothScheme k⦄ ⦃v v' : S ⟶ B₁⦄, v ≫ b₁ = v' ≫ b₁ → v = v'
  mono₂ : ∀ ⦃S : SmoothScheme k⦄ ⦃v v' : S ⟶ B₂⦄, v ≫ b₂ = v' ≫ b₂ → v = v'
  mono₀ : ∀ ⦃S : SmoothScheme k⦄ ⦃v v' : S ⟶ A⦄, v ≫ a₁ = v' ≫ a₁ → v = v'
  pull : ∀ ⦃S : SmoothScheme k⦄ (v : S ⟶ B₁) (v' : S ⟶ B₂), v ≫ b₁ = v' ≫ b₂ →
    ∃ w, w ≫ a₁ = v ∧ w ≫ a₂ = v'
  cover : ∀ ⦃S : SmoothScheme k⦄ (v : S ⟶ Z), ∃ s ∈ nisnevichTopology (k := k) S,
    ∀ ⦃S' : SmoothScheme k⦄ (f : S' ⟶ S), s f → (∃ x, x ≫ b₁ = f ≫ v) ∨ ∃ y, y ≫ b₂ = f ≫ v

lemma PointSquare.mono₀' {A B₁ B₂ Z : SmoothScheme k} {a₁ : A ⟶ B₁} {a₂ : A ⟶ B₂} {b₁ : B₁ ⟶ Z}
    {b₂ : B₂ ⟶ Z} (h : PointSquare a₁ a₂ b₁ b₂) ⦃S : SmoothScheme k⦄ ⦃v v' : S ⟶ A⦄
    (e : v ≫ a₂ = v' ≫ a₂) : v = v' := by
  apply h.mono₀
  apply h.mono₁
  rw [Category.assoc, Category.assoc, h.comm, ← Category.assoc, ← Category.assoc, e]

lemma open_mono {A B C : SmoothScheme k} (t : B ⟶ C) (ht : IsOpenImmersion t.left)
    {g h : A ⟶ B} (he : g ≫ t = h ≫ t) : g = h := by
  apply Over.OverMorphism.ext
  apply (cancel_mono t.left).mp
  exact congrArg (fun f : A ⟶ C => f.left) he

/- Four opens of one scheme, two of them with their intersection and their union. -/
theorem pointSquare_of_opens {T A B₁ B₂ Z : SmoothScheme k} {t₀ : A ⟶ T} {t₁ : B₁ ⟶ T}
    {t₂ : B₂ ⟶ T} {t₃ : Z ⟶ T} (h₀ : IsOpenImmersion t₀.left) (h₁ : IsOpenImmersion t₁.left)
    (h₂ : IsOpenImmersion t₂.left) (h₃ : IsOpenImmersion t₃.left)
    {a₁ : A ⟶ B₁} {a₂ : A ⟶ B₂} {b₁ : B₁ ⟶ Z} {b₂ : B₂ ⟶ Z} (ea₁ : a₁ ≫ t₁ = t₀)
    (ea₂ : a₂ ≫ t₂ = t₀) (eb₁ : b₁ ≫ t₃ = t₁) (eb₂ : b₂ ≫ t₃ = t₂)
    (inter : Set.range t₁.left ∩ Set.range t₂.left ⊆ Set.range t₀.left)
    (union : Set.range t₃.left ⊆ Set.range t₁.left ∪ Set.range t₂.left) :
    PointSquare a₁ a₂ b₁ b₂ where
  comm := by
    apply open_mono t₃ h₃
    rw [Category.assoc, Category.assoc, eb₁, eb₂, ea₁, ea₂]
  mono₁ S v v' e := by
    apply open_mono t₁ h₁
    rw [← eb₁, ← Category.assoc, ← Category.assoc, e]
  mono₂ S v v' e := by
    apply open_mono t₂ h₂
    rw [← eb₂, ← Category.assoc, ← Category.assoc, e]
  mono₀ S v v' e := by
    apply open_mono t₀ h₀
    rw [← ea₁, ← Category.assoc, ← Category.assoc, e]
  pull S v v' e := by
    have e' : v ≫ t₁ = v' ≫ t₂ := by
      rw [← eb₁, ← eb₂, ← Category.assoc, ← Category.assoc, e]
    obtain ⟨w, hw⟩ := factor_open (v ≫ t₁) t₀ h₀ (by
      rintro _ ⟨x, rfl⟩
      refine inter ⟨⟨v.left x, rfl⟩, ⟨v'.left x, ?_⟩⟩
      exact (congrArg (fun f : S ⟶ T => f.left x) e').symm)
    refine ⟨w, open_mono t₁ h₁ ?_, open_mono t₂ h₂ ?_⟩
    · rw [Category.assoc, ea₁, hw]
    · rw [Category.assoc, ea₂, hw, e']
  cover S v := by
    let U : Bool → S.scheme.left.Opens := fun b =>
      (v ≫ t₃).left ⁻¹ᵁ (bif b then t₁.left.opensRange else t₂.left.opensRange)
    refine ⟨WeightZero.openFamily (X := S) U, WeightZero.openFamily_mem (X := S) U ?_, ?_⟩
    · intro x
      rcases union ⟨v.left x, rfl⟩ with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    · rintro S' f ⟨b, hb⟩
      cases b with
      | true =>
        obtain ⟨x, hx⟩ := factor_open (f ≫ v ≫ t₃) t₁ h₁ (by
          rintro _ ⟨y, rfl⟩
          exact hb ⟨y, rfl⟩)
        exact .inl ⟨x, open_mono t₃ h₃ (by rw [Category.assoc, eb₁, hx, Category.assoc])⟩
      | false =>
        obtain ⟨x, hx⟩ := factor_open (f ≫ v ≫ t₃) t₂ h₂ (by
          rintro _ ⟨y, rfl⟩
          exact hb ⟨y, rfl⟩)
        exact .inr ⟨x, open_mono t₃ h₃ (by rw [Category.assoc, eb₂, hx, Category.assoc])⟩

section Represented
variable {A B₁ B₂ Z : SmoothScheme k} {a₁ : A ⟶ B₁} {a₂ : A ⟶ B₂} {b₁ : B₁ ⟶ Z} {b₂ : B₂ ⟶ Z}

lemma represented_injective {X Y : SmoothScheme k} (a : X ⟶ Y)
    (ha : ∀ ⦃S : SmoothScheme k⦄ ⦃v v' : S ⟶ X⦄, v ≫ a = v' ≫ a → v = v') (n : SimplexCategoryᵒᵖ)
    (U : (SmoothScheme k)ᵒᵖ) : Function.Injective (on (representedMap a) n U) := by
  intro z z' e
  change Option (ULift.{1} (U.unop ⟶ X)) at z z'
  cases z with
  | none =>
    cases z' with
    | none => rfl
    | some v' => cases e
  | some v =>
    cases z' with
    | none => cases e
    | some v' =>
      have e' : v.down ≫ a = v'.down ≫ a := congrArg ULift.down (Option.some.inj e)
      rw [show v = v' from ULift.ext (ha e')]

variable [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
/- The represented square. -/
theorem PointSquare.represented (h : PointSquare a₁ a₂ b₁ b₂) :
    IntersectionSquare (representedMap a₁) (representedMap a₂) (representedMap b₁)
      (representedMap b₂) where
  comm := by rw [← representedMap_comp, ← representedMap_comp, h.comm]
  inj₁ n U := represented_injective a₁ h.mono₀ n U
  inj₂ n U := represented_injective a₂ h.mono₀' n U
  inl n U := represented_injective b₁ h.mono₁ n U
  inr n U := represented_injective b₂ h.mono₂ n U
  pull n U z z' e := by
    change Option (ULift.{1} (U.unop ⟶ B₁)) at z
    change Option (ULift.{1} (U.unop ⟶ B₂)) at z'
    cases z with
    | none =>
      cases z' with
      | none => exact ⟨pt n U (representedPointed A), rfl, rfl⟩
      | some v' => cases e
    | some v =>
      cases z' with
      | none => cases e
      | some v' =>
        have e' : v.down ≫ b₁ = v'.down ≫ b₂ := congrArg ULift.down (Option.some.inj e)
        obtain ⟨w, h₁, h₂⟩ := h.pull _ _ e'
        exact ⟨representedSection A n U w, congrArg (fun x => some (ULift.up x)) h₁,
          congrArg (fun x => some (ULift.up x)) h₂⟩

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
theorem PointSquare.represented_cover (h : PointSquare a₁ a₂ b₁ b₂) :
    LocallyCovered (representedMap b₁) (representedMap b₂) := by
  intro n U z
  change Option (ULift.{1} (U ⟶ Z)) at z
  cases z with
  | none =>
    exact ⟨⊤, GrothendieckTopology.top_mem _ U, fun V f _ =>
      .inl ⟨pt n (op V) (representedPointed B₁), rfl⟩⟩
  | some v =>
    obtain ⟨s, hs, hc⟩ := h.cover v.down
    refine ⟨s, hs, fun V f hf => ?_⟩
    rcases hc f hf with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact .inl ⟨representedSection B₁ n (op V) x, congrArg (fun x => some (ULift.up x)) hx⟩
    · exact .inr ⟨representedSection B₂ n (op V) x, congrArg (fun x => some (ULift.up x)) hx⟩

end Represented

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
