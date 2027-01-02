/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.LevelwiseCover
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.SmashAssoc
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.SmashWithFrame

/-!
# Smashing a covering square with a fixed space

Smash products of squares of injections with intersection are again such squares, and smashing
with a fixed pointed space, on either side, keeps a local covering.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels NisnevichTransferModels
open PointedMotivicModels PointedMotivicQuotients GeneralMotivicBundleThom
open MotivicCohomologyProducts

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]

/- A pointed map on simplices. -/
abbrev on {X Y : PointedSpaces (k := k)} (a : X ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (U : (SmoothScheme k)ᵒᵖ) (x : vals n U X) : vals n U Y :=
  (a.right.app U).app n x

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
lemma on_pt {X Y : PointedSpaces (k := k)} (a : X ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (U : (SmoothScheme k)ᵒᵖ) : on a n U (pt n U X) = pt n U Y := Cylinder.basePt_map n U a

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
private lemma on_ne_pt {X Y : PointedSpaces (k := k)} (a : X ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (U : (SmoothScheme k)ᵒᵖ) (ha : Function.Injective (on a n U)) {x : vals n U X}
    (hx : x ≠ pt n U X) : on a n U x ≠ pt n U Y :=
  fun h => hx (ha (h.trans (on_pt a n U).symm))

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
/- A smash of injective pointed maps is injective. -/
theorem smash_injective {X X' Y Y' : PointedSpaces (k := k)} (a : X ⟶ X') (c : Y ⟶ Y')
    (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ) (ha : Function.Injective (on a n U))
    (hc : Function.Injective (on c n U)) : Function.Injective (on (smashMap a c) n U) := by
  have key (z z' : vals n U (smash X Y)) (hz : z ≠ pt n U (smash X Y))
      (e : on (smashMap a c) n U z = on (smashMap a c) n U z') : z = z' := by
    obtain ⟨x, y, hx, hy, rfl⟩ := smash_nonbase n U hz
    have e₁ : on (smashMap a c) n U (smashSection X Y n U x y) =
        smashSection X' Y' n U (on a n U x) (on c n U y) := smashSection_map a c n U x y
    have hi := smash_inj n U X' Y' (on a n U x) (on c n U y) (on_ne_pt a n U ha hx)
      (on_ne_pt c n U hc hy)
    by_cases hz' : z' = pt n U (smash X Y)
    · rw [hz', on_pt, e₁] at e
      exact (hi.2 e).elim
    · obtain ⟨x', y', _, _, rfl⟩ := smash_nonbase n U hz'
      have e₂ : on (smashMap a c) n U (smashSection X Y n U x' y') =
          smashSection X' Y' n U (on a n U x') (on c n U y') := smashSection_map a c n U x' y'
      obtain ⟨h₁, h₂⟩ := hi.1 _ _ (e₁.symm.trans (e.trans e₂))
      rw [ha h₁, hc h₂]
  intro z z' e
  by_cases hz : z = pt n U (smash X Y)
  · by_cases hz' : z' = pt n U (smash X Y)
    · exact hz.trans hz'.symm
    · exact (key z' z hz' e.symm).symm
  · exact key z z' hz e

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
lemma smashMap_comp' {X X' X'' Y Y' Y'' : PointedSpaces (k := k)} (a : X ⟶ X') (a' : X' ⟶ X'')
    (c : Y ⟶ Y') (c' : Y' ⟶ Y'') : smashMap a c ≫ smashMap a' c' = smashMap (a ≫ a') (c ≫ c') := by
  apply smash_ext
  intro n U x y
  change on (smashMap a' c') n U (on (smashMap a c) n U (smashSection X Y n U x y)) =
    on (smashMap (a ≫ a') (c ≫ c')) n U (smashSection X Y n U x y)
  have e₁ : on (smashMap a c) n U (smashSection X Y n U x y) =
      smashSection X' Y' n U (on a n U x) (on c n U y) := smashSection_map a c n U x y
  rw [e₁]
  exact (smashSection_map a' c' n U _ _).trans (smashSection_map (a ≫ a') (c ≫ c') n U x y).symm

section Square
variable {X₀ X₁ X₂ X₃ : PointedSpaces (k := k)} {a₁ : X₀ ⟶ X₁} {a₂ : X₀ ⟶ X₂}
  {b₁ : X₁ ⟶ X₃} {b₂ : X₂ ⟶ X₃} {Y₀ Y₁ Y₂ Y₃ : PointedSpaces (k := k)} {c₁ : Y₀ ⟶ Y₁}
  {c₂ : Y₀ ⟶ Y₂} {d₁ : Y₁ ⟶ Y₃} {d₂ : Y₂ ⟶ Y₃}

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
/- The smash of two squares of injections with intersection. -/
theorem IntersectionSquare.smashSquare (h : IntersectionSquare a₁ a₂ b₁ b₂)
    (h' : IntersectionSquare c₁ c₂ d₁ d₂) :
    IntersectionSquare (smashMap a₁ c₁) (smashMap a₂ c₂) (smashMap b₁ d₁) (smashMap b₂ d₂) where
  comm := by rw [smashMap_comp', smashMap_comp', h.comm, h'.comm]
  inj₁ n U := smash_injective a₁ c₁ n U (h.inj₁ n U) (h'.inj₁ n U)
  inj₂ n U := smash_injective a₂ c₂ n U (h.inj₂ n U) (h'.inj₂ n U)
  inl n U := smash_injective b₁ d₁ n U (h.inl n U) (h'.inl n U)
  inr n U := smash_injective b₂ d₂ n U (h.inr n U) (h'.inr n U)
  pull n U z z' e := by
    have i₁ := smash_injective b₁ d₁ n U (h.inl n U) (h'.inl n U)
    have i₂ := smash_injective b₂ d₂ n U (h.inr n U) (h'.inr n U)
    have e : on (smashMap b₁ d₁) n U z = on (smashMap b₂ d₂) n U z' := e
    by_cases hz : z = pt n U (smash X₁ Y₁)
    · refine ⟨pt n U (smash X₀ Y₀), (on_pt _ n U).trans hz.symm, (on_pt _ n U).trans ?_⟩
      rw [hz, on_pt] at e
      exact i₂ ((on_pt _ n U).trans e)
    have hz' : z' ≠ pt n U (smash X₂ Y₂) := by
      intro hz'
      rw [hz', on_pt] at e
      exact hz (i₁ (e.trans (on_pt _ n U).symm))
    obtain ⟨x, y, hx, hy, rfl⟩ := smash_nonbase n U hz
    obtain ⟨x', y', _, _, rfl⟩ := smash_nonbase n U hz'
    have e₁ : on (smashMap b₁ d₁) n U (smashSection X₁ Y₁ n U x y) =
        smashSection X₃ Y₃ n U (on b₁ n U x) (on d₁ n U y) := smashSection_map b₁ d₁ n U x y
    have e₂ : on (smashMap b₂ d₂) n U (smashSection X₂ Y₂ n U x' y') =
        smashSection X₃ Y₃ n U (on b₂ n U x') (on d₂ n U y') := smashSection_map b₂ d₂ n U x' y'
    obtain ⟨p₁, p₂⟩ := (smash_inj n U X₃ Y₃ (on b₁ n U x) (on d₁ n U y)
      (on_ne_pt b₁ n U (h.inl n U) hx) (on_ne_pt d₁ n U (h'.inl n U) hy)).1 _ _
        (e₁.symm.trans (e.trans e₂))
    obtain ⟨w, rfl, rfl⟩ := h.pull n U x x' p₁
    obtain ⟨w', rfl, rfl⟩ := h'.pull n U y y' p₂
    exact ⟨smashSection X₀ Y₀ n U w w', smashSection_map a₁ c₁ n U w w',
      smashSection_map a₂ c₂ n U w w'⟩

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
/- The constant square. -/
theorem IntersectionSquare.const (W : PointedSpaces (k := k)) :
    IntersectionSquare (𝟙 W) (𝟙 W) (𝟙 W) (𝟙 W) where
  comm := rfl
  inj₁ _ _ := Function.injective_id
  inj₂ _ _ := Function.injective_id
  inl _ _ := Function.injective_id
  inr _ _ := Function.injective_id
  pull _ _ x _ e := ⟨x, rfl, e⟩

/- Restriction of simplices along a map of schemes, as a map of evaluations. -/
def restrictAt (n : SimplexCategoryᵒᵖ) {U V : (SmoothScheme k)ᵒᵖ} (g : U ⟶ V) :
    evalAt n U ⟶ evalAt (k := k) n V where
  app Z := (Z.map g).app n
  naturality _ _ a := NatTrans.congr_app (a.naturality g).symm n

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
/- Smashing on the left with a fixed space keeps a local covering. -/
theorem LocallyCovered.smash_left (h : LocallyCovered b₁ b₂) (W : PointedSpaces (k := k)) :
    LocallyCovered (smashMap (𝟙 W) b₁) (smashMap (𝟙 W) b₂) := by
  intro n U z
  rcases smash_cases n (op U) W X₃ z with ⟨w, x, rfl⟩ | rfl
  · obtain ⟨S, hS, hs⟩ := h n U x
    refine ⟨S, hS, fun V f hf => ?_⟩
    have hr : (((smash W X₃).right).map f.op).app n (smashSection W X₃ n (op U) w x) =
        smashSection W X₃ n (op V) ((W.right.map f.op).app n w) ((X₃.right.map f.op).app n x) :=
      smash_eval (restrictAt n f.op) w x
    rcases hs f hf with ⟨y, hy⟩ | ⟨y, hy⟩
    · refine .inl ⟨smashSection W X₁ n (op V) ((W.right.map f.op).app n w) y, ?_⟩
      rw [hr, ← hy]
      exact smashSection_map (𝟙 W) b₁ n (op V) _ y
    · refine .inr ⟨smashSection W X₂ n (op V) ((W.right.map f.op).app n w) y, ?_⟩
      rw [hr, ← hy]
      exact smashSection_map (𝟙 W) b₂ n (op V) _ y
  · refine ⟨⊤, GrothendieckTopology.top_mem _ U, fun V f _ => .inl ⟨pt n (op V) (smash W X₁), ?_⟩⟩
    refine (at_base (smashMap (𝟙 W) b₁) n (op V) PUnit.unit).trans ?_
    exact (ConcreteCategory.congr_hom ((restrictAt n f.op).naturality (smash W X₃).hom)
      PUnit.unit).symm

end Square

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
