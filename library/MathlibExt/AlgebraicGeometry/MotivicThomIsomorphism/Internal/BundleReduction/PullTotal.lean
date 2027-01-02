/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.PullGeometry

/-!
# Base change of the total space of a bundle

If `V` is a total space of a sheaf of modules `M` on `X` and `j : Y ⟶ X` a map of schemes, the fibre
product of `V` and `Y` is a total space of `j^* M` (`baseChange`), and its zero section lies over
the one of `V` (`baseChange_zero`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Restriction
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry GeneralModuleTotalSpaces Coordinates

variable {X Y T : Scheme.{0}} {M : X.Modules} (V : TotalSpace X M) (j : Y ⟶ X)

local notation "p₁" => pullback.fst V.projection j
local notation "p₂" => pullback.snd V.projection j

def restrictSection : Γ((Scheme.Modules.pullback p₂).obj ((Scheme.Modules.pullback j).obj M), ⊤) :=
  (cmp M p₂ j (p₁ ≫ V.projection) pullback.condition.symm).inv.app ⊤
    (pulledSection M V.projection V.universalSection (p₁ ≫ V.projection) p₁ rfl)

theorem restrictSection_eval (f : T ⟶ Y) (v : T ⟶ pullback V.projection j)
    (h : v ≫ p₂ = f) :
    (cmp M f j (f ≫ j) rfl).hom.app ⊤ (pulledSection ((Scheme.Modules.pullback j).obj M)
      p₂ (restrictSection V j) f v h) =
    pulledSection M V.projection V.universalSection (f ≫ j) (v ≫ p₁)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, h]) := by
  let e := cmp M p₂ j (p₁ ≫ V.projection) pullback.condition.symm
  have hs : e.hom.app ⊤ (restrictSection V j) =
      pulledSection M V.projection V.universalSection (p₁ ≫ V.projection) p₁ rfl :=
    congrArg (fun a => Scheme.Modules.Hom.app a ⊤
      (pulledSection M V.projection V.universalSection (p₁ ≫ V.projection) p₁ rfl)) e.inv_hom_id
  have ec : v ≫ p₁ ≫ V.projection = f ≫ j := by
    rw [pullback.condition, ← Category.assoc, h]
  rw [pulled_twice M v p₂ j f (p₁ ≫ V.projection) (f ≫ j) h pullback.condition.symm ec rfl,
    hs, pulled_trans]

theorem restrictSection_iff (f : T ⟶ Y) (v : T ⟶ pullback V.projection j)
    (h : v ≫ p₂ = f)
    (s : Γ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback j).obj M), ⊤)) :
    pulledSection ((Scheme.Modules.pullback j).obj M) p₂ (restrictSection V j) f v h = s ↔
    v ≫ p₁ = V.lift (f ≫ j) ((cmp M f j (f ≫ j) rfl).hom.app ⊤ s) := by
  let e := cmp M f j (f ≫ j) rfl
  have hi : Function.Injective (e.hom.app ⊤) := by
    have he (x) : e.inv.app ⊤ (e.hom.app ⊤ x) = x :=
      congrArg (fun a => Scheme.Modules.Hom.app a ⊤ x) e.hom_inv_id
    exact Function.LeftInverse.injective he
  rw [← hi.eq_iff, restrictSection_eval]
  constructor
  · exact fun hx => V.lift_unique _ _ _ _ hx
  · intro hv
    have hc : (v ≫ p₁) ≫ V.projection = f ≫ j := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, h]
    suffices ∀ w : T ⟶ V.total, w = V.lift (f ≫ j) (e.hom.app ⊤ s) →
        ∀ h : w ≫ V.projection = f ≫ j,
          pulledSection M V.projection V.universalSection (f ≫ j) w h = e.hom.app ⊤ s from
      this _ hv hc
    rintro _ rfl _
    exact V.lift_section _ _

/- The pullback of the chosen total scheme represents the pulled-back sheaf of sections. -/
def baseChange : TotalSpace Y ((Scheme.Modules.pullback j).obj M) where
  total := pullback V.projection j
  projection := p₂
  universalSection := restrictSection V j
  universal T f s := by
    let b := V.lift (f ≫ j) ((cmp M f j (f ≫ j) rfl).hom.app ⊤ s)
    have hb : b ≫ V.projection = f ≫ j := V.lift_over _ _
    refine ⟨pullback.lift b f hb, ⟨pullback.lift_snd _ _ _, ?_⟩, ?_⟩
    · apply (restrictSection_iff V j _ _ _ _).2
      exact pullback.lift_fst _ _ _
    · rintro v ⟨hv, he⟩
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        exact (restrictSection_iff V j _ _ hv _).1 he
      · rw [pullback.lift_snd, hv]

theorem baseChange_zero : (baseChange V j).zero ≫ p₁ = j ≫ V.zero := by
  have hu : (baseChange V j).zero ≫ p₂ = 𝟙 _ := (baseChange V j).zero_projection
  have hs := (restrictSection_iff V j (𝟙 Y) (baseChange V j).zero hu 0).1
    ((baseChange V j).lift_section _ _)
  rw [hs, map_zero]
  symm
  have hj : (j ≫ V.zero) ≫ V.projection = 𝟙 Y ≫ j := by simp
  apply V.lift_unique _ _ _ hj
  have h0 : pulledSection M V.projection V.universalSection (𝟙 _) V.zero V.zero_projection = 0 :=
    V.lift_section _ _
  have hc : j ≫ 𝟙 X = 𝟙 Y ≫ j := by simp
  rw [← pulled_trans M j V.zero V.projection _ _ V.zero_projection hc, h0, pulled_cmp]
  unfold lp
  erw [map_zero, map_zero]

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Restriction
