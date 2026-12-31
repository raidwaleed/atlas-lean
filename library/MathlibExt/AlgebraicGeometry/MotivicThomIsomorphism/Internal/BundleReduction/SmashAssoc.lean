/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.SmashWithFrame

/-!
# Maps out of smash products, and their re-association

A map out of the smash product of pointed sets is a map of pairs that respects the base points
(`descend_pairs`), and a natural family of maps on simplices that respects the base points too is a
map of pointed spaces (`naturalMap`). So `[x, [y, z]] ↦ [[x, y], z]` gives a map
`R ∧ (S ∧ T) ⟶ (R ∧ S) ∧ T` (`reassociate`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.CartesianMonoidalCategory (isTerminalTensorUnit)
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels PointedMotivicModels PointedMotivicQuotients
open MotivicBundleModels MotivicCohomologyProducts GeneralMotivicBundleThom

variable {k : Type} [Field k]
  {n m : SimplexCategoryᵒᵖ} {U V : (SmoothScheme k)ᵒᵖ}
  {R S T : PointedSpaces (k := k)}

theorem smash_surj (z : vals n U (smash R S)) : ∃ x y, smashSection R S n U x y = z := by
  rcases smash_cases n U R S z with h | rfl
  · exact h
  · exact ⟨_, pt n U S, smash_left_pt n U R S _⟩

theorem smash_right_pt (x : vals n U R) :
    smashSection R S n U x (pt n U S) = pt n U (smash R S) := smash_base R S n U x

theorem descend_pairs (f : vals n U R → vals n U S → vals n U T)
    (hl : ∀ y, f (pt n U R) y = pt n U T) (hr : ∀ x, f x (pt n U S) = pt n U T) :
    ∃ g : vals n U (smash R S) → vals n U T,
      g (pt n U (smash R S)) = pt n U T ∧ ∀ x y, g (smashSection R S n U x y) = f x y := by
  classical
  choose a b ha hb hab using fun (z : vals n U (smash R S)) (hz : z ≠ pt n U (smash R S)) =>
    smash_nonbase n U hz
  refine ⟨fun z => if h : z = pt n U (smash R S) then pt n U T else f (a z h) (b z h),
    by simp, ?_⟩
  intro x y
  by_cases hx : x = pt n U R
  · subst x; simp [smash_left_pt, hl]
  by_cases hy : y = pt n U S
  · subst y; simp [smash_right_pt, hr]
  have hi := smash_inj n U R S x y hx hy
  dsimp only
  rw [dite_eq_right hi.2]
  obtain ⟨e, e'⟩ := hi.1 _ _ (hab _ hi.2).symm
  exact congrArg₂ f e.symm e'.symm

theorem smash_eval (e : evalAt n U ⟶ evalAt m V) (x : vals n U R) (y : vals n U S) :
    e.app (smash R S).right (smashSection R S n U x y) =
      smashSection R S m V (e.app R.right x) (e.app S.right y) := by
  have he := ConcreteCategory.congr_hom (e.naturality (smashQuotient R S))
    (productSimplex R S n U x y)
  obtain ⟨a, b, hab⟩ := productSimplex_surjective R S m V
    (e.app (prod R.right S.right) (productSimplex R S n U x y))
  have h₁ := (prod_fst m V R S a b).symm
  have h₂ := (prod_snd m V R S a b).symm
  rw [hab] at h₁ h₂
  have ea := h₁.trans (ConcreteCategory.congr_hom (e.naturality prod.fst).symm
    (productSimplex R S n U x y))
  have eb := h₂.trans (ConcreteCategory.congr_hom (e.naturality prod.snd).symm
    (productSimplex R S n U x y))
  change a = e.app R.right (((prod.fst (X := R.right) (Y := S.right)).app U).app n
    (productSimplex R S n U x y)) at ea
  change b = e.app S.right (((prod.snd (X := R.right) (Y := S.right)).app U).app n
    (productSimplex R S n U x y)) at eb
  rw [prod_fst] at ea
  rw [prod_snd] at eb
  rw [← ea, ← eb]
  unfold smashSection
  rw [hab]
  exact he

def naturalMap (f : ∀ (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ), vals n U R → vals n U S)
    (h : ∀ {n m U V} (e : evalAt n U ⟶ evalAt m V) (x : vals n U R),
      f m V (e.app R.right x) = e.app S.right (f n U x))
    (hpt : ∀ n U, f n U (pt n U R) = pt n U S) : R ⟶ S :=
  Under.homMk (show R.right ⟶ S.right from {
    app U := {
      app n := ↾(f n U)
      naturality n m g := by
        ext x
        let e : evalAt n U ⟶ evalAt m U := {
          app Z := (Z.obj U).map g
          naturality A B a := ((a.app U).naturality g).symm }
        exact h e x }
    naturality U V g := by
      apply NatTrans.ext
      funext n
      ext x
      let e : evalAt n U ⟶ evalAt n V := {
        app Z := (Z.map g).app n
        naturality A B a := NatTrans.congr_app (a.naturality g).symm n }
      exact h e x }) (by
        apply NatTrans.ext
        funext U
        apply NatTrans.ext
        funext n
        ext t
        exact hpt n U)

section
variable (R S T : PointedSpaces (k := k))

abbrev assocTarget := smash (smash R S) T

theorem assoc_exists (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ) :
    ∃ f : vals n U (smash R (smash S T)) → vals n U (assocTarget R S T),
      f (pt n U (smash R (smash S T))) = pt n U (assocTarget R S T) ∧ ∀ x y z,
      f (smashSection R (smash S T) n U x (smashSection S T n U y z)) =
      smashSection (smash R S) T n U (smashSection R S n U x y) z := by
  choose g hg he using fun x : vals n U R =>
    descend_pairs (R := S) (S := T) (T := assocTarget R S T)
      (fun y z => smashSection (smash R S) T n U (smashSection R S n U x y) z)
      (fun z => by rw [smash_right_pt, smash_left_pt]) (fun _ => smash_right_pt _)
  have hl : ∀ y, g (pt n U R) y = pt n U (assocTarget R S T) := by
    intro y
    obtain ⟨b, c, rfl⟩ := smash_surj y
    rw [he, smash_left_pt, smash_left_pt]
  obtain ⟨f, hp, hf⟩ := descend_pairs g hl hg
  exact ⟨f, hp, fun x y z => (hf _ _).trans (he x y z)⟩

def reassociate : smash R (smash S T) ⟶ assocTarget R S T :=
  naturalMap (fun n U => (assoc_exists R S T n U).choose) (by
    intro n m U V e x
    obtain ⟨a, b, rfl⟩ := smash_surj x
    obtain ⟨y, z, rfl⟩ := smash_surj b
    rw [smash_eval, smash_eval, (assoc_exists R S T m V).choose_spec.2,
      (assoc_exists R S T n U).choose_spec.2, smash_eval, smash_eval])
    (fun n U => (assoc_exists R S T n U).choose_spec.1)
end

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
