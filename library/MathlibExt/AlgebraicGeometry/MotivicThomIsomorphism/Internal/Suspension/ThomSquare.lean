/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Suspension.OpenSquares

/-!
# Covering squares of Thom spaces

Restrictions of a bundle to two opens, their intersection and their union give a covering square
of Thom spaces.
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

variable {k : Type} [Field k] {d : ℕ}

section Pairs
variable {X Y : SmoothScheme k} {M : X.scheme.left.Modules} {L : Y.scheme.left.Modules}
  {G : BundleGeometry X M d} {H : BundleGeometry Y L d} {j : X ⟶ Y}

lemma on_thom (r : PairOver G H j) (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ)
    (v : U.unop ⟶ G.smoothTotal) :
    on r.map n U (fiberPoint n U G.complementInclusion v) =
      fiberPoint n U H.complementInclusion (v ≫ r.total) :=
  congrArg (fun f => (f.app U).app n (representedSection G.smoothTotal n U v)) r.after_quotient

/- A point of the smaller bundle that leaves the zero section after inclusion left it before. -/
lemma reflects (r : PairOver G H j) (hr : OpenPair r) {S : SmoothScheme k}
    (v : S ⟶ G.smoothTotal) (h : ∃ w : S ⟶ H.complement, w ≫ H.complementInclusion = v ≫ r.total) :
    ∃ w : S ⟶ G.complement, w ≫ G.complementInclusion = v := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := factor_open w r.openMap hr.openOpen (by
    rw [hr.openRange]
    rintro _ ⟨y, rfl⟩
    have e : w ≫ H.complementInclusion ≫ H.projection = v ≫ G.projection ≫ j := by
      rw [← Category.assoc, hw, Category.assoc, r.over]
    exact ⟨G.projection.left (v.left y), (congrArg (fun f : S ⟶ Y => f.left y) e).symm⟩)
  refine ⟨w', open_mono r.total hr.totalOpen ?_⟩
  rw [Category.assoc, r.square, ← Category.assoc, hw', hw]

/- Thom spaces of restrictions inject. -/
private lemma thom_injective (r : PairOver G H j) (hr : OpenPair r) (n : SimplexCategoryᵒᵖ)
    (U : (SmoothScheme k)ᵒᵖ) : Function.Injective (on r.map n U) := by
  have hp : on r.map n U (pt n U G.thom) = pt n U H.thom := at_base r.map n U PUnit.unit
  have key (z z' : vals n U G.thom) (hz : z ≠ pt n U G.thom) (e : on r.map n U z
      = on r.map n U z') :
      z = z' := by
    obtain ⟨v, hv, rfl⟩ := fiber_nonbase n U G.complementInclusion hz
    have hi := fiber_inj n U H.complementInclusion (v ≫ r.total)
      (fun h => hv (reflects r hr v h))
    rw [on_thom] at e
    by_cases hz' : z' = pt n U G.thom
    · rw [hz', hp] at e
      exact (hi.2 e).elim
    · obtain ⟨v', _, rfl⟩ := fiber_nonbase n U G.complementInclusion hz'
      rw [on_thom] at e
      rw [open_mono r.total hr.totalOpen (hi.1 _ e)]
  intro z z' e
  by_cases hz : z = pt n U G.thom
  · by_cases hz' : z' = pt n U G.thom
    · exact hz.trans hz'.symm
    · exact (key z' z hz' e.symm).symm
  · exact key z z' hz e

/- The map of Thom spaces depends only on the map of total spaces. -/
private lemma pair_map_eq {j' : X ⟶ Y} (r : PairOver G H j) (r' : PairOver G H j')
    (h : r.total = r'.total) : r.map = r'.map := by
  apply PairOver.ext_on_total
  rw [r.after_quotient, r'.after_quotient, h]

end Pairs

private lemma fiberPoint_restrict {C E : SmoothScheme k} (i : C ⟶ E) (n : SimplexCategoryᵒᵖ)
    {U V : SmoothScheme k} (f : V ⟶ U) (v : U ⟶ E) :
    ((cofiber (representedMap i)).right.map f.op).app n (fiberPoint n (op U) i v) =
      fiberPoint n (op V) i (f ≫ v) :=
  (ConcreteCategory.congr_hom ((restrictAt n f.op).naturality
    (cofiberQuotient (representedMap i)).right) (representedSection E n (op U) v))

section Square
variable {X₀ X₁ X₂ X₃ : SmoothScheme k} {M₀ : X₀.scheme.left.Modules}
  {M₁ : X₁.scheme.left.Modules} {M₂ : X₂.scheme.left.Modules} {M₃ : X₃.scheme.left.Modules}
  {G₀ : BundleGeometry X₀ M₀ d} {G₁ : BundleGeometry X₁ M₁ d} {G₂ : BundleGeometry X₂ M₂ d}
  {G₃ : BundleGeometry X₃ M₃ d} {i₁ : X₀ ⟶ X₁} {i₂ : X₀ ⟶ X₂} {j₁ : X₁ ⟶ X₃} {j₂ : X₂ ⟶ X₃}
  {r₁ : PairOver G₀ G₁ i₁} {r₂ : PairOver G₀ G₂ i₂} {s₁ : PairOver G₁ G₃ j₁}
  {s₂ : PairOver G₂ G₃ j₂}

/- The square of Thom spaces. -/
theorem PointSquare.thom (h : PointSquare r₁.total r₂.total s₁.total s₂.total)
    (hr₁ : OpenPair r₁) (hr₂ : OpenPair r₂) (hs₁ : OpenPair s₁) (hs₂ : OpenPair s₂) :
    IntersectionSquare r₁.map r₂.map s₁.map s₂.map where
  comm := by
    rw [← PairOver.map_comp, ← PairOver.map_comp]
    exact pair_map_eq _ _ h.comm
  inj₁ n U := thom_injective r₁ hr₁ n U
  inj₂ n U := thom_injective r₂ hr₂ n U
  inl n U := thom_injective s₁ hs₁ n U
  inr n U := thom_injective s₂ hs₂ n U
  pull n U z z' e := by
    have e : on s₁.map n U z = on s₂.map n U z' := e
    by_cases hz : z = pt n U G₁.thom
    · refine ⟨pt n U G₀.thom, (on_pt _ n U).trans hz.symm, (on_pt _ n U).trans ?_⟩
      rw [hz, on_pt] at e
      exact thom_injective s₂ hs₂ n U ((on_pt _ n U).trans e)
    have hz' : z' ≠ pt n U G₂.thom := by
      intro hz'
      rw [hz', on_pt] at e
      exact hz (thom_injective s₁ hs₁ n U (e.trans (on_pt _ n U).symm))
    obtain ⟨v, hv, rfl⟩ := fiber_nonbase n U G₁.complementInclusion hz
    obtain ⟨v', _, rfl⟩ := fiber_nonbase n U G₂.complementInclusion hz'
    rw [on_thom, on_thom] at e
    obtain ⟨w, rfl, rfl⟩ := h.pull v v' ((fiber_inj n U G₃.complementInclusion (v ≫ s₁.total)
      (fun h => hv (reflects s₁ hs₁ v h))).1 _ e)
    exact ⟨fiberPoint n U G₀.complementInclusion w, on_thom r₁ n U w, on_thom r₂ n U w⟩

/- The two Thom spaces cover locally. -/
theorem PointSquare.thom_cover (h : PointSquare r₁.total r₂.total s₁.total s₂.total) :
    LocallyCovered s₁.map s₂.map := by
  intro n U z
  by_cases hz : z = pt n (op U) G₃.thom
  · refine ⟨⊤, GrothendieckTopology.top_mem _ U, fun V f _ => .inl ⟨pt n (op V) G₁.thom, ?_⟩⟩
    refine (at_base s₁.map n (op V) PUnit.unit).trans ?_
    rw [hz]
    exact (ConcreteCategory.congr_hom ((restrictAt n f.op).naturality G₃.thom.hom)
      PUnit.unit).symm
  · obtain ⟨v, _, rfl⟩ := fiber_nonbase n (op U) G₃.complementInclusion hz
    obtain ⟨s, hs, hc⟩ := h.cover v
    refine ⟨s, hs, fun V f hf => ?_⟩
    have hr := fiberPoint_restrict G₃.complementInclusion n f v
    rcases hc f hf with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact .inl ⟨fiberPoint n (op V) G₁.complementInclusion x,
        (on_thom s₁ n (op V) x).trans ((congrArg _ hx).trans hr.symm)⟩
    · exact .inr ⟨fiberPoint n (op V) G₂.complementInclusion x,
        (on_thom s₂ n (op V) x).trans ((congrArg _ hx).trans hr.symm)⟩

end Square

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
