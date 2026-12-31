/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CartesianLineCoordinates
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

/-!
# Gluing section spaces over arbitrary points of a stack

The locally directed cover by affine opens and its pullbacks govern the gluing.
On a test that itself has a representing scheme, one can glue the inverse maps
in that scheme. This suffices on affine tests and avoids a separate descent
theorem for modules.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace AlgebraicGeometry.StackVectorBundles

open CategoryTheory CategoryTheory.Limits Opposite
open StackCycleGeometry StackFibreModels StackAffineModules

variable {S : Scheme.{0}} {X : Stack S}

namespace Sections

variable {M : FPModule X} {t u v w : Total X}

private def through (f : u ⟶ t) (g : v ⟶ t) (k : u.base.left ⟶ v.base.left)
    (e : k ≫ g.base.left = f.base.left) : u ⟶ v := (factor f g k e).choose

private theorem through_base (f : u ⟶ t) (g : v ⟶ t) (k) (e) :
    (through f g k e).base.left = k := (factor f g k e).choose_spec.1.1

private theorem through_comp (f : u ⟶ t) (g : v ⟶ t) (k) (e) :
    through f g k e ≫ g = f := (factor f g k e).choose_spec.1.2

/-- For a stack over a small scheme, two maps to a test along a monomorphism agree
if their composites with the test arrow agree. -/
private theorem cancel {V : Scheme.{0}} {k : V ⟶ t.base.left} [hk : Mono k]
    {f g : u ⟶ test t k} (e : f ≫ arrow t k = g ≫ arrow t k) : f = g :=
  (factor (g ≫ arrow t k) (arrow t k) g.base.left rfl).unique
    ⟨(cancel_mono k).mp (congrArg (fun m => m.base.left) e), e⟩ ⟨rfl, rfl⟩

namespace Chart

variable (C : t.base.left.OpenCover) [Category.{0} C.I₀] [C.LocallyDirected]
  (A : ∀ i, Representation M (test t (C.f i)))

private def inc {i j : C.I₀} (k : i ⟶ j) : test t (C.f i) ⟶ test t (C.f j) :=
  through (arrow t (C.f i)) (arrow t (C.f j)) (C.trans k) (C.trans_map k)

/-- The transition lift lies over the cover transition by `through_base`. -/
private theorem inc_base {i j : C.I₀} (k : i ⟶ j) : (inc C k).base.left = C.trans k :=
  through_base ..

/-- The transition lift preserves the structural arrow by `through_comp`. -/
private theorem inc_comp {i j : C.I₀} (k : i ⟶ j) :
    inc C k ≫ arrow t (C.f j) = arrow t (C.f i) := through_comp ..

private def diagram : C.I₀ ⥤ Scheme.{0} where
  obj i := (A i).space
  map {i j} k := (A i).map (A j) (inc C k)
  map_id i := by
    have e : inc C (𝟙 i) = 𝟙 _ := cancel (by rw [inc_comp, Category.id_comp])
    apply (A i).map_ext
    intro v g s
    rw [Representation.coord_map, e, Category.comp_id, Category.comp_id]
  map_comp {i j l} k m := by
    have e : inc C (k ≫ m) = inc C k ≫ inc C m :=
      cancel (by rw [inc_comp, Category.assoc, inc_comp, inc_comp])
    apply (A i).map_ext
    intro v g s
    rw [Representation.coord_map, ← Category.assoc, Representation.coord_map,
      Representation.coord_map, e, Category.assoc]

private def data : C.RelativeGluingData where
  functor := diagram C A
  natTrans := {
    app i := (A i).proj
    naturality := by
      intro i j k
      exact ((A i).map_proj (A j) (inc C k)).trans (by rw [inc_base]; rfl) }
  equifibered := by
    intro i j k
    have h := (A i).isPullback (A j) (inc C k)
    rw [inc_base] at h
    exact h

variable [Small.{0} C.I₀] [Quiver.IsThin C.I₀]

private abbrev into (i : C.I₀) : (A i).space ⟶ (data C A).glued :=
  colimit.ι (data C A).functor i

/-- Each chart is the pullback of the glued scheme by
`Scheme.Cover.RelativeGluingData.isPullback_natTrans_ι_toBase`. -/
private theorem square (i : C.I₀) :
    IsPullback (A i).proj (into C A i) (C.f i) (data C A).toBase :=
  (data C A).isPullback_natTrans_ι_toBase i

section
omit [Small.{0} C.I₀] [Quiver.IsThin C.I₀]

private abbrev patch (f : u ⟶ t) (i : C.I₀) :=
  test u (pullback.fst f.base.left (C.f i))

private abbrev fst (f : u ⟶ t) (i : C.I₀) : patch C f i ⟶ u :=
  arrow u (pullback.fst f.base.left (C.f i))

private def snd (f : u ⟶ t) (i : C.I₀) : patch C f i ⟶ test t (C.f i) :=
  through (fst C f i ≫ f) (arrow t (C.f i)) (pullback.snd f.base.left (C.f i))
    pullback.condition.symm

omit [Category.{0} C.I₀] [C.LocallyDirected] in
/-- The two composites from a patch agree by `through_comp`. -/
private theorem comm (f : u ⟶ t) (i : C.I₀) :
    snd C f i ≫ arrow t (C.f i) = fst C f i ≫ f := through_comp ..

private abbrev change (f : u ⟶ t) {i j : C.I₀} (k : i ⟶ j) : patch C f i ⟶ patch C f j :=
  inc (t := u) (C.pullback₁ f.base.left) k

/-- The change of patch is over the test point by `through_comp`. -/
private lemma change_fst (f : u ⟶ t) {i j : C.I₀} (k : i ⟶ j) :
    change C f k ≫ fst C f j = fst C f i := inc_comp (t := u) (C.pullback₁ f.base.left) k

private lemma change_snd (f : u ⟶ t) {i j : C.I₀} (k : i ⟶ j) :
    change C f k ≫ snd C f j = snd C f i ≫ inc C k := by
  apply cancel
  rw [Category.assoc, comm, ← Category.assoc, change_fst, Category.assoc, inc_comp, comm]

end

private def coord (f : u ⟶ t) (s : Sections M u) : u.base.left ⟶ (data C A).glued := by
  let P : u.base.left.OpenCover := C.pullback₁ f.base.left
  refine P.glueMorphismsOfLocallyDirected
    (fun i => (A i).coord (snd C f i) (res (fst C f i) s) ≫ into C A i) ?_
  intro i j k
  rw [← inc_base (t := u) P k, ← Category.assoc, Representation.natural, change_snd,
    ← res_comp, change_fst, ← Representation.coord_map (A i), Category.assoc]
  exact congrArg (fun m => (A i).coord (snd C f i) (res (fst C f i) s) ≫ m)
    (colimit.w (data C A).functor k)

private lemma spec (f : u ⟶ t) (s : Sections M u) (i : C.I₀) :
    (fst C f i).base.left ≫ coord C A f s =
      (A i).coord (snd C f i) (res (fst C f i) s) ≫ into C A i := by
  dsimp only [coord]
  generalize_proofs
  apply Scheme.OpenCover.map_glueMorphismsOfLocallyDirected (C.pullback₁ f.base.left) _ _ i
  assumption

omit [Category.{0} C.I₀] [C.LocallyDirected] [Small.{0} C.I₀] [Quiver.IsThin C.I₀] in
/-- Apply `Scheme.Cover.hom_ext` to the pullback of the cover to a test scheme. -/
private theorem ext (f : u ⟶ t) {Y : Scheme.{0}} {g g' : u.base.left ⟶ Y}
    (h : ∀ i, (fst C f i).base.left ≫ g = (fst C f i).base.left ≫ g') : g = g' :=
  Scheme.Cover.hom_ext (C.pullback₁ f.base.left) _ _ h

private theorem over (f : u ⟶ t) (s : Sections M u) :
    coord C A f s ≫ (data C A).toBase = f.base.left := by
  apply ext C f
  intro i
  rw [← Category.assoc, spec, Category.assoc, ← (square C A i).w, ← Category.assoc,
    Representation.over]
  exact congrArg (fun m => m.base.left) (comm C f i)

private theorem natural (k : v ⟶ u) (f : u ⟶ t) (s : Sections M u) :
    k.base.left ≫ coord C A f s = coord C A (k ≫ f) (res k s) := by
  apply ext C (k ≫ f)
  intro i
  let l := fst C (k ≫ f) i
  let z := pullback.map (k ≫ f).base.left (C.f i) f.base.left (C.f i)
    k.base.left (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp)
  obtain ⟨p, ⟨_, h⟩, _⟩ := factor (l ≫ k) (fst C f i) z (by simp [z]; rfl)
  have e : p ≫ snd C f i = snd C (k ≫ f) i := by
    apply cancel
    rw [Category.assoc, comm, ← Category.assoc, h, Category.assoc, comm]
  have b : l.base.left ≫ k.base.left = p.base.left ≫ (fst C f i).base.left :=
    congrArg (fun m => m.base.left) h.symm
  rw [← Category.assoc, b, Category.assoc, spec, ← Category.assoc, Representation.natural,
    e, ← res_comp, h, res_comp, spec]

private theorem inj (B : Representation M u) (f : u ⟶ t) :
    Function.Injective (coord C A f) := by
  intro s s' h
  apply B.inj (𝟙 u)
  apply ext C f
  intro i
  have e := spec C A f s i
  rw [h, spec] at e
  have : Mono (into C A i) := inferInstanceAs (Mono (colimit.ι (data C A).functor i))
  have he := (A i).inj _ ((cancel_mono (into C A i)).mp e)
  rw [B.natural, B.natural, he]

private theorem surj (B : Representation M u) (f : u ⟶ t)
    (g : u.base.left ⟶ (data C A).glued) (w : g ≫ (data C A).toBase = f.base.left) :
    ∃ s, coord C A f s = g := by
  have local_exists (i : C.I₀) : ∃ s : Sections M (patch C f i),
      (A i).coord (snd C f i) s ≫ into C A i = (fst C f i).base.left ≫ g := by
    obtain ⟨l, hl, he⟩ := (square C A i).exists_lift (snd C f i).base.left
      ((fst C f i).base.left ≫ g) (by
        rw [Category.assoc, w]
        exact congrArg (fun m => m.base.left) (comm C f i))
    obtain ⟨s, rfl⟩ := (A i).surj (snd C f i) l hl
    exact ⟨s, he⟩
  choose s hs using local_exists
  have compatible {i j : C.I₀} (k : i ⟶ j) :
      res (change C f k) (s j) = s i := by
    apply (A j).inj (change C f k ≫ snd C f j)
    have : Mono (into C A j) := inferInstanceAs (Mono (colimit.ι (data C A).functor j))
    rw [← cancel_mono (into C A j), ← Representation.natural, Category.assoc, hs,
      ← Category.assoc, change_snd, ← Representation.coord_map (A i), Category.assoc]
    have e : (A i).map (A j) (inc C k) ≫ into C A j = into C A i :=
      colimit.w (data C A).functor k
    rw [Category.assoc, e, hs, ← Category.assoc]
    exact congrArg (fun m => m.base.left ≫ g) (change_fst C f k)
  let P : u.base.left.OpenCover := C.pullback₁ f.base.left
  let m (i : P.I₀) := B.coord (fst C f i) (s i)
  have h {i j : P.I₀} (k : i ⟶ j) : P.trans k ≫ m j = m i := by
    dsimp only [m]
    rw [← inc_base (t := u) P k, B.natural, compatible, change_fst]
  have hm (i : C.I₀) : (fst C f i).base.left ≫ P.glueMorphismsOfLocallyDirected m h =
      B.coord (fst C f i) (s i) := P.map_glueMorphismsOfLocallyDirected m h i
  obtain ⟨r, hr⟩ := B.surj (𝟙 u) (P.glueMorphismsOfLocallyDirected m h) (by
    apply ext C f
    intro i
    rw [← Category.assoc, hm, B.over]
    exact (Category.comp_id _).symm)
  refine ⟨r, ext C f fun i => ?_⟩
  have eq := B.natural (fst C f i) (𝟙 u) r
  rw [Category.comp_id, hr, hm] at eq
  rw [spec, ← B.inj _ eq, hs]

private def model (h : ∀ a : AffinePoint X, Representation M a.obj) :
    AffineRepresentation M t where
  space := (data C A).glued
  proj := (data C A).toBase
  coord a f m := coord C A f ((eval M a).symm m)
  over _ f _ := over C A f _
  natural {a b} k f m := by
    rw [natural]
    congr 1
    apply (eval M a).injective
    rw [eval_res, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  inj a f := (inj C A (h a) f).comp (eval M a).symm.injective
  surj a f g w := by
    obtain ⟨s, hs⟩ := surj C A (h a) f g w
    exact ⟨eval M a s, by rw [Equiv.symm_apply_apply, hs]⟩

end Chart

/-- For a finitely presented cartesian module of any constant finite rank on the affine
points of a stack over a small scheme, the compatible sections over each total point
are represented by a scheme over its base, naturally on every test. -/
public def sectionSpace {r : ℕ} (h : HasConstantRank M r) (t : Total X) :
    Representation M t := by
  let C := Scheme.AffineZariskiSite.directedCover t.base.left
  exact (Chart.model C (fun i => affineModel h
    ⟨test t (C.f i), inferInstanceAs (IsAffine (C.X i))⟩) (affineModel h)).extend

end Sections
end AlgebraicGeometry.StackVectorBundles
