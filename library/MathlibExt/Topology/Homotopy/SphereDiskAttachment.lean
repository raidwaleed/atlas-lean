/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.DiskCylinderRetraction
public import MathlibExt.Topology.Homotopy.SphereSimplyConnected
public import MathlibExt.Topology.Sphere.DiskBoundaryQuotient
public import MathlibExt.Topology.Category.TopCat.QuotientPushout
public import MathlibExt.CategoryTheory.Limits.Types.PushoutOutsideRange
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Tactic

import MathlibExt.Topology.Homotopy.AttachHomotopic

/-! # Attaching disks to the two-sphere along circles -/

public noncomputable section

open Topology Metric Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace SphereDiskAttachment

local notation "I" => unitInterval
local notation "D" => Metric.closedBall (0:ℂ) 1
local notation "S" => Metric.sphere (0:EuclideanSpace ℝ (Fin 3)) 1
private abbrev cm {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (q : C(A, B)) :
    TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom q

private def family {n : ℕ} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (f : Fin n → C(A, B)) : C(Fin n × A, B) :=
  ⟨fun p ↦ f p.1 p.2, continuous_prod_of_discrete_left.mpr (fun i ↦ (f i).continuous)⟩

section Pasting
variable {A T : Type} [TopologicalSpace A] [TopologicalSpace T] {n : ℕ} (u : C(A, T))
  (f : Fin n → C(A, S))

private def rimMap : C(Fin n × A, Fin n × T) :=
  ⟨fun p ↦ (p.1, u p.2), continuous_fst.prodMk (u.continuous.comp continuous_snd)⟩

private abbrev paste : TopCat :=
  pushout (cm (family f)) (cm (rimMap (n := n) u))

private def base : C(S, paste u f) :=
  (pushout.inl (cm (family f)) (cm (rimMap u))).hom

private def page (i : Fin n) : C(T, paste u f) :=
  (pushout.inr (cm (family f)) (cm (rimMap u))).hom.comp
    ⟨fun t ↦ (i, t), continuous_const.prodMk continuous_id⟩

private lemma contact (i : Fin n) (a : A) : page u f i (u a) = base u f (f i a) :=
  (ConcreteCategory.congr_hom
      (pushout.condition (f := cm (family f)) (g := cm (rimMap u))) (i, a)).symm

private lemma casesOn (z : paste u f) :
    (∃ y, base u f y = z) ∨ ∃ i t, page u f i t = z := by
  have h :=
    (IsPushout.of_hasPushout (cm (family f)) (cm (rimMap u))).map (forget TopCat)
  rcases Types.eq_or_eq_of_isPushout h z with ⟨y, e⟩ | ⟨⟨i, t⟩, e⟩
  · exact .inl ⟨y, e⟩
  · exact .inr ⟨i, t, e⟩

variable {Z : Type} [TopologicalSpace Z] (a : C(S, Z)) (d : Fin n → C(T, Z))
  (w : ∀ i x, a (f i x) = d i (u x))

include w in
private lemma compat : cm (family f) ≫ cm a = cm (rimMap u) ≫ cm (family d) := by
  ext p
  exact w p.1 p.2

private def descend : C(paste u f, Z) :=
  (pushout.desc (cm a) (cm (family d)) (compat u f a d w)).hom

private lemma desc_base (y : S) : descend u f a d w (base u f y) = a y :=
  ConcreteCategory.congr_hom (pushout.inl_desc (cm a) (cm (family d)) (compat u f a d w))
    y

private lemma desc_page (i : Fin n) (v : T) : descend u f a d w (page u f i v) = d i v :=
  ConcreteCategory.congr_hom (pushout.inr_desc (cm a) (cm (family d)) (compat u f a d w))
    (i, v)

end Pasting
private def rim : C(Circle, D) :=
  ⟨fun s ↦ ⟨s.val, sphere_subset_closedBall s.property⟩,
    continuous_subtype_val.subtype_mk _⟩

variable {n : ℕ}

/-- **Attaching $n$ closed disks to the two-sphere.** For continuous maps $f_i$ from the unit
circle to the unit sphere $S^2$ of $\mathbb R^3$, `space f` is the pushout in `TopCat` of two
maps out of $n$ disjoint circles: the map to $S^2$ given by $f_i$ on the $i$-th circle, and the
inclusion of the circles as the boundaries of $n$ disjoint closed unit disks of $\mathbb C$. -/
def space (f : Fin n → C(Circle, S)) : TopCat :=
  paste rim f

/-- **The original sphere in the attachment space.** The pushout map from $S^2$ to
`space f`. -/
def original (f : Fin n → C(Circle, S)) : C(S, space f) :=
  base rim f

/-- **The $i$-th attached disk.** The pushout map from the $i$-th closed unit disk to
`space f`. On the boundary circle it agrees with `original f` after `f i` (`attaching`). -/
def disk (f : Fin n → C(Circle, S)) (i : Fin n) : C(D, space f) :=
  page rim f i

lemma attaching (f : Fin n → C(Circle, S)) (i : Fin n) (s : Circle) :
    disk f i ⟨s.val, sphere_subset_closedBall s.property⟩ = original f (f i s) :=
  contact rim f i s

private def rimPoint (v : D) (h : ‖v.val‖ = 1) : Circle :=
  ⟨v.val, mem_sphere_zero_iff_norm.mpr h⟩

private def Comparison (f g : Fin n → C(Circle, S)) : Prop :=
  ∃ a : C(space f, space g),
    ∃ b : C(space g, space f),
      (∀ y, a (original f y) = original g y) ∧
        (∀ y, b (original g y) = original f y) ∧
          (ContinuousMap.id _).HomotopicRel (b.comp a) (range (original f)) ∧
            (ContinuousMap.id _).HomotopicRel (a.comp b) (range (original g))

-- The disks are attached along the subspace `A` of all rims. It has the homotopy extension
-- property because each rim has it in its own disk, so homotopic attaching maps can be compared.
private lemma compare {f g : Fin n → C(Circle, S)} (h : ∀ i, (f i).Homotopic (g i)) :
    Comparison f g := by
  let A : Set (Fin n × D) := {p | ‖p.2.val‖ = 1}
  let e : A ≃ₜ Fin n × Circle :=
    { toFun := fun a ↦ (a.val.1, rimPoint a.val.2 a.property)
      invFun := fun p ↦ ⟨(p.1, rim p.2), mem_sphere_zero_iff_norm.mp p.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by unfold rimPoint; fun_prop
      continuous_invFun := by fun_prop }
  have sq (f : Fin n → C(Circle, S)) :
      IsPushout (cm (.subtypeVal A)) (cm ((family f).comp ⟨e, e.continuous⟩))
        (pushout.inr (cm (family f)) (cm (rimMap rim))) (cm (original f)) :=
    (IsPushout.of_hasPushout (cm (family f)) (cm (rimMap rim))).flip.of_iso'
      (TopCat.isoOfHomeo e) (Iso.refl _) (Iso.refl _) (Iso.refl _) rfl rfl rfl rfl
  have hA : A.HasHomotopyExtensionProperty.{0, 0} := by
    intro Y _ φ k start
    choose K bot side using fun i : Fin n ↦
      Metric.UnitBallCylinder.sphere_hasHomotopyExtensionProperty ℂ Y
        (φ.comp ⟨fun d : D ↦ (i, d), by fun_prop⟩)
        (k.comp ⟨fun p ↦ (p.1, ⟨(i, p.2.val), p.2.property⟩), by fun_prop⟩)
        (fun a ↦ start ⟨(i, a.val), a.property⟩)
    exact ⟨(family K).comp ⟨fun p ↦ (p.2.1, (p.1, p.2.2)), by fun_prop⟩,
      fun p ↦ bot p.1 p.2, fun t a ↦ side a.val.1 t ⟨a.val.2, a.property⟩⟩
  have F : (family f).Homotopic (family g) :=
    ⟨{ toContinuousMap := (family fun i ↦ (h i).some.toContinuousMap).comp
        ⟨fun p ↦ (p.2.1, (p.1, p.2.2)), by fun_prop⟩
       map_zero_left := fun p ↦ (h p.1).some.map_zero_left p.2
       map_one_left := fun p ↦ (h p.1).some.map_one_left p.2 }⟩
  obtain ⟨E, old, new, hl, hr⟩ := AttachingHomotopy.exists_homotopyEquiv_rel
    (X := .of (Fin n × D)) (A := A) (sq f) (sq g) hA (F.comp (.refl _))
  exact ⟨E.toFun, E.invFun, old, new, hl.symm, hr.symm⟩

private instance simplySphere : SimplyConnectedSpace S :=
  simplyConnectedSpace_sphere_of_three_le_finrank (by simp)

private abbrev J :=
  Icc (0 : ℝ) (0 + 1)

private def unitJ : J ≃ₜ I :=
  Homeomorph.setCongr (show Icc (0 : ℝ) (0 + 1) = Icc 0 1 by rw [zero_add])

private abbrev Ends :=
  AddCircle.EndpointIdent (1 : ℝ) 0

private def circleQ : Quot Ends ≃ₜ Circle :=
  (AddCircle.homeoIccQuot (1 : ℝ) 0).symm.trans (AddCircle.homeomorphCircle one_ne_zero)

private def sweep : C(I, Circle) :=
  ⟨fun s ↦ circleQ (Quot.mk _ (unitJ.symm s)),
    circleQ.continuous.comp (continuous_quot_mk.comp unitJ.symm.continuous)⟩

private def lo : J :=
  ⟨0, by norm_num⟩

private def hi : J :=
  ⟨0 + 1, by norm_num⟩

private lemma ends : (Quot.mk Ends lo) = Quot.mk Ends hi :=
  Quot.sound AddCircle.EndpointIdent.mk

private lemma jlo : unitJ lo = 0 :=
  Subtype.ext rfl

private lemma jhi : unitJ hi = 1 :=
  Subtype.ext (zero_add 1)

private lemma sweep_end : sweep 0 = sweep 1 := by
  change circleQ (Quot.mk _ (unitJ.symm 0)) = _
  change circleQ _ = circleQ (Quot.mk _ (unitJ.symm 1))
  rw [← jlo, ← jhi, unitJ.symm_apply_apply, unitJ.symm_apply_apply, ends]

-- Descend the endpoint-fixed loop contraction to the circle, then move its
-- constant value to the same chosen point for every disk.
private lemma circle_null (f : C(Circle, S)) (p : S) : f.Homotopic (.const _ p) := by
  let path : Path (f (sweep 0)) (f (sweep 0)) :=
    ⟨f.comp sweep, rfl, congrArg f sweep_end.symm⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic path (Path.refl _)
  let U : C(J, C(I, S)) :=
    ((H.toContinuousMap.comp ContinuousMap.prodSwap).curry).comp
      ⟨unitJ, unitJ.continuous⟩
  have comp : ∀ a b, Ends a b → U a = U b := by
    rintro _ _ h; cases h
    apply ContinuousMap.ext; intro t; change H (t, unitJ lo) = H (t, unitJ hi)
    rw [jlo, jhi, H.source, H.target]
  let V : C(Quot Ends, C(I, S)) :=
    ⟨Quot.lift U comp, continuous_quot_lift _ U.continuous⟩
  let G : C(Circle, C(I, S)) := V.comp ⟨circleQ.symm, circleQ.symm.continuous⟩
  have eval (s : J) (t : I) : G (circleQ (Quot.mk _ s)) t = H (t, unitJ s) := by
    change V (circleQ.symm (circleQ _)) t = _; rw [circleQ.symm_apply_apply]; rfl
  have onto : Surjective (fun s : J ↦ circleQ (Quot.mk _ s)) :=
    circleQ.surjective.comp (fun q ↦ Quot.exists_rep q)
  have hom : f.Homotopic (.const _ (f (sweep 0))) := by
    refine
      ⟨{ toContinuousMap := G.uncurry.comp ContinuousMap.prodSwap, map_zero_left := ?_,
          map_one_left := ?_ }⟩
    · intro z; obtain ⟨s, rfl⟩ := onto z; change G (circleQ (Quot.mk _ s)) 0 = _
      rw [eval]; refine (H.map_zero_left _).trans ?_
      change f (circleQ (Quot.mk _ (unitJ.symm (unitJ s)))) = _
      rw [unitJ.symm_apply_apply]
    · intro z; obtain ⟨s, rfl⟩ := onto z; change G (circleQ (Quot.mk _ s)) 1 = _
      rw [eval]; exact H.map_one_left _
  exact hom.trans (ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined _ _))

private def same (n : ℕ) (p : S) : Fin n → C(Circle, S) := fun _ ↦
  ContinuousMap.const _ p

private def peg (p : S) : C(Unit, S) :=
  ContinuousMap.const _ p

private def pins (n : ℕ) (p : S) : Fin n → C(Unit, S) := fun _ ↦ peg p

/-- **The wedge of $n+1$ two-spheres at a point $p$.** The pushout in `TopCat` that glues $n$
further copies of $S^2$ to $S^2$ by identifying the point $p$ of each copy with the point $p$ of
the original sphere. -/
def wedge (n : ℕ) (p : S) : TopCat :=
  paste (peg p) (pins n p)

/-- **The original summand of the wedge.** The pushout map from the original sphere to
`wedge n p`. -/
def first (n : ℕ) (p : S) : C(S, wedge n p) :=
  base (peg p) (pins n p)

/-- **The $i$-th added summand of the wedge.** The pushout map from the $i$-th added copy of
$S^2$ to `wedge n p`. It sends $p$ to the image of $p$ under `first n p` (`common`). -/
def leaf (p : S) (i : Fin n) : C(S, wedge n p) :=
  page (peg p) (pins n p) i

lemma common (p : S) (i : Fin n) : leaf p i p = first n p p :=
  contact (peg p) (pins n p) i ()

private theorem rank_disk :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ ℂ + 1 := by
  simp [Complex.finrank_real_complex]

private def collapse (p : S) : C(D, S) :=
  ⟨fun d ↦ diskBoundaryQuotientSphere ℂ rank_disk p (Quotient.mk _ d),
    (diskBoundaryQuotientSphere ℂ rank_disk p).continuous.comp continuous_quotient_mk'⟩

private lemma collapse_onto (p : S) : Surjective (collapse p) :=
  (diskBoundaryQuotientSphere ℂ rank_disk p).surjective.comp Quotient.mk_surjective

private lemma collapse_rim (p : S) (s : Circle) : collapse p (rim s) = p :=
  (diskBoundaryQuotientSphere_eq_pole_iff ℂ rank_disk p (rim s)).mpr
    (mem_sphere_zero_iff_norm.mp s.property)

private def capForward (n : ℕ) (p : S) : C(space (same n p), wedge n p) :=
  descend rim (same n p) (first n p) (fun i ↦ (leaf p i).comp (collapse p))
    (by
      intro i z; change first n p p = leaf p i (collapse p (rim z))
      rw [collapse_rim, common])

private lemma cap_base (p : S) (y : S) :
    capForward n p (original (same n p) y) = first n p y :=
  desc_base rim (same n p) _ _ _ y

private lemma cap_page (p : S) (i : Fin n) (d : D) :
    capForward n p (disk (same n p) i d) = leaf p i (collapse p d) :=
  desc_page rim (same n p) _ _ _ i d

private def uncap (p : S) (i : Fin n) : C(S, space (same n p)) := by
  let a := disk (same n p) i
  have comp : ∀ d e, (diskBoundarySetoid ℂ).r d e → a d = a e := by
    rintro d e (rfl | ⟨hd, he⟩)
    · rfl
    · exact
        (attaching (same n p) i (rimPoint d hd)).trans
          (attaching (same n p) i (rimPoint e he)).symm
  let Q : C(Quotient (diskBoundarySetoid ℂ), space (same n p)) :=
    ⟨Quotient.lift a comp, a.continuous.quotient_lift comp⟩
  let h := (diskBoundaryQuotientSphere ℂ rank_disk p).symm
  exact Q.comp ⟨h, h.continuous⟩

private lemma uncap_eq (p : S) (i : Fin n) (d : D) :
    uncap p i (collapse p d) = disk (same n p) i d := by
  unfold uncap collapse
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    Homeomorph.symm_apply_apply]
  rfl

private lemma uncap_pole (p : S) (i : Fin n) : uncap p i p = original (same n p) p :=
  (congrArg (uncap p i) (collapse_rim p (1 : Circle)).symm).trans
    ((uncap_eq p i (rim 1)).trans (attaching (same n p) i 1))

private def capBack (n : ℕ) (p : S) : C(wedge n p, space (same n p)) :=
  descend (peg p) (pins n p) (original _) (uncap p) (fun i _ ↦ (uncap_pole p i).symm)

private lemma back_base (p : S) (y : S) :
    capBack n p (first n p y) = original (same n p) y :=
  desc_base (peg p) (pins n p) _ _ _ y

private lemma back_leaf (p : S) (i : Fin n) (z : S) :
    capBack n p (leaf p i z) = uncap p i z :=
  desc_page (peg p) (pins n p) _ _ _ i z

/-- **Constant attaching maps give the wedge.** When every attaching map is constant at $p$,
the attachment space is homeomorphic to `wedge n p`. -/
def constantAttachment (n : ℕ) (p : S) :
    space (fun _ : Fin n ↦ ContinuousMap.const Circle p) ≃ₜ wedge n p where
  toFun := capForward n p
  invFun := capBack n p
  left_inv
    z := by
    rcases casesOn rim (same n p) z with ⟨y, rfl⟩ | ⟨i, d, rfl⟩
    · change capBack n p (capForward n p (original _ y)) = _; rw [cap_base, back_base]
      rfl
    · change capBack n p (capForward n p (disk _ i d)) = _
      rw [cap_page, back_leaf, uncap_eq]; rfl
  right_inv
    z := by
    rcases casesOn (peg p) (pins n p) z with ⟨y, rfl⟩ | ⟨i, z, rfl⟩
    · change capForward n p (capBack n p (first n p y)) = _; rw [back_base, cap_base]
      rfl
    · obtain ⟨d, rfl⟩ := collapse_onto p z
      change capForward n p (capBack n p (leaf p i (collapse p d))) = _
      rw [back_leaf, uncap_eq, cap_page]; rfl
  continuous_toFun := (capForward n p).continuous
  continuous_invFun := (capBack n p).continuous

lemma constant_base (p y : S) :
    constantAttachment n p (original (fun _ : Fin n ↦ ContinuousMap.const Circle p) y) =
      first n p y :=
  cap_base ..

/-- **The disk coordinate in a sphere attached by a constant boundary map.**

When all $n$ boundary maps are constant at the same point $p$ of $S^2$, the indicated
homeomorphism to the wedge sends a point $d$ of disk $i$ to its class in the disk modulo its
entire boundary, in the sphere summand labeled by $i$. The disk-quotient homeomorphism sends
the boundary class to $p$.

Source: Derived for the construction posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author’s online edition, PDF dated 26 October 2022, Chapter 0, Exercise 19, printed p. 19. The disk
modulo its boundary description follows Example 0.3, printed p. 6 (not read; unverified). -/
lemma constant_disk (p : S) (i : Fin n) (d : D) :
    constantAttachment n p (disk (fun _ : Fin n ↦ ContinuousMap.const Circle p) i d) =
      leaf p i
        (diskBoundaryQuotientSphere ℂ (by simp [Complex.finrank_real_complex]) p
          (Quotient.mk _ d)) :=
  cap_page ..

lemma attachment_maps {Z : Type} [TopologicalSpace Z] (f : Fin n → C(Circle, S))
    (a : C(S, Z)) (d : Fin n → C(D, Z))
    (w : ∀ i s, a (f i s) = d i ⟨s.val, sphere_subset_closedBall s.property⟩) :
    ∃! g : C(space f, Z),
      (∀ y, g (original f y) = a y) ∧ ∀ i x, g (disk f i x) = d i x := by
  let g := descend rim f a d w
  refine ⟨g, ⟨desc_base rim f a d w, desc_page rim f a d w⟩, ?_⟩; intro j hj
  apply ContinuousMap.ext; intro p; rcases casesOn rim f p with ⟨y, rfl⟩ | ⟨i, x, rfl⟩
  · exact (hj.1 y).trans (desc_base rim f a d w y).symm
  · exact (hj.2 i x).trans (desc_page rim f a d w i x).symm

private lemma wedge_maps {Z : Type} [TopologicalSpace Z] (p : S) (a : C(S, Z))
    (d : Fin n → C(S, Z)) (w : ∀ i, a p = d i p) :
    ∃! g : C(wedge n p, Z),
      (∀ y, g (first n p y) = a y) ∧ ∀ i y, g (leaf p i y) = d i y := by
  have h : ∀ i x, a (pins n p i x) = d i (peg p x) := fun i _ ↦ w i
  let g := descend (peg p) (pins n p) a d h
  refine
    ⟨g, ⟨desc_base (peg p) (pins n p) a d h, desc_page (peg p) (pins n p) a d h⟩, ?_⟩
  intro j hj; apply ContinuousMap.ext; intro z
  rcases casesOn (peg p) (pins n p) z with ⟨y, rfl⟩ | ⟨i, y, rfl⟩
  · exact (hj.1 y).trans (desc_base (peg p) (pins n p) a d h y).symm
  · exact (hj.2 i y).trans (desc_page (peg p) (pins n p) a d h i y).symm

/-- **All $n+1$ summands of the wedge.** `summand n p 0` is `first n p`, and
`summand n p i.succ` is `leaf p i` (`first_summand`, `other_summand`). -/
def summand (n : ℕ) (p : S) : Fin (n + 1) → C(S, wedge n p) :=
  Fin.cases (first n p) (leaf p)

lemma first_summand (p : S) : summand n p 0 = first n p := by unfold summand; rfl

lemma other_summand (p : S) (i : Fin n) : summand n p i.succ = leaf p i := by
  unfold summand; rfl

/-- **Continuous maps out of the marked wedge of two-spheres.**

Take the wedge of $n+1$ metric two-spheres at a common marked point $p$. Given a continuous
map from each sphere to a space $Z$, there exists a unique continuous map from the wedge with
these restrictions if and only if all of them agree with the first map at $p$.

Source: Derived here for the wedge appearing in the construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press,
2002; author’s online edition, PDF dated 26 October 2022, Chapter 0, Exercise 19, printed p. 19. -/
lemma wedge_family {Z : Type} [TopologicalSpace Z] (p : S) (a : Fin (n + 1) → C(S, Z)) :
    (∃! g : C(wedge n p, Z), ∀ j y, g (summand n p j y) = a j y) ↔ ∀ j, a j p = a 0 p := by
  constructor
  · rintro ⟨g, h, _⟩; intro j; refine Fin.cases rfl (fun i ↦ ?_) j
    rw [← h, ← h, first_summand, other_summand, common]
  · intro h
    obtain ⟨g, ⟨old, pages⟩, one⟩ :=
      wedge_maps p (a 0) (fun i ↦ a i.succ) (fun i ↦ (h i.succ).symm)
    refine ⟨g, ?_, ?_⟩
    · intro j; refine Fin.cases ?_ (fun i ↦ ?_) j
      · exact old
      · exact pages i
    · intro u hu; exact one u ⟨hu 0, fun i ↦ hu i.succ⟩

open ContinuousMap in
/-- **Attaching disks along circles in a two-sphere gives a wedge of two-spheres.**

Attach $n$ closed disks to the metric two-sphere by any $n$ continuous maps of their boundary
circles, and choose a point $p$ of the sphere. The result is homotopy equivalent to the wedge
of $n+1$ copies of that sphere at $p$. The two maps identify the original sphere pointwise
with the first wedge summand, and the two inverse homotopies fix these copies pointwise
throughout. This includes $n=0$ and does not require embedded or disjoint attaching circles.

Source: The assertion for attachments along circles is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press,
2002; author’s online edition, PDF dated 26 October 2022, Chapter 0, Exercise 19, printed p. 19. The
relative comparison follows Proposition 0.18, printed p. 16 (not read; unverified); the
arbitrary-map and marked formulations are derived here. -/
lemma relative_wedge (f : Fin n → C(Circle, S)) (p : S) :
    ∃ e : space f ≃ₕ wedge n p,
      (∀ y, e (original f y) = first n p y) ∧
        (∀ y, e.symm (first n p y) = original f y) ∧
          (ContinuousMap.id _).HomotopicRel (e.invFun.comp e.toFun)
              (range (original f)) ∧
            (ContinuousMap.id _).HomotopicRel (e.toFun.comp e.invFun)
              (range (first n p)) := by
  obtain ⟨a, b, ha, hb, ⟨L⟩, ⟨R⟩⟩ :=
    compare (f := f) (g := same n p) (fun i ↦ circle_null (f i) p)
  let c := constantAttachment n p
  let A : C(space f, wedge n p) :=
    (⟨c, c.continuous⟩ : C(space (same n p), wedge n p)).comp a
  let B : C(wedge n p, space f) :=
    b.comp (⟨c.symm, c.symm.continuous⟩ : C(wedge n p, space (same n p)))
  have fixA (y : S) : A (original f y) = first n p y :=
    (congrArg c (ha y)).trans (constant_base p y)
  have backMark (y : S) : c.symm (first n p y) = original (same n p) y :=
    c.symm_apply_eq.mpr (constant_base p y).symm
  have fixB (y : S) : B (first n p y) = original f y :=
    (congrArg b (backMark y)).trans (hb y)
  have l : (ContinuousMap.id _).HomotopyRel (B.comp A) (range (original f)) :=
    L.cast rfl
      (by
        apply ContinuousMap.ext; intro z; change b (a z) = b (c.symm (c (a z)))
        exact congrArg b (c.symm_apply_apply (a z)).symm)
  let r : (ContinuousMap.id _).HomotopyRel (A.comp B) (range (first n p)) :=
    { toFun := fun z ↦ c (R (z.1, c.symm z.2))
      continuous_toFun :=
        c.continuous.comp
          (R.continuous.comp
            (continuous_fst.prodMk (c.symm.continuous.comp continuous_snd)))
      map_zero_left := fun z ↦
        (congrArg c (R.map_zero_left _)).trans (c.apply_symm_apply z)
      map_one_left := fun z ↦ congrArg c (R.map_one_left _)
      prop' := by
        rintro t _ ⟨y, rfl⟩; change c (R (t, c.symm (first n p y))) = _
        rw [backMark]
        exact (congrArg c (R.prop t _ ⟨y, rfl⟩)).trans (constant_base p y) }
  exact ⟨⟨A, B, ⟨l.toHomotopy.symm⟩, ⟨r.toHomotopy.symm⟩⟩, fixA, fixB, ⟨l⟩, ⟨r⟩⟩

private lemma original_retract (f : Fin n → C(Circle, S)) (p : S) :
    ∃ r : C(space f, S), LeftInverse r (original f) := by
  obtain ⟨e, he, _, _, _⟩ := relative_wedge f p
  obtain ⟨r, ⟨hr, _⟩, _⟩ :=
    wedge_maps (n := n) p (ContinuousMap.id _) (fun _ ↦ ContinuousMap.const _ p)
      (fun _ ↦ rfl)
  exact ⟨r.comp e.toFun, fun y ↦ (congrArg r (he y)).trans (hr y)⟩

lemma old_embedding (f : Fin n → C(Circle, S)) : IsEmbedding (original f) := by
  obtain ⟨r, h⟩ := original_retract f ⟨EuclideanSpace.single 0 1, by simp⟩
  exact h.isEmbedding r.continuous (original f).continuous

/-- **Attaching no disks.** With no attaching maps, the attachment space is homeomorphic to
$S^2$; the inverse map is `original f`. -/
def emptyAttachment (f : Fin 0 → C(Circle, S)) : space f ≃ₜ S := by
  let d : Fin 0 → C(D, S) := Fin.elim0
  have h : ∀ i s, (ContinuousMap.id S) (f i s) = d i (rim s) := fun i ↦ Fin.elim0 i
  let r := descend rim f (ContinuousMap.id _) d h
  exact
    { toFun := r, invFun := original f,
      left_inv := by
        intro z; rcases casesOn rim f z with ⟨y, rfl⟩ | ⟨i, _, _⟩
        · exact congrArg (original f) (desc_base rim f _ d h y)
        · exact Fin.elim0 i,
      right_inv := desc_base rim f _ d h, continuous_toFun := r.continuous,
      continuous_invFun := (original f).continuous }

lemma empty_original (f : Fin 0 → C(Circle, S)) (y : S) :
    emptyAttachment f (original f y) = y :=
  (emptyAttachment f).apply_symm_apply y

/-- **Distinct disk interiors in an attachment to a two-sphere.**

Attach finitely many closed unit disks to a two-sphere by any continuous boundary maps. The
image of an interior point of disk $i$ is outside the original sphere. It equals the image of
a point of disk $j$ if and only if $i=j$ and the two disk coordinates agree. No restriction on
intersections of the boundary images is needed.

Source: Derived here for the attachment posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author’s online edition, PDF dated 26 October 2022, Chapter 0, Exercise 19, printed p. 19. -/
lemma interior_disks (f : Fin n → C(Circle, S)) (i : Fin n) (d : D) (hd : ‖d.val‖ < 1) :
    disk f i d ∉ range (original f) ∧
      ∀ (j : Fin n) (e : D), disk f i d = disk f j e ↔ i = j ∧ d = e := by
  let sq := (IsPushout.of_hasPushout (cm (family f)) (cm (rimMap (n := n) rim))).map
    (forget TopCat)
  have outside : (i, d) ∉ range (rimMap (n := n) rim) := by
    rintro ⟨⟨j, z⟩, eq⟩
    have h : rim z = d := congrArg Prod.snd eq
    exact hd.ne (h ▸ mem_sphere_zero_iff_norm.mp z.property)
  constructor
  · rintro ⟨y, h⟩
    exact Types.pushoutCocone_inl_ne_inr_of_notMem_range_of_isColimit sq.isColimit outside h
  · intro j e; constructor
    · intro eq
      have h : (i, d) = (j, e) :=
        Types.pushoutCocone_inr_eq_inr_of_notMem_range_of_isColimit sq.isColimit outside eq
      exact Prod.mk.inj h
    · rintro ⟨rfl, rfl⟩; rfl

end SphereDiskAttachment
