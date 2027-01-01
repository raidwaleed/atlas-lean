/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.CircleDegree
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import MathlibExt.Topology.Homotopy.CirclePhase

/-!
# Circle-valued extensions from a knot in a solid torus

The longitude is the first coordinate of `UnitAddCircle × D`. A real phase corrects a map
of the correct longitudinal degree to one with exactly the prescribed values on the knot.
Tietze extension is applied only to real-valued functions, not to circle-valued functions.
-/

public noncomputable section

open Topology Set Function ContinuousMap

namespace SolidTorusKnot

local notation "𝕋" => UnitAddCircle
private abbrev π : C(ℝ, 𝕋) := ⟨(↑), continuous_quotient_mk'⟩

local notation "winding" => AddCircle.circleMapDegree

private lemma winding_eq {f g : C(𝕋, 𝕋)} (h : f.Homotopic g) : winding f = winding g :=
  (AddCircle.homotopic_iff_circleMapDegree_eq f g).mp h

private lemma winding_comp (g f : C(𝕋, 𝕋)) : winding (g.comp f) = winding g * winding f := by
  rw [winding_eq ((AddCircle.homotopic_degree_zsmul g).comp (AddCircle.homotopic_degree_zsmul f)),
    ← AddCircle.circleMapDegree_zsmul (winding g * winding f)]
  congr 1; ext x; exact smul_smul (winding g) (winding f) x

@[simp] theorem winding_id : winding (ContinuousMap.id 𝕋) = 1 := by
  rw [← AddCircle.circleMapDegree_zsmul 1]; congr 1; ext x; exact (one_smul ℤ x).symm

variable {D : Type*} [TopologicalSpace D]

def core (y : D) : C(𝕋, 𝕋 × D) := (ContinuousMap.id _).prodMk (.const _ y)

private lemma core_homotopic [ContractibleSpace D] (F : C(𝕋 × D, 𝕋)) (c : D) :
    F.Homotopic ((F.comp (core c)).comp .fst) := by
  obtain ⟨d, h⟩ := id_nullhomotopic D
  have hc : (ContinuousMap.id D).Homotopic (.const D c) :=
    h.trans (h.comp (.refl (.const D c))).symm
  exact (Homotopic.refl F).comp ((Homotopic.refl .fst).prodMk (hc.comp (.refl .snd)))

variable (i : C(𝕋, 𝕋 × D)) (f : C(𝕋, 𝕋))

/-- **A prescribed core degree multiplies the winding of a knot on restriction.**
Let the circle be closed-embedded in a normal product of a circle with a contractible
space. Fix a copy of the core circle. An extension of the specified data with degree $k$
on this core exists precisely when the prescribed degree is $k$ times the longitudinal
winding of the knot. This includes negative and zero windings.

Source: The solid-torus nonretraction problem is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 16(c), p. 39. The prescribed-degree extension test is derived here;
§1.1, Theorem 1.7, pp. 29–31, identifies winding by lifting the generating loop. -/
theorem extension_degree [ContractibleSpace D] [NormalSpace (𝕋 × D)] (hi : IsClosedEmbedding i)
    (c : D) (k : ℤ) : (∃ F : C(𝕋 × D, 𝕋), F.comp i = f ∧ winding (F.comp (core c)) = k) ↔
      winding f = k * winding (ContinuousMap.fst.comp i) := by
  let m : C(𝕋, 𝕋) := ⟨fun x ↦ k • x, by fun_prop⟩
  have hm : winding m = k := AddCircle.circleMapDegree_zsmul k
  constructor
  · rintro ⟨F, rfl, rfl⟩; rw [← winding_comp]
    exact winding_eq ((core_homotopic F c).comp (.refl i))
  · intro hk
    obtain ⟨u, hu⟩ := (AddCircle.Phase.homotopic_iff (m.comp (ContinuousMap.fst.comp i)) f).mp <|
      (AddCircle.homotopic_iff_circleMapDegree_eq _ _).mpr (by rw [winding_comp, hm, hk])
    obtain ⟨V, hV⟩ := u.exists_extension hi
    refine ⟨m.comp .fst + π.comp V, ?_, ?_⟩
    · ext x; change m (i x).1 + (↑(V (i x)) : 𝕋) = f x
      rw [show V (i x) = u x from DFunLike.congr_fun hV x, hu]; exact add_sub_cancel ..
    · refine (winding_eq ?_).symm.trans hm
      exact (AddCircle.Phase.homotopic_iff _ _).mpr
        ⟨V.comp (core c), fun x ↦ (add_sub_cancel_left (m x) _).symm⟩

/-- **A circle map on a solid-torus knot extends when its degree is divisible by the winding.**
Suppose the embedded circle has longitudinal winding $d$. A specified map on that circle of
degree $m$ extends continuously to the whole solid torus exactly when $d$ divides $m$.
Extension means equality on the circle, not just homotopy there. More generally the disk can
be replaced by any contractible factor when the product is normal and the embedding closed.
For $d=0$ precisely the degree-zero maps extend.

Source: The nonretraction obstruction motivating this criterion is posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §1.1, Exercise 16(c), p. 39. The divisibility criterion and its converse
are derived here, without a claim identifying the circle in the illustration. -/
theorem extends_iff [ContractibleSpace D] [NormalSpace (𝕋 × D)] (hi : IsClosedEmbedding i) :
    (∃ F : C(𝕋 × D, 𝕋), F.comp i = f) ↔ winding (ContinuousMap.fst.comp i) ∣ winding f := by
  obtain ⟨c, _⟩ := id_nullhomotopic D
  constructor
  · rintro ⟨F, rfl⟩; refine ⟨winding (F.comp (core c)), ?_⟩
    rw [mul_comm]; exact (extension_degree i _ hi c _).mp ⟨F, rfl, rfl⟩
  · rintro ⟨k, hk⟩; obtain ⟨F, hF, _⟩ := (extension_degree i f hi c k).mpr (hk.trans (mul_comm ..))
    exact ⟨F, hF⟩

/-- **An embedded circle is a retract of a solid torus precisely at unit winding.**
For a closed-embedded parametrized circle in the product of a circle and a contractible
factor, with normal ambient space, there exists a continuous retraction onto its actual
image if and only if the winding in the circle factor is $1$ or $-1$. The converse is
strict: the retraction fixes each point of the knot. No local flatness is required.

Source: The nonretraction question for a particular circle in a solid torus is posed as an
exercise in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 16(c), p. 39. The unit-winding characterization is
derived here. It does not assert an isotopy class or a parametrization of the pictured knot. -/
theorem retract_iff [ContractibleSpace D] [NormalSpace (𝕋 × D)] (hi : IsClosedEmbedding i) :
    (∃ r : C(𝕋 × D, range i), ∀ x : range i, r x.val = x) ↔
      IsUnit (winding (ContinuousMap.fst.comp i)) := by
  let e := hi.isEmbedding.toHomeomorph
  rw [isUnit_iff_dvd_one, ← winding_id, ← extends_iff i _ hi]
  constructor
  · rintro ⟨r, hr⟩; refine ⟨(Homeomorph.toContinuousMap e.symm : C(_, _)).comp r, ?_⟩; ext x
    change e.symm (r (i x)) = x; exact (congrArg e.symm (hr (e x))).trans (e.symm_apply_apply x)
  · rintro ⟨F, hF⟩; refine ⟨(Homeomorph.toContinuousMap e : C(_, _)).comp F, ?_⟩
    rintro ⟨_, x, rfl⟩; exact congrArg e (DFunLike.congr_fun hF x)

/-- **The core degree classifies extensions up to homotopy fixed on the knot.**
Two circle-valued maps on a solid torus that agree on a parametrized circle are homotopic
while fixing those values exactly when their degrees on the core circle agree. This remains
true with an arbitrary contractible factor, without assuming the circle map is an embedding:
the difference of the two real phases is constant on its connected image.

Source: Derived for the extension problem motivated by the nonretraction posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §1.1, Exercise 16(c), p. 39. The relative classification is not stated there. -/
theorem relative_iff [ContractibleSpace D] (F G : C(𝕋 × D, 𝕋)) (h : F.comp i = G.comp i) (c : D) :
    F.HomotopicRel G (range i) ↔ winding (F.comp (core c)) = winding (G.comp (core c)) := by
  constructor
  · intro H; exact winding_eq (H.homotopic.comp (.refl (core c)))
  · intro e
    have H := ((AddCircle.homotopic_iff_circleMapDegree_eq _ _).mpr e).comp
      (.refl (ContinuousMap.fst : C(𝕋 × D, 𝕋)))
    obtain ⟨w, hw⟩ := (AddCircle.Phase.homotopic_iff F G).mp <|
      (core_homotopic F c).trans (H.trans (core_homotopic G c).symm)
    have onKnot (x : 𝕋) : (w (i x) : 𝕋) = 0 := by
      rw [hw]; exact sub_eq_zero.mpr (DFunLike.congr_fun h x).symm
    refine (AddCircle.Phase.homotopicRel_iff_phase_constant F G _ ?_ w hw).mpr ?_
    · rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun h x
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp (w.continuous.comp i.continuous)
        (fun a b ↦ (onKnot a).trans (onKnot b).symm) x y

local notation "𝔻" => Metric.closedBall (0 : ℂ) 1

/-- **A knot in the solid torus is a retract exactly at longitudinal winding plus or minus one.**
In the ordinary solid torus, the product of the circle with the closed complex unit disk,
every continuous injective parametrization of a circle has closed image. That image admits
a continuous retraction exactly when the degree of the first coordinate is $1$ or $-1$.
This tests the actual image, without choosing tubular coordinates around the knot.

Source: The nonretraction example is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 16(c), p. 39. The converse for every embedded circle is derived here. -/
theorem disk_retract (j : C(𝕋, 𝕋 × 𝔻)) (hj : Injective j) :
    (∃ r : C(𝕋 × 𝔻, range j), ∀ x : range j, r x.val = x) ↔
      winding (ContinuousMap.fst.comp j) = 1 ∨ winding (ContinuousMap.fst.comp j) = -1 := by
  let _ : ContractibleSpace 𝔻 := Metric.contractibleSpace_closedBall (by norm_num)
  rw [retract_iff _ (j.continuous.isClosedEmbedding hj), Int.isUnit_iff]

/-- **Every integer occurs as the winding of an embedded circle in the solid torus.**
On the boundary take the curve with longitude $d t$ and meridian $t$. Its second coordinate
never identifies distinct parameters, even when $d=0$. It is closed-embedded, and has a
strict retraction from the whole solid torus precisely for $d=1$ or $d=-1$.

Source: Derived examples for the nonretraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 16(c), p. 39; compare the torus slope parametrizations in §1.2,
Example 1.24, p. 47. No member of this family is asserted to be the pictured knot. -/
def cable (d : ℤ) : C(𝕋, 𝕋 × 𝔻) :=
  let rim := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  (d • ContinuousMap.id 𝕋).prodMk
    ⟨fun x ↦ ⟨((rim x : Circle) : ℂ), by simp [Metric.mem_closedBall, Circle.norm_coe]⟩,
      (by fun_prop)⟩

theorem cable_closed (d : ℤ) : IsClosedEmbedding (cable d) := by
  apply (cable d).continuous.isClosedEmbedding; intro x y h
  apply (AddCircle.homeomorphCircle one_ne_zero).injective
  exact Subtype.ext (congrArg (fun z ↦ z.2.val) h)

@[simp] theorem cable_winding (d : ℤ) : winding (ContinuousMap.fst.comp (cable d)) = d :=
  AddCircle.circleMapDegree_zsmul d

theorem cable_retract (d : ℤ) : (∃ r : C(𝕋 × 𝔻, range (cable d)),
    ∀ x : range (cable d), r x.val = x) ↔ d = 1 ∨ d = -1 := by
  simpa only [cable_winding] using disk_retract (cable d) (cable_closed d).injective

end SolidTorusKnot
