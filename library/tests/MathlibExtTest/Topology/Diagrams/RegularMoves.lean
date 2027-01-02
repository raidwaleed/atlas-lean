/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Diagrams.RegularMoves
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases

/-! # Empty chains, a round unknot and reversible steps -/

open MathlibExt.Topology.Knot MathlibExt.Topology.Knot.Euclidean
open MathlibExt.Topology.Knot.RegularProjection MathlibExt.Geometry.Euclidean.Ropelength
open Real Relation

private def emptyDiagram : OrientedLinkDiagram 0 where
  link := { component := Fin.elim0, pairwiseDisjoint := fun i ↦ Fin.elim0 i }
  regular := {
    cuspFree := fun a ↦ Fin.elim0 a.comp
    finiteDouble := Set.finite_empty.subset fun _ ⟨a, _⟩ ↦ Fin.elim0 a.comp
    noTriple := fun a ↦ Fin.elim0 a.comp
    transverse := fun a ↦ Fin.elim0 a.comp }

example : emptyDiagram.RegularIsotopy emptyDiagram :=
  ⟨0, fun _ ↦ emptyDiagram, rfl, rfl, by simp⟩

private noncomputable def circle (t : ℝ) : R3 := WithLp.toLp 2 ![cos t, sin t, 0]

private lemma smooth_circle : ContDiff ℝ (⊤ : ℕ∞) circle := by
  rw [contDiff_piLp 2]
  intro i
  fin_cases i
  · exact contDiff_cos
  · exact contDiff_sin
  · exact contDiff_const

private lemma regular_circle (t : ℝ) : plane (deriv circle t) ≠ 0 := by
  intro h
  have hd := (smooth_circle.differentiable (by simp) t).hasDerivAt
  have hp (i : Fin 2) :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i.castSucc).hasFDerivAt.comp_hasDerivAt t hd
  have h₀ : -sin t = 0 := (Real.hasDerivAt_cos t).unique (hp 0) |>.trans
    (congrArg (fun x : R2 ↦ x 0) h)
  have h₁ : cos t = 0 := (Real.hasDerivAt_sin t).unique (hp 1) |>.trans
    (congrArg (fun x : R2 ↦ x 1) h)
  simpa [neg_eq_zero.mp h₀, h₁] using sin_sq_add_cos_sq t

private lemma simple_circle : Set.InjOn (plane ∘ circle) (Set.Ico 0 (2 * π)) := by
  intro s hs t ht h
  apply injOn_circleMap_of_abs_sub_le' (c := 0) (R := 1) one_ne_zero (by simp) hs ht
  apply Complex.ext
  · rw [circleMap_zero_re, circleMap_zero_re, one_mul, one_mul]
    exact congrArg (fun x : R2 ↦ x 0) h
  · rw [circleMap_zero_im, circleMap_zero_im, one_mul, one_mul]
    exact congrArg (fun x : R2 ↦ x 1) h

private noncomputable def unknot : ParametrizedKnot where
  curve := circle
  smooth := smooth_circle
  periodic t := by simp [circle]
  injOn := fun _ hs _ ht h ↦ simple_circle hs ht (congrArg plane h)
  immersion t := fun h ↦ regular_circle t (by rw [h]; rfl)

private lemma one_projection : Function.Injective unknot.toLink.projPoint := by
  intro a b h
  exact ParamPoint.ext (Subsingleton.elim _ _) (simple_circle a.ht b.ht h)

private noncomputable def roundDiagram : OrientedLinkDiagram 1 where
  link := unknot.toLink
  regular := {
    cuspFree := fun a ↦ regular_circle a.t
    finiteDouble := Set.finite_empty.subset fun _ ⟨_, _, h, h₁, h₂⟩ ↦
      (h (one_projection (h₁.trans h₂.symm))).elim
    noTriple := fun _ _ _ h _ ↦ Or.inl (one_projection h)
    transverse := fun _ _ h e ↦ (h (one_projection e)).elim }

example : roundDiagram.RegularIsotopy roundDiagram := by
  apply ((OrientedLinkDiagram.regularIsotopy_closure 1).2.1 _ _).mpr
  exact EqvGen.rel _ _ (.inl ⟨fun _ ↦ Homeomorph.refl _, fun _ ↦ OrderIso.refl _,
    rfl, continuous_snd, continuous_snd, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ Iff.rfl⟩)

-- Traverse a type II creation backwards and a type III slide forwards.
example {n : ℕ} {D E F : OrientedLinkDiagram n} (h : E.ReidemeisterII D)
    (k : E.ReidemeisterIII F) : D.RegularIsotopy F := by
  apply ((OrientedLinkDiagram.regularIsotopy_closure n).2.1 _ _).mpr
  exact .trans _ E _ (.symm _ _ (.rel _ _ (.inr (.inl h)))) (.rel _ _ (.inr (.inr k)))

-- In the crossing-count model a type II insertion adds two, not one. The equivalence
-- closure, which also allows deletions, still excludes a single curl.
example : ¬EqvGen (fun x y : ℕ ↦ x = y ∨ y = x + 2 ∨ x = y) 0 1 := by
  intro h
  have hle := (MathlibExt.regular_isotopy_move_closure (D := ℕ) Eq
    (fun x y ↦ y = x + 2) Eq).2
  have he : Equivalence (fun x y : ℕ ↦ x % 2 = y % 2) :=
    ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  have hn := hle.2 _ he (by intro x y hxy; omega) 0 1 ((hle.1 0 1).mpr h)
  exact (by decide : 0 % 2 ≠ 1 % (2 : ℕ)) hn
