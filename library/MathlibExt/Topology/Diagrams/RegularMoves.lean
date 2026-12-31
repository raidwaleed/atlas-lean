/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Knot.OrientedLinkDiagram
public import Mathlib.Logic.Relation
public import Mathlib.Topology.UnitInterval

/-!
# Regular isotopy of oriented link diagrams

We use the regular projections of labelled smooth links. A change of parameter on a
component preserves its direction. In a disk the order of the local strands in height
specifies the crossing data. Only planar isotopy and the second and third Reidemeister
moves generate regular isotopy.
-/

open Relation
open scoped Topology ContDiff

namespace MathlibExt

/-- For any carrier and three generating relations, finite chains of forward or backward
steps, including chains of length zero, form the least equivalence relation containing
the three generators. The generators themselves need not be symmetric. -/
public theorem regular_isotopy_move_closure {D : Type*} (planar II III : D → D → Prop) :
    let move := fun x y ↦ planar x y ∨ II x y ∨ III x y
    let reg := fun x y ↦ ∃ n : ℕ, ∃ p : ℕ → D, p 0 = x ∧ p n = y ∧
      ∀ j < n, move (p j) (p (j + 1)) ∨ move (p (j + 1)) (p j)
    Equivalence reg ∧ (∀ x y, reg x y ↔ EqvGen move x y) ∧
      ∀ R : D → D → Prop, Equivalence R → (∀ x y, move x y → R x y) → ∀ x y, reg x y → R x y := by
  intro move reg
  have he : reg = EqvGen move := by
    rw [← EqvGen.reflTransGen_symmGen]
    funext x y
    apply propext
    constructor
    · rintro ⟨n, p, rfl, rfl, hp⟩
      induction n with
      | zero => exact .refl
      | succ n ih => exact (ih fun j hj ↦ hp j (Nat.lt_succ_of_lt hj)).tail (hp n n.lt_succ_self)
    · intro h
      induction h using ReflTransGen.head_induction_on with
      | refl => exact ⟨0, fun _ ↦ y, rfl, rfl, by simp⟩
      | @head a c step _ ih =>
        obtain ⟨n, p, hp, hn, hs⟩ := ih
        let f : ℕ → D := fun j ↦ Nat.casesOn j a p
        refine ⟨n + 1, f, rfl, hn, ?_⟩
        rintro (_ | j) hj
        · change SymmGen move a (p 0)
          rwa [hp]
        · exact hs j (Nat.lt_of_succ_lt_succ hj)
  rw [he]
  refine ⟨EqvGen.is_equivalence move, fun _ _ ↦ Iff.rfl, fun R hR h ↦ ?_⟩
  have : IsEquiv D R := hR.isEquiv
  exact EqvGen.eqvGen_le h

open Geometry.Euclidean.Ropelength (R3)
open Topology.Knot.Euclidean Topology.Knot.RegularProjection

namespace Topology.Knot.OrientedLinkDiagram

variable {n : ℕ} (D E : OrientedLinkDiagram n)

/-- A planar isotopy starts at the identity, with jointly continuous forward and inverse
maps. At the final time it carries each component to the same labelled component, up to
an increasing lift of a circle homeomorphism, and preserves the over-strand at every
crossing. Starting at the identity fixes the orientation of the plane. -/
@[expose] public def PlanarIsotopy : Prop :=
  ∃ (h : unitInterval → R2 ≃ₜ R2) (σ : Fin n → ℝ ≃o ℝ),
    h 0 = Homeomorph.refl _ ∧ Continuous (fun p : unitInterval × R2 ↦ h p.1 p.2) ∧
    Continuous (fun p : unitInterval × R2 ↦ (h p.1).symm p.2) ∧
    (∀ i t, σ i (t + 2 * Real.pi) = σ i t + 2 * Real.pi) ∧
    (∀ i t, h 1 (D.link.projCurve i t) = E.link.projCurve i (σ i t)) ∧
    ∀ i j s t, D.link.projCurve i s = D.link.projCurve j t →
      (height ((D.link.component i).curve s) < height ((D.link.component j).curve t) ↔
        height ((E.link.component i).curve (σ i s)) < height ((E.link.component j).curve (σ j t)))

/-- Replace exactly `k` oriented simple arcs according to `pattern` in a smooth disk,
written in coordinates `φ` as the closed unit disk. The labelled parameter intervals
are shared after smooth increasing reparametrization and are read modulo a full turn.
The arcs have distinct transverse endpoints and agree in projection near them. The
outside projection and its crossing order are unchanged. -/
@[expose] public def DiskReplacement {k : ℕ}
    (pattern : (Fin k → ℝ → R3) → (Fin k → ℝ → R3) → Prop) : Prop :=
  ∃ (φ : R2 ≃ₜ R2) (σ : Fin n → CircleReparam) (label : Fin k → Fin n)
      (start len : Fin k → ℝ),
    let before := fun i ↦ (D.link.component i).curve
    let after := fun i t ↦ (E.link.component i).curve ((σ i).f t)
    let time := fun a u ↦ start a + u * len a
    let arc := fun (L : Fin n → ℝ → R3) a u ↦ L (label a) (time a u)
    let radius := fun x ↦ ‖φ (plane x)‖ ^ 2
    let inside := fun i t ↦ ∃ a, label a = i ∧ ∃ u ∈ Set.Icc (0 : ℝ) 1,
      ∃ m : ℤ, t = time a u + m * (2 * Real.pi)
    let localArcs := fun (L : Fin n → ℝ → R3) ↦
      (∀ i t, radius (L i t) ≤ 1 ↔ inside i t) ∧
      Function.Injective (fun p : Fin k × Bool ↦ plane (arc L p.1 (if p.2 then 1 else 0))) ∧
      ∀ a, Set.InjOn (plane ∘ arc L a) (Set.Icc 0 1) ∧
        (∀ u ∈ Set.Ioo (0 : ℝ) 1, radius (arc L a u) < 1) ∧
        ∀ u ∈ ({0, 1} : Set ℝ), radius (arc L a u) = 1 ∧ deriv (radius ∘ arc L a) u ≠ 0
    ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ φ.symm ∧ (∀ a, 0 < len a) ∧
    localArcs before ∧ localArcs after ∧
    (∀ a, ∀ u ∈ ({0, 1} : Set ℝ), plane ∘ arc before a =ᶠ[𝓝 u] plane ∘ arc after a) ∧
    (∀ i t, ¬inside i t → plane (before i t) = plane (after i t)) ∧
    (∀ i j s t, ¬inside i s → plane (before i s) = plane (before j t) →
      (height (before i s) < height (before j t) ↔ height (after i s) < height (after j t))) ∧
    pattern (arc before) (arc after)

/-- Pairs of parameters at which two projected arcs meet, on their unit intervals. -/
@[expose] public def meetings (a b : ℝ → R3) : Set (unitInterval × unitInterval) :=
  {p | plane (a p.1) = plane (b p.2)}

/-- Oriented type II, in the direction creating a bigon. Two initially disjoint arcs
cross twice after replacement, with arc zero over arc one at both crossings. -/
@[expose] public def ReidemeisterII : Prop :=
  DiskReplacement D E (k := 2) fun f g ↦
    meetings (f 0) (f 1) = ∅ ∧ (meetings (g 0) (g 1)).ncard = 2 ∧
    ∀ p ∈ meetings (g 0) (g 1), height (g 1 p.2) < height (g 0 p.1)

/-- Oriented type III. Label the arcs from top to bottom. On both sides each pair
meets once with this height order. The two encounters on each arc exchange order.
Only these three simple arcs meet the disk, so the triangle contains no other strands. -/
@[expose] public def ReidemeisterIII : Prop :=
  DiskReplacement D E (k := 3) fun f g ↦
    let crosses := fun (a b : ℝ → R3) (p : unitInterval × unitInterval) ↦
      meetings a b = {p} ∧ height (b p.2) < height (a p.1)
    let triangle := fun (h : Fin 3 → ℝ → R3) p q r ↦
      crosses (h 0) (h 1) p ∧ crosses (h 0) (h 2) q ∧ crosses (h 1) (h 2) r
    ∃ p q r p' q' r', triangle f p q r ∧ triangle g p' q' r' ∧
      (p.1 < q.1 ↔ q'.1 < p'.1) ∧ (p.2 < r.1 ↔ r'.1 < p'.2) ∧ (q.2 < r.2 ↔ r'.2 < q'.2)

/-- Regular isotopy of two regular oriented diagrams with `n` labelled components is a
finite chain of planar isotopies and oriented moves II and III, each allowed in either
direction. A chain may be empty. Type I is not a generator. -/
@[expose] public def RegularIsotopy : Prop :=
  let step := fun X Y : OrientedLinkDiagram n ↦
    X.PlanarIsotopy Y ∨ X.ReidemeisterII Y ∨ X.ReidemeisterIII Y
  ∃ m : ℕ, ∃ p : ℕ → OrientedLinkDiagram n, p 0 = D ∧ p m = E ∧
    ∀ j < m, step (p j) (p (j + 1)) ∨ step (p (j + 1)) (p j)

/-- On regular oriented diagrams with `n` labelled components, regular isotopy is the
least equivalence relation generated by planar isotopy and oriented moves II and III. -/
public theorem regularIsotopy_closure (n : ℕ) :
    let step := fun X Y : OrientedLinkDiagram n ↦
      X.PlanarIsotopy Y ∨ X.ReidemeisterII Y ∨ X.ReidemeisterIII Y
    Equivalence (RegularIsotopy (n := n)) ∧
      (∀ X Y, X.RegularIsotopy Y ↔ EqvGen step X Y) ∧
      ∀ R : OrientedLinkDiagram n → OrientedLinkDiagram n → Prop, Equivalence R →
        (∀ X Y, step X Y → R X Y) → ∀ X Y, X.RegularIsotopy Y → R X Y :=
  regular_isotopy_move_closure PlanarIsotopy ReidemeisterII ReidemeisterIII

end Topology.Knot.OrientedLinkDiagram

end MathlibExt
