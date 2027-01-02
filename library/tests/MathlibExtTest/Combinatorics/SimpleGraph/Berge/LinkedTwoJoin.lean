/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.Berge.LinkedTwoJoin
import MathlibExt.Combinatorics.SimpleGraph.Berge.OuterPath

/-! # Tests for two-joins

In `HasTwoJoin` each side has at least three vertices, and it is not a path with two edges whose
ends are the two attachment sets, one vertex each. The paper on the strong perfect graph theorem has
another condition in its place: if both attachment sets of a side are single vertices and the side
is a path between them, then this path has at least three edges. This file writes out the definition
of the paper and shows that the two agree. -/

namespace MathlibExtTest.BergeLinkedTwoJoin

open SimpleGraph SimpleGraph.Berge SimpleGraph.Berge.Internal

variable {V : Type*} {G : SimpleGraph V}

/-- The conditions of the paper on one side `X` with the attachment sets `A` and `B`: they are
disjoint and not empty, every component of the side meets both, and if they are single vertices and
the side is a path between them, this path has at least three edges. -/
private structure Side (G : SimpleGraph V) (X A B : Set V) : Prop where
  subA : A ⊆ X
  subB : B ⊆ X
  disj : Disjoint A B
  liveA : A.Nonempty
  liveB : B.Nonempty
  meet : ∀ K : (G.induce X).ConnectedComponent, (∃ x ∈ K, (x : V) ∈ A) ∧ ∃ x ∈ K, (x : V) ∈ B
  long : ∀ a b, A = {a} → B = {b} → ∀ (n : ℕ) (p : pathGraph (n + 1) ≃g G.induce X),
    (p 0 : V) = a → (p (Fin.last n) : V) = b → 3 ≤ n

/-- The two-join as the paper defines it. -/
private def Printed (G : SimpleGraph V) : Prop :=
  ∃ X₁ X₂ A₁ A₂ B₁ B₂ : Set V, IsCompl X₁ X₂ ∧ Side G X₁ A₁ B₁ ∧ Side G X₂ A₂ B₂ ∧
    (∀ x ∈ A₁, ∀ y ∈ A₂, G.Adj x y) ∧ (∀ x ∈ B₁, ∀ y ∈ B₂, G.Adj x y) ∧
      ∀ x ∈ X₁, ∀ y ∈ X₂, G.Adj x y → x ∈ A₁ ∧ y ∈ A₂ ∨ x ∈ B₁ ∧ y ∈ B₂

/-- A side of a `HasTwoJoin` satisfies the conditions of the paper. -/
private theorem side_of_wing (X : Wing V) (l : X.Linked G) (s : ¬X.Short G) :
    Side G X.zone (X.port true) (X.port false) where
  subA := X.sub true
  subB := X.sub false
  disj := Set.disjoint_left.mpr fun x hx hy => by simpa using X.unique hx hy
  liveA := X.live true
  liveB := X.live false
  meet K := ⟨l K true, l K false⟩
  long a b ha hb n p p0 pn := by
    have onto (z : V) (hz : z ∈ X.zone) : ∃ i, (p i : V) = z := by
      obtain ⟨i, hi⟩ := p.surjective ⟨z, hz⟩
      exact ⟨i, by rw [hi]⟩
    have ab : a ≠ b := fun e => by
      have h₁ : a ∈ X.port true := by rw [ha]; rfl
      have h₂ : a ∈ X.port false := by rw [hb, e]; rfl
      simpa using X.unique h₁ h₂
    have adj (i j : Fin (n + 1)) : G.Adj (p i) (p j) ↔ (pathGraph (n + 1)).Adj i j :=
      p.map_rel_iff
    by_contra! small
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · exact ab (p0.symm.trans pn)
    · -- a path with one edge has only two vertices
      obtain ⟨z, hz, za, zb⟩ := X.large a b
      obtain ⟨i, rfl⟩ := onto z hz
      fin_cases i
      · exact za p0
      · exact zb pn
    · refine s ⟨a, p 1, b, ?_, ha, hb, ?_, ?_, ?_⟩
      · ext z
        constructor
        · intro hz
          obtain ⟨i, rfl⟩ := onto z hz
          fin_cases i
          · exact .inl p0
          · exact .inr (.inl rfl)
          · exact .inr (.inr pn)
        · rintro (rfl | rfl | rfl)
          · rw [← p0]; exact (p 0).2
          · exact (p 1).2
          · rw [← pn]; exact (p _).2
      · rw [← p0]; exact (adj 0 1).mpr (by simp [pathGraph_adj])
      · rw [← pn]; exact (adj 1 _).mpr (by simp [pathGraph_adj])
      · rw [← p0, ← pn]; exact fun e => by simpa [pathGraph_adj] using (adj 0 _).mp e

/-- A set whose vertices are listed by an induced path induces a path graph. -/
private theorem exists_iso {X : Set V} {w : ℕ → V} {n : ℕ} (h : InducedSeq G w n)
    (all : ∀ x, x ∈ X ↔ ∃ i ≤ n, w i = x) :
    ∃ p : pathGraph (n + 1) ≃g G.induce X, (p 0 : V) = w 0 ∧ (p (Fin.last n) : V) = w n := by
  let f (i : Fin (n + 1)) : X := ⟨w i, (all _).mpr ⟨i, by omega, rfl⟩⟩
  have inj : Function.Injective f := fun i j e =>
    Fin.ext (h.inj (by omega) (by omega) (congrArg Subtype.val e))
  have sur : Function.Surjective f := fun ⟨x, hx⟩ => by
    obtain ⟨i, hi, rfl⟩ := (all x).mp hx
    exact ⟨⟨i, by omega⟩, rfl⟩
  refine ⟨⟨Equiv.ofBijective f ⟨inj, sur⟩, fun {i j} => ?_⟩, rfl, rfl⟩
  change G.Adj (w i) (w j) ↔ _
  rw [h.adj_iff (by omega) (by omega), pathGraph_adj]
  omega

/-- The conditions of the paper on a side give a side of a `HasTwoJoin`. -/
private theorem wing_of_side {X A B : Set V} (h : Side G X A B) :
    ∃ W : Wing V, W.zone = X ∧ W.port true = A ∧ W.port false = B ∧ W.Linked G ∧ ¬W.Short G := by
  obtain ⟨a, ha⟩ := h.liveA
  obtain ⟨b, hb⟩ := h.liveB
  have ab : a ≠ b := fun e => Set.disjoint_left.mp h.disj ha (by rw [e]; exact hb)
  have large : ∀ c d : V, ∃ z ∈ X, z ≠ c ∧ z ≠ d := by
    by_contra! small
    obtain ⟨c, d, small⟩ := small
    -- the side consists of `a` and `b`
    have two : ∀ z ∈ X, z = a ∨ z = b := by
      intro z hz
      have hz := small z hz
      have hA := small a (h.subA ha)
      have hB := small b (h.subB hb)
      by_cases zc : z = c <;> by_cases ac : a = c <;> by_cases bc : b = c <;>
        simp_all
    have oneA : A = {a} := by
      ext z
      refine ⟨fun hz => (two z (h.subA hz)).resolve_right fun e =>
        Set.disjoint_left.mp h.disj hz (by rw [e]; exact hb), ?_⟩
      rintro rfl; exact ha
    have oneB : B = {b} := by
      ext z
      refine ⟨fun hz => (two z (h.subB hz)).resolve_left fun e =>
        Set.disjoint_left.mp h.disj (by rw [e]; exact ha) hz, ?_⟩
      rintro rfl; exact hb
    -- both are in one component, so they are adjacent
    have e : G.Adj a b := by
      obtain ⟨-, ⟨y, hy⟩, k, hk⟩ :=
        h.meet ((G.induce X).connectedComponentMk ⟨a, h.subA ha⟩)
      have hk : y = b := by rw [oneB] at hk; exact hk
      subst hk
      obtain ⟨p⟩ := ConnectedComponent.exact k
      cases p.reverse with
      | nil => exact (ab rfl).elim
      | cons e _ =>
        rename_i v _
        have e : G.Adj a v := e
        rcases two v v.2 with q | q
        · exact (e.ne q.symm).elim
        · rwa [q] at e
    obtain ⟨p, p0, pn⟩ := exists_iso (X := X) (w := fun i => if i = 0 then a else b) (n := 1)
      (fun i j ij j1 => by
        obtain rfl : i = 0 := by omega
        obtain rfl : j = 1 := by omega
        exact ⟨ab, iff_of_true e rfl⟩) fun x => by
        constructor
        · intro hx
          rcases two x hx with rfl | rfl
          exacts [⟨0, by omega, rfl⟩, ⟨1, le_rfl, rfl⟩]
        · rintro ⟨i, -, rfl⟩
          by_cases i0 : i = 0
          · simpa [i0] using h.subA ha
          · simpa [i0] using h.subB hb
    have := h.long a b oneA oneB 1 p p0 pn
    omega
  refine ⟨⟨X, fun i => if i then A else B, ?_, ?_, ?_, large⟩, rfl, rfl, rfl, ?_, ?_⟩
  · rintro (_ | _); exacts [h.subB, h.subA]
  · rintro (_ | _); exacts [h.liveB, h.liveA]
  · rintro x (_ | _) (_ | _) hx hy
    exacts [rfl, (Set.disjoint_left.mp h.disj hy hx).elim,
      (Set.disjoint_left.mp h.disj hx hy).elim, rfl]
  · rintro K (_ | _); exacts [(h.meet K).2, (h.meet K).1]
  · rintro ⟨a, m, b, zone, pa, pb, am, mb, nab⟩
    have pa : A = {a} := pa
    have pb : B = {b} := pb
    have zone : X = {a, m, b} := zone
    have ab : a ≠ b := fun e => Set.disjoint_left.mp h.disj (by rw [pa]; rfl : a ∈ A)
      (by rw [pb, e]; rfl)
    obtain ⟨p, p0, pn⟩ := exists_iso (X := X) (n := 2) (inducedSeq_two am mb ab nab) fun x => by
      rw [zone]
      constructor
      · rintro (rfl | rfl | rfl)
        exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, le_rfl, rfl⟩]
      · rintro ⟨i, hi, rfl⟩
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
    have := h.long a b pa pb 2 p p0 pn
    omega

/-- **The two definitions agree.** -/
example : HasTwoJoin G ↔ Printed G := by
  constructor
  · rintro ⟨X, Y, s, ⟨lX, lY⟩, sX, sY⟩
    refine ⟨X.zone, Y.zone, X.port true, Y.port true, X.port false, Y.port false, ?_,
      side_of_wing X lX sX, side_of_wing Y lY sY, fun x hx y hy => ?_, fun x hx y hy => ?_,
      fun x hx y hy e => ?_⟩
    · rw [show Y.zone = X.zoneᶜ from Set.ext fun x => by
        rw [Set.mem_compl_iff, s.partition]; exact not_not.symm]
      exact isCompl_compl
    · exact (s.cross (X.sub _ hx) (Y.sub _ hy)).mpr ⟨true, hx, hy⟩
    · exact (s.cross (X.sub _ hx) (Y.sub _ hy)).mpr ⟨false, hx, hy⟩
    · obtain ⟨_ | _, h⟩ := (s.cross hx hy).mp e
      exacts [.inr h, .inl h]
  · rintro ⟨X₁, X₂, A₁, A₂, B₁, B₂, c, h₁, h₂, joinA, joinB, only⟩
    obtain ⟨X, zX, tX, fX, lX, sX⟩ := wing_of_side h₁
    obtain ⟨Y, zY, tY, fY, lY, sY⟩ := wing_of_side h₂
    refine ⟨X, Y, ⟨fun x => ?_, fun {x y} hx hy => ?_⟩, ⟨lX, lY⟩, sX, sY⟩
    · rw [zX, zY, ← c.compl_eq, Set.mem_compl_iff, not_not]
    · rw [zX] at hx
      rw [zY] at hy
      constructor
      · intro e
        rcases only x hx y hy e with h | h
        exacts [⟨true, by rw [tX, tY]; exact h⟩, ⟨false, by rw [fX, fY]; exact h⟩]
      · rintro ⟨_ | _, h⟩
        · rw [fX, fY] at h; exact joinB x h.1 y h.2
        · rw [tX, tY] at h; exact joinA x h.1 y h.2

end MathlibExtTest.BergeLinkedTwoJoin
