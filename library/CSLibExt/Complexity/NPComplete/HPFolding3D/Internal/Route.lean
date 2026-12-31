/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding3D.Internal.Word
import Mathlib.Tactic

/-!
# Paths in given parts of the cubic lattice

A route is a self-avoiding path whose sites lie in the cube exactly where a given word has a
hydrophobic residue, together with a region that contains the path. Routes in disjoint regions can
be joined.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal

/- A site, given by its three coordinates. -/
abbrev Point := ℤ × ℤ × ℤ

/- Neighbouring sites. -/
def Near (p q : Point) : Prop :=
  (p.1 - q.1).natAbs + (p.2.1 - q.2.1).natAbs + (p.2.2 - q.2.2).natAbs = 1

/- Whether a site lies in the cube of side `m`. -/
def inside (m : ℕ) (p : Point) : Bool :=
  decide (0 ≤ p.1 ∧ p.1 < m ∧ 0 ≤ p.2.1 ∧ p.2.1 < m ∧ 0 ≤ p.2.2 ∧ p.2.2 < m)

/- A path from `a` to `b` in the region `R` that realizes the word `w`. -/
def Route (m : ℕ) (w : List Bool) (a b : Point) (R : Point → Prop) : Prop :=
  ∃ l : List Point, l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain Near ∧ l.Nodup ∧
    (∀ p ∈ l, R p) ∧ l.map (inside m) = w

/- `t` comes after `s` on the way from `s` to `s'`. -/
def Between (s s' t : ℤ) : Prop := (s < t ∧ t ≤ s') ∨ (s' ≤ t ∧ t < s)

namespace Route

variable {m : ℕ} {w w' : List Bool} {a b c d : Point} {R S : Point → Prop}

theorem single (m : ℕ) (a : Point) (β : Bool) (h : inside m a = β) :
    Route m [β] a a (· = a) :=
  ⟨[a], rfl, rfl, .singleton _, List.nodup_singleton _, by simp, by simp [h]⟩

theorem mono (h : Route m w a b R) (hRS : ∀ p, R p → S p) : Route m w a b S := by
  obtain ⟨l, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  exact ⟨l, h₁, h₂, h₃, h₄, fun p hp => hRS p (h₅ p hp), h₆⟩

/- Routes in disjoint regions can be joined. -/
theorem append (h : Route m w a b R) (h' : Route m w' c d S) (hbc : Near b c)
    (hRS : ∀ p, R p → S p → False) : Route m (w ++ w') a d (fun p => R p ∨ S p) := by
  obtain ⟨l, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  obtain ⟨l', h₁', h₂', h₃', h₄', h₅', h₆'⟩ := h'
  refine ⟨l ++ l', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_append, h₁]; rfl
  · rw [List.getLast?_append, h₂']; rfl
  · refine List.isChain_append.mpr ⟨h₃, h₃', fun x hx y hy => ?_⟩
    rw [h₂] at hx
    rw [h₁'] at hy
    cases hx
    cases hy
    exact hbc
  · exact List.nodup_append.mpr ⟨h₄, h₄', fun x hx y hy hxy =>
      hRS x (h₅ x hx) (hxy ▸ h₅' y hy)⟩
  · intro p hp
    exact (List.mem_append.mp hp).imp (h₅ p) (h₅' p)
  · rw [List.map_append, h₆, h₆']

/- A route can be read backwards. -/
theorem reverse (h : Route m w a b R) : Route m w.reverse b a R := by
  obtain ⟨l, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨l.reverse, by rw [List.head?_reverse, h₂], by rw [List.getLast?_reverse, h₁], ?_,
    List.nodup_reverse.mpr h₄, fun p hp => h₅ p (List.mem_reverse.mp hp), by
      rw [List.map_reverse, h₆]⟩
  refine List.isChain_reverse.mpr (h₃.imp fun p q hpq => ?_)
  unfold Near at *
  omega

/- The image of a route under a motion of the lattice. -/
theorem map (h : Route m w a b R) (g : Point → Point) (hg : Function.Injective g)
    (hn : ∀ p q, Near p q → Near (g p) (g q)) (hi : ∀ p, R p → inside m (g p) = inside m p)
    (hRS : ∀ p, R p → S (g p)) : Route m w (g a) (g b) S := by
  obtain ⟨l, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨l.map g, by rw [List.head?_map, h₁]; rfl, by rw [List.getLast?_map, h₂]; rfl,
    (List.isChain_map g).mpr (h₃.imp hn), h₄.map hg, fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hRS q (h₅ q hq)
  · rw [List.map_map, ← h₆]
    exact List.map_congr_left fun p hp => hi p (h₅ p hp)

/- One more site. -/
theorem snoc (h : Route m w a b R) (β : Bool) (hbc : Near b c) (hc : inside m c = β)
    (hRc : ¬R c) : Route m (w ++ [β]) a c (fun p => R p ∨ p = c) :=
  h.append (single m c β hc) hbc fun _ hp hpc => hRc (hpc ▸ hp)

/- A straight leg in the direction of the first coordinate. -/
theorem goX {x y z : ℤ} (h : Route m w a (x, y, z) R) (β : Bool) (x' : ℤ) {n : ℕ}
    (hn : n = (x' - x).natAbs)
    (hi : ∀ t, Between x x' t → inside m (t, y, z) = β ∧ ¬R (t, y, z)) :
    Route m (w ++ List.replicate n β) a (x', y, z)
      (fun p => R p ∨ Between x x' p.1 ∧ p.2.1 = y ∧ p.2.2 = z) := by
  induction n generalizing x' with
  | zero =>
    obtain rfl : x' = x := by omega
    simpa using h.mono fun p hp => Or.inl hp
  | succ n ih =>
    have hpos : x < x' ∨ x' < x := by omega
    obtain ⟨x'', hx''⟩ : ∃ x'', (x < x' ∧ x'' = x' - 1) ∨ (x' < x ∧ x'' = x' + 1) := by
      rcases hpos with h | h
      exacts [⟨_, .inl ⟨h, rfl⟩⟩, ⟨_, .inr ⟨h, rfl⟩⟩]
    unfold Between at *
    have := ih x'' (by omega) fun t ht => hi t (by omega)
    rw [List.replicate_succ', ← List.append_assoc]
    refine (this.snoc (c := (x', y, z)) β ?_ (hi x' (by omega)).1 ?_).mono ?_
    · unfold Near; dsimp only; omega
    · rintro (k | ⟨k, -⟩)
      · exact (hi x' (by omega)).2 k
      · dsimp only at k; omega
    · rintro ⟨p₁, p₂, p₃⟩ ((k | ⟨k₁, k₂⟩) | k)
      · exact .inl k
      · exact .inr ⟨by dsimp only at *; omega, k₂⟩
      · simp only [Prod.mk.injEq] at k
        exact .inr ⟨by dsimp only; omega, k.2⟩

/- A straight leg in the direction of the second coordinate. -/
theorem goY {x y z : ℤ} (h : Route m w a (x, y, z) R) (β : Bool) (y' : ℤ) {n : ℕ}
    (hn : n = (y' - y).natAbs)
    (hi : ∀ t, Between y y' t → inside m (x, t, z) = β ∧ ¬R (x, t, z)) :
    Route m (w ++ List.replicate n β) a (x, y', z)
      (fun p => R p ∨ p.1 = x ∧ Between y y' p.2.1 ∧ p.2.2 = z) := by
  let g (p : Point) : Point := (p.2.1, p.1, p.2.2)
  have hg (p) : g (g p) = p := rfl
  have near (p q) (h : Near p q) : Near (g p) (g q) := by
    unfold Near at *; simp only [g]; omega
  have hin (p) : inside m (g p) = inside m p := by
    simp only [inside, g, decide_eq_decide]; omega
  have := (h.map (S := R ∘ g) g (fun p q e => by simpa only [hg] using congrArg g e) near
    (fun p _ => hin p) fun p hp => by simpa only [Function.comp, hg] using hp).goX (x := y) β y' hn
    fun t ht => ⟨(hin (x, t, z)).trans (hi t ht).1, (hi t ht).2⟩
  exact this.map g (fun p q e => by simpa only [hg] using congrArg g e) near (fun p _ => hin p)
    fun p hp => hp.imp_right fun k => ⟨k.2.1, k.1, k.2.2⟩

/- A straight leg in the direction of the third coordinate. -/
theorem goZ {x y z : ℤ} (h : Route m w a (x, y, z) R) (β : Bool) (z' : ℤ) {n : ℕ}
    (hn : n = (z' - z).natAbs)
    (hi : ∀ t, Between z z' t → inside m (x, y, t) = β ∧ ¬R (x, y, t)) :
    Route m (w ++ List.replicate n β) a (x, y, z')
      (fun p => R p ∨ p.1 = x ∧ p.2.1 = y ∧ Between z z' p.2.2) := by
  let g (p : Point) : Point := (p.2.2, p.2.1, p.1)
  have hg (p) : g (g p) = p := rfl
  have near (p q) (h : Near p q) : Near (g p) (g q) := by
    unfold Near at *; simp only [g]; omega
  have hin (p) : inside m (g p) = inside m p := by
    simp only [inside, g, decide_eq_decide]; omega
  have := (h.map (S := R ∘ g) g (fun p q e => by simpa only [hg] using congrArg g e) near
    (fun p _ => hin p) fun p hp => by simpa only [Function.comp, hg] using hp).goX (x := z) β z' hn
    fun t ht => ⟨(hin (x, y, t)).trans (hi t ht).1, (hi t ht).2⟩
  exact this.map g (fun p q e => by simpa only [hg] using congrArg g e) near (fun p _ => hin p)
    fun p hp => hp.imp_right fun k => ⟨k.2.2, k.2.1, k.1⟩

/- A route for the whole word is a folding. -/
theorem traces (h : Route m w a b R) : ∃ F, Traces m w F := by
  obtain ⟨l, -, -, h₃, h₄, -, rfl⟩ := h
  let site (p : Point) : StatMech.Lattice.Site 3 := ![p.1, p.2.1, p.2.2]
  have hF (i) (hi : i < (l.map (inside m)).length) :
      site (l.getD i 0) = site (l[i]'(by simpa using hi)) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  have hs : Function.Injective site := fun p q e =>
    Prod.ext (congrFun e 0) (Prod.ext (congrFun e 1) (congrFun e 2))
  refine ⟨fun i => site (l.getD i 0), fun i hi => ?_, fun i j hi hj e => ?_, fun i hi => ?_⟩
  · rw [hF _ hi, hF i (by omega), StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_three]
    exact List.isChain_iff_getElem.mp h₃ i (by simpa using hi)
  · rw [hF _ hi, hF _ hj] at e
    exact (List.Nodup.getElem_inj_iff h₄).mp (hs e)
  · rw [hF _ hi, List.getD_eq_getElem _ _ hi, List.getElem_map]
    simp only [inside, decide_eq_true_eq, InCube, Fin.forall_fin_succ, site]
    simp
    omega

end Route

end MetaMathlibExt.Complexity.NPComplete.HPFolding3D.Internal
