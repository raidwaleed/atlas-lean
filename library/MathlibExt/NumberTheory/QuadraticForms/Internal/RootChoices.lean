/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.NeighbourChannels

/-!
# Selecting roots at several primes

A slot requires one root for a positive label or two distinct roots for a negative label.
Two equal coordinates encode a singleton. A partial request may fix just one of two
roots, notably the inverse direction after crossing to a neighbour.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

local notation "Vec3" => Fin 3 → ℤ

/- A pair of projective indices at a prime, arranged in nondecreasing order. -/
structure Pick where
  /- Prime at which incidence is required. -/
  p : ℕ
  /- Smaller label. -/
  a : ℕ
  /- Larger label, equal to the first for a singleton. -/
  b : ℕ

/- A vertex with several, possibly simultaneous, choices. -/
structure Tile where
  /- Form at which the choices are made. -/
  i : ℕ
  /- Chosen roots, one pair per slot. -/
  line : List Pick

/- The parameters fixed throughout a transfer argument. -/
structure TestCase where
  /- Checked diagram at the given ternary stage. -/
  D : Diagram
  /- The extension carrying the vector. -/
  A : Extension
  /- Desired norm. -/
  m : ℕ
  /- Fixed last coordinate. -/
  w : ℤ

namespace TestCase

/- Retain only points in transit: vectors of the required norm with even pairings that carry a
lift of the mark. After a move at two we ask for less, namely that they lie in the radical and
have the mark's order modulo the odd part of the determinant. -/
def atVertex (X : TestCase) (i : ℕ) (z : Vec3) : Prop := Transit X.A X.m X.w (X.D.form i) z

def stuck (X : TestCase) : Prop :=
  X.A.T = X.D.entry.stage.T ∧ X.A.uniqueMark X.w ∧ ¬ X.A.marked X.m X.w

theorem stuck.ne {X : TestCase} (h : X.stuck) {i : ℕ} {z : Vec3} (hz : X.atVertex i z) :
    X.D.form i ≠ X.D.entry.stage.T := by
  intro ht
  unfold atVertex at hz
  rw [ht, ← h.1] at hz
  exact h.2.2 (hz.finish h.2.1)

def accepts (s g : ℤ) : Prop :=
  if s.natAbs = 2 then (8 : ℤ) ∣ g - 1 ∨ (0 < s ∧ (4 : ℤ) ∣ g)
  else Pass s g

def validAt (X : TestCase) (s : ℤ) : Prop :=
  X.D.available s.natAbs ∧ accepts s (X.A.residual X.m X.w)

/- Every slot of a rule is available and the residual passes its test. Under `X.stuck`, `roots` then
supplies the labels that each slot asks for, at every point in transit. -/
def valid (X : TestCase) (r : List ℤ) : Prop := ∀ s ∈ r, X.validAt s

private theorem to_root {D : Diagram} {i p : ℕ} [Fact p.Prime] {z : Vec3}
    (ho : p ≠ 2) {t : Option (ZMod p)} (ht : (p : ℤ) ∣ (D.block i p).chart.line t ⬝ᵥ z) :
    D.root i z p (Block.index t) := by
  simp only [Diagram.root, ite_eq_right ho]
  cases t with
  | none => exact ⟨Nat.zero_le _, ht⟩
  | some u => exact ⟨u.val_lt, ht⟩

/- At least one permitted root, and another one if the slot calls for a pair. -/
private theorem roots {X : TestCase} (hx : X.stuck) {i : ℕ} {z : Vec3} (hz : X.atVertex i z)
    {s : ℤ} (hs : X.validAt s) :
    ∃ t, X.D.root i z s.natAbs t ∧
      (¬0 < s → ∃ u, X.D.root i z s.natAbs u ∧ t ≠ u) := by
  obtain ⟨⟨hp, hal, hv⟩, hpass⟩ := hs
  have hy := Transit.norm hz
  rw [hx.1] at hy
  unfold accepts at hpass
  by_cases ho : s.natAbs = 2
  · rw [ite_eq_left ho] at hpass hv
    obtain ⟨hc, q, ht⟩ := hv
    have hh := Diagram.two_roots hal hc ht.2.2.1 (hx.ne hz) hz.2.2.1 hy
    rw [ho]
    rcases hpass with hn | ⟨hs, hn⟩
    · obtain ⟨t, u, h1, h2, hne⟩ := hh.2 hn
      exact ⟨t, h1, fun _ => ⟨u, h2, hne⟩⟩
    · obtain ⟨t, h1⟩ := hh.1 hn
      exact ⟨t, h1, fun h => (h hs).elim⟩
  rw [ite_eq_right ho] at hpass hv
  obtain ⟨hn, a, hs⟩ := hpass
  let _ : Fact s.natAbs.Prime := ⟨hp⟩
  obtain ⟨he, hb⟩ := hv.2 i (hx.ne hz)
  have hchart := Block.chart_sound hb
  rw [he] at hchart
  have hs' : (s.natAbs : ℤ) ∣ X.A.residual X.m X.w - a ^ 2 := by simpa using hs
  obtain ⟨t, ht, hm⟩ := Chart.incident hchart ho hv.1 ⟨a, hs'⟩ hy
  refine ⟨_, to_root ho ht, fun hneg => ?_⟩
  have hnon : ¬(s.natAbs : ℤ) ∣ X.A.residual X.m X.w := by
    simpa using hn.resolve_left hneg
  obtain ⟨u, hu, hne⟩ := hm hnon
  exact ⟨_, to_root ho hu, fun h => hne (Block.index_injective h)⟩

/- A legal choice at a slot. Partial choices need not fill a two-root slot. -/
def chosen (X : TestCase) (i : ℕ) (z : Vec3) (full : Bool) (s : ℤ) (v : Pick) : Prop :=
  v.p = s.natAbs ∧ X.D.root i z v.p v.a ∧ X.D.root i z v.p v.b ∧ v.a ≤ v.b ∧
    (0 < s → v.a = v.b) ∧ (full = true → ¬0 < s → v.a ≠ v.b)

/- The choices have exactly the given slots and are all incident at the vector. -/
def fits (X : TestCase) (i : ℕ) (z : Vec3) (full : Bool) : List ℤ → List Pick → Prop :=
  List.Forall₂ (X.chosen i z full)

/- The encodings of the nonempty subsets of a pick. -/
def subsets (v : Pick) : List Pick :=
  if v.a = v.b then [v] else [v, ⟨v.p, v.a, v.a⟩, ⟨v.p, v.b, v.b⟩]

/- A list of partial words obtained by keeping at least one root per slot. -/
def relax : List Pick → List (List Pick)
  | [] => [[]]
  | v :: vs => (subsets v).flatMap fun a => (relax vs).map (a :: ·)

variable {X : TestCase} {i : ℕ} {z : Vec3} {r : List ℤ} {vs : List Pick}

private theorem complete_one (hx : X.stuck) (hz : X.atVertex i z) {s : ℤ} (hs : X.validAt s)
    {v : Pick} (h : X.chosen i z false s v) :
    ∃ u, X.chosen i z true s u ∧ v ∈ subsets u := by
  obtain ⟨p,a,b⟩ := v
  obtain ⟨he, ha, hb, hab, hpos, _⟩ := h
  change p = s.natAbs at he
  subst p
  by_cases hn : 0 < s ∨ a ≠ b
  · refine ⟨⟨s.natAbs,a,b⟩, ⟨rfl, ha, hb, hab, hpos, fun _ hneg => hn.resolve_left hneg⟩, ?_⟩
    by_cases heq : a = b <;> simp [subsets, heq]
  have hneg : ¬0 < s := fun h => hn (.inl h)
  have heq : a = b := by_contra fun h => hn (.inr h)
  subst b
  obtain ⟨t, ht, hmore⟩ := roots hx hz hs
  obtain ⟨u, hu, htu⟩ := hmore hneg
  have hh : ∃ b, X.D.root i z s.natAbs b ∧ a ≠ b := by
    by_cases h : a = t
    · exact ⟨u, hu, h ▸ htu⟩
    · exact ⟨t, ht, h⟩
  obtain ⟨b, hb, hne⟩ := hh
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨⟨s.natAbs,a,b⟩, ⟨rfl, ha, hb, h.le, fun h => (hneg h).elim, fun _ _ => h.ne⟩, ?_⟩
    simp [subsets, h.ne]
  · refine ⟨⟨s.natAbs,b,a⟩, ⟨rfl, hb, ha, h.le, fun h => (hneg h).elim, fun _ _ => h.ne⟩, ?_⟩
    simp [subsets, h.ne]

/- Complete all the specified roots, without losing the ones that were requested. -/
theorem complete (hx : X.stuck) (hz : X.atVertex i z) (hr : X.valid r)
    (h : X.fits i z false r vs) : ∃ ws, X.fits i z true r ws ∧ vs ∈ relax ws := by
  unfold fits at h
  induction h with
  | nil => exact ⟨[], .nil, List.mem_cons_self⟩
  | cons h _ ih =>
    obtain ⟨u, hu, hm⟩ := complete_one hx hz (hr _ List.mem_cons_self) h
    obtain ⟨ws, hw, hn⟩ := ih fun a ha => hr a (List.mem_cons_of_mem _ ha)
    exact ⟨u :: ws, .cons hu hw,
      List.mem_flatMap.mpr ⟨_, hm, List.mem_map.mpr ⟨_, hn, rfl⟩⟩⟩

/- Each point has a simultaneous choice. -/
theorem choose (hx : X.stuck) (hz : X.atVertex i z) (hr : X.valid r) :
    ∃ vs, X.fits i z true r vs := by
  have aux (ss : List ℤ) (hh : X.valid ss) : ∃ v, X.fits i z false ss v := by
    induction ss with
    | nil => exact ⟨[], .nil⟩
    | cons s ss ih =>
      obtain ⟨t, ht, _⟩ := roots hx hz (hh s List.mem_cons_self)
      obtain ⟨vs, hs⟩ := ih (fun a ha => hh a (List.mem_cons_of_mem _ ha))
      exact ⟨⟨s.natAbs,t,t⟩ :: vs, .cons ⟨rfl, ht, ht, le_rfl, fun _ => rfl, by simp⟩ hs⟩
  obtain ⟨v, hv⟩ := aux r hr
  obtain ⟨ws, hw, _⟩ := complete hx hz hr hv
  exact ⟨ws, hw⟩

end TestCase

end NumberTheory.QuadraticForms.Internal.Neighbour
