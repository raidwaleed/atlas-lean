/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.PeriodicMask
public import MathlibExt.NumberTheory.QuadraticForms.Internal.RootChoices

/-!
# A conservative index for simultaneous root requests

A table must answer every request obtained from one of its rows by forgetting some
second roots. It need not recognise non-members correctly. In particular, collisions
in the bit index can prevent a deletion but cannot remove a genuine choice.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

namespace Tile

/- A numerical fingerprint of a vertex and the sequence of its chosen roots. -/
def code (t : Tile) : ℕ := t.line.foldl (fun n v => 4096 * n + 64 * v.a + v.b) t.i

/- A bit at the residue of a fingerprint. -/
def bit (n : ℕ) (t : Tile) : ℕ := 1 <<< (t.code % n)

/- The union of the bit indices for a list of keys. -/
def mask (n : ℕ) : List Tile → ℕ := Mask.union (bit n)

/- All the queries implied by a tile. -/
def partials (t : Tile) : List Tile := (TestCase.relax t.line).map fun vs => ⟨t.i,vs⟩

/- Two bit lookups, using different moduli. The moduli need not be coprime. -/
def lookup (n : ℕ) (ts : List Tile) : Tile → Bool :=
  let keys := ts.flatMap partials
  let a := mask n keys
  let b := mask (n+22) keys
  fun t => a.testBit (t.code % n) && b.testBit (t.code % (n+22))

private theorem bit_mem (n : ℕ) {t : Tile} {ts : List Tile} (h : t ∈ ts) :
    (mask n ts).testBit (t.code % n) = true := by
  unfold mask
  induction ts with
  | nil => exact (List.not_mem_nil h).elim
  | cons u us ih =>
    rw [Mask.union, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · left; simp [bit, Nat.testBit_shiftLeft]
    · exact Or.inr (ih h)

/- The bit lookups include every partial request from each of the recorded rows. -/
private theorem lookup_mem (n : ℕ) {i : ℕ} {vs ws : List Pick} {ts : List Tile}
    (h : Tile.mk i vs ∈ ts) (hp : ws ∈ TestCase.relax vs) : lookup n ts ⟨i, ws⟩ = true := by
  have hm : Tile.mk i ws ∈ ts.flatMap partials :=
    List.mem_flatMap.mpr ⟨_, h, List.mem_map.mpr ⟨ws, hp, rfl⟩⟩
  simp only [lookup, bit_mem n hm, bit_mem (n+22) hm, Bool.and_true]

end Tile

namespace TestCase

local notation "Vec3" => Fin 3 → ℤ

/- A list over-approximating all simultaneous choices of the indicated shape. -/
def contains (X : TestCase) (r : List ℤ) (ts : List Tile) : Prop :=
  ∀ i z, X.atVertex i z → ∀ vs, X.fits i z true r vs → Tile.mk i vs ∈ ts

/- A lookup sufficient to rule out a partial word by a negative answer. -/
def answers (X : TestCase) (r : List ℤ) (table : Tile → Bool) : Prop :=
  ∀ i z, X.atVertex i z → ∀ vs, X.fits i z false r vs → table ⟨i, vs⟩ = true

/- An over-approximation of all full choices answers every real partial request. -/
theorem contains.answers_of {X : TestCase} {r : List ℤ} {ts : List Tile}
    (h : X.contains r ts) (hx : X.stuck) (hr : X.valid r) (n : ℕ) :
    X.answers r (Tile.lookup n ts) := by
  intro i z hz vs hv
  obtain ⟨ws, hw, hm⟩ := complete hx hz hr hv
  exact Tile.lookup_mem n (h i z hz ws hw) hm

end TestCase

namespace Channel

/- Move both requested labels, sorting their new indices. Use just the reverse at the
moving prime, even if the slot will be filled with two labels. -/
def movePick (H : Channel) (t back : ℕ) (v : Pick) : Pick :=
  if v.p = H.prime then ⟨v.p, back, back⟩ else
    let f := (H.sub t v.p).image v.p
    let a := f v.a
    let b := f v.b
    ⟨v.p, min a b, max a b⟩

/- The channel must describe every side prime occurring in a query. -/
def supports (H : Channel) (vs : List Pick) : Bool :=
  vs.all fun v => v.p == H.prime || H.side.contains v.p

private theorem moved {H : Channel} {X : TestCase} {z u : Fin 3 → ℤ} {i t b : ℕ}
    (hb : X.D.root i u H.prime b)
    (hs : ∀ q ∈ H.side, q.Prime → ∀ a, X.D.root H.src z q a →
      X.D.root i u q ((H.sub t q).image q a)) {s : ℤ} (hq : X.validAt s)
    {v : Pick} (hv : X.chosen H.src z true s v) (hc : v.p = H.prime ∨ v.p ∈ H.side) :
    X.chosen i u false s (H.movePick t b v) := by
  obtain ⟨he, ha, hb', _, hpos, _⟩ := hv
  unfold movePick
  split
  next h =>
    rw [← h] at hb
    exact ⟨he, hb, hb, le_rfl, fun _ => rfl, by simp⟩
  next h =>
    have hprime : v.p.Prime := he.symm ▸ hq.1.1
    have h1 := hs v.p (hc.resolve_left h) hprime v.a ha
    have h2 := hs v.p (hc.resolve_left h) hprime v.b hb'
    let f := (H.sub t v.p).image v.p
    refine ⟨he, ?_, ?_, min_le_max, fun h => ?_, by simp⟩
    · change X.D.root i u v.p (min (f v.a) (f v.b))
      rcases le_total (f v.a) (f v.b) with h | h
      · rw [min_eq_left h]; exact h1
      · rw [min_eq_right h]; exact h2
    · change X.D.root i u v.p (max (f v.a) (f v.b))
      rcases le_total (f v.a) (f v.b) with h | h
      · rw [max_eq_right h]; exact h2
      · rw [max_eq_left h]; exact h1
    · simp only [hpos h, min_self, max_self]

/- Transporting a simultaneous selection gives a partial request at the destination. -/
theorem move_fits {H : Channel} {X : TestCase} {z u : Fin 3 → ℤ} {i t b : ℕ}
    (hb : X.D.root i u H.prime b)
    (hs : ∀ q ∈ H.side, q.Prime → ∀ a, X.D.root H.src z q a →
      X.D.root i u q ((H.sub t q).image q a)) {r : List ℤ} (hr : X.valid r)
    {vs : List Pick} (hv : X.fits H.src z true r vs) (hc : H.supports vs = true) :
    X.fits i u false r (vs.map (H.movePick t b)) := by
  unfold TestCase.fits at hv
  induction hv with
  | nil => exact .nil
  | cons h _ ih =>
    simp only [supports, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.contains_iff_mem] at hc
    exact .cons (moved hb hs (hr _ List.mem_cons_self) h hc.1)
      (ih (fun a ha => hr a (List.mem_cons_of_mem _ ha)) hc.2)

end Channel

end NumberTheory.QuadraticForms.Internal.Neighbour
