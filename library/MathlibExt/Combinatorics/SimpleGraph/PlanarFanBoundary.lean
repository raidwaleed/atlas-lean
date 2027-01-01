/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.PlanarFanRays
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-!
# Removing a vertex from an ordered boundary

In an ordered boundary, the potential differences for each marked vertex give its ray
bits on nonincident edges between remaining vertices. Edges with four distinct marked
endpoints cannot alternate in the boundary order. If the marked set is nonempty, there
is a free marked vertex. Removing it admits a new boundary that keeps the other marks
in order and marks all remaining neighbors of the removed vertex.
-/

@[expose] public section

namespace SimpleGraph.PlanarFan

open Finset MetaMathlibExt.FiveColor

variable {V : Type*} {G : SimpleGraph V} {D : Drawing G} {S F : Finset V}
  {L : V → V → Bool} {q : V → ℕ}

/-- The left-to-right comparison after accounting for two vertex potentials. -/
noncomputable def compareAt (D : Drawing G) (L : V → V → Bool) (a b : V) : Bool :=
  west D a b ^^ (L a b ^^ L b a)

/-- Comparison in the fan of `v`, adjusted by the potential at `v`. -/
noncomputable def fanAt (D : Drawing G) (L : V → V → Bool) (v a b : V) : Bool :=
  precedes D v a b ^^ (L v a ^^ L v b)

/-- For `S` the remaining vertices and `F ⊆ S` the marked ones, potential differences
express the ray bits at each marked vertex. The adjusted comparisons give a linear order
on `F` and a transitive order of the remaining neighbors of each marked vertex. -/
structure Boundary (D : Drawing G) (S F : Finset V) (L : V → V → Bool) (q : V → ℕ) : Prop where
  sub : F ⊆ S
  ray : ∀ ⦃v a b⦄, v ∈ F → a ∈ S → b ∈ S → G.Adj a b → a ≠ v → b ≠ v →
    hit D a b v = (L v a ^^ L v b)
  pos : ∀ ⦃a b⦄, a ∈ F → b ∈ F → a ≠ b → (compareAt D L a b = true ↔ q a < q b)
  fan : ∀ ⦃v a b c⦄, v ∈ F → a ∈ S → b ∈ S → c ∈ S → G.Adj v a → G.Adj v b → G.Adj v c →
    a ≠ b → b ≠ c → a ≠ c → fanAt D L v a b → fanAt D L v b c → fanAt D L v a c

private lemma flip {a b : V} (e : a ≠ b) : compareAt D L a b = !compareAt D L b a := by
  rw [compareAt, compareAt, west_flip D e, Bool.not_xor, Bool.xor_comm (L a b)]

/-- If `Boundary D S F L q` holds, any two distinct marked vertices in `F` have distinct
positions under `q`. -/
lemma Boundary.ne (h : Boundary D S F L q) {a b : V} (ha : a ∈ F) (hb : b ∈ F)
    (e : a ≠ b) : q a ≠ q b := by
  intro he
  have h₁ := h.pos ha hb e
  have h₂ := h.pos hb ha e.symm
  rw [flip e] at h₁
  cases h' : compareAt D L b a <;> simp [he, h'] at h₁ h₂

-- Express the two pairs of comparisons across independent edges in terms of their ray bits.
private lemma cross_sum (h : Boundary D S F L q) {a b c d : V} (ha : a ∈ F) (hb : b ∈ F)
    (hc : c ∈ F) (hd : d ∈ F) (ab : G.Adj a b) (cd : G.Adj c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    (compareAt D L c a ^^ compareAt D L d a) = (compareAt D L c b ^^ compareAt D L d b) := by
  have e := ray_identity D ab cd ac ad bc bd
  rw [h.ray hc (h.sub ha) (h.sub hb) ab ac bc, h.ray hd (h.sub ha) (h.sub hb) ab ad bd,
    h.ray ha (h.sub hc) (h.sub hd) cd ac.symm ad.symm,
    h.ray hb (h.sub hc) (h.sub hd) cd bc.symm bd.symm] at e
  have xor_eq (x y : Bool) : x = y ↔ (x ^^ y) = false := by decide +revert
  rw [xor_eq] at e ⊢
  unfold compareAt
  simpa only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm] using e

private lemma between_edges (h : Boundary D S F L q) {a b c d : V} (ha : a ∈ F) (hb : b ∈ F)
    (hc : c ∈ F) (hd : d ∈ F) (ab : G.Adj a b) (cd : G.Adj c d)
    (hac : q a < q c) (hcb : q c < q b) : q a ≤ q d ∧ q d ≤ q b := by
  by_cases ad : a = d
  · subst d; omega
  by_cases bd : b = d
  · subst d; omega
  have ac := ne_of_apply_ne q hac.ne
  have bc := ne_of_apply_ne q hcb.ne'
  have e := cross_sum h ha hb hc hd ab cd ac ad bc bd
  have h₁ : compareAt D L c a = false :=
    Bool.eq_false_iff.mpr (mt (h.pos hc ha ac.symm).mp hac.not_gt)
  have h₂ : compareAt D L c b = true := (h.pos hc hb bc.symm).mpr hcb
  rw [h₁, h₂, Bool.false_xor, Bool.true_xor, Bool.eq_iff_iff, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, h.pos hd ha (Ne.symm ad), h.pos hd hb (Ne.symm bd)] at e
  omega

/-- For each neighbor `a ∈ F` of `v` and each `b ∈ F` distinct from both `a` and `v`,
`q a < q b` if and only if `q v < q b`. Membership of `v` in `F` is a separate condition. -/
def Free (G : SimpleGraph V) (F : Finset V) (q : V → ℕ) (v : V) : Prop :=
  ∀ ⦃a b⦄, a ∈ F → b ∈ F → G.Adj v a → a ≠ b → v ≠ b → (q a < q b ↔ q v < q b)

/-- Every nonempty ordered boundary has a vertex free of incident chords. -/
theorem Boundary.exists_free (h : Boundary D S F L q) (hf : F.Nonempty) :
    ∃ v ∈ F, Free G F q v := by
  classical
  let chord (p : V × V) := G.Adj p.1 p.2 ∧ ∃ b ∈ F, q p.1 < q b ∧ q b < q p.2
  let C := (F ×ˢ F).filter chord
  have bad (v a b : V) (hv : v ∈ F) (ha : a ∈ F) (hb : b ∈ F) (va : G.Adj v a)
      (ab : a ≠ b) (vb : v ≠ b) (he : ¬ (q a < q b ↔ q v < q b)) :
      (v, a) ∈ C ∨ (a, v) ∈ C := by
    have := h.ne ha hb ab
    have := h.ne hv hb vb
    by_cases e : q v < q b
    · exact .inl (mem_filter.mpr ⟨mem_product.mpr ⟨hv, ha⟩, va, b, hb, e, by dsimp; omega⟩)
    · exact .inr (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hv⟩, va.symm, b, hb, by dsimp; omega,
        by dsimp; omega⟩)
  by_cases he : C.Nonempty
  · obtain ⟨⟨a, b⟩, hp, hm⟩ := C.exists_min_image (fun p => q p.2 - q p.1) he
    obtain ⟨hp', ab, v, hv, av, vb⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp'
    refine ⟨v, hv, ?_⟩
    intro w z hw hz vw wz vz
    by_contra hn
    have hw' := between_edges h ha hb hv hw ab vw av vb
    rcases bad v w z hv hw hz vw wz vz hn with hc | hc
    · have := hm _ hc
      dsimp at this av vb hw'
      omega
    · have := hm _ hc
      dsimp at this av vb hw'
      omega
  obtain ⟨v, hv⟩ := hf
  refine ⟨v, hv, ?_⟩
  intro a b ha hb va ab vb
  by_contra hn
  exact (bad v a b hv ha hb va ab vb hn).elim (fun hc => he ⟨_, hc⟩) (fun hc => he ⟨_, hc⟩)

-- Cut the neighbor order at a fixed neighbor. This changes only comparisons between
-- the two portions of the original order.
private lemma rotate (ab bc ac u w z : Bool)
    (r : ab → bc → ac) (i : u → ab → w) (j : w → bc → z) (k : u → ac → z)
    (i' : !u → w → ab) (j' : !w → z → bc) (k' : !u → z → ac) :
    (ab ^^ (u ^^ w)) → (bc ^^ (w ^^ z)) → (ac ^^ (u ^^ z)) := by
  cases ab <;> cases bc <;> cases ac <;> cases u <;> cases w <;> cases z <;> simp_all

variable {v : V}

private noncomputable def nextRow (D : Drawing G) (L : V → V → Bool) (v a b : V) :=
  (hit D v a b ^^ (west D v b ^^ west D a b)) ^^ L v b

private lemma new_ray (h : Boundary D S F L q) (hv : v ∈ F) {a b c : V}
    (va : G.Adj v a) (hb : b ∈ S) (hc : c ∈ S) (bc : G.Adj b c)
    (bv : b ≠ v) (cv : c ≠ v) (ba : b ≠ a) (ca : c ≠ a) :
    hit D b c a = (nextRow D L v a b ^^ nextRow D L v a c) := by
  have e := ray_identity D bc va bv ba cv ca
  rw [h.ray hv hb hc bc bv cv] at e
  apply (Bool.xor_right_inj (x := L v b ^^ L v c)).mp
  rw [e]
  unfold nextRow
  have aux (x y z w : Bool) : (x ^^ y) = (z ^^ w ^^ (x ^^ z ^^ (y ^^ w))) := by decide +revert
  exact aux _ _ _ _

private lemma new_fan (h : Boundary D S F L q) (hv : v ∈ F) {a b c d : V}
    (va : G.Adj v a) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (vb : v ≠ b) (vc : v ≠ c) (vd : v ≠ d) (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : b ≠ c) (cd : c ≠ d) (bd : b ≠ d) :
    fanAt D (nextRow D L v) a b c → fanAt D (nextRow D L v) a c d →
      fanAt D (nextRow D L v) a b d := by
  have eq (i : V) (hi : i ∈ S) (vi : v ≠ i) (ai : G.Adj a i) :
      nextRow D L v a i = (precedes D a v i ^^ (L v a ^^ west D v a)) := by
    rw [nextRow, precedes, hit_symm D va.ne.symm,
      h.ray hv ha hi ai va.ne.symm vi.symm]
    have aux (x y z u w k : Bool) :
        (x ^^ (y ^^ z) ^^ w) = (x ^^ (u ^^ w) ^^ (y ^^ (z ^^ k)) ^^ (u ^^ k)) := by
      decide +revert
    exact aux _ _ _ _ _ _
  have shrink (a b c : Bool) : (a ^^ c ^^ (b ^^ c)) = (a ^^ b) := by decide +revert
  unfold fanAt
  rw [eq b hb vb ab, eq c hc vc ac, eq d hd vd ad, shrink, shrink, shrink]
  apply rotate _ _ _ _ _ _ (precedes_trans D ab ac ad bc cd bd)
    (precedes_trans D va.symm ab ac vb bc vc) (precedes_trans D va.symm ac ad vc cd vd)
    (precedes_trans D va.symm ab ad vb bd vd)
  · rw [← precedes_flip D ab va.symm vb.symm]
    exact precedes_trans D ab va.symm ac vb.symm vc bc
  · rw [← precedes_flip D ac va.symm vc.symm]
    exact precedes_trans D ac va.symm ad vc.symm vd cd
  · rw [← precedes_flip D ab va.symm vb.symm]
    exact precedes_trans D ab va.symm ad vb.symm vd bd

private lemma rank_fan (h : Boundary D S F L q) (hv : v ∈ F) :
    ∃ r : V → ℕ, (∀ a, r a ≤ S.card) ∧ ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b →
      a ≠ b → (fanAt D L v a b = true ↔ r a < r b) := by
  classical
  let lower (a : V) := S.filter fun b => G.Adj v b ∧ b ≠ a ∧ fanAt D L v b a
  have rev (a b : V) (va : G.Adj v a) (vb : G.Adj v b) (ab : a ≠ b) :
      fanAt D L v a b = !fanAt D L v b a := by
    rw [fanAt, fanAt, precedes_flip D va vb ab, Bool.not_xor, Bool.xor_comm (L v a)]
  have lt (a) (ha : a ∈ S) (b) (hb : b ∈ S) (va : G.Adj v a) (vb : G.Adj v b) (ab : a ≠ b)
      (e : fanAt D L v a b) : (lower a).card < (lower b).card := by
    apply card_lt_card
    constructor
    · intro c hc
      obtain ⟨hc, vc, ca, he⟩ := mem_filter.mp hc
      have cb : c ≠ b := by
        intro eq
        subst c
        rw [rev b a vb va ab.symm, e] at he
        contradiction
      exact mem_filter.mpr ⟨hc, vc, cb, h.fan hv hc ha hb vc va vb ca ab cb he e⟩
    · intro he
      have := he (show a ∈ lower b from mem_filter.mpr ⟨ha, va, ab, e⟩)
      exact (mem_filter.mp this).2.2.1 rfl
  refine ⟨fun a => (lower a).card, fun _ => card_filter_le .., fun a ha b hb va vb ab =>
    ⟨lt a ha b hb va vb ab, fun e => ?_⟩⟩
  by_contra! hn
  exact e.not_gt (lt b hb a ha vb va ab.symm (by rw [rev _ _ vb va ab.symm]; simp [hn]))

private lemma expand_position {m x y l r : ℕ} (hl : l ≤ m) (hr : r ≤ m) (ne : x ≠ y) :
    (x * (m + 1) + l < y * (m + 1) + r ↔ x < y) := by
  have step (a b u w : ℕ) (hu : u ≤ m) (e : a < b) : a * (m + 1) + u < b * (m + 1) + w := by
    have hi := Nat.mul_le_mul_right (m + 1) (show a + 1 ≤ b from e)
    rw [Nat.add_mul, one_mul] at hi
    omega
  exact ⟨fun e => lt_of_not_ge fun hn => e.not_gt (step y x r l hr (hn.lt_of_ne ne.symm)),
    step x y l r hl⟩

/-- Given `Boundary D S F L q` with decidable vertex equality and a free vertex `v ∈ F`,
there are marks `F'`, potentials `L'`, and positions `q'` forming a boundary on `S.erase v`.
The new marks include the surviving marks and all neighbors of `v` in `S`. The surviving
marks keep their order, and each such neighbor compares to every different surviving
mark as `v` did. -/
theorem Boundary.erase_free [DecidableEq V] (h : Boundary D S F L q) (hv : v ∈ F)
    (free : Free G F q v) :
    ∃ F' L' q', Boundary D (S.erase v) F' L' q' ∧ F.erase v ⊆ F' ∧
      (∀ a ∈ S, G.Adj v a → a ∈ F') ∧
      (∀ a ∈ F.erase v, ∀ b ∈ F.erase v, q' a < q' b ↔ q a < q b) ∧
      ∀ a ∈ S, ∀ b ∈ F.erase v, G.Adj v a → a ≠ b → (q' a < q' b ↔ q v < q b) := by
  classical
  obtain ⟨r, hr, fan⟩ := rank_fan h hv
  let F' := (S.erase v).filter fun a => a ∈ F ∨ G.Adj v a
  let L' := fun a => if a ∈ F then L a else nextRow D L v a
  let q' := fun a => (if a ∈ F then q a else q v) * (S.card + 1) + r a
  have sub : F' ⊆ S.erase v := filter_subset _ _
  have old (a) (ha : a ∈ F) : L' a = L a := ite_eq_left ha
  have new (a) (ha : a ∉ F) : L' a = nextRow D L v a := ite_eq_right ha
  have keep : F.erase v ⊆ F' := by
    intro a ha
    obtain ⟨ne, ha⟩ := mem_erase.mp ha
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne, h.sub ha⟩, .inl ha⟩
  have add (a) (ha : a ∈ S) (e : G.Adj v a) : a ∈ F' :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨e.ne.symm, ha⟩, .inr e⟩
  have agree (a) (ha : a ∈ F) (b) (hb : b ∈ F) : q' a < q' b ↔ q a < q b := by
    by_cases he : a = b
    · simp [he]
    simp only [q', ite_eq_left ha, ite_eq_left hb]
    exact expand_position (hr a) (hr b) (h.ne ha hb he)
  have against (a) (ha : a ∈ S) (b) (hb : b ∈ F.erase v) (va : G.Adj v a) (e : a ≠ b) :
      q' a < q' b ↔ q v < q b := by
    obtain ⟨bv, hb⟩ := mem_erase.mp hb
    by_cases fa : a ∈ F
    · exact (agree a fa b hb).trans (free fa hb va e bv.symm)
    simp only [q', ite_eq_right fa, ite_eq_left hb]
    exact expand_position (hr a) (hr b) (h.ne hv hb bv.symm)
  have mixed (a) (ha : a ∈ F') (an : a ∉ F) (b) (hb : b ∈ F') (bf : b ∈ F) (ab : a ≠ b) :
      compareAt D L' a b = true ↔ q' a < q' b := by
    obtain ⟨bv, -⟩ := mem_erase.mp (sub hb)
    have va := (mem_filter.mp ha).2.resolve_left an
    have hs := (mem_erase.mp (sub ha)).2
    rw [against a hs b (mem_erase.mpr ⟨bv, bf⟩) va ab, ← h.pos hv bf bv.symm,
      compareAt, new a an, old b bf, nextRow, h.ray bf (h.sub hv) hs va bv.symm ab, compareAt]
    have aux (a b c d e : Bool) :
        (a ^^ (b ^^ c ^^ (d ^^ a) ^^ e ^^ c)) = (d ^^ (e ^^ b)) := by decide +revert
    rw [aux]
  refine ⟨F', L', q', ⟨sub, ?_, ?_, ?_⟩, keep, add,
    fun a ha b hb => agree a (mem_erase.mp ha).2 b (mem_erase.mp hb).2, against⟩
  · intro a b c ha hb hc bc ba ca
    obtain ⟨bv, hb⟩ := mem_erase.mp hb
    obtain ⟨cv, hc⟩ := mem_erase.mp hc
    by_cases fa : a ∈ F
    · rw [old a fa]; exact h.ray fa hb hc bc ba ca
    rw [new a fa]
    exact new_ray h hv ((mem_filter.mp ha).2.resolve_left fa) hb hc bc bv cv ba ca
  · intro a b ha hb ab
    by_cases fa : a ∈ F <;> by_cases fb : b ∈ F
    · rw [agree a fa b fb, compareAt, old a fa, old b fb]; exact h.pos fa fb ab
    · have e := mixed b hb fb a ha fa ab.symm
      have hne : q' b ≠ q' a := by
        simp only [q', ite_eq_right fb, ite_eq_left fa]
        have hn := h.ne hv fa (mem_erase.mp (sub ha)).1.symm
        rcases lt_or_gt_of_ne hn with h₁ | h₁
        · exact ((expand_position (hr b) (hr a) hn).mpr h₁).ne
        exact ((expand_position (hr a) (hr b) hn.symm).mpr h₁).ne'
      rw [flip ab, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, e]
      omega
    · exact mixed a ha fa b hb fb ab
    · have va := (mem_filter.mp ha).2.resolve_left fa
      have vb := (mem_filter.mp hb).2.resolve_left fb
      simp only [q', ite_eq_right fa, ite_eq_right fb, add_lt_add_iff_left]
      rw [← fan a (mem_erase.mp (sub ha)).2 b (mem_erase.mp (sub hb)).2 va vb ab]
      rw [compareAt, new a fa, new b fb, nextRow, nextRow, fanAt, precedes,
        west_flip D ab.symm, west_flip D va.ne.symm]
      have aux (a b c d e f g : Bool) :
          (a ^^ (b ^^ (c ^^ a) ^^ d ^^ (e ^^ (f ^^ !a) ^^ g))) =
            (b ^^ e ^^ (a ^^ (c ^^ !f)) ^^ (g ^^ d)) := by decide +revert
      rw [aux]
  · intro a b c d ha hb hc hd ab ac ad bc cd bd
    obtain ⟨bv, hb⟩ := mem_erase.mp hb
    obtain ⟨cv, hc⟩ := mem_erase.mp hc
    obtain ⟨dv, hd⟩ := mem_erase.mp hd
    by_cases fa : a ∈ F
    · simp only [fanAt, old a fa]
      exact h.fan fa hb hc hd ab ac ad bc cd bd
    simp only [fanAt, new a fa]
    exact new_fan h hv ((mem_filter.mp ha).2.resolve_left fa) (mem_erase.mp (sub ha)).2
      hb hc hd bv.symm cv.symm dv.symm ab ac ad bc cd bd

end SimpleGraph.PlanarFan
