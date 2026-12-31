/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TileLookup

/-!
# Deletion and extension of lists of root choices

Adding a new prime to all tuples can result in a large list. Before forming any pairs,
we test each candidate root by moving along that root and querying the previous list.
A negative answer excludes every pair that would contain the candidate.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

namespace Tile

/- Find the change of parameters at a particular vertex and moving prime. -/
def channel (cs : List Channel) (i p : ℕ) : Option Channel :=
  cs.find? (fun h => h.src == i && h.prime == p)

/- Reject a move to vertex zero. Keep any other candidate root if its vertex and prime have no
channel or if their channel does not support the tuple. Otherwise keep it exactly if the table
accepts the transported tuple. -/
def test (D : Diagram) (cs : List Channel) (table : Tile → Bool) (t : Tile) (p a : ℕ) : Bool :=
  let b := D.block t.i p
  let k := (b.arrow a).dst
  if k = 0 then false else
    match channel cs t.i p with
    | none => true
    | some h => !h.supports t.line || table ⟨k, t.line.map (h.movePick a (b.back a))⟩

/- Query all the roots of a simultaneous selection. -/
def keep (D : Diagram) (cs : List Channel) (table : Tile → Bool) (t : Tile) : Bool :=
  t.line.all fun v => t.test D cs table v.p v.a &&
    (v.a == v.b || t.test D cs table v.p v.b)

/- Each pass may discard more rows using the smaller index of the previous pass. -/
def prune (D : Diagram) (cs : List Channel) (n : ℕ) : ℕ → List Tile → List Tile
  | 0, ts => ts
  | fuel + 1, ts =>
    let table := lookup n ts
    prune D cs n fuel (ts.filter (keep D cs table))

/- Prepend all the singleton or pair choices from the allowed list of indices. -/
def extend (t : Tile) (s : ℤ) (pool : List ℕ) : List Tile :=
  if 0 < s then pool.map fun a => ⟨t.i, ⟨s.natAbs,a,a⟩ :: t.line⟩ else
    pool.flatMap fun a => (pool.filter fun b => decide (a < b)).map fun b =>
      ⟨t.i, ⟨s.natAbs,a,b⟩ :: t.line⟩

/- First screen each candidate with the old index, then combine at the new prime. -/
def grow (D : Diagram) (cs : List Channel) (n : ℕ) (ts : List Tile) (s : ℤ) : List Tile :=
  let table := lookup n ts
  ts.flatMap fun t => t.extend s ((List.range (s.natAbs+1)).filter (t.test D cs table s.natAbs))

/- The empty word is possible at every non-target vertex. -/
def start (D : Diagram) : List Tile :=
  (List.range D.entry.others.length).map fun i => ⟨i+1, []⟩

end Tile

namespace TestCase

local notation "Vec3" => Fin 3 → ℤ

variable {X : TestCase} {cs : List Channel} {r : List ℤ} {ts : List Tile} {i : ℕ} {z : Vec3}

/- The verified coefficient identities for all available transitions. -/
def transitions (X : TestCase) (cs : List Channel) : Prop :=
  ∀ h ∈ cs, h.check X.D = true

private theorem use_move (hx : X.stuck) (hc : X.transitions cs) (hr : X.valid r)
    {table : Tile → Bool} (ht : X.answers r table) (hz : X.atVertex i z)
    {vs : List Pick} (hv : X.fits i z true r vs) {p a : ℕ} (hp : X.D.available p)
    (ha : X.D.root i z p a) : Tile.test X.D cs table ⟨i, vs⟩ p a = true := by
  obtain ⟨u, he, hu, hcross⟩ := Diagram.root.move hx.1 (hx.ne hz) hp hz ha
  have hn := hx.ne hu
  have hk : ((X.D.block i p).arrow a).dst ≠ 0 := by
    intro hk
    apply hn
    rw [hk]
    rfl
  simp only [Tile.test, ite_eq_right hk]
  cases hf : Tile.channel cs i p with
  | none => rfl
  | some h =>
    unfold Tile.channel at hf
    have hmem := List.mem_of_find?_eq_some hf
    have htest := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at htest
    obtain ⟨rfl,rfl⟩ := htest
    have hpush := Channel.push (hc h hmem) hp.1.pos ha he hk hcross hu.2.2.1
    by_cases hs : h.supports vs = true
    · rw [Bool.or_eq_true]
      right
      exact ht _ _ hu _ (Channel.move_fits hpush.1 hpush.2 hr hv hs)
    · simp [hs]

private theorem of_line {vs : List Pick} (hr : X.valid r) (hv : X.fits i z true r vs)
    {v : Pick} (hm : v ∈ vs) :
    X.D.available v.p ∧ X.D.root i z v.p v.a ∧ X.D.root i z v.p v.b := by
  unfold fits at hv
  induction hv with
  | nil => exact (List.not_mem_nil hm).elim
  | cons h _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · refine ⟨?_, h.2.1, h.2.2.1⟩
      rw [h.1]
      exact (hr _ List.mem_cons_self).1
    · exact ih (fun a ha => hr a (List.mem_cons_of_mem _ ha)) hm

/- Under `X.stuck`, with checked transitions and a valid rule: if a list contains all genuine
choices at every point in transit, so does the pruned list. This needs `X.stuck` because
`Tile.test` rejects every move to the target. -/
theorem contains.prune (h : X.contains r ts) (hx : X.stuck) (hc : X.transitions cs)
    (hr : X.valid r) (n fuel : ℕ) : X.contains r (Tile.prune X.D cs n fuel ts) := by
  induction fuel generalizing ts with
  | zero => exact h
  | succ fuel ih =>
    rw [Tile.prune]
    apply ih
    intro i z hz vs hv
    refine List.mem_filter.mpr ⟨h i z hz vs hv, List.all_eq_true.mpr ?_⟩
    intro v hm
    obtain ⟨hp, ha, hb⟩ := of_line hr hv hm
    have ht := h.answers_of hx hr n
    rw [Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨use_move hx hc hr ht hz hv hp ha, Or.inr (use_move hx hc hr ht hz hv hp hb)⟩

/- Even before pairing, a real root must pass the test against the old slot list. -/
theorem contains.grow (h : X.contains r ts) (hx : X.stuck) (hc : X.transitions cs)
    (hr : X.valid r) {s : ℤ} (hs : X.validAt s) (n : ℕ) :
    X.contains (s :: r) (Tile.grow X.D cs n ts s) := by
  intro i z hz vs hv
  unfold fits at hv
  cases hv with
  | @cons _ v _ vs hv hvs =>
    refine List.mem_flatMap.mpr ⟨_, h i z hz vs hvs, ?_⟩
    let t := Tile.mk i vs
    let pool := (List.range (s.natAbs + 1)).filter (t.test X.D cs (Tile.lookup n ts) s.natAbs)
    have inPool (a : ℕ) (ha : X.D.root i z s.natAbs a) : a ∈ pool := by
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le ha.1),
        use_move hx hc hr (h.answers_of hx hr n) hz hvs hs.1 ha⟩
    obtain ⟨p,a,b⟩ := v
    obtain ⟨he, ha, hb, hab, hp, hn⟩ := hv
    change p = s.natAbs at he
    subst p
    change Tile.mk i (⟨s.natAbs,a,b⟩ :: vs) ∈ t.extend s pool
    rw [Tile.extend]
    split
    next hpos =>
      have eq : a = b := hp hpos
      subst b
      exact List.mem_map.mpr ⟨a, inPool a ha, rfl⟩
    next hneg =>
      have hlt : a < b := lt_of_le_of_ne hab (hn rfl hneg)
      exact List.mem_flatMap.mpr ⟨a, inPool a ha, List.mem_map.mpr
        ⟨b, List.mem_filter.mpr ⟨inPool b hb, decide_eq_true hlt⟩, rfl⟩⟩

/- Under `X.stuck`, the initial list contains the empty choice at every point in transit. -/
theorem initial (hx : X.stuck) : X.contains [] (Tile.start X.D) := by
  intro i z hz vs hv
  unfold fits at hv
  cases hv
  obtain ⟨hi,hle⟩ := Diagram.bounds (hx.ne hz)
  refine List.mem_map.mpr ⟨i-1, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel hi]

end TestCase

end NumberTheory.QuadraticForms.Internal.Neighbour
