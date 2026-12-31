/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BusOutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# BUS OUT belongs to NP

In the smartphone game Bus Out, a configuration `(G, Q, S)` consists of a congestion graph `G`,
whose vertices are the buses in traffic, each labeled with a color and a capacity, with an edge from
a bus to each bus that blocks it (a bus is free when its out-degree is zero); a passenger queue `Q`,
a sequence of colors; and a spot occupancy state `S`, whose entries are the parking spots, each
empty (`ε`) or holding a bus `(x, k)` of color `x` with `k` remaining seats. A configuration can
move to `(G', Q', S')` when
* (dispatch) `Q' = Q`, `G'` is `G` minus a free vertex labeled `(x, k)`, and `S'` is `S` with
  an `ε` replaced by `(x, k)`; or
* (board) `G' = G`, `Q'` is `Q` with its first element `x` removed, and `S'` is `S` with an
  element `(x, k + 1)` replaced by `(x, k)` for some `k ≥ 1`, or `(x, 1)` replaced by `ε`;
and whenever a board move is applicable it takes place before the player dispatches a bus.
A configuration is solvable if some sequence of moves empties it (no buses in traffic, no
passengers, all spots empty). The instances of BUSOUT are the eligible configurations (`G` has
no cycle, and for every color the total capacity of its buses equals its number of passengers)
whose spot state is `εˢ`, `s` empty spots; capacities and `s` are positive integers.

INSTANCE: an eligible configuration `(G, Q, εˢ)`.
QUESTION: is it solvable?

The buses are `Fin n`, given by their labels `(color, capacity)`; a pair `(u, v)` in the edge
list means that bus `v` blocks bus `u`. Colors are natural numbers. A state records the set of
buses still in traffic, the remaining queue (first passenger first), and the `s` spots.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module proves `MetaMathlibExt.Complexity.NPComplete.BusOut.busOut_mem_NP`: BUS OUT belongs
to NP. The polynomial-time many-one reduction from SAT, `satDec_polyManyOneRed_busOut`, is proved
in `CSLibExt.Complexity.NPComplete.BusOutSatDecPolyManyOneRedBusOut`.

Source: [T. Ishibashi, R. Yoshinaka and A. Shinohara, *BusOut is NP-complete* (Section 2 and
Theorem 2)][ishibashi2025busout] (not read; unverified).
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.BusOut

/-! ### What an emptying run forces -/

/-- The seats of colour `x` in a spot. -/
private def seatsIn (x : ℕ) : Option (ℕ × ℕ) → ℕ
  | some b => if b.1 = x then b.2 else 0
  | none => 0

/-- The capacities of the colour-`x` buses in traffic plus the colour-`x` seats in the spots. -/
private def supply (i : BusOutInstance) (x : ℕ) (c : State i) : ℕ :=
  (∑ u ∈ c.1 with (i.1.get u).1 = x, (i.1.get u).2) + (c.2.2.map (seatsIn x)).sum

private theorem sum_set_add {L : List ℕ} {j : ℕ} (hj : j < L.length) (a : ℕ) :
    (L.set j a).sum + L[j] = L.sum + a := by
  induction L generalizing j with
  | nil => simp at hj
  | cons b L ih =>
    cases j with
    | zero => simp only [List.set_cons_zero, List.sum_cons, List.getElem_cons_zero]; omega
    | succ j =>
      have := ih (j := j) (by simpa using hj)
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      omega

/-- A move keeps the supply of a colour minus its queued passengers. -/
private theorem supply_step {i : BusOutInstance} {c c' : State i} (h : Step i c c') (x : ℕ) :
    supply i x c + c'.2.1.count x = supply i x c' + c.2.1.count x := by
  rcases h with ⟨y, q, j, k, hq, hj, rfl⟩ | ⟨-, u, hu, -, j, hj, rfl⟩
  · obtain ⟨hjl, hget⟩ := List.getElem?_eq_some_iff.1 hj
    have hs := sum_set_add (L := c.2.2.map (seatsIn x)) (j := j) (by simpa using hjl)
      (seatsIn x (if k = 0 then none else some (y, k)))
    simp only [List.getElem_map, hget] at hs
    simp only [supply, hq, List.count_cons, List.map_set]
    by_cases hyx : y = x <;> by_cases hk : k = 0 <;> simp [seatsIn, hyx, hk] at hs ⊢ <;> omega
  · obtain ⟨hjl, hget⟩ := List.getElem?_eq_some_iff.1 hj
    have hs := sum_set_add (L := c.2.2.map (seatsIn x)) (j := j) (by simpa using hjl)
      (seatsIn x (some (i.1.get u)))
    simp only [List.getElem_map, hget] at hs
    have h0 : seatsIn x none = 0 := rfl
    have hsum : (∑ v ∈ c.1.erase u with (i.1.get v).1 = x, (i.1.get v).2) +
        seatsIn x (some (i.1.get u)) = ∑ v ∈ c.1 with (i.1.get v).1 = x, (i.1.get v).2 := by
      rw [Finset.filter_erase]
      by_cases hux : (i.1.get u).1 = x
      · have hs' : seatsIn x (some (i.1.get u)) = (i.1.get u).2 := ite_eq_left hux
        rw [hs']
        exact Finset.sum_erase_add _ _ (Finset.mem_filter.2 ⟨hu, hux⟩)
      · have hs' : seatsIn x (some (i.1.get u)) = 0 := ite_eq_right hux
        rw [hs', add_zero, Finset.erase_eq_of_notMem (s := c.1.filter fun v => (i.1.get v).1 = x)
          (a := u) fun h => hux (Finset.mem_filter.1 h).2]
    simp only [supply, List.map_set]
    omega

private theorem supply_run {i : BusOutInstance} {c c' : State i}
    (h : Relation.ReflTransGen (Step i) c c') (x : ℕ) :
    supply i x c + c'.2.1.count x = supply i x c' + c.2.1.count x := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    have := supply_step hs x
    omega

private theorem sum_ite_eq_filter (l : List (ℕ × ℕ)) (x : ℕ) :
    (l.map fun b => if b.1 = x then b.2 else 0).sum =
      ((l.filter fun b => b.1 = x).map Prod.snd).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => by_cases hb : b.1 = x <;> simp [hb, ih]

private theorem sum_filter_eq (l : List (ℕ × ℕ)) (x : ℕ) :
    ∑ u ∈ (Finset.univ : Finset (Fin l.length)) with (l.get u).1 = x, (l.get u).2 =
      ((l.filter fun b => b.1 = x).map Prod.snd).sum := by
  rw [Finset.sum_filter, ← sum_ite_eq_filter,
    ← Fin.sum_univ_fun_getElem l fun b => if b.1 = x then b.2 else 0]
  rfl

/-- In an emptying run, the capacities of each colour add up to its passengers. -/
private theorem colourSum_of_feasible {i : BusOutInstance} (h : BusOutFeasible i) (x : ℕ) :
    ((i.1.filter fun b => b.1 = x).map Prod.snd).sum = i.2.2.1.count x := by
  have := supply_run h x
  simp only [supply, Finset.filter_empty, Finset.sum_empty, List.map_replicate, seatsIn,
    List.sum_replicate, smul_eq_mul, mul_zero, add_zero, List.count_nil, zero_add] at this
  rw [← sum_filter_eq]
  omega

/-- In an emptying run, no bus lies on a blocking cycle. -/
private theorem acyclic_of_feasible {i : BusOutInstance} (h : BusOutFeasible i)
    (u : Fin i.1.length) : ¬ Relation.TransGen (Blocks i) u u := by
  -- Along the run: a bus out of traffic has its blockers out of traffic, and lies on no cycle.
  suffices key : ∀ c, Relation.ReflTransGen (Step i)
      (Finset.univ, i.2.2.1, List.replicate i.2.2.2 none) c →
      (∀ u w, Blocks i u w → u ∉ c.1 → w ∉ c.1) ∧
        ∀ u, u ∉ c.1 → ¬ Relation.TransGen (Blocks i) u u from
    (key _ h).2 u (Finset.notMem_empty u)
  intro c hc
  induction hc with
  | refl =>
    exact ⟨fun u _ _ hu => absurd (Finset.mem_univ u) hu,
      fun u hu => absurd (Finset.mem_univ u) hu⟩
  | @tail b _ _ hs ih =>
    obtain ⟨h₁, h₂⟩ := ih
    rcases hs with ⟨y, q, j, k, -, -, rfl⟩ | ⟨-, u₀, hu₀, hfree, j, -, rfl⟩
    · exact ⟨h₁, h₂⟩
    · have reach : ∀ w v, w ∉ b.1 → Relation.ReflTransGen (Blocks i) w v → v ∉ b.1 := by
        intro w v hw hwv
        induction hwv with
        | refl => exact hw
        | tail _ hb ih' => exact h₁ _ _ hb ih'
      refine ⟨fun u w hb hu => ?_, fun u hu hcyc => ?_⟩
      · simp only [Finset.mem_erase, not_and_or, not_not, ne_eq] at hu ⊢
        rcases hu with rfl | hu
        · exact Or.inr fun hw => hfree w hw hb
        · exact Or.inr (h₁ u w hb hu)
      · simp only [Finset.mem_erase, not_and_or, not_not, ne_eq] at hu
        rcases hu with rfl | hu
        · obtain ⟨w, hb, hwu⟩ := Relation.TransGen.head'_iff.1 hcyc
          exact reach w u (fun hw => hfree w hw hb) hwu hu₀
        · exact h₂ u hu hcyc

/-! ### Certificates -/

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit
open BitstringEncoding FrameLoop PolyRaw

/-- A compact state: the buses in traffic, the remaining queue, and an entry `(j, x, k)` for each
parked bus, of colour `x` with `k` remaining seats at spot `j`. -/
private abbrev Compact := List ℕ × List ℕ × List (ℕ × ℕ × ℕ)

/-- A certificate is a list of moves `(u, j, x, k)`, each about a bus of colour `x` with `k` seats
at spot `j`: the bus `u`, which the move dispatches, or a parked bus, which the first passenger
boards, and then `u` is not read. -/
private abbrev Move := ℕ × ℕ × ℕ × ℕ

/-- Plays the move `m = (u, j, x, k)`. If `(j, x, k)` is an entry of `S`, `k` is positive and the
first passenger has colour `x`, the passenger boards that bus. Otherwise, if bus `u` is in traffic
with label `(x, k)`, no bus in traffic blocks it, spot `j` is in range and has no entry, and the
first passenger, if any, has the colour of no entry, bus `u` is dispatched to spot `j`. In both
cases the bus's new entry, if it still has a seat or was just dispatched, replaces every entry at
spot `j`. Any other move changes nothing. -/
private def play (i : BusOutInstance) (S : Compact) (m : Move) : Compact :=
  if m.2 ∈ S.2.2 ∧ 0 < m.2.2.2 ∧ S.2.1.take 1 = [m.2.2.1] then
    (S.1, S.2.1.drop 1, (if m.2.2.2 = 1 then [] else [(m.2.1, m.2.2.1, m.2.2.2 - 1)]) ++
      S.2.2.filter fun e => !decide (e.1 = m.2.1))
  else if m.1 ∈ S.1 ∧ (m.2.2, m.1) ∈ i.1.zipIdx ∧ m.2.1 < i.2.2.2 ∧
      (S.1.all fun v => !decide ((m.1, v) ∈ i.2.1)) ∧
      S.2.2.all fun e => !decide (e.1 = m.2.1) && !decide (S.2.1.take 1 = [e.2.1]) then
    (S.1.filter fun v => !decide (v = m.1), S.2.1,
      [m.2] ++ S.2.2.filter fun e => !decide (e.1 = m.2.1))
  else S

/-- The check of an instance against a list of moves: the edges join buses, the capacities and the
number of spots are positive, and playing the moves in order from the first compact state leaves no
bus in traffic, no passenger and no parked bus. -/
private def check (z : BusOutInstance × List Move) : Bool :=
  (z.1.2.1.all fun e => decide (e.1 < z.1.1.length) && decide (e.2 < z.1.1.length)) &&
    (z.1.1.all fun b => decide (0 < b.2)) && decide (0 < z.1.2.2.2) &&
    decide (z.2.foldl (play z.1) (List.range z.1.1.length, z.1.2.2.1, []) = ([], [], []))

/-- The compact state `S` stands for the configuration `c`: it lists the buses in traffic, the queue
and the parked buses of `c`, and `c` has the instance's number of spots. -/
private def Rep (i : BusOutInstance) (c : State i) (S : Compact) : Prop :=
  (∀ u, u ∈ S.1 ↔ ∃ v ∈ c.1, (v : ℕ) = u) ∧ c.2.1 = S.2.1 ∧ c.2.2.length = i.2.2.2 ∧
    ∀ j x k, c.2.2[j]? = some (some (x, k)) ↔ (j, x, k) ∈ S.2.2

/-- Let `K` hold `(j, x, k)` exactly when spot `j` of `L` holds `(x, k)`. Setting an existing spot
`j` of `L` to `o` replaces the entries of `K` at `j` by the one for `o`, if any. -/
private theorem getElem?_set_iff {L : List (Option (ℕ × ℕ))} {K : List (ℕ × ℕ × ℕ)}
    (h : ∀ j x k, L[j]? = some (some (x, k)) ↔ (j, x, k) ∈ K) {j : ℕ} (hj : j < L.length)
    (o : Option (ℕ × ℕ)) (j' x k : ℕ) : (L.set j o)[j']? = some (some (x, k)) ↔
      (j', x, k) ∈ o.toList.map (Prod.mk j) ++ K.filter fun e => !decide (e.1 = j) := by
  rw [List.getElem?_set]
  by_cases hjj : j = j'
  · subst hjj
    cases o <;> simp [hj, eq_comm]
  · simp [hjj, h, Ne.symm hjj]

/-- Let `S` stand for `c`, let the first passenger of `c` have colour `x` and let `(j, x, k + 1)` be
an entry of `S`. Playing a move on that entry gives a compact state that stands for `c` after the
passenger boards. -/
private theorem rep_board {i : BusOutInstance} {c : State i} {S : Compact} (h : Rep i c S)
    {j x k : ℕ} {q : List ℕ} (hq : c.2.1 = x :: q) (hj : (j, x, k + 1) ∈ S.2.2) (u : ℕ) :
    Rep i (c.1, q, c.2.2.set j (if k = 0 then none else some (x, k)))
      (play i S (u, j, x, k + 1)) := by
  obtain ⟨hT, hQ, hl, hK⟩ := h
  have hjl := (List.getElem?_eq_some_iff.1 ((hK j x (k + 1)).2 hj)).1
  rw [show play i S (u, j, x, k + 1) = (S.1, S.2.1.drop 1, _) from
    ite_eq_left ⟨hj, k.succ_pos, by simp [← hQ, hq]⟩]
  refine ⟨hT, by simp [← hQ, hq], by simpa using hl, fun j' x' k' => ?_⟩
  rw [getElem?_set_iff hK hjl]
  by_cases hk : k = 0 <;> simp [hk]

/-- Let `S` stand for `c` and let spot `j` be in range. Removing bus `u` from the traffic of `S` and
making its label the only entry at spot `j` gives a compact state that stands for `c` with bus `u`
out of traffic and its label at spot `j`. Whether this is a legal move is not asked here. -/
private theorem rep_dispatch {i : BusOutInstance} {c : State i} {S : Compact} (h : Rep i c S)
    (u : Fin i.1.length) {j : ℕ} (hj : j < i.2.2.2) :
    Rep i (c.1.erase u, c.2.1, c.2.2.set j (some (i.1.get u)))
      (S.1.filter fun v => !decide (v = u), S.2.1,
        [(j, i.1.get u)] ++ S.2.2.filter fun e => !decide (e.1 = j)) := by
  obtain ⟨hT, hQ, hl, hK⟩ := h
  refine ⟨fun v => ?_, hQ, by simpa using hl, getElem?_set_iff hK (hl ▸ hj) _⟩
  simp only [List.mem_filter, hT, Finset.mem_erase]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hne⟩
    exact ⟨w, ⟨fun h => by simp [h] at hne, hw⟩, rfl⟩
  · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, by simpa [Fin.ext_iff] using hne⟩

/-- Let `S` stand for `c`. Playing any certificate move on `S` gives a compact state that stands for
a configuration that moves of the game reach from `c`. -/
private theorem play_sound {i : BusOutInstance} {c : State i} {S : Compact} (h : Rep i c S)
    (m : Move) : ∃ c', Relation.ReflTransGen (Step i) c c' ∧ Rep i c' (play i S m) := by
  obtain ⟨u, j, x, k⟩ := m
  by_cases hb : (j, x, k) ∈ S.2.2 ∧ 0 < k ∧ S.2.1.take 1 = [x]
  · obtain ⟨hj, hk, hq⟩ := hb
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨q, hq⟩ : ∃ q, c.2.1 = x :: q := by
      rw [h.2.1]
      cases hS : S.2.1 <;> simp_all
    exact ⟨_, .single (.inl ⟨x, q, j, k, hq, (h.2.2.2 _ _ _).2 hj, rfl⟩), rep_board h hq hj u⟩
  rw [play, ite_eq_right hb]
  split_ifs with hd
  · obtain ⟨hu, hl, hj, hf, hK⟩ := hd
    obtain ⟨u, huc, rfl⟩ := (h.1 _).1 hu
    simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true]
      at hf hK
    obtain ⟨rfl, rfl⟩ : x = (i.1.get u).1 ∧ k = (i.1.get u).2 := by
      have := List.mem_zipIdx_iff_getElem?.1 hl
      simp_all
    refine ⟨_, .single (.inr ⟨?_, u, huc, fun v hv => hf v ((h.1 _).2 ⟨v, hv, rfl⟩), j, ?_, rfl⟩),
      rep_dispatch h u hj⟩
    · rintro ⟨x, q, hq, j', k, hj'⟩
      exact (hK _ ((h.2.2.2 _ _ _).1 hj')).2 (by simp [← h.2.1, hq])
    · have hjl : j < c.2.2.length := h.2.2.1 ▸ hj
      rw [List.getElem?_eq_getElem hjl]
      rcases ho : c.2.2[j] with _ | ⟨y, l⟩
      · rfl
      · exact absurd rfl (hK _ ((h.2.2.2 j y l).1 (by rw [List.getElem?_eq_getElem hjl, ho]))).1
  · exact ⟨c, .refl, h⟩

/-- The first compact state stands for `(G, Q, εˢ)`. -/
private theorem rep_start (i : BusOutInstance) :
    Rep i (Finset.univ, i.2.2.1, List.replicate i.2.2.2 none)
      (List.range i.1.length, i.2.2.1, []) :=
  ⟨fun u => by simp [Fin.exists_iff], rfl, by simp, fun j x k => by simp [List.getElem?_replicate]⟩

/-- The compact state with nothing in it stands only for the empty configuration. -/
private theorem eq_of_rep_nil {i : BusOutInstance} {c : State i} (h : Rep i c ([], [], [])) :
    c = (∅, [], List.replicate i.2.2.2 none) := by
  obtain ⟨T, Q, L⟩ := c
  obtain ⟨hT, rfl, hl, hK⟩ := h
  simp only [List.not_mem_nil, false_iff, not_exists, not_and, iff_false] at hT hK
  refine Prod.ext (Finset.eq_empty_of_forall_notMem fun v hv => hT v v hv rfl) (Prod.ext rfl ?_)
  refine List.eq_replicate_iff.2 ⟨hl, fun o ho => ?_⟩
  obtain ⟨j, hj⟩ := List.getElem?_of_mem ho
  cases o with
  | none => rfl
  | some b => exact absurd hj (hK j b.1 b.2)

/-- **Soundness.** An instance with a checked list of moves is well formed and solvable. -/
private theorem check_sound {i : BusOutInstance} {l : List Move} (h : check (i, l) = true) :
    WellFormed i ∧ BusOutFeasible i := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hE, hcap⟩, hs⟩, hl⟩ := h
  have key : ∀ (l : List Move) (c : State i) (S : Compact), Rep i c S →
      ∃ c', Relation.ReflTransGen (Step i) c c' ∧ Rep i c' (l.foldl (play i) S) := by
    intro l
    induction l with
    | nil => exact fun c S h => ⟨c, .refl, h⟩
    | cons m l ih =>
      intro c S h
      obtain ⟨c₁, h₁, hr⟩ := play_sound h m
      obtain ⟨c₂, h₂, hr⟩ := ih c₁ _ hr
      exact ⟨c₂, h₁.trans h₂, hr⟩
  obtain ⟨c, hc, hr⟩ := key l _ _ (rep_start i)
  rw [hl] at hr
  obtain rfl := eq_of_rep_nil hr
  exact ⟨⟨hE, acyclic_of_feasible hc, hcap, hs, colourSum_of_feasible hc⟩, hc⟩

/-- Every entry after playing the move `(u, j, x, k)` is an entry before it or has an encoding no
longer than that of `(j, x, k)`. -/
private theorem length_mem_play {i : BusOutInstance} {S : Compact} {m : Move} {e : ℕ × ℕ × ℕ}
    (he : e ∈ (play i S m).2.2) :
    e ∈ S.2.2 ∨ (bitEncode e).length ≤ (bitEncode m.2).length := by
  have hk : (bitEncode (m.2.1, m.2.2.1, m.2.2.2 - 1)).length ≤ (bitEncode m.2).length := by
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size (Nat.sub_le m.2.2.2 1)
    omega
  rw [play] at he
  split_ifs at he
  · exact .inl (List.mem_filter.1 he).1
  · rcases List.mem_cons.1 he with rfl | he
    · exact .inr hk
    · exact .inl (List.mem_filter.1 he).1
  · rcases List.mem_cons.1 he with rfl | he
    · exact .inr le_rfl
    · exact .inl (List.mem_filter.1 he).1
  · exact .inl he

/-- Playing a move lengthens the encoding of a compact state by at most the length that the move
takes in the encoding of a list. -/
private theorem length_play_le (i : BusOutInstance) (S : Compact) (m : Move) :
    (bitEncode (play i S m)).length ≤
      (bitEncode S).length + (2 * (bitEncode m).length + 1) := by
  have hk := Nat.size_le_size (Nat.sub_le m.2.2.2 1)
  have hT := length_bitEncode_sublist (List.filter_sublist (l := S.1)
    (p := fun v => !decide (v = m.1)))
  have hK := length_bitEncode_sublist (List.filter_sublist (l := S.2.2)
    (p := fun e => !decide (e.1 = m.2.1)))
  have hQ := length_bitEncode_drop_le S.2.1 1
  rw [play]
  split_ifs <;> simp only [length_bitEncode_prod, encode_append, encode_cons, encode_nil,
    List.length_append, length_delimit, List.length_nil,
    BinaryNatEncoding.length_bitEncode] at * <;> omega

/-- Let `N` be the length of the encoding of the instance, and let `S` stand for `c` with entries
whose encodings have length at most `2 N`. For every move of the game from `c` to `c'` there is a
certificate move with an encoding of length at most `3 N` such that playing it on `S` gives a
compact state that stands for `c'` and whose entries keep the bound `2 N`. -/
private theorem play_complete {i : BusOutInstance} {c c' : State i} {S : Compact} (h : Rep i c S)
    (hS : ∀ e ∈ S.2.2, (bitEncode e).length ≤ 2 * (bitEncode i).length) (hs : Step i c c') :
    ∃ m : Move, (bitEncode m).length ≤ 3 * (bitEncode i).length ∧ Rep i c' (play i S m) ∧
      ∀ e ∈ (play i S m).2.2, (bitEncode e).length ≤ 2 * (bitEncode i).length := by
  suffices ∃ m : Move, (bitEncode m.1).length ≤ (bitEncode i.1).length ∧
      (bitEncode m.2).length ≤ 2 * (bitEncode i).length ∧ Rep i c' (play i S m) by
    obtain ⟨m, h₁, h₂, hr⟩ := this
    refine ⟨m, ?_, hr, fun e he => (length_mem_play he).elim (hS e) fun h => h.trans h₂⟩
    have := length_bitEncode_prod i
    have := length_bitEncode_prod m
    omega
  rcases hs with ⟨x, q, j, k, hq, hj, rfl⟩ | ⟨hb, u, hu, hf, j, hj, rfl⟩
  · have hj := (h.2.2.2 _ _ _).1 hj
    exact ⟨(0, j, x, k + 1), Nat.zero_le _, hS _ hj, rep_board h hq hj 0⟩
  · have hjs : j < i.2.2.2 := h.2.2.1 ▸ (List.getElem?_eq_some_iff.1 hj).1
    have hK : ∀ e ∈ S.2.2, e.1 ≠ j ∧ S.2.1.take 1 ≠ [e.2.1] := fun e he => by
      have he := (h.2.2.2 e.1 e.2.1 e.2.2).2 he
      refine ⟨fun hej => by simp [hej, hj] at he, fun hq => hb ⟨e.2.1, S.2.1.drop 1, ?_, _, _, he⟩⟩
      rw [h.2.1, ← List.singleton_append, ← hq, List.take_append_drop]
    refine ⟨(u, j, i.1.get u), ?_, ?_, ?_⟩
    · have := length_le_length_bitEncode i.1
      have := size_le_self u
      simp only [BinaryNatEncoding.length_bitEncode]
      omega
    · have h₁ := length_bitEncode_le_of_mem (List.get_mem i.1 u)
      have h₂ := Nat.size_le_size hjs.le
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at h₁ ⊢
      omega
    · rw [play, ite_eq_right fun hb => (hK _ hb.1).1 rfl, ite_eq_left]
      · exact rep_dispatch h u hjs
      · refine ⟨(h.1 _).2 ⟨u, hu, rfl⟩, List.mem_zipIdx_iff_getElem?.2 (by simp), hjs, ?_, ?_⟩
        · simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
          intro v hv
          obtain ⟨w, hw, rfl⟩ := (h.1 _).1 hv
          exact hf w hw
        · simpa using hK

/-- **Completeness.** Let `N` be the length of the encoding of the instance, let some run of the
game lead from `c` to the empty configuration, and let `S` stand for `c` with entries whose
encodings have length at most `2 N`. Then some list of certificate moves, as many as there are buses
in traffic and queued passengers in `c` and each with an encoding of length at most `3 N`, leaves
nothing in `S` when played in order. -/
private theorem exists_moves {i : BusOutInstance} {c : State i}
    (h : Relation.ReflTransGen (Step i) c (∅, [], List.replicate i.2.2.2 none)) :
    ∀ S, Rep i c S → (∀ e ∈ S.2.2, (bitEncode e).length ≤ 2 * (bitEncode i).length) →
      ∃ l : List Move, l.length = c.1.card + c.2.1.length ∧
        (∀ m ∈ l, (bitEncode m).length ≤ 3 * (bitEncode i).length) ∧
        l.foldl (play i) S = ([], [], []) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rintro ⟨T, Q, K⟩ ⟨hT, rfl, -, hK⟩ -
    refine ⟨[], rfl, by simp, ?_⟩
    have hT : T = [] := List.eq_nil_iff_forall_not_mem.2 fun u hu => by simpa using (hT u).1 hu
    have hK : K = [] := List.eq_nil_iff_forall_not_mem.2 fun e he => by
      simpa [List.getElem?_replicate] using (hK e.1 e.2.1 e.2.2).2 he
    rw [hT, hK]
    rfl
  | @head c c' hs _ ih =>
    intro S hr hS
    obtain ⟨m, hm, hr, hS⟩ := play_complete hr hS hs
    obtain ⟨l, hl, hlm, hf⟩ := ih _ hr hS
    refine ⟨m :: l, ?_, List.forall_mem_cons.2 ⟨hm, hlm⟩, hf⟩
    rcases hs with ⟨x, q, j, k, hq, -, rfl⟩ | ⟨-, u, hu, -, j, -, rfl⟩
    · simp [hl, hq, Nat.add_assoc]
    · have := Finset.card_pos.2 ⟨u, hu⟩
      simp only [Finset.card_erase_of_mem hu] at hl
      simp only [List.length_cons]
      omega

/-! ### Membership in NP -/

/-- The check is a raw polynomial-time map. -/
private theorem polyRaw_check : PolyRaw check := by
  have hplay : PolyRaw fun z : (BusOutInstance × List Move) × Compact × Move =>
      play z.1.1 z.2.1 z.2.2 := by
    unfold play
    fun_prop
  have hfold := foldl_delimit
    (c := fun z : BusOutInstance × List Move => (List.range z.1.1.length, z.1.2.2.1, []))
    (l := fun z => z.2) (by fun_prop) snd hplay fun z S m => length_play_le z.1 S m
  unfold check
  fun_prop

/-- **BUS OUT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem busOut_mem_NP :
    busOutDec ∈ Cslib.Complexity.NP := by
  have pairs := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have pairs' := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ BusOutFeasible i)
    (polyCanonical_prod pairs (polyCanonical_prod pairs
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)))
    (polyDecodable_prod pairs' (polyDecodable_prod pairs'
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))
    (fun x => ?_) polyRaw_check (fun i l h => check_sound h)
    (.X * (.C 6 * .X + 1)) fun i ⟨hw, hf⟩ => ?_
  · unfold busOutDec
    cases bitDecode (α := BusOutInstance) x <;> simp
  · obtain ⟨l, hl, hm, hp⟩ := exists_moves hf _ (rep_start i) (by simp)
    refine ⟨l, ?_, (length_bitEncode_list_le hm).trans ?_⟩
    · simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨hw.1, hw.2.2.1⟩, hw.2.2.2.1⟩, hp⟩
    · have h₁ := length_le_length_bitEncode i.1
      have h₂ := length_le_length_bitEncode i.2.2.1
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      refine Nat.mul_le_mul ?_ (by omega)
      simp only [Finset.card_univ, Fintype.card_fin] at hl
      simp only [length_bitEncode_prod]
      omega

end MetaMathlibExt.Complexity.NPComplete.BusOut
