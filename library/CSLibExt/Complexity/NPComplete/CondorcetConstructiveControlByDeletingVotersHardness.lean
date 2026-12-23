/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVotersDefs
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.QMA.EnergyTest.PolyTimeKit
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.Perm.Subperm

/-!
# SAT reduces to Condorcet constructive control by deleting voters

Reduce from exact cover by 3-sets on `3q` elements. Reject malformed inputs and instances with
fewer than `q` triples. The empty universe then gives a fixed yes-instance. For `q > 0`, one
voter per triple puts the gate candidate and that triple above the preferred candidate. A second
voter reverses all comparisons with the preferred candidate. With `q - 1` further voters putting
only the gate above the preferred candidate, beating the gate within budget requires deleting
`q` voters who prefer the gate. Beating every element then requires covering the universe with
the deleted triples.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVoters

open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)
open CondorcetConstructiveControlByAddingVoters (IsCondorcetWinner profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle
open Cslib.Complexity.PolynomialEncoding BitstringEncoding ComplexityTheory

private abbrev Rows := List (List ℕ)
private abbrev Election := CondorcetConstructiveControlByDeletingVotersInstance

private theorem flatten_size {q : ℕ} {C S : Rows} (hw : ExactCoverBy3Sets.WellFormed (q, C))
    (hs : S.Sublist C) : S.flatten.length = 3 * S.length := by
  rw [List.length_flatten, List.map_eq_replicate_iff.mpr
    (show ∀ s ∈ S, s.length = 3 from fun s h => (hw s (hs.subset h)).1), List.sum_replicate]
  simp [Nat.mul_comm]

private theorem cover_size {q : ℕ} {C S : Rows} (hw : ExactCoverBy3Sets.WellFormed (q, C))
    (hs : S.Sublist C) (hl : S.length ≤ q) (hc : ∀ x < 3 * q, ∃ s ∈ S, x ∈ s) :
    S.length = q ∧ S.flatten.Nodup := by
  have sub : List.range (3 * q) ⊆ S.flatten := fun _ hx =>
    List.mem_flatten.mpr (hc _ (List.mem_range.mp hx))
  have perm := (List.nodup_range.subperm sub).perm_of_length_le (by
    rw [flatten_size hw hs, List.length_range]; omega)
  have len := perm.length_eq
  rw [List.length_range, flatten_size hw hs] at len
  exact ⟨by omega, perm.nodup_iff.mp List.nodup_range⟩

-- As in ExactCoverBy3SetsExactCoverBy3SetsMemNP, uniqueness is by value, not by occurrence.
-- Deduplicate only the chosen sublist, never the input, which gives one pair per occurrence.
private theorem cover_iff {q : ℕ} {C : Rows} (hw : ExactCoverBy3Sets.WellFormed (q, C)) :
    ExactCoverBy3SetsFeasible (q, C) ↔
      ∃ S : Rows, S.Sublist C ∧ S.length ≤ q ∧ ∀ x < 3 * q, ∃ s ∈ S, x ∈ s := by
  constructor
  · rintro ⟨S, hs, hu⟩
    have hd := (List.dedup_sublist S).trans hs
    have nd : S.dedup.flatten.Nodup := by
      refine List.nodup_flatten.mpr ⟨fun s h => (hw s (hd.subset h)).2.1,
        (List.nodup_dedup S).imp_of_mem ?_⟩
      intro s t h k hne
      refine List.disjoint_left.mpr fun {x} hx hy => hne ?_
      exact (hu x ((hw s (hd.subset h)).2.2 x hx)).unique
        ⟨List.mem_dedup.mp h, hx⟩ ⟨List.mem_dedup.mp k, hy⟩
    have sub : S.dedup.flatten ⊆ List.range (3 * q) := by
      intro x hx
      obtain ⟨s, h, hx⟩ := List.mem_flatten.mp hx
      exact List.mem_range.mpr ((hw s (hd.subset h)).2.2 x hx)
    have le := (nd.subperm sub).length_le
    rw [flatten_size hw hd, List.length_range] at le
    refine ⟨_, hd, by omega, fun x hx => ?_⟩
    simpa only [List.mem_dedup] using (hu x hx).exists
  · rintro ⟨S, hs, hl, hc⟩
    have hd := (List.nodup_flatten.mp (cover_size hw hs hl hc).2).2
    refine ⟨S, hs, fun x hx => ?_⟩
    obtain ⟨s, h, hx⟩ := hc x hx
    refine ⟨s, ⟨h, hx⟩, fun t ht => ?_⟩
    by_contra hne
    exact List.disjoint_left.mp (hd.forall ht.1 h hne) ht.2 hx

-- Label the elements below `3 * q`, the gate `3 * q` and the preferred candidate `3 * q + 1`.
private def ballot (p : ℕ) (f : ℕ → Bool) : List ℕ :=
  (List.range p).filter f ++ p :: (List.range p).filter (fun x => !f x)

private def above (q : ℕ) (s : List ℕ) (x : ℕ) : Bool :=
  decide (x = 3 * q) || decide (x ∈ s)

private def forward (q : ℕ) (s : List ℕ) := ballot (3 * q + 1) (above q s)

private def backward (q : ℕ) (s : List ℕ) := ballot (3 * q + 1) (fun x => !above q s x)

private def votes (q : ℕ) (C : Rows) : Rows :=
  C.map (forward q) ++ (C.map (backward q) ++ List.replicate (q - 1) (forward q []))

private def election (q : ℕ) (C : Rows) : Election :=
  (3 * q + 1 + 1, votes q C, 3 * q + 1, q)

private theorem ballot_perm (p : ℕ) (f : ℕ → Bool) :
    (ballot p f).Perm (List.range (p + 1)) := by
  rw [List.range_succ]
  exact List.perm_middle.trans ((List.Perm.cons p (List.filter_append_perm f _)).trans
    (List.perm_append_singleton _ _).symm)

private theorem length_votes (q : ℕ) (C : Rows) :
    (votes q C).length = C.length + (C.length + (q - 1)) := by simp [votes]

private theorem election_wf {q : ℕ} {C : Rows} (hq : 0 < q) (hl : q ≤ C.length) :
    WellFormed (election q C) := by
  refine ⟨?_, Nat.lt_succ_self _, hq, ?_⟩
  · simp only [election, votes, List.forall_mem_append, List.forall_mem_map]
    refine ⟨fun _ _ => ballot_perm _ _, fun _ _ => ballot_perm _ _, fun v hv => ?_⟩
    rw [(List.mem_replicate.mp hv).2]
    exact ballot_perm _ _
  · change q ≤ (votes q C).length
    rw [length_votes]
    omega

private def prefers (p x : ℕ) (v : List ℕ) := decide (v.idxOf p < v.idxOf x)

private theorem prefers_ballot {p x : ℕ} (hx : x < p) (f : ℕ → Bool) :
    prefers p x (ballot p f) = !f x := by
  have hp : p ∉ (List.range p).filter f := by simp
  unfold prefers ballot
  rw [List.idxOf_append_of_notMem hp, List.idxOf_cons_self, Nat.add_zero]
  by_cases h : f x = true
  · have hm := List.mem_filter.mpr ⟨List.mem_range.mpr hx, h⟩
    rw [List.idxOf_append_of_mem hm, h, decide_eq_false (not_lt_of_ge
      (List.idxOf_lt_length_of_mem hm).le)]
    rfl
  · have hm : x ∉ (List.range p).filter f := by simp [h]
    rw [List.idxOf_append_of_notMem hm, List.idxOf_cons_ne _ hx.ne']
    simp [h]

-- Specialize the counting argument of CopelandConstructiveControlByAddingVotersMemNP.
-- The largest label cannot gain a supporter by the tie-break in voteOrder. Counting over
-- the list retains repeated ballots.
private theorem winner_iff (p : ℕ) (V : Rows) :
    IsCondorcetWinner (p + 1) V p ↔ ∀ x < p, V.length < 2 * V.countP (prefers p x) := by
  classical
  have maj (a d : Fin (p + 1)) (ha : a.val = p) (hd : d.val < p) :
      MajorityPrefers (profile _ V) a d ↔ V.length < 2 * V.countP (prefers p d) := by
    have he : V.Perm ((List.finRange V.length).map V.get) := by rw [List.map_get_finRange]
    unfold MajorityPrefers supporters
    rw [Fintype.card_fin, ← List.toFinset_finRange, (List.nodup_finRange _).card_eq_countP,
      he.countP_eq, List.countP_map]
    have eq : ∀ i ∈ List.finRange V.length,
        decide ((profile _ V i).lt a d) = true ↔ (prefers p d ∘ V.get) i = true := by
      intro i _
      rw [decide_eq_true_eq, Function.comp_apply, prefers, decide_eq_true_eq]
      change (V[i].idxOf a.val < V[i].idxOf d.val ∨
        V[i].idxOf a.val = V[i].idxOf d.val ∧ a.val < d.val) ↔ V[i].idxOf p < V[i].idxOf d.val
      rw [ha]
      omega
    rw [List.countP_congr eq]
  constructor
  · intro h x hx
    exact (maj ⟨p, by omega⟩ ⟨x, by omega⟩ rfl hx).mp
      (h _ _ rfl (fun e => hx.ne (congrArg Fin.val e)))
  · intro h a d ha hne
    have hd : d.val < p := by omega
    exact (maj a d ha hd).mpr (h _ hd)

private theorem count_votes {q x : ℕ} (C : Rows) (hx : x < 3 * q + 1) :
    (votes q C).countP (prefers (3 * q + 1) x) =
      C.length + (if x = 3 * q then 0 else q - 1) := by
  unfold votes
  rw [List.countP_append, List.countP_append, ← Nat.add_assoc, List.countP_replicate]
  congr 1
  · rw [List.countP_map, List.countP_map, Nat.add_comm]
    simpa only [Function.comp_def, forward, backward, prefers_ballot hx, Bool.not_not,
      List.length_append, List.countP_eq_length_filter] using
      (List.filter_append_perm (fun s => above q s x) C).length_eq
  · simp [forward, prefers_ballot hx, above, ite_not]

-- Count the removed supporters in each contest. Against the gate none may be removed;
-- against an element at least one of the removed voters must be a non-supporter.
private theorem after_deletion {q : ℕ} {C V D : Rows} (hq : 0 < q)
    (hp : (V ++ D).Perm (votes q C)) (hl : D.length ≤ q) :
    IsCondorcetWinner (3 * q + 1 + 1) V (3 * q + 1) ↔
      D.length = q ∧ (∀ v ∈ D, prefers (3 * q + 1) (3 * q) v ≠ true) ∧
        ∀ x < 3 * q, ∃ v ∈ D, prefers (3 * q + 1) x v = false := by
  have len := hp.length_eq
  rw [List.length_append, length_votes] at len
  have cnt (x : ℕ) (hx : x < 3 * q + 1) :=
    (hp.countP_eq (prefers (3 * q + 1) x)).trans (count_votes C hx)
  have gate := cnt (3 * q) (Nat.lt_succ_self _)
  rw [List.countP_append, ite_eq_left rfl] at gate
  have elem (x : ℕ) (hx : x < 3 * q) : V.countP (prefers (3 * q + 1) x) +
      D.countP (prefers (3 * q + 1) x) = C.length + (q - 1) := by
    simpa only [List.countP_append, ite_eq_right hx.ne] using cnt x (by omega)
  rw [winner_iff, ← List.countP_eq_zero]
  constructor
  · intro win
    have g := win _ (Nat.lt_succ_self (3 * q))
    refine ⟨by omega, by omega, fun x hx => List.countP_lt_length_iff.mp ?_⟩
    have := elem x hx
    specialize win x (by omega)
    omega
  · rintro ⟨_, _, cover⟩ x hx
    by_cases he : x = 3 * q
    · subst x; omega
    have h := elem x (by omega)
    have := List.countP_lt_length_iff.mpr (cover x (by omega))
    omega

private theorem feasible_iff {q : ℕ} {C : Rows} (hq : 0 < q)
    (hw : ExactCoverBy3Sets.WellFormed (q, C)) :
    CondorcetConstructiveControlByDeletingVotersFeasible (election q C) ↔
      ExactCoverBy3SetsFeasible (q, C) := by
  rw [cover_iff hw]
  change (∃ V : Rows, V.Sublist (votes q C) ∧ (votes q C).length ≤ V.length + q ∧
    IsCondorcetWinner (3 * q + 1 + 1) V (3 * q + 1)) ↔ _
  constructor
  · rintro ⟨V, hs, hl, win⟩
    let D := (votes q C).diff V
    have hp : (V ++ D).Perm (votes q C) :=
      List.subperm_append_diff_self_of_count_le (fun v _ => hs.count_le v)
    have len := hp.length_eq
    rw [List.length_append] at len
    obtain ⟨hd, gate, elem⟩ := (after_deletion hq hp (by omega)).mp win
    have hD : D.Sublist (votes q C) := List.diff_sublist _ _
    obtain ⟨A, B, hab, ha, hb⟩ := List.sublist_append_iff.mp hD
    obtain ⟨S, hS, hA⟩ := List.sublist_map_iff.mp ha
    rw [hab, hA, List.length_append, List.length_map] at hd
    refine ⟨S, hS, by omega, fun x hx => ?_⟩
    obtain ⟨v, hv, h⟩ := elem x hx
    have g := gate v hv
    rw [hab, hA] at hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hv
      exact ⟨s, hs', by simpa [forward, prefers_ballot (show x < 3 * q + 1 by omega),
        above, hx.ne] using h⟩
    rcases List.mem_append.mp (hb.subset hv) with hv | hv
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hv
      simp [backward, prefers_ballot (Nat.lt_succ_self _), above] at g
    · rw [(List.mem_replicate.mp hv).2] at h
      simp [forward, prefers_ballot (show x < 3 * q + 1 by omega), above, hx.ne] at h
  · rintro ⟨S, hs, hl, hc⟩
    let D := S.map (forward q)
    have hD : D.Sublist (votes q C) := (hs.map _).trans (List.sublist_append_left _ _)
    let V := (votes q C).diff D
    have hp : (V ++ D).Perm (votes q C) := List.perm_append_comm.trans
      (List.subperm_append_diff_self_of_count_le (fun v _ => hD.count_le v))
    have hd : D.length = q := by simpa [D] using (cover_size hw hs hl hc).1
    refine ⟨V, List.diff_sublist _ _, ?_, (after_deletion hq hp hd.le).mpr ⟨hd, ?_, ?_⟩⟩
    · rw [← hp.length_eq, List.length_append, hd]
    · intro v hv
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hv
      simp [forward, prefers_ballot (Nat.lt_succ_self _), above]
    · intro x hx
      obtain ⟨s, h, hx'⟩ := hc x hx
      exact ⟨_, List.mem_map_of_mem h, by
        simp [forward, prefers_ballot (show x < 3 * q + 1 by omega), above, hx']⟩

/-! ### Validation and the reduction on bit strings -/

private def valid (i : ExactCoverBy3SetsInstance) : Bool :=
  !(decide (i.2.length < i.1)) && i.2.all fun s =>
    decide (s.length = 3) && s.all fun x => decide (s.count x = 1) && decide (x < 3 * i.1)

private theorem valid_iff (i : ExactCoverBy3SetsInstance) :
    valid i = true ↔ i.1 ≤ i.2.length ∧ ExactCoverBy3Sets.WellFormed i := by
  simp only [valid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, decide_eq_true_eq, ExactCoverBy3Sets.WellFormed,
    List.nodup_iff_count_eq_one, forall_and]

-- Bound the binary parameter by the explicit list length even in the unselected branch
-- of the polynomial-time conditional, which builds a list of `3 * budget i + 1` opponents.
private def budget (i : ExactCoverBy3SetsInstance) := if valid i then i.1 else 0

private def reject : Election := (0, [], 0, 0)

private def transform (i : ExactCoverBy3SetsInstance) : Election :=
  if valid i then
    if decide (i.1 = 0) then (1, [[0]], 0, 1) else election (budget i) i.2
  else reject

private theorem transform_iff (i : ExactCoverBy3SetsInstance) :
    WellFormed (transform i) ∧ CondorcetConstructiveControlByDeletingVotersFeasible (transform i) ↔
      ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3SetsFeasible i := by
  obtain ⟨q, C⟩ := i
  by_cases h : valid (q, C) = true
  · obtain ⟨hl, hw⟩ := (valid_iff _).mp h
    simp only [transform, h, budget, ↓reduceIte, decide_eq_true_eq, hw, true_and]
    by_cases hq : q = 0
    · subst q
      rw [ite_eq_left rfl]
      refine iff_of_true ⟨⟨?_, by decide, by decide, by decide⟩, ?_⟩ ⟨[], List.nil_sublist _, ?_⟩
      · simp [List.range_succ]
      · exact ⟨[[0]], .refl _, by decide, (winner_iff 0 _).mpr (by simp)⟩
      · intro x hx
        simp at hx
    · have hpos := Nat.pos_of_ne_zero hq
      rw [ite_eq_right hq, and_iff_right (election_wf hpos hl), feasible_iff hpos hw]
  · rw [transform, ite_eq_right h]
    have hno : ¬ WellFormed reject := by simp [WellFormed, reject]
    refine iff_of_false (fun a => hno a.1) ?_
    rintro ⟨hw, hf⟩
    obtain ⟨S, hs, hl, hc⟩ := (cover_iff hw).mp hf
    exact h ((valid_iff _).mpr ⟨(cover_size hw hs hl hc).1.ge.trans hs.length_le, hw⟩)

open Cslib.Complexity.Classes.QMA.EnergyTest

private theorem polyCount : PolyRaw fun u : List ℕ × ℕ => u.1.count u.2 := by
  have eq : PolyRaw fun v : (List ℕ × ℕ) × ℕ => decide (v.2 = v.1.2) :=
    (PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.natEq
  refine ((PolyTime.filter (p := fun u x => decide (x = u.2)) PolyRaw.fst eq).comp
    PolyRaw.length).congr fun u => ?_
  simp [List.count_eq_length_filter, beq_eq_decide]

private theorem polyValid : PolyRaw valid := by
  have bound : PolyRaw fun i : ExactCoverBy3SetsInstance => decide (i.2.length < i.1) :=
    ((PolyRaw.snd.comp PolyRaw.length).pair PolyRaw.fst).comp PolyRaw.natLt
  have one : PolyRaw fun v : (ExactCoverBy3SetsInstance × List ℕ) × ℕ =>
      decide (v.1.2.count v.2 = 1) :=
    ((((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp polyCount).pair
      (PolyRaw.const 1)).comp PolyRaw.natEq
  have lt : PolyRaw fun v : (ExactCoverBy3SetsInstance × List ℕ) × ℕ =>
      decide (v.2 < 3 * v.1.1.1) :=
    (PolyRaw.snd.pair ((PolyRaw.const 3).natMul
      (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)))).comp PolyRaw.natLt
  unfold valid
  refine PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (fun a _ => !a) bound bound) ?_
  refine PolyRaw.all_comp PolyRaw.snd (PolyRaw.boolOp (· && ·) ?_ ?_)
  · exact ((PolyRaw.snd.comp PolyRaw.length).pair (PolyRaw.const 3)).comp PolyRaw.natEq
  · exact PolyRaw.all_comp PolyRaw.snd (PolyRaw.boolOp (· && ·) one lt)

private theorem polyBallot {α : Type} [BitstringEncoding α] {p : α → ℕ} {f : α → ℕ → Bool}
    (hp : PolyRaw p) (hr : PolyRaw fun a => List.range (p a))
    (hf : PolyRaw fun v : α × ℕ => f v.1 v.2) : PolyRaw fun a => ballot (p a) (f a) :=
  (PolyTime.filter (p := f) hr hf).append (hp.cons (PolyTime.filter (p := fun a x => !f a x) hr
    (PolyRaw.boolOp (fun b _ => !b) hf hf)))

private theorem polyBudget : PolyRaw budget := polyValid.ite PolyRaw.fst (PolyRaw.const 0)

private theorem budget_le (i : ExactCoverBy3SetsInstance) : budget i ≤ (bitEncode i).length := by
  rw [PolyRaw.encode_prod, List.length_append]
  have := PolyRaw.length_le_encode_list i.2
  unfold budget
  split
  · rename_i h
    have := ((valid_iff i).mp h).1
    omega
  · omega

private theorem polyOpponents : PolyRaw fun i => List.range (3 * budget i + 1) := by
  have hp := ((PolyRaw.const 3).natMul polyBudget).natAdd (PolyRaw.const 1)
  refine hp.range (Polynomial.C 3 * Polynomial.X + Polynomial.C 1) fun i => ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have := budget_le i
  omega

private theorem polyAbove : PolyRaw fun v : (ExactCoverBy3SetsInstance × List ℕ) × ℕ =>
    above (budget v.1.1) v.1.2 v.2 := by
  have hm : PolyRaw fun v : List ℕ × ℕ => decide (v.2 ∈ v.1) := by
    refine (((PolyRaw.const 0).pair polyCount).comp PolyRaw.natLt).congr fun v => ?_
    simp [List.count_pos_iff]
  unfold above
  exact PolyRaw.boolOp (· || ·)
    ((PolyRaw.snd.pair ((PolyRaw.const 3).natMul
      (PolyRaw.fst.comp (PolyRaw.fst.comp polyBudget)))).comp PolyRaw.natEq)
    (((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp hm)

private theorem polyPairedVotes :
    (PolyRaw fun v : ExactCoverBy3SetsInstance × List ℕ => forward (budget v.1) v.2) ∧
    (PolyRaw fun v : ExactCoverBy3SetsInstance × List ℕ => backward (budget v.1) v.2) := by
  have hp : PolyRaw fun v : ExactCoverBy3SetsInstance × List ℕ => 3 * budget v.1 + 1 :=
    PolyRaw.fst.comp (((PolyRaw.const 3).natMul polyBudget).natAdd (PolyRaw.const 1))
  have hr : PolyRaw fun v : ExactCoverBy3SetsInstance × List ℕ => List.range (3 * budget v.1 + 1) :=
    PolyRaw.fst.comp polyOpponents
  constructor
  · exact polyBallot (α := ExactCoverBy3SetsInstance × List ℕ) (p := fun v => 3 * budget v.1 + 1)
      (f := fun v => above (budget v.1) v.2) hp hr polyAbove
  · exact polyBallot (α := ExactCoverBy3SetsInstance × List ℕ) (p := fun v => 3 * budget v.1 + 1)
      (f := fun v x => !above (budget v.1) v.2 x) hp hr
      (PolyRaw.boolOp (fun a _ => !a) polyAbove polyAbove)

private theorem polyTransform : PolyRaw transform := by
  obtain ⟨hf, hg⟩ := polyPairedVotes
  have hp := ((PolyRaw.const 3).natMul polyBudget).natAdd (PolyRaw.const 1)
  have extra : PolyRaw fun i => List.replicate (budget i - 1) (forward (budget i) []) := by
    have h := (polyBudget.natSub (PolyRaw.const 1)).range Polynomial.X fun i => by
      rw [Polynomial.eval_X]
      exact (Nat.sub_le _ _).trans (budget_le i)
    refine (PolyRaw.listMap (f := fun i _ => forward (budget i) []) h
      ((PolyRaw.fst.pair PolyRaw.nil).comp hf)).congr fun i => ?_
    rw [List.map_const', List.length_range]
  have hv : PolyRaw fun i => votes (budget i) i.2 :=
    (PolyRaw.listMap (f := fun i => forward (budget i)) PolyRaw.snd hf).append
      ((PolyRaw.listMap (f := fun i => backward (budget i)) PolyRaw.snd hg).append extra)
  have he : PolyRaw fun i => election (budget i) i.2 :=
    (hp.comp PolyRaw.succ).pair (hv.pair (hp.pair polyBudget))
  have hz : PolyRaw fun i : ExactCoverBy3SetsInstance => decide (i.1 = 0) :=
    (PolyRaw.fst.pair (PolyRaw.const 0)).comp PolyRaw.natEq
  exact polyValid.ite (hz.ite (PolyRaw.const (1, [[0]], 0, 1)) he) (PolyRaw.const reject)

private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode x).elim reject transform)

open FrameLoop in
private theorem polyReduce : IsPolyTime reduce :=
  (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    polyTransform reject).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to CONDORCET CONSTRUCTIVE CONTROL BY DELETING VOTERS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Bartholdi, Tovey, and Trick (1992). -/
public theorem satDec_polyManyOneRed_condorcetConstructiveControlByDeletingVoters :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec condorcetConstructiveControlByDeletingVotersDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets ⟨reduce, polyReduce, fun x => ?_⟩
  rw [Bool.eq_iff_iff]
  unfold exactCoverBy3SetsDec condorcetConstructiveControlByDeletingVotersDec reduce
  rw [bitDecode_bitEncode]
  cases bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none => simp [reject, WellFormed]
  | some i =>
    simp only [decide_eq_true_eq]
    exact (transform_iff i).symm

end MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByDeletingVoters
