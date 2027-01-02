/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Matching.SlotSpecificBranchChoice

/-!
# Slot-specific branch choice is bilaterally substitutable

In matching with slot-specific priorities, the choice function of a branch, computed slot by slot
(`SlotSpecificBranchChoice.branchChoiceFn`), satisfies irrelevance of rejected contracts and is
bilaterally substitutable, for every number of slots and all slot priorities.

## Main statement

* `satisfiesIRC_and_isBilaterallySubstitutable_branchChoiceFn`

## Proof

Removing a rejected contract changes no slot, and adding a contract of an agent who is new to the
offered set leaves every slot weakly better off
(`SlotSpecificPriorities.slotAssignment_erase_and_union`). The first fact gives irrelevance of
rejected contracts. For bilateral substitutability, suppose that no contract of `Y` names the agent
of `z` or of `z'`, and that `z` is rejected from `Y ∪ {z}` but chosen from `Y ∪ {z, z'}`. Then `z`
names the branch. By irrelevance of rejected contracts `z'` is chosen as well, and `z` and `z'` are
distinct, so their agents differ. In the choice from `Y ∪ {z}` the contract `z` is available to
every slot, and every slot takes something that it ranks above `z`. Offering `z'` too leaves every
slot weakly better off, so no slot takes `z`, a contradiction.

## References

* S. D. Kominers and T. Sönmez, *Matching with slot-specific priorities: Theory*, Theoretical
  Economics 11 (2016), 683–710, Section 2.2, Lemma 1, and Appendix, Lemma A.1 and the proof of
  Lemma 1 (not read; unverified).
-/

public section

namespace Domains.Economics.Matching.SlotSpecificBranchChoice

open Finset MathlibExt.Order MathlibExt.GameTheory.Matching.SlotSpecificPriorities
  Domains.Economics.Matching.BranchChoiceConditions

variable {I B X : Type*} [DecidableEq X] [DecidableEq I] [DecidableEq B]
  {agent : X → I} {branch : X → B} {q : B → ℕ}
  {slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b })}

-- The slots of `b` see only the offered contracts with `b`.
private theorem slotAssignment_filter (Y : Finset X) (b : B) :
    slotAssignment agent branch q slotPrio (Y.filter fun x => branch x = b) b =
      slotAssignment agent branch q slotPrio Y b := by
  refine eq_slotAssignment fun ℓ => ?_
  have h := isSlotChoice_slotAssignment (agent := agent) (slotPrio := slotPrio)
    (Y.filter fun x => branch x = b) b ℓ
  have hc : ∀ m, m ∈ slotCandidates agent branch q (Y.filter fun x => branch x = b) b
        (slotAssignment agent branch q slotPrio (Y.filter fun x => branch x = b) b) ℓ ↔
      m ∈ slotCandidates agent branch q Y b
        (slotAssignment agent branch q slotPrio (Y.filter fun x => branch x = b) b) ℓ := by
    rintro (_ | m)
    · exact iff_of_true (none_mem_slotCandidates _ _ _ _ _ _ _)
        (none_mem_slotCandidates _ _ _ _ _ _ _)
    · rw [mem_slotCandidates_some, mem_slotCandidates_some, mem_filter, and_iff_left m.2]
  exact ⟨(hc _).1 h.1, fun m' hm' => h.2 m' ((hc _).2 hm')⟩

-- A chosen contract is offered and names the branch.
private theorem mem_of_mem_branchChoice {Y : Finset X} {b : B} {x : X}
    (hx : x ∈ branchChoice agent branch q slotPrio Y b) : x ∈ Y ∧ branch x = b := by
  obtain ⟨ℓ, hℓ⟩ := mem_branchChoice.1 hx
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hℓ
  have hc := (isSlotChoice_slotAssignment (agent := agent) (slotPrio := slotPrio) Y b ℓ).1
  rw [hm] at hc
  exact ⟨((mem_slotCandidates_some agent branch q).1 hc).1, m.2⟩

-- A branch takes at most one contract of each agent.
private theorem eq_of_agent_eq {Y : Finset X} {b : B} {x x' : X}
    (hx : x ∈ branchChoice agent branch q slotPrio Y b)
    (hx' : x' ∈ branchChoice agent branch q slotPrio Y b) (h : agent x = agent x') : x = x' := by
  have key : ∀ (ℓ ℓ' : Fin (q b)) (m m' : { x : X // branch x = b }), ℓ.val < ℓ'.val →
      slotAssignment agent branch q slotPrio Y b ℓ = some m →
      slotAssignment agent branch q slotPrio Y b ℓ' = some m' → agent m.val ≠ agent m'.val := by
    intro ℓ ℓ' m m' hlt hm hm'
    have hc := (isSlotChoice_slotAssignment (agent := agent) (slotPrio := slotPrio) Y b ℓ').1
    rw [hm'] at hc
    have := ((mem_slotCandidates_some agent branch q).1 hc).2 ℓ hlt
    rw [hm] at this
    exact fun he => this (congrArg some he)
  obtain ⟨ℓ, hℓ⟩ := mem_branchChoice.1 hx
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 hℓ
  obtain ⟨ℓ', hℓ'⟩ := mem_branchChoice.1 hx'
  obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.1 hℓ'
  rcases lt_trichotomy ℓ.val ℓ'.val with hlt | heq | hlt
  · exact absurd h (key ℓ ℓ' m m' hlt hm hm')
  · obtain rfl := Fin.ext heq
    rw [Option.some_inj.1 (hm.symm.trans hm')]
  · exact absurd h.symm (key ℓ' ℓ m' m hlt hm' hm)

private theorem branchChoice_insert_of_notMem {Y : Finset X} {b : B} {z : X}
    (h : z ∉ branchChoice agent branch q slotPrio (insert z Y) b) :
    branchChoice agent branch q slotPrio Y b =
      branchChoice agent branch q slotPrio (insert z Y) b := by
  by_cases hz : z ∈ Y
  · rw [insert_eq_of_mem hz]
  have hs := (slotAssignment_erase_and_union (agent := agent) (branch := branch) (q := q)
    (slotPrio := slotPrio) b).1 (insert z Y) z (mem_insert_self z Y) h
  rw [erase_insert hz] at hs
  ext x
  simp only [mem_branchChoice, hs]

/-- **Slot-specific branch choice satisfies irrelevance of rejected contracts and is bilaterally
substitutable.** In matching with slot-specific priorities, let $X$ be a finite set of contracts,
each naming an agent and a branch, and let each branch $b$ have $q_b$ slots, listed in an order of
precedence, each with a priority: a strict total order on the contracts with $b$ and the slot's null
contract. The choice $C_b(Y)$ of $b$ from $Y \subseteq X$ is computed slot by slot: in the order of
precedence, each slot takes the option it ranks highest among the null contract and the contracts of
$Y$ with $b$ whose agents the earlier slots have not taken, and $C_b(Y)$ is the set of the real
contracts taken (`branchChoiceFn`). For every branch $b$ and every $Y \subseteq X$:

1. for every $z \in X$, if $z \notin C_b(Y \cup \{z\})$, then $C_b(Y) = C_b(Y \cup \{z\})$;
2. for all $z, z' \in X$ whose agents, equal or not, are named in no contract of $Y$, if
   $z \notin C_b(Y \cup \{z\})$, then $z \notin C_b(Y \cup \{z, z'\})$.

Source: [Kominers and Sönmez, *Matching with slot-specific priorities: Theory* (Section 2.2,
Lemma 1, and Appendix, Lemma A.1 and the proof of Lemma 1)][kominers2016matching] (not read;
unverified). -/
theorem satisfiesIRC_and_isBilaterallySubstitutable_branchChoiceFn [Fintype X] (agent : X → I)
    (branch : X → B) (q : B → ℕ)
    (slotPrio : ∀ (b : B), Fin (q b) → StrictTotalOrder (Option { x : X // branch x = b }))
    (b : B) :
    SatisfiesIRC (branchChoiceFn agent branch q slotPrio b) ∧
      IsBilaterallySubstitutable agent (branchChoiceFn agent branch q slotPrio b) := by
  refine ⟨fun z _ Y _ hz => ?_, fun z _ z' _ Y _ hzY hz'Y hz hmem => ?_⟩
  · rw [branchChoiceFn_choose] at hz
    rw [branchChoiceFn_choose, branchChoiceFn_choose]
    exact branchChoice_insert_of_notMem hz
  rw [branchChoiceFn_choose] at hz hmem
  have hzb := (mem_of_mem_branchChoice hmem).2
  -- By irrelevance of rejected contracts, `z'` is chosen too.
  have hmem' : z' ∈ branchChoice agent branch q slotPrio (insert z (insert z' Y)) b := by
    by_contra h
    rw [insert_comm] at h hmem
    exact hz ((branchChoice_insert_of_notMem h).symm ▸ hmem)
  have hz'b := (mem_of_mem_branchChoice hmem').2
  have hne : agent z ≠ agent z' := fun h => by
    obtain rfl := eq_of_agent_eq hmem hmem' h
    exact hz (by rwa [insert_eq_of_mem (mem_insert_self z Y)] at hmem)
  have hagent : ∀ y ∈ Y, agent y ≠ agent z ∧ agent y ≠ agent z' := fun y hy =>
    ⟨fun h => hzY (mem_image.2 ⟨y, hy, h⟩), fun h => hz'Y (mem_image.2 ⟨y, hy, h⟩)⟩
  have hset : (insert z (insert z' Y)).filter (fun x => branch x = b) =
      (insert z Y).filter (fun x => branch x = b) ∪ {z'} := by
    ext x
    simp only [mem_filter, mem_insert, mem_union, mem_singleton]
    constructor
    · rintro ⟨h | h | h, hb⟩
      exacts [Or.inl ⟨Or.inl h, hb⟩, Or.inr h, Or.inl ⟨Or.inr h, hb⟩]
    · rintro (⟨h | h, hb⟩ | rfl)
      exacts [⟨Or.inl h, hb⟩, ⟨Or.inr (Or.inr h), hb⟩, ⟨Or.inr (Or.inl rfl), hz'b⟩]
  -- Every slot does weakly better once `z'` is offered.
  have hbetter := (slotAssignment_erase_and_union (agent := agent) (branch := branch) (q := q)
    (slotPrio := slotPrio) b).2 (agent z') ((insert z Y).filter fun x => branch x = b) {z'}
    (fun y hy => by
      obtain ⟨hy, hb⟩ := mem_filter.1 hy
      refine ⟨hb, ?_⟩
      rcases mem_insert.1 hy with rfl | hy
      exacts [hne, (hagent y hy).2])
    (fun w hw => by
      obtain rfl := mem_singleton.1 hw
      exact ⟨hz'b, rfl⟩)
  rw [← hset, slotAssignment_filter, slotAssignment_filter] at hbetter
  obtain ⟨ℓ, hℓ⟩ := mem_branchChoice.1 hmem
  obtain ⟨m, hm, hmz⟩ := Option.map_eq_some_iff.1 hℓ
  rcases hbetter ℓ with heq | hlt
  · exact hz (mem_branchChoice.2 ⟨ℓ, by rw [← heq]; exact hℓ⟩)
  -- `z` is available to the slot when `z'` is not offered.
  rw [hm] at hlt
  have hcand : some m ∈ slotCandidates agent branch q (insert z Y) b
      (slotAssignment agent branch q slotPrio (insert z Y) b) ℓ := by
    refine (mem_slotCandidates_some agent branch q).2 ⟨hmz ▸ mem_insert_self z Y, fun ℓ' _ h => ?_⟩
    obtain ⟨m', hm', hag⟩ := Option.map_eq_some_iff.1 h
    have hch : m'.val ∈ branchChoice agent branch q slotPrio (insert z Y) b :=
      mem_branchChoice.2 ⟨ℓ', by rw [hm']; rfl⟩
    rw [hmz] at hag
    rcases mem_insert.1 (mem_of_mem_branchChoice hch).1 with h | h
    · exact hz (h ▸ hch)
    · exact (hagent _ h).1 hag
  have hslot := isSlotChoice_slotAssignment (agent := agent) (slotPrio := slotPrio)
    (insert z Y) b ℓ
  have hneq : slotAssignment agent branch q slotPrio (insert z Y) b ℓ ≠ some m := fun h =>
    hz (mem_branchChoice.2 ⟨ℓ, by rw [h]; exact congrArg some hmz⟩)
  exact (slotPrio b ℓ).irrefl _ ((slotPrio b ℓ).trans hlt (hslot.2 _ hcand hneq))

end Domains.Economics.Matching.SlotSpecificBranchChoice
