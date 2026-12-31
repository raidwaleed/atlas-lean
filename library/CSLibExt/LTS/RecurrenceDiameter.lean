/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.LoopFreePaths
public import Cslib.Foundations.Semantics.LTS.Relation
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Find
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Sheeran–Singh–Stålmarck k-induction with path constraints

`Cslib.LTS.Relation.toLTS T ()` gives every edge of `T` the single label `()`. A path uses
only the first `n + 1` states of a sequence, so a deadlock needs no successor. We use
`Cslib.LTS.FiniteRun`, `Cslib.LTS.LoopFreePath`, `Cslib.LTS.shortest_loopFreePath` and
`Cslib.LTS.LoopFreePath.subpath`. Unlike `Cslib.LTS.k_induction_finiteRun`, the step here
only tests loop-free runs.

## References

* [The Mathlib Community, *Mathlib* (Nat.find_min, Nat.card_le_card_of_injective and
  Nat.sSup_mem)][mathlib-v4-36-0]
* [M. Sheeran, S. Singh and G. Stålmarck, *Checking safety properties using induction and a
  SAT-solver* (FMCAD 2000, LNCS 1954, Springer, pp. 127–144 in the published citation,
  DOI 10.1007/3-540-40922-X_8)][sheeran2000safetyAuthor] (not read; unverified)
-/

namespace Cslib.LTS.RecurrenceDiameter

variable {S : Type*}

/-- Every state on every initial path of length at most `k` satisfies `P`. -/
@[expose] public def Base (I : Set S) (T : S → S → Prop) (P : Set S) (k : ℕ) : Prop :=
  ∀ n ≤ k, ∀ ss : ℕ → S, ss 0 ∈ I → (Relation.toLTS T ()).FiniteRun ss n →
    ∀ i ≤ n, ss i ∈ P

/-- On any loop-free path of length `k + 1`, not necessarily initial, safety of the first
`k + 1` states implies safety of the last state. -/
@[expose] public def Step (T : S → S → Prop) (P : Set S) (k : ℕ) : Prop :=
  ∀ ss : ℕ → S, (Relation.toLTS T ()).LoopFreePath ss (k + 1) →
    (∀ i ≤ k, ss i ∈ P) → ss (k + 1) ∈ P

private lemma sound_of_checks {I P : Set S} {T : S → S → Prop} {k : ℕ}
    (hb : Base I T P k) (hs : Step T P k) : (Relation.toLTS T ()).IsPSafe I P := by
  classical
  apply isPSafe_iff_forall_finiteRun.mpr
  intro ss n hi hr
  by_contra hbad
  let bad (m : ℕ) := ∃ p : ℕ → S, p 0 ∈ I ∧ (Relation.toLTS T ()).FiniteRun p m ∧ p m ∉ P
  have hex : ∃ m, bad m := ⟨n, ss, hi, hr, hbad⟩
  let m := Nat.find hex
  obtain ⟨p, hp, hrun, hlast⟩ := Nat.find_spec hex
  have hfree : (Relation.toLTS T ()).LoopFreePath p m := by
    refine shortest_loopFreePath hrun fun q l hq hstart hend => Nat.find_min' hex ?_
    exact ⟨q, hstart.symm ▸ hp, hq, hend.symm ▸ hlast⟩
  have hpre (i : ℕ) (hi : i < m) : p i ∈ P := by
    by_contra h
    exact Nat.find_min hex hi ⟨p, hp, finiteRun_mono hrun hi.le, h⟩
  apply hlast
  by_cases hmk : m ≤ k
  · exact hb m hmk p hp hrun m le_rfl
  · have hw := hfree.subpath (j := m - (k + 1)) (k := k + 1) (by omega)
    have h := hs _ hw (fun i hi => hpre (i + (m - (k + 1))) (by omega))
    change p (k + 1 + (m - (k + 1))) ∈ P at h
    rw [show k + 1 + (m - (k + 1)) = m by omega] at h
    exact h

/-- **Soundness of k-induction with path constraints.** Let `S` be finite, `I` the initial
states, `T` any transition relation, and `P` the property. If some natural `k` passes both
the base check through `k` and the loop-free step at `k + 1`, every state reachable from `I`
is in `P`. The hypothesis `_hfin` records the stated finiteness of `S`; a shortest failing
run suffices for soundness even without it.

Source: [M. Sheeran, S. Singh and G. Stålmarck, *Checking safety properties using induction
and a SAT-solver* (FMCAD 2000, LNCS 1954, published pp. 127–144,
induction with path constraints)][sheeran2000safetyAuthor] (not read; unverified) -/
public theorem loop_free_sound (S : Type*) [_hfin : Finite S] (I : Set S) (T : S → S → Prop)
    (P : Set S) (h : ∃ k : ℕ, Base I T P k ∧ Step T P k) :
    ∀ x ∈ I, ∀ y, Relation.ReflTransGen T x y → y ∈ P := by
  obtain ⟨k, hb, hs⟩ := h
  intro x hx y hxy
  apply sound_of_checks hb hs
  refine ⟨x, hx, (reflTransGen_unlabelledTr_iff _).mp ?_⟩
  exact Relation.ReflTransGen.mono (r := T) (fun _ _ ht => ⟨(), ht⟩) x y hxy

/-- The supremum of loop-free path lengths in edges, regardless of initial states. For a finite
nonempty state space this is a maximum. The supremum of the empty set of naturals is zero. -/
@[expose] public noncomputable def rd (T : S → S → Prop) : ℕ :=
  sSup {n | ∃ ss, (Relation.toLTS T ()).LoopFreePath ss n}

/-- **Recurrence diameter.** In a finite nonempty state space the recurrence diameter is the
maximum length of a loop-free path in the transition relation `T`. -/
public theorem recurrenceDiameter_isGreatest (S : Type*) [Finite S] [Nonempty S]
    (T : S → S → Prop) :
    IsGreatest {n | ∃ ss, (Relation.toLTS T ()).LoopFreePath ss n} (rd T) := by
  let lengths := {n | ∃ ss, (Relation.toLTS T ()).LoopFreePath ss n}
  have hb : BddAbove lengths := by
    refine ⟨Nat.card S, ?_⟩
    rintro n ⟨ss, _, hinj⟩
    have h := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_fin] at h
    exact (Nat.le_succ n).trans h
  obtain ⟨s⟩ := ‹Nonempty S›
  have h0 : 0 ∈ lengths := ⟨fun _ => s, finiteRun_zero, fun i j _ => by omega⟩
  exact ⟨Nat.sSup_mem ⟨0, h0⟩ hb, fun _ hn => le_csSup hb hn⟩

/-- **Empty transition relation.** With no edges the recurrence diameter is zero, including
when the finite state space itself is empty. -/
public theorem recurrenceDiameter_zero (S : Type*) [Finite S] (T : S → S → Prop)
    (hT : ∀ x y, ¬T x y) : rd T = 0 := by
  rcases isEmpty_or_nonempty S with he | hn
  · exact Nat.eq_zero_of_le_zero (csSup_le' (by rintro _ ⟨ss, _⟩; exact isEmptyElim (ss 0)))
  obtain ⟨ss, hrun, _⟩ := (recurrenceDiameter_isGreatest S T).1
  by_contra h
  obtain ⟨l, hl⟩ := hrun 0 (Nat.pos_of_ne_zero h)
  exact hT _ _ (by simpa [Relation.toLTS] using hl)

/-- **Completeness from the recurrence diameter onward.** For finite `S`, initial set `I`,
arbitrary relation `T` and safety property `P`, if every reachable state is in `P`, both
checks pass at every depth `k` at least the recurrence diameter.

Source: [M. Sheeran, S. Singh and G. Stålmarck, *Checking safety properties using induction
and a SAT-solver* (FMCAD 2000, LNCS 1954, published pp. 127–144,
induction with path constraints)][sheeran2000safetyAuthor] (not read; unverified) -/
public theorem loop_free_complete_of_le (S : Type*) [Finite S] (I : Set S) (T : S → S → Prop)
    (P : Set S) (hsafe : ∀ x ∈ I, ∀ y, Relation.ReflTransGen T x y → y ∈ P)
    (k : ℕ) (hk : rd T ≤ k) : Base I T P k ∧ Step T P k := by
  constructor
  · intro n _ ss hi hr i hin
    apply hsafe (ss 0) hi
    have h := (reflTransGen_unlabelledTr_iff _).mpr (finiteRun_canReach (finiteRun_mono hr hin))
    refine Relation.ReflTransGen.mono (p := T) ?_ _ _ h
    rintro x y ⟨⟨⟩, hxy⟩
    exact hxy
  · intro ss hfree _
    have : Nonempty S := ⟨ss 0⟩
    have h : k + 1 ≤ rd T := (recurrenceDiameter_isGreatest S T).2 ⟨ss, hfree⟩
    exact (Nat.not_succ_le_self k (h.trans hk)).elim

/-- **Completeness at the recurrence diameter.** In a finite system with arbitrary relation `T`,
if every state reachable from `I` satisfies `P`, the base and loop-free step hold at the
recurrence diameter. This is `loop_free_complete_of_le` at equality.

Source: [M. Sheeran, S. Singh and G. Stålmarck, *Checking safety properties using induction
and a SAT-solver* (FMCAD 2000, LNCS 1954, published pp. 127–144,
induction with path constraints)][sheeran2000safetyAuthor] (not read; unverified) -/
public theorem loop_free_complete (S : Type*) [Finite S] (I : Set S) (T : S → S → Prop)
    (P : Set S) (hsafe : ∀ x ∈ I, ∀ y, Relation.ReflTransGen T x y → y ∈ P) :
    Base I T P (rd T) ∧ Step T P (rd T) :=
  loop_free_complete_of_le S I T P hsafe (rd T) le_rfl

end Cslib.LTS.RecurrenceDiameter
