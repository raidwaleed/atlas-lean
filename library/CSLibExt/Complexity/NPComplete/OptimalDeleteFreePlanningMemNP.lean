/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OptimalDeleteFreePlanningDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# OPTIMAL DELETE-FREE PLANNING belongs to NP

An instance `(O, I, G, K)` lists actions `O[j] = (pre, add)`, the initial atoms `I`, the goal atoms
`G` and a bound `K`; it is a yes-instance when some plan of at most `K` actions of `O` takes `I` to
a state containing `G` (`OptimalDeleteFreePlanningFeasible`).

* `exists_nodup_result_eq`: a plan can be shortened to one whose actions are pairwise distinct, so
  that it has at most `|O|` actions, without changing the state it reaches. A repeated action finds
  its add list already present, as states only grow, so leaving out every later repetition changes
  no state.
* A certificate lists actions in execution order. The verifier checks that there are at most `K`
  of them and that each belongs to `O`. Starting from `I`, it checks each action's preconditions
  before appending its add list, then checks the goals `G` in the resulting list.
* For a yes-instance, the shortened plan gives an accepted certificate of encoded length at most
  the square of the canonical input length: it has at most `|O|` entries, each copied from `O`.
* `optimalDeleteFreePlanning_mem_NP`: OPTIMAL DELETE-FREE PLANNING belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Short plans -/

private theorem applyAction_eq_some {S S' : Finset ℕ} {o : List ℕ × List ℕ} :
    applyAction S o = some S' ↔ o.1.toFinset ⊆ S ∧ S' = S ∪ o.2.toFinset := by
  unfold applyAction
  split_ifs with h
  · simp only [Option.some.injEq, h, true_and]
    exact eq_comm
  · simp [h]

private theorem result_cons_eq_some {O : List (List ℕ × List ℕ)} {S S' : Finset ℕ}
    {a : Fin O.length} {p : List (Fin O.length)} :
    result O S (a :: p) = some S' ↔
      O[a].1.toFinset ⊆ S ∧ result O (S ∪ O[a].2.toFinset) p = some S' := by
  simp only [result, Option.bind_eq_some_iff, applyAction_eq_some]
  constructor
  · rintro ⟨S₁, ⟨hpre, rfl⟩, h⟩
    exact ⟨hpre, h⟩
  · rintro ⟨hpre, h⟩
    exact ⟨_, ⟨hpre, rfl⟩, h⟩

/-- The plan `p` without the actions of `used` and without repetitions: each action is kept at its
first occurrence. -/
private def shorten {n : ℕ} (used : List (Fin n)) : List (Fin n) → List (Fin n)
  | [] => []
  | a :: p => if a ∈ used then shorten used p else a :: shorten (a :: used) p

/-- In an executable plan, leaving out actions whose add lists are already present changes no
state. -/
private theorem result_shorten {O : List (List ℕ × List ℕ)} :
    ∀ (used p : List (Fin O.length)) {S S' : Finset ℕ},
      (∀ a ∈ used, O[a].2.toFinset ⊆ S) → result O S p = some S' →
        result O S (shorten used p) = some S'
  | _, [], _, _, _, h => h
  | used, a :: p, S, S', hu, h => by
    obtain ⟨hpre, h⟩ := result_cons_eq_some.mp h
    by_cases ha : a ∈ used
    · rw [Finset.union_eq_left.mpr (hu a ha)] at h
      simpa only [shorten, ha, ite_true] using result_shorten used p hu h
    · simp only [shorten, ha, ite_false]
      refine result_cons_eq_some.mpr ⟨hpre, result_shorten (a :: used) p ?_ h⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Finset.subset_union_right
      · exact (hu b hb).trans Finset.subset_union_left

private theorem notMem_shorten {n : ℕ} :
    ∀ (used p : List (Fin n)) {b : Fin n}, b ∈ shorten used p → b ∉ used
  | _, [], _, h => by simp [shorten] at h
  | used, a :: p, b, h => by
    by_cases ha : a ∈ used
    · simp only [shorten, ha, ite_true] at h
      exact notMem_shorten used p h
    · simp only [shorten, ha, ite_false, List.mem_cons] at h
      rcases h with rfl | h
      · exact ha
      · exact fun hb => notMem_shorten (a :: used) p h (List.mem_cons_of_mem a hb)

private theorem nodup_shorten {n : ℕ} : ∀ (used p : List (Fin n)), (shorten used p).Nodup
  | _, [] => List.nodup_nil
  | used, a :: p => by
    by_cases ha : a ∈ used
    · simpa only [shorten, ha, ite_true] using nodup_shorten used p
    · simp only [shorten, ha, ite_false]
      exact List.Nodup.cons (fun h => notMem_shorten (a :: used) p h List.mem_cons_self)
        (nodup_shorten _ p)

private theorem length_shorten_le {n : ℕ} :
    ∀ (used p : List (Fin n)), (shorten used p).length ≤ p.length
  | _, [] => le_rfl
  | used, a :: p => by
    by_cases ha : a ∈ used
    · simp only [shorten, ha, ite_true, List.length_cons]
      exact (length_shorten_le used p).trans (Nat.le_succ _)
    · simp only [shorten, ha, ite_false, List.length_cons]
      exact Nat.succ_le_succ (length_shorten_le _ p)

/-- **Delete-free plans can be shortened to distinct actions.** Let $O = (o_0, \dots, o_{m-1})$ be
a list of actions, each a pair $o_j = (\mathrm{pre}(o_j), \mathrm{add}(o_j))$ of lists of natural
numbers, and call a finite set of natural numbers a state. Applying $o_j$ to a state $S$ gives the
state $S \cup \mathrm{add}(o_j)$ when every element of $\mathrm{pre}(o_j)$ lies in $S$, and is
undefined otherwise; a plan, a list $(j_1, \dots, j_n)$ of positions in $O$, is applied from left to
right and is undefined as soon as one of its actions is inapplicable. If a plan $p$ of length $n$
applied to a state $S$ gives the state $S'$, then some plan $q$ whose positions are pairwise
distinct, of length at most $n$ and at most $m$, applied to $S$ also gives $S'$.

Source: derived here. -/
theorem exists_nodup_result_eq {O : List (List ℕ × List ℕ)} {S S' : Finset ℕ}
    {p : List (Fin O.length)} (h : result O S p = some S') :
    ∃ q : List (Fin O.length), q.Nodup ∧ q.length ≤ p.length ∧ q.length ≤ O.length ∧
      result O S q = some S' :=
  ⟨shorten [] p, nodup_shorten [] p, length_shorten_le [] p,
    by simpa using (nodup_shorten [] p).length_le_card, result_shorten [] p (by simp) h⟩

/-! ### The check on decoded instances -/

private abbrev Certificate := List (List ℕ × List ℕ)

-- The flag records whether every precondition checked so far held. Once false it stays false.
private def step (s : Bool × List ℕ) (o : List ℕ × List ℕ) : Bool × List ℕ :=
  (s.1 && o.1.all (fun f => decide (f ∈ s.2)), s.2 ++ o.2)

private def finish (G : List ℕ) (s : Bool × List ℕ) : Bool :=
  s.1 && G.all (fun g => decide (g ∈ s.2))

private def check (i : OptimalDeleteFreePlanningInstance) (E : Certificate) : Bool :=
  decide (E.length ≤ i.2.2.2) && E.all (fun o => decide (o ∈ i.1)) &&
    finish i.2.2.1 (E.foldl step (true, i.2.1))

private theorem finish_foldl {O : Certificate} (p : List (Fin O.length)) (b : Bool)
    (S G : List ℕ) :
    finish G ((p.map O.get).foldl step (b, S)) = true ↔
      b = true ∧ ∃ T, result O S.toFinset p = some T ∧ G.toFinset ⊆ T := by
  induction p generalizing b S with
  | nil => simp [finish, result, Finset.subset_iff]
  | cons a p ih =>
    simp only [List.map_cons, List.foldl_cons, step, ih, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq, List.toFinset_append, result_cons_eq_some, and_assoc, ← exists_and_left]
    simp [Finset.subset_iff]

private theorem check_sound {i : OptimalDeleteFreePlanningInstance} {E : Certificate}
    (h : check i E = true) : OptimalDeleteFreePlanningFeasible i := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hmem⟩, hrun⟩ := h
  have he : ∃ p : List (Fin i.1.length), p.map i.1.get = E := by
    clear hlen hrun
    induction E with
    | nil => exact ⟨[], rfl⟩
    | cons o E ih =>
      obtain ⟨a, rfl⟩ := List.mem_iff_get.mp (hmem o List.mem_cons_self)
      obtain ⟨p, hp⟩ := ih fun x hx => hmem x (List.mem_cons_of_mem _ hx)
      exact ⟨a :: p, by rw [List.map_cons, hp]⟩
  obtain ⟨p, rfl⟩ := he
  exact ⟨p, by simpa using hlen, ((finish_foldl p true _ _).mp hrun).2⟩

attribute [local fun_prop] PolyRaw.le

private theorem checkPoly :
    PolyRaw (fun z : OptimalDeleteFreePlanningInstance × Certificate => check z.1 z.2) := by
  have hr : PolyRaw (fun z : OptimalDeleteFreePlanningInstance × Certificate =>
      z.2.foldl step (true, z.1.2.1)) := by
    refine PolyRaw.foldl_delimit (α := OptimalDeleteFreePlanningInstance × Certificate)
      (c := fun z => (true, z.1.2.1)) (l := Prod.snd) (f := fun p => step p.2.1 p.2.2)
      (by fun_prop) PolyRaw.snd (by unfold step; fun_prop) ?_
    intro _ s o
    simp only [step, PolyRaw.length_encode_prod, PolyRaw.encode_append, List.length_append,
      PolyRaw.encode_bool, List.length_cons, List.length_nil]
    omega
  have hf : PolyRaw (fun z : List ℕ × Bool × List ℕ => finish z.1 z.2) := by
    unfold finish
    fun_prop
  unfold check
  exact PolyRaw.and_comp (by fun_prop) ((PolyRaw.pair (by fun_prop) hr).comp hf)

/-- **OPTIMAL DELETE-FREE PLANNING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem optimalDeleteFreePlanning_mem_NP :
    optimalDeleteFreePlanningDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  have hcO := polyCanonical_list (polyCanonical_prod hc hc)
  have hdO := polyDecodable_list (polyDecodable_prod hd hd)
  refine mem_NP_of_polyRaw (P := OptimalDeleteFreePlanningFeasible)
    (polyCanonical_prod hcO (polyCanonical_prod hc (polyCanonical_prod hc polyCanonical_nat)))
    (polyDecodable_prod hdO (polyDecodable_prod hd (polyDecodable_prod hd polyDecodable_nat)))
    hcO hdO (fun x => ?_) checkPoly (fun _ _ h => check_sound h) (Polynomial.X ^ 2) ?_
  · cases hx : bitDecode (α := OptimalDeleteFreePlanningInstance) x <;>
      simp [optimalDeleteFreePlanningDec, hx]
  · rintro i ⟨p, hp, S, hres, hG⟩
    obtain ⟨q, -, hqp, hqO, hq⟩ := exists_nodup_result_eq hres
    have hmem : ∀ o ∈ q.map i.1.get, o ∈ i.1 := by
      intro o ho
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp ho
      exact List.get_mem _ _
    refine ⟨q.map i.1.get, ?_, ?_⟩
    · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_map,
        finish_foldl]
      exact ⟨⟨hqp.trans hp, hmem⟩, trivial, S, hq, hG⟩
    · refine (PolyRaw.length_encode_list_le _ (bitEncode i.1).length
        (fun o ho => PolyRaw.length_encode_mem_le (hmem o ho))).trans ?_
      rw [List.length_map, Polynomial.eval_pow, Polynomial.eval_X, sq]
      refine Nat.mul_le_mul (hqO.trans ((PolyRaw.length_le_encode_list _).trans
        (PolyRaw.length_encode_fst_le i))) ?_
      rw [PolyRaw.length_encode_prod i]
      exact Nat.le_add_right _ _

end MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning
