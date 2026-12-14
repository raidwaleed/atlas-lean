/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

/-!
# Geometric point sets and touched sets for binary search trees

This module proves `pointSet_touchedSet`, formalizing the geometric representation of binary
search tree executions from Demaine, Harmon, Iacono, Kane, and Pătraşcu (SODA 2009):
for a request sequence $X = (x_1, \dots, x_m)$ on $n > 0$ keys, its point set
$P(X) = \{(x_t, t) \mid 1 \le t \le m\} \subseteq \mathbb{Z}^2$ is contained in the touched set
$T = \{(a, t) \mid 1 \le t \le m,\; a \in T_t\}$ of any valid execution in `Serves`, and the
cardinality $|T|$ equals the distinct-touch cost $\sum_{t=1}^m |T_t|$.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- The access sequence as integer points, with one-based keys and times. -/
def pointSet {n : ℕ} (requests : List (Fin n)) : Finset (ℤ × ℤ) :=
  Finset.univ.image fun i : Fin requests.length =>
    (((requests.get i).val : ℤ) + 1, (i.val : ℤ) + 1)

/-- The distinct touched keys at each time, embedded in the integer plane. -/
def touchedSet {n : ℕ} (touches : List (Finset (Fin n))) : Finset (ℤ × ℤ) :=
  Finset.univ.biUnion fun i : Fin touches.length =>
    (touches.get i).image fun key => ((key.val : ℤ) + 1, (i.val : ℤ) + 1)

/-- Per-access touched sets retaining the root-starting walk witnesses of `Access`. -/
def TouchTrace {n : ℕ} (start : Tree n) :
    List (Fin n) → List (List Primitive) → Tree n → List (Finset (Fin n)) → Prop
  | [], [], finish, [] => finish = start
  | key :: requests, ops :: plan, finish, touched :: touches =>
      ∃ (mid : Tree n) (s t : Cursor n) (visits : List (Fin n)),
        s.parents = [] ∧ s.tree = start.tree ∧ Walk ops s t visits ∧
          key ∈ visits ∧ t.tree = mid.tree ∧ touched = visits.toFinset ∧
          TouchTrace mid requests plan finish touches
  | _, _, _, _ => False

private lemma touchTrace_of_serves {n : ℕ} (start finish : Tree n)
    (requests : List (Fin n)) (plan : List (List Primitive)) (operationCost : ℕ)
    (hserves : Serves start requests plan finish operationCost) :
    ∃ touches : List (Finset (Fin n)),
      TouchTrace start requests plan finish touches ∧ touches.length = requests.length := by
  induction requests generalizing start plan operationCost with
  | nil =>
      cases plan with
      | nil =>
          exact ⟨[], hserves.1, rfl⟩
      | cons _ _ =>
          exact False.elim hserves
  | cons key requests ih =>
      cases plan with
      | nil =>
          exact False.elim hserves
      | cons ops plan =>
          rcases hserves with ⟨mid, tailCost, hacc, htail, _⟩
          rcases hacc with ⟨s, t, visits, hpar, hst, hwalk, hmem, htt⟩
          obtain ⟨touches, htrace, hlen⟩ := ih mid plan tailCost htail
          refine ⟨visits.toFinset :: touches, ?_, by simp [hlen]⟩
          exact ⟨mid, s, t, visits, hpar, hst, hwalk, hmem, htt, rfl, htrace⟩

private lemma mem_pointSet_iff {n : ℕ} (requests : List (Fin n)) (p : ℤ × ℤ) :
    p ∈ pointSet requests ↔
      ∃ i : Fin requests.length, p = ((requests[i].val : ℤ) + 1, (i.val : ℤ) + 1) := by
  simp only [pointSet, Finset.mem_image, Finset.mem_univ, true_and, List.get_eq_getElem]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩

private lemma mem_touchedSet_iff {n : ℕ} (touches : List (Finset (Fin n))) (p : ℤ × ℤ) :
    p ∈ touchedSet touches ↔
      ∃ i : Fin touches.length, ∃ key : Fin n,
        key ∈ touches[i] ∧ p = ((key.val : ℤ) + 1, (i.val : ℤ) + 1) := by
  simp only [touchedSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    List.get_eq_getElem]
  constructor
  · rintro ⟨i, key, hkey, hp⟩
    exact ⟨i, key, hkey, hp.symm⟩
  · rintro ⟨i, key, hkey, hp⟩
    exact ⟨i, key, hkey, hp.symm⟩

private lemma touchTrace_request_mem {n : ℕ} {start finish : Tree n}
    {requests : List (Fin n)} {plan : List (List Primitive)} {touches : List (Finset (Fin n))}
    (htrace : TouchTrace start requests plan finish touches)
    (hlen : touches.length = requests.length) (i : Fin requests.length) :
    requests[i] ∈ touches[i.cast hlen.symm] := by
  induction requests generalizing start plan touches with
  | nil =>
      exact Fin.elim0 i
  | cons key requests ih =>
      cases plan with
      | nil =>
          cases touches <;> exact False.elim htrace
      | cons ops plan =>
          cases touches with
          | nil =>
              exact False.elim htrace
          | cons touched touches =>
              rcases htrace with ⟨mid, s, t, visits, _, _, _, hmem, _, rfl, htail⟩
              have hlen' : touches.length = requests.length := by simpa using hlen
              refine Fin.cases ?_ ?_ i
              · simpa [List.mem_toFinset] using hmem
              · intro j
                simpa using ih htail hlen' j

private lemma sum_fin_eq_list_map_sum {α : Type*} (l : List α) (f : α → ℕ) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  induction l with
  | nil =>
      simp
  | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      exact Fin.sum_univ_succ (fun i : Fin (l.length + 1) => f ((a :: l).get i))

private lemma card_touchedSet_eq_sum {n : ℕ} (touches : List (Finset (Fin n))) :
    (touchedSet touches).card = (touches.map Finset.card).sum := by
  unfold touchedSet
  rw [Finset.card_biUnion]
  · calc
      ∑ i : Fin touches.length,
          ((touches.get i).image fun key => ((key.val : ℤ) + 1, (i.val : ℤ) + 1)).card
        = ∑ i : Fin touches.length, (touches.get i).card := by
            refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ ?_
            intro a b hab
            have hval : (a.val : ℤ) + 1 = (b.val : ℤ) + 1 := congrArg Prod.fst hab
            exact Fin.ext (by omega)
      _ = (touches.map Finset.card).sum := sum_fin_eq_list_map_sum touches Finset.card
  · intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    rcases Finset.mem_image.mp hpi with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hpj with ⟨_, _, heq⟩
    have hval : (j.val : ℤ) + 1 = (i.val : ℤ) + 1 := congrArg Prod.snd heq
    exact hij (Fin.ext (by omega))

/-- **Point set of an access sequence and touched set of a BST execution.**
For requests `X = (x₁, …, xₘ)` on `n > 0` keys, the point set is
`P(X) = {(xₜ, t) | 1 ≤ t ≤ m}` in the integer plane, with keys horizontal and time vertical.
Every execution in `Serves` has a trace of its legal root-starting accesses, each visiting
its request and using the permitted edge moves and rotations. If `Tₜ` is the set of distinct
keys visited in access `t`, the touched set is `{(a, t) | 1 ≤ t ≤ m, a ∈ Tₜ}` and contains
`P(X)`. Its cardinality equals `∑ₜ |Tₜ|`, the execution cost in the distinct-touch model.
The `operationCost` parameter of `Serves` counts primitive operations plus one per request;
it can differ from this distinct-touch cost when keys are revisited. Both keys and times
are relabeled from zero-based indices by adding one; `Tree n` supplies `n > 0`.

Source: Erik D. Demaine, Dion Harmon, John Iacono, Daniel Kane and Mihai Pătraşcu,
"The Geometry of Binary Search Trees", SODA (2009).
-/
theorem pointSet_touchedSet {n : ℕ} (start finish : Tree n)
    (requests : List (Fin n)) (plan : List (List Primitive)) (operationCost : ℕ)
    (hserves : Serves start requests plan finish operationCost) :
    ∃ touches : List (Finset (Fin n)),
      TouchTrace start requests plan finish touches ∧ touches.length = requests.length ∧
      (∀ p : ℤ × ℤ, p ∈ pointSet requests ↔
        ∃ i : Fin requests.length,
          p = ((requests[i].val : ℤ) + 1, (i.val : ℤ) + 1)) ∧
      (∀ p : ℤ × ℤ, p ∈ touchedSet touches ↔
        ∃ i : Fin touches.length, ∃ key : Fin n,
          key ∈ touches[i] ∧ p = ((key.val : ℤ) + 1, (i.val : ℤ) + 1)) ∧
      pointSet requests ⊆ touchedSet touches ∧
      (touchedSet touches).card = (touches.map Finset.card).sum := by
  obtain ⟨touches, htrace, hlen⟩ := touchTrace_of_serves start finish requests plan
    operationCost hserves
  refine ⟨touches, htrace, hlen, mem_pointSet_iff requests, mem_touchedSet_iff touches, ?_,
    card_touchedSet_eq_sum touches⟩
  intro p hp
  rcases (mem_pointSet_iff requests p).mp hp with ⟨i, rfl⟩
  refine (mem_touchedSet_iff touches _).mpr ?_
  exact ⟨i.cast hlen.symm, requests[i], touchTrace_request_mem htrace hlen i, rfl⟩

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
