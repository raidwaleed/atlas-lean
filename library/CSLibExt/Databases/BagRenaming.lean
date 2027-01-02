/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryBagContainment
public import CSLibExt.Databases.ConjunctiveQueryCores
public import CSLibExt.Databases.ConjunctiveQueryViews
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.Multiset.MapFold

/-!
# Variable renaming for conjunctive queries with repeated atoms

The head is an ordered list, but the body is compared as a multiset. In particular, an
empty set of variables allows repeated nullary atoms, not just an empty query body.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.BagRenaming

open BagContainment (bodyVars)
open ViewUnfolding (Atom renameAtom)

/-- A constant-free conjunctive query without inequalities over a schema `S`, with output
arity `k`. Every head variable occurs in the body. Both lists may contain repetitions. -/
structure Query (S : WithConstants.Schema) (k : ℕ) where
  /-- The head and body in the variable-only query syntax. -/
  cq : CQ
  /-- Every output variable occurs in a body atom. -/
  safe : cq.head.toFinset ⊆ bodyVars cq
  /-- Each relation belongs to the schema and takes its declared number of arguments. -/
  typed : ∀ a ∈ cq.body, a.1 ∈ S.rels ∧ a.2.length = S.arity a.1
  /-- Count output positions, including repeated variables. -/
  arity : cq.head.length = k

/-- Apply a bijection between two finite sets of variable names on its domain, leaving names
outside the domain unchanged. Only the restriction to the domain is required to be bijective. -/
def rename {s t : Finset ℕ} (e : ↥s ≃ ↥t) (x : ℕ) : ℕ :=
  if hx : x ∈ s then e ⟨x, hx⟩ else x

variable {S : WithConstants.Schema} {k : ℕ}

/-- Two constant-free conjunctive queries without inequalities, over the same schema and with
the same output arity, are isomorphic for bag semantics if a bijection of their occurring
variables takes the first head to the second in order and the first body to the second as a
multiset. Head variables occur in the body. Renaming preserves relation names, argument order
and repeated positions. Body atoms can be reordered, but no occurrence can be dropped.

Source: [S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*
(§3.2, p. 62; §4.2, pp. 63–64; §5, p. 65)][chaudhuri1993optimization] (not read; unverified). -/
def Isomorphic (Q Q' : Query S k) : Prop :=
  ∃ e : ↥(bodyVars Q.cq) ≃ ↥(bodyVars Q'.cq),
    Q.cq.head.map (rename e) = Q'.cq.head ∧
    (Q.cq.body : Multiset Atom).map (renameAtom (rename e)) = Q'.cq.body

/-- For two constant-free conjunctive queries without inequalities over a common schema,
with equal output arity and every head variable in the body, bag isomorphism is equivalent
to a bijection on occurring variables preserving the ordered head and all atom multiplicities
after renaming. If both sets of variables are empty, there is exactly one bijection, and
isomorphism reduces to multiset equality of the original bodies, including any nullary atoms.
Derived here from the bag definition. -/
theorem isomorphism_iff_counts (Q Q' : Query S k) :
    (Isomorphic Q Q' ↔ ∃ e : ↥(bodyVars Q.cq) ≃ ↥(bodyVars Q'.cq),
      Q.cq.head.map (rename e) = Q'.cq.head ∧
      ∀ a, ((Q.cq.body : Multiset Atom).map (renameAtom (rename e))).count a =
        (Q'.cq.body : Multiset Atom).count a) ∧
    (bodyVars Q.cq = ∅ → bodyVars Q'.cq = ∅ →
      (∃ e : ↥(bodyVars Q.cq) ≃ ↥(bodyVars Q'.cq), ∀ e', e' = e) ∧
      (Isomorphic Q Q' ↔ (Q.cq.body : Multiset Atom) = Q'.cq.body)) := by
  constructor
  · simp only [Isomorphic, Multiset.ext]
  intro h h'
  let _ : IsEmpty ↥(bodyVars Q.cq) := Finset.isEmpty_coe_sort.mpr h
  let _ : IsEmpty ↥(bodyVars Q'.cq) := Finset.isEmpty_coe_sort.mpr h'
  let e := Equiv.equivOfIsEmpty ↥(bodyVars Q.cq) ↥(bodyVars Q'.cq)
  have head_nil (q : Query S k) (hq : bodyVars q.cq = ∅) : q.cq.head = [] := by
    simpa [hq] using q.safe
  have fix (f : ↥(bodyVars Q.cq) ≃ ↥(bodyVars Q'.cq)) : renameAtom (rename f) = id := by
    have hr : rename f = id := by
      funext x
      exact dite_eq_right (by simp [h])
    rw [hr]
    funext a
    simp [renameAtom]
  refine ⟨⟨e, fun _ => Subsingleton.elim _ _⟩, ?_⟩
  constructor
  · rintro ⟨f, _, hb⟩
    rwa [fix f, Multiset.map_id] at hb
  · intro hb
    refine ⟨e, ?_, ?_⟩
    · simp [head_nil Q h, head_nil Q' h']
    · rwa [fix e, Multiset.map_id]

end Cslib.Databases.ConjunctiveQueries.BagRenaming
