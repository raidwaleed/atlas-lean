/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.EGraphs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for the terms an e-graph represents

The clauses of `EGraph.Representation` determine the three relations, and canonicalizing an e-node
does not change the terms it represents. The examples use constants `a` and `b`, a unary symbol `f`
and a binary symbol `h`.

* The e-graph with the one e-class `C = {a, f(C)}` represents exactly `a, f(a), f(f(a)), …`, which
  are infinitely many terms.
* The e-graph with the one e-class `C = {f(C)}` represents no term.
* The e-graph with the e-classes `A = {a}`, `B = {b}` and `{h(A, B)}` represents exactly `a`, `b`
  and `h(a, b)`, and so not `h(b, a)`.
* In an e-graph with two equivalent ids, one id is canonical and the other is not.

Representation does not use the hashcons, which is empty in these examples.
-/

namespace CSLibExtTest.AutomatedReasoning.EGraphs

open FirstOrder FirstOrder.Language
open WantedExt.ComputerScience.EGraphsWanted WantedExt.ComputerScience.EGraphsWanted.EGraph

/-! ### General properties -/

section General

universe u v w

variable {L : Language.{u, v}} {I : Type w} (g : EGraph L I)

-- The clauses determine the relations.
example : Subsingleton (Representation g) where
  allEq r s := by
    have hc {c : EClass L I} {t : L.Term Empty} (h : ∀ n, r.enode n t ↔ s.enode n t) :
        r.eclass c t ↔ s.eclass c t := by simp only [r.eclass_iff, s.eclass_iff, h]
    have hn (t : L.Term Empty) : ∀ n, r.enode n t ↔ s.enode n t := by
      induction t with
      | var x => exact x.elim
      | func f ts ih =>
        intro n
        rw [r.enode_iff, s.enode_iff]
        refine exists_congr fun us => and_congr_right fun hus => forall_congr' fun i => hc ?_
        obtain ⟨m, k, a⟩ := n
        cases hus
        exact ih i
    have hg (t : L.Term Empty) : r.graph t ↔ s.graph t := by
      simp only [r.graph_iff, s.graph_iff, hc (hn t)]
    cases r
    cases s
    congr
    · exact funext fun t => propext (hg t)
    · exact funext fun c => funext fun t => propext (hc (hn t))
    · exact funext fun n => funext fun t => propext (hn t n)

-- The id `a` refers to the e-class `M[a]`.
example (a : I) : g.eclassOf a = g.M a := ((g.rel_iff_M_eq a _).1 (g.U.rel_find a)).symm

-- An e-node represents the same terms as its canonical form.
example (n : ENode L I) (t : L.Term Empty) :
    (representation g).enode (g.canonicalize n) t ↔ (representation g).enode n t := by
  have h (a : I) : g.M (g.U.find a) = g.M a := ((g.rel_iff_M_eq a _).1 (g.U.rel_find a)).symm
  rw [(representation g).enode_iff, (representation g).enode_iff]
  simp only [canonicalize, h]

end General

/-! ### Terms and e-nodes of the examples -/

private inductive Symbol : ℕ → Type
  | a : Symbol 0
  | b : Symbol 0
  | f : Symbol 1
  | h : Symbol 2

private abbrev L : Language := ⟨Symbol, fun _ => Empty⟩

private abbrev Tm := L.Term Empty
private abbrev a : Tm := Term.func (L := L) Symbol.a ![]
private abbrev b : Tm := Term.func (L := L) Symbol.b ![]
private abbrev f (t : Tm) : Tm := Term.func (L := L) Symbol.f ![t]
private abbrev h (s t : Tm) : Tm := Term.func (L := L) Symbol.h ![s, t]

variable {I : Type}

private abbrev nodeA : ENode L I := ⟨0, .a, ![]⟩
private abbrev nodeB : ENode L I := ⟨0, .b, ![]⟩
private abbrev nodeF (i : I) : ENode L I := ⟨1, .f, ![i]⟩
private abbrev nodeH (i j : I) : ENode L I := ⟨2, .h, ![i, j]⟩

private theorem enode_nodeA (g : EGraph L I) (t : Tm) :
    (representation g).enode nodeA t ↔ t = a := by
  simp [(representation g).enode_iff, Matrix.empty_eq]

private theorem enode_nodeB (g : EGraph L I) (t : Tm) :
    (representation g).enode nodeB t ↔ t = b := by
  simp [(representation g).enode_iff, Matrix.empty_eq]

private theorem enode_nodeF (g : EGraph L I) (i : I) (t : Tm) :
    (representation g).enode (nodeF i) t ↔ ∃ s, t = f s ∧ (representation g).eclass (g.M i) s := by
  rw [(representation g).enode_iff]
  refine ⟨fun ⟨ts, ht, hts⟩ => ⟨ts 0, ht.trans ?_, hts 0⟩,
    fun ⟨s, ht, hs⟩ => ⟨![s], ht, Fin.forall_fin_one.2 hs⟩⟩
  exact congrArg _ (funext (Fin.forall_fin_one.2 rfl))

private theorem enode_nodeH (g : EGraph L I) (i j : I) (t : Tm) :
    (representation g).enode (nodeH i j) t ↔
      ∃ r s, t = h r s ∧ (representation g).eclass (g.M i) r ∧
        (representation g).eclass (g.M j) s := by
  rw [(representation g).enode_iff]
  refine ⟨fun ⟨ts, ht, hts⟩ => ⟨ts 0, ts 1, ht.trans ?_, hts 0, hts 1⟩,
    fun ⟨r, s, ht, hrs⟩ => ⟨![r, s], ht, Fin.forall_fin_two.2 hrs⟩⟩
  exact congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The union-find structure in which every id is equivalent only to itself. -/
private def discrete (I : Type) : UnionFind I where
  rel := Eq
  equivalence := eq_equivalence
  find := id
  find_eq_find_iff _ _ := Iff.rfl
  rel_find _ := rfl

/-! ### Cyclic e-graphs -/

/-- One e-class `C = {a, f(C)}`. -/
private def loopWithExit : EGraph L Unit where
  U := discrete Unit
  M _ := ⟨.cons nodeA {nodeF ()} (by simp), by simp⟩
  rel_iff_M_eq _ _ := by simp [discrete]
  H _ := none

private theorem eclass_loopWithExit (t : Tm) :
    (representation loopWithExit).eclass (loopWithExit.M ()) t ↔
      t = a ∨ ∃ s, t = f s ∧ (representation loopWithExit).eclass (loopWithExit.M ()) s := by
  rw [(representation loopWithExit).eclass_iff, ← enode_nodeA loopWithExit, ← enode_nodeF]
  simp [loopWithExit]

-- It represents the terms `a, f(a), f(f(a)), …` and no others.
private theorem graph_loopWithExit (t : Tm) :
    (representation loopWithExit).graph t ↔ ∃ n, t = f^[n] a := by
  rw [(representation loopWithExit).graph_iff, Unique.exists_iff]
  constructor
  · induction t with
    | var x => exact x.elim
    | func k ts ih =>
      rw [eclass_loopWithExit]
      rintro (ht | ⟨s, ht, hs⟩)
      · exact ⟨0, ht⟩
      · cases ht
        obtain ⟨n, hn⟩ := ih 0 hs
        exact ⟨n + 1, by rw [Function.iterate_succ_apply', ← hn]; rfl⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact (eclass_loopWithExit _).2 (.inl rfl)
    | succ n ih =>
      exact (eclass_loopWithExit _).2 (.inr ⟨_, Function.iterate_succ_apply' f n a, ih⟩)

example : (representation loopWithExit).graph (f (f a)) := (graph_loopWithExit _).2 ⟨2, rfl⟩

-- These terms are infinitely many.
example : {t | (representation loopWithExit).graph t}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n => f^[n] a) ?_
    fun n => (graph_loopWithExit _).2 ⟨n, rfl⟩
  intro m n hmn
  induction m generalizing n with
  | zero => cases n with
    | zero => rfl
    | succ n => simp [Function.iterate_succ_apply'] at hmn
  | succ m ih => cases n with
    | zero => simp [Function.iterate_succ_apply'] at hmn
    | succ n =>
      simp only [Function.iterate_succ_apply', Term.func.injEq, heq_eq_eq, true_and] at hmn
      exact congrArg _ (ih (congrFun hmn 0))

/-- One e-class `C = {f(C)}`. -/
private def loopWithoutExit : EGraph L Unit where
  U := discrete Unit
  M _ := ⟨{nodeF ()}, by simp⟩
  rel_iff_M_eq _ _ := by simp [discrete]
  H _ := none

-- It represents no term.
example (t : Tm) : ¬ (representation loopWithoutExit).graph t := by
  rw [(representation loopWithoutExit).graph_iff, Unique.exists_iff]
  induction t with
  | var x => exact x.elim
  | func k ts ih =>
    intro hc
    obtain ⟨n, hn, ht⟩ := ((representation loopWithoutExit).eclass_iff _ _).1 hc
    obtain rfl := Finset.mem_singleton.1 hn
    obtain ⟨s, ht, hs⟩ := (enode_nodeF _ _ _).1 ht
    cases ht
    exact ih 0 hs

/-! ### A binary symbol -/

/-- The e-classes `{a}`, `{b}` and `{h(0, 1)}` of the ids `0`, `1` and `2`. -/
private def binary : EGraph L (Fin 3) where
  U := discrete (Fin 3)
  M := ![⟨{nodeA}, by simp⟩, ⟨{nodeB}, by simp⟩, ⟨{nodeH 0 1}, by simp⟩]
  rel_iff_M_eq i j := by fin_cases i <;> fin_cases j <;> simp [discrete]
  H _ := none

private theorem eclass_binary_zero (t : Tm) :
    (representation binary).eclass (binary.M 0) t ↔ t = a := by
  rw [(representation binary).eclass_iff, ← enode_nodeA binary]
  simp [binary]

private theorem eclass_binary_one (t : Tm) :
    (representation binary).eclass (binary.M 1) t ↔ t = b := by
  rw [(representation binary).eclass_iff, ← enode_nodeB binary]
  simp [binary]

private theorem eclass_binary_two (t : Tm) :
    (representation binary).eclass (binary.M 2) t ↔ t = h a b := by
  have : (representation binary).eclass (binary.M 2) t ↔
      (representation binary).enode (nodeH 0 1) t := by
    rw [(representation binary).eclass_iff]
    simp [binary]
  simp [this, enode_nodeH, eclass_binary_zero, eclass_binary_one]

private theorem graph_binary (t : Tm) :
    (representation binary).graph t ↔ t = a ∨ t = b ∨ t = h a b := by
  rw [(representation binary).graph_iff]
  simp [Fin.exists_fin_succ, eclass_binary_zero, eclass_binary_one, eclass_binary_two]

-- The arguments keep their order.
example : (representation binary).graph (h a b) := (graph_binary _).2 (by simp)
example : ¬ (representation binary).graph (h b a) := by simp [graph_binary]

/-! ### Two equivalent ids -/

/-- One e-class `{a, f(1)}` with the ids `0` and `1`, of which `0` is canonical. -/
private def merged : EGraph L (Fin 2) where
  U :=
    { rel := fun _ _ => True
      equivalence := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
      find := fun _ => 0
      find_eq_find_iff := by simp
      rel_find := by simp }
  M _ := ⟨.cons nodeA {nodeF 1} (by simp), by simp⟩
  rel_iff_M_eq := by simp
  H _ := none

example : merged.IsCanonicalId 0 ∧ ¬ merged.IsCanonicalId 1 := by
  simp [IsCanonicalId, merged]
example : merged.canonicalize (nodeF 1) = nodeF 0 := by
  simp [canonicalize, merged, funext_iff]
example : merged.IsCanonicalENode nodeA := by
  simp [IsCanonicalENode, canonicalize, Matrix.empty_eq]
example : merged.IsCanonicalENode (nodeF 0) ∧ ¬ merged.IsCanonicalENode (nodeF 1) := by
  simp [IsCanonicalENode, canonicalize, merged, funext_iff]

end CSLibExtTest.AutomatedReasoning.EGraphs
