/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.FeedbackArcSetDefs
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraphDefs

/-!
# FEEDBACK ARC SET on edge digraphs: definitions

This module defines the well-formed instances of FEEDBACK ARC SET on edge digraphs and the decision
problem.

INSTANCE: a directed graph `G = (V, A)` that is an edge digraph, and a positive integer `K ≤ |A|`.
QUESTION: is there a subset `A' ⊆ A` with `|A'| ≤ K` such that `A'` contains at least one arc from
every directed cycle in `G`?
Here `G` has the vertex set `Fin n` and is given by a list of distinct arcs without loops, and, as
in the source, `0 < K ≤ |A|`; the arc list has no duplicates, so its length is `|A|`.

The definition of the question in `CSLibExt.Complexity.NPComplete.FeedbackArcSetDefs` asks for an
ordering of the vertices with at most `K` backward arcs. For a finite directed graph without loops
this is the same: the backward arcs of an ordering meet every directed cycle. Conversely, if `A'`
meets every directed cycle, then the digraph without the arcs of `A'` has no directed cycle, so it
has a topological ordering, and the backward arcs of this ordering all lie in `A'`.

An edge digraph is the line digraph `L(D)` of a directed graph `D` without multiple arcs (Harary and
Norman 1960). It has one vertex for each arc of `D`, and an arc from the vertex of `(u, v)` to the
vertex of `(w, x)` exactly when `v = w`.

Garey and Johnson record the result for edge digraphs, attributed to Gavril (1977); that paper was
not available. Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraphMemNP`. The certificate records ranks and
arc endpoints for the non-isolated vertices, together with the backward arcs. The verifier runs in
polynomial time in the encoded input and certificate lengths.

Encoding: the instance is decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and bitstrings decoding to malformed
instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT8] FEEDBACK ARC SET, comment on
p. 192 ("for edge digraphs [Gavril, 1977a]");
F. Gavril, "Some NP-complete problems on graphs", Proc. 11th Conference on Information Sciences
and Systems, Johns Hopkins University, Baltimore, MD (1977), 91-95;
F. Harary and R. Z. Norman, "Some properties of line digraphs", Rendiconti del Circolo
Matematico di Palermo 9 (1960), 161-168, doi:10.1007/BF02854581 (edge digraphs).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph

open MetaMathlibExt.Complexity.NPComplete.FeedbackArcSet
  (FeedbackArcSetInstance FeedbackArcSetFeasible)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetEdgeDigraph (IsEdgeDigraph)

/-- Well-formedness of an instance: a well-formed FEEDBACK ARC SET instance whose digraph is an
edge digraph, with `0 < K ≤ |A|`. -/
def WellFormed (i : FeedbackArcSetInstance) : Prop :=
  FeedbackArcSet.WellFormed i ∧ IsEdgeDigraph i.1 i.2.1 ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.2.1.length

open Classical in
/-- FEEDBACK ARC SET on edge digraphs as a decision problem over bitstrings. -/
noncomputable def feedbackArcSetEdgeDigraphDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := FeedbackArcSetInstance) x with
  | some i => decide (WellFormed i ∧ FeedbackArcSetFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph
