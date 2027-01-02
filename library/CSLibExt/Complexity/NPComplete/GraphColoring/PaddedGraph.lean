/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.MapFirst

/-!
# A unary vertex bound and a binary edge list for 3-colouring reductions

The gadget transducer allocates three new vertices per edge. Tripling the input length
provides a unary loop bound without decoding the binary vertex count. Positions beyond the
allocated vertices represent isolated vertices and impose no constraints on a colouring.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoring.PaddedGraph

open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open BitstringEncoding ComplexityTheory Hardness Transducer

/-- A word whose length is the padded vertex count. Only its length is used. -/
@[expose] public def vertices (x : List Bool) := x ++ x ++ x

/-- The binary edge-list field of the graph-colouring transducer's output. -/
@[expose] public def edges (x : List Bool) := firstFrame (afterFrame (convF x))

/-- The unary bound for iterating over the padded vertices is polynomial-time computable. -/
public theorem polyVertices : IsPolyTime vertices := by
  have hi : IsPolyTime (fun x : List Bool => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  exact polyAppend (polyAppend hi hi) hi

/-- Extracting the edge list after conversion takes polynomial time on every input. -/
public theorem polyEdges : IsPolyTime edges :=
  (isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame

/-- On a unary graph encoding, the edge field encodes exactly the gadget edges. -/
public theorem edges_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    edges (encodeE n es) = bitEncode (gad n es) := by
  rw [edges, convF_encodeE]
  change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
    (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
  rw [afterFrame_delimit, firstFrame_delimit]

/-- The padded vertex count strictly exceeds the number of vertices used by the gadgets,
even when the original graph is empty. -/
public theorem vertex_bound (n : ℕ) (es : List (ℕ × ℕ)) :
    n + 3 * es.length < (vertices (encodeE n es)).length := by
  have h : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih => simp [edgeBits] at ih ⊢; omega
  simp [vertices, encodeE_eq]
  omega

/-- Every gadget edge has distinct endpoints within the padded vertex range when the
original endpoints are in range. -/
public theorem gad_bounds {n : ℕ} {es : List (ℕ × ℕ)}
    (hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ e ∈ gad n es, e.1 < (vertices (encodeE n es)).length ∧
      e.2 < (vertices (encodeE n es)).length ∧ e.1 ≠ e.2 := by
  intro e he
  obtain ⟨_, hu, hv, hn, _⟩ := (gad_good n es n le_rfl hr).2 e he
  exact ⟨hu.trans (vertex_bound n es), hv.trans (vertex_bound n es), hn⟩

/-- For loop-free input with in-range endpoints, the 3-colouring decision is equivalent
to assigning colours to natural numbers so that each gadget edge has different colours at
its ends. This formulation leaves the colours of isolated vertices unrestricted. -/
public theorem col3Dec_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = true ↔ ∃ c, ColProper c (gad n es) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [col3Dec_encodeE_eq_true, and_iff_right hr, ← colorable_target_iff hb]
  change (edgeGraph (n + 3 * es.length) (gad n es)).Colorable 3 ↔ _
  apply colorable_iff_exists_colProper
  intro e he
  obtain ⟨_, hu, hv, hn, _⟩ := (gad_good n es n le_rfl hr).2 e he
  exact ⟨hu, hv, hn⟩

end MetaMathlibExt.Complexity.NPComplete.GraphColoring.PaddedGraph
