/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThreeDefs
import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree.Basic
import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree.Upper
import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree.Lower
import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree.Drawing
import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree.Machine
import CSLibExt.Complexity.NPComplete.KemenyScoreHardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete

/-!
# SAT reduces to MINIMUM CUT LINEAR ARRANGEMENT (CUTWIDTH) for planar graphs of maximum degree 3

SAT reduces to 3-COLOR (`Cslib.Complexity.Karp.reduceCol`). A graph on `n ≥ 3` vertices is sent
to a planar graph of maximum degree 3 and a bound `K'`, such that the graph is 3-colorable
exactly when that graph has a linear layout with every cut at most `K'`.

## Map

The proof keeps the weighted spider of the 2-subdivision reduction and replaces its weighted
edges by bundles of single edges between thick walls. All files are in
`MinimumCutLinearArrangementPlanarMaxDegreeThree/`.

* **The spider (chapter 1, `Spider.lean`).** The reduction of 3-COLOR to cutwidth on planar
  2-subdivision graphs builds, from a graph on `n ≥ 1` vertices whose edges join distinct
  vertices below `n`, a weighted spider (a center and chains of weighted edges, with weights
  polynomial in the graph) and a bound `K`, such that the graph is
  3-colorable exactly when the spider has a layout with every weighted cut at most `K`
  (`spider_iff`, from that module's `col_to_U`, `backward`, `right_side`, `U_to_col`). Here
  the spider is thickened (`graphThick`), and the data satisfy the hypotheses of chapters 2 to 4
  (`spider_good`). Needed for: the theorem.
* **The thickening (`Wall.lean`; chapter 2, `Basic.lean`).** Every vertex becomes a cylindrical
  wall of `W` rings and many columns, every weighted edge of weight `w` becomes `3 w` single
  edges (*lanes*) between ports on the outer rings, ports spaced more than `K' + 2` columns apart,
  where `K' = 2 W + 1 + 3 K` and `2 W > 1 + 3 K`. The edge list is simple and every vertex has at
  most three neighbours (`Thick.wellFormed`, `Thick.degree_le`). Needed for: the theorem.
* **Upper bound (chapter 3, `Upper.lean`).** A weighted layout with cuts at most `K` gives a
  layout of the thickening with cuts at most `K'`: walls in the order of the layout, columns of
  each wall swept from a rotation chosen by the cycle lemma (`cycle_rotation`), so that the lanes
  in transit never exceed `3` times the larger weighted cut beside the vertex, and at most
  `2 W + 1` wall edges cross (`Thick.upper`). Needed for: the theorem.
* **Lower bound (chapter 4, `Lower.lean`).** A layout of the thickening with cuts at most `K'`
  gives a weighted layout with cuts at most `K`: order the vertices by the first cut at which a
  column of their wall is complete. At that cut of the next vertex, its wall alone has a complete
  and an untouched column (`4 W > K'`), its rings give `2 W` reserved crossing edges, and every
  separated lane that does not cross has a wrong port whose mixed column gives a distinct
  crossing edge, except at most one. So `3` times the weighted cut is at most `3 K + 2`
  (`Thick.lower`). Needed for: the theorem.
* **Planarity (chapter 5, `Drawing.lean`).** Walls are nested homothetic polygons, with their
  vertices on the top and bottom of a bounding rectangle, in vertical strips, one per chain, and
  lanes are vertical segments; segments without common vertex are disjoint, and
  the public criterion `FeedbackVertexSetBipartitePlanarMaxDegreeFour.Clear.planar` gives
  planarity (`planar`). Needed for: the theorem.
* **Polynomial time (chapter 6, `Machine.lean`).** The thickened instance is computed from the
  graph by `flatMap`s over polynomially bounded ranges (`poly_thickOf`). Needed for: the theorem.
* **The theorem (this file).** `thick_spec` combines chapters 1 to 5; `graph_reduction` adds
  chapter 6 and `KemenyScore.parseGraph`; the reduction from SAT composes with
  `isPolyTime_reduceCol` through `satDec_eq_col3Dec_reduceCol`.

## Pages

* `satDec_polyManyOneRed_minimumCutLinearArrangementPlanarMaxDegreeThree`, the task's theorem.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree

open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
  (MinimumCutLinearArrangementInstance MinimumCutLinearArrangementFeasible)
open Internal

section Final

open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

-- A graph is 3-colorable exactly when its thickened instance is a well-formed yes-instance.
private theorem thick_spec (n : ℕ) (es : List (ℕ × ℕ)) (hn : 1 ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ((∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧ (edgeGraph n es).Colorable 3) ↔
      (WellFormed (thickOf n es) ∧ MinimumCutLinearArrangementFeasible (thickOf n es)) := by
  have hG := spider_good n es hn hes
  have hwf : WellFormed (thickOf n es) :=
    ⟨(graphThick n es).wellFormed hG, planar n es hn hes,
      fun v => (graphThick n es).degree_le hG v⟩
  constructor
  · rintro ⟨-, hcol⟩
    exact ⟨hwf, (graphThick n es).upper hG ((spider_iff n es hn hes).mp hcol)⟩
  · rintro ⟨-, hf⟩
    exact ⟨fun e he => ⟨(hes e he).1, (hes e he).2.1⟩,
      (spider_iff n es hn hes).mpr ((graphThick n es).lower hG hf)⟩

section Blanks

open KemenyScore (arcCode frames pack unary)
open MinimumCutLinearArrangementTwoSubdivisionPlanar (blanks)

-- The code of a list of empty words is the unary word written by `KemenyScore.parseGraph`, so the
-- output of that map is itself an encoding.
private theorem bitEncode_blanks (k : ℕ) : bitEncode (blanks k) = unary k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (false :: ·) ih

private theorem bitEncode_blankGraph (n : ℕ) (es : List (ℕ × ℕ)) :
    bitEncode (blanks n, es.map fun e => (blanks e.1, blanks e.2)) =
      pack (unary n) (frames arcCode es) := by
  rw [PolyRaw.encode_pair, bitEncode_blanks]
  refine congrArg (delimit (unary n) ++ ·) ?_
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, PolyRaw.encode_cons, PolyRaw.encode_pair, bitEncode_blanks,
      bitEncode_blanks, ih]
    rfl

-- The graph is read as lists of blanks, from which the thickened instance is computed.
private theorem graph_reduction :
    ∃ F : List Bool → List Bool, IsPolyTime F ∧
      ∀ (n : ℕ) (es : List (ℕ × ℕ)), 3 ≤ n → (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
        col3Dec (encodeE n es) =
          minimumCutLinearArrangementPlanarMaxDegreeThreeDec (F (encodeE n es)) := by
  obtain ⟨p, hp, parse⟩ := KemenyScore.parseGraph
  obtain ⟨f, hf, henc⟩ := poly_thickOf
  refine ⟨f ∘ p, hp.comp hf, fun n es hn he => ?_⟩
  have parsed : p (encodeE n es) =
      bitEncode (blanks n, es.map fun e => (blanks e.1, blanks e.2)) :=
    (parse (n, es)).trans (bitEncode_blankGraph n es).symm
  have lengths : thickOf (blanks n).length ((es.map fun e => (blanks e.1, blanks e.2)).map
      fun q => (q.1.length, q.2.length)) = thickOf n es := by
    simp [blanks, List.map_map, Function.comp_def]
  rw [Function.comp_apply, parsed, henc]
  beta_reduce
  rw [lengths]
  unfold minimumCutLinearArrangementPlanarMaxDegreeThreeDec
  rw [bitDecode_bitEncode]
  dsimp only
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [decide_eq_true_eq]
  exact thick_spec n es (by omega) he

end Blanks

/-- **SAT reduces to MINIMUM CUT LINEAR ARRANGEMENT (CUTWIDTH) for planar graphs of maximum degree
3.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Monien and Sudborough (1988); Garey and Johnson (1979),
[GT44]. -/
public theorem satDec_polyManyOneRed_minimumCutLinearArrangementPlanarMaxDegreeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumCutLinearArrangementPlanarMaxDegreeThreeDec := by
  obtain ⟨f, hf, correct⟩ := graph_reduction
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  unfold reduceCol
  split
  · rename_i φ _
    have h := colGood_colSt φ
    exact correct _ _ h.three_le (by simpa only [List.mem_reverse] using h.em_lt)
  · unfold noCol
    exact correct _ _ (by decide) (by decide)

end Final

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementPlanarMaxDegreeThree
