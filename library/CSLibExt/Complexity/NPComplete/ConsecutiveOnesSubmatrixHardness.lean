/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrixDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.PaddedGraph
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryIndex
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to consecutive ones submatrix

We compose the SAT to 3-COLOR reduction with `GraphColoring.Transducer.convF`. The latter
replaces edges by gadgets preserving 3-colourability and writes the resulting edge list in
binary frames. We pad the graph with isolated vertices to a size computable from the unary
input length. Even an undecodable SAT input gives a graph, since `reduceCol` then emits `K₄`.

Give every vertex two columns of each colour. For every pair of columns at the same vertex,
or of the same colour at the endpoints of an edge, put in a row supported on just that pair.
Such a row requires the two columns to be neighbours if both are chosen.

A proper colouring gives two consecutive columns per vertex. Conversely, in any feasible
ordering of twice as many columns as vertices, the even positions cannot contain a constrained
pair. So they represent every vertex exactly once and give a proper colouring.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrix

open ConsecutiveBlockMinimization (ConsecutiveBlockMinimizationInstance WellFormed)
open Cslib.Complexity.Karp
open BitstringEncoding ComplexityTheory

private abbrev Tag := Fin 3 × Fin 2
private abbrev Col := ℕ × Tag

private def tags := (List.finRange 3).product (List.finRange 2)

private def cols (n : ℕ) := List.range n ×ˢ tags

private theorem mem_cols {a : Col} {n : ℕ} : a ∈ cols n ↔ a.1 < n := by
  rcases a with ⟨v, c, d⟩
  simp [cols, tags]

private theorem nodup_cols (n : ℕ) : (cols n).Nodup :=
  List.nodup_range.product ((List.nodup_finRange _).product (List.nodup_finRange _))

private def conflict (edge : ℕ → ℕ → Bool) (a b : Col) : Bool :=
  decide (a.1 = b.1) || (edge a.1 b.1 && decide (a.2.1 = b.2.1))

private def row (n : ℕ) (a b : Col) := (cols n).map fun c => decide (c = a ∨ c = b)

private def matrix (n : ℕ) (edge : ℕ → ℕ → Bool) : ConsecutiveBlockMinimizationInstance :=
  ((cols n).length, (cols n).flatMap fun a => (cols n).flatMap fun b =>
    if conflict edge a b then [row n a b] else [], 2 * n)

private theorem mem_rows {n : ℕ} {edge : ℕ → ℕ → Bool} {r : List Bool} :
    r ∈ (matrix n edge).2.1 ↔
      ∃ a ∈ cols n, ∃ b ∈ cols n, conflict edge a b = true ∧ r = row n a b := by
  simp only [matrix, List.mem_flatMap]
  simp [apply_ite (fun l => r ∈ l)]

private theorem wellFormed_matrix {n : ℕ} (hn : 0 < n) (edge : ℕ → ℕ → Bool) :
    WellFormed (matrix n edge) := by
  refine ⟨fun r hr => ?_, show 0 < 2 * n by omega⟩
  obtain ⟨a, _, b, _, _, rfl⟩ := mem_rows.mp hr
  exact List.length_map _

private theorem row_get {n : ℕ} (a b : Col) (j : Fin (cols n).length) :
    (row n a b).getD j.val false = true ↔ (cols n).get j = a ∨ (cols n).get j = b := by
  rw [row, List.getD_eq_getElem _ _ (by simp), List.getElem_map, decide_eq_true_eq]
  rfl

private theorem feasible_of_proper {n : ℕ} {edge : ℕ → ℕ → Bool} (c : ℕ → Fin 3)
    (hc : ∀ u v, edge u v = true → c u ≠ c v) :
    ConsecutiveOnesSubmatrixFeasible (matrix n edge) := by
  let pick (i : Fin (2 * n)) : Col := (i.val / 2, c (i.val / 2), ⟨i.val % 2, by omega⟩)
  have hinj : Function.Injective pick := by
    intro i j h
    have h₁ : i.val / 2 = j.val / 2 := congrArg Prod.fst h
    have h₂ : i.val % 2 = j.val % 2 := congrArg (fun a : Col => a.2.2.val) h
    omega
  have hpos (i) : ∃ p, (cols n).get p = pick i :=
    List.mem_iff_get.mp (mem_cols.mpr (show i.val / 2 < n by omega))
  choose f hf using hpos
  have close (i j) (h : conflict edge (pick i) (pick j) = true) : i.val / 2 = j.val / 2 := by
    simp only [conflict, pick, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.elim id fun h' => (hc _ _ h'.1 h'.2).elim
  simp only [ConsecutiveOnesSubmatrixFeasible, matrix]
  refine ⟨f, fun i j h => hinj (by rw [← hf, ← hf, h]), ?_⟩
  intro r hr i j k hij hjk hi hk
  obtain ⟨a, _, b, _, hab, rfl⟩ := (mem_rows (n := n) (edge := edge)).mp hr
  rw [row_get, hf]
  rw [row_get, hf] at hi hk
  have he : i.val / 2 = k.val / 2 := by
    rcases hi with rfl | rfl <;> rcases hk with h | h
    · rw [hinj h]
    · rw [← h] at hab; exact close _ _ hab
    · rw [← h] at hab; exact (close _ _ hab).symm
    · rw [hinj h]
  rcases show j = i ∨ j = k by omega with rfl | rfl
  · exact hi
  · exact hk

-- Two distinct even positions always have a position strictly between them.
private theorem proper_of_feasible {n : ℕ} {edge : ℕ → ℕ → Bool}
    (h : ConsecutiveOnesSubmatrixFeasible (matrix n edge)) :
    ∃ c : ℕ → Fin 3, ∀ u < n, ∀ v < n, u ≠ v → edge u v = true → c u ≠ c v := by
  simp only [ConsecutiveOnesSubmatrixFeasible, matrix] at h
  obtain ⟨f, hf, hrow⟩ := h
  let even (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by omega⟩
  let s (i : Fin n) := (cols n).get (f (even i))
  have hs (i) : s i ∈ cols n := List.get_mem _ _
  have separate (i j : Fin n) (hij : conflict edge (s i) (s j) = true) : i = j := by
    have hr := hrow _ (mem_rows.mpr ⟨s i, hs i, s j, hs j, hij, rfl⟩)
    have hi := (row_get (s i) (s j) (f (even i))).mpr (Or.inl rfl)
    have hj := (row_get (s i) (s j) (f (even j))).mpr (Or.inr rfl)
    have between (m : Fin (2 * n)) (hm : (row n (s i) (s j)).getD (f m).val false = true) :
        m.val = 2 * i.val ∨ m.val = 2 * j.val := by
      have hg := (List.nodup_iff_injective_get.mp (nodup_cols n)).comp hf
      exact ((row_get _ _ _).mp hm).imp (fun h => congrArg Fin.val (hg h))
        (fun h => congrArg Fin.val (hg h))
    rcases lt_trichotomy i j with h | h | h
    · have hm := between ⟨2 * i.val + 1, by omega⟩ (hr _ _ _
        (show 2 * i.val ≤ 2 * i.val + 1 by omega) (show 2 * i.val + 1 ≤ 2 * j.val by omega) hi hj)
      dsimp only at hm
      omega
    · exact h
    · have hm := between ⟨2 * j.val + 1, by omega⟩ (hr _ _ _
        (show 2 * j.val ≤ 2 * j.val + 1 by omega) (show 2 * j.val + 1 ≤ 2 * i.val by omega) hj hi)
      dsimp only at hm
      omega
  let v (i : Fin n) : Fin n := ⟨(s i).1, mem_cols.mp (hs i)⟩
  have hv : Function.Injective v := fun i j h => separate i j (by
    simp [conflict, show (s i).1 = (s j).1 from congrArg Fin.val h])
  choose pos hp using Finite.surjective_of_injective hv
  refine ⟨fun u => if h : u < n then (s (pos ⟨u, h⟩)).2.1 else 0, ?_⟩
  intro a ha b hb hne he
  simp only [ha, hb, ↓reduceDIte]
  intro hc
  have h₁ : (s (pos ⟨a, ha⟩)).1 = a := congrArg Fin.val (hp ⟨a, ha⟩)
  have h₂ : (s (pos ⟨b, hb⟩)).1 = b := congrArg Fin.val (hp ⟨b, hb⟩)
  have h := separate (pos ⟨a, ha⟩) (pos ⟨b, hb⟩) (by simp [conflict, h₁, h₂, he, hc])
  rw [h, h₂] at h₁
  exact hne h₁.symm

/-! ### Writing the matrix in polynomial time -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding (PolyCount)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
open GraphColoring.Hardness (reduceCol_range)
open GraphColoring.PaddedGraph
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private theorem polyRow {g u v : Bits → Bits} (hg : IsPolyTime g) (hu : IsPolyTime u)
    (hv : IsPolyTime v) (a b : Tag) : IsPolyTime fun s =>
      bitEncode (row (g s).length ((u s).length, a) ((v s).length, b)) := by
  simp only [row, bitEncode_eq_flatMap, List.flatMap_map]
  apply polyFlatMapRangeProduct tags hg
  intro t
  have hi := PolyCount.length polyAfterFrame
  have he := (hi.eq (PolyCount.length (polyFirstFrame.comp hu))).combine
    (fun p q => (p && decide (t = a)) || (q && decide (t = b)))
    (hi.eq (PolyCount.length (polyFirstFrame.comp hv)))
  convert he.comp (isPolyTime_singleton.comp polyDelimit) using 2 with s
  apply congrArg (fun d : Bool => delimit [d])
  rw [Bool.eq_iff_iff]
  simp

private def block (n : ℕ) (es : Bits) (a b : Col) :=
  if conflict (containsPair es) a b then delimit (bitEncode (row n a b)) else []

private theorem polyBlock {g es u v : Bits → Bits} (hg : IsPolyTime g) (he : IsPolyTime es)
    (hu : IsPolyTime u) (hv : IsPolyTime v) (a b : Tag) : IsPolyTime fun s =>
      block (g s).length (es s) ((u s).length, a) ((v s).length, b) :=
  polyIte (((PolyCount.length hu).eq (PolyCount.length hv)).combine
    (fun p q => p || (q && decide (a.1 = b.1))) (polyContainsPair he hu hv))
    ((polyRow hg hu hv a b).comp polyDelimit) (polyConst [])

private theorem polyRows {g es : Bits → Bits} (hg : IsPolyTime g) (he : IsPolyTime es) :
    IsPolyTime fun x => bitEncode (matrix (g x).length (containsPair (es x))).2.1 := by
  have h : IsPolyTime fun x => (cols (g x).length).flatMap fun a =>
      (cols (g x).length).flatMap (block (g x).length (es x) a) := by
    apply polyFlatMapRangeProduct tags hg
    intro a
    apply polyFlatMapRangeProduct tags (polyFirstFrame.comp hg)
    intro b
    exact polyBlock (polyFirstFrame.comp (polyFirstFrame.comp hg))
      (polyFirstFrame.comp (polyFirstFrame.comp he)) (polyFirstFrame.comp polyAfterFrame)
      polyAfterFrame a b
  convert h using 2 with x
  rw [bitEncode_eq_flatMap]
  simp only [matrix, List.flatMap_assoc]
  congr 1
  funext a
  congr 1
  funext b
  unfold block
  split <;> simp

private def build (x : Bits) := matrix (vertices x).length (containsPair (edges x))

private theorem polyBuild : IsPolyTime fun x => bitEncode (build x) := by
  have hk := polyAppend polyVertices polyVertices
  have hw := polyAppend (polyAppend hk hk) hk
  convert polyPack (PolyCount.length hw).binary
    (polyPack (polyRows polyVertices polyEdges) (PolyCount.length hk).binary) using 2 with x
  change delimit (bitEncode (cols (vertices x).length).length) ++
    (delimit (bitEncode (build x).2.1) ++ bitEncode (2 * (vertices x).length)) = _
  have hl : tags.length = 6 := by decide
  simp only [cols, List.length_product, List.length_range, hl, List.length_append, build]
  congr 3 <;> omega

private theorem build_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = consecutiveOnesSubmatrixDec (bitEncode (build (encodeE n es))) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_iff hb]
  simp only [consecutiveOnesSubmatrixDec, bitDecode_bitEncode, decide_eq_true_eq, build,
    edges_encodeE, wellFormed_matrix (Nat.zero_lt_of_lt (vertex_bound n es)), true_and]
  constructor
  · rintro ⟨c, hc⟩
    exact feasible_of_proper c fun u v h => hc (u, v) ((containsPair_iff _ _ _).mp h)
  · intro h
    obtain ⟨c, hc⟩ := proper_of_feasible h
    refine ⟨c, fun e he => ?_⟩
    obtain ⟨hu, hv, hne⟩ := gad_bounds hr e he
    exact hc _ hu _ hv hne ((containsPair_iff _ _ _).mpr he)

/-- **SAT reduces to CONSECUTIVE ONES SUBMATRIX.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR14]; Hajiaghayi and Ganjali
(2002). -/
public theorem satDec_polyManyOneRed_consecutiveOnesSubmatrix :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec consecutiveOnesSubmatrixDec := by
  refine ⟨_, isPolyTime_reduceCol.comp polyBuild, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  rw [he]
  exact build_correct hb

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrix
