/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphsDefs
public import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# An explicit vertex list for reductions from three-coloring

Pass the unary length of the intermediate string along with the converted edge list.
The additional isolated vertices make the vertex list easy to enumerate without a
loop up to an arbitrary binary numeral.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs

open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)
open Cslib.Complexity PolynomialEncoding

/-- A list of vertex labels and a list of edges. -/
abbrev Input := List ℕ × List (ℕ × ℕ)

/-- The labels form a nonempty initial interval and edges join distinct labels in it. -/
def Valid (p : Input) : Prop :=
  p.1 = List.range p.1.length ∧ 0 < p.1.length ∧
    ∀ e ∈ p.2, e.1 ∈ p.1 ∧ e.2 ∈ p.1 ∧ e.1 ≠ e.2

/-- A proper assignment of three colors exists on the listed edge endpoints. -/
def Paintable (p : Input) : Prop := ∃ f, Karp.ColProper f p.2

/-- Each vertex label is paired with the indices of the three candidate colors. -/
def tracks (p : Input) : List (ℕ × ℕ) := p.1 ×ˢ List.range 3

/-- Listing the vertex-color pairs takes raw polynomial time on every input. -/
theorem poly_tracks : PolyRaw tracks := by
  exact PolyRaw.listFlatMap (f := fun (_ : Input) (v : ℕ) => (List.range 3).map (v, ·))
    PolyRaw.fst (PolyRaw.listMap (f := fun (x : Input × ℕ) (c : ℕ) => (x.2, c))
      (PolyRaw.const (List.range 3)) ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))

/-- Build the upper triangle of a Boolean relation on a list of labels. -/
def emit {α : Type} (l : List α) (rel : α → α → Bool) (k : ℕ) : GraphColoringInstance :=
  (l.length, l.zipIdx.flatMap (fun a => l.zipIdx.flatMap fun b =>
    if decide (a.2 < b.2) && rel a.1 b.1 then [(a.2, b.2)] else []), k)

private theorem mem_emit {α : Type} {l : List α} {r : α → α → Bool} {k i j : ℕ} :
    (i, j) ∈ (emit l r k).2.1 ↔
      ∃ (hi : i < l.length) (hj : j < l.length), i < j ∧ r l[i] l[j] = true := by
  simp only [emit, List.mem_flatMap, Prod.exists]
  constructor
  · rintro ⟨a, u, hu, b, v, hv, h⟩
    split at h
    case isFalse => simp at h
    case isTrue hlt =>
      obtain ⟨rfl, rfl⟩ : i = u ∧ j = v := by simpa using h
      have hi : i < l.length := by simpa using (List.mem_zipIdx hu).2.1
      have hj : j < l.length := by simpa using (List.mem_zipIdx hv).2.1
      have ha : a = l[i] := by simpa using (List.mem_zipIdx hu).2.2
      have hb : b = l[j] := by simpa using (List.mem_zipIdx hv).2.2
      exact ⟨hi, hj, by simpa [ha, hb] using hlt⟩
  · rintro ⟨hi, hj, hlt, h⟩
    have entry (t) (ht : t < l.length) : (l[t], t) ∈ l.zipIdx := by
      have hu : t < l.zipIdx.length := by simpa using ht
      simpa using List.getElem_mem hu
    exact ⟨_, i, entry i hi, _, j, entry j hj, by simp [h, hlt]⟩

/-- Enumerating increasing pairs gives a simple list of bounded edges. -/
theorem emit_wf {α : Type} (l : List α) (r : α → α → Bool) (k : ℕ) :
    GraphColoring.WellFormed (emit l r k) := by
  have hn : (l.zipIdx.map Prod.snd).Nodup := by simp [List.nodup_range']
  rw [List.Nodup, List.pairwise_map] at hn
  constructor
  · apply List.nodup_flatMap.mpr
    constructor
    · intro a _
      apply List.nodup_flatMap.mpr
      constructor
      · intro b _
        split <;> simp
      · apply hn.imp
        intro b c h
        simp only [Function.onFun, List.disjoint_left]
        intro e he hf
        split at he <;> split at hf <;> simp only [List.mem_singleton, List.not_mem_nil] at he hf
        grind
    · apply hn.imp
      intro a b h
      simp only [Function.onFun, List.disjoint_left, List.mem_flatMap]
      rintro e ⟨u, _, he⟩ ⟨v, _, hf⟩
      split at he <;> split at hf <;> simp only [List.mem_singleton, List.not_mem_nil] at he hf
      grind
  · rintro ⟨i, j⟩ h
    obtain ⟨hi, hj, lt, _⟩ := mem_emit.mp h
    refine ⟨hi, hj, lt.ne, fun h => ?_⟩
    obtain ⟨_, _, gt, _⟩ := mem_emit.mp h
    exact lt.asymm gt

/-- For a symmetric relation, the emitted graph has precisely the indicated adjacencies
between distinct list positions. -/
theorem emit_adj {α : Type} (l : List α) (r : α → α → Bool) (k : ℕ)
    (hr : ∀ a b, r a b = r b a) (i j : Fin l.length) :
    (Graph (emit l r k)).Adj i j ↔ i ≠ j ∧ r (l.get i) (l.get j) = true := by
  change (i ≠ j ∧ ((i.val, j.val) ∈ (emit l r k).2.1 ∨ (j.val, i.val) ∈ (emit l r k).2.1)) ↔ _
  rw [mem_emit, mem_emit]
  constructor
  · rintro ⟨hne, ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, (hr _ _).trans h⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact .inl ⟨i.isLt, j.isLt, lt, h⟩
    · exact .inr ⟨j.isLt, i.isLt, gt, (hr _ _).trans h⟩

/-- For a bitstring-encoded label type, suppose the label list and palette size are raw
polynomial-time functions of the input, and the pair test runs in raw polynomial time on the
input and two labels together. Then emitting the coloring instance takes raw polynomial time. -/
theorem poly_emit {α : Type} [MetaMathlibExt.BitstringEncoding α] {l : Input → List α}
    {r : Input → α → α → Bool} {k : Input → ℕ} (hl : PolyRaw l)
    (hr : PolyRaw fun p : Input × α × α => r p.1 p.2.1 p.2.2) (hk : PolyRaw k) :
    PolyRaw fun p => emit (l p) (r p) (k p) := by
  let T := (Input × α × ℕ) × α × ℕ
  have a : PolyRaw fun q : T => q.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have b : PolyRaw fun q : T => q.2 := PolyRaw.snd
  have idx := (a.comp PolyRaw.snd).pair (b.comp PolyRaw.snd)
  have lab := (a.comp PolyRaw.fst).pair (b.comp PolyRaw.fst)
  have src : PolyRaw fun q : T => q.1.1 := PolyRaw.fst.comp PolyRaw.fst
  have test := PolyRaw.boolOp Bool.and (idx.comp PolyRaw.natLt) ((src.pair lab).comp hr)
  let cell (p : Input) (x y : α × ℕ) :=
    if decide (x.2 < y.2) && r p x.1 y.1 then [(x.2, y.2)] else []
  have line : PolyRaw fun q : Input × α × ℕ => (l q.1).zipIdx.flatMap (cell q.1 q.2) :=
    PolyRaw.listFlatMapIdx (f := fun (q : Input × α × ℕ) => cell q.1 q.2)
      (PolyRaw.fst.comp hl) (test.ite idx.singleton PolyRaw.nil)
  exact (hl.comp PolyRaw.length).pair ((PolyRaw.listFlatMapIdx
    (f := fun p x => (l p).zipIdx.flatMap (cell p x)) hl line).pair hk)

open Karp GraphColoring.Hardness GraphColoring.Transducer
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

private abbrev Packed := List Bool × GraphColoringInstance

private def padded (p : Packed) : Input :=
  (List.range (p.1.length + p.2.2.1.length), p.2.2.1)

private theorem poly_padded : PolyRaw padded := by
  have h : PolyRaw fun p : Packed => p.2.2.1 := (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have he : PolyRaw fun p : Packed => p.2.2.1.map fun _ => true :=
    PolyRaw.listMap (f := fun _ _ => true) h (PolyRaw.const true)
  have bits : PolyRaw fun p : Packed => p.1 ++ p.2.2.1.map fun _ => true :=
    PolyRaw.append PolyRaw.fst he
  exact ((bits.comp PolyRaw.rangeLength).pair h).congr (by intro a; simp [padded])

private theorem padded_spec {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    Valid (padded (encodeE n es, target n es)) ∧
    (Paintable (padded (encodeE n es, target n es)) ↔ col3Dec (encodeE n es) = true) := by
  have hl (m : ℕ) (l : List (ℕ × ℕ)) : (gad m l).length = 6 * l.length := by
    induction l generalizing m with
    | nil => simp [gad]
    | cons e l ih =>
      obtain ⟨u, v⟩ := e
      simp only [gad, List.length_append, ih, List.length_cons]
      simp [gadget]
      omega
  have hn : n + 3 * es.length ≤ (encodeE n es).length + (gad n es).length := by
    simp only [encodeE_eq, List.length_append, List.length_replicate, List.length_cons, hl]
    omega
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw := (wellFormed_target hb').2
  have ht : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hw e he).1, (hw e he).2.1, (hw e he).2.2.1⟩
  constructor
  · refine ⟨by simp [padded], ?_, fun e he => ?_⟩
    · simp [padded, encodeE_eq]
    · exact ⟨List.mem_range.mpr ((ht e he).1.trans_le hn),
        List.mem_range.mpr ((ht e he).2.1.trans_le hn), (ht e he).2.2⟩
  · rw [col3Dec_encodeE_eq_true, and_iff_right hb', ← colorable_target_iff hb]
    exact (colorable_iff_exists_colProper ht).symm

/-- For each finite forbidden graph `H`, a raw polynomial-time map on input lists gives a
polynomial-time many-one reduction from SAT to `H`-free coloring if, on every valid list,
it returns a well-formed `H`-free instance feasible exactly when the list is three-colorable. -/
theorem fromLists {h : ℕ} (H : SimpleGraph (Fin h)) (f : Input → GraphColoringInstance)
    (hf : PolyRaw f) (hs : ∀ p, Valid p → WellFormed H (f p) ∧
      (GraphColoringFeasible (f p) ↔ Paintable p)) :
    PolyManyOneRed Cslib.CookLevin.satDec (chromaticNumberHFreeGraphsDec H) := by
  let pack (u : List Bool) := delimit (bitEncode u) ++ convF u
  let fallback : GraphColoringInstance := (0, [], 0)
  let g (q : Packed) := f (padded q)
  have hpack : IsPolyTime pack := FrameLoop.polyPack (polyEncode (α := List Bool)) isPolyTime_convF
  have hd := PolyRaw.decodeElim
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
        (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
        polyCanonical_nat)))
    (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_bool)
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
        (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
          FrameLoop.polyDecodable_nat)) FrameLoop.polyDecodable_nat)))
    (poly_padded.comp hf) fallback
  refine ⟨fun x => bitEncode ((bitDecode (pack (reduceCol x))).elim fallback g),
    ((isPolyTime_reduceCol.comp hpack).comp hd).comp polyEncode, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  obtain ⟨hv, hp⟩ := padded_spec hb
  obtain ⟨hw, hfeas⟩ := hs _ hv
  apply Bool.eq_iff_iff.mpr
  dsimp only [pack, g]
  rw [satDec_eq_col3Dec_reduceCol, he, ← hp]
  rw [convF_encodeE, ← PolyRaw.encode_pair, bitDecode_bitEncode, Option.elim_some]
  simp only [chromaticNumberHFreeGraphsDec, bitDecode_bitEncode, decide_eq_true_eq,
    hw, true_and, hfeas]

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs
