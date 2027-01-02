/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartitionDefs
public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# BIPARTITE EDGE COLORING WITH CONFLICT PARTITION belongs to NP

The NP proof uses `mem_NP_of_polyRaw` with a list of vertices on one side of a bipartition
and a list of edge colors. The verifier checks that the edge list is simple on `Fin n` and that
exactly one endpoint of every edge lies in the given list. It pairs edges with partition labels
and colors, checks alignment, positivity of `K` and that each record's color is below `K`, and
requires distinct colors on distinct edges sharing an endpoint or a label. For a well-formed
feasible instance, listing just the endpoint occurrences on one side of a bipartition together
with a feasible edge coloring gives an accepted witness of polynomial encoded length, even
when `n` is large.

The separate bitstring verifier `verify` takes a framed vertex-coloring witness followed by
edge records. The problem definition and literature references live in
`CSLibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartitionDefs`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The edge-coloring check on decoded instances -/

-- A record `((u, v), (lbl, col))`: an edge `(u, v)`, its partition label `lbl`, and its color
-- `col`.
abbrev EdgeRec := (ℕ × ℕ) × (ℕ × ℕ)

/-- Two records pass when they carry the same ordered edge, or carry neither a shared endpoint nor
a shared partition label, or carry distinct colors. -/
private def pairOk (r s : EdgeRec) : Bool :=
  (decide (r.1.1 = s.1.1) && decide (r.1.2 = s.1.2)) ||
  !(decide (r.1.1 = s.1.1) || decide (r.1.1 = s.1.2) ||
    decide (r.1.2 = s.1.1) || decide (r.1.2 = s.1.2) ||
    decide (r.2.1 = s.2.1)) ||
  !decide (r.2.2 = s.2.2)

/-- The edge-coloring and conflict-partition check on decoded data. -/
private def checkColoring (i : BipartiteEdgeColoringConflictPartitionInstance)
    (rs : List EdgeRec) : Bool :=
  decide (0 < i.1.2.2) &&
  (decide (i.1.2.1.length = rs.length) &&
    (i.1.2.1.zip rs).all fun p => decide (p.1.1 = p.2.1.1) && decide (p.1.2 = p.2.1.2)) &&
  (decide (i.2.length = rs.length) &&
    (i.2.zip rs).all fun p => decide (p.1 = p.2.2.1)) &&
  rs.all (fun r => decide (r.2.2 < i.1.2.2)) &&
  rs.all fun r => rs.all fun s => pairOk r s

private theorem getElem_of_zip_all {α β : Type} (P : α → β → Prop) [∀ a b, Decidable (P a b)]
    {xs : List α} {ys : List β} (hlen : xs.length = ys.length)
    (h : (xs.zip ys).all (fun p => decide (P p.1 p.2)) = true) {a : ℕ} (ha : a < xs.length) :
    P xs[a] ys[a] := by
  have hmem : (xs[a], ys[a]'(hlen ▸ ha)) ∈ xs.zip ys := by
    rw [List.mem_iff_getElem]
    exact ⟨a, by simp [← hlen, ha], by simp⟩
  have := (List.all_eq_true.mp h) _ hmem
  simpa using this

/-- If the ordered edge list has no duplicates and the records pass `checkColoring`, there
is one label per edge, the color bound is positive and a feasible edge coloring exists. -/
private theorem checkColoring_sound {i : BipartiteEdgeColoringConflictPartitionInstance}
    {rs : List EdgeRec} (hnd : i.1.2.1.Nodup) (h : checkColoring i rs = true) :
    i.2.length = i.1.2.1.length ∧ 0 < i.1.2.2 ∧
      BipartiteEdgeColoringConflictPartitionFeasible i := by
  obtain ⟨⟨n, es, K⟩, labels⟩ := i
  simp only [checkColoring, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hK, ⟨hElen, hEzip⟩⟩, ⟨hLlen, hLzip⟩⟩, hbound⟩, hpair⟩ := h
  have hEeq : ∀ a (ha : a < es.length), es[a] = (rs[a]'(hElen ▸ ha)).1 := by
    intro a ha
    have := getElem_of_zip_all (fun e (r : EdgeRec) => e.1 = r.1.1 ∧ e.2 = r.1.2) hElen
      (by simpa [Bool.and_eq_true] using hEzip) ha
    exact Prod.ext this.1 this.2
  have hLeq : ∀ a (ha : a < labels.length), labels[a] = (rs[a]'(hLlen ▸ ha)).2.1 := by
    intro a ha
    exact getElem_of_zip_all (fun l (r : EdgeRec) => l = r.2.1) hLlen hLzip ha
  refine ⟨hLlen.trans hElen.symm, hK, rs.map (fun r => r.2.2), ?_, ?_, ?_⟩
  · simp [hElen]
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    simpa using List.all_eq_true.mp hbound r hr
  · intro a ha b hb hab hconf
    have ha' : a < rs.length := hElen ▸ ha
    have hb' : b < rs.length := hElen ▸ hb
    have haL : a < labels.length := hLlen ▸ ha'
    have hbL : b < labels.length := hLlen ▸ hb'
    have hne : es[a] ≠ es[b] := fun heq => hab (hnd.getElem_inj_iff.mp heq)
    have hrne : rs[a].1 ≠ rs[b].1 := by rwa [← hEeq a ha, ← hEeq b hb]
    have hok := List.all_eq_true.mp (List.all_eq_true.mp hpair rs[a] (List.getElem_mem ha'))
      rs[b] (List.getElem_mem hb')
    have hgetEa : es.getD a (0, 0) = rs[a].1 := by rw [List.getD_eq_getElem _ _ ha, hEeq a ha]
    have hgetEb : es.getD b (0, 0) = rs[b].1 := by rw [List.getD_eq_getElem _ _ hb, hEeq b hb]
    have hgetLa : labels.getD a 0 = rs[a].2.1 := by rw [List.getD_eq_getElem _ _ haL, hLeq a haL]
    have hgetLb : labels.getD b 0 = rs[b].2.1 := by rw [List.getD_eq_getElem _ _ hbL, hLeq b hbL]
    have hgetCa : (rs.map fun r => r.2.2).getD a 0 = rs[a].2.2 := by
      rw [List.getD_eq_getElem _ _ (by simp [ha'])]
      simp
    have hgetCb : (rs.map fun r => r.2.2).getD b 0 = rs[b].2.2 := by
      rw [List.getD_eq_getElem _ _ (by simp [hb'])]
      simp
    rw [hgetEa, hgetEb, hgetLa, hgetLb] at hconf
    rw [hgetCa, hgetCb]
    simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_eq_false_eq_eq_false_and_eq_false] at hok
    rcases hok with (⟨h1, h2⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩) | hcol
    · exact absurd (Prod.ext h1 h2) hrne
    · rcases hconf with hc | hc | hc | hc | hc
      · exact absurd hc h1
      · exact absurd hc h2
      · exact absurd hc h3
      · exact absurd hc h4
      · exact absurd hc h5
    · exact hcol

/-- The record list built from an edge list, partition labels and a coloring. -/
private def recsOf (es : List (ℕ × ℕ)) (labels coloring : List ℕ) : List EdgeRec :=
  es.zip (labels.zip coloring)

private theorem length_recsOf {es : List (ℕ × ℕ)} {labels coloring : List ℕ}
    (hL : labels.length = es.length) (hC : coloring.length = es.length) :
    (recsOf es labels coloring).length = es.length := by
  simp [recsOf, hL, hC]

private theorem getElem_recsOf {es : List (ℕ × ℕ)} {labels coloring : List ℕ}
    (hL : labels.length = es.length) (hC : coloring.length = es.length)
    {a : ℕ} (ha : a < es.length) :
    (recsOf es labels coloring)[a]'(by rw [length_recsOf hL hC]; exact ha) =
      (es[a], (labels[a]'(hL ▸ ha), coloring[a]'(hC ▸ ha))) := by
  simp [recsOf]

/-- **Completeness of the edge-coloring check.** A well-formed feasible instance passes
`checkColoring` on `recsOf es labels coloring`. -/
private theorem checkColoring_complete {i : BipartiteEdgeColoringConflictPartitionInstance}
    (hw : WellFormed i) {coloring : List ℕ}
    (hClen : coloring.length = i.1.2.1.length) (hCbound : ∀ c ∈ coloring, c < i.1.2.2)
    (hCconf : ∀ a < i.1.2.1.length, ∀ b < i.1.2.1.length, a ≠ b →
      ((i.1.2.1.getD a (0, 0)).1 = (i.1.2.1.getD b (0, 0)).1 ∨
        (i.1.2.1.getD a (0, 0)).1 = (i.1.2.1.getD b (0, 0)).2 ∨
        (i.1.2.1.getD a (0, 0)).2 = (i.1.2.1.getD b (0, 0)).1 ∨
        (i.1.2.1.getD a (0, 0)).2 = (i.1.2.1.getD b (0, 0)).2 ∨
        i.2.getD a 0 = i.2.getD b 0) →
      coloring.getD a 0 ≠ coloring.getD b 0) :
    checkColoring i (recsOf i.1.2.1 i.2 coloring) = true := by
  obtain ⟨⟨n, es, K⟩, labels⟩ := i
  obtain ⟨-, -, hLlen, hK⟩ := hw
  dsimp only at hClen hCbound hCconf hLlen hK ⊢
  set rs := recsOf es labels coloring
  have hrsLen : rs.length = es.length := length_recsOf hLlen hClen
  simp only [checkColoring, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨hK, ⟨hrsLen.symm, ?_⟩⟩, ⟨hLlen.trans hrsLen.symm, ?_⟩⟩, ?_⟩, ?_⟩
  · intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    have haE : a < es.length := by simp [hrsLen] at ha; omega
    simp [rs, getElem_recsOf hLlen hClen haE]
  · intro p hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    have haE : a < es.length := by simp [hLlen, hrsLen] at ha; omega
    simp [rs, getElem_recsOf hLlen hClen haE]
  · intro r hr
    rw [List.mem_iff_getElem] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    have haE : a < es.length := hrsLen ▸ ha
    rw [getElem_recsOf hLlen hClen haE]
    exact hCbound _ (List.getElem_mem (hClen ▸ haE))
  · intro r hr s hs
    rw [List.mem_iff_getElem] at hr hs
    obtain ⟨a, ha, rfl⟩ := hr
    obtain ⟨b, hb, rfl⟩ := hs
    have haE : a < es.length := hrsLen ▸ ha
    have hbE : b < es.length := hrsLen ▸ hb
    rw [getElem_recsOf hLlen hClen haE, getElem_recsOf hLlen hClen hbE]
    by_cases hab : a = b
    · subst hab; simp [pairOk]
    · simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not, Bool.or_eq_false_eq_eq_false_and_eq_false]
      by_cases hconf :
          es[a].1 = es[b].1 ∨ es[a].1 = es[b].2 ∨ es[a].2 = es[b].1 ∨ es[a].2 = es[b].2 ∨
            labels[a]'(hLlen ▸ haE) = labels[b]'(hLlen ▸ hbE)
      · right
        have hc := hCconf a haE b hbE hab (by
          simpa only [List.getD_eq_getElem _ _ haE, List.getD_eq_getElem _ _ hbE,
            List.getD_eq_getElem _ _ (hLlen ▸ haE), List.getD_eq_getElem _ _ (hLlen ▸ hbE)]
            using hconf)
        simpa only [List.getD_eq_getElem _ _ (hClen ▸ haE),
          List.getD_eq_getElem _ _ (hClen ▸ hbE)] using hc
      · left; right
        push Not at hconf
        exact ⟨⟨⟨⟨hconf.1, hconf.2.1⟩, hconf.2.2.1⟩, hconf.2.2.2.1⟩, hconf.2.2.2.2⟩

/-! ### The verifier on raw bit strings -/

-- Raw encoding of the 2-coloring instance `(n, es, 2)` extracted from an instance bit string.
def graph2 (x : List Bool) : List Bool :=
  delimit (firstFrame (firstFrame x)) ++
    (delimit (firstFrame (afterFrame (firstFrame x))) ++ bitEncode (2 : ℕ))

def edgeEqRaw (_ e r : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat (firstFrame (firstFrame r))) &&
  decide (decodeNat (afterFrame e) = decodeNat (afterFrame (firstFrame r)))

def labelEqRaw (_ l r : List Bool) : Bool :=
  decide (decodeNat l = decodeNat (firstFrame (afterFrame r)))

def colorLtRaw (k r : List Bool) : Bool :=
  decide (decodeNat (afterFrame (afterFrame r)) < decodeNat k)

def pairOkRaw (r s : List Bool) : Bool :=
  (decide (decodeNat (firstFrame (firstFrame r)) = decodeNat (firstFrame (firstFrame s))) &&
   decide (decodeNat (afterFrame (firstFrame r)) = decodeNat (afterFrame (firstFrame s)))) ||
  !(decide (decodeNat (firstFrame (firstFrame r)) = decodeNat (firstFrame (firstFrame s))) ||
    decide (decodeNat (firstFrame (firstFrame r)) = decodeNat (afterFrame (firstFrame s))) ||
    decide (decodeNat (afterFrame (firstFrame r)) = decodeNat (firstFrame (firstFrame s))) ||
    decide (decodeNat (afterFrame (firstFrame r)) = decodeNat (afterFrame (firstFrame s))) ||
    decide (decodeNat (firstFrame (afterFrame r)) = decodeNat (firstFrame (afterFrame s)))) ||
  !decide (decodeNat (afterFrame (afterFrame r)) = decodeNat (afterFrame (afterFrame s)))

def checkColoringRaw (x w₂ : List Bool) : Bool :=
  !(afterFrame (afterFrame (firstFrame x))).isEmpty &&
  all2 edgeEqRaw [] (firstFrame (afterFrame (firstFrame x))) w₂ &&
  all2 labelEqRaw [] (afterFrame x) w₂ &&
  allF colorLtRaw (afterFrame (afterFrame (firstFrame x))) w₂ &&
  allF (fun w r => allF pairOkRaw r w) w₂ w₂

-- The verifier. Given an instance bit string `q.1` and a certificate bit string `q.2`, accepts when
-- `q.1` decodes as an instance, `q.2` begins with a complete self-delimiting frame
-- (`(undelimit q.2).isSome`, packing `delimit w₁ ++ w₂`), `w₂ = afterFrame q.2` decodes as a list
-- of edge records, `w₁ = firstFrame q.2` passes `GraphColoring.Verification.gcCheck` on
-- `(n, es, 2)`, and `w₂` passes the conflict-partition edge-coloring check on `q.1`.
def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := BipartiteEdgeColoringConflictPartitionInstance) q.1).isSome &&
  (undelimit q.2).isSome &&
  (bitDecode (α := List EdgeRec) (afterFrame q.2)).isSome &&
  GraphColoring.Verification.gcCheck (graph2 q.1) (firstFrame q.2) &&
  checkColoringRaw q.1 (afterFrame q.2)

/-! ### NP membership via a bipartition and a list of edge colors -/

/-- Check that the edges are simple and in range, cross the proposed cut, and pass the
conflict-partition check with records formed from the labels and supplied colors. -/
private def check (z : BipartiteEdgeColoringConflictPartitionInstance × List ℕ × List ℕ) : Bool :=
  let i := z.1
  let es := i.1.2.1
  let side := z.2.1
  decide (es.dedup = es) &&
    (es.all fun e => decide (e.1 < i.1.1) && decide (e.2 < i.1.1) &&
      !decide ((e.2, e.1) ∈ es) && !decide (decide (e.1 ∈ side) = decide (e.2 ∈ side))) &&
    checkColoring i (recsOf es i.2 z.2.2)

attribute [local fun_prop] PolyRaw.zip in
private theorem polyCheck : PolyRaw check := by
  unfold check checkColoring recsOf pairOk
  fun_prop

private theorem sound (i : BipartiteEdgeColoringConflictPartitionInstance) (w : List ℕ × List ℕ)
    (h : check (i, w) = true) :
    WellFormed i ∧ BipartiteEdgeColoringConflictPartitionFeasible i := by
  obtain ⟨⟨n, es, K⟩, labels⟩ := i
  obtain ⟨side, colors⟩ := w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨hnd, he⟩, hc⟩ := h
  obtain ⟨hlen, hK, hcol⟩ := checkColoring_sound hnd hc
  refine ⟨⟨⟨hnd, ?_⟩, ?_, hlen, hK⟩, hcol⟩
  · intro e hem
    obtain ⟨⟨⟨hu, hv⟩, hrev⟩, hcut⟩ := he e hem
    exact ⟨hu, hv, fun h => hcut (congrArg (fun v => decide (v ∈ side)) h), hrev⟩
  · have c : (Cslib.Complexity.Karp.edgeGraph n es).Coloring Bool := by
      refine SimpleGraph.Coloring.mk (fun v => decide (v.val ∈ side)) ?_
      intro u v huv
      rcases huv.2 with h | h
      · exact (he _ h).2
      · exact Ne.symm (he _ h).2
    exact c.colorable

private theorem complete (i : BipartiteEdgeColoringConflictPartitionInstance)
    (h : WellFormed i ∧ BipartiteEdgeColoringConflictPartitionFeasible i) :
    ∃ w, check (i, w) = true ∧ (bitEncode w).length ≤
      (Polynomial.C 5 * Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1) + 1).eval
        (bitEncode i).length := by
  obtain ⟨⟨n, es, K⟩, labels⟩ := i
  obtain ⟨hw, colors, hlen, hbound, hconf⟩ := h
  let c := hw.2.1.toColoring (α := Bool) (by decide)
  let ends := es.map Prod.fst ++ es.map Prod.snd
  let side := ends.filter fun v => if hv : v < n then c ⟨v, hv⟩ else false
  refine ⟨(side, colors), ?_, ?_⟩
  · have hside (v : ℕ) (hv : v < n) (hm : v ∈ ends) : decide (v ∈ side) = c ⟨v, hv⟩ := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, List.mem_filter, dite_eq_left hv, and_iff_right hm]
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨⟨hw.1.1, ?_⟩, checkColoring_complete hw hlen hbound hconf⟩
    intro e he
    obtain ⟨hu, hv, hne, hrev⟩ := hw.1.2 e he
    refine ⟨⟨⟨hu, hv⟩, hrev⟩, ?_⟩
    rw [hside e.1 hu (List.mem_append_left _ (List.mem_map_of_mem he)),
      hside e.2 hv (List.mem_append_right _ (List.mem_map_of_mem he))]
    exact c.valid ⟨Fin.ne_of_val_ne hne, Or.inl he⟩
  · let L := (bitEncode ((n, es, K), labels)).length
    have hsize : n.size ≤ L ∧ K.size ≤ L ∧ es.length ≤ L := by
      have := PolyRaw.length_le_encode_list es
      simp only [L, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    have hs := PolyRaw.length_encode_list_le side L fun v hv => by
      have hlt : v < n := by
        have ht := (List.mem_filter.mp hv).2
        by_contra h
        simp [h] at ht
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size hlt.le).trans hsize.1
    have hcolors := PolyRaw.length_encode_list_le colors L fun a ha => by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (hbound a ha).le).trans hsize.2.1
    have hslen : side.length ≤ 2 * L := by
      refine (List.length_filter_le _ ends).trans ?_
      rw [List.length_append, List.length_map, List.length_map]
      omega
    have hs' := hs.trans (Nat.mul_le_mul_right _ hslen)
    have hc' := hcolors.trans (Nat.mul_le_mul_right _ (hlen.le.trans hsize.2.2))
    simp only [PolyRaw.length_encode_prod (side, colors), Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Nat.mul_assoc, L] at hs' hc' ⊢
    omega

/-- **BIPARTITE EDGE COLORING WITH CONFLICT PARTITION belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem bipartiteEdgeColoringConflictPartition_mem_NP :
    bipartiteEdgeColoringConflictPartitionDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)) hc)
    (polyDecodable_prod (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)) hd)
    (polyCanonical_prod hc hc) (polyDecodable_prod hd hd) ?_ polyCheck sound _ complete
  intro x
  cases h : bitDecode (α := BipartiteEdgeColoringConflictPartitionInstance) x <;>
    simp [bipartiteEdgeColoringConflictPartitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.BipartiteEdgeColoringConflictPartition
