/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityLineGraphsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.Linarith

/-!
# 3-COLORABILITY OF LINE GRAPHS belongs to NP

The line graph condition is part of acceptance, not a promise. In addition to a certificate
for GRAPH COLORING with three colors, give each nonisolated vertex the two endpoints of its
edge in a root graph. Distinct vertices must have distinct unordered pairs, meeting exactly
when the vertices are adjacent. Unlisted vertices can use fresh disjoint edges.

Numbering just the endpoints in use takes at most `2n` labels. Only vertices in the edge list
need records, so even a binary vertex count much larger than the edge list causes no blowup.
The verifier scans the decoded lists without iterating up to the vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Representing vertices by edges -/

variable {n : ℕ} {α : Type} {G : SimpleGraph (Fin n)}

@[expose] public def Same (p q : α × α) : Prop :=
  (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1)

@[expose] public def Meet (p q : α × α) : Prop :=
  p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2

@[expose] public def Represents (G : SimpleGraph (Fin n)) (p : Fin n → α × α) : Prop :=
  (∀ v, (p v).1 ≠ (p v).2) ∧ ∀ u v, u ≠ v →
    ¬ Same (p u) (p v) ∧ (Meet (p u) (p v) ↔ G.Adj u v)

private theorem meet_iff (p q : α × α) :
    (∃ a, a ∈ s(p.1, p.2) ∧ a ∈ s(q.1, q.2)) ↔ Meet p q := by
  simp only [Sym2.mem_iff, Meet, or_and_right, exists_or, exists_eq_left]
  tauto

-- Discard unused root vertices and number the remaining ones by a finite initial segment.
private theorem renumber {p : Fin n → α × α} (hp : Represents G p) :
    ∃ k ≤ 2 * n, ∃ q : Fin n → Fin k × Fin k, Represents G q := by
  classical
  let f : Fin n × Bool → α := fun t => if t.2 then (p t.1).1 else (p t.1).2
  let e := Fintype.equivFin (Set.range f)
  let a (v : Fin n) : Set.range f := ⟨(p v).1, (v, true), rfl⟩
  let b (v : Fin n) : Set.range f := ⟨(p v).2, (v, false), rfl⟩
  refine ⟨_, ?_, fun v => (e (a v), e (b v)), ?_, ?_⟩
  · simpa [Nat.mul_comm] using Fintype.card_range_le f
  · intro v
    simpa only [ne_eq, e.injective.eq_iff, Subtype.ext_iff, a, b] using hp.1 v
  · intro u v huv
    simpa only [Same, Meet, e.injective.eq_iff, Subtype.ext_iff, a, b] using hp.2 u v huv

private theorem of_lineGraph (h : MetaMathlibExt.SimpleGraph.IsLineGraph G) :
    ∃ p : Fin n → ℕ × ℕ, Represents G p ∧ ∀ v, (p v).1 < 2 * n ∧ (p v).2 < 2 * n := by
  obtain ⟨m, H, ⟨e⟩⟩ := h
  choose p hp using fun v => Sym2.mk_surjective (e v).val
  have he (v) : s((p v).1, (p v).2) = (e v).val := hp v
  have hr : Represents G p := by
    constructor
    · intro v
      have hm := (e v).property
      rw [← he, SimpleGraph.mem_edgeSet] at hm
      exact hm.ne
    · intro u v huv
      have hne : e u ≠ e v := e.injective.ne huv
      constructor
      · intro hs
        apply hne
        apply Subtype.ext
        rw [← he, ← he, Sym2.eq_iff]
        exact hs
      · rw [← e.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists, and_iff_right hne,
          ← meet_iff, he, he]
  obtain ⟨k, hk, q, hq⟩ := renumber hr
  refine ⟨fun v => ((q v).1.val, (q v).2.val), ?_, fun v =>
    ⟨lt_of_lt_of_le (q v).1.isLt hk, lt_of_lt_of_le (q v).2.isLt hk⟩⟩
  simpa only [Represents, Same, Meet, ne_eq, Fin.ext_iff] using hq

public theorem to_lineGraph {p : Fin n → α × α} (hp : Represents G p) :
    MetaMathlibExt.SimpleGraph.IsLineGraph G := by
  classical
  obtain ⟨k, -, q, hq⟩ := renumber hp
  let f (v : Fin n) := s((q v).1, (q v).2)
  let H := SimpleGraph.fromEdgeSet (Set.range f)
  have hm (v) : f v ∈ H.edgeSet := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨⟨v, rfl⟩, fun h => hq.1 v (Sym2.mk_isDiag_iff.mp h)⟩
  let g : Fin n → H.edgeSet := fun v => ⟨f v, hm v⟩
  have hi : Function.Injective g := by
    intro u v h
    by_contra huv
    exact (hq.2 u v huv).1 (Sym2.eq_iff.mp (congrArg Subtype.val h))
  have hs : Function.Surjective g := by
    rintro ⟨a, ha⟩
    rw [SimpleGraph.edgeSet_fromEdgeSet] at ha
    obtain ⟨v, rfl⟩ := ha.1
    exact ⟨v, rfl⟩
  refine ⟨k, H, ⟨{ toEquiv := Equiv.ofBijective g ⟨hi, hs⟩, map_rel_iff' := ?_ }⟩⟩
  intro u v
  change H.lineGraph.Adj (g u) (g v) ↔ G.Adj u v
  by_cases h : u = v
  · simp [h]
  rw [SimpleGraph.lineGraph_adj_iff_exists, and_iff_right (hi.ne h)]
  exact (meet_iff (q u) (q v)).trans (hq.2 u v h).2

/-! ### A sparse list of vertex records -/

private abbrev Row := ℕ × ℕ × ℕ

private def checkLine (E : List (ℕ × ℕ)) (C : List Row) : Bool :=
  letI (p q : ℕ × ℕ) : Decidable (Same p q) := by unfold Same; infer_instance
  letI (p q : ℕ × ℕ) : Decidable (Meet p q) := by unfold Meet; infer_instance
  decide ((∀ e ∈ E, (∃ r ∈ C, e.1 = r.1) ∧ (∃ r ∈ C, e.2 = r.1)) ∧
    ∀ r ∈ C, ∀ s ∈ C, r.2.1 ≠ r.2.2 ∧ (r.1 ≠ s.1 → ¬ Same r.2 s.2 ∧
      (Meet r.2 s.2 ↔ (r.1, s.1) ∈ E ∨ (s.1, r.1) ∈ E)))

private theorem checkLine_sound {E : List (ℕ × ℕ)} {C : List Row} (hc : checkLine E C = true) :
    MetaMathlibExt.SimpleGraph.IsLineGraph (GraphColoring.Graph (n, E, 3)) := by
  classical
  simp only [checkLine, decide_eq_true_eq] at hc
  let listed (v : Fin n) := ∃ p, (v.val, p) ∈ C
  have cover {u v : Fin n} (h : (u.val, v.val) ∈ E) : listed u ∧ listed v := by
    obtain ⟨⟨r, hr, hu⟩, ⟨s, hs, hv⟩⟩ := hc.1 _ h
    exact ⟨⟨r.2, by rw [show u.val = r.1 from hu]; exact hr⟩,
      ⟨s.2, by rw [show v.val = s.1 from hv]; exact hs⟩⟩
  have both {u v : Fin n} (h : (GraphColoring.Graph (n, E, 3)).Adj u v) : listed u ∧ listed v :=
    h.2.elim cover fun h' => (cover h').symm
  -- No consistency test between duplicate records is needed: choose just one per vertex.
  let p (v : Fin n) : (ℕ ⊕ Fin n × Bool) × (ℕ ⊕ Fin n × Bool) :=
    if h : listed v then (.inl h.choose.1, .inl h.choose.2)
    else (.inr (v, false), .inr (v, true))
  apply to_lineGraph (p := p)
  constructor
  · intro v
    by_cases hv : listed v
    · simpa [p, hv] using (hc.2 _ hv.choose_spec _ hv.choose_spec).1
    · simp [p, hv]
  · intro u v huv
    by_cases hu : listed u
    · by_cases hv : listed v
      · have h := (hc.2 _ hu.choose_spec _ hv.choose_spec).2 (Fin.val_ne_of_ne huv)
        change ¬ Same (p u) (p v) ∧ (Meet (p u) (p v) ↔
          u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E))
        simpa [p, hu, hv, Same, Meet, huv] using h
      · have h : ¬ (GraphColoring.Graph (n, E, 3)).Adj u v := fun ha => hv (both ha).2
        simp [p, hu, hv, Same, Meet, h]
    · have h : ¬ (GraphColoring.Graph (n, E, 3)).Adj u v := fun ha => hu (both ha).1
      by_cases hv : listed v <;> simp [p, hu, hv, Same, Meet, h, huv]

private theorem checkLine_complete {E : List (ℕ × ℕ)}
    (hw : WellFormed (n, E)) : ∃ C : List Row, checkLine E C = true ∧ C.length = 2 * E.length ∧
      ∀ r ∈ C, r.1 < n ∧ r.2.1 < 2 * n ∧ r.2.2 < 2 * n := by
  obtain ⟨p, hp, hb⟩ := of_lineGraph hw.2
  let ends (e : {e // e ∈ E}) : List (Fin n) :=
    [⟨e.val.1, (hw.1.2 _ e.property).1⟩, ⟨e.val.2, (hw.1.2 _ e.property).2.1⟩]
  let row (v : Fin n) : Row := (v.val, p v)
  let C := (E.attach.flatMap ends).map row
  have origin {r} (hr : r ∈ C) : ∃ v, row v = r := by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨v, rfl⟩
  refine ⟨C, ?_, by simp [C, List.length_flatMap, ends, Nat.mul_comm], ?_⟩
  · simp only [checkLine, decide_eq_true_eq]
    constructor
    · intro e he
      let a : {e // e ∈ E} := ⟨e, he⟩
      have mem (v : Fin n) (hv : v ∈ ends a) : row v ∈ C :=
        List.mem_map_of_mem (List.mem_flatMap.mpr ⟨a, List.mem_attach _ _, hv⟩)
      exact ⟨⟨_, mem _ List.mem_cons_self, rfl⟩,
        ⟨_, mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩⟩
    · intro r hr s hs
      obtain ⟨u, rfl⟩ := origin hr
      obtain ⟨v, rfl⟩ := origin hs
      refine ⟨hp.1 u, fun h => ?_⟩
      have huv : u ≠ v := fun he => h (congrArg Fin.val he)
      exact ⟨(hp.2 u v huv).1, (hp.2 u v huv).2.trans (and_iff_right huv)⟩
  · intro r hr
    obtain ⟨v, rfl⟩ := origin hr
    exact ⟨v.isLt, hb v⟩

/-! ### Checking the coloring and the line graph representation together -/

private def endpoints (E : List (ℕ × ℕ)) := E.map Prod.fst ++ E.map Prod.snd

-- Read each vertex's color at its first position in the endpoint list, defaulting to
-- zero for missing or out-of-range colors. The verifier checks every pair against this choice.
private def color (E cs : List (ℕ × ℕ)) (v : ℕ) : Fin 3 :=
  let c := (endpoints cs).getD ((endpoints E).idxOf v) 0
  ⟨if c < 3 then c else 0, by split <;> omega⟩

private def verify (z : ThreeColorabilityLineGraphsInstance × List (ℕ × ℕ) × List Row) : Bool :=
  let E := z.1.2
  let f := color E z.2.1
  decide (E.Nodup ∧ ∀ e ∈ E, e.1 < z.1.1 ∧ e.2 < z.1.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) &&
    checkLine E z.2.2 && decide (∀ e ∈ E, (f e.1).val ≠ (f e.2).val) &&
    decide (E.map (fun e => ((f e.1).val, (f e.2).val)) = z.2.1)

private theorem polyVerify : PolyRaw verify := by
  unfold verify checkLine Same Meet
  simp only [← List.dedup_eq_self, ne_eq, List.decide_forall_mem, List.decide_exists_mem,
    Bool.decide_and, Bool.decide_or, decide_implies, decide_not, Bool.decide_iff_dist,
    Bool.beq_eq_decide_eq, dite_eq_ite, ite_not]
  simp only [color, endpoints]
  fun_prop

private theorem sound (i : ThreeColorabilityLineGraphsInstance) (w : List (ℕ × ℕ) × List Row)
    (h : verify (i, w) = true) : WellFormed i ∧ ThreeColorabilityLineGraphsFeasible i := by
  obtain ⟨n, E⟩ := i
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, ne_eq, Fin.val_inj] at h
  obtain ⟨⟨⟨hw, hl⟩, hc⟩, -⟩ := h
  refine ⟨⟨hw, checkLine_sound hl⟩, ⟨SimpleGraph.Coloring.mk (fun v => color E w.1 v.val) ?_⟩⟩
  intro u v huv
  exact huv.2.elim (fun he => hc _ he) (fun he => Ne.symm (hc _ he))

private theorem complete {E : List (ℕ × ℕ)} (hw : WellFormed (n, E))
    (hf : ThreeColorabilityLineGraphsFeasible (n, E)) :
    ∃ w, verify ((n, E), w) = true ∧
      (bitEncode w).length ≤ 20 * ((bitEncode (n, E)).length + 1) ^ 2 := by
  obtain ⟨c⟩ := hf
  obtain ⟨C, hc, hl, ht⟩ := checkLine_complete hw
  let f (v : ℕ) : Fin 3 := if h : v < n then c ⟨v, h⟩ else 0
  let cs := E.map fun e => ((f e.1).val, (f e.2).val)
  have read (v : ℕ) (hv : v ∈ endpoints E) : color E cs v = f v := by
    have hcs : endpoints cs = (endpoints E).map (fun u => (f u).val) := by
      simp [endpoints, cs, Function.comp_def]
    apply Fin.ext
    simp [color, hcs, List.getD_eq_getElem?_getD, List.getElem?_idxOf hv, (f v).isLt]
  have agree (e : ℕ × ℕ) (he : e ∈ E) :
      color E cs e.1 = f e.1 ∧ color E cs e.2 = f e.2 :=
    ⟨read _ (List.mem_append_left _ (List.mem_map_of_mem he)),
     read _ (List.mem_append_right _ (List.mem_map_of_mem he))⟩
  refine ⟨(cs, C), ?_, ?_⟩
  · simp only [verify, Bool.and_eq_true, decide_eq_true_eq, ne_eq, Fin.val_inj]
    refine ⟨⟨⟨hw.1, hc⟩, ?_⟩, List.map_congr_left ?_⟩
    · intro e he
      obtain ⟨hu, hv, hne, -⟩ := hw.1.2 e he
      rw [(agree e he).1, (agree e he).2]
      simp only [f, hu, hv, dite_true]
      exact c.valid ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    · intro e he
      rw [(agree e he).1, (agree e he).2]
  · let x := (bitEncode (n, E)).length
    have he : E.length ≤ x := (PolyRaw.length_le_encode_list E).trans
      (PolyRaw.length_encode_snd_le (n, E))
    have hcs : (bitEncode cs).length ≤ x * 15 := by
      refine (PolyRaw.length_encode_list_le cs 7 ?_).trans
        (Nat.mul_le_mul_right 15 (by simpa [cs] using he))
      rintro _ h
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp h
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have bound (a : Fin 3) : a.val.size ≤ 2 := Nat.size_le.mpr (by omega)
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 (bound _)) (bound _)) 1
    have hC : (bitEncode C).length ≤ 2 * x * (2 * (5 * x + 2) + 1) := by
      refine (PolyRaw.length_encode_list_le C (5 * x + 2) ?_).trans
        (Nat.mul_le_mul_right _ (hl ▸ Nat.mul_le_mul_left 2 he))
      intro r hr
      obtain ⟨hv, ha, hb⟩ := ht r hr
      have h2 : (bitEncode (2 * n)).length ≤ x := by
        rw [two_mul]
        exact (PolyRaw.length_encode_add_le n n).trans (by
          simp only [x, PolyRaw.length_encode_prod]; omega)
      have h₁ := (PolyRaw.length_encode_nat_mono (show r.1 ≤ 2 * n by omega)).trans h2
      have h₂ := (PolyRaw.length_encode_nat_mono ha.le).trans h2
      have h₃ := (PolyRaw.length_encode_nat_mono hb.le).trans h2
      simp only [PolyRaw.length_encode_prod]
      omega
    rw [PolyRaw.length_encode_prod]
    change 2 * (bitEncode cs).length + 1 + (bitEncode C).length ≤ 20 * (x + 1) ^ 2
    nlinarith

/-- **3-COLORABILITY OF LINE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeColorabilityLineGraphs_mem_NP :
    threeColorabilityLineGraphsDec ∈ Cslib.Complexity.NP := by
  have pair := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have decPair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (polyCanonical_prod polyCanonical_nat (polyCanonical_list pair))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list decPair))
    (polyCanonical_prod (polyCanonical_list pair)
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat pair)))
    (polyDecodable_prod (polyDecodable_list decPair)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat decPair)))
    (P := fun i => WellFormed i ∧ ThreeColorabilityLineGraphsFeasible i) ?_ polyVerify sound
    (Polynomial.C 20 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases h : bitDecode (α := ThreeColorabilityLineGraphsInstance) x <;>
      simp [threeColorabilityLineGraphsDec, h]
  · rintro ⟨n, E⟩ ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs
