/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# CHROMATIC INDEX of cubic graphs belongs to NP

A proper edge coloring with three colors gives every vertex degree at most three. So once the
verifier has checked the coloring and the simple edge list, it suffices to check `2 |E| = 3 n`:
the degree sum then forces equality at every vertex. In particular, a vertex absent from the
list makes this check fail even if the listed edges admit a proper three-edge-coloring.

The certificate is a list of colors. The color of an edge is the entry at the position of that edge
in the edge list, and a missing entry counts as color `0`. The verifier checks the simple edge list,
the equation `2 |E| = 3 n`, that every edge has a color below three, and that distinct edges sharing
an endpoint have different colors. A yes-instance has an accepted certificate of encoded length at
most five times that of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicChromaticIndex

/-- An instance: vertex count `n` (vertices `0, …, n - 1`) and edge list. -/
abbrev CubicChromaticIndexInstance := ℕ × List (ℕ × ℕ)

/-- The graph of the instance as a `SimpleGraph (Fin n)`. -/
def Graph (i : CubicChromaticIndexInstance) : SimpleGraph (Fin i.1) :=
  Cslib.Complexity.Karp.edgeGraph i.1 i.2

open Classical in
/-- Well-formedness of an instance: the edge list describes a simple graph (no duplicate edges
in either orientation, no self-loops, endpoints in range), and the graph is cubic: every vertex
has degree exactly 3. -/
def WellFormed (i : CubicChromaticIndexInstance) : Prop :=
  (i.2.Nodup ∧ ∀ e ∈ i.2, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2) ∧
    (Graph i).IsRegularOfDegree 3

/-- The edges can be colored with 3 colors, edges sharing an endpoint getting different
colors: the line graph is 3-colorable (chromatic index at most 3). -/
def CubicChromaticIndexFeasible (i : CubicChromaticIndexInstance) : Prop :=
  (Graph i).lineGraph.Colorable 3

open Classical in
/-- CHROMATIC INDEX of cubic graphs as a decision problem over bitstrings. -/
noncomputable def cubicChromaticIndexDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := CubicChromaticIndexInstance) x with
  | some i => decide (WellFormed i ∧ CubicChromaticIndexFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### From listed pairs to the line graph -/

variable {n : ℕ} {es : List (ℕ × ℕ)}

/-- The edge list `es` describes a simple graph on the vertices `0, …, n - 1`: the first half of
`WellFormed (n, es)`. -/
private abbrev Simple (n : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es

/-- The edge represented by one entry of a simple edge list. -/
private def asEdge (h : Simple n es) (p : ↥es.toFinset) : (Graph (n, es)).edgeSet :=
  let hp := List.mem_toFinset.mp p.property
  let hb := h.2 p.val hp
  ⟨s(⟨p.val.1, hb.1⟩, ⟨p.val.2, hb.2.1⟩), (Graph (n, es)).mem_edgeSet.mpr
    ⟨fun he => hb.2.2.1 (congrArg Fin.val he), Or.inl hp⟩⟩

/-- A valid edge list represents each undirected edge exactly once. -/
private noncomputable def listedEdges (h : Simple n es) :
    ↥es.toFinset ≃ (Graph (n, es)).edgeSet := by
  refine Equiv.ofBijective (asEdge h) ⟨?_, ?_⟩
  · intro p q he
    have he' := congrArg Subtype.val he
    simp only [asEdge, Sym2.eq_iff, Fin.ext_iff] at he'
    rcases he' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Subtype.ext (Prod.ext ha hb)
    · have hq := List.mem_toFinset.mp q.property
      have hs : q.val = (p.val.2, p.val.1) := Prod.ext hb.symm ha.symm
      exact absurd (hs ▸ hq) (h.2 _ (List.mem_toFinset.mp p.property)).2.2.2
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | mk a b =>
      rcases ((Graph (n, es)).mem_edgeSet.mp he).2 with hab | hba
      · exact ⟨⟨(a.val, b.val), List.mem_toFinset.mpr hab⟩, Subtype.ext rfl⟩
      · exact ⟨⟨(b.val, a.val), List.mem_toFinset.mpr hba⟩, Subtype.ext Sym2.eq_swap⟩

/-- The two listed pairs share an endpoint. -/
private abbrev Overlap (p q : ℕ × ℕ) : Prop :=
  p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2

private theorem listed_adj (h : Simple n es) (p q : ↥es.toFinset) :
    (Graph (n, es)).lineGraph.Adj (listedEdges h p) (listedEdges h q) ↔
      p.val ≠ q.val ∧ Overlap p.val q.val := by
  rw [SimpleGraph.lineGraph_adj_iff_exists, (listedEdges h).injective.ne_iff,
    ← Subtype.val_injective.ne_iff]
  apply and_congr_right
  intro _
  change (∃ v, v ∈ (asEdge h p).val ∧ v ∈ (asEdge h q).val) ↔ _
  simp only [asEdge, Sym2.mem_iff, or_and_right, exists_or, exists_eq_left]
  simp only [Fin.ext_iff, or_assoc]

open Classical in
/-- With a proper three-edge-coloring the degree sum detects cubicity. -/
private theorem cubic_iff (h : Simple n es) (hc : CubicChromaticIndexFeasible (n, es)) :
    (Graph (n, es)).IsRegularOfDegree 3 ↔ 2 * es.length = 3 * n := by
  let G := Graph (n, es)
  obtain ⟨c⟩ := hc
  have hle (v : Fin n) (_ : v ∈ Finset.univ) : G.degree v ≤ 3 := by
    let f : G.incidenceSet v → Fin 3 := fun e => c ⟨e.val, e.property.1⟩
    have hi : Function.Injective f := by
      intro e e' he
      by_contra hne
      apply c.valid (v := ⟨e.val, e.property.1⟩) (w := ⟨e'.val, e'.property.1⟩) _ he
      exact SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨fun heq => hne (Subtype.ext (Subtype.mk.inj heq)), v, e.property.2, e'.property.2⟩
    simpa only [SimpleGraph.card_incidenceSet_eq_degree, Fintype.card_fin] using
      Fintype.card_le_of_injective f hi
  have hcard : G.edgeFinset.card = es.length := by
    rw [SimpleGraph.edgeFinset_card, ← Fintype.card_congr (listedEdges h),
      Fintype.card_coe, List.toFinset_card_of_nodup h.1]
  have heq := Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun v : Fin n => G.degree v)
    (g := fun _ => 3) hle
  rw [G.sum_degrees_eq_twice_card_edges, hcard, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Fintype.card_fin, Nat.mul_comm n] at heq
  simpa only [SimpleGraph.IsRegularOfDegree, Finset.mem_univ, forall_const] using heq.symm

/-! ### The certificate check -/

/-- The color that the list `w` gives to the listed edge `e`: the entry of `w` at the first position
of `e` in `es`, or `0` if `w` has no such entry. -/
private def color (es : List (ℕ × ℕ)) (w : List ℕ) (e : ℕ × ℕ) : ℕ := w.getD (es.idxOf e) 0

/-- The verifier: `es` is a simple edge list on `0, …, n - 1` with `2 |es| = 3 n`, its edges have
colors below three in `w`, and distinct edges that share an endpoint have different colors. -/
private def check (n : ℕ) (es : List (ℕ × ℕ)) (w : List ℕ) : Bool :=
  decide (Simple n es ∧ 2 * es.length = 3 * n ∧ ∀ e ∈ es, color es w e < 3 ∧
    ∀ f ∈ es, e = f ∨ ¬Overlap e f ∨ color es w e ≠ color es w f)

private theorem polyCheck : PolyRaw fun z : CubicChromaticIndexInstance × List ℕ =>
    check z.1.1 z.1.2 z.2 := by
  simp only [check, Simple, Overlap, color, ← List.dedup_eq_self, List.decide_forall_mem, ne_eq,
    Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

private theorem sound {w : List ℕ} (hw : check n es w = true) :
    WellFormed (n, es) ∧ CubicChromaticIndexFeasible (n, es) := by
  obtain ⟨h, hs, hc⟩ := of_decide_eq_true hw
  have hf : CubicChromaticIndexFeasible (n, es) := by
    refine ⟨SimpleGraph.Coloring.mk (fun e => ⟨color es w ((listedEdges h).symm e).val,
      (hc _ (List.mem_toFinset.mp ((listedEdges h).symm e).property)).1⟩) ?_⟩
    intro a b
    obtain ⟨p, rfl⟩ := (listedEdges h).surjective a
    obtain ⟨q, rfl⟩ := (listedEdges h).surjective b
    rw [listed_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rintro ⟨hne, ho⟩ he
    exact ((hc _ (List.mem_toFinset.mp p.property)).2 _ (List.mem_toFinset.mp q.property)).elim hne
      (Or.elim · (· ho) (· (congrArg Fin.val he)))
  exact ⟨⟨h, (cubic_iff h hf).mpr hs⟩, hf⟩

private theorem complete (hw : WellFormed (n, es)) (hf : CubicChromaticIndexFeasible (n, es)) :
    ∃ w, check n es w = true ∧ (bitEncode w).length ≤ 5 * (bitEncode (n, es)).length := by
  have h : Simple n es := hw.1
  have hs := (cubic_iff h hf).mp hw.2
  obtain ⟨c⟩ := hf
  let col (e : ℕ × ℕ) : ℕ :=
    if he : e ∈ es.toFinset then (c (listedEdges h ⟨e, he⟩)).val else 0
  have hcol (p : ↥es.toFinset) : color es (es.map col) p.val = (c (listedEdges h p)).val := by
    have hp := List.mem_toFinset.mp p.property
    simp [color, col, List.getD_eq_getElem?_getD, List.idxOf_lt_length_iff.mpr hp, hp]
  refine ⟨es.map col, decide_eq_true ⟨h, hs, fun e he => ?_⟩, ?_⟩
  · let p : ↥es.toFinset := ⟨e, List.mem_toFinset.mpr he⟩
    refine ⟨(hcol p).trans_lt (Fin.isLt _), fun f hf => ?_⟩
    let q : ↥es.toFinset := ⟨f, List.mem_toFinset.mpr hf⟩
    by_contra! hn
    exact c.valid ((listed_adj h p q).mpr ⟨hn.1, hn.2.1⟩)
      (Fin.ext ((hcol p).symm.trans (hn.2.2.trans (hcol q))))
  · have hb := PolyRaw.length_encode_list_le (es.map col) 2 fun k hk => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
      simp only [col, dite_eq_left (List.mem_toFinset.mpr he)]
      omega
    have hl := (PolyRaw.length_le_encode_list es).trans (PolyRaw.length_encode_snd_le (n, es))
    rw [List.length_map] at hb
    omega

/-! ### NP membership -/

/-- **CHROMATIC INDEX of cubic graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cubicChromaticIndex_mem_NP :
    cubicChromaticIndexDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ CubicChromaticIndexFeasible i) (fun x => ?_) polyCheck
    (fun _ _ => sound) (Polynomial.C 5 * Polynomial.X) fun i hi => by simpa using complete hi.1 hi.2
  cases hx : bitDecode (α := CubicChromaticIndexInstance) x <;> simp [cubicChromaticIndexDec, hx]

end MetaMathlibExt.Complexity.NPComplete.CubicChromaticIndex
