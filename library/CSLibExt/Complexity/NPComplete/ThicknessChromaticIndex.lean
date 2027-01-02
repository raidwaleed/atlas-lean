/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgeColoring
public import CSLibExt.Complexity.NPComplete.GraphThicknessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ChromaticNumberLineGraphsHardness
import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.VerifierTime
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.LevinReduction
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.Preimage
import MathlibExt.GraphTheory.HamiltonianBook.Drawing

/-!
# CHROMATIC INDEX for graphs of thickness at most k is NP-complete, for every fixed k ≥ 2

Fix `k`. INSTANCE: a graph `G = (V, E)` of thickness at most `k` and a positive integer `K`.
QUESTION: is the chromatic index of `G` at most `K`, i.e., can `E` be partitioned into at most
`K` sets none of which contains two edges with a common endpoint?

There is one decision problem for each `k`, and it is NP-complete for every fixed `k ≥ 2`.
Thickness `1` (planar graphs) is not claimed.

The instance, its simple-edge-list conditions and the question are those of EDGE COLORING
(`EdgeColoring.EdgeColoringInstance`: vertex count, edge list, `K`;
`EdgeColoring.EdgeColoringFeasible`: a color below `K` for every edge, different on any two edges
that share an endpoint). [OPEN5]'s positive `K` is added to `WellFormed`.

Thickness: a graph has thickness at most `k` when its edges can be partitioned into `k` classes
each spanning a planar subgraph on all the vertices. This is
`GraphThickness.GraphThicknessFeasible (n, E, k)`: a map `f` from the edges to `Fin k` whose classes
`GraphThickness.edgeClass` each give a graph satisfying the shared planarity predicate
`SimpleGraph.IsPlanar` (a crossing-free straight-line drawing; by Fáry's theorem, planarity of
finite simple graphs).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).

A certificate for a yes-instance gives every edge the number of a layer, below `k`, followed by a
satisfying assignment of a formula which says that the instance is a yes-instance of EDGE COLORING
and that the edges of every layer form a planar graph (`PlanarKernelDegreeBounded.planarDec`).

The theorem below is a published result, and its proof here makes no claim of independence or
priority.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), open problem [OPEN5] CHROMATIC INDEX (the
problem); I. Holyer, "The NP-completeness of edge-coloring", SIAM Journal on Computing 10(4) (1981),
718-720, doi:10.1137/0210055 (NP-complete for `K = 3` and cubic graphs); D. S. Johnson, "The
NP-completeness column: an ongoing guide", J. Algorithms 6 (1985), 434-451,
doi:10.1016/0196-6774(85)90012-4, Table 1 (CHROMATIC INDEX on thickness-`k` graphs: NP-complete,
citing Holyer).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThicknessChromaticIndex

@[expose] public section

/-- Well-formedness of an instance for the thickness bound `k`: a well-formed CHROMATIC INDEX
instance (a simple edge list on `0, ..., n - 1`) whose graph has thickness at most `k`, with `0 <
K`. -/
def WellFormed (k : ℕ) (i : EdgeColoring.EdgeColoringInstance) : Prop :=
  EdgeColoring.WellFormed i ∧ GraphThickness.GraphThicknessFeasible (i.1, i.2.1, k) ∧ 0 < i.2.2

open Classical in
/-- CHROMATIC INDEX for graphs of thickness at most `k`, as a decision problem over
bitstrings. -/
noncomputable def thicknessChromaticIndexDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := EdgeColoring.EdgeColoringInstance) x with
  | some i => decide (WellFormed k i ∧ EdgeColoring.EdgeColoringFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop Cslib.CookLevin
open EdgeColoring (EdgeColoringInstance EdgeColoringFeasible edgeColoringDec)
open GraphThickness (GraphThicknessFeasible edgeClass)
open PlanarKernelDegreeBounded (planarDec)

private theorem dec_encode (k : ℕ) (i : EdgeColoringInstance) :
    thicknessChromaticIndexDec k (bitEncode i) = true ↔
      WellFormed k i ∧ EdgeColoringFeasible i := by
  simp only [thicknessChromaticIndexDec, bitDecode_bitEncode, decide_eq_true_eq]

/-! ### Two layers for a cubic graph with a proper coloring of its edges by three colors -/

section Pairings

variable {V : Type}

-- `a` is an involution of `S` without fixed points: it pairs up the elements of `S`.
private def Pairs (a : V → V) (S : Finset V) : Prop := ∀ x ∈ S, a x ∈ S ∧ a (a x) = x ∧ a x ≠ x

-- In the order of the numbers `p`, no two of the pairs `{x, a x}` with `x ∈ S` cross.
private def Nested (a : V → V) (p : V → ℕ) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬(p x < p y ∧ p y < p (a x) ∧ p (a x) < p (a y))

-- Two pairings of a finite set have a common order in which no two pairs of the same pairing cross.
private theorem exists_order {a : V → V} (S : Finset V) (b : V → V) (ha : Pairs a S)
    (hb : Pairs b S) :
    ∃ p : V → ℕ, (∀ x ∈ S, ∀ y ∈ S, p x = p y → x = y) ∧ Nested a p S ∧ Nested b p S := by
  classical
  induction S using Finset.strongInduction generalizing b with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨fun _ => 0, by simp [Nested]⟩
    obtain ⟨y, hxy⟩ : ∃ y, a x = y := ⟨_, rfl⟩
    obtain ⟨c, hxc⟩ : ∃ c, b x = c := ⟨_, rfl⟩
    obtain ⟨d, hyd⟩ : ∃ d, b y = d := ⟨_, rfl⟩
    have hy := hxy ▸ ha x hx
    have hc := hxc ▸ hb x hx
    have hd := hyd ▸ hb y hy.1
    -- Remove the pair `{x, y}` of `a`, and pair up the partners `c` and `d` of `x` and `y` in `b`.
    obtain ⟨T, hT, mem⟩ : ∃ T ⊂ S, ∀ z, z ∈ T ↔ z ≠ y ∧ z ≠ x ∧ z ∈ S :=
      ⟨(S.erase x).erase y, (Finset.erase_subset _ _).trans_ssubset (Finset.erase_ssubset hx),
        by simp [Finset.mem_erase]⟩
    have ha' : Pairs a T := fun z hz => by grind [ha z]
    by_cases h : c = y
    · obtain ⟨p, hp, h₁, h₂⟩ := ih T hT b ha' fun z hz => by grind [hb z]
      refine ⟨fun z => if z = x then 0 else if z = y then 1 else p z + 2, by grind,
        fun z hz w hw => ?_, fun z hz w hw => ?_⟩
      · have := h₁ z
        grind [ha z hz, ha w hw]
      · have := h₂ z
        grind [hb z hz, hb w hw]
    obtain ⟨p, hp, h₁, h₂⟩ := ih T hT (fun z => if z = c then d else if z = d then c else b z) ha'
      fun z hz => by grind [hb z]
    -- Put `x` and `y` right after `c`.
    refine ⟨fun z => if z = x then 3 * p c + 1 else if z = y then 3 * p c + 2 else 3 * p z,
      fun z hz w hw => by grind [hp z, hp c], fun z hz w hw => ?_, fun z hz w hw => ?_⟩
    · have := h₁ z
      grind [ha z hz, ha w hw]
    · have hbz := hb z hz
      have hbw := hb w hw
      have hcT : c ∈ T := by grind
      have hdT : d ∈ T := by grind
      have := hp c hcT
      by_cases h₀ : z = x ∨ z = c ∨ w = x ∨ w = c
      · grind
      by_cases hzy : z = y
      · have := h₂ c hcT w
        grind
      by_cases hwy : w = y
      · grind [h₂ z (by grind) c hcT]
      grind [h₂ z (by grind) w (by grind)]

-- A finite graph whose edges all belong to one of two pairings of its vertices is planar.
private theorem planar_of_pairings [Finite V] {G : SimpleGraph V} {a b : V → V}
    (ha : ∀ v, a (a v) = v ∧ a v ≠ v) (hb : ∀ v, b (b v) = v ∧ b v ≠ v)
    (h : ∀ u v, G.Adj u v → v = a u ∨ v = b u) : G.IsPlanar := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨p, hp, h₁, h₂⟩ := exists_order (a := a) Finset.univ b
    (fun x _ => ⟨Finset.mem_univ _, ha x⟩) (fun x _ => ⟨Finset.mem_univ _, hb x⟩)
  simp only [Nested, Finset.mem_univ, forall_const] at hp h₁ h₂
  -- The pairs of `a` go on the first page of a book and the other edges on the second.
  refine MathlibExt.GraphTheory.HamiltonianBook.planar_of_book
    ⟨p, hp, fun e => if ∀ u ∈ e.1, a u ∈ e.1 then 0 else 1, ?_⟩
  rintro ⟨e, he⟩ ⟨f, hf⟩ ⟨v, w, x, y, hv, hw, hvw, hx, hy, hxy, hc⟩
  obtain rfl := (Sym2.mem_and_mem_iff hvw).mp ⟨hv, hw⟩
  obtain rfl := (Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩
  simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  grind [h₁ v x, h₁ x v, h₂ v x, h₂ x v, h v w he, h x y hf, ha v, ha w, ha x, ha y]

end Pairings

-- For a simple edge list, the edges have a coloring as in the question exactly when the line graph
-- can be colored with `K` colors.
private theorem feasible_iff {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : EdgeColoring.WellFormed (n, es, K)) :
    EdgeColoringFeasible (n, es, K) ↔ (edgeGraph n es).lineGraph.Colorable K := by
  rw [← ChromaticNumberLineGraphs.linePairs_feasible_iff (K := K) hw]
  constructor
  · rintro ⟨c, hl, hlt, hc⟩
    dsimp only at hl hlt hc
    refine ⟨SimpleGraph.Coloring.mk (fun i : Fin es.length =>
      ⟨c[i.1]'(i.2.trans_eq hl.symm), hlt _ (List.getElem_mem _)⟩) fun {i j} hij he => ?_⟩
    obtain ⟨hne, hs⟩ := (ChromaticNumberLineGraphs.linePairs_adj es i j).mp hij
    refine hc i i.2 j j.2 (Fin.val_ne_of_ne hne) ?_ ?_
    · simpa using hs
    · simpa [hl] using he
  · rintro ⟨C⟩
    refine ⟨List.ofFn fun i : Fin es.length => (C i : ℕ), by simp, fun c hc => ?_,
      fun a ha b hb hab hs => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
      exact (C i).2
    · dsimp only at ha hb hs
      have := C.valid ((ChromaticNumberLineGraphs.linePairs_adj es ⟨a, ha⟩ ⟨b, hb⟩).mpr
        ⟨fun h => hab (congrArg Fin.val h), by simpa [ha, hb] using hs⟩)
      simpa [ha, hb, Fin.ext_iff] using this

-- A cubic graph whose edges have a proper coloring with three colors has thickness at most `k` for
-- every `k ≥ 2`.
private theorem thickness_of_colorable {n k : ℕ} {es : List (ℕ × ℕ)} (hk : 2 ≤ k)
    (hw : CubicChromaticIndex.WellFormed (n, es))
    (hc : (edgeGraph n es).lineGraph.Colorable 3) : GraphThicknessFeasible (n, es, k) := by
  classical
  obtain ⟨C⟩ := hc
  obtain ⟨φ, hφ⟩ := ChromaticNumberLineGraphs.exists_linePairs_iso (K := 3) hw.1
  have inj {v w w' : Fin n} (e e' : (edgeGraph n es).edgeSet) (h : e.1 = s(v, w))
      (h' : e'.1 = s(v, w')) (he : C e = C e') : w = w' := by
    by_contra hne
    exact C.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨fun hee => hne (Sym2.congr_right.mp (h.symm.trans ((congrArg Subtype.val hee).trans h'))),
        v, by simp [h], by simp [h']⟩) he
  -- The edge `e i v` of color `i` at the vertex `v` leads to the vertex `m i v`.
  have ex (i : Fin 3) (v : Fin n) :
      ∃ w, ∃ e : (edgeGraph n es).edgeSet, e.1 = s(v, w) ∧ C e = i := by
    have hs := ((Fintype.bijective_iff_injective_and_card
      fun w : (edgeGraph n es).neighborSet v => C ⟨s(v, w.1), w.2⟩).mpr
        ⟨fun w w' h => Subtype.ext (inj _ _ rfl rfl h), by
          rw [SimpleGraph.card_neighborSet_eq_degree, Fintype.card_fin]; exact hw.2 v⟩).2
    obtain ⟨w, hw⟩ := hs i
    exact ⟨w.1, _, rfl, hw⟩
  choose m e hm hC using ex
  have invol (i : Fin 3) (v : Fin n) : m i (m i v) = v ∧ m i v ≠ v :=
    ⟨inj (e i (m i v)) (e i v) (hm i _) ((hm i v).trans Sym2.eq_swap) (by rw [hC, hC]),
      fun h => by have := (e i v).2; rw [hm, h] at this; exact this.1 rfl⟩
  -- Colors `0` and `1` make up the first layer and color `2` the second.
  let f (j : Fin es.length) : Fin k :=
    if C (φ j) = 2 then ⟨1, hk⟩ else ⟨0, Nat.zero_lt_of_lt hk⟩
  refine ⟨f, fun c => planar_of_pairings (invol (if c.val = 0 then 0 else 2))
    (invol (if c.val = 0 then 1 else 2)) fun u v huv => ?_⟩
  obtain ⟨j, hj, he⟩ : ∃ j : Fin es.length, f j = c ∧ (φ j).1 = s(u, v) := by
    rcases huv.2 with h | h <;> obtain ⟨j, hj, he⟩ := List.mem_map.mp h <;>
      refine ⟨j, by simpa using hj, Sym2.map.injective Fin.val_injective ((hφ j).trans ?_)⟩ <;>
      rw [show es[j] = _ from he]
    · rfl
    · exact Sym2.eq_swap
  have hv : v = m (C (φ j)) u := inj (φ j) _ he (hm _ _) (hC _ _).symm
  have hc : c.val = if C (φ j) = 2 then 1 else 0 := by rw [← hj]; dsimp only [f]; split <;> rfl
  rw [hv, hc]
  generalize C (φ j) = i
  fin_cases i <;> simp

-- SAT reduces to CHROMATIC INDEX for graphs of thickness at most `k`, for every `k ≥ 2`.
private theorem satDec_reduces {k : ℕ} (hk : 2 ≤ k) :
    PolyManyOneRed satDec (thicknessChromaticIndexDec k) := by
  refine ChromaticNumberLineGraphs.satDec_polyManyOneRed_of_cubic
    (g := fun i => ((i.1, i.2, 3) : EdgeColoringInstance)) (by fun_prop)
    (fun n es _ _ hw => ?_) (y := (0, [], 1)) (z := (0, [], 0)) ?_ ?_
  · rw [dec_encode]
    have hw' : EdgeColoring.WellFormed (n, es, 3) := hw.1
    exact ⟨fun h => (feasible_iff hw').mp h.2, fun h =>
      ⟨⟨hw', thickness_of_colorable hk hw h, Nat.zero_lt_succ 2⟩,
        (feasible_iff hw').mpr h⟩⟩
  · rw [dec_encode]
    exact ⟨⟨by simp [EdgeColoring.WellFormed], ⟨Fin.elim0, fun _ => .inl fun ⟨v⟩ => v.elim0⟩,
      Nat.zero_lt_one⟩, [], by simp⟩
  · rw [← Bool.not_eq_true, dec_encode]
    exact fun h => h.1.2.2.false

/-! ### Layers from a list of numbers -/

-- The edges of `E` whose number in the list `cs` is `c`.
private def layer (E : List (ℕ × ℕ)) (cs : List ℕ) (c : ℕ) : List (ℕ × ℕ) :=
  ((E.zip cs).filter fun p => decide (p.2 = c)).map fun p => p.1

-- If the numbers come from an assignment `f` of the edges to `k` classes, layer `c` is class `c`.
private theorem layer_ofFn {n k : ℕ} {E : List (ℕ × ℕ)} (f : Fin E.length → Fin k) (c : Fin k) :
    layer E (List.ofFn fun j => (f j).val) c = edgeClass (n, E, k) f c := by
  have h : E.zip (List.ofFn fun j => (f j).val) =
      (List.finRange E.length).map fun j => (E.get j, (f j).val) :=
    List.ext_getElem (by simp) (by simp)
  simp [layer, edgeClass, h, List.filter_map, Function.comp_def, Fin.ext_iff]

-- For a simple edge list, thickness at most `k` means that the edges can be given numbers below `k`
-- so that, for every `c < k`, the edges with the number `c` form a planar graph.
private theorem thickness_iff {n k K : ℕ} {E : List (ℕ × ℕ)}
    (hw : EdgeColoring.WellFormed (n, E, K)) :
    GraphThicknessFeasible (n, E, k) ↔ ∃ cs : List ℕ, cs.length = E.length ∧ (∀ c ∈ cs, c < k) ∧
      ∀ c < k, planarDec (bitEncode (n, layer E cs c)) = true := by
  have key (f : Fin E.length → Fin k) (c : Fin k) :
      planarDec (bitEncode (n, layer E (List.ofFn fun j => (f j).val) c)) = true ↔
        (edgeGraph n (edgeClass (n, E, k) f c)).IsPlanar := by
    simp only [planarDec, bitDecode_bitEncode, decide_eq_true_eq, layer_ofFn (n := n)]
    refine and_iff_right ⟨((List.nodup_finRange _).filter _).map
      (List.nodup_iff_injective_get.mp hw.1), fun e he => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    have h := hw.2 _ (E.get_mem j)
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨List.ofFn fun j => (f j).val, by simp, by simp [List.mem_ofFn],
      fun c hc => (key f ⟨c, hc⟩).mpr (hf _)⟩
  · rintro ⟨cs, hl, hc, h⟩
    let f (j : Fin E.length) : Fin k := ⟨cs[j.val], hc _ (List.getElem_mem _)⟩
    have hcs : cs = List.ofFn fun j => (f j).val := List.ext_getElem (by simp [hl]) (by simp [f])
    exact ⟨f, fun c => (key f c).mp (hcs ▸ h c c.2)⟩

/-! ### Membership in NP -/

-- The conjunction of `k + 1` languages in NP is in NP.
private theorem conj_mem_NP {L₀ : DecisionProblem} {L : ℕ → DecisionProblem} (h₀ : L₀ ∈ NP)
    (h : ∀ c, L c ∈ NP) (k : ℕ) : (fun x => L₀ x && (List.range k).all fun c => L c x) ∈ NP := by
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    simpa [List.range_succ, Bool.and_assoc] using Cslib.Complexity.and_mem_NP ih (h k)

-- A polynomial-time map takes every encoded pair of an instance and a list of numbers to the
-- encoding of its vertex count and the edges in its layer `c`.
private theorem exists_layer_map (c : ℕ) : ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ q : EdgeColoringInstance × List ℕ,
      F (bitEncode q) = bitEncode (q.1.1, layer q.1.2.1 q.2 c) := by
  have hq : PolyRaw fun q : EdgeColoringInstance × List ℕ => (q.1.2.1, q.2) := by fun_prop
  have hz : PolyRaw fun q : EdgeColoringInstance × List ℕ => q.1.2.1.zip q.2 := hq.comp .zip
  have h : PolyRaw fun q : EdgeColoringInstance × List ℕ => (q.1.1, layer q.1.2.1 q.2 c) := by
    unfold layer
    fun_prop
  exact h

-- The part of the certificate check that reads no formula: `K` is positive, and there is one number
-- for every edge, all of them below `k`.
private def numbered (k : ℕ) (i : EdgeColoringInstance) (cs : List ℕ) : Bool :=
  decide (0 < i.2.2) && decide (cs.length = i.2.1.length) && cs.all fun c => decide (c < k)

private theorem polyRaw_numbered (k : ℕ) :
    PolyRaw fun q : EdgeColoringInstance × List ℕ × List Bool => numbered k q.1 q.2.1 := by
  unfold numbered
  fun_prop

-- CHROMATIC INDEX for graphs of thickness at most `k` is in NP, for every `k`.
private theorem mem_NP (k : ℕ) : thicknessChromaticIndexDec k ∈ NP := by
  choose F hF hFe using exists_layer_map
  -- One formula, computed from an instance and the numbers of its edges, says that the instance is
  -- a yes-instance of EDGE COLORING and that its layers below `k` are planar.
  obtain ⟨G, hG, hGe⟩ := cook_levin_SAT_np_complete.2 _
    (conj_mem_NP (comp_mem_NP EdgeColoring.edgeColoring_mem_NP polyFirstFrame)
      (fun c => comp_mem_NP PlanarKernelDegreeBounded.planar_mem_np (hF c)) k)
  have spec (i : EdgeColoringInstance) (cs : List ℕ) :
      satDec (G (bitEncode (i, cs))) = true ↔
        (EdgeColoring.WellFormed i ∧ EdgeColoringFeasible i) ∧
          ∀ c < k, planarDec (bitEncode (i.1, layer i.2.1 cs c)) = true := by
    have h₀ : firstFrame (bitEncode (i, cs)) = bitEncode i := by
      rw [PolyRaw.encode_pair, firstFrame_delimit]
    rw [← hGe]
    simp only [Function.comp_apply, h₀, hFe, edgeColoringDec, bitDecode_bitEncode,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  have hV : PolyRaw fun q : EdgeColoringInstance × List ℕ × List Bool =>
      numbered k q.1 q.2.1 && (satVerifier (G (bitEncode (q.1, q.2.1)), q.2.2)).ret := by
    have h₁ : PolyRaw G := .of_bits hG
    have h₂ : PolyRaw fun q : EdgeColoringInstance × List ℕ => bitEncode q :=
      ⟨bitEncode, Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
    have h₃ : PolyRaw fun q : EdgeColoringInstance × List ℕ × List Bool =>
      (G (bitEncode (q.1, q.2.1)), q.2.2) := by fun_prop
    exact .and_comp (polyRaw_numbered k)
      (h₃.comp (.of_bitsPair Cslib.Complexity.SatVerifier.Machine.isPolyTime_satVerifier))
  obtain ⟨p, hp⟩ := hG.length_bound
  let S : Polynomial ℕ := .X * .C (2 * (bitEncode k).length + 1)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat))
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list polyCanonical_bool))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_bool))
    (P := fun i => WellFormed k i ∧ EdgeColoringFeasible i) (fun x => ?_) hV ?_
    (2 * S + 1 + 3 * p.comp (2 * .X + 1 + S)) ?_
  · unfold thicknessChromaticIndexDec
    cases bitDecode (α := EdgeColoringInstance) x <;> simp
  · rintro i ⟨cs, w⟩ h
    simp only [numbered, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨hK, hl⟩, hc⟩, hw⟩ := h
    have h : satDec (G (bitEncode (i, cs))) = true := by
      rw [← Cslib.Complexity.language_satRel]
      exact Cslib.SearchProblemsWanted.SearchRel.language_eq_true_iff.mpr ⟨_, hw⟩
    obtain ⟨⟨hw, hf⟩, hp⟩ := (spec i cs).mp h
    exact ⟨⟨hw, (thickness_iff hw).mpr ⟨cs, hl, hc, hp⟩, hK⟩, hf⟩
  · rintro ⟨n, E, K⟩ ⟨⟨hw, ht, hK⟩, hf⟩
    obtain ⟨cs, hl, hc, hp'⟩ := (thickness_iff hw).mp ht
    obtain ⟨w, hwl, hw'⟩ := (satVerifier_verifies _).mp ((spec (n, E, K) cs).mpr ⟨⟨hw, hf⟩, hp'⟩)
    refine ⟨(cs, w), by simpa [numbered, hK, hl, hw'] using hc, ?_⟩
    generalize hN : (bitEncode (n, E, K)).length = N
    have hE : (bitEncode E).length ≤ N := hN ▸
      (PolyRaw.length_encode_fst_le (E, K)).trans (PolyRaw.length_encode_snd_le (n, E, K))
    have hS : (bitEncode cs).length ≤ S.eval N := by
      refine (PolyRaw.length_encode_list_le cs _ fun c h =>
        PolyRaw.length_encode_nat_mono (hc c h).le).trans ?_
      simp only [S, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, hl]
      exact Nat.mul_le_mul_right _ ((PolyRaw.length_le_encode_list E).trans hE)
    have h₁ := PolyRaw.length_encode_list_le w 1 fun b _ =>
      (congrArg List.length (PolyRaw.encode_bool b)).le
    have h₂ := hp (bitEncode ((n, E, K), cs))
    have h₃ := TM2Composition.eval_mono p
      (show (bitEncode ((n, E, K), cs)).length ≤ 2 * N + 1 + S.eval N by
        rw [PolyRaw.length_encode_prod]; dsimp only; omega)
    rw [PolyRaw.length_encode_prod]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat, Polynomial.eval_comp] at hwl ⊢
    omega

/-- **CHROMATIC INDEX for graphs of thickness at most `k` is NP-complete, for every fixed `k ≥ 2`.**
Source: Garey and Johnson (1979), [OPEN5]; Holyer (1981); Johnson (1985), Table 1. -/
public theorem thicknessChromaticIndex_npComplete (k : ℕ) (hk : 2 ≤ k) :
    thicknessChromaticIndexDec k ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L (thicknessChromaticIndexDec k) :=
  ⟨mem_NP k, fun L hL => (cook_levin_SAT_np_complete.2 L hL).trans (satDec_reduces hk)⟩

end MetaMathlibExt.Complexity.NPComplete.ThicknessChromaticIndex
