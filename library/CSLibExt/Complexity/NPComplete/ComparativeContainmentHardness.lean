/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ComparativeContainmentDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# A polynomial-time many-one reduction from SAT to COMPARATIVE CONTAINMENT

SAT has a polynomial-time many-one reduction to INDEPENDENT SET, which asks for an independent set
of exactly `k` vertices, so it suffices to give a polynomial-time many-one reduction from
INDEPENDENT SET to COMPARATIVE CONTAINMENT. For a bit string that encodes a graph with the vertex
set `V = {0, ..., n - 1}` and `m` edges and a number `k`, the new instance has the universe `V`.
The first collection has the set `V` with weight `n + 1` and, for each edge `uv`, the sets `V -
{u}` and `V - {v}` with weight `n + 1`. The second collection has the set `V` with weight `k + 1 +
(n + 1) m`, for each vertex `u` the set `V - {u}` with weight `1`, and for each edge `uv` the set
`V - {u, v}` with weight `n + 1`. For a set `Y` of vertices with `e(Y)` edges inside, the weight of
the members of the first collection that contain `Y` minus the same weight for the second
collection is `|Y| - k - (n + 1) e(Y)`. Since `|Y| ≤ n`, this is nonnegative exactly when `Y` is an
independent set of at least `k` vertices. Any other bit string goes to `bad`, the instance with
universe size `0` and the one set `{0}` in the first collection, which is malformed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ComparativeContainment

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
  (edgesOfBits cliqueToDensest edge_increasing mem_edges)

/-! ### The instance -/

/-- Remove the two specified indices from the range, ignoring repetitions or absent indices. -/
private def without (n u v : ℕ) : List ℕ :=
  (List.range n).flatMap fun x => if x = u ∨ x = v then [] else [x]

private def instanceOf (es : List (ℕ × ℕ)) (n k : ℕ) : ComparativeContainmentInstance :=
  (n, (List.range n, n + 1) ::
      (es.map (fun e => (without n e.1 e.1, n + 1)) ++ es.map fun e => (without n e.2 e.2, n + 1)),
    (List.range n, k + 1 + (n + 1) * es.length) ::
      ((List.range n).map (fun u => (without n u u, 1)) ++
        es.map fun e => (without n e.1 e.2, n + 1)))

private theorem without_eq (n u v : ℕ) :
    without n u v = (List.range n).filter fun x => !decide (x = u ∨ x = v) := by
  unfold without
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    by_cases h : a = u ∨ a = v <;> simp [h]

private theorem mem_without {n u v x : ℕ} : x ∈ without n u v ↔ x < n ∧ x ≠ u ∧ x ≠ v := by
  simp [without_eq]

private theorem wellFormed_instanceOf (es : List (ℕ × ℕ)) (n k : ℕ) :
    WellFormed (instanceOf es n k) := by
  have h₁ (u v w : ℕ) (hw : 0 < w) : WeightedSubsetWellFormed n (without n u v, w) :=
    ⟨by rw [without_eq]; exact List.nodup_range.filter _, fun x hx => (mem_without.1 hx).1, hw⟩
  have h₂ (w : ℕ) (hw : 0 < w) : WeightedSubsetWellFormed n (List.range n, w) :=
    ⟨List.nodup_range, fun x hx => List.mem_range.1 hx, hw⟩
  constructor
  · intro T hT
    simp only [instanceOf, List.mem_cons, List.mem_append, List.mem_map] at hT
    rcases hT with rfl | ⟨e, -, rfl⟩ | ⟨e, -, rfl⟩
    · exact h₂ _ (by omega)
    · exact h₁ _ _ _ (by omega)
    · exact h₁ _ _ _ (by omega)
  · intro T hT
    simp only [instanceOf, List.mem_cons, List.mem_append, List.mem_map] at hT
    rcases hT with rfl | ⟨u, -, rfl⟩ | ⟨e, -, rfl⟩
    · exact h₂ _ (by omega)
    · exact h₁ _ _ _ one_pos
    · exact h₁ _ _ _ (by omega)

/-! ### The weights -/

/-- All elements of `Y` lie in the list `without n u v` exactly when `Y` contains neither `u` nor
`v`. -/
private theorem subset_without {n u v : ℕ} (Y : Finset (Fin n)) :
    (∀ y ∈ Y, (y : ℕ) ∈ without n u v) ↔
      u ∉ Y.map Fin.valEmbedding ∧ v ∉ Y.map Fin.valEmbedding := by
  simp only [mem_without, Finset.mem_map, Fin.valEmbedding_apply, not_exists, not_and]
  constructor
  · intro h
    exact ⟨fun y hy he => (h y hy).2.1 he, fun y hy he => (h y hy).2.2 he⟩
  · intro h y hy
    exact ⟨y.2, h.1 y hy, h.2 y hy⟩

/-- The number of the edges in a list with both ends in `T`. -/
private def inside (es : List (ℕ × ℕ)) (T : Finset ℕ) : ℕ :=
  (es.map fun e => if e.1 ∈ T ∧ e.2 ∈ T then 1 else 0).sum

/-- For each edge `(u, v)`, the number of its two entries outside `T` is `1`, plus `1` if both are
outside, minus `1` if both are inside. This is the sum of these equations over a list of edges. -/
private theorem sum_outside (es : List (ℕ × ℕ)) (T : Finset ℕ) :
    (es.map fun e => if e.1 ∉ T then 1 else 0).sum +
        (es.map fun e => if e.2 ∉ T then 1 else 0).sum + inside es T =
      es.length + (es.map fun e => if e.1 ∉ T ∧ e.2 ∉ T then 1 else 0).sum := by
  unfold inside
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    by_cases h₁ : e.1 ∈ T <;> by_cases h₂ : e.2 ∈ T <;> simp only [h₁, h₂, not_true, not_false_iff,
      and_true, and_false, ite_true, ite_false] <;> omega

private theorem sum_vertices {n : ℕ} {T : Finset ℕ} (hT : ∀ a ∈ T, a < n) :
    ((List.range n).map fun u => if u ∉ T then 1 else 0).sum + T.card = n := by
  have h : ((List.range n).map fun u => if u ∉ T then 1 else 0).sum =
      ∑ u ∈ Finset.range n, if u ∉ T then 1 else 0 := rfl
  have hs : T ⊆ Finset.range n := fun a ha => Finset.mem_range.2 (hT a ha)
  rw [h, ← Finset.card_filter, ← Finset.sdiff_eq_filter, Finset.card_sdiff_add_card_eq_card hs,
    Finset.card_range]

private theorem sum_mul_ite {α : Type} (l : List α) (c : ℕ) (P : α → Prop) [DecidablePred P] :
    (l.map fun a => if P a then c else 0).sum = c * (l.map fun a => if P a then 1 else 0).sum := by
  rw [← List.sum_map_mul_left]
  simp

/-- In the instance made from the edges `es`, the number `n` of vertices and `k`, the weight of the
sets of the second collection that contain `Y` is at most the one of the first collection exactly
when no edge has both ends in `Y` and `Y` has at least `k` elements. -/
private theorem containingWeight_le_iff {es : List (ℕ × ℕ)} {n k : ℕ} (Y : Finset (Fin n)) :
    containingWeight (instanceOf es n k).2.2 Y ≤ containingWeight (instanceOf es n k).2.1 Y ↔
      inside es (Y.map Fin.valEmbedding) = 0 ∧ k ≤ Y.card := by
  have hr : ∀ y ∈ Y, (y : ℕ) ∈ List.range n := fun y _ => List.mem_range.2 y.2
  have hT : ∀ a ∈ Y.map Fin.valEmbedding, a < n := by simp
  have hc : (Y.map Fin.valEmbedding).card = Y.card := Finset.card_map _
  have hle : Y.card ≤ n := by simpa using Y.card_le_univ
  set T := Y.map Fin.valEmbedding with hTd
  have h₁ := sum_outside es T
  have h₂ := sum_vertices hT
  simp only [containingWeight, instanceOf, List.map_cons, List.map_append, List.map_map,
    Function.comp_def, List.sum_cons, List.sum_append, ite_eq_left hr, subset_without, and_self,
    ← hTd]
  rw [sum_mul_ite es (n + 1) fun e => e.1 ∉ T, sum_mul_ite es (n + 1) fun e => e.2 ∉ T,
    sum_mul_ite es (n + 1) fun e => e.1 ∉ T ∧ e.2 ∉ T]
  rw [hc] at h₂
  have h₃ := congrArg ((n + 1) * ·) h₁
  simp only [mul_add] at h₃
  constructor
  · intro h
    have h₄ : (n + 1) * inside es T ≤ n := by omega
    have h₀ : inside es T = 0 := by
      by_contra hne
      have := Nat.le_mul_of_pos_right (n + 1) (Nat.pos_of_ne_zero hne)
      omega
    rw [h₀] at h₃
    exact ⟨h₀, by omega⟩
  · rintro ⟨h₀, hk⟩
    rw [h₀] at h₃
    omega

private theorem inside_eq_zero {es : List (ℕ × ℕ)} {T : Finset ℕ} :
    inside es T = 0 ↔ ∀ e ∈ es, ¬ (e.1 ∈ T ∧ e.2 ∈ T) := by
  unfold inside
  rw [List.sum_eq_zero_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun e _ => ?_
  split_ifs with h <;> simp [h]

private theorem feasible_iff {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) :
    (∃ s : Finset (Fin n), (toGraph n bits).IsNIndepSet k s) ↔
      ComparativeContainmentFeasible (instanceOf (edgesOfBits n bits) n k) := by
  have hind (Y : Finset (Fin n)) : (toGraph n bits).IsIndepSet (Y : Set (Fin n)) ↔
      inside (edgesOfBits n bits) (Y.map Fin.valEmbedding) = 0 := by
    rw [inside_eq_zero]
    constructor
    · rintro h ⟨u, v⟩ he ⟨hu, hv⟩
      have hlt := edge_increasing he
      simp only [Finset.mem_map, Fin.valEmbedding_apply] at hu hv hlt
      obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨b, hb', rfl⟩ := hv
      have hab : a ≠ b := fun he => hlt.1.ne (congrArg _ he)
      exact h ha hb' hab ⟨hab, (mem_edges hb hlt.1 hlt.2).1 he⟩
    · intro h a ha b hb' hab hadj
      have hin {x : Fin n} (hx : x ∈ Y) : (x : ℕ) ∈ Y.map Fin.valEmbedding :=
        Finset.mem_map_of_mem Fin.valEmbedding hx
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact h _ ((mem_edges hb hlt b.2).2 hadj.2) ⟨hin ha, hin hb'⟩
      · exact h _ ((mem_edges hb hlt a.2).2 hadj.symm.2) ⟨hin hb', hin ha⟩
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨h, hc⟩ := (SimpleGraph.isNIndepSet_iff ..).1 hs
    exact ⟨s, (containingWeight_le_iff s).2 ⟨(hind s).1 h, hc.ge⟩⟩
  · rintro ⟨Y, hY⟩
    obtain ⟨h₀, hk⟩ := (containingWeight_le_iff Y).1 hY
    obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq hk
    exact ⟨s, (SimpleGraph.isNIndepSet_iff ..).2
      ⟨((hind Y).2 h₀).mono (Finset.coe_subset.2 hs), hc⟩⟩

/-! ### Polynomial time -/

/-- The type of parsed graph instances: the number of vertices, the edges, the size of the
independent set, and a number that is not used. -/
private abbrev Parsed := ℕ × List (ℕ × ℕ) × ℕ × ℕ

/-- The instance made from the input `x` and its parse. The number of vertices of a parse of `x` is
at most the length of `x`; the minimum makes this bound visible. -/
private def build (p : List Bool × Parsed) : ComparativeContainmentInstance :=
  instanceOf p.2.2.1 (min p.2.1 p.1.length) p.2.2.2.1

private def bad : ComparativeContainmentInstance := (0, [([0], 1)], [])

private theorem polyBuild : PolyRaw build := by
  have hn : PolyRaw fun p : List Bool × Parsed => min p.2.1 p.1.length := by
    have hv : PolyRaw fun p : List Bool × Parsed => p.2.1 := PolyRaw.snd.comp PolyRaw.fst
    have hl : PolyRaw fun p : List Bool × Parsed => p.1.length := PolyRaw.fst.comp PolyRaw.length
    refine (((hv.pair hl).comp PolyRaw.natLt).ite hv hl).congr fun p => ?_
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  have hes : PolyRaw fun p : List Bool × Parsed => p.2.2.1 :=
    (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have hk : PolyRaw fun p : List Bool × Parsed => p.2.2.2.1 :=
    ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have hrange : PolyRaw fun p : List Bool × Parsed => List.range (min p.2.1 p.1.length) := by
    refine PolyRaw.range hn Polynomial.X fun p => ?_
    have h₁ := PolyRaw.length_le_encode_list p.1
    have h₂ : (bitEncode p).length = (delimit (bitEncode p.1)).length + (bitEncode p.2).length := by
      rw [PolyRaw.encode_prod, List.length_append]
    have h₃ : (bitEncode p.1).length ≤ (delimit (bitEncode p.1)).length := by
      rw [length_delimit]; omega
    simp only [Polynomial.eval_X]
    omega
  -- The set of all vertices but two, for two vertices that depend on a further argument.
  have hwo {β : Type} [BitstringEncoding β] {u v : β → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
      PolyRaw fun q : (List Bool × Parsed) × β =>
        without (min q.1.2.1 q.1.1.length) (u q.2) (v q.2) := by
    refine (PolyRaw.fst.comp hrange).listFlatMap
      (f := fun (q : (List Bool × Parsed) × β) x => if x = u q.2 ∨ x = v q.2 then [] else [x]) ?_
    have h₁ : PolyRaw fun r : ((List Bool × Parsed) × β) × ℕ => u r.1.2 :=
      (PolyRaw.fst.comp PolyRaw.snd).comp hu
    have h₂ : PolyRaw fun r : ((List Bool × Parsed) × β) × ℕ => v r.1.2 :=
      (PolyRaw.fst.comp PolyRaw.snd).comp hv
    refine ((PolyRaw.boolOp (· || ·) ((PolyRaw.snd.pair h₁).comp PolyRaw.natEq)
      ((PolyRaw.snd.pair h₂).comp PolyRaw.natEq)).ite PolyRaw.nil
      (PolyRaw.singleton PolyRaw.snd)).congr fun r => ?_
    simp only [Bool.or_eq_true, decide_eq_true_eq]
  have hn₁ : PolyRaw fun p : List Bool × Parsed => min p.2.1 p.1.length + 1 := hn.comp PolyRaw.succ
  have hw {β : Type} [BitstringEncoding β] :
      PolyRaw fun q : (List Bool × Parsed) × β => min q.1.2.1 q.1.1.length + 1 :=
    PolyRaw.fst.comp hn₁
  refine hn.pair (PolyRaw.pair ?_ ?_)
  · refine (hrange.pair hn₁).cons (PolyRaw.append ?_ ?_)
    · exact hes.listMap (f := fun (p : List Bool × Parsed) (e : ℕ × ℕ) =>
        (without (min p.2.1 p.1.length) e.1 e.1, min p.2.1 p.1.length + 1))
        ((hwo PolyRaw.fst PolyRaw.fst).pair hw)
    · exact hes.listMap (f := fun (p : List Bool × Parsed) (e : ℕ × ℕ) =>
        (without (min p.2.1 p.1.length) e.2 e.2, min p.2.1 p.1.length + 1))
        ((hwo PolyRaw.snd PolyRaw.snd).pair hw)
  · refine (hrange.pair (PolyRaw.natAdd (hk.comp PolyRaw.succ)
      (PolyRaw.natMul hn₁ (hes.comp PolyRaw.length)))).cons (PolyRaw.append ?_ ?_)
    · exact hrange.listMap (f := fun (p : List Bool × Parsed) (u : ℕ) =>
        (without (min p.2.1 p.1.length) u u, 1))
        ((hwo PolyRaw.id PolyRaw.id).pair (PolyRaw.const 1))
    · exact hes.listMap (f := fun (p : List Bool × Parsed) (e : ℕ × ℕ) =>
        (without (min p.2.1 p.1.length) e.1 e.2, min p.2.1 p.1.length + 1))
        ((hwo PolyRaw.fst PolyRaw.snd).pair hw)

/-! ### The reduction -/

/-- The parse of the input as a graph instance, if there is one. -/
private def parse (x : List Bool) : Option Parsed := bitDecode (cliqueToDensest x)

private theorem parse_eq_none {x : List Bool} (h : cliqueToDensest x = []) : parse x = none := by
  rw [parse, h]
  rfl

private def reduce (x : List Bool) : ComparativeContainmentInstance :=
  (parse x).elim bad fun p => build (x, p)

private theorem polyReduce : IsPolyTime reduce := by
  have hpair : PolyCanonical (ℕ × ℕ) := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hpairD : FrameLoop.PolyDecodable (ℕ × ℕ) :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hpair)
    hpair)
  have hd := FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
    (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list hpairD) hpairD)
  have hparse : IsPolyTime fun x => (parse x).elim ([] : List Parsed) fun p => [p] :=
    (Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest).comp
      (PolyRaw.decodeElim hc hd (PolyRaw.singleton PolyRaw.id) [])
  -- The list of the results: one for a parse, none without a parse.
  have hlist : PolyRaw fun x : List Bool =>
      ((parse x).elim ([] : List Parsed) fun p => [p]).map fun p => build (x, p) :=
    (PolyRaw.of_bits hparse).listMap (f := fun x p => build (x, p)) polyBuild
  refine PolyRaw.iff_isPolyTime.1 (((hlist.pair (PolyRaw.const 0)).comp
    (PolyRaw.getD bad)).congr fun x => ?_)
  unfold reduce
  cases parse x <;> rfl

private theorem bad_rejected : ¬ WellFormed bad := fun h => by
  simp [bad, WellFormed, WeightedSubsetWellFormed] at h

private theorem comparativeContainmentDec_encode (i : ComparativeContainmentInstance) :
    comparativeContainmentDec (bitEncode i) = true ↔
      WellFormed i ∧ ComparativeContainmentFeasible i := by
  simp [comparativeContainmentDec, bitDecode_bitEncode]

private theorem reduce_correct (x : List Bool) :
    indSetDec x = comparativeContainmentDec (bitEncode (reduce x)) := by
  rw [Bool.eq_iff_iff, comparativeContainmentDec_encode]
  cases hx : decodeKG x with
  | none =>
    have hp : reduce x = bad := by
      rw [reduce, parse_eq_none (by simp [cliqueToDensest, hx]), Option.elim_none]
    rw [hp, indSetDec, kgDec_of_decodeKG_eq_none hx]
    simp [bad_rejected]
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    obtain rfl := decodeKG_eq_some_iff.mp hx
    rw [indSetDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    swap
    · have hp : reduce (encodeKG k n bits) = bad := by
        rw [reduce, parse_eq_none (by simp [cliqueToDensest, hb]), Option.elim_none]
      rw [hp]
      simp [bad_rejected, hb]
    have hle : n ≤ (encodeKG k n bits).length := by simp [encodeKG]; omega
    have hp : reduce (encodeKG k n bits) = instanceOf (edgesOfBits n bits) n k := by
      have hpar : parse (encodeKG k n bits) = some (n, edgesOfBits n bits, k, k.choose 2) := by
        simp [parse, cliqueToDensest, hb]
      rw [reduce, hpar, Option.elim_some, build]
      simp only [min_eq_left hle]
    rw [hp, and_iff_right hb, feasible_iff hb, and_iff_right (wellFormed_instanceOf _ _ _)]

/-- **SAT reduces to COMPARATIVE CONTAINMENT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SP10]; Plaisted (1976). -/
public theorem satDec_polyManyOneRed_comparativeContainment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec comparativeContainmentDec :=
  (indSetDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨_, polyReduce.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
      reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.ComparativeContainment
