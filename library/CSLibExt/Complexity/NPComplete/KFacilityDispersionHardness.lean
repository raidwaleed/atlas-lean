/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KFacilityDispersionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# A polynomial-time many-one reduction from SAT to K-FACILITY DISPERSION

SAT has a polynomial-time many-one reduction to INDEPENDENT SET, which asks for an independent set
of exactly `k` vertices, so it suffices to give a polynomial-time many-one reduction from
INDEPENDENT SET to K-FACILITY DISPERSION. A bit string that encodes a graph with vertices `0, ...,
n - 1` and a number `k` goes to the complete graph on `0, ..., n + 1` in which two distinct
vertices have distance `1` if they are adjacent in the given graph and `2` otherwise, with `k + 2`
facilities and the bound `2`. The two new vertices have distance `2` to all others. Any other bit
string goes to `bad`, the empty matrix with no facility and the bound `0`, which is malformed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KFacilityDispersion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
  (edgesOfBits cliqueToDensest edge_increasing mem_edges)
open KCenter (KCenterInstance)

/-! ### The distances -/

/-- The distance `0`, `1` or `2` of `i` and `j`: `0` if they are equal, and else `1` if the list
`es` contains `(i, j)` or `(j, i)`. -/
private def dist (es : List (ℕ × ℕ)) (i j : ℕ) : ℕ :=
  if i = j then 0 else if (i, j) ∈ es ∨ (j, i) ∈ es then 1 else 2

private def matrix (es : List (ℕ × ℕ)) (N : ℕ) : List (List ℕ) :=
  (List.range N).map fun i => (List.range N).map (dist es i)

private theorem distance_matrix {es : List (ℕ × ℕ)} {N : ℕ} (a b : ℕ) {i j : ℕ} (hi : i < N)
    (hj : j < N) : MetricKCenter.distance (matrix es N, a, b) i j = dist es i j := by
  simp [MetricKCenter.distance, matrix, hi, hj]

private theorem wellFormed_matrix (es : List (ℕ × ℕ)) {N k : ℕ} (hk : 2 ≤ k) (hN : k ≤ N) :
    WellFormed (matrix es N, k, 2) := by
  have hl : (matrix es N).length = N := by simp [matrix]
  have hr : ∀ row ∈ matrix es N, row.length = N := by
    intro row h
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    simp
  refine ⟨⟨fun row h row' h' => (hr row h).trans (hr row' h').symm, fun row h => ?_, ?_, ?_, ?_,
    by simp only; omega, by simp only [hl]; omega, by simp⟩, hk⟩
  · simp only [hl]
    exact hr row h
  all_goals simp only [hl]
  · intro u hu v hv
    rw [distance_matrix _ _ hu hv]
    unfold dist
    split_ifs <;> simp_all
  · intro u hu v hv
    rw [distance_matrix _ _ hu hv, distance_matrix _ _ hv hu]
    unfold dist
    grind
  · intro u hu v hv w hw
    rw [distance_matrix _ _ hu hv, distance_matrix _ _ hu hw, distance_matrix _ _ hv hw]
    unfold dist
    grind

/-! ### Independent sets and facilities -/

/-- Some `k` elements of `Fin N` are pairwise related by `P` exactly when some `k` natural numbers
below `N` are. -/
private theorem exists_finset_fin (N k : ℕ) (P : ℕ → ℕ → Prop) :
    (∃ F : Finset (Fin N), F.card = k ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → P a b) ↔
      ∃ T : Finset ℕ, (∀ a ∈ T, a < N) ∧ T.card = k ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → P a b := by
  constructor
  · rintro ⟨F, hF, h⟩
    refine ⟨F.map Fin.valEmbedding, by simp, by simpa using hF, ?_⟩
    simp only [Finset.mem_map, Fin.valEmbedding_apply, forall_exists_index, and_imp]
    rintro _ a ha rfl _ b hb rfl hab
    exact h a ha b hb fun he => hab (congrArg _ he)
  · rintro ⟨T, hT, hc, h⟩
    refine ⟨T.attachFin hT, by rw [Finset.card_attachFin, hc], fun a ha b hb hab => ?_⟩
    exact h a (Finset.mem_attachFin _ |>.1 ha) b (Finset.mem_attachFin _ |>.1 hb)
      fun he => hab (Fin.ext he)

private theorem two_le_dist {es : List (ℕ × ℕ)} {a b : ℕ} (h : a ≠ b) :
    2 ≤ dist es a b ↔ ¬ ((a, b) ∈ es ∨ (b, a) ∈ es) := by
  unfold dist
  grind

/-- If the entries of `es` are pairs of numbers below `n`, then some `k` numbers below `n` have
pairwise distances at least `2` exactly when some `k + 2` numbers below `n + 2` have. -/
private theorem indep_iff {es : List (ℕ × ℕ)} {n k : ℕ} (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    (∃ S : Finset ℕ, (∀ a ∈ S, a < n) ∧ S.card = k ∧
        ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 ≤ dist es a b) ↔
      ∃ T : Finset ℕ, (∀ a ∈ T, a < n + 2) ∧ T.card = k + 2 ∧
        ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 2 ≤ dist es a b := by
  constructor
  · rintro ⟨S, hS, hc, h⟩
    have h₁ : n + 1 ∉ S := fun hm => by have := hS _ hm; omega
    have h₂ : n ∉ insert (n + 1) S := by
      rw [Finset.mem_insert]
      rintro (h | hm)
      · omega
      · exact absurd (hS _ hm) (lt_irrefl _)
    refine ⟨insert n (insert (n + 1) S), ?_, ?_, ?_⟩
    · simp only [Finset.mem_insert]
      rintro a (rfl | rfl | ha)
      · omega
      · omega
      · have := hS a ha
        omega
    · rw [Finset.card_insert_of_notMem h₂, Finset.card_insert_of_notMem h₁, hc]
    · intro a ha b hb hab
      rw [two_le_dist hab]
      intro he
      have hlt : a < n ∧ b < n := by
        rcases he with he | he
        · exact hes _ he
        · exact (hes _ he).symm
      have ha' : a ∈ S := by simp only [Finset.mem_insert] at ha; grind
      have hb' : b ∈ S := by simp only [Finset.mem_insert] at hb; grind
      exact (two_le_dist hab).1 (h a ha' b hb' hab) he
  · rintro ⟨T, hT, hc, h⟩
    have hle : k ≤ (T.filter (· < n)).card := by
      have hsub : T ⊆ T.filter (· < n) ∪ {n, n + 1} := fun a ha => by
        have := hT a ha
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        by_cases han : a < n
        · exact Or.inl ⟨ha, han⟩
        · right; omega
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ({n, n + 1} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hle
    exact ⟨S, fun a ha => (Finset.mem_filter.1 (hS ha)).2, hSc, fun a ha b hb =>
      h a (Finset.mem_filter.1 (hS ha)).1 b (Finset.mem_filter.1 (hS hb)).1⟩

/-- Two distinct vertices of the graph that the pair bits encode are not adjacent exactly when their
distance is at least `2`. -/
private theorem adj_iff {n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (a b : Fin n) (hab : a ≠ b) : ¬ (toGraph n bits).Adj a b ↔
      2 ≤ dist (edgesOfBits n bits) a b := by
  rw [two_le_dist (fun h => hab (Fin.ext h)), not_iff_not]
  have hadj : (toGraph n bits).Adj a b ↔ adjBits n bits a b = true := by
    simp [toGraph, hab]
  rw [hadj]
  rcases lt_or_gt_of_ne hab with h | h
  · rw [mem_edges hb h b.2, or_iff_left fun he => ?_]
    exact absurd (edge_increasing he).1 (not_lt.2 (Fin.le_def.1 h.le))
  · rw [adjBits, min_comm, max_comm, ← adjBits, or_iff_right fun he => ?_, mem_edges hb h a.2]
    exact absurd (edge_increasing he).1 (not_lt.2 (Fin.le_def.1 h.le))

private theorem feasible_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    (∃ s : Finset (Fin n), (toGraph n bits).IsNIndepSet k s) ↔
      KFacilityDispersionFeasible (matrix (edgesOfBits n bits) (n + 2), k + 2, 2) := by
  have h₁ : (∃ s : Finset (Fin n), (toGraph n bits).IsNIndepSet k s) ↔
      ∃ F : Finset (Fin n), F.card = k ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
        2 ≤ dist (edgesOfBits n bits) a b := by
    refine exists_congr fun s => ?_
    rw [SimpleGraph.isNIndepSet_iff, and_comm]
    refine and_congr_right fun _ => ⟨fun h a ha b hb' hab => ?_, fun h a ha b hb' hab => ?_⟩
    · exact (adj_iff hb a b hab).1 (h ha hb' hab)
    · exact (adj_iff hb a b hab).2 (h a ha b hb' hab)
  have hl : (matrix (edgesOfBits n bits) (n + 2)).length = n + 2 := by simp [matrix]
  rw [h₁, exists_finset_fin n k (fun a b => 2 ≤ dist (edgesOfBits n bits) a b),
    indep_iff fun e he => ⟨(edge_increasing he).1.trans (edge_increasing he).2,
      (edge_increasing he).2⟩]
  unfold KFacilityDispersionFeasible
  rw [exists_finset_fin _ _ (fun a b => 2 ≤
    MetricKCenter.distance (matrix (edgesOfBits n bits) (n + 2), k + 2, 2) a b)]
  simp only [hl]
  refine exists_congr fun T => and_congr_right fun hT => and_congr_right fun _ =>
    forall₂_congr fun a ha => forall₂_congr fun b hb' => ?_
  rw [distance_matrix _ _ (hT a ha) (hT b hb')]

/-! ### Polynomial time -/

/-- The type of parsed graph instances: the number of vertices, the edges, the size of the
independent set, and a number that is not used. -/
private abbrev Parsed := ℕ × List (ℕ × ℕ) × ℕ × ℕ

/-- The instance made from the input `x` and its parse. The number of vertices of a parse of `x` is
at most the length of `x`; the minimum makes this bound visible. -/
private def build (p : List Bool × Parsed) : KCenterInstance :=
  (matrix p.2.2.1 (min p.2.1 p.1.length + 2), p.2.2.2.1 + 2, 2)

private def bad : KCenterInstance := ([], 0, 0)

private theorem polyDist {α : Type} [BitstringEncoding α] {es : α → List (ℕ × ℕ)} {i j : α → ℕ}
    (hes : PolyRaw es) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw fun a => dist (es a) (i a) (j a) := by
  have he : PolyRaw fun q : α × (ℕ × ℕ) => q.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have he' : PolyRaw fun q : α × (ℕ × ℕ) => q.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have eq {β : Type} [BitstringEncoding β] {f g : β → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun b => decide (f b = g b) := (hf.pair hg).comp PolyRaw.natEq
  have hi' : PolyRaw fun q : α × (ℕ × ℕ) => i q.1 := PolyRaw.fst.comp hi
  have hj' : PolyRaw fun q : α × (ℕ × ℕ) => j q.1 := PolyRaw.fst.comp hj
  -- One mark for each entry of the list that joins the two vertices.
  have marks := hes.listFlatMap (f := fun a e =>
      if (decide (e.1 = i a) && decide (e.2 = j a)) || (decide (e.1 = j a) && decide (e.2 = i a))
      then [true] else [])
    ((PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· && ·) (eq he hi') (eq he' hj'))
      (PolyRaw.boolOp (· && ·) (eq he hj') (eq he' hi'))).ite (PolyRaw.const [true]) PolyRaw.nil)
  refine ((eq hi hj).ite (PolyRaw.const 0) ((eq (marks.comp PolyRaw.length)
    (PolyRaw.const 0)).ite (PolyRaw.const 2) (PolyRaw.const 1))).congr fun a => ?_
  have hm : (((es a).flatMap fun e =>
      if (decide (e.1 = i a) && decide (e.2 = j a)) || (decide (e.1 = j a) && decide (e.2 = i a))
      then [true] else []).length = 0) ↔ ¬ ((i a, j a) ∈ es a ∨ (j a, i a) ∈ es a) := by
    rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
    constructor
    · rintro h (hm | hm)
      · simpa using h _ hm
      · simpa using h _ hm
    · intro h e hm
      rw [ite_eq_right_iff]
      intro hc
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact absurd (Or.inl (by rwa [← h₁, ← h₂])) h
      · exact absurd (Or.inr (by rwa [← h₁, ← h₂])) h
  simp only [decide_eq_true_eq, hm, dist, ite_not]

private theorem polyBuild : PolyRaw build := by
  have hn : PolyRaw fun p : List Bool × Parsed => min p.2.1 p.1.length + 2 := by
    have hv : PolyRaw fun p : List Bool × Parsed => p.2.1 := PolyRaw.snd.comp PolyRaw.fst
    have hl : PolyRaw fun p : List Bool × Parsed => p.1.length := PolyRaw.fst.comp PolyRaw.length
    refine ((((hv.pair hl).comp PolyRaw.natLt).ite hv hl).comp PolyRaw.succ |>.comp
      PolyRaw.succ).congr fun p => ?_
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  have hes : PolyRaw fun p : List Bool × Parsed => p.2.2.1 :=
    (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have hk : PolyRaw fun p : List Bool × Parsed => p.2.2.2.1 :=
    ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have hrange : PolyRaw fun p : List Bool × Parsed => List.range (min p.2.1 p.1.length + 2) := by
    refine PolyRaw.range hn (Polynomial.X + 2) fun p => ?_
    have h₁ := PolyRaw.length_le_encode_list p.1
    have h₂ : (bitEncode p).length = (delimit (bitEncode p.1)).length + (bitEncode p.2).length := by
      rw [PolyRaw.encode_prod, List.length_append]
    have h₃ : (bitEncode p.1).length ≤ (delimit (bitEncode p.1)).length := by
      rw [length_delimit]; omega
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  refine PolyRaw.pair ?_ ((hk.comp PolyRaw.succ |>.comp PolyRaw.succ).pair (PolyRaw.const 2))
  refine hrange.listMap (f := fun p i => (List.range (min p.2.1 p.1.length + 2)).map
    (dist p.2.2.1 i)) ?_
  refine PolyRaw.listMap (h := fun q : (List Bool × Parsed) × ℕ =>
    List.range (min q.1.2.1 q.1.1.length + 2)) (f := fun q j => dist q.1.2.2.1 q.2 j)
    (PolyRaw.fst.comp hrange) ?_
  exact polyDist ((PolyRaw.fst.comp PolyRaw.fst).comp hes) (PolyRaw.fst.comp PolyRaw.snd)
    PolyRaw.snd

/-! ### The reduction -/

/-- The parse of the input as a graph instance, if there is one. -/
private def parse (x : List Bool) : Option Parsed := bitDecode (cliqueToDensest x)

private theorem parse_eq_none {x : List Bool} (h : cliqueToDensest x = []) : parse x = none := by
  rw [parse, h]
  rfl

private def reduce (x : List Bool) : KCenterInstance :=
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

private theorem bad_rejected : ¬ WellFormed bad := fun h => absurd h.2 (by simp [bad])

private theorem kFacilityDispersionDec_encode (i : KCenterInstance) :
    kFacilityDispersionDec (bitEncode i) = true ↔
      WellFormed i ∧ KFacilityDispersionFeasible i := by
  simp [kFacilityDispersionDec, bitDecode_bitEncode]

private theorem reduce_correct (x : List Bool) :
    indSetDec x = kFacilityDispersionDec (bitEncode (reduce x)) := by
  rw [Bool.eq_iff_iff, kFacilityDispersionDec_encode]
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
    have hp : reduce (encodeKG k n bits) =
        (matrix (edgesOfBits n bits) (n + 2), k + 2, 2) := by
      simp [reduce, parse, cliqueToDensest, hb, build, min_eq_left hle]
    rw [hp, and_iff_right hb, feasible_iff hb]
    refine (and_iff_right_of_imp fun h => ?_).symm
    refine wellFormed_matrix _ (by omega) ?_
    obtain ⟨F, hF, -⟩ := h
    have := F.card_le_univ
    rw [hF] at this
    simpa [matrix] using this

/-- **SAT reduces to K-FACILITY DISPERSION.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MAXIMUM K-FACILITY DISPERSION; Ravi,
Rosenkrantz, and Tayi (1994). -/
public theorem satDec_polyManyOneRed_kFacilityDispersion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kFacilityDispersionDec :=
  (indSetDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨_, polyReduce.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
      reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.KFacilityDispersion
