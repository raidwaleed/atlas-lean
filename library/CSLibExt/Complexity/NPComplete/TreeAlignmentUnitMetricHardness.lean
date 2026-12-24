/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreeAlignmentUnitMetricDefs
public import CSLibExt.Complexity.NPComplete.LongestCommonSubsequence
import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Sublist
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.GetD

/-!
# SAT reduces to tree alignment with unit edit costs

Elias (2006) proves TREE ALIGNMENT for a given phylogeny NP-hard for every metric over binary or
larger alphabets, in particular for the unit metric. Membership in NP: in an optimal labelling,
a column of the induced multiple alignment in which every leaf has a gap can be deleted without
raising the cost, so some optimal labelling has internal labels no longer than the total length
of the leaf labels.

The tree has vertices `0, ..., n - 1` with `n = p.length + 1`, root `0`, and is
given by a parent list `p`: vertex `v + 1` is a child of vertex `p[v] ≤ v`. Every rooted tree
has such a list (number its vertices in breadth-first order from the root), and every such list
is a rooted tree.

Use the reduction to longest common subsequence of binary strings. For each row, attach a
cherry with one empty leaf and one leaf labelled by the row to the next vertex on a path.
The last vertex is a leaf labelled by the concatenation of all the rows. For nonempty input,
a common sublist saves its length on the last edge. Following the path back from the last leaf
recovers a common sublist at least as long as the saving, even for varying internal labels.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TreeAlignmentUnitMetric

open Cslib.Algorithms.Lean
open LongestCommonSubsequence

private abbrev Word := List ℕ

private def Binary (x : Word) := ∀ a ∈ x, a < 2

-- The block at 4j has children 4j+1 (the cherry) and 4j+4 (the next block or final leaf).
private def parents (j : ℕ) (xs : List Word) : List ℕ :=
  (xs.zipIdx j).flatMap fun p => [4 * p.2, 4 * p.2 + 1, 4 * p.2 + 1, 4 * p.2]

private def leaves (j : ℕ) (xs : List Word) (a : Word) : List (ℕ × Word) :=
  (xs.zipIdx j).flatMap (fun p => [(4 * p.2 + 2, []), (4 * p.2 + 3, p.1)]) ++
    [(4 * (j + xs.length), a)]

private theorem parents_cons (j : ℕ) (x : Word) (xs : List Word) :
    parents j (x :: xs) = 4 * j :: (4 * j + 1) :: (4 * j + 1) :: 4 * j :: parents (j + 1) xs := by
  simp [parents, List.zipIdx_cons]

private theorem leaves_cons (j : ℕ) (x : Word) (xs : List Word) (a : Word) :
    leaves j (x :: xs) a = (4 * j + 2, []) :: (4 * j + 3, x) :: leaves (j + 1) xs a := by
  simp [leaves, List.zipIdx_cons, Nat.add_comm, Nat.add_left_comm]

private theorem parent_le (j : ℕ) (xs : List Word) (i : ℕ) :
    (parents j xs).getD i 0 ≤ 4 * j + i := by
  induction xs generalizing j i with
  | nil => simp [parents]
  | cons x xs ih =>
    rw [parents_cons]
    match i with
    | 0 | 1 | 2 | 3 => simp [List.getD]
    | i + 4 =>
      simp only [List.getD_cons_succ]
      have := ih (j + 1) i
      omega

private theorem leaf_bounds (j : ℕ) (xs : List Word) (a : Word) (ha : Binary a)
    (hx : ∀ x ∈ xs, Binary x) : ∀ q ∈ leaves j xs a,
      4 * j ≤ q.1 ∧ q.1 ≤ 4 * j + (parents j xs).length ∧ Binary q.2 := by
  induction xs generalizing j with
  | nil => simp [leaves, parents, ha]
  | cons x xs ih =>
    rw [parents_cons, leaves_cons]
    simp only [List.length_cons, List.forall_mem_cons] at hx ⊢
    refine ⟨⟨by omega, by omega, by simp [Binary]⟩, ⟨by omega, by omega, hx.1⟩, ?_⟩
    intro q hq
    obtain ⟨h₁, h₂, h₃⟩ := ih (j + 1) hx.2 q hq
    exact ⟨by omega, by omega, h₃⟩

private theorem children_leaves (j : ℕ) (xs : List Word) (a : Word) (v : ℕ) :
    let c := (parents j xs).count v
    (c = 0 ∨ c = 2) ∧ (v < 4 * j → c = 0) ∧
      (v ∈ (leaves j xs a).map Prod.fst ↔
        4 * j ≤ v ∧ v ≤ 4 * j + (parents j xs).length ∧ c = 0) := by
  induction xs generalizing j with
  | nil => simp [parents, leaves]; omega
  | cons x xs ih =>
    obtain ⟨hc, hlt, hm⟩ := ih (j + 1)
    rw [parents_cons, leaves_cons]
    simp only [List.count_cons, beq_iff_eq, List.map_cons, List.mem_cons, List.length_cons, hm]
    split_ifs <;> grind

private theorem leaves_nodup (j : ℕ) (xs : List Word) (a : Word) :
    ((leaves j xs a).map Prod.fst).Nodup := by
  induction xs generalizing j with
  | nil => simp [leaves]
  | cons x xs ih =>
    rw [leaves_cons]
    have avoid (v : ℕ) (hv : v < 4 * (j + 1)) : v ∉ (leaves (j + 1) xs a).map Prod.fst :=
      fun h => (Nat.not_le_of_lt hv) (((children_leaves _ _ _ _).2.2.mp h).1)
    simp [ih, avoid (4 * j + 2) (by omega), avoid (4 * j + 3) (by omega)]

private def comb (xs : List Word) (a : Word) (k : ℕ) : TreeAlignmentUnitMetricInstance :=
  (2, parents 0 xs, leaves 0 xs a, 2 * a.length - k)

private theorem comb_wellFormed (xs : List Word) (a : Word) (k : ℕ) (ha : Binary a)
    (hx : ∀ x ∈ xs, Binary x) : WellFormed (comb xs a k) := by
  refine ⟨le_rfl, fun v => ?_, fun v _ => (children_leaves 0 xs a v).1,
    leaves_nodup 0 xs a, fun v hv => ?_, fun q hq => ?_⟩
  · rw [← List.getD_eq_get _ 0 v]
    simpa only [comb, Nat.mul_zero, Nat.zero_add] using parent_le 0 xs v
  · change v < (parents 0 xs).length + 1 at hv
    change v ∈ (leaves 0 xs a).map Prod.fst ↔ (parents 0 xs).count v = 0
    rw [(children_leaves 0 xs a v).2.2]
    omega
  · obtain ⟨_, h, hb⟩ := leaf_bounds 0 xs a ha hx q hq
    change q.1 < (parents 0 xs).length + 1 ∧ Binary q.2
    exact ⟨by omega, hb⟩

private def edgeSum (b : ℕ) (p : List ℕ) (lab : ℕ → Word) : ℕ :=
  ((List.range p.length).map fun i => editDist (lab (b + (i + 1))) (lab (p.getD i 0))).sum

private theorem edgeSum_cons (b v : ℕ) (p : List ℕ) (lab : ℕ → Word) :
    edgeSum b (v :: p) lab = editDist (lab (b + 1)) (lab v) + edgeSum (b + 1) p lab := by
  simp [edgeSum, List.range_succ_eq_map, Function.comp_def, List.getD_eq_getElem?_getD,
    Nat.add_comm, Nat.add_left_comm]

private theorem edgeSum_block (j : ℕ) (x : Word) (xs : List Word) (lab : ℕ → Word) :
    edgeSum (4 * j) (parents j (x :: xs)) lab =
      editDist (lab (4 * j + 1)) (lab (4 * j)) +
      (editDist (lab (4 * j + 2)) (lab (4 * j + 1)) +
      (editDist (lab (4 * j + 3)) (lab (4 * j + 1)) +
      (editDist (lab (4 * (j + 1))) (lab (4 * j)) +
      edgeSum (4 * (j + 1)) (parents (j + 1) xs) lab))) := by
  rw [parents_cons, edgeSum_cons, edgeSum_cons, edgeSum_cons, edgeSum_cons,
    show 4 * (j + 1) = 4 * j + 4 by omega]

-- At each cherry, shrink the marked word without leaving the current spine label. Thus the
-- attachment edge is used once, not once in each direction.
private theorem extract (j : ℕ) (xs : List Word) (a : Word) (lab : ℕ → Word)
    (hl : ∀ q ∈ leaves j xs a, lab q.1 = q.2) :
    ∃ u : Word, u.Sublist (lab (4 * j)) ∧ (∀ x ∈ xs, u.Sublist x) ∧
      a.length + xs.flatten.length ≤ edgeSum (4 * j) (parents j xs) lab + u.length := by
  induction xs generalizing j with
  | nil =>
    have h : lab (4 * j) = a := hl (4 * j, a) (by simp [leaves])
    exact ⟨a, h.symm ▸ List.Sublist.refl _, by simp, by simp [edgeSum, parents]⟩
  | cons x xs ih =>
    rw [leaves_cons] at hl
    simp only [List.forall_mem_cons] at hl
    obtain ⟨u, hu, hxs, hc⟩ := ih (j + 1) hl.2.2
    obtain ⟨v, hv, hvb, hvlen, _⟩ := exists_sublist_of_editDistance hu (lab (4 * j))
    obtain ⟨w, hw, hwc, hwlen, _⟩ := exists_sublist_of_editDistance hvb (lab (4 * j + 1))
    obtain ⟨z, hz, hzx, _, hzlen⟩ := exists_sublist_of_editDistance hwc x
    refine ⟨z, (hz.trans hw).trans hvb, ?_, ?_⟩
    · rw [List.forall_mem_cons]
      exact ⟨hzx, fun y hy => ((hz.trans hw).trans hv).trans (hxs y hy)⟩
    · rw [edgeSum_block, hl.1, hl.2.1, List.flatten_cons, List.length_append]
      rw [editDistance_comm] at hwlen hzlen
      simp only [editDist, editDistance_nil_left]
      omega

-- Fill internal vertices with u. The parameter f records labels already assigned before
-- this block. Charging an extra edge from u to the root handles the terminal leaf as well.
private theorem fill (j : ℕ) (xs : List Word) (a u : Word) (ha : Binary a) (hu : u.Sublist a)
    (hx : ∀ x ∈ xs, Binary x) (hs : ∀ x ∈ xs, u.Sublist x) (f : ℕ → Word)
    (hf : ∀ v, Binary (f v)) :
    ∃ lab : ℕ → Word, (∀ v, Binary (lab v)) ∧ (∀ v < 4 * j, lab v = f v) ∧
      (∀ q ∈ leaves j xs a, lab q.1 = q.2) ∧
      edgeSum (4 * j) (parents j xs) lab + editDist (lab (4 * j)) u + u.length =
        a.length + xs.flatten.length := by
  induction xs generalizing j f with
  | nil =>
    refine ⟨fun v => if v < 4 * j then f v else a, fun v => ?_, fun v hv => ite_eq_left hv, ?_, ?_⟩
    · dsimp only
      split <;> [exact hf v; exact ha]
    · simp [leaves]
    · simp [edgeSum, parents, editDist, editDistance_add_length_of_sublist hu]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hx hs
    let g (v : ℕ) := if v < 4 * j then f v else if v = 4 * j + 2 then []
      else if v = 4 * j + 3 then x else u
    have hg (v : ℕ) : Binary (g v) := by
      unfold g
      split_ifs
      · exact hf v
      · simp [Binary]
      · exact hx.1
      · exact fun b hb => ha b (hu.subset hb)
    obtain ⟨lab, hb, hl, ht, hc⟩ := ih (j + 1) hx.2 hs.2 g hg
    have h₀ : lab (4 * j) = u := by rw [hl _ (by omega)]; simp [g]
    have h₁ : lab (4 * j + 1) = u := by rw [hl _ (by omega)]; simp [g]
    have h₂ : lab (4 * j + 2) = [] := by rw [hl _ (by omega)]; simp [g]
    have h₃ : lab (4 * j + 3) = x := by rw [hl _ (by omega)]; simp [g]
    refine ⟨lab, hb, fun v hv => (hl v (by omega)).trans (ite_eq_left hv), ?_, ?_⟩
    · rw [leaves_cons, List.forall_mem_cons, List.forall_mem_cons]
      exact ⟨h₂, h₃, ht⟩
    · rw [edgeSum_block, h₀, h₁, h₂, h₃, List.flatten_cons, List.length_append]
      simp only [editDist, editDistance_nil_left, editDistance_self] at hc ⊢
      have := editDistance_add_length_of_sublist hs.1
      omega

private theorem cost_eq (xs : List Word) (k : ℕ) (lab : ℕ → Word) :
    cost (comb xs xs.flatten k) lab = edgeSum 0 (parents 0 xs) lab := by
  simp [cost, comb, edgeSum]

private theorem binary_flatten {xs : List Word} (hx : ∀ x ∈ xs, Binary x) :
    Binary xs.flatten := by
  intro b hb
  obtain ⟨x, h, h'⟩ := List.mem_flatten.mp hb
  exact hx x h b h'

private theorem comb_iff (xs : List Word) (k : ℕ) (hx : ∀ x ∈ xs, Binary x)
    (hk : k ≤ xs.flatten.length) :
    TreeAlignmentUnitMetricFeasible (comb xs xs.flatten k) ↔
      ∃ u : Word, k ≤ u.length ∧ ∀ x ∈ xs, u.Sublist x := by
  constructor
  · rintro ⟨lab, -, hl, hcost⟩
    obtain ⟨u, _, hs, hu⟩ := extract 0 xs xs.flatten lab hl
    rw [cost_eq] at hcost
    change edgeSum (4 * 0) (parents 0 xs) lab ≤ 2 * xs.flatten.length - k at hcost
    exact ⟨u, by omega, hs⟩
  · rintro ⟨u, hu, hs⟩
    have hex : ∃ w : Word, w.Sublist xs.flatten ∧ k ≤ w.length ∧ ∀ x ∈ xs, w.Sublist x := by
      cases xs with
      | nil => exact ⟨[], .refl _, hk, by simp⟩
      | cons x xs =>
        have h := hs x (by simp)
        exact ⟨u, h.trans (List.sublist_flatten_of_mem (by simp)), hu, hs⟩
    obtain ⟨w, hw, hlen, hsub⟩ := hex
    obtain ⟨lab, hb, _, hl, hc⟩ := fill 0 xs xs.flatten w (binary_flatten hx) hw hx hsub
      (fun _ => []) (by simp [Binary])
    refine ⟨lab, fun v _ => hb v, hl, ?_⟩
    rw [cost_eq]
    change edgeSum (4 * 0) (parents 0 xs) lab ≤ 2 * xs.flatten.length - k
    omega

private def rows (ss : List (List Bool)) : List Word := ss.map (List.map Bool.toNat)

private theorem rows_binary (ss : List (List Bool)) : ∀ x ∈ rows ss, Binary x := by
  intro x hx
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
  intro n hn
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hn
  cases b <;> decide

private theorem rows_iff (ss : List (List Bool)) (k : ℕ) :
    (∃ u : Word, k ≤ u.length ∧ ∀ x ∈ rows ss, u.Sublist x) ↔
      LongestCommonSubsequenceFeasible (ss, k) := by
  constructor
  · rintro ⟨u, hu, hs⟩
    let bit (n : ℕ) := n == 1
    have hbit : bit ∘ Bool.toNat = id := by funext b; cases b <;> rfl
    refine ⟨u.map bit, by simpa using hu, fun s h => ?_⟩
    have h' := hs (s.map Bool.toNat) (List.mem_map_of_mem h)
    simpa only [List.map_map, hbit, List.map_id_fun, id] using h'.map bit
  · rintro ⟨u, hu, hs⟩
    refine ⟨u.map Bool.toNat, by simpa using hu, fun x hx => ?_⟩
    obtain ⟨s, h, rfl⟩ := List.mem_map.mp hx
    exact (hs s h).map _

private def reject : TreeAlignmentUnitMetricInstance := (0, [], [], 0)

/-- **Tree for a binary common subsequence instance.** Use letters `0` and `1`. Along a path,
attach one cherry per input word, labelled by the word and the empty string, and end the path
with the concatenation of the words. The cost bound is twice the concatenation length minus
the requested length, treating the request as zero for an empty collection. A request larger
than the concatenation length for a nonempty collection gives a malformed instance. -/
public def ofLCS (i : LongestCommonSubsequenceInstance) : TreeAlignmentUnitMetricInstance :=
  let xs := rows i.1
  let k := if i.1.length = 0 then 0 else i.2
  if xs.flatten.length < k then reject else comb xs xs.flatten k

private theorem reject_not_wellFormed : ¬ WellFormed reject := fun h => by
  have : 2 ≤ 0 := h.1
  omega

/-- **Correctness of the common subsequence construction.** The tree instance is well formed
and feasible exactly when the input strings have a common sublist of the requested length or
longer. -/
public theorem ofLCS_iff (i : LongestCommonSubsequenceInstance) :
    WellFormed (ofLCS i) ∧ TreeAlignmentUnitMetricFeasible (ofLCS i) ↔
      LongestCommonSubsequenceFeasible i := by
  obtain ⟨ss, k⟩ := i
  have hx := rows_binary ss
  have ha := binary_flatten hx
  cases ss with
  | nil =>
    have hf : LongestCommonSubsequenceFeasible ([], k) :=
      ⟨List.replicate k false, by simp, by simp⟩
    simp only [ofLCS, List.length_nil, ↓reduceIte, Nat.not_lt_zero, comb_iff _ 0 hx (Nat.zero_le _)]
    exact iff_of_true ⟨comb_wellFormed _ _ _ ha hx, [], by simp [rows]⟩ hf
  | cons s ss =>
    rw [← rows_iff]
    simp only [ofLCS, List.length_cons, Nat.succ_ne_zero, ↓reduceIte]
    split
    · refine iff_of_false (fun h => reject_not_wellFormed h.1) ?_
      rintro ⟨u, hu, hs⟩
      have hmem : s.map Bool.toNat ∈ rows (s :: ss) := by simp [rows]
      have := ((hs _ hmem).trans (List.sublist_flatten_of_mem hmem)).length_le
      omega
    · rename_i hk
      rw [comb_iff _ _ hx (Nat.le_of_not_gt hk), and_iff_right (comb_wellFormed _ _ _ ha hx)]

open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding

private theorem polyRows : PolyRaw rows := by
  have hb : PolyRaw Bool.toNat :=
    (PolyRaw.ite PolyRaw.id (PolyRaw.const 1) (PolyRaw.const 0)).congr
      (by intro b; cases b <;> rfl)
  have hw : PolyRaw (List.map Bool.toNat) :=
    PolyRaw.listMap (f := fun _ => Bool.toNat) PolyRaw.id (PolyRaw.snd.comp hb)
  exact PolyRaw.listMap (f := fun _ => List.map Bool.toNat) PolyRaw.id (PolyRaw.snd.comp hw)

private theorem polyParents : PolyRaw (parents 0) := by
  have hb : PolyRaw (fun p : List Word × Word × ℕ => 4 * p.2.2) :=
    (PolyRaw.const 4).natMul (PolyRaw.snd.comp PolyRaw.snd)
  have hc := hb.natAdd (PolyRaw.const 1)
  exact PolyRaw.listFlatMapIdx
    (f := fun _ p => [4 * p.2, 4 * p.2 + 1, 4 * p.2 + 1, 4 * p.2]) PolyRaw.id
    (hb.cons (hc.cons (hc.cons hb.singleton)))

private theorem polyLeaves : PolyRaw (fun xs : List Word => leaves 0 xs xs.flatten) := by
  have hb : PolyRaw (fun p : List Word × Word × ℕ => 4 * p.2.2) :=
    (PolyRaw.const 4).natMul (PolyRaw.snd.comp PolyRaw.snd)
  have hempty := (hb.natAdd (PolyRaw.const 2)).pair (PolyRaw.const ([] : Word))
  have hword := (hb.natAdd (PolyRaw.const 3)).pair (PolyRaw.snd.comp PolyRaw.fst)
  have h : PolyRaw (fun xs : List Word => xs.zipIdx.flatMap fun p =>
      [(4 * p.2 + 2, []), (4 * p.2 + 3, p.1)]) :=
    PolyRaw.listFlatMapIdx (f := fun _ p => [(4 * p.2 + 2, []), (4 * p.2 + 3, p.1)])
      PolyRaw.id (hempty.cons hword.singleton)
  have hlast : PolyRaw (fun xs : List Word => 4 * (0 + xs.length)) :=
    (PolyRaw.const 4).natMul ((PolyRaw.const 0).natAdd PolyRaw.length)
  exact h.append (hlast.pair PolyRaw.flatten).singleton

private theorem polyOfLCS : PolyRaw ofLCS := by
  have hx : PolyRaw (fun i : LongestCommonSubsequenceInstance => rows i.1) :=
    PolyRaw.fst.comp polyRows
  have hn := (hx.comp PolyRaw.flatten).comp PolyRaw.length
  have hk : PolyRaw (fun i : LongestCommonSubsequenceInstance =>
      if i.1.length = 0 then 0 else i.2) := by
    have he := ((PolyRaw.fst.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq
      (α := LongestCommonSubsequenceInstance)
    simpa only [decide_eq_true_eq] using he.ite (PolyRaw.const 0) PolyRaw.snd
  have hc := (PolyRaw.const 2).pair ((hx.comp polyParents).pair ((hx.comp polyLeaves).pair
    (((PolyRaw.const 2).natMul hn).natSub hk)))
  unfold ofLCS
  simpa only [comb, decide_eq_true_eq] using
    ((hn.pair hk).comp PolyRaw.natLt).ite (PolyRaw.const reject) hc

open FrameLoop MetaMathlibExt.Complexity.KeyTheorems.PHCollapse in
private theorem lcs_reduction : Cslib.Complexity.PolyManyOneRed
    longestCommonSubsequenceDec treeAlignmentUnitMetricDec := by
  have hc := polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_bool))
    polyCanonical_nat
  have hd := polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
    polyDecodable_nat
  have hp := MetaMathlibExt.ComplexityTheory.IsPolyTime.comp
    (PolyRaw.decodeElim hc hd polyOfLCS reject) polyEncode
  refine ⟨_, hp, fun x => ?_⟩
  rw [Bool.eq_iff_iff]
  cases h : bitDecode (α := LongestCommonSubsequenceInstance) x <;>
    simp [longestCommonSubsequenceDec, treeAlignmentUnitMetricDec, h,
      bitDecode_bitEncode, reject_not_wellFormed, ofLCS_iff]

/-- **SAT reduces to TREE ALIGNMENT (given phylogeny, unit metric).** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Elias (2006). -/
public theorem satDec_polyManyOneRed_treeAlignmentUnitMetric :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec treeAlignmentUnitMetricDec :=
  Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_longestCommonSubsequence lcs_reduction

end MetaMathlibExt.Complexity.NPComplete.TreeAlignmentUnitMetric
