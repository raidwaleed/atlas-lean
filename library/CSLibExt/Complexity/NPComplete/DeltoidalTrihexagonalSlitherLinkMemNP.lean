/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLinkDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Deltoidal trihexagonal Slither Link belongs to NP

The verifier checks the dimensions of the decoded board and tests whether the proposed
vertex list traces a cycle satisfying every clue. On a well-formed board with such a cycle,
the cycle's vertex list, including the repeated starting vertex, gives an accepted certificate
of encoded length at most `(24 * m + 1) * (20 * m + 15)`, where `m` is the length of the
board's canonical encoding. `mem_NP_of_polyRaw` handles decoding both inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLink

open BitstringEncoding SimpleGraph.Walk
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Board := DeltoidalTrihexagonalSlitherLinkInstance
private abbrev Vertex := ℕ × ℕ

private def vertex (y : List Vertex) (j : ℕ) : Vertex := y.getD j (0, 0)

private def Tour (w h n : ℕ) (v : ℕ → Vertex) : Prop :=
  2 < n ∧ v 0 = v n ∧ ∀ j < n,
    (∀ l < n, v (j + 1) = v (l + 1) → j = l) ∧
    v j ≠ v (j + 1) ∧
    ∃ c < w, ∃ r < h, ∃ k < 6, s(v j, v (j + 1)) ∈ kiteSides c r k

open Classical in
private def Matches (w h : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (n : ℕ) (v : ℕ → Vertex) : Prop :=
  ∀ r < h, ∀ c < w, ∀ k < 6, 0 < f c r k →
    (kiteSides c r k).countP (fun e => decide (∃ j < n, s(v j, v (j + 1)) = e)) + 1 = f c r k

open Classical in
private noncomputable def verify (z : Board × List Vertex) : Bool :=
  let i := z.1
  let n := z.2.tail.length
  let v := vertex z.2
  decide (WellFormed i ∧ Tour (width i) (height i) n v ∧
    Matches (width i) (height i) (clue i) n v)

/-- The tour conditions characterize vertex sequences of cycles of length `n` in the grid. -/
private theorem tour_iff {i : Board} {n : ℕ} {v : ℕ → Vertex} :
    Tour (width i) (height i) n v ↔ ∃ u, ∃ p : (Graph i).Walk u u, p.IsCycle ∧
      p.length = n ∧ ∀ j ≤ n, p.getVert j = v j := by
  have adj (a b : Vertex) : (Graph i).Adj a b ↔ a ≠ b ∧
      ∃ c < width i, ∃ r < height i, ∃ k < 6, s(a, b) ∈ kiteSides c r k := by
    rw [graph_eq, SimpleGraph.fromRel_adj, Sym2.eq_swap (a := b) (b := a), or_self]
  constructor
  · rintro ⟨hn, hc, hs⟩
    let l := (List.range (n + 1)).map v
    have hl : l.length = n + 1 := by simp [l]
    have hnz : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    have at_j (j) (hj : j < l.length) : l[j] = v j := by simp [l]
    have ha : l.IsChain (Graph i).Adj := by
      rw [List.isChain_iff_getElem]
      intro j hj
      rw [at_j, at_j, adj]
      exact (hs j (by omega)).2
    have close : l.getLast hnz = l.head hnz := by
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, at_j, at_j, hl,
        Nat.add_sub_cancel, hc]
    let p := (ofSupport l hnz ha).copy rfl close
    have hp : p.length = n := by simp [p, hl]
    have hv (j : ℕ) (hj : j ≤ n) : p.getVert j = v j := by
      rw [p.getVert_eq_support_getElem (by omega)]
      simpa only [p, support_copy, support_ofSupport] using at_j j (by omega)
    refine ⟨_, p, isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by omega⟩, hp, hv⟩
    apply (IsPath.getVert_injOn_iff p.tail).mp
    intro j hj k hk he
    simp only [Set.mem_ofPred_eq, length_tail, hp] at hj hk
    rw [getVert_tail, getVert_tail, hv _ (by omega), hv _ (by omega)] at he
    exact (hs j (by omega)).1 k (by omega) he
  · rintro ⟨u, p, hp, rfl, hv⟩
    refine ⟨hp.three_le_length, by rw [← hv _ (by omega), ← hv _ le_rfl]; simp, ?_⟩
    intro j hj
    refine ⟨?_, (adj _ _).mp ?_⟩
    · intro k hk he
      rw [← hv _ hj, ← hv _ hk] at he
      exact Nat.succ.inj (hp.getVert_injOn ⟨by omega, hj⟩ ⟨by omega, hk⟩ he)
    · rw [← hv _ hj.le, ← hv _ hj]
      exact p.adj_getVert_succ hj

private theorem verify_iff {i : Board} {y : List Vertex} :
    verify (i, y) ↔ WellFormed i ∧ ∃ u, ∃ p : (Graph i).Walk u u, p.IsCycle ∧
      p.length = y.tail.length ∧ (∀ j ≤ p.length, p.getVert j = vertex y j) ∧
      ∀ r < height i, ∀ c < width i, ∀ k < 6, 0 < clue i c r k →
        (kiteSides c r k).countP (· ∈ p.edges) + 1 = clue i c r k := by
  simp only [verify, decide_eq_true_eq, tour_iff, ← exists_and_right, and_assoc]
  refine and_congr_right fun _ => exists_congr fun u => exists_congr fun p =>
    and_congr_right fun _ => and_congr_right fun hn => ?_
  rw [← hn]
  refine and_congr_right fun hv => ?_
  have edges (e : Sym2 Vertex) : (∃ j < p.length, s(vertex y j, vertex y (j + 1)) = e) ↔
      e ∈ p.edges := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      rw [p.mk_mem_edges_iff_exists]
      exact exists_congr fun j => and_congr_right fun hj => by rw [hv j hj.le, hv _ hj]
  simp only [Matches, edges]

/-! ### Polynomial time on decoded boards and vertex lists -/

private def translate (c r : ℕ) (a : Vertex) : Vertex :=
  (2 * (2 * c + r % 2) + a.1, 2 * r + a.2)

-- Choose ordered endpoints once at the origin. Translating them lets the verifier compare
-- both orientations of a side without needing an encoding of unordered pairs.
private theorem layout : ∃ shapes : List (List (Vertex × Vertex)), ∀ c r k,
    kiteSides c r k = (shapes.getD k []).map fun e =>
      s(translate c r e.1, translate c r e.2) := by
  obtain ⟨shapes, hs⟩ := Sym2.mk_surjective.list_map.list_map (kites 0 0)
  refine ⟨shapes, fun c r k => ?_⟩
  have h : kites c r = (kites 0 0).map (List.map (Sym2.map (translate c r))) := by
    rw [kites_eq, kites_eq]
    rfl
  simp only [kiteSides_eq, h, ← hs, List.map_map, Function.comp_def]
  exact List.getD_map shapes [] (List.map fun e => s(translate c r e.1, translate c r e.2))

attribute [local fun_prop] BinaryNatGcd.mod2

private theorem polynomial : PolyRaw verify := by
  classical
  obtain ⟨shapes, hs⟩ := layout
  have allLt (n : ℕ) (p : ℕ → Prop) [DecidablePred p] [Decidable (∀ j < n, p j)] :
      decide (∀ j < n, p j) = (List.range n).all fun j => decide (p j) := by
    rw [Bool.eq_iff_iff]; simp
  have anyLt (n : ℕ) (p : ℕ → Prop) [DecidablePred p] [Decidable (∃ j < n, p j)] :
      decide (∃ j < n, p j) = (List.range n).any fun j => decide (p j) := by
    rw [Bool.eq_iff_iff]; simp
  have imp (p q : Prop) [Decidable p] [Decidable q] [Decidable (p → q)] :
      decide (p → q) = (!decide p || decide q) := by
    rw [Bool.eq_iff_iff]; simp [imp_iff_not_or]
  unfold verify
  simp only [wellFormed_eq, Tour, Matches, hs, List.mem_map, List.countP_map,
    Function.comp_def, Sym2.eq_iff, height_eq, width_eq, vertex, clue_eq, translate,
    ← List.drop_one, ne_eq]
  simp only [List.countP_eq_length_filter, imp, Bool.decide_and, Bool.decide_or,
    allLt, anyLt, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-! ### Size and correctness of the certificate -/

/-- For a well-formed board decoded from `x`, the support of any cycle has an encoding of
length at most `(24 * x.length + 1) * (20 * x.length + 15)`. -/
private theorem certificate_bound {x : List Bool} {i : Board} (hx : bitDecode x = some i)
    (hw : WellFormed i) {u : Vertex} {p : (Graph i).Walk u u} (hp : p.IsCycle) :
    (bitEncode p.support).length ≤ (24 * x.length + 1) * (20 * x.length + 15) := by
  rw [wellFormed_eq] at hw
  have area : height i * width i ≤ x.length := by
    rw [height_eq]
    have h := sum_le_of_decode (List.length (α := List ℕ))
      (fun _ _ h => decoded_list_length_le h) hx
    have eq : i.map List.length = i.map (fun _ => width i) := List.map_congr_left hw.2.2.1
    rw [eq, List.map_const', List.sum_replicate, smul_eq_mul] at h
    exact h
  have side (e) (he : e ∈ p.edges) :
      ∃ c < width i, ∃ r < height i, e ∈ (kites c r).flatten := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have h := p.adj_of_mem_edges he
      rw [graph_eq, SimpleGraph.fromRel_adj, Sym2.eq_swap (a := b) (b := a), or_self] at h
      obtain ⟨c, hc, r, hr, k, hk, hmem⟩ := h.2
      have hk' : k < (kites c r).length := by rw [kites_eq]; exact hk
      rw [kiteSides_eq, List.getD_eq_getElem _ _ hk'] at hmem
      exact ⟨c, hc, r, hr, List.mem_flatten.mpr ⟨_, List.getElem_mem hk', hmem⟩⟩
  have steps : p.length ≤ 24 * x.length := by
    -- Include repetitions between kites. Each hexagon contributes 24 sides to this list.
    let sides := (List.range (height i)).flatMap fun r =>
      (List.range (width i)).flatMap fun c => (kites c r).flatten
    have sub : p.edges ⊆ sides := by
      intro e he
      obtain ⟨c, hc, r, hr, hs⟩ := side e he
      exact List.mem_flatMap.mpr ⟨r, List.mem_range.mpr hr,
        List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, hs⟩⟩
    have hlen (c r : ℕ) : (kites c r).flatten.length = 24 := by rw [kites_eq]; rfl
    have hs : sides.length = height i * (width i * 24) := by
      simp [sides, List.length_flatMap, hlen, List.map_const']
    have h := hp.edges_nodup.length_le_of_subset sub
    rw [length_edges, hs, ← Nat.mul_assoc, Nat.mul_comm _ 24] at h
    exact h.trans (Nat.mul_le_mul_left _ area)
  have bounded (v : Vertex) (hv : v ∈ p.support) : (bitEncode v).length ≤ 10 * x.length + 7 := by
    obtain ⟨e, he, hv⟩ := (mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp hv
    obtain ⟨c, hc, r, hr, hs⟩ := side e he
    have box : ∀ t ∈ (kites c r).flatten, ∀ a ∈ t, a.1 ≤ 4 * c + 6 ∧ a.2 ≤ 2 * r + 2 := by
      simp only [kites_eq, List.flatten_cons, List.flatten_nil, List.cons_append,
        List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true, Sym2.forall_mem_pair]
      repeat' apply And.intro
      all_goals omega
    have row := (Nat.le_mul_of_pos_right (height i) hw.2.1).trans area
    have col := (Nat.le_mul_of_pos_left (width i) hw.1).trans area
    obtain ⟨h₁, h₂⟩ := box e hs v hv
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := size_le_self v.1
    have := size_le_self v.2
    omega
  refine (length_bitEncode_list_le bounded).trans ?_
  exact Nat.mul_le_mul (by rw [length_support]; omega) (by omega)

/-- **DELTOIDAL TRIHEXAGONAL SLITHER LINK belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem deltoidalTrihexagonalSlitherLink_mem_NP :
    deltoidalTrihexagonalSlitherLinkDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw
    (polyCanonical_list (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_list (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    decision_iff polynomial ?_
    ((Polynomial.C 24 * Polynomial.X + 1) * (Polynomial.C 20 * Polynomial.X + Polynomial.C 15)) ?_
  · intro i y hy
    obtain ⟨hw, u, p, hp, _, _, hc⟩ := verify_iff.mp hy
    exact ⟨hw, (feasible_iff i).mpr ⟨u, p, hp, hc⟩⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨u, p, hp, hc⟩ := (feasible_iff i).mp hf
    refine ⟨p.support, verify_iff.mpr ⟨hw, u, p, hp, ?_, ?_, hc⟩, ?_⟩
    · rw [List.length_tail, length_support, Nat.add_sub_cancel]
    · intro j hj
      rw [vertex, List.getD_eq_getElem _ _ (by rw [length_support]; omega),
        p.getVert_eq_support_getElem hj]
    · simpa using certificate_bound (bitDecode_bitEncode i) hw hp

end MetaMathlibExt.Complexity.NPComplete.DeltoidalTrihexagonalSlitherLink
