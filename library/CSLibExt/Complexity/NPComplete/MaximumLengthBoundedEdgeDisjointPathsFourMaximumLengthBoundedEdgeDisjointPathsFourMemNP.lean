/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.FinRange

/-!
# NP membership for edge-disjoint paths of length at most four

`maximumLengthBoundedEdgeDisjointPathsFour_mem_NP` uses one row of internal vertices per
walk. The first edges bound the row count. Removing cycles preserves edge disjointness.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFour

open MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK
open MetaMathlibExt BitstringEncoding
open MaximumLengthBoundedDisjointPaths
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Arcs := List (ℕ × ℕ)

private def undirected (e : ℕ × ℕ) := s(e.1, e.2)

private def route (t s : ℕ) (vs : List ℕ) := ((s :: vs).zip (vs ++ [t])).map undirected

private lemma initial (s t : ℕ) (vs : List ℕ) : s(s, vs.headD t) ∈ route t s vs := by
  cases vs <;> simp [route, undirected]

variable {n s t j : ℕ} {E : List (ℕ × ℕ)}

private lemma readWalk {a b : Fin n} (p : (Graph (n, E, s, t, j, 4)).Walk a b) (hp : ¬ p.Nil) :
    ∃ vs : List ℕ, vs.length + 1 = p.length ∧ (∀ v ∈ vs, v < n) ∧
      route b a vs = p.edges.map (Sym2.map Fin.val) ∧ route b a vs ⊆ E.map undirected := by
  induction p with
  | nil => exact absurd .nil hp
  | @cons u v z huv q ih =>
    have h : s(u.val, v.val) ∈ E.map undirected := by
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp huv).2 with h | h
      · exact List.mem_map.mpr ⟨_, h, rfl⟩
      · exact List.mem_map.mpr ⟨_, h, Sym2.eq_swap⟩
    by_cases hq : q.Nil
    · cases hq
      exact ⟨[], rfl, by simp, rfl, List.cons_subset.mpr ⟨h, List.nil_subset _⟩⟩
    obtain ⟨vs, hl, hv, he, hs⟩ := ih hq
    refine ⟨v.val :: vs, by simp [hl],
      by simpa only [List.forall_mem_cons] using And.intro v.isLt hv, ?_, ?_⟩
    · rw [SimpleGraph.Walk.edges_cons, List.map_cons, ← he]
      rfl
    · exact List.cons_subset.mpr ⟨h, hs⟩

private lemma assemble (hw : WellFormed (n, E, s, t, j, 4)) {a b : Fin n}
    (vs : List ℕ) (h : route b a vs ⊆ E.map undirected) :
    ∃ p : (Graph (n, E, s, t, j, 4)).Walk a b, p.length = vs.length + 1 ∧
      p.edges.map (Sym2.map Fin.val) = route b a vs := by
  have link (u : Fin n) (v : ℕ) (he : s(u.val, v) ∈ E.map undirected) :
      ∃ hv : v < n, (Graph (n, E, s, t, j, 4)).Adj u ⟨v, hv⟩ := by
    obtain ⟨⟨c,d⟩, hm, eq⟩ := List.mem_map.mp he
    obtain ⟨hc, hd, hne, -⟩ := hw.1.2 _ hm
    change s(c, d) = s(u.val, v) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hd, (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun e => hne (congrArg Fin.val e), Or.inl hm⟩⟩
    · exact ⟨hc, (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun e => hne (congrArg Fin.val e.symm), Or.inr hm⟩⟩
  induction vs generalizing a with
  | nil =>
    obtain ⟨_, hab⟩ := link a b (h (initial _ _ []))
    exact ⟨.cons hab .nil, rfl, rfl⟩
  | cons v vs ih =>
    change s(a.val, v) :: route b v vs ⊆ E.map undirected at h
    rw [List.cons_subset] at h
    obtain ⟨hv, hav⟩ := link a v h.1
    obtain ⟨q, hl, he⟩ := ih (a := ⟨v, hv⟩) h.2
    exact ⟨.cons hav q, by simp [hl], by rw [SimpleGraph.Walk.edges_cons, List.map_cons, he]; rfl⟩

private def Good (E : Arcs) (s t j : ℕ) (rows : List (List ℕ)) : Prop :=
  rows.length = j ∧ rows.Nodup ∧
  (∀ p ∈ rows, p.length ≤ 3 ∧ route t s p ⊆ E.map undirected) ∧
  ∀ p ∈ rows, ∀ q ∈ rows, p ≠ q → List.Disjoint (route t s p) (route t s q)

private lemma recover (hw : WellFormed (n, E, s, t, j, 4)) {rows : List (List ℕ)}
    (h : Good E s t j rows) : EdgeDisjointFeasible (n, E, s, t, j, 4) := by
  obtain ⟨rfl, hn, hv, hd⟩ := h
  choose walk len edges using fun p hp =>
    assemble hw (a := ⟨s, hw.2.1⟩) (b := ⟨t, hw.2.2.1⟩) p (hv p hp).2
  refine ⟨hw.2.1, hw.2.2.1, fun i => (walk _ (rows.get_mem i)).toPath, ?_, ?_⟩
  · have used (i : Fin rows.length) {e : Sym2 (Fin n)}
        (he : e ∈ (walk _ (rows.get_mem i)).toPath.val.edges) :
        Sym2.map Fin.val e ∈ route t s (rows.get i) := by
      rw [← edges _ (rows.get_mem i)]
      exact List.mem_map_of_mem (SimpleGraph.Walk.edges_toPath_subset_edges _ he)
    intro i k hik e hi hk
    exact hd _ (rows.get_mem i) _ (rows.get_mem k)
      (fun e => hik (List.nodup_iff_injective_get.mp hn e)) (used i hi) (used k hk)
  · intro i
    apply (walk _ (rows.get_mem i)).length_bypass_le_length.trans
    rw [len]
    exact Nat.succ_le_succ (hv _ (rows.get_mem i)).1

private lemma produce (hw : WellFormed (n, E, s, t, j, 4))
    (hf : EdgeDisjointFeasible (n, E, s, t, j, 4)) :
    ∃ rows, Good E s t j rows ∧ (bitEncode rows).length ≤
      let m := (bitEncode (n, E, s, t, j)).length
      m * (2 * (3 * (2 * m + 1)) + 1) := by
  obtain ⟨hs, ht, P, hd, hl⟩ := hf
  have ne : (⟨s, hs⟩ : Fin n) ≠ ⟨t, ht⟩ := fun e => hw.2.2.2.1 (congrArg Fin.val e)
  choose vs len lt eq sub using fun i : Fin j =>
    readWalk (E := E) (P i).val (SimpleGraph.Walk.not_nil_of_ne ne)
  have dis (i k : Fin j) (hne : i ≠ k) : List.Disjoint (route t s (vs i)) (route t s (vs k)) := by
    rw [eq, eq]
    intro e hi hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hk
    exact hd i k hne a ha (Sym2.map.injective Fin.val_injective hba ▸ hb)
  let start := fun i => s(s, (vs i).headD t)
  have inj : Function.Injective start := by
    intro i k h
    by_contra hne
    have hi : start i ∈ route t s (vs i) := initial _ _ _
    rw [h] at hi
    exact dis i k hne hi (initial _ _ _)
  have short (i) : (vs i).length ≤ 3 := Nat.le_of_succ_le_succ ((len i).le.trans (hl i))
  refine ⟨List.ofFn vs, ⟨List.length_ofFn, List.nodup_ofFn.mpr ?_, ?_, ?_⟩, ?_⟩
  · exact fun i k e => inj (by unfold start; rw [e])
  · rw [List.forall_mem_ofFn_iff]
    exact fun i => ⟨short i, sub i⟩
  · simp only [List.forall_mem_ofFn_iff]
    exact fun i k h => dis i k (mt (congrArg vs) h)
  · have incl : List.ofFn start ⊆ E.map undirected := by
      intro e he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      exact sub i (initial _ _ _)
    have hj : j ≤ E.length := by
      simpa using ((List.nodup_ofFn.mpr inj).subperm incl).length_le
    let m := (bitEncode (n, E, s, t, j)).length
    have hcount : j ≤ m := hj.trans ((PolyRaw.length_le_encode_list E).trans
      ((PolyRaw.length_encode_fst_le (E, s, t, j)).trans
        (PolyRaw.length_encode_snd_le (n, E, s, t, j))))
    apply (PolyRaw.length_encode_list_le _ (3 * (2 * m + 1)) ?_).trans
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul_right _ hcount
    rw [List.forall_mem_ofFn_iff]
    intro i
    apply (PolyRaw.length_encode_list_le _ m ?_).trans (Nat.mul_le_mul_right _ (short i))
    intro v hv
    apply le_trans _ (PolyRaw.length_encode_fst_le (n, E, s, t, j))
    simpa only [BinaryNatEncoding.length_bitEncode] using Nat.size_le_size (lt i v hv).le

-- Zip consecutive vertices and compare each pair of endpoints in either order.
private def accept (z : FixedBoundInstance × List (List ℕ)) : Bool :=
  let ((n, E, s, t, j), rows) := z
  let steps := fun p : List ℕ => (s :: p).zip (p ++ [t])
  let same := fun e d : ℕ × ℕ =>
    decide (e.1 = d.1 ∧ e.2 = d.2) || decide (e.1 = d.2 ∧ e.2 = d.1)
  (decide (E.dedup = E) && E.all fun e =>
    decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)) &&
  decide (s < n) && decide (t < n) && !decide (s = t) &&
  decide (0 < j) && decide (j ≤ n) && decide (4 ≤ n) &&
  decide (rows.length = j) && decide (rows.dedup = rows) &&
  (rows.all fun p => decide (p.length ≤ 3) && (steps p).all fun e => E.any fun d => same d e) &&
  rows.all fun p => rows.all fun q => decide (p = q) ||
    (steps p).all fun e => (steps q).all fun d => !same e d

private lemma accept_iff (rows : List (List ℕ)) :
    accept ((n, E, s, t, j), rows) = true ↔ WellFormed (n, E, s, t, j, 4) ∧ Good E s t j rows := by
  simp only [accept, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    List.all_eq_true, List.any_eq_true, decide_eq_true_eq, List.dedup_eq_self, WellFormed, Good,
    route, List.subset_def, List.disjoint_iff_ne, List.forall_mem_map]
  simp only [List.mem_map, undirected, Sym2.eq_iff, Ne, or_iff_not_imp_left, and_assoc,
    show 0 < 4 by decide, true_and]

attribute [local fun_prop] PolyRaw.le PolyRaw.zip

private lemma polyAccept : PolyRaw accept := by
  unfold accept
  dsimp only
  fun_prop

/-- **MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS belongs to NP for `K = 4`.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumLengthBoundedEdgeDisjointPathsFour_mem_NP :
    fixedBoundDec 4 ∈ Cslib.Complexity.NP
    := by
  classical
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have cp := polyCanonical_prod c c
  have dp := polyDecodable_prod d d
  open Polynomial in
    refine mem_NP_of_polyRaw (P := fun i => WellFormed (withBound i 4) ∧
      EdgeDisjointFeasible (withBound i 4))
      (polyCanonical_prod c (polyCanonical_prod (polyCanonical_list cp) (polyCanonical_prod c cp)))
      (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list dp) (polyDecodable_prod d dp)))
      (polyCanonical_list (polyCanonical_list c)) (polyDecodable_list (polyDecodable_list d))
      ?_ polyAccept ?_ (X * (2 * (3 * (2 * X + 1)) + 1)) ?_
  · intro x
    cases h : bitDecode (α := FixedBoundInstance) x <;> simp [fixedBoundDec, h]
  · rintro ⟨n, E, s, t, j⟩ rows h
    obtain ⟨hw, hg⟩ := (accept_iff rows).mp h
    exact ⟨hw, recover hw hg⟩
  · rintro ⟨n, E, s, t, j⟩ ⟨hw, hf⟩
    obtain ⟨rows, hg, bound⟩ := produce hw hf
    exact ⟨rows, (accept_iff _).mpr ⟨hw, hg⟩, by simpa using bound⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFour
