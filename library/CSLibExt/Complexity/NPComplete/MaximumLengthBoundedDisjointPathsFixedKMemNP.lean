/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedKDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Flatten

/-!
# MAXIMUM LENGTH-BOUNDED DISJOINT PATHS with fixed `K ≥ 5` belongs to NP

A certificate lists the internal vertices of each path in order. An empty list represents the
single-edge path from `s` to `t`. The verifier uses the original binary vertex count and explicit
undirected edge list, and checks the bound on the number of edges in each path.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedK

open MetaMathlibExt BitstringEncoding
open MaximumLengthBoundedDisjointPaths
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edges := List (ℕ × ℕ)
private abbrev Rows := List (List ℕ)

/-! ### The check on decoded lists -/

-- Zipping a row with a copy offset by one vertex gives the pairs of consecutive vertices, as in the
-- private `Check` of `CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedKMemNP`.
-- The rows must be distinct because the flattened list cannot show a repeated empty row.
private def check (K : ℕ) (z : FixedBoundInstance × Rows) : Prop :=
  WellFormed (withBound z.1 K) ∧ z.2.length = z.1.2.2.2.2 ∧ z.2.Nodup ∧ z.2.flatten.Nodup ∧
    ∀ r ∈ z.2, r.length < K ∧ z.1.2.2.1 ∉ r ∧ z.1.2.2.2.1 ∉ r ∧
      ∀ e ∈ (z.1.2.2.1 :: r).zip (r ++ [z.1.2.2.2.1]), e ∈ z.1.2.1 ∨ (e.2, e.1) ∈ z.1.2.1

private instance instDecidableWellFormed (i : MaximumLengthBoundedDisjointPathsInstance) :
    Decidable (WellFormed i) := by
  unfold WellFormed
  infer_instance

private instance instDecidableCheck (K : ℕ) (z : FixedBoundInstance × Rows) :
    Decidable (check K z) := by
  unfold check
  infer_instance

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyCheck {K : ℕ} (hK : 0 < K) : PolyRaw fun z => decide (check K z) := by
  simp only [check, Bool.decide_and]
  simp only [WellFormed, hK, true_and, ← List.dedup_eq_self, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not, List.decide_forall_mem]
  fun_prop

/-! ### From rows to paths and back -/

variable {n s t J K : ℕ} {E : Edges}

-- In a well-formed instance, let the consecutive entries of `s`, the row `r` and `t` be joined by
-- listed edges. Then every entry of `r` is a vertex and an end of a listed edge.
private theorem row_vertex (hw : WellFormed (n, E, s, t, J, K)) {r : List ℕ}
    (h : ∀ e ∈ (s :: r).zip (r ++ [t]), e ∈ E ∨ (e.2, e.1) ∈ E) {a : ℕ} (ha : a ∈ r) :
    a < n ∧ a ∈ E.map Prod.fst ++ E.map Prod.snd := by
  have hm : a ∈ ((s :: r).zip (r ++ [t])).map Prod.snd := by
    rw [List.map_snd_zip (by simp)]
    exact List.mem_append_left _ ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  rcases h e he with h | h
  · exact ⟨(hw.1.2 _ h).2.1, List.mem_append_right _ (List.mem_map_of_mem h)⟩
  · exact ⟨(hw.1.2 _ h).1, List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) h)⟩

-- In a well-formed instance, some path from `s` to `t` has exactly the internal vertices `r`, in
-- this order, if and only if the entries of `r` are distinct and differ from `s` and `t`, and
-- listed edges join the consecutive entries of `s`, `r` and `t`.
private theorem exists_path_iff (hw : WellFormed (n, E, s, t, J, K)) {r : List ℕ} :
    (∃ p : (Graph (n, E, s, t, J, K)).Path ⟨s, hw.2.1⟩ ⟨t, hw.2.2.1⟩,
      p.val.support.map Fin.val = s :: (r ++ [t])) ↔
    r.Nodup ∧ s ∉ r ∧ t ∉ r ∧ ∀ e ∈ (s :: r).zip (r ++ [t]), e ∈ E ∨ (e.2, e.1) ∈ E := by
  have key : (s :: (r ++ [t])).Nodup ∧
      (s :: (r ++ [t])).IsChain (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) ↔
      r.Nodup ∧ s ∉ r ∧ t ∉ r ∧ ∀ e ∈ (s :: r).zip (r ++ [t]), e ∈ E ∨ (e.2, e.1) ∈ E := by
    have := hw.2.2.2.1
    rw [← List.cons_append, List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    grind
  constructor
  · rintro ⟨p, hp⟩
    exact key.mp (hp ▸ ⟨p.2.support_nodup.map Fin.val_injective,
      List.isChain_map_of_isChain Fin.val (fun _ _ h => h.2) p.val.isChain_adj_support⟩)
  · intro hr
    obtain ⟨hn, h⟩ := key.mpr hr
    lift r to List (Fin n) using fun a ha => (row_vertex hw hr.2.2.2 ha).1
    let l : List (Fin n) := ⟨s, hw.2.1⟩ :: (r ++ [⟨t, hw.2.2.1⟩])
    have hl : l.map Fin.val = s :: (r.map Fin.val ++ [t]) := by simp [l]
    rw [← hl] at hn h ⊢
    have ha : l.IsChain (Graph (n, E, s, t, J, K)).Adj :=
      ((List.isChain_map _).mp h).imp fun a b hab => ⟨by
        rintro rfl
        exact hab.elim (fun h => (hw.1.2 _ h).2.2.1 rfl) fun h => (hw.1.2 _ h).2.2.1 rfl, hab⟩
    let p := (SimpleGraph.Walk.ofSupport l (by simp [l]) ha).copy rfl
      (show l.getLast _ = ⟨t, hw.2.2.1⟩ by simp [l])
    have hp : p.support = l := by simp [p]
    exact ⟨⟨p, .mk' (hp ▸ hn.of_map)⟩, congrArg _ hp⟩

-- A walk has one more edge than it has vertices between the first and the last one.
private theorem length_eq {G : SimpleGraph (Fin n)} {u v : Fin n} {p : G.Walk u v} {r : List ℕ}
    (h : p.support.map Fin.val = s :: (r ++ [t])) : p.length = r.length + 1 := by
  simpa using congrArg List.length h

-- If the rows pass the check, then the instance has the required paths.
private theorem sound {C : Rows} (h : check K ((n, E, s, t, J), C)) :
    MaximumLengthBoundedDisjointPathsFeasible (n, E, s, t, J, K) := by
  obtain ⟨hw, hJ, hC, hd, hr⟩ := h
  dsimp only at hJ hC hd hr
  subst hJ
  obtain ⟨hn, hp⟩ := List.nodup_flatten.mp hd
  choose P hP using fun j : Fin C.length =>
    (exists_path_iff hw).mpr ⟨hn _ (C.get_mem j), (hr _ (C.get_mem j)).2⟩
  refine ⟨hw.2.1, hw.2.2.1, P, fun j k h => hC.get_inj_iff.mp ?_, fun j k hne x hj hk => ?_,
    fun j => ?_⟩
  · simpa [h, hP k] using (hP j).symm
  · have hdis : (C.get j).Disjoint (C.get k) :=
      hne.lt_or_gt.elim hp.rel_get_of_lt fun h => (hp.rel_get_of_lt h).symm
    have hj := hP j ▸ List.mem_map_of_mem (f := Fin.val) hj
    have hk := hP k ▸ List.mem_map_of_mem (f := Fin.val) hk
    grind [List.Disjoint]
  · exact (length_eq (hP j)).trans_le (hr _ (C.get_mem j)).1

-- In a well-formed instance with the required paths, the internal vertices of these paths form rows
-- that pass the check, and the encoding of these rows has the stated length.
private theorem complete (hw : WellFormed (n, E, s, t, J, K))
    (hf : MaximumLengthBoundedDisjointPathsFeasible (n, E, s, t, J, K)) :
    ∃ C, check K ((n, E, s, t, J), C) ∧ (bitEncode C).length ≤
      (bitEncode (n, E, s, t, J)).length *
        (2 * (K * (2 * (bitEncode (n, E, s, t, J)).length + 1)) + 1) := by
  obtain ⟨hs, ht, P, hinj, hd, hl⟩ := hf
  have hex (j) : ∃ r, (P j).val.support.map Fin.val = s :: (r ++ [t]) := by
    obtain ⟨_, _, q, hq⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne
      (fun e => hw.2.2.2.1 (congrArg Fin.val e)) (P j).val
    have h := congrArg (List.map Fin.val) q.dropLast_support_concat
    rw [List.map_append] at h
    exact ⟨_, by rw [hq, SimpleGraph.Walk.support_cons, List.map_cons, ← h]; rfl⟩
  choose row hr using hex
  have spec (j) := (exists_path_iff hw).mp ⟨P j, hr j⟩
  have hlen (j) : (row j).length < K := (length_eq (hr j)).symm.trans_le (hl j)
  have hC : check K ((n, E, s, t, J), List.ofFn row) := by
    refine ⟨hw, List.length_ofFn, List.nodup_ofFn.mpr fun j k h => ?_, List.nodup_flatten.mpr
      ⟨List.forall_mem_ofFn_iff.mpr fun j => (spec j).1, List.pairwise_ofFn.mpr
        fun j k h a hj hk => ?_⟩, List.forall_mem_ofFn_iff.mpr fun j => ⟨hlen j, (spec j).2⟩⟩
    · exact hinj (Subtype.ext (SimpleGraph.Walk.ext_support
        (List.map_injective_iff.mpr Fin.val_injective (by rw [hr, hr, h]))))
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (by rw [hr]; simp [hj] : a ∈ (P j).val.support.map _)
      obtain ⟨y, hy, hxy⟩ := List.mem_map.mp (by rw [hr]; simp [hk] :
        x.val ∈ (P k).val.support.map _)
      obtain rfl := Fin.ext hxy
      rcases hd j k h.ne y hx hy with rfl | rfl
      · exact (spec j).2.1 hj
      · exact (spec j).2.2.1 hj
  refine ⟨_, hC, ?_⟩
  -- At most one row is empty, and the entries of the rows are distinct ends of listed edges.
  have h₁ := hC.2.2.2.1.length_le_of_subset (l₂ := E.map Prod.fst ++ E.map Prod.snd) fun a ha => by
    obtain ⟨r, hr, ha⟩ := List.mem_flatten.mp ha
    exact (row_vertex hw (hC.2.2.2.2 r hr).2.2.2 ha).2
  have h₂ := List.length_le_sum_of_one_le (((List.ofFn row).erase []).map List.length) (by
    simp only [List.forall_mem_map, hC.2.2.1.mem_erase_iff]
    exact fun r hr => List.length_pos_iff.mpr hr.1)
  have h₃ := ((List.ofFn row).erase_sublist (a := [])).flatten.length_le
  have h₄ := PolyRaw.length_le_encode_list E
  have h₅ : (List.ofFn row).length ≤ ((List.ofFn row).erase []).length + 1 := by
    rw [List.length_erase]
    split <;> omega
  simp only [List.length_flatten, List.length_append, List.length_map] at h₁ h₂ h₃
  refine (PolyRaw.length_encode_list_le _ (K * (2 * (bitEncode (n, E, s, t, J)).length + 1))
    (List.forall_mem_ofFn_iff.mpr fun j => ?_)).trans (Nat.mul_le_mul_right _ ?_)
  · refine (PolyRaw.length_encode_list_le _ _ fun a ha => ?_).trans
      (Nat.mul_le_mul_right _ (hlen j).le)
    exact (PolyRaw.length_encode_nat_mono (row_vertex hw (spec j).2.2.2 ha).1.le).trans
      (PolyRaw.length_encode_fst_le (n, E, s, t, J))
  · simp only [PolyRaw.length_encode_prod]
    omega

/-- **MAXIMUM LENGTH-BOUNDED DISJOINT PATHS belongs to NP for every fixed `K ≥ 5`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumLengthBoundedDisjointPathsFixedK_mem_NP (K : ℕ) (hK : 5 ≤ K) :
    fixedBoundDec K ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (α := FixedBoundInstance) (β := Rows)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) (polyCanonical_prod cn cp)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) (polyDecodable_prod dn dp)))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (P := fun i => WellFormed (withBound i K) ∧
      MaximumLengthBoundedDisjointPathsFeasible (withBound i K)) (fun x => ?_)
    (polyCheck (by omega : 0 < K))
    (fun i C h => ⟨(of_decide_eq_true h).1, sound (of_decide_eq_true h)⟩)
    (Polynomial.X * (2 * (Polynomial.C K * (2 * Polynomial.X + 1)) + 1)) fun i h => ?_
  · cases h : bitDecode (α := FixedBoundInstance) x <;> simp [fixedBoundDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedK
