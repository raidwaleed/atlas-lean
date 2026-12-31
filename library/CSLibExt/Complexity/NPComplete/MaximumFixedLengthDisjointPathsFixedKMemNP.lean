/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedKDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MAXIMUM FIXED-LENGTH DISJOINT PATHS with fixed `K ≥ 4` belongs to NP

A certificate lists the internal vertices of each path in traversal order. After excluding the
endpoints from each row, one multiplicity check on the flattened list enforces both simplicity
and internal disjointness. Every row is nonempty, so disjointness also makes the paths distinct.
For a yes-instance, the certificate built from the paths flattens to a list of distinct endpoints
of listed edges. That list has at most twice as many entries as the edge list, even when the binary
vertex count is large.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedK

open MetaMathlibExt BitstringEncoding
open MaximumFixedLengthDisjointPaths
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan

public abbrev Rows := List (List ℕ)
public abbrev Bits := List Bool

/-! ### The check on decoded values -/

-- Each row lists the internal vertices of one path. Zipping the row with a copy offset by one
-- vertex gives the pairs of consecutive vertices. Each pair must be a listed edge in one of the two
-- orientations.
private def Check (K : ℕ) (i : FixedLengthInstance) (C : Rows) : Prop :=
  WellFormed (withLength i K) ∧ C.length = i.2.2.2.2 ∧ C.flatten.Nodup ∧
    ∀ r ∈ C, r.length = K - 1 ∧ i.2.2.1 ∉ r ∧ i.2.2.2.1 ∉ r ∧
      ∀ e ∈ (i.2.2.1 :: r).zip (r ++ [i.2.2.2.1]), e ∈ i.2.1 ∨ (e.2, e.1) ∈ i.2.1

private instance instDecidableWellFormed (i : MaximumFixedLengthDisjointPathsInstance) :
    Decidable (WellFormed i) := by
  unfold WellFormed
  infer_instance

private instance instDecidableCheck (K : ℕ) (i : FixedLengthInstance) (C : Rows) :
    Decidable (Check K i C) := by
  unfold Check
  infer_instance

/-! ### From rows to paths and back -/

-- In a well-formed instance, if listed edges join the consecutive entries of `u`, the row `r` and
-- `v`, then some walk from `u` to `v` visits exactly these vertices in this order.
private theorem walk_of_row {i : MaximumFixedLengthDisjointPathsInstance} (hw : WellFormed i)
    {u v : Fin i.1} {r : List ℕ}
    (h : ∀ e ∈ (u.val :: r).zip (r ++ [v.val]), e ∈ i.2.1 ∨ (e.2, e.1) ∈ i.2.1) :
    ∃ p : (Graph i).Walk u v, p.support.map Fin.val = u.val :: (r ++ [v.val]) := by
  have adj {a : Fin i.1} {b : ℕ} (he : (a.val, b) ∈ i.2.1 ∨ (b, a.val) ∈ i.2.1) :
      ∃ hb : b < i.1, (Graph i).Adj a ⟨b, hb⟩ := by
    have hb : b < i.1 ∧ a.val ≠ b :=
      he.elim (fun h => by grind [hw.1.2 _ h]) fun h => by grind [hw.1.2 _ h]
    exact ⟨hb.1, fun e => hb.2 (congrArg Fin.val e), he⟩
  induction r generalizing u with
  | nil => exact ⟨.cons (adj (h _ (by simp))).2 .nil, rfl⟩
  | cons a r ih =>
    rw [List.cons_append, List.zip_cons_cons, List.forall_mem_cons] at h
    obtain ⟨ha, hadj⟩ := adj h.1
    obtain ⟨p, hp⟩ := ih (u := ⟨a, ha⟩) h.2
    exact ⟨.cons hadj p, by simp [hp]⟩

-- Let a walk between two distinct vertices visit its first vertex, the row `r` and its last vertex,
-- in this order. For `0 < K`, it is a path with `K` edges if and only if `r` consists of `K - 1`
-- distinct vertices other than the two ends.
private theorem isPath_iff {n K : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} {p : G.Walk u v}
    {r : List ℕ} (huv : u ≠ v) (hK : 0 < K)
    (h : p.support.map Fin.val = u.val :: (r ++ [v.val])) :
    p.IsPath ∧ p.length = K ↔ r.Nodup ∧ r.length = K - 1 ∧ u.val ∉ r ∧ v.val ∉ r := by
  have hl := congrArg List.length h
  simp only [List.length_map, SimpleGraph.Walk.length_support, List.length_cons,
    List.length_append, List.length_nil] at hl
  rw [SimpleGraph.Walk.isPath_def, ← List.nodup_map_iff Fin.val_injective, h]
  have : u.val ≠ v.val := fun e => huv (Fin.ext e)
  grind

-- For `4 ≤ K`, rows that pass the check give a well-formed instance and the required paths.
private theorem sound {n s t J K : ℕ} {E : List (ℕ × ℕ)} (hK : 4 ≤ K) {C : Rows}
    (h : Check K (n, E, s, t, J) C) :
    WellFormed (n, E, s, t, J, K) ∧
      MaximumFixedLengthDisjointPathsFeasible (n, E, s, t, J, K) := by
  obtain ⟨hw, rfl, hd, hC⟩ := h
  obtain ⟨hn, hp⟩ := List.nodup_flatten.mp hd
  obtain ⟨-, hs, ht, hst, -⟩ := id hw
  choose P hP using fun j : Fin C.length =>
    walk_of_row hw (u := ⟨s, hs⟩) (v := ⟨t, ht⟩) (hC _ (C.get_mem j)).2.2.2
  have hi (j) : (P j).support.tail.dropLast.map Fin.val = C.get j := by
    rw [List.map_dropLast, List.map_tail, hP, List.tail_cons, List.dropLast_concat]
  have disj : Pairwise fun j k => SimpleGraph.InternallyDisjoint (P j) (P k) := fun j k hne =>
    List.Disjoint.of_map (f := Fin.val) (by
      rw [hi, hi]
      exact hne.lt_or_gt.elim hp.rel_get_of_lt fun h => (hp.rel_get_of_lt h).symm)
  refine ⟨hw, hs, ht, P, fun j k hjk => by_contra fun hne => ?_, fun j => ?_, disj⟩
  · have hl := (hC _ (C.get_mem j)).1
    rw [← hi, List.length_map] at hl
    have hm := List.head_mem (l := (P j).support.tail.dropLast) (List.length_pos_iff.mp (by omega))
    exact disj hne hm (hjk ▸ hm)
  · obtain ⟨h₁, h₂, h₃, -⟩ := hC _ (C.get_mem j)
    exact (isPath_iff (K := K) (fun e => hst (congrArg Fin.val e)) (by omega) (hP j)).mpr
      ⟨hn _ (C.get_mem j), h₁, h₂, h₃⟩

-- For `4 ≤ K` and a well-formed feasible instance, the lists of internal vertices of the paths pass
-- the check, and their encoding has the stated length.
private theorem complete {n s t J K : ℕ} {E : List (ℕ × ℕ)} (hK : 4 ≤ K)
    (hw : WellFormed (n, E, s, t, J, K))
    (hf : MaximumFixedLengthDisjointPathsFeasible (n, E, s, t, J, K)) :
    ∃ C, Check K (n, E, s, t, J) C ∧ (bitEncode C).length ≤
      (bitEncode (n, E, s, t, J)).length *
        (2 * (K * (2 * (bitEncode (n, E, s, t, J)).length + 1)) + 1) := by
  obtain ⟨hs, ht, P, -, hp, hd⟩ := hf
  have hne : (⟨s, hs⟩ : Fin n) ≠ ⟨t, ht⟩ := fun e => hw.2.2.2.1 (congrArg Fin.val e)
  let row (j : Fin J) := (P j).support.tail.dropLast.map Fin.val
  have hr (j) : (P j).support.map Fin.val = s :: (row j ++ [t]) := by
    obtain ⟨_, _, q, hq⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne (P j)
    have h := congrArg (List.map Fin.val) (SimpleGraph.Walk.dropLast_support_concat q)
    rw [List.map_append] at h
    simp only [row, hq, SimpleGraph.Walk.support_cons, List.tail_cons, List.map_cons, ← h]
    rfl
  have spec (j) := (isPath_iff (K := K) hne (by omega) (hr j)).mp (hp j)
  have hC : Check K (n, E, s, t, J) (List.ofFn row) := by
    refine ⟨hw, List.length_ofFn, List.nodup_flatten.mpr ⟨?_, ?_⟩, ?_⟩
    · exact List.forall_mem_ofFn_iff.mpr fun j => (spec j).1
    · exact List.pairwise_ofFn.mpr fun _ _ h => List.disjoint_map Fin.val_injective (hd h.ne)
    · refine List.forall_mem_ofFn_iff.mpr fun j =>
        ⟨(spec j).2.1, (spec j).2.2.1, (spec j).2.2.2, ?_⟩
      have h := List.isChain_map_of_isChain (S := fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) Fin.val
        (fun _ _ h => h.2) (P j).isChain_adj_support
      rw [hr, ← List.cons_append, List.isChain_cons_append_singleton_iff_forall₂,
        List.forall₂_iff_zip] at h
      exact fun e he => h.2 he
  refine ⟨_, hC, ?_⟩
  have sub : (List.ofFn row).flatten ⊆ E.map Prod.fst ++ E.map Prod.snd := by
    intro a ha
    obtain ⟨r, hr, ha⟩ := List.mem_flatten.mp ha
    have hm : a ∈ ((s :: r).zip (r ++ [t])).map Prod.snd := by
      rw [List.map_snd_zip (by simp)]
      exact List.mem_append_left _ ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    have := (hC.2.2.2 r hr).2.2.2 e he
    grind
  have h₁ := hC.2.2.1.length_le_of_subset sub
  have h₂ := List.length_le_sum_of_one_le ((List.ofFn row).map List.length) (by
    simp only [List.forall_mem_map, List.forall_mem_ofFn_iff, (spec _).2.1]
    omega)
  have h₃ := PolyRaw.length_le_encode_list E
  simp only [List.length_flatten, List.length_append, List.length_map] at h₁ h₂
  refine (PolyRaw.length_encode_list_le _ (K * (2 * (bitEncode (n, E, s, t, J)).length + 1))
    (List.forall_mem_ofFn_iff.mpr fun j => ?_)).trans (Nat.mul_le_mul_right _ ?_)
  · refine (PolyRaw.length_encode_list_le _ (bitEncode n).length ?_).trans (Nat.mul_le_mul ?_ ?_)
    · exact List.forall_mem_map.mpr fun v _ => PolyRaw.length_encode_nat_mono v.isLt.le
    · have := (spec j).2.1
      omega
    · have := PolyRaw.length_encode_fst_le (n, E, s, t, J)
      dsimp only at this
      omega
  · simp only [PolyRaw.length_encode_prod]
    omega

/-! ### Decoding a flattened list of rows -/

public theorem join_codes {p q : Bits} {r l : List ℕ} (hp : bitDecode p = some r)
    (hq : bitDecode q = some l) : bitDecode (p ++ q) = some (r ++ l) := by
  rw [decode_list_nat] at hp hq ⊢
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨qs, hqs, rfl⟩ := Option.map_eq_some_iff.mp hq
  rw [blocks_decode_sound hps, blocks_decode_sound hqs, ← List.flatten_append,
    ← List.map_append, undelimitBlocks_flatten_delimit, Option.map_some, List.map_append]

public theorem flatten_decode {w : Bits} {C : Rows} (h : bitDecode w = some C) :
    bitDecode (unframeBits w) = some C.flatten := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some C at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hps, unframeBits]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hps hm
  induction hf with
  | nil =>
    rw [List.map_nil, List.flatten_nil, blocks_nil]
    rfl
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.flatten_cons, blocks_frame, List.nil_append]
    exact join_codes (by simpa using h₁) ih

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyCheck (K : ℕ) : PolyRaw fun q : FixedLengthInstance × Rows =>
    decide (Check K q.1 q.2) := by
  simp only [Check, Bool.decide_and]
  simp only [WellFormed, ← List.dedup_eq_self, ne_eq, Bool.decide_and, Bool.decide_or, decide_not,
    List.decide_forall_mem]
  fun_prop

/-- **MAXIMUM FIXED-LENGTH DISJOINT PATHS belongs to NP for every fixed `K ≥ 4`.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumFixedLengthDisjointPathsFixedK_mem_NP (K : ℕ) (hK : 4 ≤ K) :
    fixedLengthDec K ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (α := FixedLengthInstance) (β := Rows)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cp) (polyCanonical_prod cn cp)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dp) (polyDecodable_prod dn dp)))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (P := fun i => WellFormed (withLength i K) ∧
      MaximumFixedLengthDisjointPathsFeasible (withLength i K)) (fun x => ?_) (polyCheck K)
    (fun _ _ h => sound hK (of_decide_eq_true h))
    (Polynomial.X * (2 * (Polynomial.C K * (2 * Polynomial.X + 1)) + 1)) fun i h => ?_
  · cases h : bitDecode (α := FixedLengthInstance) x <;> simp [fixedLengthDec, h]
  · simpa using complete hK h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedK
