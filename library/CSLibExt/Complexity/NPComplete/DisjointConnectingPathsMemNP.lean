/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DisjointConnectingPathsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn

/-!
# DISJOINT CONNECTING PATHS belongs to NP

The certificate lists the vertex sequences in the order of the requested pairs. For each pair
`(s, t)` the verifier checks that its sequence `W` contains both endpoints and that each step
in `s :: W ++ [t]` stays put or follows an edge. This padding makes the step check a comparison
of two lists of equal length. Removing repetitions yields a path using only vertices of `W`.
A single distinctness test on the concatenation of the sequences ensures disjointness.

The verifier never enumerates the vertices. A simple path has at most one vertex plus the number
of endpoint occurrences in the edge list, even when the binary vertex count is very large.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Pairs := List (ℕ × ℕ)

private def steps (E : Pairs) (s t : ℕ) (W : List ℕ) : Bool :=
  ((s :: W).zip (W ++ [t])).all fun z =>
    decide (z.1 = z.2) || E.contains z || E.contains (z.2, z.1)

private def route (E : Pairs) (p : ℕ × ℕ) (W : List ℕ) : Bool :=
  !decide (p.1 = p.2) && W.any (fun a => decide (a = p.1)) &&
    W.any (fun a => decide (a = p.2)) && steps E p.1 p.2 W

private def check (i : DisjointConnectingPathsInstance) (C : List (List ℕ)) : Bool :=
  decide i.2.1.Nodup && (i.2.1.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
    !decide (e.1 = e.2) && !i.2.1.contains (e.2, e.1)) && decide C.flatten.Nodup &&
    C.flatten.all (fun a => decide (a < i.1)) && (decide (i.2.2.length = C.length) &&
      (i.2.2.zip C).all fun z => route i.2.1 z.1 z.2)

/-! ### From padded sequences to paths and back -/

private theorem walk_of_steps {i : DisjointConnectingPathsInstance} (u v : Fin i.1)
    (W : List ℕ) (hb : ∀ x ∈ W, x < i.1) (hs : steps i.2.1 u v W = true) :
    ∃ q : (Graph i).Walk u v, ∀ x ∈ q.support, x.val ∈ u.val :: W ++ [v.val] := by
  induction W generalizing u with
  | nil =>
    have hs : (u.val = v.val ∨ (u.val, v.val) ∈ i.2.1) ∨ (v.val, u.val) ∈ i.2.1 := by
      simpa [steps] using hs
    by_cases huv : u = v
    · subst u; exact ⟨.nil, by simp⟩
    have hadj : (Graph i).Adj u v := by
      refine ⟨huv, ?_⟩
      rcases hs with (h | h) | h
      · exact (huv (Fin.ext h)).elim
      · exact Or.inl h
      · exact Or.inr h
    refine ⟨.cons hadj .nil, fun x hx => ?_⟩
    change x ∈ [u, v] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp
  | cons a W ih =>
    let w : Fin i.1 := ⟨a, hb a (by simp)⟩
    simp only [steps, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hs
    obtain ⟨q, hq⟩ := ih w (fun x hx => hb x (by simp [hx])) hs.2
    by_cases huw : u = w
    · subst u
      exact ⟨q, fun x hx => List.mem_cons_of_mem _ (hq x hx)⟩
    have hadj : (Graph i).Adj u w := by
      refine ⟨huw, ?_⟩
      rcases hs.1 with (h | h) | h
      · exact (huw (Fin.ext h)).elim
      · exact Or.inl h
      · exact Or.inr h
    refine ⟨.cons hadj q, fun x hx => ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · exact List.mem_cons_of_mem _ (hq x hx)

private theorem steps_support {i : DisjointConnectingPathsInstance} {u v : Fin i.1}
    (q : (Graph i).Walk u v) : steps i.2.1 u v (q.support.map Fin.val) = true := by
  suffices ∀ a : Fin i.1, a = u ∨ (Graph i).Adj a u →
      steps i.2.1 a v (q.support.map Fin.val) = true from this u (Or.inl rfl)
  induction q with
  | nil =>
    rintro a (rfl | ⟨-, h⟩)
    · simp [steps]
    · simp [steps]; tauto
  | cons h q ih =>
    intro a ha
    have ht := ih _ (Or.inr h)
    simp only [steps, SimpleGraph.Walk.support_cons, List.map_cons, List.cons_append,
      List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem]
    refine ⟨?_, ht⟩
    rcases ha with rfl | ⟨-, h'⟩
    · exact Or.inl (Or.inl rfl)
    · exact h'.imp_left Or.inr

private theorem check_sound {i : DisjointConnectingPathsInstance} {C : List (List ℕ)}
    (h : check i C = true) : WellFormed i ∧ DisjointConnectingPathsFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.contains_iff_mem, and_assoc] at h
  obtain ⟨he, ha, hnd, hb, hl, hr⟩ := h
  let W (j : Fin i.2.2.length) := C[j.val]'(hl ▸ j.isLt)
  have hd (j l : Fin i.2.2.length) (hne : j ≠ l) : (W j).Disjoint (W l) := by
    have hp := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hnd).2
    rcases lt_or_gt_of_ne hne with hj | hj
    · exact hp j l (hl ▸ j.isLt) (hl ▸ l.isLt) hj
    · exact (hp l j (hl ▸ l.isLt) (hl ▸ j.isLt) hj).symm
  have hR (j : Fin i.2.2.length) :
      (i.2.2.get j).1 ≠ (i.2.2.get j).2 ∧ (i.2.2.get j).1 ∈ W j ∧
      (i.2.2.get j).2 ∈ W j ∧ steps i.2.1 (i.2.2.get j).1 (i.2.2.get j).2 (W j) = true := by
    have hj : j.val < (i.2.2.zip C).length := by simp [List.length_zip, ← hl]
    have hh := hr _ (List.getElem_mem hj)
    rw [List.getElem_zip] at hh
    simpa [route, and_assoc, W] using hh
  have hB (j : Fin i.2.2.length) (x : ℕ) (hx : x ∈ W j) : x < i.1 :=
    hb x (List.mem_flatten.mpr ⟨W j, List.getElem_mem _, hx⟩)
  have hP (j : Fin i.2.2.length) :
      ∃ p : (u : Fin i.1) × (v : Fin i.1) × (Graph i).Walk u v,
        (p.1.val = (i.2.2.get j).1 ∧ p.2.1.val = (i.2.2.get j).2 ∧ p.2.2.IsPath) ∧
        ∀ x ∈ p.2.2.support, x.val ∈ W j := by
    obtain ⟨-, hs, ht, hstep⟩ := hR j
    let u : Fin i.1 := ⟨_, hB j _ hs⟩
    let v : Fin i.1 := ⟨_, hB j _ ht⟩
    obtain ⟨q, hq⟩ := walk_of_steps (i := i) u v (W j) (hB j) hstep
    refine ⟨⟨u, v, q.toPath.val⟩, ⟨rfl, rfl, q.toPath.property⟩, fun x hx => ?_⟩
    have := hq x (q.support_toPath_subset_support hx)
    simp only [List.mem_cons, List.mem_append, u, v] at this
    grind
  choose paths hp using hP
  refine ⟨⟨⟨he, ha⟩, ?_, List.nodup_flatMap.mpr ⟨?_, ?_⟩⟩, paths, fun j => (hp j).1, ?_⟩
  · intro p hmem
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hmem
    exact ⟨hB j _ (hR j).2.1, hB j _ (hR j).2.2.1⟩
  · intro p hmem
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hmem
    simpa using (hR j).1
  · rw [List.pairwise_iff_get]
    intro j l hjl
    have hsub (k : Fin i.2.2.length) : [(i.2.2.get k).1, (i.2.2.get k).2] ⊆ W k := by
      simpa using And.intro (hR k).2.1 (hR k).2.2.1
    exact fun _ hx hy => hd j l hjl.ne (hsub j hx) (hsub l hy)
  · exact fun j l hne x hx hy => hd j l hne ((hp j).2 x hx) ((hp l).2 x hy)

private theorem support_bound {i : DisjointConnectingPathsInstance} {u v : Fin i.1}
    {q : (Graph i).Walk u v} (hq : q.IsPath) :
    (q.support.map Fin.val).length ≤ 2 * i.2.1.length + 1 := by
  let L := u.val :: (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd)
  have hs : ∀ x ∈ q.support, x.val ∈ L := by
    refine q.isChain_adj_support.induction (fun x => x.val ∈ L) _ ?_ ?_
    · rintro a b ⟨-, h | h⟩ _
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩))
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))
    · intro _; simp [L]
  have hsub : q.support.map Fin.val ⊆ L := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hs a ha
  simpa [L, two_mul] using ((hq.support_nodup.map Fin.val_injective).subperm hsub).length_le

private theorem check_complete {i : DisjointConnectingPathsInstance} (hw : WellFormed i)
    (hf : DisjointConnectingPathsFeasible i) :
    ∃ C : List (List ℕ), check i C = true ∧ C.length = i.2.2.length ∧
      ∀ W ∈ C, W.length ≤ 2 * i.2.1.length + 1 ∧ ∀ a ∈ W, a < i.1 := by
  obtain ⟨paths, hp, hd⟩ := hf
  let W (j : Fin i.2.2.length) := (paths j).2.2.support.map Fin.val
  have hB (L) (hL : L ∈ List.ofFn W) : L.length ≤ 2 * i.2.1.length + 1 ∧ ∀ a ∈ L, a < i.1 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hL
    refine ⟨support_bound (hp j).2.2, fun a ha => ?_⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    exact x.isLt
  refine ⟨List.ofFn W, ?_, List.length_ofFn, hB⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.contains_iff_mem, and_assoc]
  refine ⟨hw.1.1, hw.1.2, List.nodup_flatten.mpr ⟨?_, ?_⟩, ?_, List.length_ofFn.symm, ?_⟩
  · intro L hL
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hL
    exact (hp j).2.2.support_nodup.map Fin.val_injective
  · exact List.pairwise_ofFn.mpr fun j l hjl => List.disjoint_map Fin.val_injective (hd j l hjl.ne)
  · intro a ha
    obtain ⟨L, hL, ha⟩ := List.mem_flatten.mp ha
    exact (hB L hL).2 a ha
  · intro z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hk' : k < i.2.2.length := by simpa [List.length_zip] using hk
    let j : Fin i.2.2.length := ⟨k, hk'⟩
    rw [List.getElem_zip, List.getElem_ofFn]
    change route i.2.1 (i.2.2.get j) (W j) = true
    have hne := (List.nodup_flatMap.mp hw.2.2).1 _ (List.get_mem i.2.2 j)
    have hs : (i.2.2.get j).1 ≠ (i.2.2.get j).2 := by simpa using hne
    simp only [route, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hs, ⟨_, List.mem_map_of_mem (paths j).2.2.start_mem_support, (hp j).1⟩⟩,
      ⟨_, List.mem_map_of_mem (paths j).2.2.end_mem_support, (hp j).2.1⟩⟩, ?_⟩
    rw [← (hp j).1, ← (hp j).2.1]
    exact steps_support (paths j).2.2

/-! ### Polynomial time and certificate size -/

attribute [local fun_prop] PolyRaw.zip in
private theorem polyCheck :
    PolyRaw (fun z : DisjointConnectingPathsInstance × List (List ℕ) => check z.1 z.2) := by
  simp only [check, route, steps, ← List.dedup_eq_self, List.contains_eq_mem]
  fun_prop

open PolyRaw in
private theorem certificate_bound {i : DisjointConnectingPathsInstance} {C : List (List ℕ)}
    (hl : C.length = i.2.2.length)
    (hb : ∀ W ∈ C, W.length ≤ 2 * i.2.1.length + 1 ∧ ∀ a ∈ W, a < i.1) :
    (bitEncode C).length ≤ (bitEncode i).length * (2 * (2 * (bitEncode i).length + 1) ^ 2 + 1) := by
  let n := (bitEncode i).length
  have hs := length_encode_snd_le i
  have he : i.2.1.length ≤ n :=
    (length_le_encode_list _).trans ((length_encode_fst_le i.2).trans hs)
  have hk : C.length ≤ n := by
    rw [hl]
    exact (length_le_encode_list _).trans ((length_encode_snd_le i.2).trans hs)
  -- Each sequence in C has at most 2n + 1 entries, each taking at most 2n + 1 bits with framing.
  have hW (W) (h : W ∈ C) : (bitEncode W).length ≤ (2 * n + 1) ^ 2 := by
    obtain ⟨hlen, hval⟩ := hb W h
    rw [sq]
    refine (length_encode_list_le W n ?_).trans (Nat.mul_le_mul_right _ ?_)
    · exact fun a ha => (length_encode_nat_mono (hval a ha).le).trans (length_encode_fst_le i)
    · exact hlen.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 he) 1)
  exact (length_encode_list_le C _ hW).trans (Nat.mul_le_mul_right _ hk)

/-- **DISJOINT CONNECTING PATHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem disjointConnectingPaths_mem_NP :
    disjointConnectingPathsDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DisjointConnectingPathsFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd hd))
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    ?_ polyCheck (fun _ _ => check_sound) (Polynomial.X * (2 * (2 * Polynomial.X + 1) ^ 2 + 1)) ?_
  · intro x
    cases hx : bitDecode (α := DisjointConnectingPathsInstance) x <;>
      simp [disjointConnectingPathsDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨C, hC, hl, hb⟩ := check_complete hw hf
    exact ⟨C, hC, by simpa using certificate_bound (i := i) hl hb⟩

end MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths
