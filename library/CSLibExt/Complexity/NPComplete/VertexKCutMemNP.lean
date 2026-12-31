/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VertexKCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# VERTEX K-CUT belongs to NP

A certificate for an instance `(n, E, P, w, K)` is a list `c` of natural numbers that labels the
vertices: the label of `v` is the entry of `c` at position `v`, or `0` if there is none. The
vertices `v < n` of label `0` form the cut `C`. The check `accept` asks that the instance is well
formed, that `C` has weight at most `K`, that every edge has an end of label `0` or two ends with
equal labels, and that the two vertices of every pair have different nonzero labels.

* `accept_iff`: the Boolean program `accept` tests exactly these conditions.
* `polyAccept`: `accept` is a raw polynomial-time map on decoded values.
* `vertexKCut_mem_NP`: VERTEX K-CUT belongs to NP. If `accept` holds, then `C` is a vertex k-cut of
  weight at most `K`, because labels stay equal along every path that avoids `C`. Conversely, for a
  well-formed instance with a vertex k-cut `C` of weight at most `K`, `accept` holds for the list of
  length `n` that gives label `0` to the vertices of `C` and labels every other vertex by one plus a
  chosen vertex of its connected component in the graph without `C`. If the canonical encoding of
  the instance has length `m`, then that of this list has length at most `m (2 m + 1)`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.VertexKCut

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The check of a list `c` of labels against a decoded instance `(n, E, P, W, K)`. -/
private def accept (z : VertexKCutInstance × List ℕ) : Bool :=
  let ((n, E, P, W, K), c) := z
  let label := fun v => c.getD v 0
  decide (E.dedup = E) &&
  (E.all fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
    !decide ((e.2, e.1) ∈ E)) &&
  (P.all fun p => decide (p.1 < n) && decide (p.2 < n)) &&
  decide (W.length = n) && decide (0 < K) &&
  decide (((List.range W.length).map fun v => if label v = 0 then W.getD v 0 else 0).sum ≤ K) &&
  (E.all fun e => decide (label e.1 = 0) || decide (label e.2 = 0) ||
    decide (label e.1 = label e.2)) &&
  P.all fun p => !decide (label p.1 = 0) && !decide (label p.2 = 0) &&
    !decide (label p.1 = label p.2)

private theorem adj_iff {i : VertexKCutInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The check accepts exactly when the instance is well formed, the vertices of label `0` have
weight at most `K`, every edge has an end of label `0` or two ends with equal labels, and the two
vertices of every pair have different nonzero labels. -/
private theorem accept_iff {n K : ℕ} {E P : List (ℕ × ℕ)} {W c : List ℕ} :
    accept ((n, E, P, W, K), c) = true ↔ WellFormed (n, E, P, W, K) ∧
      (∑ v : Fin n, if c.getD v 0 = 0 then W.getD v 0 else 0) ≤ K ∧
      (∀ e ∈ E, c.getD e.1 0 = 0 ∨ c.getD e.2 0 = 0 ∨ c.getD e.1 0 = c.getD e.2 0) ∧
      ∀ p ∈ P, c.getD p.1 0 ≠ 0 ∧ c.getD p.2 0 ≠ 0 ∧ c.getD p.1 0 ≠ c.getD p.2 0 := by
  by_cases hn : W.length = n
  · subst hn
    have hs : ((List.range W.length).map fun v => if c.getD v 0 = 0 then W.getD v 0 else 0).sum =
        ∑ v : Fin W.length, if c.getD v 0 = 0 then W.getD v 0 else 0 := Finset.sum_range _
    simp only [accept, hs, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, List.dedup_eq_self, and_assoc,
      or_assoc, ne_eq]
  · simp [accept, WellFormed, hn]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyAccept : PolyRaw accept := by
  unfold accept
  dsimp only
  fun_prop

/-- **VERTEX K-CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem vertexKCut_mem_NP :
    vertexKCutDec ∈ Cslib.Complexity.NP := by
  classical
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod c c)
  have dp := polyDecodable_list (polyDecodable_prod d d)
  open Polynomial in
    refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ VertexKCutFeasible i)
      (polyCanonical_prod c (polyCanonical_prod cp
        (polyCanonical_prod cp (polyCanonical_prod (polyCanonical_list c) c))))
      (polyDecodable_prod d (polyDecodable_prod dp
        (polyDecodable_prod dp (polyDecodable_prod (polyDecodable_list d) d))))
      (polyCanonical_list c) (polyDecodable_list d) (fun x => ?_) polyAccept ?_
      (X * (2 * X + 1)) ?_
  · cases h : bitDecode (α := VertexKCutInstance) x <;> simp [vertexKCutDec, h]
  · rintro ⟨n, E, P, W, K⟩ c h
    obtain ⟨hw, hK, hE, hP⟩ := accept_iff.1 h
    refine ⟨hw, Finset.univ.filter fun v => c.getD (v : ℕ) 0 = 0, fun v hv p hp => ?_,
      (Finset.sum_filter _ _).trans_le hK, fun p hp hs ht hsC htC ⟨w⟩ => (hP p hp).2.2 ?_⟩
    · have hv := (Finset.mem_filter.1 hv).2
      exact ⟨fun h => (hP p hp).1 (h ▸ hv), fun h => (hP p hp).2.1 (h ▸ hv)⟩
    -- Labels agree along every path that avoids the vertices of label `0`.
    suffices h : ∀ a b, ((Graph (n, E, P, W, K)).induce
        ((Finset.univ.filter fun v : Fin n => c.getD (v : ℕ) 0 = 0 : Finset (Fin n)) :
          Set (Fin n))ᶜ).Walk a b → c.getD (a.1 : ℕ) 0 = c.getD (b.1 : ℕ) 0 from h _ _ w
    intro a b w
    induction w with
    | nil => rfl
    | @cons u v _ hadj _ ih =>
      refine Eq.trans ?_ ih
      have hu : c.getD (u.1 : ℕ) 0 ≠ 0 := by simpa using u.2
      have hv : c.getD (v.1 : ℕ) 0 ≠ 0 := by simpa using v.2
      rcases (adj_iff.1 (SimpleGraph.comap_adj.1 hadj)).2 with he | he
      · exact ((hE _ he).resolve_left hu).resolve_left hv
      · exact (((hE _ he).resolve_left hv).resolve_left hu).symm
  · rintro ⟨n, E, P, W, K⟩ ⟨hw, C, hC, hsum, hcut⟩
    -- Label a vertex outside `C` by one plus a chosen vertex of its component, and `C` by `0`.
    let f : Fin n → ℕ := fun v => if h : v ∈ ((C : Set (Fin n))ᶜ) then
      ((((Graph (n, E, P, W, K)).induce _).connectedComponentMk ⟨v, h⟩).out.1 : ℕ) + 1 else 0
    have hf (v : Fin n) : (List.ofFn f).getD (v : ℕ) 0 = f v := by simp
    have h0 (v : Fin n) : f v = 0 ↔ v ∈ C := by simp [f]
    have h1 {u v : Fin n} (hu : u ∈ ((C : Set (Fin n))ᶜ)) (hv : v ∈ ((C : Set (Fin n))ᶜ)) :
        f u = f v ↔ ((Graph (n, E, P, W, K)).induce _).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      simp only [f, hu, hv, dite_eq_left, Nat.add_right_cancel_iff, Fin.val_inj, Subtype.val_inj]
      exact (Function.LeftInverse.injective Quot.out_eq).eq_iff.trans
        SimpleGraph.ConnectedComponent.eq
    refine ⟨List.ofFn f, accept_iff.2 ⟨hw, ?_, fun e he => ?_, fun p hp => ?_⟩, ?_⟩
    · simpa [hf, h0, ← Finset.sum_filter] using hsum
    · obtain ⟨hu, hv, hne, -⟩ := hw.1.2 e he
      rw [hf ⟨_, hu⟩, hf ⟨_, hv⟩, h0, h0]
      by_cases huC : ⟨e.1, hu⟩ ∈ C
      · exact .inl huC
      by_cases hvC : ⟨e.2, hv⟩ ∈ C
      · exact .inr (.inl hvC)
      exact .inr (.inr ((h1 huC hvC).2 (SimpleGraph.Adj.reachable
        (adj_iff.2 ⟨fun h => hne (congrArg Fin.val h), .inl he⟩))))
    · obtain ⟨hs, ht⟩ := hw.2.1 p hp
      have hsC : (⟨p.1, hs⟩ : Fin n) ∉ C := fun h => (hC _ h p hp).1 rfl
      have htC : (⟨p.2, ht⟩ : Fin n) ∉ C := fun h => (hC _ h p hp).2 rfl
      rw [hf ⟨_, hs⟩, hf ⟨_, ht⟩, ne_eq, ne_eq, ne_eq, h0, h0, h1 hsC htC]
      exact ⟨hsC, htC, hcut p hp hs ht hsC htC⟩
    · have hn : n ≤ (bitEncode W).length :=
        hw.2.2.1.symm.trans_le (PolyRaw.length_le_encode_list W)
      have hl := PolyRaw.length_encode_list_le (List.ofFn f) _ fun a ha => by
        obtain ⟨v, rfl⟩ := List.mem_ofFn.1 ha
        refine (PolyRaw.length_encode_nat_mono (b := n) ?_).trans
          (PolyRaw.length_encode_fst_le (n, E, P, W, K))
        dsimp only [f]
        split_ifs
        exacts [Fin.isLt _, Nat.zero_le _]
      rw [List.length_ofFn] at hl
      simpa using hl.trans (Nat.mul_le_mul_right _ (hn.trans (by
        simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
        omega)))

end MetaMathlibExt.Complexity.NPComplete.VertexKCut
