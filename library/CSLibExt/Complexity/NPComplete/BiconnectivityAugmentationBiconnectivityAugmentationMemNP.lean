/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BiconnectivityAugmentationDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# Biconnectivity augmentation belongs to NP

* `biconnectivityAugmentation_mem_NP` certifies the budget and biconnectivity using
  a list of added edges. The verifier searches the augmented graph before and after
  the deletion of each vertex.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BiconnectivityAugmentation

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

section Helpers

open Cslib.Complexity.Karp (edgeGraph)

private abbrev Instance := BiconnectivityAugmentationInstance
private abbrev Pairs := List (ℕ × ℕ)

/-- An instance and a list of added edges pass the test when the instance is well formed, every
added edge joins two distinct vertices, their total weight is within the bound, and adding them
makes the graph biconnected. -/
private def Accepts (i : Instance) (A : Pairs) : Prop :=
  WellFormed i ∧ (∀ e ∈ A, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2) ∧
    (A.map fun e => weight i.2.2.1 e.1 e.2).sum ≤ i.2.2.2 ∧
    (edgeGraph i.1 (i.2.1 ++ A)).IsVertexConnected 2

/-! ### Biconnectivity by repeated search -/

/-- One round of a search that avoids `d`: the numbers below `m` other than `d` that belong to `S`
or are joined to an element of `S` by a pair of `es`, in either order. -/
private def grow (m d : ℕ) (es : Pairs) (S : List ℕ) : List ℕ :=
  (List.range m).filter fun v => !decide (v = d) &&
    S.any fun u => decide (u = v) || decide ((u, v) ∈ es) || decide ((v, u) ∈ es)

private theorem connected_iff {n d : ℕ} {es : Pairs} {U : Set (Fin n)} (hn : 2 < n)
    (hU : ∀ v, v ∈ U ↔ v.val ≠ d) : ((edgeGraph n es).induce U).Connected ↔
      ∀ u < n, ∀ v < n, u ≠ d → v ≠ d → v ∈ (grow n d es)^[n] [u] := by
  classical
  let G := (edgeGraph n es).induce U
  have adj (u v : U) : G.Adj u v ↔
      u ≠ v ∧ ((u.val.val, v.val.val) ∈ es ∨ (v.val.val, u.val.val) ∈ es) := by
    simp [G, edgeGraph, SimpleGraph.fromRel_adj, Subtype.ext_iff]
  have mem (S : List ℕ) (v : ℕ) : v ∈ grow n d es S ↔
      v < n ∧ v ≠ d ∧ ∃ u ∈ S, u = v ∨ (u, v) ∈ es ∨ (v, u) ∈ es := by
    simp [grow, or_assoc]
  constructor
  · intro h u hu v hv hud hvd
    let r : U := ⟨⟨u, hu⟩, (hU _).mpr hud⟩
    have go (k : ℕ) : ∀ w : U, G.dist r w ≤ k → w.val.val ∈ (grow n d es)^[k] [u] := by
      induction k with
      | zero =>
        intro w hw
        obtain rfl : r = w := h.dist_eq_zero_iff.mp (Nat.le_zero.mp hw)
        exact List.mem_singleton_self _
      | succ k ih =>
        intro w hw
        rw [Function.iterate_succ_apply', mem]
        refine ⟨w.val.isLt, (hU _).mp w.property, ?_⟩
        by_cases he : w = r
        · exact ⟨w, ih w (by simp [he]), .inl rfl⟩
        · obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent h he
          exact ⟨p, ih p (Nat.le_of_succ_le_succ (hd.trans_le hw)),
            .inr ((adj w p).mp hp).2.symm⟩
    obtain ⟨p, hp, he⟩ := h.exists_path_of_dist r ⟨⟨v, hv⟩, (hU _).mpr hvd⟩
    have hcard : Fintype.card U ≤ n := by
      simpa using Fintype.card_le_of_injective (Subtype.val : U → Fin n) Subtype.val_injective
    exact go n _ (he.symm.trans_le (hp.length_lt.le.trans hcard))
  · intro h
    have go (r : U) (k : ℕ) : ∀ v ∈ (grow n d es)^[k] [r.val.val],
        ∃ w : U, w.val.val = v ∧ G.Reachable r w := by
      induction k with
      | zero => exact fun v hv => ⟨r, (List.mem_singleton.mp hv).symm, .rfl⟩
      | succ k ih =>
        intro v hv
        rw [Function.iterate_succ_apply', mem] at hv
        obtain ⟨hv, hd, u, hu, he⟩ := hv
        obtain ⟨w, rfl, hw⟩ := ih u hu
        let x : U := ⟨⟨v, hv⟩, (hU _).mpr hd⟩
        by_cases hx : w = x
        · exact ⟨x, rfl, hx ▸ hw⟩
        · have hne : w.val.val ≠ v := fun e => hx (Subtype.ext (Fin.ext e))
          exact ⟨x, rfl, hw.trans ((adj w x).mpr ⟨hx, he.resolve_left hne⟩).reachable⟩
    have : Nonempty U := by
      by_cases hd : d = 0
      · exact ⟨⟨1, by omega⟩, (hU _).mpr (by simp [hd])⟩
      · exact ⟨⟨0, by omega⟩, (hU _).mpr (Ne.symm hd)⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨w, hw, h⟩ := go u n v (h u u.val.isLt v v.val.isLt
      ((hU _).mp u.property) ((hU _).mp v.property))
    rwa [show w = v from Subtype.ext (Fin.ext hw)] at h

private theorem biconnected_iff {n : ℕ} {es : Pairs} :
    (edgeGraph n es).IsVertexConnected 2 ↔ 3 ≤ n ∧ ∀ d ∈ n :: List.range n,
      ∀ u < n, ∀ v < n, u ≠ d → v ≠ d → v ∈ (grow n d es)^[n] [u] := by
  rw [SimpleGraph.isVertexConnected_two_iff, Fintype.card_fin]
  refine and_congr_right fun hn => ?_
  have h (v : Fin n) := connected_iff (es := es) (d := v) (U := (↑({v} : Finset (Fin n)))ᶜ) hn
    fun w => by simp [Fin.val_inj]
  rw [← (edgeGraph n es).induceUnivIso.connected_iff,
    connected_iff (d := n) hn fun v => by simp [v.isLt.ne]]
  simp only [h, Fin.forall_iff, List.forall_mem_cons, List.mem_range]

/-! ### The test runs in polynomial time -/

private theorem polyGrow {α : Type} [BitstringEncoding α] {W : α → List (List ℕ)} {d u : α → ℕ}
    {es : α → Pairs} (hW : PolyRaw W) (hd : PolyRaw d) (he : PolyRaw es) (hu : PolyRaw u) :
    PolyRaw fun a => (grow (W a).length (d a) (es a))^[(W a).length] [u a] := by
  obtain ⟨p, hp⟩ := (show PolyRaw fun a => List.range (W a).length by fun_prop).length_bound
  obtain ⟨q, hq⟩ := (show PolyRaw fun a => [u a] by fun_prop).length_bound
  refine PolyRaw.iterate_ctx (by fun_prop) hW (by unfold grow; fun_prop) (p + q) fun a t _ => ?_
  rw [Polynomial.eval_add]
  cases t with
  | zero => exact (hq a).trans (Nat.le_add_left _ _)
  | succ t =>
    rw [Function.iterate_succ_apply']
    exact ((length_bitEncode_sublist List.filter_sublist).trans (hp a)).trans (Nat.le_add_right _ _)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum polyGrow

open Classical in
private theorem polyAccepts : PolyRaw fun z : Instance × Pairs => decide (Accepts z.1 z.2) := by
  have decide_imp (p q : Prop) [Decidable (p → q)] [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by
    by_cases p <;> simp [*]
  -- Every loop over the vertices ranges over the rows of the matrix, not over a binary number.
  suffices PolyRaw fun z : Instance × Pairs => decide (z.1.1 = z.1.2.2.1.length ∧
      Accepts (z.1.2.2.1.length, z.1.2) z.2) from this.congr fun ⟨⟨n, es, W, B⟩, A⟩ => by
    refine decide_eq_decide.mpr ⟨?_, fun h => ?_⟩
    · rintro ⟨(rfl : n = W.length), h⟩
      exact h
    · obtain rfl : W.length = n := h.1.2.2.2.1
      exact ⟨rfl, h⟩
  have lt_rows (u : ℕ) (W : List (List ℕ)) : u < W.length ↔ u ∈ List.range W.length :=
    List.mem_range.symm
  simp only [Accepts, WellFormed, biconnected_iff, weight, lt_rows, ← List.dedup_eq_self]
  simp only [↓List.decide_forall_mem, Bool.decide_and, decide_imp, ne_eq]
  fun_prop

/-! ### Short certificates -/

private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : BiconnectivityAugmentationFeasible i) :
    ∃ A : Pairs, Accepts i A ∧ (bitEncode A).length ≤ 9 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨A, ha, hc, hg⟩ := hf
  have hlegal (e : ℕ × ℕ) (he : e ∈ A.dedup) := ha e (List.mem_dedup.mp he)
  have heq : edgeGraph i.1 (i.2.1 ++ A.dedup) = edgeGraph i.1 (i.2.1 ++ A) := by
    simp [edgeGraph]
  refine ⟨A.dedup, ⟨hw, hlegal, ((A.dedup_sublist.map _).sum_le_sum
    fun _ _ => Nat.zero_le _).trans hc, heq ▸ hg⟩, ?_⟩
  have hsub : A.dedup ⊆ List.range i.1 ×ˢ List.range i.1 := fun e he =>
    List.mem_product.mpr ⟨List.mem_range.mpr (hlegal e he).1, List.mem_range.mpr (hlegal e he).2.1⟩
  have hlen := A.nodup_dedup.length_le_of_subset hsub
  rw [List.length_product, List.length_range] at hlen
  have hn : i.1 ≤ (bitEncode i).length := by
    have h := length_le_length_bitEncode i.2.2.1
    rw [hw.2.2.2.1] at h
    rw [length_bitEncode_prod, length_bitEncode_prod, length_bitEncode_prod]
    omega
  have hT := length_bitEncode_list_le (l := A.dedup) (m := 3 * i.1 + 1) fun e he => by
    rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    have hu := (size_le_self _).trans (hlegal e he).1.le
    have hv := (size_le_self _).trans (hlegal e he).2.1.le
    omega
  calc
    _ ≤ i.1 * i.1 * (2 * (3 * i.1 + 1) + 1) := hT.trans (Nat.mul_le_mul_right _ hlen)
    _ ≤ 9 * (i.1 + 1) ^ 3 := by nlinarith
    _ ≤ _ := by gcongr

end Helpers

/-- **BICONNECTIVITY AUGMENTATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem biconnectivityAugmentation_mem_NP :
    biconnectivityAugmentationDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have dn := polyDecodable_nat
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ BiconnectivityAugmentationFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod ce
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn)) cn)))
    (polyDecodable_prod dn (polyDecodable_prod de
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn)) dn)))
    ce de (fun x => ?_) polyAccepts
    (fun i A h => ⟨(of_decide_eq_true h).1, A, (of_decide_eq_true h).2⟩)
    (Polynomial.C 9 * (Polynomial.X + 1) ^ 3) fun i h => ?_
  · cases hx : bitDecode (α := Instance) x <;> simp [biconnectivityAugmentationDec, hx]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.BiconnectivityAugmentation
