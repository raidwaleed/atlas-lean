/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.AchromaticNumberCoBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# ACHROMATIC NUMBER of complements of bipartite graphs belongs to NP

A certificate for an instance `(n, E, K)` is a triple `(q, C, S)`: the number `q` of colors, the
list `C` of the colors of the vertices `0, …, n - 1`, and a list `S` of the vertices on one side of
the bipartite complement.

The proofs are in `sound` (an accepted certificate gives a yes-instance), `vertex_bound`
(`n ≤ 2 |E| + 2` when the complement is bipartite) and `complete` (every yes-instance has an
accepted certificate of polynomial length). The loops of the check run over the edge list and the
lists `C` and `S`, never up to the binary number `n`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
  (AchromaticNumberInstance AchromaticNumberFeasible)
open Cslib.Complexity.Karp (edgeGraph)

/-- A certificate `(q, C, S)`: the number of colors, the colors of the vertices in order, and the
vertices on one side of the complement. -/
private abbrev Certificate := ℕ × List ℕ × List ℕ

/-! ## The check on decoded data -/

/-- The check of a certificate `(q, C, S)` against an instance `(n, E, K)`: the instance is
well-formed for ACHROMATIC NUMBER, `0 < K ≤ q ≤ n`, the list `C` is a proper coloring of the `n`
vertices with exactly the colors `0, …, q - 1`, every two distinct colors meet on an edge, and
every two distinct vertices that are both in `S` or both outside `S` are adjacent. -/
private def Check (i : AchromaticNumberInstance) (c : Certificate) : Prop :=
  AchromaticNumber.WellFormed i ∧ 0 < i.2.2 ∧ i.2.2 ≤ c.1 ∧ c.1 ≤ i.1 ∧ c.2.1.length = i.1 ∧
    (∀ a ∈ c.2.1, a < c.1) ∧ (∀ a ∈ List.range c.2.1.length, c.1 ≤ a ∨ a ∈ c.2.1) ∧
    (∀ e ∈ i.2.1, c.2.1.getD e.1 0 ≠ c.2.1.getD e.2 0) ∧
    (∀ a ∈ c.2.1, ∀ b ∈ c.2.1, a = b ∨ ∃ e ∈ i.2.1,
      (c.2.1.getD e.1 0 = a ∧ c.2.1.getD e.2 0 = b) ∨
      (c.2.1.getD e.1 0 = b ∧ c.2.1.getD e.2 0 = a)) ∧
    ∀ u ∈ List.range c.2.1.length, ∀ v ∈ List.range c.2.1.length,
      u = v ∨ ¬(u ∈ c.2.2 ↔ v ∈ c.2.2) ∨ (u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1

private instance instDecidableCheck (i : AchromaticNumberInstance) (c : Certificate) :
    Decidable (Check i c) := by
  -- Instance search fails on the whole conjunction, so it runs on each conjunct.
  unfold Check AchromaticNumber.WellFormed
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

private theorem sound {i : AchromaticNumberInstance} {c : Certificate} (h : Check i c) :
    WellFormed i ∧ AchromaticNumberFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨q, C, S⟩ := c
  obtain ⟨hw, hK, hKq, hqn, rfl, hlt, hused, hprop, hmeet, hside⟩ := h
  have mem {a : ℕ} (ha : a < q) : a ∈ C :=
    (hused a (List.mem_range.mpr (ha.trans_le hqn))).resolve_left ha.not_ge
  refine ⟨⟨hw, ?_, hK, hKq.trans hqn⟩, q, hKq, C, rfl, fun v hv => ?_, fun a ha => ?_, hprop,
    fun a ha b hb hab => (hmeet a (mem ha) b (mem hb)).resolve_left hab⟩
  · refine (SimpleGraph.Coloring.mk (fun v : Fin C.length => decide (v.val ∈ S)) ?_).colorable
    intro u v huv hs
    refine huv.2 ⟨huv.1, ?_⟩
    have h := hside u (List.mem_range.mpr u.isLt) v (List.mem_range.mpr v.isLt)
    have := Fin.val_ne_of_ne huv.1
    have := decide_eq_decide.mp hs
    tauto
  · rw [List.getD_eq_getElem _ _ hv]
    exact hlt _ (List.getElem_mem hv)
  · obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp (mem ha)
    exact ⟨v, hv, List.getD_eq_getElem _ _ hv⟩

/-! ## A short certificate -/

/-- If the complement of the graph of an edge list on `n` vertices is bipartite, then
`n ≤ 2 |E| + 2`. -/
private theorem vertex_bound {n : ℕ} {es : List (ℕ × ℕ)} (h : (edgeGraph n es)ᶜ.IsBipartite) :
    n ≤ 2 * es.length + 2 := by
  -- Outside the endpoints of the edges the complement is complete, so its two-coloring is
  -- injective there and at most two such vertices exist.
  obtain ⟨c⟩ := h
  let ends : Finset ℕ := (es.flatMap fun e => [e.1, e.2]).toFinset
  have hends : ends.card ≤ 2 * es.length :=
    (List.toFinset_card_le _).trans (by simp [List.length_flatMap, Nat.mul_comm])
  let g (u : ℕ) : Fin 2 := if hu : u < n then c ⟨u, hu⟩ else 0
  have hrest : (Finset.range n \ ends).card ≤ 2 := by
    refine (Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) ?_).trans (by simp)
    intro u hu v hv huv
    obtain ⟨hu₀, hu₁⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hv₀, -⟩ := Finset.mem_sdiff.mp hv
    rw [Finset.mem_range] at hu₀ hv₀
    simp only [g, hu₀, hv₀, ↓reduceDIte] at huv
    by_contra hne
    refine c.valid ⟨fun h' => hne (congrArg Fin.val h'), fun hadj => hu₁ ?_⟩ huv
    simp only [ends, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false]
    rcases hadj.2 with he | he
    · exact ⟨_, he, Or.inl rfl⟩
    · exact ⟨_, he, Or.inr rfl⟩
  have htot := Finset.card_le_card_sdiff_add_card (s := Finset.range n) (t := ends)
  rw [Finset.card_range] at htot
  omega

/-- A well-formed feasible instance of encoded length `L` has an accepted certificate of encoded
length at most `3 L ^ 2 + L`. -/
private theorem complete {i : AchromaticNumberInstance} (hw : WellFormed i)
    (hf : AchromaticNumberFeasible i) :
    ∃ c, Check i c ∧
      (bitEncode c).length ≤ 3 * (bitEncode i).length ^ 2 + (bitEncode i).length := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, hbip, hK, -⟩ := hw
  obtain ⟨q, hKq, C, rfl, hlt, hused, hprop, hmeet⟩ := hf
  have hC : ∀ a ∈ C, a < q := fun a ha => by
    obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp ha
    simpa [hv] using hlt v hv
  have mem {a : ℕ} (ha : a < q) : a ∈ C := by
    obtain ⟨v, hv, rfl⟩ := hused a ha
    simp [show v < C.length from hv]
  have hqn : q ≤ C.length := by
    simpa using (List.nodup_range.subperm fun a ha => mem (List.mem_range.mp ha)).length_le
  -- Both lists have at most `n ≤ 2 |E| + 2` entries, although `n` is written in binary.
  have hn : C.length ≤ 2 * E.length + 2 := vertex_bound hbip
  obtain ⟨side⟩ := hbip
  let S := ((List.finRange C.length).filter fun v => side v = 0).map Fin.val
  have hS (u : Fin C.length) : u.val ∈ S ↔ side u = 0 := by simp [S, Fin.val_inj]
  refine ⟨(q, C, S), ⟨hw, hK, hKq, hqn, rfl, hC, fun a _ => ?_, hprop, fun a ha b hb => ?_,
    fun u hu v hv => ?_⟩, ?_⟩
  · exact (le_or_gt q a).imp_right mem
  · exact or_iff_not_imp_left.mpr (hmeet a (hC a ha) b (hC b hb))
  · rw [List.mem_range] at hu hv
    refine or_iff_not_imp_left.mpr fun hne => or_iff_not_imp_left.mpr fun hs => by_contra fun hE =>
      side.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) ⟨by simpa using hne, fun h => hE h.2⟩ ?_
    have := (hS ⟨u, hu⟩).symm.trans ((not_not.mp hs).trans (hS ⟨v, hv⟩))
    omega
  · have hE := PolyRaw.length_le_encode_list E
    have hSl : S.length ≤ C.length := by
      simpa [S] using List.length_filter_le _ (List.finRange C.length)
    have size (l : List ℕ) (hl : ∀ v ∈ l, v ≤ C.length) := list_nat_encode_length_le l C.length.size
      fun v hv => Nat.size_le_size (hl v hv)
    have h₁ := size C fun a ha => ((hC a ha).trans_le hqn).le
    have h₂ := size S fun v hv => by
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hv
      exact u.isLt.le
    have h₃ := Nat.mul_le_mul_right (2 * C.length.size + 1) hSl
    have hq := Nat.size_le_size hqn
    generalize hN : (bitEncode (C.length, E, K)).length = N
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode] at hN ⊢
    have h₄ : C.length * (2 * C.length.size + 1) ≤ N ^ 2 :=
      (Nat.mul_le_mul (by omega) (by omega)).trans_eq (pow_two N).symm
    omega

/-! ## Polynomial running time and membership -/

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun z : AchromaticNumberInstance × Certificate =>
    decide (Check z.1 z.2) := by
  simp only [Check, AchromaticNumber.WellFormed, ← List.dedup_eq_self, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not, Bool.decide_iff_dist, beq_eq_decide, List.decide_forall_mem,
    List.decide_exists_mem]
  fun_prop

/-- **ACHROMATIC NUMBER belongs to NP for complements of bipartite graphs.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem achromaticNumberCoBipartite_mem_NP :
    achromaticNumberCoBipartiteDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn)))
    (P := fun i => WellFormed i ∧ AchromaticNumberFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (3 * Polynomial.X ^ 2 + Polynomial.X) fun i h => ?_
  · unfold achromaticNumberCoBipartiteDec
    cases bitDecode (α := AchromaticNumberInstance) x <;> simp
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCoBipartite
