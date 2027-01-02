/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SimpleMaxCutCoBipartiteDefs
import CSLibExt.Computability.Complexity.BoolClosure
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SIMPLE MAX CUT on co-bipartite graphs belongs to NP

A certificate for an instance `(n, E, K)` is a table with one entry per vertex: its side in a cut,
and its color in a two-coloring of the complement. The verifier checks that the edge list `E` is
simple, that `K` is positive, that the table has `n` entries, that distinct vertices of the same
color are joined in the input, and that at least `K` edges have their ends on different sides.

When the complement is two-colorable, at most two vertices are absent from `E`, so `n` is at most
`2 * E.length + 2`. Hence the table built for a yes-instance is short even though `n` is binary.
The verifier iterates over the table and the edge list, never up to a binary bound.

Other membership proofs use the lemmas on cuts and the lookups on bit strings:

* `cut_of_bipartite`: `K` distinct edges of a duplicate-free edge list that form a simple
  two-colorable graph give a cut of size at least `K`. `bipartite_of_cut` is a converse for simple
  edge lists.
* `coords` reads a pair of naturals and `occurs` searches an edge list for that pair. By
  `polyOccurs`, the search is polynomial-time if both arguments are.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MaxCut (MaxCutInstance)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- A list of `K` distinct edges of a duplicate-free list `E` witnesses a cut of size at
least `K` if it is a simple edge list on `Fin n` and its graph is two-colorable. -/
public theorem cut_of_bipartite {n K : ℕ} {E T : List (ℕ × ℕ)} (he : E.Nodup)
    (ht : MaxCut.WellFormed (n, T, K)) (hb : (edgeGraph n T).Colorable 2)
    (hl : T.length = K) (hsub : ∀ e ∈ T, e ∈ E) : MaxCut.MaxCutFeasible (n, E, K) := by
  obtain ⟨col⟩ := hb
  let S := (Finset.range n).filter fun v => ∃ h : v < n, col ⟨v, h⟩ = 0
  let cut := E.filter fun e => decide (e ∈ T)
  have hperm : T.Perm cut := by
    apply (List.perm_ext_iff_of_nodup ht.1 (he.filter _)).mpr
    intro e
    simp [and_iff_right_of_imp (hsub e)]
  refine ⟨S, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
    cut, List.filter_sublist, hl.symm.le.trans hperm.length_eq.le, ?_⟩
  rintro ⟨u, v⟩ he'
  have hm := hperm.mem_iff.mpr he'
  obtain ⟨hu, hv', hne, -⟩ := ht.2 (u, v) hm
  let a : Fin n := ⟨u, hu⟩
  let b : Fin n := ⟨v, hv'⟩
  have hdiff : col a ≠ col b := col.valid ⟨fun h => hne (congrArg Fin.val h), Or.inl hm⟩
  have mem (i : Fin n) : i.val ∈ S ↔ col i = 0 := by simp [S, i.isLt]
  change (a.val ∈ S ∧ b.val ∉ S) ∨ (a.val ∉ S ∧ b.val ∈ S)
  rw [mem a, mem b]
  exact (show ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) by decide)
    (col a) (col b) hdiff

/-- Outside the endpoints the complement is complete, so its coloring is injective there. -/
private theorem vertex_bound {n : ℕ} {E : List (ℕ × ℕ)} (h : (edgeGraph n E)ᶜ.IsBipartite) :
    n ≤ 2 * E.length + 2 := by
  obtain ⟨c⟩ := h
  let ends := (E.map Prod.fst).toFinset ∪ (E.map Prod.snd).toFinset
  let rest := Finset.range n \ ends
  let f (u : ℕ) : Fin 2 := if hu : u < n then c ⟨u, hu⟩ else 0
  have hsmall : rest.card ≤ (Finset.univ : Finset (Fin 2)).card := by
    refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
    intro u hu v hv heq
    obtain ⟨hu', hout⟩ := Finset.mem_sdiff.mp hu
    have hu₀ := Finset.mem_range.mp hu'
    have hv₀ := Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1
    simp only [f, hu₀, hv₀, ↓reduceDIte] at heq
    by_contra hne
    apply c.valid _ heq
    refine ⟨fun h => hne (congrArg Fin.val h), fun h => hout ?_⟩
    rcases h.2 with h | h
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h, rfl⟩))
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h, rfl⟩))
  have hends : ends.card ≤ E.length + E.length := by
    apply (Finset.card_union_le _ _).trans
    simpa using Nat.add_le_add (List.toFinset_card_le (E.map Prod.fst))
      (List.toFinset_card_le (E.map Prod.snd))
  have htot : (Finset.range n).card ≤ rest.card + ends.card := Finset.card_le_card_sdiff_add_card
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_range] at hsmall htot
  omega

/-- From a cut of size at least `K` in a simple edge list `E` on `Fin n`, one can select a
simple sublist of length `K` whose graph is two-colorable. -/
public theorem bipartite_of_cut {n K : ℕ} {E : List (ℕ × ℕ)}
    (he : MaxCut.WellFormed (n, E, K)) (hf : MaxCut.MaxCutFeasible (n, E, K)) :
    ∃ T, T.Sublist E ∧ T.length = K ∧ MaxCut.WellFormed (n, T, K) ∧
      (edgeGraph n T).Colorable 2 := by
  obtain ⟨S, -, cut, hcut, hlen, hcross⟩ := hf
  change K ≤ cut.length at hlen
  let T := cut.take K
  have ht : T.Sublist E := (List.take_sublist _ _).trans hcut
  have htw : MaxCut.WellFormed (n, T, K) := by
    refine ⟨he.1.sublist ht, fun e h => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := he.2 e (ht.subset h)
    exact ⟨h₁, h₂, h₃, fun hrev => h₄ (ht.subset hrev)⟩
  have htf : (edgeGraph n T).Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v.val ∈ S then 0 else 1) ?_⟩
    intro u v h
    rcases h.2 with h | h <;>
      rcases hcross _ ((List.take_sublist K cut).subset h) with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      simp only at hu hv <;> simp [hu, hv]
  exact ⟨T, ht, List.length_take_of_le hlen, htw, htf⟩

/-! ### Looking up an edge on arbitrary encodings -/

/-- Read the first frame and the remaining suffix of a bit string as binary naturals. -/
@[expose] public def coords (p : List Bool) : ℕ × ℕ :=
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

/-- When a bit string decodes to a pair of naturals, `coords` returns that pair. -/
public theorem coords_eq {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) : coords p = a :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

/-- Search the frames of `E` for a payload with the same ordered coordinates as `p`. -/
@[expose] public def occurs (E p : List Bool) : Bool :=
  anyF (fun t e => decide (coords t = coords e)) p E

/-- If `E` decodes to a list of pairs, `occurs E p` tests membership of `coords p` in it. -/
public theorem occurs_eq {E : List Bool} {es : List (ℕ × ℕ)} (hE : bitDecode E = some es)
    (p : List Bool) :
    occurs E p = decide (coords p ∈ es) := by
  unfold occurs
  rw [anyF_decode (Q := fun e => decide (coords p = e)) hE
    (fun _ _ h => by rw [coords_eq h])]
  rw [Bool.eq_iff_iff]
  simp [List.any_eq_true]

/-- Searching for an ordered pair with `occurs` takes polynomial time when both bit-string
arguments are computed in polynomial time from the same bit string. -/
public theorem polyOccurs {E p : List Bool → List Bool} (he : IsPolyTime E) (hp : IsPolyTime p) :
    IsPolyTime fun z => occurs (E z) (p z) := by
  unfold occurs
  refine polyAnyF ?_ hp he
  simp only [coords, Prod.ext_iff, Bool.decide_and]
  exact combine Bool.and (polyNatEq (polyFirstFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyFirstFrame)) (polyNatEq (polyFirstFrame.comp polyAfterFrame)
      (polyAfterFrame.comp polyAfterFrame))

/-! ### The check on decoded values -/

/-- The entry of a certificate at position `v` holds the side of the vertex `v` in the cut and its
color in the complement. -/
private abbrev Certificate := List (Bool × Bool)

/-- The entry of `c` for the vertex `v`, or `(false, false)` past the end of the table. -/
private abbrev entry (c : Certificate) (v : ℕ) : Bool × Bool := c.getD v (false, false)

/-- The edge list of `i` is simple and its bound is positive, `c` has one entry per vertex, distinct
vertices of the same color are joined, and at least as many edges as the bound asks cross the
cut. -/
private def Check (i : MaxCutInstance) (c : Certificate) : Prop :=
  MaxCut.WellFormed i ∧ 0 < i.2.2 ∧ c.length = i.1 ∧
    (∀ u ∈ List.range c.length, ∀ v ∈ List.range c.length,
      (entry c u).2 ≠ (entry c v).2 ∨ u = v ∨ (u, v) ∈ i.2.1 ∨ (v, u) ∈ i.2.1) ∧
    i.2.2 ≤ (i.2.1.filter fun e => (entry c e.1).1 ≠ (entry c e.2).1).length

private instance instDecidableCheck (i : MaxCutInstance) (c : Certificate) :
    Decidable (Check i c) := by
  unfold Check MaxCut.WellFormed
  infer_instance

private theorem check_sound {i : MaxCutInstance} {c : Certificate} (h : Check i c) :
    WellFormed i ∧ SimpleMaxCutCoBipartiteFeasible i := by
  obtain ⟨hw, hK, hl, hc, hcut⟩ := h
  have col : (edgeGraph i.1 i.2.1)ᶜ.Coloring Bool := .mk (fun v => (entry c v).2) fun {u v} h he =>
    h.2 ⟨h.1, ((hc u (by simp [hl]) v (by simp [hl])).resolve_left (· he)).resolve_left
      fun h' => h.1 (Fin.ext h')⟩
  refine ⟨⟨hw, col.colorable, hK⟩, (Finset.range i.1).filter fun v => (entry c v).1,
    fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1, _, List.filter_sublist, hcut,
    fun e he => ?_⟩
  obtain ⟨he, hne⟩ := List.mem_filter.mp he
  obtain ⟨h₁, h₂, -⟩ := hw.2 e he
  simp only [Finset.mem_filter, Finset.mem_range, h₁, h₂, true_and]
  revert hne
  cases (entry c e.1).1 <;> cases (entry c e.2).1 <;> decide

/-- If `i` is well formed and has a cut with the required number of edges, then `Check` accepts a
certificate for it of encoded length at most `18 * (bitEncode i).length + 18`. -/
private theorem check_complete {i : MaxCutInstance} (hw : WellFormed i)
    (hf : SimpleMaxCutCoBipartiteFeasible i) :
    ∃ c, Check i c ∧ (bitEncode c).length ≤ 18 * (bitEncode i).length + 18 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hs, hb, hK⟩ := hw
  obtain ⟨S, -, cut, hsub, hlen, hcross⟩ := hf
  let col : (edgeGraph n E)ᶜ.Coloring Bool := hb.toColoring (by simp)
  let c : Certificate := List.ofFn fun v : Fin n => (decide (v.val ∈ S), col v)
  have hl : c.length = n := List.length_ofFn
  have hc (v : ℕ) (hv : v < n) : entry c v = (decide (v ∈ S), col ⟨v, hv⟩) := by
    simp [entry, c, hv]
  refine ⟨c, ⟨hs, hK, hl, fun u hu v hv => ?_, hlen.trans ?_⟩, ?_⟩
  · rw [List.mem_range, hl] at hu hv
    rw [hc u hu, hc v hv]
    by_contra! h
    exact col.valid (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) ⟨by simpa using h.2.1, fun h' =>
      h'.2.elim h.2.2.1 h.2.2.2⟩ h.1
  · have hc' : cut.filter (fun e => (entry c e.1).1 ≠ (entry c e.2).1) = cut :=
      List.filter_eq_self.mpr fun e he => by
        obtain ⟨h₁, h₂, -⟩ := hs.2 e (hsub.subset he)
        rw [hc _ h₁, hc _ h₂]
        rcases hcross e he with h | h <;> simp [h]
    exact hc' ▸ (hsub.filter _).length_le
  · have hn : n ≤ 2 * E.length + 2 := vertex_bound hb
    have hE := PolyRaw.length_le_encode_list E
    have h := PolyRaw.length_encode_list_le c 4 fun x _ => by
      simp [PolyRaw.length_encode_prod, PolyRaw.encode_bool]
    simp only [PolyRaw.length_encode_prod]
    omega

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : MaxCutInstance × Certificate =>
    decide (Check q.1 q.2) := by
  simp only [Check, MaxCut.WellFormed, ← List.dedup_eq_self, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not, List.decide_forall_mem]
  fun_prop

/-- **SIMPLE MAX CUT on co-bipartite graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem simpleMaxCutCoBipartite_mem_NP :
    simpleMaxCutCoBipartiteDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := MaxCutInstance) (β := Certificate)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list (polyCanonical_prod polyCanonical_bool polyCanonical_bool))
    (polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_bool))
    (P := fun i => WellFormed i ∧ SimpleMaxCutCoBipartiteFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => check_sound (of_decide_eq_true h)) (18 * Polynomial.X + 18) fun i h => ?_
  · cases h : bitDecode (α := MaxCutInstance) x <;> simp [simpleMaxCutCoBipartiteDec, h]
  · simpa using check_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.SimpleMaxCutCoBipartite
