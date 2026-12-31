/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStarDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# ISOMORPHIC SPANNING TREE for 3-stars belongs to NP

For each graph, give the centre and a list of triples describing the legs. The slots in
this description must cover the vertices, and there must be exactly as many slots as
vertices. This certifies a bijection without assuming any particular labelling of either
graph. In the second graph a count of the edges rules out any extra edges. Its explicit
edge list also bounds the vertex count, even though that count is encoded in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStar

open IsomorphicSpanningTree MetaMathlibExt BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open SimpleGraph

private abbrev Edges := List (ℕ × ℕ)
private abbrev Leg := ℕ × ℕ × ℕ
private abbrev Layout := ℕ × List Leg
private abbrev Certificate := List ℕ × Layout × Layout

/-! ### Simple edge lists -/

-- The edge-list condition in `IsomorphicSpanningTree.WellFormed`, for either graph.
private abbrev SimpleEdges (n : ℕ) (E : Edges) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E

private theorem edge_count {n : ℕ} {E : Edges} (h : SimpleEdges n E) :
    Nat.card (edgeGraph n E).edgeSet = E.length := by
  let f : ℕ × ℕ → Sym2 ℕ := fun e => s(e.1, e.2)
  have hd : (E.map f).Nodup := by
    refine h.1.map_on fun a ha b hb he => ?_
    rcases Sym2.eq_iff.mp he with h' | h'
    · exact Prod.ext h'.1 h'.2
    · apply False.elim
      apply (h.2 a ha).2.2.2
      rwa [show (a.2, a.1) = b from Prod.ext h'.2 h'.1]
  have hi : Sym2.map Fin.val '' (edgeGraph n E).edgeSet = ↑(E.map f).toFinset := by
    ext e
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      induction p using Sym2.ind with
      | _ a b =>
        change a ≠ b ∧ ((a.val, b.val) ∈ E ∨ (b.val, a.val) ∈ E) at hp
        rcases hp.2 with he | he
        · exact ⟨_, he, rfl⟩
        · exact ⟨_, he, Sym2.eq_swap⟩
    · rintro ⟨⟨a, b⟩, he, rfl⟩
      obtain ⟨ha, hb, hn, -⟩ := h.2 _ he
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ⟨fun heq => hn (congrArg Fin.val heq), Or.inl he⟩, rfl⟩
  change (edgeGraph n E).edgeSet.ncard = _
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective), hi,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hd, List.length_map]

/-! ### The slots of the canonical star -/

private abbrev V (k : ℕ) := Fin (3 * k + 1)
private def u {k : ℕ} (i : Fin k) : V k := ⟨3 * i + 1, by omega⟩
private def v {k : ℕ} (i : Fin k) : V k := ⟨3 * i + 2, by omega⟩
private def w {k : ℕ} (i : Fin k) : V k := ⟨3 * i + 3, by omega⟩

private theorem slots {k : ℕ} (a : V k) :
    a = 0 ∨ ∃ i : Fin k, a = u i ∨ a = v i ∨ a = w i := by
  by_cases h : a.val = 0
  · exact Or.inl (Fin.ext h)
  · refine Or.inr ⟨⟨(a.val - 1) / 3, by omega⟩, ?_⟩
    simp only [u, v, w, Fin.ext_iff]
    omega

private theorem leg_edges {k : ℕ} (i : Fin k) :
    (threeStar k).Adj 0 (u i) ∧ (threeStar k).Adj (u i) (v i) ∧
      (threeStar k).Adj (v i) (w i) := by
  simp only [threeStar, edgeGraph, fromRel_adj, ne_eq, Fin.ext_iff, u, v, w, Fin.val_zero,
    threeStarEdges, List.mem_flatMap, List.mem_range]
  refine ⟨⟨by omega, Or.inl ⟨i, i.isLt, by simp⟩⟩, ⟨by omega, Or.inl ⟨i, i.isLt, by simp⟩⟩,
    ⟨by omega, Or.inl ⟨i, i.isLt, by simp⟩⟩⟩

private theorem connected_star (k : ℕ) : (threeStar k).Connected := by
  have hr : ∀ a : V k, (threeStar k).Reachable 0 a := by
    intro a
    rcases slots a with rfl | ⟨i, h⟩
    · exact Reachable.rfl
    obtain ⟨ha, hb, hc⟩ := leg_edges i
    rcases h with rfl | rfl | rfl
    · exact ha.reachable
    · exact ha.reachable.trans hb.reachable
    · exact (ha.reachable.trans hb.reachable).trans hc.reachable
  exact ⟨fun a b => (hr a).symm.trans (hr b)⟩

private theorem of_edges {k n : ℕ} {G : SimpleGraph (Fin n)} (p : V k ≃ Fin n)
    (h : ∀ i : Fin k, G.Adj (p 0) (p (u i)) ∧ G.Adj (p (u i)) (p (v i)) ∧
      G.Adj (p (v i)) (p (w i))) : (threeStar k).map p ≤ G := by
  have aux : ∀ a b : V k, (a.val, b.val) ∈ threeStarEdges k → G.Adj (p a) (p b) := by
    intro a b he
    simp only [threeStarEdges, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at he
    obtain ⟨i, hi, he⟩ := he
    let j : Fin k := ⟨i, hi⟩
    rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [show a = 0 from Fin.ext ha, show b = u j from Fin.ext hb]
      exact (h j).1
    · rw [show a = u j from Fin.ext ha, show b = v j from Fin.ext hb]
      exact (h j).2.1
    · rw [show a = v j from Fin.ext ha, show b = w j from Fin.ext hb]
      exact (h j).2.2
  intro x y hxy
  obtain ⟨-, a, b, hab, rfl, rfl⟩ := (map_adj' _ _ _ _).mp hxy
  change a ≠ b ∧ ((a.val, b.val) ∈ threeStarEdges k ∨ (b.val, a.val) ∈ threeStarEdges k) at hab
  exact hab.2.elim (aux a b) fun h' => (aux b a h').symm

/-! ### The decoded verifier -/

private def joined (E : Edges) (a b : ℕ) : Bool :=
  decide ((a, b) ∈ E) || decide ((b, a) ∈ E)

private theorem joined_iff {n : ℕ} {E : Edges} {a b : Fin n} (hne : a ≠ b) :
    joined E a b = true ↔ (edgeGraph n E).Adj a b := by
  simp [joined, edgeGraph, hne]

private def follows (E : Edges) (r : ℕ) (t : Leg) : Bool :=
  joined E r t.1 && joined E t.1 t.2.1 && joined E t.2.1 t.2.2

private def covers (l : Layout) (x : ℕ) : Bool :=
  decide (x = l.1) || l.2.any fun t =>
    decide (x = t.1) || decide (x = t.2.1) || decide (x = t.2.2)

private def fits (n : ℕ) (E : Edges) (xs : List ℕ) (l : Layout) : Bool :=
  decide (3 * l.2.length + 1 = n) && xs.all (covers l) && l.2.all (follows E l.1)

-- Build the range from the length of the supplied list, not the binary vertex count.
private def check (i : IsomorphicSpanningTreeInstance) (c : Certificate) : Bool :=
  decide (i.1 = i.2.2.1) && decide (SimpleEdges i.1 i.2.1) &&
    decide (SimpleEdges i.2.2.1 i.2.2.2) && decide (i.2.2.2.length + 1 = i.2.2.1) &&
    decide (c.1.length = i.1) && decide (c.1 = List.range c.1.length) &&
    fits i.1 i.2.1 c.1 c.2.1 && fits i.2.2.1 i.2.2.2 c.1 c.2.2

-- Read the slot labels as a function to ℕ. Coverage and the cardinality test below
-- force all these labels to lie in range, even before we check the edges.
private def label (r : ℕ) (L : List Leg) (j : V L.length) : ℕ :=
  let t := L.getD ((j.val - 1) / 3) (0, 0, 0)
  if j.val = 0 then r else if j.val % 3 = 1 then t.1
  else if j.val % 3 = 2 then t.2.1 else t.2.2

private theorem labels (r : ℕ) (L : List Leg) (i : Fin L.length) :
    label r L (u i) = (L.get i).1 ∧ label r L (v i) = (L.get i).2.1 ∧
      label r L (w i) = (L.get i).2.2 := by
  have h (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 3) : (3 * i.val + a - 1) / 3 = i.val := by omega
  simp only [label, u, v, w, h 1 (by decide) (by decide), h 2 (by decide) (by decide),
    h 3 (by decide) (by decide), List.getD, List.getElem?_eq_getElem i.isLt,
    Option.getD_some, List.get_eq_getElem]
  simp [Nat.add_mod]

private theorem fits_sound {n : ℕ} {E : Edges} {xs : List ℕ} {l : Layout}
    (hx : ∀ a : Fin n, a.val ∈ xs) (hf : fits n E xs l = true) :
    3 * l.2.length + 1 = n ∧
    ∃ H : SimpleGraph (Fin n), H ≤ edgeGraph n E ∧ Nonempty (threeStar l.2.length ≃g H) := by
  obtain ⟨r, L⟩ := l
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  obtain ⟨⟨hn, hc⟩, he⟩ := hf
  have hs : ∀ x : Fin n, ∃ j : V L.length, label r L j = x.val := by
    intro x
    have h := hc _ (hx x)
    simp only [covers, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with h | ⟨t, ht, h⟩
    · exact ⟨0, h.symm⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
    obtain ⟨hu, hv, hw⟩ := labels r L i
    rcases h with (h | h) | h
    · exact ⟨u i, hu.trans h.symm⟩
    · exact ⟨v i, hv.trans h.symm⟩
    · exact ⟨w i, hw.trans h.symm⟩
  choose g hg using hs
  have hb : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).2 ⟨?_, by simp [V, hn]⟩
    intro a b hab
    exact Fin.ext ((hg a).symm.trans ((congrArg (label r L) hab).trans (hg b)))
  let p := (Equiv.ofBijective g hb).symm
  have hp (j : V L.length) : (p j).val = label r L j := by
    rw [← hg, show g (p j) = j from p.symm_apply_apply j]
  refine ⟨hn, _, of_edges p ?_, ⟨Iso.map p _⟩⟩
  intro i
  obtain ⟨ha, hb, hc⟩ := leg_edges i
  rw [← joined_iff (p.injective.ne ha.ne), ← joined_iff (p.injective.ne hb.ne),
    ← joined_iff (p.injective.ne hc.ne), hp, hp, hp, hp, (labels r L i).1,
    (labels r L i).2.1, (labels r L i).2.2]
  have h := he _ (List.get_mem L i)
  rw [show label r L 0 = r from rfl]
  simpa only [follows, Bool.and_eq_true, and_assoc] using h

private theorem check_sound {i : IsomorphicSpanningTreeInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ IsomorphicSpanningTreeFeasible i := by
  obtain ⟨n, E, m, T⟩ := i
  obtain ⟨xs, a, b⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, he⟩, ht⟩, hl⟩, hx⟩, hrange⟩, ha⟩, hb⟩ := h
  rw [hx] at hrange
  subst xs
  have hr : ∀ x : Fin n, x.val ∈ List.range n := fun x => List.mem_range.mpr x.isLt
  obtain ⟨hka, H, hH, ⟨p⟩⟩ := fits_sound hr ha
  obtain ⟨hkb, F, hF, ⟨q⟩⟩ := fits_sound hr hb
  have hconn := q.connected_iff.mp (connected_star _)
  -- The star in T connects it, and the edge count leaves no room for extra edges.
  have htree : (edgeGraph n T).IsTree := by
    refine isTree_iff_connected_and_card.mpr ⟨hconn.mono hF, ?_⟩
    rwa [edge_count ht, Nat.card_fin]
  have hEq := le_antisymm hF ((isTree_iff_minimal_connected.mp htree).2 hconn hF)
  subst F
  have hs : Nonempty (H ≃g edgeGraph n T) := by
    rw [show a.2.length = b.2.length by omega] at p
    exact ⟨p.symm.trans q⟩
  obtain ⟨s⟩ := hs
  exact ⟨⟨⟨he, ht, htree⟩, _, ⟨q.symm⟩⟩,
    H, hH, s.isTree_iff.mpr htree, ⟨s⟩⟩

private theorem layout_of_iso {n k : ℕ} {E : Edges} {H : SimpleGraph (Fin n)}
    (hH : H ≤ edgeGraph n E) (p : threeStar k ≃g H) :
    3 * k + 1 = n ∧ ∃ l : Layout, fits n E (List.range n) l = true ∧
      (bitEncode l).length ≤ 12 * (n + 1) ^ 2 := by
  have hn : 3 * k + 1 = n := by simpa using Fintype.card_congr p.toEquiv
  let triple : Fin k → Leg := fun i => ((p (u i)).val, (p (v i)).val, (p (w i)).val)
  let L := List.ofFn triple
  refine ⟨hn, ((p 0).val, L), ?_, ?_⟩
  · simp only [fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range]
    refine ⟨⟨by simpa [L] using hn, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨a, ha⟩ := p.surjective ⟨x, hx⟩
      have he : x = (p a).val := congrArg Fin.val ha.symm
      simp only [covers, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
      rcases slots a with rfl | ⟨i, hi⟩
      · exact Or.inl he
      refine Or.inr ⟨triple i, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
      rcases hi with rfl | rfl | rfl
      · exact Or.inl (Or.inl he)
      · exact Or.inl (Or.inr he)
      · exact Or.inr he
    · intro t ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      obtain ⟨h₁, h₂, h₃⟩ := leg_edges i
      have hj {a b : V k} (h : (threeStar k).Adj a b) : joined E (p a) (p b) = true := by
        have hadj := hH (p.map_adj_iff.mpr h)
        exact (joined_iff hadj.ne).mpr hadj
      simp only [follows, Bool.and_eq_true]
      exact ⟨⟨hj h₁, hj h₂⟩, hj h₃⟩
  · have hb (a : Fin n) : (bitEncode a.val).length ≤ n := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr (a.isLt.trans Nat.lt_two_pow_self)
    have hL : (bitEncode L).length ≤ L.length * (2 * (5 * n + 2) + 1) := by
      apply PolyRaw.length_encode_list_le
      intro t ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      simp only [triple, PolyRaw.length_encode_prod]
      have := hb (p (u i))
      have := hb (p (v i))
      have := hb (p (w i))
      omega
    rw [PolyRaw.length_encode_prod]
    have hl : L.length ≤ n := by simp only [L, List.length_ofFn]; omega
    have := hL.trans (Nat.mul_le_mul_right _ hl)
    nlinarith [hb (p 0)]

private theorem check_complete {i : IsomorphicSpanningTreeInstance}
    (hw : WellFormed i) (hf : IsomorphicSpanningTreeFeasible i) :
    ∃ c : Certificate, check i c = true ∧
      (bitEncode c).length ≤ 50 * ((bitEncode i).length + 2) ^ 2 := by
  obtain ⟨n, E, m, T⟩ := i
  obtain ⟨⟨he, ht, tree⟩, k, ⟨q⟩⟩ := hw
  obtain ⟨H, hH, -, ⟨s⟩⟩ := hf
  obtain ⟨hn, a, ha, hla⟩ := layout_of_iso (E := E) hH (q.symm.trans s.symm)
  obtain ⟨hm, b, hb, hlb⟩ := layout_of_iso (E := T) le_rfl q.symm
  change 3 * k + 1 = n at hn
  change 3 * k + 1 = m at hm
  have hnm := hn.symm.trans hm
  subst hnm
  have hT : T.length + 1 = n := by
    have hc := (isTree_iff_connected_and_card.mp tree).2
    change Nat.card (edgeGraph n T).edgeSet + 1 = Nat.card (Fin n) at hc
    rwa [edge_count (n := n) (E := T) ht, Nat.card_fin] at hc
  refine ⟨(List.range n, a, b), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.length_range, true_and, and_true]
    exact ⟨⟨⟨⟨he, ht⟩, hT⟩, ha⟩, hb⟩
  · have hn' : n + 1 ≤ (bitEncode (n, E, n, T)).length + 2 := by
      have := PolyRaw.length_le_encode_list T
      simp only [PolyRaw.length_encode_prod]
      omega
    have hr := bounded_nat_list_encode_length_le (List.range n) n (by simp)
      (fun _ h => List.mem_range.mp h)
    rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod (a, b)]
    change (bitEncode a).length ≤ 12 * (n + 1) ^ 2 at hla
    change (bitEncode b).length ≤ 12 * (n + 1) ^ 2 at hlb
    nlinarith [Nat.pow_le_pow_left hn' 2]

/-! ### Polynomial time -/

private theorem polyCheck : PolyRaw (fun z : IsomorphicSpanningTreeInstance × Certificate =>
    check z.1 z.2) := by
  unfold check fits covers follows joined
  simp only [SimpleEdges, ← List.dedup_eq_self, List.decide_forall_mem, Bool.decide_and,
    ne_eq, decide_not]
  fun_prop

/-- **ISOMORPHIC SPANNING TREE belongs to NP for 3-stars.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem isomorphicSpanningTreeThreeStar_mem_NP :
    isomorphicSpanningTreeThreeStarDec ∈ Cslib.Complexity.NP := by
  have cN := polyCanonical_nat
  have dN := polyDecodable_nat
  have cPair := polyCanonical_prod cN cN
  have dPair := polyDecodable_prod dN dN
  have cE := polyCanonical_list cPair
  have dE := polyDecodable_list dPair
  have cL := polyCanonical_prod cN (polyCanonical_list (polyCanonical_prod cN cPair))
  have dL := polyDecodable_prod dN (polyDecodable_list (polyDecodable_prod dN dPair))
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ IsomorphicSpanningTreeFeasible i)
    (polyCanonical_prod cN (polyCanonical_prod cE (polyCanonical_prod cN cE)))
    (polyDecodable_prod dN (polyDecodable_prod dE (polyDecodable_prod dN dE)))
    (polyCanonical_prod (polyCanonical_list cN) (polyCanonical_prod cL cL))
    (polyDecodable_prod (polyDecodable_list dN) (polyDecodable_prod dL dL))
    ?_ polyCheck (fun _ _ => check_sound) (Polynomial.C 50 * (Polynomial.X + Polynomial.C 2) ^ 2) ?_
  · intro x
    cases hi : bitDecode (α := IsomorphicSpanningTreeInstance) x <;>
      simp [isomorphicSpanningTreeThreeStarDec, hi]
  · rintro i ⟨hw, hf⟩
    simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStar
