/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TreewidthBipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TreewidthRankedBags
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# TREEWIDTH OF BIPARTITE GRAPHS belongs to NP

This module proves `treewidthBipartite_mem_NP`. The verifier and its proofs are derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.TreewidthBipartite

open Treewidth MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded certificates -/

-- The first list gives a pair of endpoint colours per edge. The second lists rows `(v, d, L)`
-- in strictly increasing order of vertex `v`, with rank `d` and a list `L` of at most `K` vertices.
private abbrev Cert := List (ℕ × ℕ) × List (ℕ × ℕ × List ℕ)

-- A vertex gets colour 1 if any occurrence says so. Checking the colour pairs against this
-- assignment makes all occurrences agree, without enumerating the isolated vertices.
private def color (E C : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  if (v, 1) ∈ (E.zip C).flatMap (fun p => [(p.1.1, p.2.1), (p.1.2, p.2.2)]) then 1 else 0

-- The row `r` belongs to `a` and its list contains `b`.
private def owns (a b : ℕ) (r : ℕ × ℕ × List ℕ) : Bool :=
  decide (r.1 = a) && decide (b ∈ r.2.2)

-- The row `p` has smaller rank than `r`, and every vertex of `r`'s list is `p`'s vertex or on
-- `p`'s list.
private def below (r p : ℕ × ℕ × List ℕ) : Bool :=
  decide (p.2.1 < r.2.1) && r.2.2.all fun a => decide (p.1 = a) || decide (a ∈ p.2.2)

private def check (i : TreewidthInstance) (c : Cert) : Bool :=
  let E := i.2.1
  let f := color E c.1
  decide (E.dedup = E) &&
    E.all (fun e => decide (e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E)) &&
    decide (c.1 = E.map fun e => (f e.1, f e.2)) && c.1.all (fun p => decide (p.1 ≠ p.2)) &&
    decide ((c.2.map Prod.fst).Pairwise fun x y => decide (x < y) = true) &&
    c.2.all (fun r => decide (r.1 < i.1)) &&
    E.all (fun e => c.2.any (owns e.1 e.2) || c.2.any (owns e.2 e.1)) &&
    c.2.all (fun r => decide (r.2.2.length ≤ i.2.2)) &&
    c.2.all fun r => r.2.2.isEmpty || c.2.any (below r)

/-! ### Soundness -/

private theorem sound {i : TreewidthInstance} {c : Cert} (h : check i c = true) :
    BipartiteWellFormed i ∧ TreewidthFeasible i := by
  classical
  obtain ⟨n, E, k⟩ := i
  obtain ⟨C, R⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.dedup_eq_self, List.any_eq_true, and_assoc] at h
  obtain ⟨hdup, hw, hC, hne, hkeys, hlt, hcov, hlen, hpar⟩ := h
  rw [hC, List.forall_mem_map] at hne
  have hc : (Graph (n, E, k)).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun u => ⟨color E C u.val, by unfold color; split <;> decide⟩)
      (fun {u v} huv => ?_)⟩
    rcases huv.2 with he | he
    · exact fun h => hne _ he (congrArg Fin.val h)
    · exact fun h => hne _ he (congrArg Fin.val h.symm)
  let rowOf (u : Fin n) := R.find? fun s => decide (s.1 = u.val)
  have rowOf_eq {r : ℕ × ℕ × List ℕ} (hr : r ∈ R) (hu : r.1 < n) : rowOf ⟨r.1, hu⟩ = some r := by
    have hsome : (rowOf ⟨r.1, hu⟩).isSome := List.find?_isSome.mpr ⟨r, hr, by simp⟩
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
    rw [hs, List.inj_on_of_nodup_map (hkeys.imp ne_of_lt) (List.mem_of_find?_eq_some hs) hr
      (by simpa using List.find?_some hs)]
  have rowOf_mem {u : Fin n} {r : ℕ × ℕ × List ℕ} (h : rowOf u = some r) :
      r ∈ R ∧ r.1 = u.val :=
    ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  let d (u : Fin n) : ℕ := ((rowOf u).map (·.2.1)).getD 0
  let B (u : Fin n) : Finset (Fin n) :=
    match rowOf u with
    | some r => Finset.univ.filter fun v => v.val ∈ r.2.2
    | none => ∅
  have hB {u : Fin n} {r : ℕ × ℕ × List ℕ} (h : rowOf u = some r) (v : Fin n) :
      v ∈ B u ↔ v.val ∈ r.2.2 := by
    simp [B, h]
  have hd {u : Fin n} {r : ℕ × ℕ × List ℕ} (h : rowOf u = some r) : d u = r.2.1 := by simp [d, h]
  refine ⟨⟨⟨hdup, hw⟩, hc⟩, treewidthAtMost_of_rankedBags d B ?_ ?_ ?_⟩
  · intro u
    cases hu : rowOf u with
    | none => simp [B, hu]
    | some r =>
      simp only [B, hu]
      refine le_trans ?_ (hlen r (rowOf_mem hu).1)
      exact (Finset.card_le_card_of_injOn Fin.val (fun v hv => by
        simpa using (Finset.mem_filter.mp hv).2) (fun _ _ _ _ h => Fin.ext h)).trans
        (List.toFinset_card_le _)
  · intro u v huv
    -- An edge `(a, b)` with `b` on the list of `a`'s row.
    have edge : ∀ a b : Fin n, (∃ r ∈ R, owns a.val b.val r = true) → b ∈ B a := by
      rintro a b ⟨r, hr, hor⟩
      simp only [owns, Bool.and_eq_true, decide_eq_true_eq] at hor
      have hu : rowOf a = some r := by
        have := rowOf_eq hr (hlt r hr)
        rwa [show (⟨r.1, hlt r hr⟩ : Fin n) = a from Fin.ext hor.1] at this
      exact (hB hu b).mpr hor.2
    rcases huv.2 with he | he
    · rcases hcov _ he with h | h
      · exact .inl (edge u v h)
      · exact .inr (edge v u h)
    · rcases hcov _ he with h | h
      · exact .inr (edge v u h)
      · exact .inl (edge u v h)
  · intro u
    cases hu : rowOf u with
    | none => exact .inl (by simp [B, hu])
    | some r =>
      obtain ⟨hr, -⟩ := rowOf_mem hu
      rcases hpar r hr with h0 | ⟨p, hp, hbelow⟩
      · left
        rw [List.isEmpty_iff] at h0
        ext v
        simp [hB hu, h0]
      · right
        simp only [below, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.or_eq_true] at hbelow
        let q : Fin n := ⟨p.1, hlt p hp⟩
        have hq : rowOf q = some p := rowOf_eq hp (hlt p hp)
        refine ⟨q, by rw [hd hq, hd hu]; exact hbelow.1, fun v hv => ?_⟩
        rcases hbelow.2 v.val ((hB hu v).mp hv) with h | h
        · exact Finset.mem_insert.mpr (.inl (Fin.ext h.symm))
        · exact Finset.mem_insert.mpr (.inr ((hB hq v).mpr h))

/-! ### Completeness -/

-- Restricting ranked bags to a set `S` keeps a lower-ranked parent inside `S`: a parent outside
-- `S` drops out of the restricted bag, and its own parent is used instead.
private theorem restricted_parent {n : ℕ} (d : Fin n → ℕ) (B : Fin n → Finset (Fin n))
    (hp : ∀ u, B u = ∅ ∨ ∃ p, d p < d u ∧ B u ⊆ insert p (B p)) (S : Finset (Fin n)) :
    ∀ u, (B u ∩ S).Nonempty → ∃ q ∈ S, d q < d u ∧ B u ∩ S ⊆ insert q (B q ∩ S) := by
  classical
  intro u
  induction hm : d u using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    intro hne
    rcases hp u with h0 | ⟨p, hpu, hsub⟩
    · simp [h0] at hne
    by_cases hpS : p ∈ S
    · refine ⟨p, hpS, hm ▸ hpu, fun v hv => ?_⟩
      obtain ⟨hvB, hvS⟩ := Finset.mem_inter.mp hv
      rcases Finset.mem_insert.mp (hsub hvB) with h | h
      · exact Finset.mem_insert.mpr (.inl h)
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_inter.mpr ⟨h, hvS⟩))
    · have hup : B u ∩ S ⊆ B p ∩ S := fun v hv => by
        obtain ⟨hvB, hvS⟩ := Finset.mem_inter.mp hv
        rcases Finset.mem_insert.mp (hsub hvB) with h | h
        · exact absurd (h ▸ hvS) hpS
        · exact Finset.mem_inter.mpr ⟨h, hvS⟩
      obtain ⟨q, hqS, hqp, hq⟩ := ih (d p) (hm ▸ hpu) p rfl (hne.mono hup)
      exact ⟨q, hqS, by omega, hup.trans hq⟩

private theorem complete {i : TreewidthInstance} (hw : BipartiteWellFormed i)
    (hf : TreewidthFeasible i) :
    ∃ c : Cert, check i c = true ∧ c.1.length = i.2.1.length ∧
      (∀ y ∈ c.1, y.1 < 2 ∧ y.2 < 2) ∧ c.2.length ≤ 2 * i.2.1.length ∧
      ∀ r ∈ c.2, r.1 < i.1 ∧ r.2.1 ≤ i.1 ∧ r.2.2.length ≤ 2 * i.2.1.length ∧
        ∀ v ∈ r.2.2, v < i.1 := by
  classical
  obtain ⟨n, E, k⟩ := i
  obtain ⟨hbw, ⟨f⟩⟩ := hw
  obtain ⟨d, B, hdn, hBk, hedge, hpar⟩ := TreewidthAtMost.rankedBags hf
  let g (v : ℕ) := if h : v < n then (f ⟨v, h⟩).val else 0
  let C := E.map fun e => (g e.1, g e.2)
  have hg (v : ℕ) : g v < 2 := by unfold g; split <;> omega
  have hzip : E.zip C = E.map (fun e => (e, g e.1, g e.2)) := by
    simpa using (List.zip_map' (l := E) (f := id) (g := fun e => (g e.1, g e.2)))
  have hcolor (v : ℕ) (hv : ∃ e ∈ E, e.1 = v ∨ e.2 = v) : color E C v = g v := by
    have hmem : (v, 1) ∈ (E.zip C).flatMap (fun p => [(p.1.1, p.2.1), (p.1.2, p.2.2)]) ↔
        g v = 1 := by
      rw [hzip, List.flatMap_map]
      simp only [List.mem_flatMap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨e, -, (⟨rfl, h⟩ | ⟨rfl, h⟩)⟩ <;> exact h.symm
      · obtain ⟨e, he, h⟩ := hv
        intro h1
        refine ⟨e, he, ?_⟩
        rcases h with rfl | rfl
        · exact .inl ⟨rfl, h1.symm⟩
        · exact .inr ⟨rfl, h1.symm⟩
    unfold color
    rw [if_congr hmem rfl rfl]
    have := hg v
    split <;> omega
  -- The endpoints of the edges.
  let S : Finset (Fin n) := Finset.univ.filter fun v => ∃ e ∈ E, e.1 = v.val ∨ e.2 = v.val
  have hS : S.card ≤ 2 * E.length := by
    calc S.card ≤ ((E.flatMap fun e => [e.1, e.2]).toFinset).card :=
          Finset.card_le_card_of_injOn Fin.val (fun v hv => by
            obtain ⟨e, he, h⟩ := (Finset.mem_filter.mp hv).2
            simp only [Finset.mem_coe, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
              List.not_mem_nil, or_false]
            exact ⟨e, he, h.imp Eq.symm Eq.symm⟩) (fun _ _ _ _ h => Fin.ext h)
      _ ≤ (E.flatMap fun e => [e.1, e.2]).length := List.toFinset_card_le _
      _ = 2 * E.length := by simp [List.length_flatMap, List.map_const', mul_comm]
  let mk (u : Fin n) : ℕ × ℕ × List ℕ := (u.val, d u, ((B u ∩ S).sort (· ≤ ·)).map Fin.val)
  let R := (S.sort (· ≤ ·)).map mk
  have hmemR {u : Fin n} (hu : u ∈ S) : mk u ∈ R :=
    List.mem_map_of_mem ((Finset.mem_sort _).mpr hu)
  have hlist (u : Fin n) (v : ℕ) : v ∈ (mk u).2.2 ↔ ∃ w ∈ B u ∩ S, w.val = v := by
    simp [mk]
  have hkeys : R.map (·.1) = (S.sort (· ≤ ·)).map Fin.val := by simp [R, mk]
  refine ⟨(C, R), ?_, List.length_map _, ?_, ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.dedup_eq_self, List.any_eq_true, and_assoc]
    refine ⟨hbw.1, hbw.2, ?_, ?_, ?_, ?_, fun e he => ?_, fun r hr => ?_, fun r hr => ?_⟩
    · exact List.map_congr_left fun e he => Prod.ext (hcolor _ ⟨e, he, .inl rfl⟩).symm
        (hcolor _ ⟨e, he, .inr rfl⟩).symm
    · simp only [C, List.forall_mem_map]
      intro e he
      obtain ⟨ha, hb, hne, -⟩ := hbw.2 e he
      have hab : (Graph (n, E, k)).Adj ⟨e.1, ha⟩ ⟨e.2, hb⟩ :=
        ⟨fun h => hne (congrArg Fin.val h), .inl he⟩
      simpa only [g, dite_eq_left ha, dite_eq_left hb] using Fin.val_ne_of_ne (f.valid hab)
    · rw [hkeys]
      exact (Finset.sortedLT_sort S).pairwise.map _ fun _ _ h => h
    · intro r hr
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
      exact u.isLt
    · obtain ⟨ha, hb, hne, -⟩ := hbw.2 e he
      let a : Fin n := ⟨e.1, ha⟩
      let b : Fin n := ⟨e.2, hb⟩
      have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, .inl rfl⟩
      have hbS : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, .inr rfl⟩
      have hab : (Graph (n, E, k)).Adj a b := ⟨fun h => hne (congrArg Fin.val h), .inl he⟩
      rcases hedge a b hab with h | h
      · refine .inl ⟨mk a, hmemR haS, ?_⟩
        simp only [owns, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨rfl, (hlist a _).mpr ⟨b, Finset.mem_inter.mpr ⟨h, hbS⟩, rfl⟩⟩
      · refine .inr ⟨mk b, hmemR hbS, ?_⟩
        simp only [owns, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨rfl, (hlist b _).mpr ⟨a, Finset.mem_inter.mpr ⟨h, haS⟩, rfl⟩⟩
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
      simp only [mk, List.length_map, Finset.length_sort]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (hBk u)
    · obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
      by_cases hne : (B u ∩ S).Nonempty
      · obtain ⟨q, hqS, hqd, hsub⟩ := restricted_parent d B hpar S u hne
        refine .inr ⟨mk q, hmemR hqS, ?_⟩
        simp only [below, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨hqd, fun a ha => ?_⟩
        obtain ⟨w, hw', rfl⟩ := (hlist u a).mp ha
        rcases Finset.mem_insert.mp (hsub hw') with h | h
        · exact .inl (congrArg Fin.val h.symm)
        · exact .inr ((hlist q _).mpr ⟨w, h, rfl⟩)
      · left
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [mk, hne]
  · exact List.forall_mem_map.mpr fun e _ => ⟨hg _, hg _⟩
  · simpa [R] using hS
  · intro r hr
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    refine ⟨u.isLt, hdn u, ?_, fun v hv => ?_⟩
    · simp only [mk, List.length_map, Finset.length_sort]
      exact (Finset.card_le_card Finset.inter_subset_right).trans hS
    · obtain ⟨w, -, rfl⟩ := (hlist u v).mp hv
      exact w.isLt

/-! ### Polynomial time and certificate length -/

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.listPairwise

private theorem polyCheck : PolyRaw (fun z : TreewidthInstance × Cert => check z.1 z.2) := by
  unfold check color owns below
  simp only [Bool.decide_and, ne_eq, decide_not]
  fun_prop

private theorem cert_short {n k : ℕ} {E : List (ℕ × ℕ)} {c : Cert} (hc₁ : c.1.length = E.length)
    (hcb : ∀ y ∈ c.1, y.1 < 2 ∧ y.2 < 2) (hR : c.2.length ≤ 2 * E.length)
    (hr : ∀ r ∈ c.2, r.1 < n ∧ r.2.1 ≤ n ∧ r.2.2.length ≤ 2 * E.length ∧ ∀ v ∈ r.2.2, v < n) :
    (bitEncode c).length ≤ (Polynomial.C 400 * (Polynomial.X + 1) ^ 3).eval
      (bitEncode (n, E, k)).length := by
  let L := (bitEncode (n, E, k)).length
  have hEL : E.length ≤ L := (PolyRaw.length_le_encode_list E).trans
    ((PolyRaw.length_encode_fst_le (E, k)).trans (PolyRaw.length_encode_snd_le (n, E, k)))
  have sz {a : ℕ} (ha : a ≤ n) : (bitEncode a).length ≤ L :=
    (PolyRaw.length_encode_nat_mono ha).trans (PolyRaw.length_encode_fst_le (n, E, k))
  have hrow : ∀ r ∈ c.2, (bitEncode r).length ≤ 4 * L + 2 + 2 * L * (2 * L + 1) := by
    intro r hr'
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hr r hr'
    have hl := (PolyRaw.length_encode_list_le r.2.2 L fun v hv => sz (h₄ v hv).le).trans
      (Nat.mul_le_mul_right _ (h₃.trans (Nat.mul_le_mul_left 2 hEL)))
    rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
    have := sz h₁.le
    have := sz h₂
    omega
  have h₁ := PolyRaw.length_encode_list_le c.1 4 fun y hy => by
    obtain ⟨ha, hb⟩ := hcb y hy
    rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le.mpr (show y.1 < 2 ^ 1 from ha)
    have := Nat.size_le.mpr (show y.2 < 2 ^ 1 from hb)
    omega
  have h₂ := PolyRaw.length_encode_list_le c.2 _ hrow
  rw [PolyRaw.length_encode_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hc := h₁.trans (Nat.mul_le_mul_right _ (hc₁.le.trans hEL))
  have hrows := h₂.trans (Nat.mul_le_mul_right _ (hR.trans (Nat.mul_le_mul_left 2 hEL)))
  nlinarith only [hc, hrows]

/-- **TREEWIDTH OF BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
theorem treewidthBipartite_mem_NP :
    treewidthBipartiteDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (P := fun i => BipartiteWellFormed i ∧ TreewidthFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod cp cn))
    (polyDecodable_prod dn (polyDecodable_prod dp dn))
    (polyCanonical_prod cp (polyCanonical_list
      (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_list cn)))))
    (polyDecodable_prod dp (polyDecodable_list
      (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_list dn)))))
    ?_ polyCheck (fun _ _ h => sound h) (Polynomial.C 400 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := TreewidthInstance) x <;> simp [treewidthBipartiteDec, hx]
  · rintro ⟨n, E, k⟩ ⟨hw, hf⟩
    obtain ⟨c, hc, hlen, hcb, hR, hr⟩ := complete hw hf
    exact ⟨c, hc, cert_short hlen hcb hR hr⟩

end MetaMathlibExt.Complexity.NPComplete.TreewidthBipartite
