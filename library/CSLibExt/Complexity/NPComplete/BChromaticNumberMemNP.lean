/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BChromaticNumberDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.Linarith

/-!
# B-CHROMATIC NUMBER belongs to NP

Guess the palette size `k`, one pair of endpoint colours per edge and one representative
vertex per colour, listed with its colour in increasing colour order. Read a vertex's colour
at its first occurrence among the endpoints and representatives, with zero as the default
for an out-of-bounds lookup.

Check that the edge list is well formed, the palette meets the threshold and is nonempty for
nonempty vertex sets, and the recorded colours agree with the lookup, lie in the palette and
differ across each edge. Each representative must be adjacent to a vertex of every other colour.

In a b-colouring every nonzero colour has an edge to colour zero. Thus the witness constructed
for a yes-instance needs at most `2 |E| + 1` representatives even when the binary vertex count
is large. The verifier scans only explicit lists and ranges bounded by their lengths.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BChromaticNumber

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Certificate := ℕ × Pairs × Pairs

-- Use the same order for the vertex list and the list of claimed colours.
private def slots (ps : Pairs) (tail : List ℕ) : List ℕ :=
  ps.map Prod.fst ++ ps.map Prod.snd ++ tail

private def paint (vs ds : List ℕ) (v : ℕ) : ℕ := ds.getD (vs.idxOf v) 0

private def check (i : BChromaticNumberInstance) (c : Certificate) : Bool :=
  let es := i.2.1
  let cs := c.2.1
  let rs := c.2.2
  let vs := slots es (rs.map Prod.snd)
  let ds := slots cs (rs.map Prod.fst)
  let f := paint vs ds
  decide (es.dedup = es) &&
    (es.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ es)) &&
    !decide (c.1 < i.2.2) && (decide (i.1 = 0) || decide (0 < c.1)) &&
    decide (rs.length = c.1) && decide (rs.map Prod.fst = List.range rs.length) &&
    (ds.all fun d => decide (d < c.1)) && decide (es.map (fun e => (f e.1, f e.2)) = cs) &&
    (cs.all fun d => !decide (d.1 = d.2)) &&
    rs.all fun p => decide (p.2 < i.1) && decide (f p.2 = p.1) &&
      (List.range rs.length).all fun b => decide (b = p.1) ||
        vs.any fun w => decide (w < i.1) && decide (f w = b) &&
          (decide ((p.2, w) ∈ es) || decide ((w, p.2) ∈ es))

private theorem check_iff (n K k : ℕ) (es cs rs : Pairs) :
    let vs := slots es (rs.map Prod.snd)
    let ds := slots cs (rs.map Prod.fst)
    let f := paint vs ds
    check (n, es, K) (k, cs, rs) = true ↔
      WellFormed (n, es, K) ∧ K ≤ k ∧ (n = 0 ∨ 0 < k) ∧ rs.length = k ∧
      rs.map Prod.fst = List.range rs.length ∧ (∀ d ∈ ds, d < k) ∧
      es.map (fun e => (f e.1, f e.2)) = cs ∧ (∀ d ∈ cs, d.1 ≠ d.2) ∧
      ∀ p ∈ rs, p.2 < n ∧ f p.2 = p.1 ∧ ∀ b < rs.length, b = p.1 ∨
        ∃ w ∈ vs, w < n ∧ f w = b ∧ ((p.2, w) ∈ es ∨ (w, p.2) ∈ es) := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true,
    List.dedup_eq_self, List.mem_range, and_assoc, ne_eq]

/-! ## Recovering a colouring -/

private theorem sound {n K k : ℕ} {es cs rs : Pairs} (h : check (n, es, K) (k, cs, rs) = true) :
    WellFormed (n, es, K) ∧ BChromaticNumberFeasible (n, es, K) := by
  obtain ⟨hw, hk, hn, hlen, hr, hd, hcs, hne, hs⟩ := (check_iff ..).mp h
  let vs := slots es (rs.map Prod.snd)
  let ds := slots cs (rs.map Prod.fst)
  let f := paint vs ds
  have hlt (v : Fin n) : f v < k := by
    change ds.getD (vs.idxOf v.val) 0 < k
    by_cases hi : vs.idxOf v.val < ds.length
    · rw [List.getD_eq_getElem _ _ hi]
      exact hd _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
      exact hn.resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt v.isLt))
  have proper (u v : ℕ) (he : (u, v) ∈ es) : f u ≠ f v :=
    hne _ (hcs ▸ List.mem_map_of_mem he)
  let c : (Graph (n, es, K)).Coloring (Fin k) := SimpleGraph.Coloring.mk
    (fun v => ⟨f v, hlt v⟩) (by
      intro u v huv heq
      exact huv.2.elim (fun he => proper _ _ he (congrArg Fin.val heq))
        (fun he => proper _ _ he (congrArg Fin.val heq.symm)))
  refine ⟨hw, k, hk, c, fun a => ?_⟩
  rw [hlen] at hr hs
  have hmem : a.val ∈ rs.map Prod.fst := hr.symm ▸ List.mem_range.mpr a.isLt
  obtain ⟨p, hp, ha⟩ := List.mem_map.mp hmem
  obtain ⟨hv, hc, hsee⟩ := hs p hp
  have hca : c ⟨p.2, hv⟩ = a := Fin.ext (hc.trans ha)
  refine ⟨⟨p.2, hv⟩, hca, fun b hb => ?_⟩
  obtain ⟨w, -, hw', hcw, he⟩ := (hsee b b.isLt).resolve_left (fun h => hb (Fin.ext (h.trans ha)))
  have hcb : c ⟨w, hw'⟩ = b := Fin.ext hcw
  exact ⟨⟨w, hw'⟩, ⟨fun h => hb (hcb.symm.trans ((congrArg c h.symm).trans hca)), he⟩, hcb⟩

/-! ## Constructing a short certificate -/

/-- Given a b-colouring of the instance graph with `k` colours and a function on naturals
agreeing with it on all vertices, `k` is at most twice the edge list length plus one. -/
private theorem palette_bound {n K k : ℕ} {es : Pairs}
    {c : (Graph (n, es, K)).Coloring (Fin k)} (hc : IsBColoring c) {f : ℕ → ℕ}
    (hf : ∀ v : Fin n, f v = (c v).val) : k ≤ 2 * es.length + 1 := by
  let l := 0 :: ((es.map fun e => f e.1) ++ (es.map fun e => f e.2))
  have hsub : Finset.range k ⊆ l.toFinset := by
    intro a ha
    have h := Finset.mem_range.mp ha
    simp only [l, List.mem_toFinset, List.mem_cons, List.mem_append, List.mem_map]
    by_cases h0 : a = 0
    · exact Or.inl h0
    obtain ⟨v, hv, hs⟩ := hc ⟨a, h⟩
    obtain ⟨w, hadj, -⟩ := hs ⟨0, Nat.zero_lt_of_lt h⟩ (fun he => h0 (congrArg Fin.val he.symm))
    have he : f v = a := (hf v).trans (congrArg Fin.val hv)
    change v ≠ w ∧ ((v.val, w.val) ∈ es ∨ (w.val, v.val) ∈ es) at hadj
    exact Or.inr (hadj.2.imp (fun hm => ⟨_, hm, he⟩) (fun hm => ⟨_, hm, he⟩))
  simpa [l, two_mul] using (Finset.card_le_card hsub).trans (List.toFinset_card_le l)

private theorem short {n K k : ℕ} {es cs rs : Pairs}
    (hk : k ≤ 2 * es.length + 1) (hl : cs.length = es.length)
    (hb : ∀ p ∈ cs, p.1 < k ∧ p.2 < k) (hr : rs.length = k)
    (hrep : ∀ p ∈ rs, p.1 < k ∧ p.2 < n) :
    (bitEncode (k, cs, rs)).length ≤ 80 * ((bitEncode (n, es, K)).length + 1) ^ 2 := by
  let m := (bitEncode (n, es, K)).length
  have hm : es.length ≤ m := (PolyRaw.length_le_encode_list es).trans
    ((PolyRaw.length_encode_fst_le (es, K)).trans (PolyRaw.length_encode_snd_le (n, es, K)))
  have hn : n.size ≤ m := by
    simpa only [BinaryNatEncoding.length_bitEncode] using PolyRaw.length_encode_fst_le (n, es, K)
  have hs : k.size ≤ 2 * m + 1 := Nat.size_le.mpr
    (lt_of_le_of_lt (by omega : k ≤ 2 * m + 1) Nat.lt_two_pow_self)
  have hc := PolyRaw.length_encode_list_le cs (6 * m + 4) fun p hp => by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le_size (hb p hp).1.le
    have := Nat.size_le_size (hb p hp).2.le
    omega
  have hR := PolyRaw.length_encode_list_le rs (6 * m + 4) fun p hp => by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le_size (hrep p hp).1.le
    have := Nat.size_le_size (hrep p hp).2.le
    omega
  have h₁ := hc.trans (Nat.mul_le_mul_right _ (show cs.length ≤ m by omega))
  have h₂ := hR.trans (Nat.mul_le_mul_right _ (show rs.length ≤ 2 * m + 1 by omega))
  change (bitEncode (k, cs, rs)).length ≤ 80 * (m + 1) ^ 2
  rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod (cs, rs),
    BinaryNatEncoding.length_bitEncode]
  nlinarith

private theorem complete {n K : ℕ} {es : Pairs}
    (hw : WellFormed (n, es, K)) (h : BChromaticNumberFeasible (n, es, K)) :
    ∃ d : Certificate, check (n, es, K) d = true ∧
      (bitEncode d).length ≤ 80 * ((bitEncode (n, es, K)).length + 1) ^ 2 := by
  obtain ⟨k, hk, c, hc⟩ := h
  let f := fun v : ℕ => if hv : v < n then (c ⟨v, hv⟩).val else 0
  have hf (v : Fin n) : f v = (c v).val := by simp [f, v.isLt]
  let cs := es.map fun e => (f e.1, f e.2)
  have hsize := palette_bound hc hf
  choose rep hcol hadj using hc
  let rs := List.ofFn fun a : Fin k => (a.val, (rep a).val)
  have hlen : rs.length = k := by simp [rs]
  have hb : ∀ p ∈ rs, p.1 < k ∧ p.2 < n := by
    intro p hp
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨a.isLt, (rep a).isLt⟩
  have hcs : ∀ d ∈ cs, d.1 < k ∧ d.2 < k ∧ d.1 ≠ d.2 := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hu, hv, hne, -⟩ := hw.2 e he
    have ha : (Graph (n, es, K)).Adj ⟨e.1, hu⟩ ⟨e.2, hv⟩ :=
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    dsimp only
    rw [show f e.1 = _ from hf ⟨e.1, hu⟩, show f e.2 = _ from hf ⟨e.2, hv⟩]
    exact ⟨Fin.isLt _, Fin.isLt _, fun h => c.valid ha (Fin.ext h)⟩
  let vs := slots es (rs.map Prod.snd)
  let ds := slots cs (rs.map Prod.fst)
  have hends (u v : ℕ) (he : (u, v) ∈ es) : u ∈ vs ∧ v ∈ vs := by
    simp only [vs, slots, List.mem_append]
    exact ⟨.inl (.inl (List.mem_map_of_mem he)), .inl (.inr (List.mem_map_of_mem he))⟩
  have hpaint (v : ℕ) (hv : v ∈ vs) : paint vs ds v = f v := by
    have hs : rs.map Prod.fst = rs.map (fun p => f p.2) := by
      apply List.map_congr_left
      intro p hp
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
      simp [hf, hcol]
    -- Repeated vertices cause no ambiguity: every occurrence carries the same colour.
    have he : ds = vs.map f := by
      simp only [ds, vs, slots, cs, List.map_append, List.map_map, Function.comp_def, hs]
    rw [paint, he, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf hv]
    rfl
  refine ⟨(k, cs, rs), (check_iff ..).mpr ⟨hw, hk, ?_, hlen, ?_, ?_, ?_,
    fun d hd => (hcs d hd).2.2, ?_⟩, short hsize (List.length_map ..)
      (fun d hd => ⟨(hcs d hd).1, (hcs d hd).2.1⟩) hlen hb⟩
  · exact or_iff_not_imp_left.mpr fun hn => Nat.zero_lt_of_lt (c ⟨0, Nat.pos_of_ne_zero hn⟩).isLt
  · apply List.ext_getElem <;> simp [rs]
  · simp only [slots, List.forall_mem_append, List.forall_mem_map]
    exact ⟨⟨fun d hd => (hcs d hd).1, fun d hd => (hcs d hd).2.1⟩, fun p hp => (hb p hp).1⟩
  · apply List.map_congr_left
    rintro ⟨u, v⟩ he
    exact Prod.ext (hpaint u (hends u v he).1) (hpaint v (hends u v he).2)
  · intro p hp
    have hv : p.2 ∈ vs := List.mem_append_right _ (List.mem_map_of_mem hp)
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨(rep a).isLt, (hpaint _ hv).trans ((hf _).trans (congrArg Fin.val (hcol a))), ?_⟩
    rw [hlen]
    intro b hbk
    refine or_iff_not_imp_left.mpr fun hba => ?_
    obtain ⟨w, he, hw'⟩ := hadj a ⟨b, hbk⟩ (fun h => hba (congrArg Fin.val h))
    change rep a ≠ w ∧ (((rep a).val, w.val) ∈ es ∨ (w.val, (rep a).val) ∈ es) at he
    have hwv : w.val ∈ vs := he.2.elim (fun h => (hends _ _ h).2) (fun h => (hends _ _ h).1)
    exact ⟨w, hwv, w.isLt, (hpaint _ hwv).trans ((hf w).trans (congrArg Fin.val hw')), he.2⟩

/-! ## Polynomial running time and membership -/

private theorem polyCheck : PolyRaw (fun z : BChromaticNumberInstance × Certificate =>
    check z.1 z.2) := by
  simp only [check, paint, slots]
  fun_prop

/-- **B-CHROMATIC NUMBER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem bChromaticNumber_mem_NP :
    bChromaticNumberDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ BChromaticNumberFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd polyDecodable_nat))
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc hc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd hd)) ?_ polyCheck
    (fun _ _ => sound) (Polynomial.C 80 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases h : bitDecode (α := BChromaticNumberInstance) x <;> simp [bChromaticNumberDec, h]
  · rintro ⟨n, es, K⟩ ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.BChromaticNumber
