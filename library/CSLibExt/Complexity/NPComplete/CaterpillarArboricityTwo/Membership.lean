/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwo.Spine
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Caterpillar arboricity at most two belongs to NP

The certificate consists of two lists of directed edges, one per forest. The check asks
that the instance is well formed and that every input edge appears in exactly one list,
in either direction. Each directed edge carries the rank of its source. Checking pairs of
records suffices to enforce `SpineRanks`: ranks increase along successive edges, each
source has a unique record, and each target has at most one positive-rank predecessor.
Sinks can all be given a common rank above every recorded rank. Only input edges are used
to build the forests, so extraneous records cannot help.

The check scans lists and compares natural numbers. In particular it never iterates over
all `n` vertices, since `n` may be exponentially large in the input length. It is
polynomial-time on decoded values (`polyRaw_check`), and `mem_NP_of_polyRaw` gives
membership in NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo

open MetaMathlibExt BitstringEncoding SimpleGraph
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (polyDecodable_nat polyDecodable_prod polyDecodable_list)

private abbrev Entry := ℕ × ℕ × ℕ
private abbrev Cert := List Entry × List Entry

private def compatible (a b : Entry) : Bool :=
  (!decide (a.1 = b.1) || (decide (a.2.1 = b.2.1) && decide (a.2.2 = b.2.2))) &&
  (!decide (a.2.1 = b.1) || decide (a.2.2 < b.2.2)) &&
  (!decide (a.2.1 = b.2.1) || decide (a.2.2 = 0) || decide (b.2.2 = 0) || decide (a.1 = b.1))

private def valid (l : List Entry) : Bool := l.all fun a => l.all (compatible a)

private def matchesEdge (e : ℕ × ℕ) (a : Entry) : Bool :=
  (decide (e.1 = a.1) && decide (e.2 = a.2.1)) || (decide (e.2 = a.1) && decide (e.1 = a.2.1))

/-- The check of a certificate `c` against the instance `i`: the instance is well formed, both
lists of `c` are `valid`, and every edge of `i` occurs, in either direction, in exactly one of the
two lists. -/
private def check (i : CaterpillarArboricityTwoInstance) (c : Cert) : Bool :=
  decide (i.2.dedup = i.2) && i.2.all (fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
    !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ i.2)) && valid c.1 && valid c.2 &&
    i.2.all fun e => !decide (c.1.any (matchesEdge e) = c.2.any (matchesEdge e))

private theorem polyRaw_check :
    PolyRaw fun z : CaterpillarArboricityTwoInstance × Cert => check z.1 z.2 := by
  unfold check valid matchesEdge compatible
  fun_prop

private theorem check_iff {i : CaterpillarArboricityTwoInstance} {c : Cert} :
    check i c = true ↔ WellFormed i ∧ valid c.1 = true ∧ valid c.2 = true ∧
      ∀ e ∈ i.2, c.1.any (matchesEdge e) ≠ c.2.any (matchesEdge e) := by
  simp only [check, WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.dedup_eq_self, and_assoc, ne_eq]

private theorem compatible_iff (a b : Entry) : compatible a b = true ↔
    (a.1 = b.1 → a.2.1 = b.2.1 ∧ a.2.2 = b.2.2) ∧
    (a.2.1 = b.1 → a.2.2 < b.2.2) ∧
    (a.2.1 = b.2.1 → 0 < a.2.2 → 0 < b.2.2 → a.1 = b.1) := by
  simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private def Arc (l : List Entry) (u v : ℕ) : Prop := ∃ d, (u, v, d) ∈ l

private theorem any_matches (l : List Entry) (u v : ℕ) :
    l.any (matchesEdge (u, v)) = true ↔ Arc l u v ∨ Arc l v u := by
  simp only [List.any_eq_true, matchesEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x, y, d⟩, hm, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact .inl ⟨d, hm⟩
    · exact .inr ⟨d, hm⟩
  · rintro (⟨d, hd⟩ | ⟨d, hd⟩)
    · exact ⟨_, hd, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, hd, .inr ⟨rfl, rfl⟩⟩

private def part {n : ℕ} (G : SimpleGraph (Fin n)) (l : List Entry) :=
  G ⊓ SimpleGraph.fromRel (fun u v : Fin n => Arc l u v)

private theorem part_forest {n : ℕ} (G : SimpleGraph (Fin n)) {l : List Entry}
    (hl : valid l = true) : IsCaterpillarForest (part G l) := by
  classical
  simp only [valid, List.all_eq_true, compatible_iff] at hl
  let outgoing (u : ℕ) := ∃ d v, (u, v, d) ∈ l
  let m := l.toFinset.sup fun e => e.2.2
  let r (u : Fin n) := if h : outgoing u then h.choose else m + 1
  have src (u v : Fin n) (ha : Arc l u v) : (u.val, v.val, r u) ∈ l ∧ r u < r v := by
    obtain ⟨d, hd⟩ := ha
    have hu : outgoing u := ⟨d, v, hd⟩
    obtain ⟨w, hw⟩ := hu.choose_spec
    have hru : r u = d := by
      simp only [r, hu, dite_true]
      exact ((hl _ hw _ hd).1 rfl).2
    rw [hru]
    refine ⟨hd, ?_⟩
    unfold r
    split
    · next hv =>
      obtain ⟨z, hz⟩ := hv.choose_spec
      exact (hl _ hd _ hz).2.1 rfl
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun e : Entry => e.2.2)
        (List.mem_toFinset.mpr hd))
  have either {u v : Fin n} (he : (part G l).Adj u v) : Arc l u v ∨ Arc l v u :=
    he.2.2
  have orient {u v : Fin n} (he : (part G l).Adj u v) (hlt : r u < r v) :
      (u.val, v.val, r u) ∈ l :=
    (src u v ((either he).resolve_right fun h => hlt.asymm (src v u h).2)).1
  suffices SpineRanks (part G l) r from this.isCaterpillarForest
  constructor
  · intro x y he
    exact (either he).elim (fun h => (src x y h).2.ne) (fun h => (src y x h).2.ne')
  · intro x y z hy hz hxy hxz
    exact Fin.ext (((hl _ (orient hy hxy) _ (orient hz hxz)).1 rfl).1)
  · intro x y z hy hz py pz hxy hxz
    exact Fin.ext ((hl _ (orient hy.symm hxy) _ (orient hz.symm hxz)).2.2 rfl py pz)

private theorem check_sound {n : ℕ} {es : List (ℕ × ℕ)} {c : Cert}
    (h : check (n, es) c = true) :
    WellFormed (n, es) ∧ CaterpillarArboricityTwoFeasible (n, es) := by
  obtain ⟨l, k⟩ := c
  obtain ⟨hw, hl, hk, hall⟩ := check_iff.mp h
  let G := Graph (n, es)
  have splitEdge (x y : Fin n) (he : G.Adj x y) :
      (part G l).Adj x y ↔ ¬(part G k).Adj x y := by
    have hne : l.any (matchesEdge (x.val, y.val)) ≠ k.any (matchesEdge (x.val, y.val)) := by
      rcases he.2 with hxy | hyx
      · exact hall _ hxy
      · have hswap (t : List Entry) : t.any (matchesEdge (x.val, y.val)) =
            t.any (matchesEdge (y.val, x.val)) := by
          rw [Bool.eq_iff_iff, any_matches, any_matches, or_comm]
        rw [hswap l, hswap k]
        exact hall _ hyx
    have hxy : x ≠ y := he.ne
    simp only [part, inf_adj, fromRel_adj, he, true_and, ← any_matches]
    cases h₁ : l.any (matchesEdge (x.val, y.val)) <;>
      cases h₂ : k.any (matchesEdge (x.val, y.val)) <;> simp_all
  refine ⟨hw, part G l, part G k, ?_, ?_, part_forest G hl, part_forest G hk⟩
  · apply le_antisymm (sup_le inf_le_left inf_le_left)
    intro x y he
    exact or_iff_not_imp_right.mpr (splitEdge x y he).mpr
  · exact SimpleGraph.disjoint_left.mpr fun x y he => (splitEdge x y he.1).mp he

/-- Orient the edges belonging to one forest by its ranks and record the lower rank.
The bound counts bits of `n`, not vertices. -/
private theorem entries {n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    {H : SimpleGraph (Fin n)} (hf : IsCaterpillarForest H) :
    ∃ l : List Entry, valid l = true ∧ (bitEncode l).length ≤ es.length * (10 * n.size + 5) ∧
      ∀ u v : Fin n, (u.val, v.val) ∈ es →
        (l.any (matchesEdge (u.val, v.val)) = true ↔ H.Adj u v) := by
  classical
  obtain ⟨r, hr, hb⟩ := hf.exists_spineRanks
  simp only [Nat.card_fin] at hb
  let U (e : {e // e ∈ es}) : Fin n := ⟨e.val.1, (hw.2 _ e.property).1⟩
  let V (e : {e // e ∈ es}) : Fin n := ⟨e.val.2, (hw.2 _ e.property).2.1⟩
  let record (x y : Fin n) : Entry := (x.val, y.val, r x)
  let orient (x y : Fin n) := if r x < r y then record x y else record y x
  let l := (es.attach.filter fun e => decide (H.Adj (U e) (V e))).map fun e => orient (U e) (V e)
  have spec (t) (ht : t ∈ l) : ∃ x y, H.Adj x y ∧ r x < r y ∧ t = record x y := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    have hadj := of_decide_eq_true (List.mem_filter.mp he).2
    unfold orient
    split
    · next h => exact ⟨_, _, hadj, h, rfl⟩
    · next h => exact ⟨_, _, hadj.symm, lt_of_le_of_ne (le_of_not_gt h) (hr.ne hadj).symm, rfl⟩
  refine ⟨l, ?_, ?_, ?_⟩
  · simp only [valid, List.all_eq_true, compatible_iff]
    intro s hs t ht
    obtain ⟨x, y, hxy, hlt, rfl⟩ := spec _ hs
    obtain ⟨u, v, huv, hlt', rfl⟩ := spec _ ht
    simp only [record, Fin.val_inj]
    constructor
    · rintro rfl
      exact ⟨hr.up hxy huv hlt hlt', rfl⟩
    constructor
    · rintro rfl
      exact hlt
    · rintro rfl px pu
      exact hr.down hxy.symm huv.symm px pu hlt hlt'
  · have hlen : l.length ≤ es.length := by
      simpa only [l, List.length_map, List.length_attach] using
        (List.length_filter_le (fun e => decide (H.Adj (U e) (V e))) es.attach)
    refine (PolyRaw.length_encode_list_le l (5 * n.size + 2) ?_).trans
      (Nat.mul_le_mul hlen (by omega))
    intro t ht
    obtain ⟨x, y, _, _, rfl⟩ := spec _ ht
    simp only [record, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size x.isLt.le
    have := Nat.size_le_size y.isLt.le
    have := Nat.size_le_size (hb x)
    omega
  · intro u v he
    constructor
    · intro h
      obtain ⟨t, ht, hm⟩ := List.any_eq_true.mp h
      obtain ⟨x, y, hadj, _, rfl⟩ := spec _ ht
      simp only [matchesEdge, record, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        Fin.val_inj] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · intro hadj
      let e : {e // e ∈ es} := ⟨(u.val, v.val), he⟩
      have hm : orient u v ∈ l := List.mem_map.mpr ⟨e, List.mem_filter.mpr
        ⟨List.mem_attach _ _, decide_eq_true hadj⟩, rfl⟩
      rw [any_matches]
      unfold orient at hm
      split at hm
      · exact Or.inl ⟨_, hm⟩
      · exact Or.inr ⟨_, hm⟩

/-- A well-formed instance whose graph decomposes into two edge-disjoint caterpillar forests has an
accepted certificate of encoded length at most `30 (N + 1)²`, where `N` is the length of the
encoding of the instance. -/
private theorem check_complete {n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    (hf : CaterpillarArboricityTwoFeasible (n, es)) : ∃ c : Cert, check (n, es) c = true ∧
      (bitEncode c).length ≤ 30 * ((bitEncode (n, es)).length + 1) ^ 2 := by
  obtain ⟨H, K, hunion, hdisj, hH, hK⟩ := hf
  obtain ⟨l, hl, hll, hlE⟩ := entries hw hH
  obtain ⟨k, hk, hkl, hkE⟩ := entries hw hK
  refine ⟨(l, k), check_iff.mpr ⟨hw, hl, hk, ?_⟩, ?_⟩
  · rintro ⟨a, b⟩ he heq
    obtain ⟨ha, hb, hne, _⟩ := hw.2 _ he
    let u : Fin n := ⟨a, ha⟩
    let v : Fin n := ⟨b, hb⟩
    have he' : (H ⊔ K).Adj u v := by
      rw [hunion]
      exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    have hiff : H.Adj u v ↔ K.Adj u v := (hlE u v he).symm.trans
      ((iff_of_eq (congrArg (· = true) heq)).trans (hkE u v he))
    exact SimpleGraph.disjoint_left.mp hdisj u v (he'.elim id hiff.mpr) (he'.elim hiff.mp id)
  · have hes := PolyRaw.length_le_encode_list es
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    nlinarith

/-- **CATERPILLAR ARBORICITY AT MOST 2 belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem caterpillarArboricityTwo_mem_NP :
    caterpillarArboricityTwoDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))
  have dl := polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_prod cl cl) (polyDecodable_prod dl dl)
    (P := fun i => WellFormed i ∧ CaterpillarArboricityTwoFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound) (30 * (Polynomial.X + 1) ^ 2) fun i h => ?_
  · cases h : bitDecode (α := CaterpillarArboricityTwoInstance) x <;>
      simp [caterpillarArboricityTwoDec, h]
  · simpa using check_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo
