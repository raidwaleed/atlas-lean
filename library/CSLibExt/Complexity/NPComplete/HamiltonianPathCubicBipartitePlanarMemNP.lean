/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirectedDefs
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import MathlibExt.Combinatorics.SimpleGraph.PlanarRanks
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatFrames
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts

/-!
# Hamiltonian path on cubic bipartite planar graphs belongs to NP

The decision problem asks whether a nonempty finite simple undirected graph, given by an edge
list, is cubic, bipartite and straight-line planar and has a Hamiltonian path. The endpoints
are not specified. Undecodable bitstrings and malformed instances are rejected.
-/

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubicBipartitePlanar

open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
  (HamiltonianPathUndirectedInstance Graph HamiltonianPathUndirectedFeasible)

open Classical in
/-- Well-formedness of an instance: a well-formed HAMILTONIAN PATH instance (`0 < n`, a simple
graph given by an edge list) that is bipartite, cubic and planar. -/
@[expose] public def WellFormed (i : HamiltonianPathUndirectedInstance) : Prop :=
  HamiltonianPathUndirected.WellFormed i ∧ (Graph i).IsBipartite ∧ (Graph i).IsRegularOfDegree 3 ∧
    (Graph i).IsPlanar

open Classical in
/-- HAMILTONIAN PATH on cubic bipartite planar graphs as a decision problem over bitstrings. -/
@[expose] public noncomputable def hamiltonianPathCubicBipartitePlanarDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := HamiltonianPathUndirectedInstance) x with
  | some i => decide (WellFormed i ∧
      HamiltonianPathUndirected.HamiltonianPathUndirectedFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open HamiltonianCircuitRegular (linked linked_iff linkedRaw linkedRaw_eq polyLinked sameNat
  covers_vertices checkRegular checkRegular_iff polyCheckRegular vertexCount_le)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Cert := List ℕ × List Row

private def colour (a : Row) : Fin 2 := if a.2.1 = 0 then 0 else 1

private def separate (a b c : Row) : Bool :=
  decide (c.1 = a.1) || decide (c.1 = b.1) ||
  (decide (a.2.2.1 < c.2.2.1) && decide (b.2.2.1 < c.2.2.1)) ||
  (decide (a.2.2.2.1 < c.2.2.2.1) && decide (b.2.2.2.1 < c.2.2.2.1)) ||
  (decide (a.2.2.2.2 < c.2.2.2.2) && decide (b.2.2.2.2 < c.2.2.2.2))

-- Comparing a row with itself tests the one-vertex separation condition.
private def compatible (E : Edges) (R : List Row) (a b : Row) : Bool :=
  separate a a b && (!linked E a.1 b.1 ||
    (decide (colour a ≠ colour b) && R.all (separate a b)))

open Classical in
private def Pass (i : HamiltonianPathUndirectedInstance) (V : List ℕ) (R : List Row) : Prop :=
  HamiltonianPathUndirected.WellFormed i ∧ V.Nodup ∧ V.length = i.1 ∧ (∀ a ∈ V, a < i.1) ∧
    (Graph i).IsRegularOfDegree 3 ∧ V.IsChain (fun a b => linked i.2 a b = true) ∧
    (∀ a ∈ V, ∃ r ∈ R, r.1 = a) ∧ ∀ a ∈ R, ∀ b ∈ R, compatible i.2 R a b = true

private theorem sound {i : HamiltonianPathUndirectedInstance} {V : List ℕ} {R : List Row}
    (h : Pass i V R) : WellFormed i ∧ HamiltonianPathUndirectedFeasible i := by
  classical
  obtain ⟨hi, hd, hl, hb, hr, hc, cover, good⟩ := h
  have hall := covers_vertices hd hl hb
  choose row mem val using fun a : Fin i.1 => cover a (hall a)
  have edge {a b} (e : (Graph i).Adj a b) : colour (row a) ≠ colour (row b) ∧
      ∀ c ∈ R, separate (row a) (row b) c = true := by
    have he : linked i.2 a b = true := (linked_iff (i := i) a b).mpr e
    have hh := (Bool.and_eq_true _ _ |>.mp (good _ (mem a) _ (mem b))).2
    simpa only [val, he, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] using hh
  refine ⟨⟨hi, ⟨SimpleGraph.Coloring.mk (fun a => colour (row a)) fun he => (edge he).1⟩,
    hr, ?_⟩, ?_⟩
  · apply SimpleGraph.PlanarRanks.planar_of_ranks (x := fun a => (row a).2.2.1)
      (y := fun a => (row a).2.2.2.1) (z := fun a => (row a).2.2.2.2)
    · intro a b hn
      have ht : separate (row a) (row a) (row b) = true :=
        (Bool.and_eq_true _ _ |>.mp (good _ (mem a) _ (mem b))).1
      simpa [separate, val, (Fin.val_injective.ne hn).symm, or_assoc] using ht
    · intro a b e c hca hcb
      simpa [separate, val, Fin.val_injective.ne hca, Fin.val_injective.ne hcb, or_assoc]
        using (edge e).2 _ (mem c)
  · let L : List (Fin i.1) := V.pmap (fun a ha => ⟨a, ha⟩) hb
    have hL : L.map Fin.val = V := by unfold L; rw [List.map_pmap]; simp
    refine ⟨L, List.Nodup.of_map Fin.val (by rw [hL]; exact hd),
      by rw [← List.length_map (f := Fin.val), hL, hl], ?_, ?_⟩
    · intro v
      obtain ⟨w, hw, eq⟩ := List.mem_map.mp (show v.val ∈ L.map Fin.val by rw [hL]; exact hall v)
      exact Fin.ext eq ▸ hw
    · have hchain : L.IsChain (Graph i).Adj := by
        apply List.isChain_of_isChain_map (S := fun a b => linked i.2 a b = true)
          Fin.val (fun a b => (linked_iff (i := i) a b).mp)
        rw [hL]; exact hc
      exact List.isChain_iff_getElem.mp hchain

private theorem complete {i : HamiltonianPathUndirectedInstance} (hw : WellFormed i)
    (hf : HamiltonianPathUndirectedFeasible i) :
    ∃ V R, Pass i V R ∧ R.length = i.1 ∧ ∀ a ∈ R, a.1 < i.1 ∧ a.2.1 < 2 ∧
      a.2.2.1 < i.1 ∧ a.2.2.2.1 < i.1 ∧ a.2.2.2.2 < i.1 := by
  classical
  obtain ⟨hi, ⟨C⟩, hr, hp⟩ := hw
  obtain ⟨x, y, z, bound, point, edge⟩ := SimpleGraph.PlanarRanks.exists_of_planar hp
  obtain ⟨L, hd, hl, hall, chain⟩ := hf
  let V := L.map Fin.val
  let row := fun a : Fin i.1 => (a.val, (C a).val, x a, y a, z a)
  let R := L.map row
  have hb (a : ℕ) (ha : a ∈ V) : a < i.1 := by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    exact v.isLt
  have col (a : Fin i.1) : colour (row a) = C a := by
    apply Fin.ext
    simp only [row, colour]
    split <;> simp <;> omega
  refine ⟨V, R, ⟨hi, hd.map Fin.val_injective, by simp [V, hl], hb, hr, ?_, ?_, ?_⟩,
    by simp [R, hl], ?_⟩
  · exact List.isChain_map_of_isChain (S := fun a b => linked i.2 a b = true)
      Fin.val (fun a b => (linked_iff (i := i) a b).mpr) (List.isChain_iff_getElem.mpr chain)
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    exact ⟨row v, List.mem_map_of_mem hv, rfl⟩
  · intro a ha b hb'
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb'
    rw [compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, col, col]
    constructor
    · by_cases h : v = u
      · simp [separate, h]
      simpa [separate, row, Fin.ext_iff.mp, Fin.val_injective.ne h, or_assoc] using
        point u v (Ne.symm h)
    · by_cases h : (Graph i).Adj u v
      · refine .inr ⟨decide_eq_true (C.valid h), List.all_eq_true.mpr ?_⟩
        intro c hc
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hc
        by_cases hu : w = u
        · simp [separate, hu]
        by_cases hv : w = v
        · simp [separate, hv]
        simpa [separate, row, Fin.val_injective.ne hu, Fin.val_injective.ne hv, or_assoc]
          using edge u v h w hu hv
      · exact .inl (Bool.not_eq_true' _ |>.mpr (Bool.eq_false_iff.mpr
          (mt (linked_iff (i := i) u v).mp h)))
  · intro a ha
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨u.isLt, (C u).isLt, by simpa using bound u⟩

/-! ### Checking framed bitstrings -/

private def rowOf (p : Bits) : Row :=
  let q := afterFrame p
  let r := afterFrame q
  let s := afterFrame r
  (decodeNat (firstFrame p), decodeNat (firstFrame q), decodeNat (firstFrame r),
    decodeNat (firstFrame s), decodeNat (afterFrame s))

private theorem rowOf_eq {p : Bits} {r : Row} (h : bitDecode p = some r) : rowOf p = r := by
  obtain ⟨ha, h⟩ := decode_pair_fields h
  obtain ⟨hb, h⟩ := decode_pair_fields h
  obtain ⟨hc, h⟩ := decode_pair_fields h
  obtain ⟨hd, he⟩ := decode_pair_fields h
  simp only [rowOf, Option.some.inj ha, Option.some.inj hb, Option.some.inj hc,
    Option.some.inj hd, Option.some.inj he]

private def apart (ab c : Bits) :=
  separate (rowOf (firstFrame ab)) (rowOf (afterFrame ab)) (rowOf c)

private def checkPair (ctx b : Bits) :=
  let a := firstFrame ctx
  let E := firstFrame (afterFrame ctx)
  let R := afterFrame (afterFrame ctx)
  separate (rowOf a) (rowOf a) (rowOf b) &&
    (!linkedRaw E (firstFrame a) (firstFrame b) ||
      (decide (colour (rowOf a) ≠ colour (rowOf b)) && allF apart (delimit a ++ b) R))

private def checkRow (c a : Bits) := allF checkPair (delimit a ++ c) (afterFrame c)

private def covered (r a : Bits) :=
  anyF (fun v b => decide (decodeNat (firstFrame b) = decodeNat v)) a r

-- Pad both ends with the out-of-range vertex count. This checks only consecutive edges.
private def step (x a b : Bits) : Bool :=
  sameNat a (firstFrame x) || sameNat b (firstFrame x) || linkedRaw (afterFrame x) a b

private def check (x V R : Bits) : Bool :=
  let n := delimit (firstFrame x)
  decide (decodeNat [] < decodeNat (firstFrame x)) && checkRegular 3 x V &&
    all2 step x (n ++ V) (V ++ n) && allF covered R V &&
    allF checkRow (delimit (afterFrame x) ++ R) R

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := HamiltonianPathUndirectedInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && check q.1 (firstFrame q.2) (afterFrame q.2)

private theorem rows_eq {e r : Bits} {E : Edges} {R : List Row} (he : bitDecode e = some E)
    (hr : bitDecode r = some R) :
    allF checkRow (delimit e ++ r) r = R.all fun a => R.all (compatible E R a) := by
  apply allF_decode hr
  intro a u hu
  simp only [checkRow, afterFrame_delimit]
  apply allF_decode hr
  intro b v hv
  have hh : allF apart (delimit a ++ b) r = R.all (separate u v) := by
    apply allF_decode hr
    intro c w hw
    simp only [apart, firstFrame_delimit, afterFrame_delimit, rowOf_eq hu, rowOf_eq hv, rowOf_eq hw]
  simp only [checkPair, firstFrame_delimit, afterFrame_delimit, linkedRaw_eq he,
    Option.some.inj (decode_pair_fields hu).1, Option.some.inj (decode_pair_fields hv).1,
    rowOf_eq hu, rowOf_eq hv, hh, compatible]

private theorem covered_eq {s r : Bits} {V : List ℕ} {R : List Row}
    (hs : bitDecode s = some V) (hr : bitDecode r = some R) :
    allF covered r s = V.all fun a => R.any fun b => decide (b.1 = a) := by
  apply allF_decode hs
  intro y a ha
  apply anyF_decode hr
  intro z b hb
  simp only [Option.some.inj ha, Option.some.inj (decode_pair_fields hb).1]

private theorem padded_chain (n : ℕ) (E : Edges) (V : List ℕ) (hb : ∀ a ∈ V, a < n) :
    (n :: V ++ [n]).IsChain (fun a b => (decide (a = n) || decide (b = n) || linked E a b) = true)
      ↔ V.IsChain (fun a b => linked E a b = true) := by
  induction V with
  | nil => simp
  | cons a V ih =>
    cases V with
    | nil => simp
    | cons b V =>
      have ha := (hb a (by simp)).ne
      have hbb := (hb b (by simp)).ne
      specialize ih (fun c hc => hb c (by simp [hc]))
      simp only [List.cons_append, List.isChain_cons_cons, Bool.or_eq_true, decide_eq_true_eq,
        ha, hbb, true_or, true_and, false_or] at ih ⊢
      rw [ih]

private theorem check_iff {x s r : Bits} {i : HamiltonianPathUndirectedInstance}
    {V : List ℕ} {R : List Row} (hx : bitDecode x = some i) (hs : bitDecode s = some V)
    (hr : bitDecode r = some R) : check x s r = true ↔ Pass i V R := by
  classical
  obtain ⟨hN, hE⟩ := decode_pair_fields hx
  have hn := Option.some.inj hN
  have hc (hb : ∀ a ∈ V, a < i.1) :
      all2 step x (delimit (firstFrame x) ++ s) (s ++ delimit (firstFrame x)) = true ↔
      V.IsChain (fun a b => linked i.2 a b = true) := by
    obtain ⟨hp, hq⟩ := decode_nat_ends hs (firstFrame x)
    rw [hn] at hp hq
    rw [all2_decode (Q := fun a b => decide (a = i.1) || decide (b = i.1) || linked i.2 a b)
      hp hq (fun a b v u ha hb' => by
        simp only [step, sameNat, linkedRaw_eq hE, hn, Option.some.inj ha, Option.some.inj hb']),
      ← padded_chain i.1 i.2 V hb,
      List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip, Bool.and_eq_true,
      decide_eq_true_iff, List.all_eq_true]
    exact and_congr_right fun _ => ⟨fun h _ _ hmem => h _ hmem, fun h ⟨_, _⟩ hmem => h hmem⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, show decodeNat [] = 0 from rfl,
    hn, checkRegular_iff hx hs, covered_eq hs hr, rows_eq hE hr, List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨hn, he, hp, hd, hl, hb, hg⟩, h⟩, cover⟩, good⟩
    exact ⟨⟨hn, he, hp⟩, hd, hl, hb, hg, (hc hb).mp h, cover, good⟩
  · rintro ⟨⟨hn, he, hp⟩, hd, hl, hb, hg, h, cover, good⟩
    exact ⟨⟨⟨⟨hn, he, hp, hd, hl, hb, hg⟩, (hc hb).mpr h⟩, cover⟩, good⟩

/-! ### Polynomial running time -/

private theorem polySeparate {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => separate (rowOf (a s)) (rowOf (b s)) (rowOf (c s)) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have x := (t.comp t).comp f
  have y := ((t.comp t).comp t).comp f
  have z := ((t.comp t).comp t).comp t
  have hid := combine Bool.or (polyNatEq (hc.comp f) (ha.comp f))
    (polyNatEq (hc.comp f) (hb.comp f))
  have both {g : Bits → Bits} (hg : IsPolyTime g) := combine Bool.and
    (polyNatLt (ha.comp hg) (hc.comp hg)) (polyNatLt (hb.comp hg) (hc.comp hg))
  exact combine Bool.or (combine Bool.or (combine Bool.or hid (both x)) (both y)) (both z)

private theorem polyPair : IsPolyTime fun s => checkPair (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have a := f.comp f
  have b := t
  have hzero (g : Bits → Bits) (hg : IsPolyTime g) :=
    polyNatEq ((hg.comp t).comp f) (polyConst [])
  have hcol : IsPolyTime fun s => decide (colour (rowOf (firstFrame (firstFrame s))) ≠
      colour (rowOf (afterFrame s))) := by
    have h := combine (fun u v => decide ((if u then 0 else 1 : Fin 2) ≠
      (if v then 0 else 1 : Fin 2))) (hzero _ a) (hzero _ b)
    convert h using 1
    funext s
    by_cases p : decodeNat (firstFrame (afterFrame (firstFrame (firstFrame s)))) = 0 <;>
      by_cases q : decodeNat (firstFrame (afterFrame (afterFrame s))) = 0 <;>
      simp [Function.comp_apply, show decodeNat [] = 0 from rfl, rowOf, colour, p, q]
  have hap := polyAllF (P := apart) (polySeparate (f.comp f) (f.comp t) t)
    (polyPack a b) ((f.comp t).comp t)
  exact combine Bool.and (polySeparate a a b) (combine Bool.or
    (polyNotB (polyLinked ((f.comp t).comp f) (a.comp f) (b.comp f))) (combine Bool.and hcol hap))

private theorem polyCheck {X V R : Bits → Bits} (hx : IsPolyTime X) (hv : IsPolyTime V)
    (hr : IsPolyTime R) : IsPolyTime fun s => check (X s) (V s) (R s) := by
  have f := polyFirstFrame
  have t := polyAfterFrame
  have n := hx.comp f
  have e := hx.comp t
  have hg := combine Bool.and (polyNatLt (polyConst []) n) (polyCheckRegular 3 hx hv)
  have hc := polyAll2 (P := step) (combine Bool.or (combine Bool.or
    (polyNatEq (t.comp f) (f.comp f)) (polyNatEq (t.comp t) (f.comp f)))
    (polyLinked (f.comp t) (t.comp f) (t.comp t))) hx (polyPack n hv)
    (polyAppend hv (n.comp polyDelimit))
  have horder := combine Bool.and hg hc
  have hcover := polyAllF (P := covered) (polyAnyF
    (P := fun v b => decide (decodeNat (firstFrame b) = decodeNat v)) (polyNatEq (t.comp f) f) t f)
    hr hv
  have hrows := polyAllF (P := checkRow) (polyAllF polyPair (polyPack t f) (f.comp t))
    (polyPack e hr) hr
  exact combine Bool.and (combine Bool.and horder hcover) hrows

private theorem polyVerify : IsPolyTime verify := by
  have hbits : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hbits
  have hw := polyAfterFrame.comp hbits
  have n := polyDecodable_nat
  have hI : PolyDecodable HamiltonianPathUndirectedInstance :=
    polyDecodable_prod n (polyDecodable_list (polyDecodable_prod n n))
  have hR : PolyDecodable Row := polyDecodable_prod n (polyDecodable_prod n
    (polyDecodable_prod n (polyDecodable_prod n n)))
  have hC : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list n) (polyDecodable_list hR)
  have hdec := combine Bool.and (hI _ hx) (hC _ hw)
  refine polyFromRaw (combine Bool.and hdec
    (polyCheck hx (hw.comp polyFirstFrame) (hw.comp polyAfterFrame))) ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Certificate length -/

private theorem rowLength (R : List Row) (n : ℕ)
    (h : ∀ a ∈ R, a.1 < n ∧ a.2.1 < 2 ∧ a.2.2.1 < n ∧ a.2.2.2.1 < n ∧ a.2.2.2.2 < n) :
    (bitEncode R).length ≤ R.length * (18 * n + 17) := by
  induction R with
  | nil => rw [List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0
  | cons a R ih =>
    obtain ⟨hu, hc, hx, hy, hz⟩ := h a (by simp)
    specialize ih (fun b hb => h b (by simp [hb]))
    have hsize {u : ℕ} (hu : u < n) : u.size ≤ n :=
      Nat.size_le.mpr (hu.trans (Nat.lt_two_pow_self (n := n)))
    have hc' : a.2.1.size ≤ 2 := Nat.size_le.mpr (by omega)
    have hu' := hsize hu
    have hx' := hsize hx
    have hy' := hsize hy
    have hz' := hsize hz
    change (delimit (delimit (bitEncode a.1) ++ (delimit (bitEncode a.2.1) ++
      (delimit (bitEncode a.2.2.1) ++ (delimit (bitEncode a.2.2.2.1) ++
        bitEncode a.2.2.2.2)))) ++ bitEncode R).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, Nat.add_mul]
    omega

private theorem short {x : Bits} {i : HamiltonianPathUndirectedInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) {V : List ℕ} {R : List Row} (hp : Pass i V R) (hl : R.length = i.1)
    (hb : ∀ a ∈ R, a.1 < i.1 ∧ a.2.1 < 2 ∧ a.2.2.1 < i.1 ∧ a.2.2.2.1 < i.1 ∧ a.2.2.2.2 < i.1) :
    (bitEncode (V, R)).length ≤ 100 * (x.length + 1) ^ 2 := by
  classical
  have hn' := vertexCount_le (by decide : 0 < 3) hx hw.2.2.1
  obtain ⟨-, -, hvlen, hvbound, -⟩ := hp
  have hv := bounded_nat_list_encode_length_le V i.1 hvlen.le hvbound
  have hr := rowLength R i.1 hb
  rw [hl] at hr
  change (delimit (bitEncode V) ++ bitEncode R).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith [Nat.mul_le_mul hn' hn']

/-- **HAMILTONIAN PATH on cubic bipartite planar graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem hamiltonianPathCubicBipartitePlanar_mem_NP :
    hamiltonianPathCubicBipartitePlanarDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := HamiltonianPathUndirectedInstance) x with
  | none => simp [hamiltonianPathCubicBipartitePlanarDec, hx, verify]
  | some i =>
    simp only [hamiltonianPathCubicBipartitePlanarDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨V, R, hp, hl, hb⟩ := complete hw hf
      obtain ⟨hs, hr⟩ := decode_pair_fields (bitDecode_bitEncode (V, R))
      refine ⟨bitEncode (V, R), by simpa using short hx hw hp hl hb, ?_⟩
      simp [verify, hx, (check_iff hx hs hr).mpr hp]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨hs, hr⟩ := decode_pair_fields hw
        exact sound ((check_iff hx hs hr).mp (Bool.and_eq_true _ _ |>.mp hv).2)

end MetaMathlibExt.Complexity.NPComplete.HamiltonianPathCubicBipartitePlanar
