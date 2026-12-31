/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueHamiltonianDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.HamiltonianCycle

/-!
# CLIQUE on Hamiltonian graphs belongs to NP

The verifier checks the decoded edge list for out-of-range endpoints, loops and repeated
edges in either orientation. It checks `n ≥ 3`, `K > 0`, a cyclic listing of all `n` vertices
and a list of `K` distinct vertices forming a clique. The list checks run on canonical
encodings of the decoded values.

Every vertex of a Hamiltonian graph with `n ≥ 3` occurs among the edge endpoints. Even with
binary `n`, a yes-instance with canonical encoding of length `m` has an accepted pair of
lists of encoded length at most `24 * (m + 1) ^ 2`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open GraphColoring (GraphColoringInstance Graph)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameCount
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool

/-! ### Lists of distinct vertices -/

-- A finite-state scan emits a bit only if the last input bit was zero.
private def badEnd (b : Bool) : Bits := if b then [] else [false]

private def canonical (p : Bits) : Bool :=
  (scan (fun _ b => (b, [])) badEnd true p).isEmpty

private theorem canonical_iff (p : Bits) : canonical p = true ↔ encodeNat (decodeNat p) = p := by
  have hs : ∀ (l : Bits) (q : Bool), scan (fun _ b => (b, [])) badEnd q l =
      badEnd (l.getLast?.getD q) := by
    intro l
    induction l with
    | nil => intro q; rfl
    | cons b l ih =>
      intro q
      rw [scan, List.nil_append, ih]
      cases l with
      | nil => rfl
      | cons c cs =>
        rw [List.getLast?_cons_cons, List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil c cs)]
        rfl
  rw [canonical, hs, ← normalizeNat_eq_encode_decode, normalizeNat]
  cases h : p.getLast? with
  | none => simp [badEnd]
  | some b => cases b <;> simp [badEnd]

private def vertices (N D W : Bits) : Bool :=
  frameCountEq D W && countCheck false W [true, true] &&
    allF (fun n u => canonical u && decide (decodeNat u < decodeNat n)) N W

private def code {n : ℕ} (v : Fin n) : Bits := encodeNat v.val

private def listing {n : ℕ} (l : List (Fin n)) : Bits := ((l.map code).map delimit).flatten

private theorem listing_eq {n : ℕ} (l : List (Fin n)) : listing l = bitEncode (l.map Fin.val) := by
  change _ = (((l.map Fin.val).map encodeNat).map delimit).flatten
  simp [listing, code, Function.comp_def]

private theorem vertices_iff {N D W : Bits} {n d : ℕ} (hn : decodeNat N = n)
    (hd : decodeNat D = d) : vertices N D W = true ↔
      ∃ l : List (Fin n), W = listing l ∧ l.Nodup ∧ l.length = d := by
  have counts (ps : List Bits) :
      (ps.all fun p => decide ([true, true].length ≤ ps.count p) == false) = true ↔ ps.Nodup := by
    simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, not_le,
      List.nodup_iff_count_le_one]
    refine ⟨fun h p => ?_, fun h p _ => Nat.lt_succ_of_le (h p)⟩
    by_cases hp : p ∈ ps
    · exact Nat.le_of_lt_succ (h p hp)
    · simp [List.count_eq_zero_of_not_mem hp]
  have spec (ps : List Bits) (hp : undelimitBlocks W = some ps) : vertices N D W = true ↔
      ps.length = d ∧ ps.Nodup ∧ ∀ p ∈ ps, encodeNat (decodeNat p) = p ∧ decodeNat p < n := by
    simp only [vertices, frameCountEq, countCheck, allF, hp, hn, hd, Bool.and_eq_true,
      decide_eq_true_eq, and_assoc]
    rw [counts]
    simp only [List.all_eq_true, Bool.and_eq_true, canonical_iff, decide_eq_true_eq]
  constructor
  · intro h
    cases hp : undelimitBlocks W with
    | none => simp [vertices, frameCountEq, hp] at h
    | some ps =>
      obtain ⟨hl, hnd, hb⟩ := (spec ps hp).mp h
      let l : List (Fin n) := ps.attach.map fun p => ⟨decodeNat p.val, (hb _ p.property).2⟩
      have he : l.map code = ps := by
        unfold l
        rw [List.map_map]
        refine (List.map_congr_left (g := Subtype.val) ?_).trans (List.attach_map_subtype_val ps)
        exact fun p _ => (hb _ p.property).1
      refine ⟨l, ?_, List.Nodup.of_map code (he.symm ▸ hnd), ?_⟩
      · rw [listing, he, ← blocks_decode_sound hp]
      · simpa [l] using hl
  · rintro ⟨l, rfl, hnd, hl⟩
    rw [spec (l.map code) (undelimitBlocks_flatten_delimit _)]
    have hi : Function.Injective (code (n := n)) := fun a b h =>
      Fin.ext (by simpa [code] using congrArg decodeNat h)
    refine ⟨by simpa, hnd.map hi, ?_⟩
    simp [code]

/-! ### Adjacency, including the closing edge -/

private def matchesEnds (uv e : Bits) : Bool :=
  let u := decodeNat (firstFrame uv)
  let v := decodeNat (afterFrame uv)
  let a := decodeNat (firstFrame e)
  let b := decodeNat (afterFrame e)
  (decide (a = u) && decide (b = v)) || (decide (a = v) && decide (b = u))

/-- Given a decodable edge list, test whether the two binary labels are distinct and
occur as an edge in either orientation. This does not check the vertex range. -/
public def edge (E u v : List Bool) : Bool :=
  !decide (decodeNat u = decodeNat v) && anyF matchesEnds (delimit u ++ v) E

/-- When the edge list decodes, the edge test compares decoded labels, including
noncanonical encodings, and excludes loops. -/
public theorem edge_iff_decoded {es : List (ℕ × ℕ)} {E : List Bool} (hE : bitDecode E = some es)
    (u v : List Bool) : edge E u v = true ↔ decodeNat u ≠ decodeNat v ∧
      ((decodeNat u, decodeNat v) ∈ es ∨ (decodeNat v, decodeNat u) ∈ es) := by
  have hm : anyF matchesEnds (delimit u ++ v) E = es.any fun p =>
      decide (p = (decodeNat u, decodeNat v) ∨ p = (decodeNat v, decodeNat u)) := by
    refine anyF_decode hE fun e p he => ?_
    obtain ⟨ha, hb⟩ := decode_pair_fields he
    simp only [matchesEnds, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha,
      Option.some.inj hb, Prod.ext_iff, Bool.decide_and, Bool.decide_or]
  rw [edge, hm]
  simp [List.any_eq_true, and_or_left, exists_or]

private theorem edge_iff {i : GraphColoringInstance} {E : Bits} (hE : bitDecode E = some i.2.1)
    (u v : Fin i.1) : edge E (code u) (code v) = true ↔ (Graph i).Adj u v := by
  rw [edge_iff_decoded hE]
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, code, Fin.ext_iff]

private def tour (E W : Bits) : Bool :=
  all2 edge E W (afterFrame W ++ delimit (firstFrame W))

private theorem tour_iff {i : GraphColoringInstance} {E : Bits} (hE : bitDecode E = some i.2.1)
    (a : Fin i.1) (l : List (Fin i.1)) : tour E (listing (a :: l)) = true ↔
      (a :: l ++ [a]).IsChain (Graph i).Adj := by
  have hs : afterFrame (listing (a :: l)) ++ delimit (firstFrame (listing (a :: l))) =
      listing (l ++ [a]) := by simp [listing]
  rw [tour, hs, listing, listing, all2_frames, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  let R := fun u v => edge E u v = true
  have ht : List.Forall₂ R ((a :: l).map code) ((l ++ [a]).map code) ↔
      (a :: l ++ [a]).IsChain (Graph i).Adj := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.isChain_cons_append_singleton_iff_forall₂]
    simp only [R, edge_iff hE]
  rw [← ht, List.forall₂_iff_zip]
  simp only [R, Prod.forall]

private def row (ctx u : Bits) : Bool :=
  allF (fun p v => decide (decodeNat (afterFrame p) = decodeNat v) ||
    edge (firstFrame p) (afterFrame p) v) (delimit (firstFrame ctx) ++ u) (afterFrame ctx)

private def clique (E S : Bits) : Bool := allF row (delimit E ++ S) S

private theorem clique_iff {i : GraphColoringInstance} {E : Bits} (hE : bitDecode E = some i.2.1)
    (l : List (Fin i.1)) : clique E (listing l) = true ↔
      (Graph i).IsClique (l.toFinset : Set (Fin i.1)) := by
  simp only [clique, row, listing, allF, undelimitBlocks_flatten_delimit, firstFrame_delimit,
    afterFrame_delimit, List.all_eq_true, List.forall_mem_map, Bool.or_eq_true,
    decide_eq_true_eq, edge_iff hE]
  simp only [code, decode_encodeNat, ← Fin.ext_iff, SimpleGraph.IsClique, Set.Pairwise,
    Finset.mem_coe, List.mem_toFinset, or_iff_not_imp_left]

/-- For a decoded edge list, check a canonical list of exactly `K` distinct vertices below
`N` forming a clique. This does not check graph well-formedness or positivity of `K`. -/
public def cliqueCertificate (N E K S : List Bool) : Bool :=
  vertices N K S && clique E S

/-- For raw fields decoding to the given instance, the clique certificate accepts precisely
encodings of repetition-free lists of the requested length forming a clique. -/
public theorem cliqueCertificate_iff {i : GraphColoringInstance} {N E K : List Bool}
    (hn : decodeNat N = i.1) (he : bitDecode E = some i.2.1) (hk : decodeNat K = i.2.2)
    (S : List Bool) : cliqueCertificate N E K S = true ↔
      ∃ l : List (Fin i.1), S = bitEncode (l.map Fin.val) ∧ l.Nodup ∧ l.length = i.2.2 ∧
        (Graph i).IsClique (l.toFinset : Set (Fin i.1)) := by
  rw [cliqueCertificate, Bool.and_eq_true, vertices_iff hn hk]
  constructor
  · rintro ⟨⟨l, rfl, hd, hlen⟩, hc⟩
    exact ⟨l, listing_eq l, hd, hlen, (clique_iff (i := i) he l).mp hc⟩
  · rintro ⟨l, rfl, hd, hlen, hc⟩
    rw [← listing_eq]
    exact ⟨⟨l, rfl, hd, hlen⟩, (clique_iff (i := i) he l).mpr hc⟩

/-! ### The verifier on decoded instances and pairs of vertex lists -/

private def check (z : GraphColoringInstance × List ℕ × List ℕ) : Bool :=
  let i := z.1
  let es := i.2.1
  decide (es.dedup = es) &&
    (es.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
      !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ es)) &&
    decide (2 < i.1) && decide (0 < i.2.2) &&
    (vertices (encodeNat i.1) (encodeNat i.1) (bitEncode z.2.1) &&
      tour (bitEncode es) (bitEncode z.2.1) &&
      cliqueCertificate (encodeNat i.1) (bitEncode es) (encodeNat i.2.2) (bitEncode z.2.2))

private theorem check_iff (i : GraphColoringInstance) (w s : List ℕ) :
    check (i, w, s) = true ↔
      i.2.1.Nodup ∧ (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
      3 ≤ i.1 ∧ 0 < i.2.2 ∧
      (∃ l : List (Fin i.1), bitEncode w = listing l ∧ l.Nodup ∧ l.length = i.1) ∧
      tour (bitEncode i.2.1) (bitEncode w) = true ∧
      ∃ l : List (Fin i.1), bitEncode s = bitEncode (l.map Fin.val) ∧ l.Nodup ∧ l.length = i.2.2 ∧
        (Graph i).IsClique (l.toFinset : Set (Fin i.1)) := by
  have hn := decode_encodeNat i.1
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, and_assoc, vertices_iff hn hn,
    cliqueCertificate_iff (i := i) hn (bitDecode_bitEncode _) (decode_encodeNat _)]
  rfl

private theorem sound (i : GraphColoringInstance) (c : List ℕ × List ℕ)
    (hv : check (i, c) = true) : WellFormed i ∧ CliqueHamiltonianFeasible i := by
  obtain ⟨hd, he, hn, hk, ⟨W, hw, hnd, hl⟩, ht, S, -, hsd, hsl, hcl⟩ :=
    (check_iff i c.1 c.2).mp hv
  rw [hw] at ht
  have hcard : S.toFinset.card = i.2.2 := (List.toFinset_card_of_nodup hsd).trans hsl
  have hkn := Finset.card_le_univ S.toFinset
  rw [hcard, Fintype.card_fin] at hkn
  refine ⟨⟨⟨hd, he⟩, hk, hkn, hn, ?_⟩, S.toFinset, hcard.ge, hcl⟩
  cases W with
  | nil => simp at hl; omega
  | cons a l =>
    have hp := List.perm_append_singleton a l
    have hd := hp.nodup_iff.mpr hnd
    have hu : (l ++ [a]).toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [List.toFinset_card_of_nodup hd, hp.length_eq, hl, Fintype.card_fin])
    refine SimpleGraph.IsHamiltonian.of_cyclic_list _ (a :: l ++ [a]) (by simp) ?_
      ((tour_iff (i := i) (bitDecode_bitEncode _) a l).mp ht) hd ?_ ?_
    · rw [List.getLast_append_singleton]; rfl
    · intro v
      exact List.mem_toFinset.mp (hu.symm ▸ Finset.mem_univ v)
    · simpa [← hl] using hn

-- Every vertex occurs among the endpoints. In particular, binary n cannot make a yes-instance
-- with an exponentially long tour relative to the input.
private theorem vertices_le_endpoints {i : GraphColoringInstance} (hw : WellFormed i) :
    i.1 ≤ 2 * i.2.1.length := by
  let ends := i.2.1.flatMap fun e => [e.1, e.2]
  have h3 := hw.2.2.2.1
  let : Nontrivial (Fin i.1) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hsub : Finset.range i.1 ⊆ ends.toFinset := by
    intro v hv
    obtain ⟨u, hu⟩ := hw.2.2.2.2.connected.preconnected.exists_adj_of_nontrivial
      ⟨v, Finset.mem_range.mp hv⟩
    change _ ∧ ((v, u.val) ∈ i.2.1 ∨ (u.val, v) ∈ i.2.1) at hu
    apply List.mem_toFinset.mpr
    rcases hu.2 with h | h
    · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
    · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
  have h := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  simpa [ends, List.length_flatMap, Nat.mul_comm] using h

private theorem complete (i : GraphColoringInstance) (hw : WellFormed i)
    (hf : CliqueHamiltonianFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤ 24 * ((bitEncode i).length + 1) ^ 2 := by
  classical
  have hsize := vertices_le_endpoints hw
  obtain ⟨⟨hd, he⟩, hk, hkn, hn, hh⟩ := hw
  obtain ⟨a, p, hp⟩ := hh (by rw [Fintype.card_fin]; omega)
  let W := p.dropLast.support
  have hwl : W.length = i.1 := hp.isHamiltonian_dropLast.length_support.trans (Fintype.card_fin _)
  obtain ⟨T, hT, hcl⟩ := hf
  obtain ⟨S, hs, hsl⟩ := Finset.exists_subset_card_eq hT
  refine ⟨(W.map Fin.val, S.toList.map Fin.val), ?_, ?_⟩
  · refine (check_iff i _ _).mpr ⟨hd, he, hn, hk,
      ⟨W, (listing_eq W).symm, hp.isHamiltonian_dropLast.isPath.support_nodup, hwl⟩, ?_,
      S.toList, rfl, S.nodup_toList, S.length_toList.trans hsl, ?_⟩
    · rw [← listing_eq]
      have hwc : (W ++ [a]).IsChain (Graph i).Adj := by
        rw [SimpleGraph.Walk.support_dropLast_concat hp.not_nil]
        exact p.isChain_adj_support
      have ha : W.head? = some a := by
        rw [List.head?_eq_some_head p.dropLast.support_ne_nil, SimpleGraph.Walk.head_support]
      generalize W = l at ha hwc ⊢
      cases l with
      | nil => simp at ha
      | cons b l =>
        simp only [List.head?_cons, Option.some.injEq] at ha
        exact (tour_iff (i := i) (bitDecode_bitEncode _) b l).mpr (ha.symm ▸ hwc)
    · rw [Finset.toList_toFinset]
      exact fun _ hu _ hv hne => hcl (hs hu) (hs hv) hne
  · have hm : i.2.1.length ≤ (bitEncode i).length :=
      decoded_middle_list_length_le (bitDecode_bitEncode i)
    have hnx := hsize.trans (Nat.mul_le_mul_left 2 hm)
    have hW := bounded_nat_list_encode_length_le (W.map Fin.val) i.1 (by simp [hwl]) (by simp)
    have hS := bounded_nat_list_encode_length_le (S.toList.map Fin.val) i.1
      (by simpa [hsl] using hkn) (by simp)
    rw [PolyRaw.encode_pair, List.length_append, length_delimit]
    nlinarith [Nat.mul_self_le_mul_self hnx]

/-! ### Polynomial time -/

private theorem polyVertices {N D W : Bits → Bits} (hn : IsPolyTime N) (hd : IsPolyTime D)
    (hw : IsPolyTime W) : IsPolyTime fun s => vertices (N s) (D s) (W s) := by
  have hc : IsPolyTime canonical := (polyScan (fun _ b => (b, [])) badEnd true).comp polyIsEmpty
  have hcount := (polyPair hw (PolyRaw.const [true, true]).isPolyTime).comp
    (isPolyTime_countCheck false)
  have hentry : IsPolyTime (fun s => canonical (afterFrame s) &&
      decide (decodeNat (afterFrame s) < decodeNat (firstFrame s))) :=
    combine Bool.and (polyAfterFrame.comp hc) (polyNatLt polyAfterFrame polyFirstFrame)
  exact combine Bool.and (combine Bool.and (polyFrameCountEq hd hw) hcount)
    (polyAllF (P := fun n u => canonical u && decide (decodeNat u < decodeNat n)) hentry hn hw)

/-- Testing adjacency of two binary labels in an edge list is polynomial-time on
polynomial-time raw arguments. -/
public theorem polyEdge {E U V : List Bool → List Bool} (he : IsPolyTime E) (hu : IsPolyTime U)
    (hv : IsPolyTime V) : IsPolyTime fun s => edge (E s) (U s) (V s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hm : IsPolyTime fun s => matchesEnds (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (g.comp f) (f.comp f)) (polyNatEq (g.comp g) (f.comp g)))
      (combine Bool.and (polyNatEq (g.comp f) (f.comp g)) (polyNatEq (g.comp g) (f.comp f)))
  exact combine Bool.and (polyNotB (polyNatEq hu hv)) (polyAnyF hm (polyPack hu hv) he)

private theorem polyClique {E S : Bits → Bits} (he : IsPolyTime E) (hs : IsPolyTime S) :
    IsPolyTime fun s => clique (E s) (S s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hr : IsPolyTime fun s => row (firstFrame s) (afterFrame s) :=
    polyAllF (P := fun p v => decide (decodeNat (afterFrame p) = decodeNat v) ||
        edge (firstFrame p) (afterFrame p) v)
      (combine Bool.or (polyNatEq (f.comp g) g) (polyEdge (f.comp f) (f.comp g) g))
      (polyPack (f.comp f) g) (f.comp g)
  exact polyAllF hr (polyPack he hs) hs

/-- The clique certificate check runs in polynomial time on polynomial-time raw arguments. -/
public theorem polyCliqueCertificate {N E K S : List Bool → List Bool} (hn : IsPolyTime N)
    (he : IsPolyTime E) (hk : IsPolyTime K) (hs : IsPolyTime S) :
    IsPolyTime fun s => cliqueCertificate (N s) (E s) (K s) (S s) :=
  combine Bool.and (polyVertices hn hk hs) (polyClique he hs)

private theorem polyCheck : PolyRaw check := by
  unfold check
  apply PolyRaw.and_comp
  · fun_prop
  -- On canonical encodings, the projections give exactly the fields used by the list checks.
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hn := f.comp f
  have he := (f.comp g).comp f
  have hk := (f.comp g).comp g
  have hw := g.comp f
  have hs := g.comp g
  have ht := polyAll2 (P := edge) (polyEdge f (g.comp f) (g.comp g)) he hw
    (polyAppend (hw.comp g) ((hw.comp f).comp polyDelimit))
  refine ⟨_, polyBit (combine Bool.and (combine Bool.and (polyVertices hn hn hw) ht)
    (polyCliqueCertificate hn he hk hs)), fun z => ?_⟩
  simp only [PolyRaw.encode_prod, PolyRaw.encode_nat, PolyRaw.encode_bool, Function.comp_apply,
    firstFrame_delimit, afterFrame_delimit, tour]

/-- **CLIQUE on Hamiltonian graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cliqueHamiltonian_mem_NP :
    cliqueHamiltonianDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have hcEdges := polyCanonical_list (polyCanonical_prod hc hc)
  have hdEdges := polyDecodable_list (polyDecodable_prod hd hd)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CliqueHamiltonianFeasible i)
    (polyCanonical_prod hc (polyCanonical_prod hcEdges hc))
    (polyDecodable_prod hd (polyDecodable_prod hdEdges hd))
    (polyCanonical_prod (polyCanonical_list hc) (polyCanonical_list hc))
    (polyDecodable_prod (polyDecodable_list hd) (polyDecodable_list hd)) ?_ polyCheck sound
    (Polynomial.C 24 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := GraphColoringInstance) x <;> simp [cliqueHamiltonianDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa using complete i hw hf

end MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian
