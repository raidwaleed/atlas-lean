/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntegrityPreservingCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decode
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain

/-!
# INTEGRITY PRESERVING CUT belongs to NP

Given a well-formed instance and a feasible cut, list the vertices on each side in increasing
order with their distances from a root in the induced graph. Every non-root has a neighbour,
so each list constructed this way has at most one more entry than the number of edge endpoints.
Both coordinates are below the vertex count. This gives a quadratic bound on the encoded length
of the witness constructed for a yes-instance in terms of the canonical input length.

The verifier checks the edge list directly for repeated edges, reversed pairs, loops and
out-of-range endpoints. On each side it checks for strictly increasing in-range keys, inclusion
of the required vertices and a root such that every other vertex has a neighbour of strictly
smaller depth on that side. Disjointness and the total record count then guarantee coverage.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntegrityPreservingCut

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

public abbrev Rows := List (ℕ × ℕ)

/-- Two lists of (vertex, depth) records, one for each side of the cut. -/
private abbrev Certificate := Rows × Rows

public def keys (R : Rows) : List ℕ := R.map Prod.fst

/-- Check one side: ordered keys, inclusion of terminals and descent to some root. -/
public def side (n : ℕ) (E : Rows) (U : List ℕ) (R : Rows) : Bool :=
  decide ((keys R ++ [n]).Pairwise (· < ·)) && U.all (fun v => decide (v ∈ keys R)) &&
    R.any fun r => R.all fun a => decide (a.1 = r.1) || R.any fun b =>
      decide (b.2 < a.2) && (decide ((a.1, b.1) ∈ E) || decide ((b.1, a.1) ∈ E))

private def check (i : IntegrityPreservingCutInstance) (c : Certificate) : Bool :=
  decide i.2.1.Nodup &&
    i.2.1.all (fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
      !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ i.2.1)) &&
    side i.1 i.2.1 i.2.2.1 c.1 && side i.1 i.2.1 i.2.2.2 c.2 &&
    c.1.all (fun a => !decide (a.1 ∈ keys c.2)) && decide (c.1.length + c.2.length = i.1)

public theorem side_iff {n : ℕ} {E R : Rows} {U : List ℕ} :
    side n E U R = true ↔
      ((keys R).Pairwise (· < ·) ∧ (∀ v ∈ keys R, v < n)) ∧ U ⊆ keys R ∧
      ∃ r ∈ R, ∀ a ∈ R, a.1 = r.1 ∨ ∃ b ∈ R, b.2 < a.2 ∧
        ((a.1, b.1) ∈ E ∨ (b.1, a.1) ∈ E) := by
  simp only [side, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.or_eq_true, List.pairwise_append, List.pairwise_singleton,
    true_and, List.mem_singleton, forall_eq, and_assoc, List.subset_def]

/-- Strict descent yields a path in the induced graph, not just in the original graph. -/
public theorem connected_of_side {n : ℕ} {E R : Rows} {U : List ℕ} {S : Finset (Fin n)}
    (h : side n E U R = true) (hs : ∀ v : Fin n, v ∈ S ↔ v.val ∈ keys R) :
    ((Cslib.Complexity.Karp.edgeGraph n E).induce (S : Set (Fin n))).Connected := by
  obtain ⟨⟨-, hb⟩, -, r, hr, step⟩ := side_iff.mp h
  let vertex (a : ℕ × ℕ) (ha : a ∈ R) : S :=
    let hm : a.1 ∈ keys R := List.mem_map_of_mem ha
    ⟨⟨a.1, hb _ hm⟩, (hs _).mpr hm⟩
  let G := (Cslib.Complexity.Karp.edgeGraph n E).induce (S : Set (Fin n))
  have reach (a : ℕ × ℕ) (ha : a ∈ R) : G.Reachable (vertex a ha) (vertex r hr) := by
    induction a using WellFounded.induction (measure (Prod.snd (α := ℕ) (β := ℕ))).wf with
    | h a ih =>
      rcases step a ha with he | ⟨b, hbr, hlt, he⟩
      · rw [show vertex a ha = vertex r hr from Subtype.ext (Fin.ext he)]
      have hop := ih b hlt hbr
      by_cases heq : vertex a ha = vertex b hbr
      · rwa [heq]
      have hadj : G.Adj (vertex a ha) (vertex b hbr) :=
        (SimpleGraph.fromRel_adj (fun x y : Fin n => (x.val, y.val) ∈ E) _ _).mpr
          ⟨fun e => heq (Subtype.ext e), he⟩
      exact hadj.reachable.trans hop
  have allReach (v : S) : G.Reachable v (vertex r hr) := by
    obtain ⟨a, ha, he⟩ := List.mem_map.mp ((hs _).mp v.2)
    exact (show vertex a ha = v from Subtype.ext (Fin.ext he)) ▸ reach a ha
  exact (SimpleGraph.connected_iff _).mpr
    ⟨fun u v => (allReach u).trans (allReach v).symm, ⟨vertex r hr⟩⟩

private theorem sound {i : IntegrityPreservingCutInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ IntegrityPreservingCutFeasible i := by
  obtain ⟨n, E, U, V⟩ := i
  obtain ⟨R, T⟩ := c
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hnd, he, hr, ht, hd, hl⟩ := h
  obtain ⟨⟨pr, br⟩, hu, -⟩ := side_iff.mp hr
  obtain ⟨⟨pt, bt⟩, hv, -⟩ := side_iff.mp ht
  have dis : (keys R).Disjoint (keys T) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact hd b hb
  have nd : (keys R ++ keys T).Nodup := List.nodup_append.mpr
    ⟨pr.imp ne_of_lt, pt.imp ne_of_lt, fun _ ha _ hb e => dis (e ▸ ha) hb⟩
  have cover : (keys R ++ keys T).Perm (List.range n) := by
    refine (List.subperm_of_subset nd ?_).perm_of_length_le (by simp [keys, hl])
    intro a ha
    exact List.mem_range.mpr ((List.mem_append.mp ha).elim (br a) (bt a))
  let S := Finset.univ.filter fun v : Fin n => v.val ∈ keys R
  have hs (v : Fin n) : v ∈ S ↔ v.val ∈ keys R := by simp [S]
  have hsc (v : Fin n) : v ∈ Sᶜ ↔ v.val ∈ keys T := by
    rw [Finset.mem_compl, hs]
    exact ⟨fun hn => (List.mem_append.mp (cover.mem_iff.mpr (List.mem_range.mpr v.2))).resolve_left
      hn, fun hvt hvr => dis hvr hvt⟩
  exact ⟨⟨hnd, he, fun u h => br u (hu h), fun v h => bt v (hv h),
    fun _ h k => dis (hu h) (hv k)⟩, S, fun v h => (hs v).mpr (hu h),
    fun v h => Finset.mem_compl.mp ((hsc v).mpr (hv h)), connected_of_side hr hs,
    connected_of_side ht hsc⟩

/-! ### Building short certificates -/

/-- Only the root can be absent from the edge list. In particular the length bound uses
`E.length`, even though `n` is written in binary. -/
public theorem rows_bound {n : ℕ} {E R : Rows} {U : List ℕ} (h : side n E U R = true) :
    R.length ≤ 2 * E.length + 1 := by
  obtain ⟨⟨hp, -⟩, -, r, -, hs⟩ := side_iff.mp h
  have sub : keys R ⊆ r.1 :: (keys E ++ E.map Prod.snd) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    rcases hs a ha with he | ⟨b, -, -, he | he⟩
    · exact List.mem_cons.mpr (.inl he)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem he))
  simpa [keys, two_mul] using (List.subperm_of_subset (hp.imp ne_of_lt) sub).length_le

/-- List a side in vertex order, using distances in the induced graph as depths. -/
public theorem make_side {n : ℕ} {E : Rows} {U : List ℕ} {S : Finset (Fin n)}
    (hc : ((Cslib.Complexity.Karp.edgeGraph n E).induce (S : Set (Fin n))).Connected)
    (hu : ∀ u ∈ U, u < n) (hs : ∀ v : Fin n, v.val ∈ U → v ∈ S) :
    ∃ R : Rows, side n E U R = true ∧ R.length = S.card ∧
      (∀ v ∈ keys R, ∃ w : S, w.val.val = v) ∧
      ∀ a ∈ R, a.1 < n ∧ a.2 < R.length := by
  classical
  let G := (Cslib.Complexity.Karp.edgeGraph n E).induce (S : Set (Fin n))
  obtain ⟨r⟩ := hc.nonempty
  let row (v : S) := (v.val.val, G.dist r v)
  let R := S.attach.sort.map row
  have mem (v : S) : row v ∈ R := List.mem_map_of_mem (by simp)
  have len : R.length = S.card := by simp [R]
  refine ⟨R, side_iff.mpr ⟨⟨?_, ?_⟩, ?_, row r, mem r, ?_⟩, len, ?_, ?_⟩
  · rw [keys, List.pairwise_map, List.pairwise_map]
    exact S.attach.sortedLT_sort.pairwise
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp ha
    exact w.val.isLt
  · intro u h
    exact List.mem_map_of_mem (mem ⟨⟨u, hu _ h⟩, hs _ h⟩)
  · intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    by_cases he : v = r
    · exact .inl (by rw [he])
    obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent hc he
    change (Cslib.Complexity.Karp.edgeGraph n E).Adj v.val p.val at hp
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hp
    exact .inr ⟨row p, mem p, Nat.succ_le_iff.mp hd.le, hp.2⟩
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨w, rfl⟩
  · intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    rw [len]
    refine ⟨v.val.isLt, ?_⟩
    obtain ⟨p, hp, hd⟩ := hc.exists_path_of_dist r v
    have hl : p.length < Fintype.card S := hp.length_lt
    rw [hd, Fintype.card_coe] at hl
    exact hl

open Cslib.Complexity.PolyTimeKit in
private theorem complete {n : ℕ} {E : Rows} {U V : List ℕ}
    (hw : WellFormed (n, E, U, V)) (hf : IntegrityPreservingCutFeasible (n, E, U, V)) :
    ∃ c : Certificate, check (n, E, U, V) c = true ∧
      (bitEncode c).length ≤ 36 * ((bitEncode (n, E, U, V)).length + 1) ^ 2 := by
  classical
  obtain ⟨S, hu, hv, hc, hd⟩ := hf
  obtain ⟨hnd, he, hb, hb', -⟩ := hw
  obtain ⟨R, hr, lr, mr, br⟩ := make_side (n := n) (E := E) hc hb hu
  obtain ⟨T, ht, lt, mt, bt⟩ := make_side (n := n) (E := E) hd hb'
    (fun v h => Finset.mem_compl.mpr (hv v h))
  have hsum : R.length + T.length = n := by
    rw [lr, lt, Finset.card_add_card_compl, Fintype.card_fin]
  refine ⟨(R, T), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, and_assoc]
    refine ⟨hnd, he, hr, ht, ?_, hsum⟩
    intro a ha h
    obtain ⟨u, hu'⟩ := mr _ (List.mem_map_of_mem ha)
    obtain ⟨v, hv'⟩ := mt _ h
    have eq : u.val = v.val := Fin.ext (hu'.trans hv'.symm)
    exact Finset.mem_compl.mp v.2 (eq ▸ u.2)
  · let m := (bitEncode (n, E, U, V)).length
    have hm : n.size ≤ m ∧ E.length ≤ m := by
      simp only [m, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      have := length_le_length_bitEncode E
      omega
    have bound (A : Rows) (ha : A.length ≤ 2 * E.length + 1) (hn : A.length ≤ n)
        (hb : ∀ a ∈ A, a.1 < n ∧ a.2 < A.length) :
        (bitEncode A).length ≤ (2 * m + 1) * (2 * (3 * m + 1) + 1) := by
      refine (length_bitEncode_list_le ?_).trans (Nat.mul_le_mul_right _ (by omega))
      intro a h
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have := Nat.size_le_size (hb a h).1.le
      have := Nat.size_le_size ((hb a h).2.le.trans hn)
      omega
    rw [length_bitEncode_prod]
    have eR := bound R (rows_bound hr) (by omega) br
    have eT := bound T (rows_bound ht) (by omega) bt
    nlinarith only [eR, eT]

/-! ### Verifying raw bit strings -/

public abbrev Bits := List Bool

/-- Search a table of records for a vertex. -/
private def hasVertex (R v : Bits) : Bool :=
  anyF (fun u a => decide (decodeNat (firstFrame a) = decodeNat u)) v R

/-- Search the edge list for the ordered pair of vertices of records `a` and `b`. -/
private def arc (E a b : Bits) : Bool :=
  anyF (fun c e => decide (decodeNat (firstFrame (firstFrame c)) = decodeNat (firstFrame e)) &&
    decide (decodeNat (firstFrame (afterFrame c)) = decodeNat (afterFrame e))) (delimit a ++ b) E

/-- With context `(E, a)`, check a prospective parent `b` of `a`. -/
private def parent (c b : Bits) : Bool :=
  decide (decodeNat (afterFrame b) < decodeNat (afterFrame (afterFrame c))) &&
    (arc (firstFrame c) (afterFrame c) b || arc (firstFrame c) b (afterFrame c))

/-- With context `(r, E, R)`, check one record of the rooted side. -/
private def descent (c a : Bits) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame (firstFrame c))) ||
    anyF parent (delimit (firstFrame (afterFrame c)) ++ a) (afterFrame (afterFrame c))

/-- Compare each key with its successor, using the sentinel `(n, 0)` after the final row.
The last two scans check terminal inclusion and search for a root. -/
public def sideRaw (N E U R : Bits) : Bool :=
  all2 (fun _ a b => decide (decodeNat (firstFrame a) < decodeNat (firstFrame b))) [] R
      (afterFrame R ++ delimit (delimit N)) &&
    allF hasVertex R U &&
    anyF (fun c r => allF descent (delimit r ++ c) (afterFrame c)) (delimit E ++ R) R

/-! ### Relating the checks, including on noncanonical encodings -/

private theorem append_decode {p q : Bits} {P Q : Rows}
    (hp : bitDecode p = some P) (hq : bitDecode q = some Q) :
    bitDecode (p ++ q) = some (P ++ Q) := by
  obtain ⟨ps, ep, mp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨qs, eq, mq⟩ := Option.bind_eq_some_iff.mp hq
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound ep,
    Cslib.Complexity.PolynomialEncoding.blocks_decode_sound eq, ← List.flatten_append,
    ← List.map_append, undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append
    (List.mapM_eq_some_iff_forall₂.mp mp) (List.mapM_eq_some_iff_forall₂.mp mq))

private theorem tail_decode {p : Bits} {P : Rows} (hp : bitDecode p = some P) :
    bitDecode (afterFrame p) = some P.tail := by
  obtain ⟨ps, ep, mp⟩ := Option.bind_eq_some_iff.mp hp
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound ep]
  cases List.mapM_eq_some_iff_forall₂.mp mp with
  | nil => rfl
  | cons _ ht =>
    change (undelimitBlocks _).bind (List.mapM bitDecode) = _
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit,
      undelimitBlocks_flatten_delimit, Option.bind_some, List.tail_cons]
    exact List.mapM_eq_some_iff_forall₂.mpr ht

private theorem hasVertex_eq {R v : Bits} {rs : Rows} {u : ℕ}
    (hr : bitDecode R = some rs) (hv : bitDecode v = some u) :
    hasVertex R v = decide (u ∈ keys rs) := by
  unfold hasVertex
  rw [anyF_decode hr (Q := fun a => decide (a.1 = u)) fun b a hb => by
    rw [Option.some.inj (decode_pair_fields hb).1, Option.some.inj hv]]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp [keys, List.mem_map]

private theorem arc_eq {E a b : Bits} {es : Rows} {x y : ℕ × ℕ}
    (he : bitDecode E = some es) (ha : bitDecode a = some x) (hb : bitDecode b = some y) :
    arc E a b = decide ((x.1, y.1) ∈ es) := by
  unfold arc
  rw [anyF_decode he (Q := fun e => decide ((x.1, y.1) = e)) fun z e hz => by
    obtain ⟨hu, hv⟩ := decode_pair_fields hz
    simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj (decode_pair_fields ha).1,
      Option.some.inj (decode_pair_fields hb).1, Option.some.inj hu, Option.some.inj hv,
      Prod.ext_iff, Bool.decide_and]]
  rw [Bool.eq_iff_iff]
  simp

public theorem sideRaw_eq {N E U R : Bits} {n : ℕ} {es rs : Rows} {us : List ℕ}
    (hn : bitDecode N = some n) (he : bitDecode E = some es)
    (hu : bitDecode U = some us) (hr : bitDecode R = some rs) :
    sideRaw N E U R = side n es us rs := by
  have sent : bitDecode (α := Rows) (delimit (delimit N)) = some [(n, 0)] := by
    have pair : bitDecode (α := ℕ × ℕ) (delimit N) = some (n, 0) := by
      rw [← List.append_nil (delimit N), bitDecode_prod_of_undelimit (undelimit_delimit N []), hn]
      rfl
    rw [← List.append_nil (delimit (delimit N)), decode_list_delimit, pair]
    rfl
  rw [sideRaw, side, all2_decode hr (append_decode (tail_decode hr) sent)
    (Q := fun a b => decide (a.1 < b.1)) fun p q a b hp hq => by
      rw [Option.some.inj (decode_pair_fields hp).1, Option.some.inj (decode_pair_fields hq).1],
    allF_decode hu fun _ _ h => hasVertex_eq hr h]
  have root : (anyF (fun c r => allF descent (delimit r ++ c) (afterFrame c))
      (delimit E ++ R) R) = (rs.any fun r => rs.all fun a => decide (a.1 = r.1) ||
        rs.any fun b => decide (b.2 < a.2) && (decide ((a.1, b.1) ∈ es) ||
          decide ((b.1, a.1) ∈ es))) := by
    refine anyF_decode hr fun r z hz => ?_
    rw [afterFrame_delimit]
    refine allF_decode hr fun a x hx => ?_
    simp only [descent, firstFrame_delimit, afterFrame_delimit,
      Option.some.inj (decode_pair_fields hx).1, Option.some.inj (decode_pair_fields hz).1]
    congr 1
    refine anyF_decode hr fun b y hy => ?_
    simp only [parent, afterFrame_delimit, firstFrame_delimit,
      Option.some.inj (decode_pair_fields hy).2, Option.some.inj (decode_pair_fields hx).2,
      arc_eq he hx hy, arc_eq he hy hx]
  rw [root]
  cases rs with
  | nil => simp
  | cons a t =>
    congr 2
    have eq : keys (a :: t) ++ [n] = ((a :: t) ++ [(n, 0)]).map Prod.fst := by simp [keys]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, eq, ← List.isChain_iff_pairwise,
      List.isChain_map, List.isChain_iff_forall₂, List.dropLast_concat, List.forall₂_iff_zip]
    simp

/-! ### Polynomial time on the actual encoding -/

private theorem polyVertex {R v : Bits → Bits} (hr : IsPolyTime R) (hv : IsPolyTime v) :
    IsPolyTime fun s => hasVertex (R s) (v s) := by
  unfold hasVertex
  refine polyAnyF ?_ hv hr
  exact polyNatEq (polyAfterFrame.comp polyFirstFrame) polyFirstFrame

private theorem polyArc {E a b : Bits → Bits} (he : IsPolyTime E) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun s => arc (E s) (a s) (b s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  unfold arc
  refine polyAnyF ?_ (polyPack ha hb) he
  exact combine Bool.and (polyNatEq ((f.comp f).comp f) (g.comp f))
    (polyNatEq ((f.comp g).comp f) (g.comp g))

public theorem polySide {N E U R : Bits → Bits} (hn : IsPolyTime N) (he : IsPolyTime E)
    (hu : IsPolyTime U) (hr : IsPolyTime R) :
    IsPolyTime fun s => sideRaw (N s) (E s) (U s) (R s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have hp : IsPolyTime fun s => parent (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (g.comp g) ((f.comp g).comp g)) (combine Bool.or
      (polyArc (f.comp f) (f.comp g) g) (polyArc (f.comp f) g (f.comp g)))
  have hd : IsPolyTime fun s => descent (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (g.comp f) ((f.comp f).comp f))
      (polyAnyF hp (polyPack ((f.comp g).comp f) g) ((f.comp g).comp g))
  unfold sideRaw
  refine combine Bool.and (combine Bool.and ?_
    (polyAllF (P := hasVertex) (polyVertex f g) hr hu)) ?_
  · refine polyAll2 ?_ (isPolyTime_fun_const []) hr
      (polyAppend (hr.comp g) ((hn.comp polyDelimit).comp polyDelimit))
    exact polyNatLt ((g.comp f).comp f) ((g.comp g).comp f)
  · refine polyAnyF ?_ (polyPack he hr) hr
    exact polyAllF hd (polyPack g f) (f.comp g)

@[local fun_prop]
private theorem polyRawSide {α : Type} [enc : BitstringEncoding α] {n : α → ℕ}
    {E R : α → Rows} {U : α → List ℕ} (hn : PolyRaw n) (he : PolyRaw E) (hu : PolyRaw U)
    (hr : PolyRaw R) : PolyRaw fun a => side (n a) (E a) (U a) (R a) := by
  obtain ⟨_, hn, en⟩ := hn
  obtain ⟨_, he, ee⟩ := he
  obtain ⟨_, hu, eu⟩ := hu
  obtain ⟨_, hr, er⟩ := hr
  refine ⟨_, polyBit (polySide hn he hu hr), fun a => ?_⟩
  rw [en, ee, eu, er, sideRaw_eq (bitDecode_bitEncode _) (bitDecode_bitEncode _)
    (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  rfl

private theorem polyCheck : PolyRaw fun z : IntegrityPreservingCutInstance × Certificate =>
    check z.1 z.2 := by
  simp only [check, keys, ← List.dedup_eq_self]
  fun_prop

/-- **INTEGRITY PRESERVING CUT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem integrityPreservingCut_mem_NP :
    integrityPreservingCutDec ∈ Cslib.Complexity.NP := by
  have rc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have rd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have tc := polyCanonical_list polyCanonical_nat
  have td := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ IntegrityPreservingCutFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod rc (polyCanonical_prod tc tc)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod rd (polyDecodable_prod td td)))
    (polyCanonical_prod rc rc) (polyDecodable_prod rd rd) ?_ polyCheck (fun _ _ => sound)
    (Polynomial.C 36 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := IntegrityPreservingCutInstance) x <;>
      simp [integrityPreservingCutDec, hx]
  · rintro ⟨n, E, U, V⟩ ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.IntegrityPreservingCut
