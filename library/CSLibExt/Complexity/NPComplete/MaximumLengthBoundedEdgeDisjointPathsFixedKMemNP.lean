/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedKDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.FinRange
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Short edge-disjoint paths: membership in NP

A certificate lists the internal vertices of each walk. Zipping the list prefixed by the
source with the list suffixed by the target gives all steps, including the single step of a
direct walk. The verifier compares unordered edges across different walks. Erasing cycles
preserves disjointness and the length bound. Edge-disjoint walks between distinct vertices
use distinct first edges. This bounds the number of lists by the size of the edge list,
without enumerating the vertices whose count is given in binary.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameCount ListChecks
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolyTimeKit
open MaximumLengthBoundedDisjointPaths
open MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted

public abbrev Word := List Bool
public abbrev Edges := List (ℕ × ℕ)

/-! ### Comparisons between distinct frames

Count raw frames to reject duplicates, then compare every two unequal payloads. This tests an
irreflexive relation even when different bit strings decode to the same value.
-/

private def distinctPairs (R : Word → Word → Word → Bool) (c w : Word) : Bool :=
  countCheck false w [true, true] &&
    allF (fun cw a => allF (fun ca b => decide (afterFrame ca = b) ||
      R (firstFrame ca) (afterFrame ca) b) (delimit (firstFrame cw) ++ a) (afterFrame cw))
      (delimit c ++ w) w

/-! ### Walks and their steps -/

private def steps (s t : ℕ) (p : List ℕ) : Edges := (s :: p).zip (p ++ [t])

private def label (e : ℕ × ℕ) : Sym2 ℕ := s(e.1, e.2)

private def Uses (E : Edges) (e : ℕ × ℕ) : Prop := e ∈ E ∨ e.swap ∈ E

private def Apart (s t : ℕ) (p q : List ℕ) : Prop :=
  ∀ e ∈ steps s t p, ∀ f ∈ steps s t q, label e ≠ label f

private theorem first_step (s t : ℕ) (p : List ℕ) : (s, p.headD t) ∈ steps s t p := by
  cases p <;> simp [steps]

private theorem trace_of_walk {n : ℕ} {E : Edges} {s t : Fin n}
    (w : (edgeGraph n E).Walk s t) (hne : ¬ w.Nil) :
    ∃ p : List ℕ, p.length + 1 = w.length ∧ (∀ v ∈ p, v < n) ∧
      (∀ e ∈ steps s t p, Uses E e) ∧
      (steps s t p).map label = w.edges.map (Sym2.map Fin.val) := by
  induction w with
  | nil => exact (hne .nil).elim
  | @cons u v z h w ih =>
    have hu : Uses E (u.val, v.val) := (SimpleGraph.fromRel_adj _ _ _).mp h |>.2
    by_cases hw : w.Nil
    · cases hw
      exact ⟨[], rfl, by simp, by simpa [steps] using hu, rfl⟩
    obtain ⟨p, hp, hv, he, hm⟩ := ih hw
    refine ⟨v.val :: p, by simp [hp], ?_, ?_, ?_⟩
    · simpa using And.intro v.isLt hv
    · change ∀ e ∈ (u.val, v.val) :: steps v z p, Uses E e
      simpa only [List.forall_mem_cons] using And.intro hu he
    · change label (u.val, v.val) :: (steps v z p).map label = _
      rw [hm]
      rfl

private theorem walk_of_trace {n : ℕ} {E : Edges}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E)
    {s t : Fin n} (p : List ℕ) (hp : ∀ e ∈ steps s t p, Uses E e) :
    ∃ w : (edgeGraph n E).Walk s t, w.length = p.length + 1 ∧
      w.edges.map (Sym2.map Fin.val) = (steps s t p).map label := by
  have next {u : Fin n} {v : ℕ} (h : Uses E (u.val, v)) :
      ∃ hv : v < n, (edgeGraph n E).Adj u ⟨v, hv⟩ := by
    rcases h with h | h
    · have he := hE _ h
      exact ⟨he.2.1, (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun h' => he.2.2.1 (congrArg Fin.val h'), .inl h⟩⟩
    · have he := hE _ h
      exact ⟨he.1, (SimpleGraph.fromRel_adj _ _ _).mpr
        ⟨fun h' => he.2.2.1 (congrArg Fin.val h'.symm), .inr h⟩⟩
  induction p generalizing s with
  | nil =>
    obtain ⟨_, hadj⟩ := next (u := s) (v := t.val) (hp _ (first_step _ _ []))
    exact ⟨.cons hadj .nil, rfl, rfl⟩
  | cons v p ih =>
    obtain ⟨hv, hadj⟩ := next (u := s) (v := v) (hp _ (first_step _ _ (v :: p)))
    obtain ⟨w, hw, hm⟩ := ih (s := ⟨v, hv⟩) fun e he => hp e (List.mem_cons_of_mem _ he)
    refine ⟨.cons hadj w, by simp [hw], ?_⟩
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, hm]
    rfl

/-! ### Framed checks -/

private def readEdge (e : Word) := (decodeNat (firstFrame e), decodeNat (afterFrame e))

private theorem readEdge_eq {e : Word} {a : ℕ × ℕ} (h : bitDecode e = some a) : readEdge e = a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private theorem distinctPairs_eq (r : Word) :
    distinctPairs (fun _ a b => !decide (readEdge a = readEdge b)) [] r =
      distinctBy readEdge r := by
  simp only [distinctPairs, distinctBy, distinctFrames, allF, firstFrame_delimit,
    afterFrame_delimit, Bool.or_comm]

public def containsArc (E a b : Word) : Bool :=
  anyF (fun k e => decide (readEdge e = readEdge k)) (delimit a ++ b) E

public theorem containsArc_iff {r : Word} {E : Edges} (h : bitDecode r = some E) (a b : Word) :
    containsArc r a b = true ↔ (decodeNat a, decodeNat b) ∈ E := by
  unfold containsArc
  rw [anyF_decode (Q := fun e => decide (e = (decodeNat a, decodeNat b))) h
    (fun p e he => by rw [readEdge_eq he]; simp [readEdge])]
  simp

private def arcGuard (c e : Word) : Bool :=
  decide ((readEdge e).1 < decodeNat (firstFrame c)) &&
    decide ((readEdge e).2 < decodeNat (firstFrame c)) &&
    !decide ((readEdge e).1 = (readEdge e).2) &&
    !containsArc (afterFrame c) (afterFrame e) (firstFrame e)

public def simple (N r : Word) : Bool :=
  distinctPairs (fun _ a b => !decide (readEdge a = readEdge b)) [] r &&
    allF arcGuard (delimit N ++ r) r

public theorem simple_iff {r : Word} {E : Edges} (h : bitDecode r = some E) (N : Word) :
    simple N r = true ↔ E.Nodup ∧ ∀ e ∈ E, e.1 < decodeNat N ∧ e.2 < decodeNat N ∧
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some E at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  have hE : ps.map readEdge = E := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    exact (List.mapM_eq_some_iff_forall₂.mp hm).imp fun _ _ => readEdge_eq
  rw [simple, Bool.and_eq_true, distinctPairs_eq, distinctBy_iff _ hp, hE]
  have ha : ∀ p e, bitDecode p = some e → (arcGuard (delimit N ++ r) p = true ↔
      (e : ℕ × ℕ).1 < decodeNat N ∧ e.2 < decodeNat N ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) := by
    intro p e hp
    have he := readEdge_eq hp
    subst e
    have hrev : (!containsArc r (afterFrame p) (firstFrame p)) = true ↔
        (decodeNat (afterFrame p), decodeNat (firstFrame p)) ∉ E := by
      rw [Bool.not_eq_true', ← Bool.not_eq_true, containsArc_iff h]
    simp only [arcGuard, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
      hrev, Bool.not_eq_true', decide_eq_true_eq, readEdge, and_assoc, ne_eq]
    exact and_congr_right' (and_congr_right' (and_congr_left' decide_eq_false_iff_not))
  rw [allF_decode (Q := fun e => decide (e.1 < decodeNat N ∧ e.2 < decodeNat N ∧
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E)) h (fun p e hp => by
        rw [Bool.eq_iff_iff, ha p e hp, decide_eq_true_eq])]
  simp only [List.all_eq_true, decide_eq_true_eq]

-- `Apart` is symmetric, so it suffices to compare each walk with the later ones.
private def check (K : ℕ) (i : FixedBoundInstance) (c : List (List ℕ)) : Prop :=
  WellFormed (withBound i K) ∧ c.length = i.2.2.2.2 ∧
    (∀ p ∈ c, p.length < K ∧ ∀ e ∈ steps i.2.2.1 i.2.2.2.1 p, Uses i.2.1 e) ∧
    c.Pairwise (Apart i.2.2.1 i.2.2.2.1)

/-! ### Polynomial time -/

private theorem polyEdgeEq {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun z => decide (readEdge (a z) = readEdge (b z)) := by
  have h (p q : Word) : decide (readEdge p = readEdge q) =
      (decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
        decide (decodeNat (afterFrame p) = decodeNat (afterFrame q))) := by
    rw [Bool.eq_iff_iff]
    simp [readEdge]
  simp only [h]
  exact combine Bool.and (polyNatEq (ha.comp polyFirstFrame) (hb.comp polyFirstFrame))
    (polyNatEq (ha.comp polyAfterFrame) (hb.comp polyAfterFrame))

public theorem polyContainsArc {r a b : Word → Word} (hr : IsPolyTime r) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime fun z => containsArc (r z) (a z) (b z) :=
  polyAnyF (P := fun k e => decide (readEdge e = readEdge k))
    (polyEdgeEq polyAfterFrame polyFirstFrame) (polyPack ha hb) hr

public theorem polySimple {N r : Word → Word} (hn : IsPolyTime N) (hr : IsPolyTime r) :
    IsPolyTime fun z => simple (N z) (r z) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hg : IsPolyTime fun z => arcGuard (firstFrame z) (afterFrame z) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (a.comp f) (f.comp f)) (polyNatLt (a.comp a) (f.comp f)))
      (polyNotB (polyNatEq (a.comp f) (a.comp a))))
      (polyNotB (polyContainsArc (f.comp a) (a.comp a) (a.comp f)))
  simp only [simple, distinctPairs_eq]
  exact combine Bool.and (polyDistinctBy (polyEdgeEq f a) hr) (polyAllF hg (polyPack hn hr) hr)

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
open Classical in
private theorem polyRaw_check {K : ℕ} (hk : 0 < K) :
    PolyRaw fun z : FixedBoundInstance × List (List ℕ) => decide (check K z.1 z.2) := by
  have h := PolyRaw.listPairwise (R := fun (z : FixedBoundInstance × List (List ℕ)) p q =>
    decide (Apart z.1.2.2.1 z.1.2.2.2.1 p q)) PolyRaw.snd (by
      simp only [Apart, steps, label, ne_eq, Sym2.eq_iff, List.decide_forall_mem, decide_not,
        Bool.decide_or]
      fun_prop)
  simp only [decide_eq_true_eq] at h
  simp only [check, WellFormed, hk, true_and, Uses, Prod.swap, steps, ne_eq, ← List.dedup_eq_self,
    Bool.decide_and, Bool.decide_or, decide_not, List.decide_forall_mem]
  exact .and_comp (by fun_prop) (.and_comp (by fun_prop) (.and_comp (by fun_prop) h))

/-! ### Correctness and certificate length -/

private theorem sound {n s t J K : ℕ} {E : Edges} {c : List (List ℕ)}
    (hv : check K (n, E, s, t, J) c) :
    WellFormed (n, E, s, t, J, K) ∧ EdgeDisjointFeasible (n, E, s, t, J, K) := by
  obtain ⟨hw, rfl, hall, hd⟩ := hv
  let u : Fin n := ⟨s, hw.2.1⟩
  let v : Fin n := ⟨t, hw.2.2.1⟩
  choose walks hlen hmap using fun i : Fin c.length =>
    walk_of_trace (s := u) (t := v) hw.1.2 (c.get i) (hall _ (c.get_mem i)).2
  refine ⟨hw, hw.2.1, hw.2.2.1, fun i => (walks i).toPath, ?_, ?_⟩
  · have hmem (i : Fin c.length) (e : Sym2 (Fin n)) (he : e ∈ (walks i).toPath.val.edges) :
        Sym2.map Fin.val e ∈ (steps s t (c.get i)).map label := by
      rw [← hmap i]
      exact List.mem_map_of_mem ((walks i).edges_toPath_subset_edges he)
    intro i j hij e hi hj
    obtain ⟨a, ha, he⟩ := List.mem_map.mp (hmem i e hi)
    obtain ⟨b, hb, hf⟩ := List.mem_map.mp (hmem j e hj)
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_get.mp hd i j h a ha b hb (he.trans hf.symm)
    · exact List.pairwise_iff_get.mp hd j i h b hb a ha (hf.trans he.symm)
  · intro i
    exact (walks i).length_bypass_le_length.trans ((hlen i).le.trans (hall _ (c.get_mem i)).1)

private theorem number_le_edges {s t J : ℕ} {E : Edges} {p : Fin J → List ℕ}
    (hu : ∀ i, ∀ e ∈ steps s t (p i), Uses E e)
    (hd : ∀ i j, i ≠ j → Apart s t (p i) (p j)) : J ≤ E.length := by
  let f := fun i => label (s, (p i).headD t)
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hij
    exact hd i j hij _ (first_step _ _ _) _ (first_step _ _ _) he
  have hsub : List.ofFn f ⊆ E.map label := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    rcases hu i _ (first_step _ _ _) with h | h
    · exact List.mem_map_of_mem h
    · exact List.mem_map.mpr ⟨_, h, Sym2.eq_swap⟩
  simpa using ((List.nodup_ofFn.mpr hinj).subperm hsub).length_le

private theorem complete {n s t J K m : ℕ} {E : Edges}
    (hx : (bitEncode (n, E, s, t, J)).length = m) (hw : WellFormed (n, E, s, t, J, K))
    (hf : EdgeDisjointFeasible (n, E, s, t, J, K)) :
    ∃ c, check K (n, E, s, t, J) c ∧
      (bitEncode c).length ≤ m * (2 * (K * (2 * m + 1)) + 1) := by
  obtain ⟨hs, ht, paths, hd, hk⟩ := hf
  have hne : (⟨s, hs⟩ : Fin n) ≠ ⟨t, ht⟩ := fun h => hw.2.2.2.1 (congrArg Fin.val h)
  choose p hl hv hu hm using fun i : Fin J =>
    trace_of_walk (E := E) (paths i).val (SimpleGraph.Walk.not_nil_of_ne hne)
  have hlen (i) : (p i).length < K := (hl i).le.trans (hk i)
  have hsep (i j) (hne' : i ≠ j) : Apart s t (p i) (p j) := by
    intro e he f hf heq
    have hmem (k : Fin J) (a : ℕ × ℕ) (ha : a ∈ steps s t (p k)) :
        label a ∈ (paths k).val.edges.map (Sym2.map Fin.val) := by
      erw [← hm k]
      exact List.mem_map_of_mem ha
    obtain ⟨a, ha, hea⟩ := List.mem_map.mp (hmem i e he)
    obtain ⟨b, hb, heb⟩ := List.mem_map.mp (hmem j f hf)
    have hab : a = b := Sym2.map.injective Fin.val_injective (hea.trans (heq.trans heb.symm))
    exact hd i j hne' a ha (hab.symm ▸ hb)
  refine ⟨List.ofFn p, ⟨hw, List.length_ofFn, List.forall_mem_ofFn_iff.mpr
    fun i => ⟨hlen i, hu i⟩, List.pairwise_ofFn.mpr fun i j h => hsep i j h.ne⟩, ?_⟩
  have hj := (number_le_edges hu hsep).trans (length_le_length_bitEncode E)
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hx
  refine (length_bitEncode_list_le (m := K * (2 * m + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by rw [List.length_ofFn]; omega))
  rw [List.forall_mem_ofFn_iff]
  exact fun i => (list_nat_encode_length_le _ m fun v hv' =>
    (Nat.size_le_size (hv i v hv').le).trans (show n.size ≤ m by omega)).trans
      (Nat.mul_le_mul_right _ (hlen i).le)

/-- **MAXIMUM LENGTH-BOUNDED EDGE-DISJOINT PATHS belongs to NP for every fixed `K ≥ 5`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumLengthBoundedEdgeDisjointPathsFixedK_mem_NP (K : ℕ) (hK : 5 ≤ K) :
    fixedBoundDec K ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := FixedBoundInstance) (β := List (List ℕ)) ?_ ?_ ?_ ?_
    (P := fun i => WellFormed (withBound i K) ∧ EdgeDisjointFeasible (withBound i K)) (fun x => ?_)
    (polyRaw_check (by omega)) (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * (2 * (Polynomial.C K * (2 * Polynomial.X + 1)) + 1)) ?_
  iterate 2
    · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
    · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases hx : bitDecode (α := FixedBoundInstance) x <;> simp [fixedBoundDec, hx]
  · rintro i ⟨hw, hf⟩
    simpa using complete rfl hw hf

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedEdgeDisjointPathsFixedK
