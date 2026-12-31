/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VertexRankingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# VERTEX RANKING belongs to NP

For each edge endpoint `u`, certify its rank and a set containing `u` but no other vertex
of that rank. Every neighbor outside the set must rank higher than `u`. A path to a different
vertex of the same rank crosses this boundary. Conversely a ranking gives such a set: take
all vertices reachable from `u` without exceeding its rank.

Only edge endpoints need records, even when the binary vertex count is exponentially large.
The verifier checks the edge list directly for repeated edges and other violations of
well-formedness, then checks the records by bounded quantification over decoded lists.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.VertexRanking

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open GraphColoring (GraphColoringInstance Graph)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Sparse certificates -/

-- Vertex, rank and separating set.
private abbrev Row := ℕ × ℕ × List ℕ

private def Covers (C : List Row) (v : ℕ) : Prop := ∃ r ∈ C, r.1 = v

private def Touches (E : List (ℕ × ℕ)) (S : List ℕ) (v : ℕ) : Prop :=
  ∃ e ∈ E, (e.1 = v ∧ e.2 ∈ S) ∨ (e.2 = v ∧ e.1 ∈ S)

private def Checks (i : GraphColoringInstance) (C : List Row) : Prop :=
  WellFormed i ∧
  (∀ e ∈ i.2.1, Covers C e.1 ∧ Covers C e.2) ∧
  ∀ r ∈ C, r.2.1 < i.2.2 ∧ r.1 ∈ r.2.2 ∧
    ∀ s ∈ C, (s.2.1 = r.2.1 → s.1 ∈ r.2.2 → s.1 = r.1) ∧
      (Touches i.2.1 r.2.2 s.1 → s.1 ∈ r.2.2 ∨ r.2.1 < s.2.1)

-- If several rows name a vertex, choose any one. The boundary conditions hold for all of them.
private theorem checks_sound {i : GraphColoringInstance} {C : List Row} (h : Checks i C) :
    VertexRankingFeasible i := by
  classical
  obtain ⟨⟨-, hk, -⟩, hcov, hrow⟩ := h
  have select (v : Fin i.1) : ∃ j : Fin i.2.2, Covers C v.val →
      ∃ S, (v.val, j.val, S) ∈ C := by
    by_cases hv : Covers C v.val
    · obtain ⟨⟨a, b, S⟩, hr, ha⟩ := hv
      change a = v.val at ha
      subst a
      exact ⟨⟨b, (hrow _ hr).1⟩, fun _ => ⟨S, hr⟩⟩
    · exact ⟨⟨0, hk⟩, fun hc => (hv hc).elim⟩
  choose c hc using select
  have covered {a b : Fin i.1} (p : (Graph i).Walk a b) (hne : a ≠ b) : Covers C a.val := by
    obtain ⟨d, -, hd, -⟩ := p.exists_boundary_dart {a} rfl (by simpa [eq_comm] using hne)
    change d.fst = a at hd
    have hadj := d.adj
    rw [hd] at hadj
    change _ ∧ ((a.val, d.snd.val) ∈ i.2.1 ∨ (d.snd.val, a.val) ∈ i.2.1) at hadj
    rcases hadj.2 with he | he
    · exact (hcov _ he).1
    · exact (hcov _ he).2
  refine ⟨c, ?_⟩
  intro u v p _ huv heq
  obtain ⟨S, hu⟩ := hc u (covered p huv)
  obtain ⟨T, hv⟩ := hc v (covered p.reverse huv.symm)
  obtain ⟨-, hs, hr⟩ := hrow _ hu
  have hout : v.val ∉ S := fun hin => huv (Fin.ext ((hr _ hv).1
    (congrArg Fin.val heq.symm) hin).symm)
  obtain ⟨d, hd, ha, hb⟩ := p.exists_boundary_dart {w | w.val ∈ S} hs hout
  have hadj := d.adj
  change _ ∧ ((d.fst.val, d.snd.val) ∈ i.2.1 ∨ (d.snd.val, d.fst.val) ∈ i.2.1) at hadj
  have ht : Touches i.2.1 S d.snd.val := by
    rcases hadj.2 with he | he
    · exact ⟨_, he, .inr ⟨rfl, ha⟩⟩
    · exact ⟨_, he, .inl ⟨rfl, ha⟩⟩
  obtain ⟨_, hw⟩ := hc d.snd (covered d.adj.symm.toWalk d.adj.symm.ne)
  exact ⟨d.snd, p.dart_snd_mem_support_of_mem_darts hd, ((hr _ hw).2 ht).resolve_left hb⟩

private def ends (i : GraphColoringInstance) : List (Fin i.1) :=
  (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).filterMap fun a =>
    if h : a < i.1 then some ⟨a, h⟩ else none

private def LowWalk {i : GraphColoringInstance} (c : Fin i.1 → Fin i.2.2) (u v : Fin i.1) : Prop :=
  ∃ p : (Graph i).Walk u v, ∀ w ∈ p.support, c w ≤ c u

open Classical in
private noncomputable def region {i : GraphColoringInstance} (c : Fin i.1 → Fin i.2.2)
    (u : Fin i.1) : List ℕ :=
  ((ends i).filter fun v => decide (LowWalk (i := i) c u v)).map Fin.val

private theorem mem_region {i : GraphColoringInstance} {c : Fin i.1 → Fin i.2.2}
    {u v : Fin i.1} (hv : v ∈ ends i) :
    v.val ∈ region (i := i) c u ↔ LowWalk (i := i) c u v := by
  simp [region, List.mem_map, Fin.val_inj, hv]

private noncomputable def rows {i : GraphColoringInstance} (c : Fin i.1 → Fin i.2.2) : List Row :=
  (ends i).map fun u => (u.val, (c u).val, region (i := i) c u)

private theorem checks_complete {i : GraphColoringInstance} (hw : WellFormed i)
    {c : Fin i.1 → Fin i.2.2} (hc : IsVertexRanking (Graph i) c) : Checks i (rows (i := i) c) := by
  classical
  refine ⟨hw, ?_, ?_⟩
  · have cover (a : ℕ) (ha : a < i.1) (hm : a ∈ i.2.1.map Prod.fst ++ i.2.1.map Prod.snd) :
        Covers (rows (i := i) c) a := by
      have h : (⟨a, ha⟩ : Fin i.1) ∈ ends i := List.mem_filterMap.mpr ⟨a, hm, by simp [ha]⟩
      exact ⟨_, List.mem_map_of_mem (f := fun u : Fin i.1 =>
        (u.val, (c u).val, region (i := i) c u)) h, rfl⟩
    intro e he
    obtain ⟨ha, hb, -⟩ := hw.1.2 e he
    exact ⟨cover _ ha (List.mem_append_left _ (List.mem_map_of_mem he)),
      cover _ hb (List.mem_append_right _ (List.mem_map_of_mem he))⟩
  · intro r hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    refine ⟨(c u).isLt, (mem_region hu).2 ⟨.nil, by simp⟩, ?_⟩
    intro s hs
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
    dsimp only
    constructor
    · intro heq hin
      obtain ⟨p, hp⟩ := (mem_region hv).1 hin
      by_contra hne
      obtain ⟨w, hw', hlt⟩ := hc p.bypass p.bypass_isPath
        (fun h => hne (congrArg Fin.val h.symm)) (Fin.ext heq.symm)
      exact hlt.not_ge (hp w (p.support_bypass_subset_support hw'))
    · rintro ⟨⟨a, b⟩, he, hab⟩
      by_cases hlt : c u < c v
      · exact .inr hlt
      left
      apply (mem_region hv).2
      have step (z : ℕ) (hz : z ∈ region (i := i) c u)
          (hedge : (z, v.val) ∈ i.2.1 ∨ (v.val, z) ∈ i.2.1) : LowWalk (i := i) c u v := by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
        obtain ⟨p, hp⟩ := of_decide_eq_true (List.mem_filter.mp ht).2
        by_cases htv : t = v
        · exact htv ▸ (show LowWalk (i := i) c u t from ⟨p, hp⟩)
        have hadj : (Graph i).Adj t v := ⟨htv, hedge⟩
        refine ⟨p.concat hadj, ?_⟩
        intro w hw'
        simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw'
        rcases hw' with hm | rfl
        · exact hp w hm
        · exact not_lt.mp hlt
      dsimp only at hab
      rcases hab with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
      · exact step _ hb (.inr he)
      · exact step _ ha (.inl he)

/-! ### Certified tests on decoded records

A field extractor only has to return *some* encoding of the requested value. In particular,
we compare decoded numbers, not their bit strings. Each nested loop takes the previous
context and its current row as a pair.
-/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- Bit strings used for field extraction and testing. -/
abbrev Bits := List Bool

section Tests

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- A field is extractable in polynomial time on any successfully decoded input. The output
need only decode to the field value. -/
def Field (f : α → β) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ x a, bitDecode x = some a → bitDecode (F x) = some (f a)

/-- A predicate has a polynomial-time Boolean test correct on all successful decodings. -/
def Test (P : α → Prop) : Prop :=
  ∃ T : Bits → Bool, IsPolyTime T ∧ ∀ x a, bitDecode x = some a → (T x = true ↔ P a)

/-- The input itself is an extractable field. -/
theorem Field.self : Field (fun a : α => a) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

/-- The first component of an extractable pair is extractable. -/
theorem Field.fst {f : α → β × γ} (h : Field f) : Field (fun a => (f a).1) := by
  obtain ⟨_, hp, hf⟩ := h
  exact ⟨_, hp.comp polyFirstFrame, fun x a hx => (decode_pair_fields (hf x a hx)).1⟩

/-- The second component of an extractable pair is extractable. -/
theorem Field.snd {f : α → β × γ} (h : Field f) : Field (fun a => (f a).2) := by
  obtain ⟨_, hp, hf⟩ := h
  exact ⟨_, hp.comp polyAfterFrame, fun x a hx => (decode_pair_fields (hf x a hx)).2⟩

/-- An extractable field stays extractable when a second input is appended. -/
theorem Field.lift {f : α → β} (h : Field f) : Field (fun a : α × γ => f a.1) := by
  obtain ⟨_, hp, hf⟩ := h
  exact ⟨_, polyFirstFrame.comp hp, fun _ _ hx => hf _ _ (decode_pair_fields hx).1⟩

/-- Strict order on extractable natural numbers is testable. -/
theorem Field.lt {f g : α → ℕ} (h : Field f) (k : Field g) :
    Test (fun a => f a < g a) := by
  obtain ⟨_, hp, hf⟩ := h
  obtain ⟨_, hq, hg⟩ := k
  refine ⟨_, polyNatLt hp hq, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (hf x a hx), Option.some.inj (hg x a hx)]

/-- Equality of extractable natural numbers is testable. -/
theorem Field.eq {f g : α → ℕ} (h : Field f) (k : Field g) :
    Test (fun a => f a = g a) := by
  obtain ⟨_, hp, hf⟩ := h
  obtain ⟨_, hq, hg⟩ := k
  refine ⟨_, polyNatEq hp hq, fun x a hx => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (hf x a hx), Option.some.inj (hg x a hx)]

variable {P Q : α → Prop}

/-- Conjunction preserves polynomial-time testability. -/
theorem Test.and (h : Test P) (k : Test Q) : Test (fun a => P a ∧ Q a) := by
  obtain ⟨_, hp, hf⟩ := h
  obtain ⟨_, hq, hg⟩ := k
  exact ⟨_, combine Bool.and hp hq, fun x a hx => by rw [Bool.and_eq_true, hf x a hx, hg x a hx]⟩

/-- Disjunction preserves polynomial-time testability. -/
theorem Test.or (h : Test P) (k : Test Q) : Test (fun a => P a ∨ Q a) := by
  obtain ⟨_, hp, hf⟩ := h
  obtain ⟨_, hq, hg⟩ := k
  exact ⟨_, combine Bool.or hp hq, fun x a hx => by rw [Bool.or_eq_true, hf x a hx, hg x a hx]⟩

/-- Negation preserves polynomial-time testability. -/
theorem Test.not (h : Test P) : Test (fun a => ¬ P a) := by
  obtain ⟨_, hp, hf⟩ := h
  exact ⟨_, polyNotB hp, fun x a hx => by simp [← hf x a hx]⟩

/-- Implication between testable predicates is testable. -/
theorem Test.imp (h : Test P) (k : Test Q) : Test (fun a => P a → Q a) := by
  simpa only [imp_iff_not_or] using h.not.or k

/-- Framing one successfully decoded input before another yields a decoding of the pair. -/
theorem decode_pack {x y : Bits} {a : α} {b : β} (ha : bitDecode x = some a)
    (hb : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  rw [bitDecode, BitstringEncoding.instProd]
  simp [ha, hb]

/-- Existential quantification of a test over an extractable list is testable. -/
theorem Field.any {f : α → List β} (h : Field f) {R : α × β → Prop} (k : Test R) :
    Test (fun a => ∃ b ∈ f a, R (a, b)) := by
  classical
  obtain ⟨F, hp, hf⟩ := h
  obtain ⟨T, hq, ht⟩ := k
  let U (x y : Bits) := T (delimit x ++ y)
  have hi : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAnyF (P := U) ((polyPack polyFirstFrame polyAfterFrame).comp hq) hi hp, ?_⟩
  intro x a hx
  have hu (y : Bits) (b : β) (hy : bitDecode y = some b) : U x y = decide (R (a, b)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ht _ _ (decode_pack hx hy)
  rw [anyF_decode (hf x a hx) hu, List.any_eq_true]
  simp only [decide_eq_true_eq]

/-- Universal quantification of a test over an extractable list is testable. -/
theorem Field.all {f : α → List β} (h : Field f) {R : α × β → Prop} (k : Test R) :
    Test (fun a => ∀ b ∈ f a, R (a, b)) := by
  simpa only [not_exists, not_and, not_not] using (h.any k.not).not

/-- Membership of an extractable natural number in an extractable list is testable. -/
theorem Field.mem {v : α → ℕ} {S : α → List ℕ} (hv : Field v) (hs : Field S) :
    Test (fun a => v a ∈ S a) := by
  have t : Field (fun p : α × ℕ => p) := Field.self
  simpa using hs.any (t.snd.eq hv.lift)

end Tests

/-! ### Verification on decoded instances and certificates -/

attribute [local fun_prop] PolyRaw.le

open Classical in
private theorem polyChecks :
    PolyRaw (fun z : GraphColoringInstance × List Row => decide (Checks z.1 z.2)) := by
  simp only [Checks, WellFormed, GraphColoring.WellFormed, Covers, Touches, ← List.dedup_eq_self,
    ne_eq, List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, decide_not]
  simp only [imp_iff_not_or, List.decide_exists_mem, Bool.decide_or, Bool.decide_and, decide_not]
  fun_prop

-- The ranking supplies at most two rows per edge and at most two labels per edge in each
-- region. Each label fits in the binary width of the vertex count.
private theorem rows_length {i : GraphColoringInstance} (hk : i.2.2 ≤ i.1)
    (c : Fin i.1 → Fin i.2.2) :
    (bitEncode (rows (i := i) c)).length ≤
      2 * (bitEncode i).length * (8 * ((bitEncode i).length + 1) ^ 2 + 1) := by
  let n := (bitEncode i).length
  have he : (ends i).length ≤ 2 * n := by
    apply (List.length_filterMap_le _ _).trans
    rw [List.length_append, List.length_map, List.length_map, ← two_mul]
    exact Nat.mul_le_mul_left _ ((PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)))
  have label (a : ℕ) (ha : a ≤ i.1) : (bitEncode a).length ≤ n :=
    (PolyRaw.length_encode_nat_mono ha).trans (PolyRaw.length_encode_fst_le i)
  refine (PolyRaw.length_encode_list_le (rows (i := i) c) (4 * (n + 1) ^ 2) ?_).trans ?_
  · intro r hr
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hr
    have hs : (region (i := i) c u).length ≤ 2 * n := by
      rw [region, List.length_map]
      exact (List.length_filter_le _ _).trans he
    have hb := PolyRaw.length_encode_list_le (region (i := i) c u) n (by
      intro a ha
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
      exact label _ v.isLt.le)
    simp only [PolyRaw.length_encode_prod]
    nlinarith only [label _ u.isLt.le, label _ ((c u).isLt.le.trans hk),
      hb.trans (Nat.mul_le_mul_right _ hs)]
  · rw [rows, List.length_map, ← mul_assoc 2 4]
    exact Nat.mul_le_mul_right _ he

/-- **VERTEX RANKING (TREE-DEPTH) belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem vertexRanking_mem_NP : vertexRankingDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ VertexRankingFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_list cn))))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_list dn))))
    ?_ polyChecks ?_ (2 * Polynomial.X * (8 * (Polynomial.X + 1) ^ 2 + 1)) ?_
  · intro x
    cases hx : bitDecode (α := GraphColoringInstance) x <;> simp [vertexRankingDec, hx]
  · intro i C h
    have hc : Checks i C := of_decide_eq_true h
    exact ⟨hc.1, checks_sound hc⟩
  · rintro i ⟨hw, c, hc⟩
    refine ⟨rows (i := i) c, decide_eq_true (checks_complete hw hc), ?_⟩
    simpa only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow] using rows_length hw.2.2 c

end MetaMathlibExt.Complexity.NPComplete.VertexRanking
