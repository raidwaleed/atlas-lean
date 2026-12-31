/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn

/-!
# NP membership for two processors and task lengths one and two

The certificate gives each task a positive tag and a closed interval of integer slots, in
input order. Strictly increasing tags distinguish even tasks with identical intervals. For a
unit task the endpoints coincide. For length two the right endpoint may be any slot strictly
after the start, so the interval contains both occupied slots. This lets the verifier use
only binary comparisons. A witness built from a schedule uses the exact last occupied slot.

Three intervals have a common slot iff none ends before another starts. Checking every triple
of distinct tags therefore enforces the processor bound without iterating to the deadline.
The edge checks also enforce transitivity; strict increase of start times rules out loops.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwo

open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance
  PrecedenceConstrainedSchedulingFeasible Task taskLength Prec running)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := PrecedenceConstrainedSchedulingInstance
private abbrev Entry := ℕ × ℕ × ℕ

private def fits (D l : ℕ) (e : Entry) : Bool :=
  decide (0 < e.1) && decide (e.2.2 < D) &&
    ((decide (l = 1) && decide (e.2.1 = e.2.2)) || (decide (l = 2) && decide (e.2.1 < e.2.2)))

private def compatible (a b c : Entry) : Bool :=
  decide (a.1 = b.1) || decide (a.1 = c.1) || decide (b.1 = c.1) ||
    decide (a.2.2 < b.2.1) || decide (a.2.2 < c.2.1) || decide (b.2.2 < a.2.1) ||
    decide (b.2.2 < c.2.1) || decide (c.2.2 < a.2.1) || decide (c.2.2 < b.2.1)

private def Valid (i : Input) (f : Task i → Entry) : Prop :=
  i.2.1 = 2 ∧ 0 < i.2.2.2 ∧
  (∀ t, fits i.2.2.2 (taskLength i t) (f t) = true) ∧
  StrictMono (fun t => (f t).1) ∧
  (∀ a b c, compatible (f a) (f b) (f c) = true) ∧
  (∀ p ∈ i.2.2.1, ∃ a b : Task i, p = (a.val, b.val) ∧ (f a).2.2 < (f b).2.1) ∧
  ∀ p ∈ i.2.2.1, ∀ q ∈ i.2.2.1, p.2 = q.1 → (p.1, q.2) ∈ i.2.2.1

private theorem sound {i : Input} {f : Task i → Entry} (h : Valid i f) :
    WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  obtain ⟨hm, hD, hr, htags, hc, he, ht⟩ := h
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
  have hend (t : Task i) : (f t).2.1 + taskLength i t ≤ (f t).2.2 + 1 := by
    have := hr t
    omega
  have hprec (a b : Task i) (hab : Prec i a b) : (f a).2.2 < (f b).2.1 := by
    obtain ⟨a', b', hp, hh⟩ := he _ hab
    obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' :=
      ⟨Fin.ext (congrArg Prod.fst hp), Fin.ext (congrArg Prod.snd hp)⟩
    exact hh
  refine ⟨⟨?_, hm, ?_, { irrefl := ?_, trans := ?_ }, hD⟩, fun t => (f t).2.1, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hl
    exact (hr t).2.imp And.left And.left
  · intro p hp
    obtain ⟨a, b, rfl, -⟩ := he p hp
    exact ⟨a.isLt, b.isLt⟩
  · intro a ha
    have := hprec a a ha
    have := hr a
    omega
  · exact fun _ _ _ hab hbc => ht _ hab _ hbc rfl
  · intro u
    rw [hm]
    by_contra! hover
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hover
    simp only [running, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc'
    have h₃ := hc a b c
    simp only [compatible, Bool.or_eq_true, decide_eq_true_eq] at h₃
    have h₁ := htags.injective.ne hab
    have h₂ := htags.injective.ne hac
    have h₄ := htags.injective.ne hbc
    have := hend a
    have := hend b
    have := hend c
    omega
  · intro t
    exact (hend t).trans (hr t).1.2
  · exact fun a b hab => (hend a).trans (hprec a b hab)

private def record (i : Input) (σ : Task i → ℕ) (t : Task i) : Entry :=
  (t.val + 1, σ t, σ t + taskLength i t - 1)

private theorem complete {i : Input} (hw : WellFormed i) {σ : Task i → ℕ}
    (hm : ∀ u, (running i σ u).card ≤ i.2.1) (hd : ∀ t, σ t + taskLength i t ≤ i.2.2.2)
    (hp : ∀ a b, Prec i a b → σ a + taskLength i a ≤ σ b) : Valid i (record i σ) := by
  obtain ⟨hl, htwo, he, ho, hD⟩ := hw
  have len (t : Task i) : taskLength i t = 1 ∨ taskLength i t = 2 := hl _ (List.get_mem _ _)
  refine ⟨htwo, hD, ?_, fun _ _ h => Nat.succ_lt_succ h, ?_, ?_, ?_⟩
  · intro t
    simp only [fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    simp only [record]
    have := hd t
    have := len t
    omega
  · intro a b c
    by_contra hbad
    simp only [compatible, Bool.or_eq_true, decide_eq_true_eq] at hbad
    simp only [record, not_or, not_lt, Nat.succ.injEq] at hbad
    let u := max (σ a) (max (σ b) (σ c))
    have hover : 2 < (running i σ u).card := by
      have hpos (t : Task i) : 0 < taskLength i t := by have := len t; omega
      have ha := hpos a
      have hb := hpos b
      have hc := hpos c
      refine Finset.two_lt_card_iff.mpr ⟨a, b, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, u, ne_eq, max_lt_iff,
          ← Fin.val_inj]
        omega
    exact (not_lt_of_ge (hm u)) (htwo.symm ▸ hover)
  · intro p h
    let a : Task i := ⟨p.1, (he p h).1⟩
    let b : Task i := ⟨p.2, (he p h).2⟩
    refine ⟨a, b, rfl, ?_⟩
    have := hp a b h
    have := len a
    simp only [record]
    omega
  · rintro ⟨a, b⟩ hab ⟨b', c⟩ hbc (rfl : b = b')
    exact ho.trans ⟨a, (he _ hab).1⟩ ⟨b, (he _ hab).2⟩ ⟨c, (he _ hbc).2⟩ hab hbc

/-! ### Checking the decoded list of intervals -/

private def check (i : Input) (es : List Entry) : Bool :=
  decide (i.1.length = es.length) && decide (i.2.1 = 2) && decide (0 < i.2.2.2) &&
    (i.1.zip es).all (fun z => fits i.2.2.2 z.1 z.2) &&
    decide (es.Pairwise fun a b => a.1 < b.1) &&
    es.all (fun a => es.all fun b => es.all fun c => compatible a b c) &&
    i.2.2.1.all (fun p => decide (p.1 < es.length) && decide (p.2 < es.length) &&
      decide ((es.getD p.1 default).2.2 < (es.getD p.2 default).2.1)) &&
    i.2.2.1.all (fun p => i.2.2.1.all fun q =>
      !decide (p.2 = q.1) || decide ((p.1, q.2) ∈ i.2.2.1))

private theorem check_iff {i : Input} {f : Task i → Entry} :
    check i (List.ofFn f) = true ↔ Valid i f := by
  have rows : (∀ z ∈ i.1.zip (List.ofFn f), fits i.2.2.2 z.1 z.2 = true) ↔
      ∀ t, fits i.2.2.2 (taskLength i t) (f t) = true := by
    simp only [List.forall_mem_iff_getElem, List.getElem_zip, List.getElem_ofFn,
      List.length_zip, List.length_ofFn, min_self, Fin.forall_iff, taskLength, List.get_eq_getElem]
  have get (t : Task i) : (List.ofFn f).getD t.val default = f t := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have edge (p : ℕ × ℕ) : (p.1 < i.1.length ∧ p.2 < i.1.length ∧
      ((List.ofFn f).getD p.1 default).2.2 < ((List.ofFn f).getD p.2 default).2.1) ↔
      ∃ a b : Task i, p = (a.val, b.val) ∧ (f a).2.2 < (f b).2.1 := by
    constructor
    · rintro ⟨ha, hb, h⟩
      exact ⟨⟨_, ha⟩, ⟨_, hb⟩, rfl, by rwa [← get, ← get]⟩
    · rintro ⟨a, b, rfl, h⟩
      exact ⟨a.isLt, b.isLt, by simpa only [get] using h⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, true_and,
    List.all_eq_true, rows, List.pairwise_ofFn, List.forall_mem_ofFn_iff, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, or_iff_not_imp_left, not_not, and_assoc, edge,
    Valid, StrictMono]

private theorem polyCheck : PolyRaw (fun z : Input × List Entry => check z.1 z.2) := by
  have hzip : PolyRaw (fun z : Input × List Entry => z.1.1.zip z.2) :=
    PolyRaw.comp (f := fun z : Input × List Entry => (z.1.1, z.2)) (by fun_prop) PolyRaw.zip
  have htags : PolyRaw (fun z : Input × List Entry =>
      decide (z.2.Pairwise fun a b => a.1 < b.1)) := by
    simpa only [decide_eq_true_eq] using PolyRaw.listPairwise
      (h := fun z : Input × List Entry => z.2) (R := fun _ a b => decide (a.1 < b.1))
      PolyRaw.snd (by fun_prop)
  unfold check fits compatible
  fun_prop

/-! ### A quadratic witness bound -/

private theorem record_bound {i : Input} {σ : Task i → ℕ}
    (hd : ∀ t, σ t + taskLength i t ≤ i.2.2.2) :
    (bitEncode (List.ofFn (record i σ))).length ≤
      (bitEncode i).length * (10 * (bitEncode i).length + 5) := by
  have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  have hD : i.2.2.2.size ≤ (bitEncode i).length := by
    rw [← BinaryNatEncoding.length_bitEncode]
    exact (PolyRaw.length_encode_snd_le i.2.2).trans
      ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i))
  refine (PolyRaw.length_encode_list_le _ (5 * (bitEncode i).length + 2) ?_).trans ?_
  · rw [List.forall_mem_ofFn_iff]
    intro t
    have htag : (t.val + 1).size ≤ t.val + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have ht := hd t
    have hs := (Nat.size_le_size (show σ t ≤ i.2.2.2 by omega)).trans hD
    have he := (Nat.size_le_size (show σ t + taskLength i t - 1 ≤ i.2.2.2 by omega)).trans hD
    conv_lhs => simp only [record, PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul hn (by omega)

/-- **TWO-PROCESSOR PRECEDENCE CONSTRAINED SCHEDULING (task lengths 1 and 2) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorPrecedenceSchedulingLengthsOneTwo_mem_NP :
    twoProcessorPrecedenceSchedulingLengthsOneTwoDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have cc := polyCanonical_prod c c
  have dd := polyDecodable_prod d d
  refine mem_NP_of_polyRaw (P := fun i : Input => WellFormed i ∧
      PrecedenceConstrainedSchedulingFeasible i)
    (polyCanonical_prod (polyCanonical_list c)
      (polyCanonical_prod c (polyCanonical_prod (polyCanonical_list cc) c)))
    (polyDecodable_prod (polyDecodable_list d)
      (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list dd) d)))
    (polyCanonical_list (polyCanonical_prod c cc)) (polyDecodable_list (polyDecodable_prod d dd))
    ?_ polyCheck ?_ (Polynomial.X * (Polynomial.C 10 * Polynomial.X + Polynomial.C 5)) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;>
      simp [twoProcessorPrecedenceSchedulingLengthsOneTwoDec, hx]
  · intro i es hv
    have hlen : i.1.length = es.length := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hv
      exact hv.1
    let f : Task i → Entry := fun t => es.get (Fin.cast hlen t)
    have he : es = List.ofFn f := (List.ofFn_get es).symm.trans (List.ofFn_congr hlen.symm _)
    rw [he] at hv
    exact sound (check_iff.mp hv)
  · rintro i ⟨hw, σ, hm, hd, hp⟩
    refine ⟨List.ofFn (record i σ), check_iff.mpr (complete hw hm hd hp), ?_⟩
    simpa using record_bound hd

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorPrecedenceSchedulingLengthsOneTwo
