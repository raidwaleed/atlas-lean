/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceSchedulingDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# NP membership for precedence scheduling on two dedicated processors

`twoDedicatedProcessorPrecedenceScheduling_mem_NP` uses a list of start times, one per task. A
Boolean check on the decoded instance and this list tests that the instance is well-formed and
that the start times form a schedule meeting the deadline.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling

open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance Task taskLength Prec running)

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

-- The conditions on an instance `((l, m, es, d), ps)` and a list `ts` of start times: there are two
-- processors, all lengths are `1`, `d` is positive, `ps` gives one processor below `m` and `ts` one
-- start time below `d` per task, the pairs `es` name tasks, are transitive and start in order, and
-- different tasks on one processor start at different times.
private def Valid (l : List ℕ) (m : ℕ) (es : List (ℕ × ℕ)) (d : ℕ) (ps ts : List ℕ) : Prop :=
  m = 2 ∧ 0 < d ∧ ps.length = l.length ∧ ts.length = l.length ∧
  (∀ a ∈ l, a = 1) ∧ (∀ a ∈ ps, a < m) ∧ (∀ a ∈ ts, a < d) ∧
  (∀ p ∈ es, ∀ q ∈ es, p.2 = q.1 → (p.1, q.2) ∈ es) ∧
  (∀ z ∈ es, (z.1 < l.length ∧ z.2 < l.length) ∧ ts.getD z.1 0 < ts.getD z.2 0) ∧
  ∀ a ∈ List.range l.length, ∀ b ∈ List.range l.length,
    a ≠ b → ps.getD a 0 = ps.getD b 0 → ts.getD a 0 ≠ ts.getD b 0

-- The conditions `Valid` as a Boolean test on an instance and a list of start times.
private def check (z : DedicatedProcessorsInstance × List ℕ) : Bool :=
  decide (z.1.1.2.1 = 2) && decide (0 < z.1.1.2.2.2) &&
    decide (z.1.2.length = z.1.1.1.length) && decide (z.2.length = z.1.1.1.length) &&
    z.1.1.1.all (fun a => decide (a = 1)) && z.1.2.all (fun a => decide (a < z.1.1.2.1)) &&
    z.2.all (fun a => decide (a < z.1.1.2.2.2)) &&
    z.1.1.2.2.1.all (fun p => z.1.1.2.2.1.all fun q =>
      !decide (p.2 = q.1) || decide ((p.1, q.2) ∈ z.1.1.2.2.1)) &&
    z.1.1.2.2.1.all (fun p => decide (p.1 < z.1.1.1.length) && decide (p.2 < z.1.1.1.length) &&
      decide (z.2.getD p.1 0 < z.2.getD p.2 0)) &&
    (List.range z.1.1.1.length).all fun a => (List.range z.1.1.1.length).all fun b =>
      decide (a = b) || !decide (z.1.2.getD a 0 = z.1.2.getD b 0) ||
        !decide (z.2.getD a 0 = z.2.getD b 0)

private theorem check_iff {l ps ts : List ℕ} {m d : ℕ} {es : List (ℕ × ℕ)} :
    check (((l, m, es, d), ps), ts) = true ↔ Valid l m es d ps ts := by
  simp only [check, Valid, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, and_assoc, or_assoc, ne_eq,
    imp_iff_not_or, not_not]

private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

private theorem unitLength {i : PrecedenceConstrainedSchedulingInstance}
    (h : ∀ a ∈ i.1, a = 1) (u : Task i) : taskLength i u = 1 :=
  h _ (List.get_mem _ _)

private theorem capacity (i : DedicatedProcessorsInstance) (hw : WellFormed i)
    (σ : Task i.1 → ℕ) (hs : ∀ a b, a ≠ b → processor i a = processor i b → σ a ≠ σ b)
    (u : ℕ) : (running i.1 σ u).card ≤ i.1.2.1 := by
  have time (a : Task i.1) (ha : a ∈ running i.1 σ u) : σ a = u := by
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp ha).2
    rw [unitLength hw.1.1.1] at h₂
    omega
  rw [← Finset.card_range i.1.2.1]
  apply Finset.card_le_card_of_injOn (processor i)
  · intro a _
    apply Finset.mem_range.mpr
    have ha : a.val < i.2.length := by rw [hw.1.2.1]; exact a.isLt
    unfold processor
    rw [List.getD_eq_getElem _ _ ha]
    exact hw.1.2.2 _ (List.getElem_mem _)
  · intro a ha b hb he
    exact Classical.byContradiction fun h => hs a b h he ((time a ha).trans (time b hb).symm)

private theorem sound {l ps ts : List ℕ} {m d : ℕ} {es : List (ℕ × ℕ)}
    (h : Valid l m es d ps ts) :
    WellFormed ((l, m, es, d), ps) ∧ DedicatedProcessorsFeasible ((l, m, es, d), ps) := by
  obtain ⟨hm, hd, hp, hlen, hl, hps, ht, hc, he, hs⟩ := h
  let i : DedicatedProcessorsInstance := ((l, m, es, d), ps)
  let σ : Task i.1 → ℕ := fun a => ts.getD a.val 0
  have order (a b : Task i.1) (hab : Prec i.1 a b) : σ a < σ b :=
    (he (a.val, b.val) hab).2
  have hw : WellFormed i := by
    refine ⟨⟨⟨hl, show 0 < m by omega, fun z hz => (he z hz).1, ?_, hd⟩, hp, hps⟩, hm⟩
    exact { irrefl := fun a ha => (lt_irrefl _) (order a a ha)
            trans := fun a b c hab hbc => hc (a.val, b.val) hab (b.val, c.val) hbc rfl }
  have sep (a b : Task i.1) (hne : a ≠ b) (hab : processor i a = processor i b) :
      σ a ≠ σ b :=
    hs a.val (List.mem_range.mpr a.isLt) b.val (List.mem_range.mpr b.isLt)
      (fun h => hne (Fin.ext h)) hab
  refine ⟨hw, σ, capacity i hw σ sep, ?_, ?_, ?_⟩
  · intro a
    rw [unitLength hw.1.1.1]
    change ts.getD a.val 0 < d
    have ha : a.val < ts.length := by
      have := a.isLt
      change a.val < l.length at this
      omega
    rw [List.getD_eq_getElem _ _ ha]
    exact ht _ (List.getElem_mem _)
  · intro a b hab
    rw [unitLength hw.1.1.1]
    exact order a b hab
  · intro a b hne hab
    rw [unitLength hw.1.1.1, unitLength hw.1.1.1]
    exact lt_or_gt_of_ne (sep a b hne hab)

private theorem complete {l ps : List ℕ} {m d : ℕ} {es : List (ℕ × ℕ)}
    (hw : WellFormed ((l, m, es, d), ps))
    (hf : DedicatedProcessorsFeasible ((l, m, es, d), ps)) :
    ∃ ts : List ℕ, Valid l m es d ps ts := by
  obtain ⟨⟨⟨hl, _, he, ho, hd⟩, hp, hps⟩, hm⟩ := hw
  obtain ⟨σ, _, ht, hr, hs⟩ := hf
  let i : PrecedenceConstrainedSchedulingInstance := (l, m, es, d)
  let ts := List.ofFn σ
  have read (a : Task i) : ts.getD a.val 0 = σ a := by
    have ha : a.val < ts.length := by
      change a.val < (List.ofFn σ).length
      rw [List.length_ofFn]
      exact a.isLt
    rw [List.getD_eq_getElem _ _ ha]
    simp [ts]
  refine ⟨ts, hm, hd, hp, List.length_ofFn, hl, hps, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hv
    have := ht a
    rw [unitLength hl] at this
    exact this
  · intro p h₁ q h₂ heq
    obtain ⟨a, b⟩ := p
    obtain ⟨c, e⟩ := q
    change b = c at heq
    subst c
    exact ho.trans ⟨a, (he _ h₁).1⟩ ⟨b, (he _ h₁).2⟩ ⟨e, (he _ h₂).2⟩ h₁ h₂
  · intro z hz
    have h := he z hz
    refine ⟨h, ?_⟩
    let a : Task i := ⟨z.1, h.1⟩
    let b : Task i := ⟨z.2, h.2⟩
    have hab := hr a b hz
    rw [unitLength hl] at hab
    change ts.getD a.val 0 < ts.getD b.val 0
    rw [read a, read b]
    exact hab
  · intro a ha b hb hne heq
    let u : Task i := ⟨a, List.mem_range.mp ha⟩
    let v : Task i := ⟨b, List.mem_range.mp hb⟩
    have h := hs u v (fun e => hne (congrArg Fin.val e)) heq
    rw [unitLength hl, unitLength hl] at h
    change ts.getD u.val 0 ≠ ts.getD v.val 0
    rw [read u, read v]
    omega

-- Start times satisfying `Valid` have an encoding of length at most `n * (2 * n + 1)`, where `n` is
-- the length of the encoding of the instance.
private theorem length_encode_starts {l ps ts : List ℕ} {m d : ℕ} {es : List (ℕ × ℕ)}
    (h : Valid l m es d ps ts) :
    (bitEncode ts).length ≤ (Polynomial.X * (2 * Polynomial.X + 1) : Polynomial ℕ).eval
      (bitEncode (((l, m, es, d), ps) : DedicatedProcessorsInstance)).length := by
  obtain ⟨_, _, _, hlen, _, _, htime, _⟩ := h
  have hl := PolyRaw.length_le_encode_list l
  have hts := PolyRaw.length_encode_list_le ts (bitEncode d).length
    fun a ha => PolyRaw.length_encode_nat_mono (htime a ha).le
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat, PolyRaw.length_encode_prod]
  exact hts.trans (Nat.mul_le_mul (by omega) (by omega))

end Helpers

/-- **PRECEDENCE CONSTRAINED SCHEDULING belongs to NP on 2 dedicated processors.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoDedicatedProcessorPrecedenceScheduling_mem_NP :
    twoDedicatedProcessorPrecedenceSchedulingDec ∈ Cslib.Complexity.NP
    := by
  have hn := polyCanonical_nat
  have hn' := polyDecodable_nat
  have hl := polyCanonical_list hn
  have hl' := polyDecodable_list hn'
  refine mem_NP_of_polyRaw
    (P := fun i : DedicatedProcessorsInstance => WellFormed i ∧ DedicatedProcessorsFeasible i)
    (polyCanonical_prod (polyCanonical_prod hl (polyCanonical_prod hn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod hn hn)) hn))) hl)
    (polyDecodable_prod (polyDecodable_prod hl' (polyDecodable_prod hn' (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hn' hn')) hn'))) hl')
    hl hl' (fun x => ?_) polyRaw_check (fun _ _ h => sound (check_iff.mp h))
    (Polynomial.X * (2 * Polynomial.X + 1)) fun _ ⟨hw, hf⟩ => ?_
  · unfold twoDedicatedProcessorPrecedenceSchedulingDec
    cases bitDecode (α := DedicatedProcessorsInstance) x <;> simp
  · obtain ⟨ts, h⟩ := complete hw hf
    exact ⟨ts, check_iff.mpr h, length_encode_starts h⟩

end MetaMathlibExt.Complexity.NPComplete.TwoDedicatedProcessorPrecedenceScheduling
