/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Fin

/-!
# PRECEDENCE CONSTRAINED SCHEDULING belongs to NP

The problem and its encoding are those of
`CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDefs`, which also gives its sources.
For an instance with `n` tasks, `m` processors, the list `L` of pairs and the deadline `D`, a
certificate lists the start times in task order. The check requires unit lengths and positive `m`
and `D`. Each pair in `L` must name distinct tasks with indices below `n`, and the relation given
by `L` must be transitive. There must be `n` start times, all below `D`, increasing along every
listed pair. No start time may occur more than `m` times: with unit lengths the tasks running at
time `u` are those that start at `u`.

* `check_sound`, `check_complete`: a passing list gives a well-formed instance with a feasible
  schedule, and the start times of any feasible schedule for a well-formed instance pass.
* `length_startTimes_le`: if the schedule meets the deadline and the canonical instance encoding
  has length `N`, its list of start times encodes in at most `N * (2 * N + 1)` bits.
* `precedenceConstrainedScheduling_mem_NP`: `mem_NP_of_polyRaw` handles decoding and turns the
  polynomial-time check on decoded values into a proof of membership in NP.

The layout of the proof (a check on decoded instances with its soundness, completeness and length
bound, followed by the NP membership
argument) is adapted from `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check on decoded instances -/

/-- The pair `(a, b)` names two different tasks below `n`: `a < n`, `b < n` and `a ≠ b`. -/
private def pairOk (n : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.1 < n) && decide (p.2 < n) && !decide (p.1 = p.2)

/-- The pairs `p = (a, b)` and `q = (b', d)` have `b ≠ b'`, or `(a, d)` is in `L`. -/
private def composeOk (L : List (ℕ × ℕ)) (p q : ℕ × ℕ) : Bool :=
  !decide (p.2 = q.1) || decide ((p.1, q.2) ∈ L)

/-- Check the list `s` against the decoded instance `(l, m, L, D)` with `n` tasks: every length
is `1`, `0 < m`, every listed pair names two different tasks, `(a, d)` is listed whenever `(a, b)`
and `(b, d)` are, `0 < D`, and `s` lists `n` start times below `D` that increase along every
listed pair and occur at most `m` times each. -/
private def check (i : PrecedenceConstrainedSchedulingInstance) (s : List ℕ) : Bool :=
  i.1.all (fun l => decide (l = 1)) && decide (0 < i.2.1) && i.2.2.1.all (pairOk i.1.length) &&
    (i.2.2.1.all fun p => i.2.2.1.all (composeOk i.2.2.1 p)) && decide (0 < i.2.2.2) &&
    (decide (i.1.length = s.length) && s.all fun t => decide (t < i.2.2.2)) &&
    i.2.2.1.all (fun p => decide (s.getD p.1 0 < s.getD p.2 0)) &&
    s.all fun t => decide (s.count t ≤ i.2.1)

/-- With unit lengths, the tasks running at time `u` are those that start at `u`. -/
private theorem running_eq {i : PrecedenceConstrainedSchedulingInstance} (h : ∀ l ∈ i.1, l = 1)
    (σ : Task i → ℕ) (u : ℕ) : running i σ u = Finset.univ.filter fun t => σ t = u := by
  ext t
  have ht : taskLength i t = 1 := h _ (List.get_mem _ _)
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, ht]
  omega

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible schedule. -/
private theorem check_sound {i : PrecedenceConstrainedSchedulingInstance} {s : List ℕ}
    (h : check i s = true) : WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  obtain ⟨lens, m, L, D⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hl, hm⟩, hp⟩, hc⟩, hD⟩, hn, hs⟩, hprec⟩, hcap⟩ := h
  simp only [pairOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at hp
  simp only [composeOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at hc
  have hlen (t : Fin lens.length) : taskLength (lens, m, L, D) t = 1 := hl _ (List.get_mem _ _)
  let σ : Task (lens, m, L, D) → ℕ := fun t => s.getD t 0
  have hof : List.ofFn σ = s := by
    refine List.ext_getElem (by simp [hn]) fun k h₁ h₂ => ?_
    simp [σ, List.getElem?_eq_getElem h₂]
  refine ⟨⟨hl, hm, fun p hp' => (hp p hp').1, ?_, hD⟩, σ, fun u => ?_, fun t => ?_, ?_⟩
  · exact { irrefl := fun a ha => (hp _ ha).2 rfl
            trans := fun a b c hab hbc => (hc _ hab _ hbc).resolve_left (not_not.mpr rfl) }
  · rw [running_eq hl, ← List.count_ofFn, hof]
    by_cases hu : u ∈ s
    · exact hcap u hu
    · rw [List.count_eq_zero_of_not_mem hu]
      exact Nat.zero_le _
  · have ht : (t : ℕ) < s.length := hn ▸ t.2
    change s.getD t 0 + taskLength (lens, m, L, D) t ≤ D
    rw [hlen, List.getD_eq_getElem _ _ ht]
    exact hs _ (List.getElem_mem ht)
  · intro t t' h
    rw [hlen]
    exact hprec _ h

/-- **Completeness.** For a well-formed instance, the list of start times of a schedule `σ`
respecting processor capacity, the deadline and precedence passes the check. -/
private theorem check_complete {i : PrecedenceConstrainedSchedulingInstance} (hw : WellFormed i)
    {σ : Task i → ℕ} (hcap : ∀ u, (running i σ u).card ≤ i.2.1)
    (hD : ∀ t, σ t + taskLength i t ≤ i.2.2.2)
    (hP : ∀ t t', Prec i t t' → σ t + taskLength i t ≤ σ t') :
    check i (List.ofFn σ) = true := by
  obtain ⟨lens, m, L, D⟩ := i
  obtain ⟨hl, hm, hpairs, hso, hD0⟩ := hw
  dsimp only at hcap hD hl hm hpairs hD0
  have hlen (t : Fin lens.length) : taskLength (lens, m, L, D) t = 1 := hl _ (List.get_mem _ _)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_ofFn]
  refine ⟨⟨⟨⟨⟨⟨⟨hl, hm⟩, fun p hp => ?_⟩, fun p hp q hq => ?_⟩, hD0⟩, trivial, fun x hx => ?_⟩,
    fun p hp => ?_⟩, fun x _ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hpairs p hp
    simp only [pairOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    refine ⟨⟨h₁, h₂⟩, fun he => hso.irrefl ⟨p.1, h₁⟩ ?_⟩
    change (p.1, p.1) ∈ L
    rwa [show (p.1, p.1) = p from Prod.ext rfl he]
  · simp only [composeOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    by_cases he : p.2 = q.1
    · obtain ⟨hp₁, hp₂⟩ := hpairs p hp
      obtain ⟨-, hq₂⟩ := hpairs q hq
      refine Or.inr (hso.trans ⟨p.1, hp₁⟩ ⟨p.2, hp₂⟩ ⟨q.2, hq₂⟩ hp ?_)
      change (p.2, q.2) ∈ L
      rwa [he]
    · exact Or.inl he
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx
    have := hD t
    rw [hlen] at this
    exact this
  · obtain ⟨h₁, h₂⟩ := hpairs p hp
    rw [List.getD_eq_getElem _ _ (by simpa using h₁), List.getD_eq_getElem _ _ (by simpa using h₂),
      List.getElem_ofFn, List.getElem_ofFn]
    have := hP ⟨p.1, h₁⟩ ⟨p.2, h₂⟩ hp
    rw [hlen] at this
    exact this
  · have := hcap x
    rw [running_eq hl] at this
    simpa only [List.count_ofFn] using this

/-- If `σ` meets the deadline, its start times in task order encode in at most `N * (2 * N + 1)`
bits, where `N` is the length of the canonical instance encoding. -/
private theorem length_startTimes_le {i : PrecedenceConstrainedSchedulingInstance} {σ : Task i → ℕ}
    (hD : ∀ t, σ t + taskLength i t ≤ i.2.2.2) :
    (bitEncode (List.ofFn σ)).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  refine (list_nat_encode_length_le (List.ofFn σ) i.2.2.2.size ?_).trans ?_
  · intro a ha
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
    exact Nat.size_le_size ((Nat.le_add_right _ _).trans (hD t))
  · have := PolyRaw.length_le_encode_list i.1
    simp only [List.length_ofFn, PolyRaw.encode_prod, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    exact Nat.mul_le_mul (by omega) (by omega)

attribute [local fun_prop] PolyRaw.le

/-- Checking a decoded instance and a list of start times is raw polynomial-time. -/
private theorem polyCheck :
    PolyRaw (fun z : PrecedenceConstrainedSchedulingInstance × List ℕ => check z.1 z.2) := by
  unfold check pairOk composeOk
  simp only [List.count_eq_length_filter, Bool.beq_eq_decide_eq]
  fun_prop

-- Credits for the raw verifier now replaced by `mem_NP_of_polyRaw`:
-- Copy of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
-- Adapted from `ConjunctiveBooleanQueryMemNP.verify`.
-- Copy of the private `decodeNat_eq_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
-- Adapted from `ConjunctiveBooleanQueryMemNP.verify_of_decode`.
-- Adapted from `ConjunctiveBooleanQueryMemNP.verify_of_decode_none_left`.
-- Adapted from `ConjunctiveBooleanQueryMemNP.verify_of_decode_none_right`.
-- Adapted from `ConjunctiveBooleanQueryMemNP.polyVerify`.
-- Adapted from `ConjunctiveBooleanQueryMemNP.conjunctiveBooleanQuery_mem_NP`.
/-- **PRECEDENCE CONSTRAINED SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem precedenceConstrainedScheduling_mem_NP :
    precedenceConstrainedSchedulingDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) (polyCanonical_prod
      polyCanonical_nat (polyCanonical_prod (polyCanonical_list (polyCanonical_prod
        polyCanonical_nat polyCanonical_nat)) polyCanonical_nat)))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod (polyDecodable_list (polyDecodable_prod
        polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat) ?_ polyCheck
    (fun _ _ => check_sound) (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := PrecedenceConstrainedSchedulingInstance) x <;>
      simp [precedenceConstrainedSchedulingDec, hx]
  · rintro i ⟨hw, σ, hcap, hD, hP⟩
    exact ⟨List.ofFn σ, check_complete hw hcap hD hP, by simpa using length_startTimes_le hD⟩

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
