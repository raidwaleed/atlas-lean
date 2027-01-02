/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NonTautologyDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Flatten

/-!
# NON-TAUTOLOGY belongs to NP

The verifier interprets the decoded list of indices as the variables assigned true. It checks
that variable tokens are in range and folds the postfix tokens over a stack of truth values.
Starting with just the bottom marker, the fold must leave one false value above that marker.

For a well-formed instance with a falsifying assignment, filtering the tokens' second fields
by that assignment gives a witness whose encoding is at most four times as long as the
canonical instance encoding. This avoids enumerating all variables up to the binary count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.NonTautology

open MetaMathlibExt BitstringEncoding
open Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- A final `false` marks the stack bottom; the empty bit string signals failure. -/
private def stackBits (σ : ℕ → Bool) : Option (List (Proposition (WithBot ℕ))) → List Bool
  | none => []
  | some s => s.map (Proposition.evalBool (valuation σ)) ++ [false]

/-- One stack operation, with `v` the variable lookup for the token's second field. -/
private def update (k : ℕ) (v : Bool) (s : List Bool) : List Bool :=
  let b := s.headD false
  let a := s.tail.headD false
  if s.isEmpty then []
  else if k = 0 then v :: s
  else if s.tail.isEmpty then []
  else if k = 1 then (!b) :: s.tail
  else if s.tail.tail.isEmpty then []
  else if k = 2 then (a && b) :: s.tail.tail
  else if k = 3 then (a || b) :: s.tail.tail
  else if k = 4 then (!a || b) :: s.tail.tail
  else []

private theorem update_eq (σ : ℕ → Bool) (k x : ℕ) (s : Option (List (Proposition (WithBot ℕ)))) :
    update k (σ x) (stackBits σ s) = stackBits σ (pushToken s (k, x)) := by
  rcases s with _ | (_ | ⟨b, _ | ⟨a, s⟩⟩) <;>
    rcases k with _ | _ | _ | _ | _ | k <;> first | rfl |
      simp [update, stackBits, pushToken, Proposition.neg, Proposition.evalBool, valuation]

private def step (T : List ℕ) (s : List Bool) (t : ℕ × ℕ) : List Bool :=
  update t.1 (decide (t.2 ∈ T)) s

private theorem run_eq {T : List ℕ} {σ : ℕ → Bool} {ts : List (ℕ × ℕ)}
    (ha : ∀ t ∈ ts, decide (t.2 ∈ T) = σ t.2) (s : Option (List (Proposition (WithBot ℕ)))) :
    ts.foldl (step T) (stackBits σ s) = stackBits σ (ts.foldl pushToken s) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons, step, ha t List.mem_cons_self, update_eq, List.foldl_cons]
    exact ih (fun u hu => ha u (List.mem_cons_of_mem _ hu)) _

private def check (q : NonTautologyInstance × List ℕ) : Bool :=
  (q.1.2.all fun t => !decide (t.1 = 0) || decide (t.2 < q.1.1)) &&
    decide (q.1.2.foldl (step q.2) [false] = [false, false])

private theorem check_iff {i : NonTautologyInstance} {T : List ℕ} {σ : ℕ → Bool}
    (ha : ∀ t ∈ i.2, decide (t.2 ∈ T) = σ t.2) :
    check (i, T) = true ↔ WellFormed i ∧
      ∃ E, parse i.2 = some E ∧ E.evalBool (valuation σ) = false := by
  have hr : i.2.foldl (step T) [false] = stackBits σ (i.2.foldl pushToken (some [])) :=
    run_eq ha (some [])
  simp only [check, hr, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or, WellFormed, parse]
  rcases i.2.foldl pushToken (some []) with _ | (_ | ⟨E, _ | ⟨F, s⟩⟩) <;> simp [stackBits]

private theorem polyCheck : PolyRaw check := by
  have hstack : PolyRaw (fun q : NonTautologyInstance × List ℕ =>
      q.1.2.foldl (step q.2) [false]) := by
    refine PolyRaw.foldl_delimit (α := NonTautologyInstance × List ℕ)
      (c := fun _ => [false]) (l := fun q => q.1.2) (f := fun p => step p.1.2 p.2.1 p.2.2)
      (PolyRaw.const _) (by fun_prop) ?_ ?_
    · simp only [step, update, ← List.drop_one]
      fun_prop
    · intro q s t
      have hu : (step q.2 s t).length ≤ s.length + 1 := by
        unfold step update
        split_ifs <;> simp only [List.length_cons, List.length_tail, List.length_nil] <;> omega
      simp only [length_bitEncode_bits, PolyRaw.encode_prod t, List.length_append, length_delimit]
      omega
  unfold check
  exact PolyRaw.and_comp (by fun_prop) (PolyRaw.decide_eq hstack (PolyRaw.const _))

/-- **NON-TAUTOLOGY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem nonTautology_mem_NP :
    nonTautologyDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ NonTautologyFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyCheck ?_ (Polynomial.C 4 * Polynomial.X) ?_
  · intro x
    cases hx : bitDecode (α := NonTautologyInstance) x <;> simp [nonTautologyDec, hx]
  · intro i T hv
    let σ := fun u => decide (u ∈ T)
    obtain ⟨h, E, hp, he⟩ := (check_iff (σ := σ) (fun _ _ => rfl)).mp hv
    exact ⟨h, E, hp, σ, he⟩
  · rintro i ⟨h, E, hp, σ, he⟩
    let T := (i.2.map Prod.snd).filter σ
    have ha : ∀ t ∈ i.2, decide (t.2 ∈ T) = σ t.2 := by
      intro t ht
      have hm : t.2 ∈ i.2.map Prod.snd := List.mem_map_of_mem ht
      simp [T, List.mem_filter, hm]
    refine ⟨T, (check_iff ha).mpr ⟨h, E, hp, he⟩, ?_⟩
    have hs : T.Sublist (i.2.map Prod.snd) := List.filter_sublist
    have hl : (bitEncode T).length ≤ (bitEncode (i.2.map Prod.snd)).length :=
      ((hs.map bitEncode).map delimit).flatten.length_le
    have ht := ListNatPair.projection_length_le (bitDecode_bitEncode i.2)
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, PolyRaw.encode_prod i,
      List.length_append]
    omega

end MetaMathlibExt.Complexity.NPComplete.NonTautology
