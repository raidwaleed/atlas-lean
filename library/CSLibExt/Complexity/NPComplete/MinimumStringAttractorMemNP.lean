/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.Finset.Card
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM STRING ATTRACTOR belongs to NP

A certificate is a list of marked positions. The verifier checks that the list has at most `p`
entries, all positions of the word `T`, and that every substring `T[i..j]` with `i ≤ j < |T|` has an
occurrence `T[i'..j']` with `i' ≤ j' < |T|` and a marked position in `[i', j']`. It tries all pairs
of positions of `T`. A yes-instance `(T, p)` whose canonical encoding has length `n` has an accepted
certificate of encoded length at most `n (2 n + 1)`.

Source:
D. Kempa and N. Prezza, "At the roots of dictionary compression: string attractors",
Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 827-840,
doi:10.1145/3188745.3188814; full version arXiv:1710.10964, Definition 3.1 (string attractor),
Section 4 (the language `ATTRACTOR`) and Theorem 4.2 (with `k = n`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor

/-- An instance: the string `T` (letters are natural numbers) and the size bound `p`. -/
abbrev MinimumStringAttractorInstance := List ℕ × ℕ

/-- The substring `T[i..j]` of `T` (0-based, both ends included); it has length `j + 1 - i`
when `i ≤ j < |T|`. -/
def substring (T : List ℕ) (i j : ℕ) : List ℕ :=
  (T.drop i).take (j + 1 - i)

/-- `Γ` is a string attractor of `T` (Kempa and Prezza, Definition 3.1): a set of positions of
`T` such that every substring `T[i..j]` with `i ≤ j < |T|` has an occurrence
`T[i'..j'] = T[i..j]` with `i' ≤ j' < |T|` and some position of `Γ` in `[i', j']`; pairs with
`j ≥ |T|` are not tested. -/
def IsStringAttractor (T : List ℕ) (Γ : Finset ℕ) : Prop :=
  (∀ x ∈ Γ, x < T.length) ∧
    ∀ i j, i ≤ j → j < T.length →
      ∃ i' j', i' ≤ j' ∧ j' < T.length ∧ substring T i' j' = substring T i j ∧
        ∃ x ∈ Γ, i' ≤ x ∧ x ≤ j'

/-- `T` has a string attractor of size at most `p`. -/
def MinimumStringAttractorFeasible (i : MinimumStringAttractorInstance) : Prop :=
  ∃ Γ : Finset ℕ, IsStringAttractor i.1 Γ ∧ Γ.card ≤ i.2

open Classical in
/-- MINIMUM STRING ATTRACTOR as a decision problem over bitstrings. -/
noncomputable def minimumStringAttractorDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinimumStringAttractorInstance) x with
  | some i => decide (MinimumStringAttractorFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The test of a list `L` of marked positions: its length is at most `z.1.2`, its entries are
positions of `z.1.1`, and every nonempty substring has an occurrence containing an entry. -/
private def check (z : MinimumStringAttractorInstance × List ℕ) : Bool :=
  let R := List.range z.1.1.length
  decide (z.2.length ≤ z.1.2) && z.2.all (fun x => decide (x < z.1.1.length)) &&
    R.all fun i => R.all fun j => decide (j < i) || R.any fun i' => R.any fun j' =>
      decide (i' ≤ j') && decide (substring z.1.1 i' j' = substring z.1.1 i j) &&
        z.2.any fun x => decide (i' ≤ x) && decide (x ≤ j')

private theorem check_iff {T L : List ℕ} {p : ℕ} :
    check ((T, p), L) = true ↔ L.length ≤ p ∧ IsStringAttractor T L.toFinset := by
  simp only [check, IsStringAttractor, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range, List.mem_toFinset, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h i j hij hj => ?_,
    fun h i _ j hj => ?_⟩
  · obtain ⟨i', -, j', hj', hij', hs, hx⟩ := (h i (by omega) j hj).resolve_left (by omega)
    exact ⟨i', j', hij', hj', hs, hx⟩
  · refine (lt_or_ge j i).imp_right fun hij => ?_
    obtain ⟨i', j', hij', hj', hs, hx⟩ := h i j hij hj
    exact ⟨i', by omega, j', hj', hij', hs, hx⟩

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw check := by
  unfold check substring
  fun_prop

/-- **MINIMUM STRING ATTRACTOR belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumStringAttractor_mem_NP :
    minimumStringAttractorDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := MinimumStringAttractorFeasible)
    (polyCanonical_prod hc polyCanonical_nat) (polyDecodable_prod hd polyDecodable_nat) hc hd
    (fun x => ?_) polyCheck (fun i L h => ?_)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) fun i ⟨Γ, hΓ, hp⟩ => ?_
  · cases hx : bitDecode (α := MinimumStringAttractorInstance) x <;>
      simp [minimumStringAttractorDec, hx]
  · obtain ⟨hp, hL⟩ := check_iff.mp h
    exact ⟨L.toFinset, hL, L.toFinset_card_le.trans hp⟩
  · refine ⟨Γ.toList, check_iff.mpr (by simpa using ⟨hp, hΓ⟩), ?_⟩
    have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    have hcard : Γ.card ≤ i.1.length := by
      simpa using Finset.card_le_card fun x hx => Finset.mem_range.mpr (hΓ.1 x hx)
    simpa using bounded_nat_list_encode_length_le Γ.toList _
      (by simpa using hcard.trans hn) fun x hx => (hΓ.1 x (Finset.mem_toList.mp hx)).trans_le hn

end MetaMathlibExt.Complexity.NPComplete.MinimumStringAttractor
