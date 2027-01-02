/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartiallyOrderedKnapsackDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# PARTIALLY ORDERED KNAPSACK belongs to NP

The certificate of a set `U'` of elements is its mask, with one bit per element, true at the
elements of `U'`. The check `check i m` reads a mask of any length: a missing bit counts as false,
and the bits past the last element are ignored. It asks that the instance is well formed (the order
pairs name elements, the listed relation is irreflexive and transitive, and the sizes, the values,
`B` and `K` are positive), that `U'` contains `uₐ` whenever it contains `u_b`, for each order pair
`(a, b)`, and that the sizes of the elements of `U'` sum to at most `B` and their values to at
least `K`.

* `check_iff`: a mask passes the check exactly when the instance is well formed and the set of the
  elements at which the mask is true is closed under predecessors and meets both bounds.
* `partiallyOrderedKnapsack_mem_NP`: PARTIALLY ORDERED KNAPSACK belongs to NP. A yes-instance has
  an accepted certificate, the mask of a feasible set, whose encoding is at most three times as
  long as the canonical encoding of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The sum of `f` over the elements of the list `l` at the positions where the mask `m` is true. -/
private def total (f : ℕ × ℕ → ℕ) (l : List (ℕ × ℕ)) (m : List Bool) : ℕ :=
  ((List.range l.length).map fun k => if m.getD k false then f (l.getD k (0, 0)) else 0).sum

/-- The check of a mask `m` against a decoded instance. -/
private def check (i : PartiallyOrderedKnapsackInstance) (m : List Bool) : Bool :=
  let js := List.range i.1.length
  i.2.1.all (fun p => decide (p.1 < i.1.length ∧ p.2 < i.1.length)) &&
    js.all (fun a => !decide ((a, a) ∈ i.2.1)) &&
    js.all (fun a => js.all fun b => js.all fun c =>
      !decide ((a, b) ∈ i.2.1 ∧ (b, c) ∈ i.2.1) || decide ((a, c) ∈ i.2.1)) &&
    i.1.all (fun u => decide (0 < u.1 ∧ 0 < u.2)) && decide (0 < i.2.2.1 ∧ 0 < i.2.2.2) &&
    js.all (fun b => !m.getD b false ||
      js.all fun a => !decide ((a, b) ∈ i.2.1) || m.getD a false) &&
    decide (total Prod.fst i.1 m ≤ i.2.2.1) && decide (i.2.2.2 ≤ total Prod.snd i.1 m)

/-- `total f l m` is the sum of `f` over the entries of `l`, indexed by `Fin l.length`, at which `m`
is true. -/
private theorem total_eq (f : ℕ × ℕ → ℕ) (l : List (ℕ × ℕ)) (m : List Bool) :
    total f l m = ∑ u : Fin l.length with m.getD u.val false = true, f (l.get u) := by
  rw [Finset.sum_filter]
  refine (Finset.sum_range fun k => if m.getD k false then f (l.getD k (0, 0)) else 0).trans ?_
  simp

/-- A mask `m` passes the check of `i` exactly when `i` is well formed and the set of the elements
at which `m` is true is closed under predecessors, has total size at most `B` and has total value at
least `K`. -/
private theorem check_iff {i : PartiallyOrderedKnapsackInstance} {m : List Bool} :
    check i m = true ↔ WellFormed i ∧
      (∀ u : Fin i.1.length, m.getD u false = true → ∀ u', Precedes i u' u →
        m.getD u' false = true) ∧
      ∑ u : Fin i.1.length with m.getD u.val false = true, size i u ≤ i.2.2.1 ∧
      i.2.2.2 ≤ ∑ u : Fin i.1.length with m.getD u.val false = true, value i u := by
  have hs : IsStrictOrder (Fin i.1.length) (Precedes i) ↔ (∀ a, ¬Precedes i a a) ∧
      ∀ a b c, Precedes i a b → Precedes i b c → Precedes i a c :=
    ⟨fun h => ⟨h.irrefl, h.trans⟩, fun h => { irrefl := h.1, trans := h.2 }⟩
  simp only [check, WellFormed, hs, total_eq, Precedes, Fin.forall_iff, size, value,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true,
    List.mem_range, and_assoc, and_imp, ← imp_iff_not_or, ← Bool.not_eq_true]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

/-- **PARTIALLY ORDERED KNAPSACK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partiallyOrderedKnapsack_mem_NP :
    partiallyOrderedKnapsackDec ∈ Cslib.Complexity.NP := by
  have hp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PartiallyOrderedKnapsackFeasible i)
    (polyCanonical_prod (polyCanonical_list hp) (polyCanonical_prod (polyCanonical_list hp) hp))
    (polyDecodable_prod (polyDecodable_list hd) (polyDecodable_prod (polyDecodable_list hd) hd))
    (polyCanonical_list polyCanonical_bool) (polyDecodable_list polyDecodable_bool)
    (fun x => ?_) (V := fun z => check z.1 z.2) ?_ (fun i m h => ?_)
    (3 * Polynomial.X) ?_
  · cases hx : bitDecode (α := PartiallyOrderedKnapsackInstance) x <;>
      simp [partiallyOrderedKnapsackDec, hx]
  · unfold check total
    fun_prop
  · obtain ⟨hw, hS, hB, hK⟩ := check_iff.mp h
    exact ⟨hw, _, by simpa using hS, hB, hK⟩
  · rintro i ⟨hw, S, hS, hB, hK⟩
    have hm (u : Fin i.1.length) :
        (List.ofFn fun v => decide (v ∈ S)).getD u false = true ↔ u ∈ S := by simp
    refine ⟨List.ofFn fun u => decide (u ∈ S), check_iff.mpr ⟨hw, ?_⟩, ?_⟩
    · simpa only [hm, Finset.filter_mem_eq_inter, Finset.univ_inter] using ⟨hS, hB, hK⟩
    · have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
      simpa [length_bitEncode_bits] using hn

end MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack
