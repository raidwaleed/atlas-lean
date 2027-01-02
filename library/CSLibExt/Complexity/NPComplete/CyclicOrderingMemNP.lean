/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CyclicOrderingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fin.Tuple.Sort

/-!
# CYCLIC ORDERING belongs to NP

A certificate is a list `C` of pairs `(v, p)`, each giving the element `v` the position `p`. The
position `pos C v` of `v` is read from the first pair of `C` for `v`, and is `0` if there is none.
The check `Check i C` asks that the instance `i` with `n` elements is well formed, that is, every
triple has three distinct entries below `n`, and that the positions `x`, `y`, `z` of the entries
`a`, `b`, `c` of every triple `(a, b, c)` are in cyclic order: `x < y < z`, `y < z < x` or
`z < x < y`. Positions need not be distinct or below `n`, and an element may be listed more than
once or not at all.

* `check_sound`: a passing certificate gives a well-formed, feasible instance.
* `check_complete`: a well-formed, feasible instance whose canonical encoding has `N` bits has a
  passing certificate, which lists the entries of its triples, of at most `9 N²` bits.
* `polyCheck`: the check is raw polynomial-time.
* `cyclicOrdering_mem_NP`: CYCLIC ORDERING belongs to NP, by `mem_NP_of_polyRaw`.

The certificate as a list of pairs, and the split into a soundness and a completeness lemma, follow
`ConjunctiveBooleanQueryMemNP`.

Source: derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.CyclicOrdering

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The position in the first pair of `C` for the element `v`, and `0` if there is none. -/
private def pos (C : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((C.filter fun p => decide (p.1 = v)).headD (0, 0)).2

/-- `x`, `y` and `z` are in cyclic order: `x < y < z`, `y < z < x` or `z < x < y`. -/
private def Cyclic (x y z : ℕ) : Prop :=
  (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y)

/-- The check of a certificate `C` against an instance `i`: `i` is well formed, and `C` puts the
entries of every triple in cyclic order. -/
private def Check (i : CyclicOrderingInstance) (C : List (ℕ × ℕ)) : Prop :=
  WellFormed i ∧ ∀ t ∈ i.2, Cyclic (pos C t.1) (pos C t.2.1) (pos C t.2.2)

/-- Sorting by `key` keeps every strict comparison: the inverse of the sorting permutation
`Tuple.sort key` sends an element of smaller key to a smaller index. -/
private theorem sort_symm_lt {n : ℕ} {key : Fin n → ℕ} {a b : Fin n} (h : key a < key b) :
    (Tuple.sort key).symm a < (Tuple.sort key).symm b :=
  (Tuple.monotone_sort key).reflect_lt (by simpa using h)

/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : CyclicOrderingInstance} {C : List (ℕ × ℕ)} (h : Check i C) :
    WellFormed i ∧ CyclicOrderingFeasible i :=
  have hs {a b : Fin i.1} := sort_symm_lt (key := fun v : Fin i.1 => pos C v) (a := a) (b := b)
  ⟨h.1, _, Equiv.injective _, fun _ _ _ ht =>
    (h.2 _ ht).imp (.imp hs hs) (.imp (.imp hs hs) (.imp hs hs))⟩

/-- If a list gives every element `u` of `E` the position `g u`, then `pos` reads `g v` for every
`v` in `E`. -/
private theorem pos_map (g : ℕ → ℕ) {E : List ℕ} {v : ℕ} (hv : v ∈ E) :
    pos (E.map fun u => (u, g u)) v = g v := by
  induction E with
  | nil => simp at hv
  | cons u E ih =>
    by_cases h : u = v
    · simp [pos, h]
    · simpa [pos, h] using ih ((List.mem_cons.mp hv).resolve_left (Ne.symm h))

/-- **Completeness.** A well-formed, feasible instance has a passing certificate of at most `9 N²`
bits, where `N` is the length of the canonical encoding of the instance: the list of the entries of
its triples, each with its position under a map that puts every triple in cyclic order. -/
private theorem check_complete {i : CyclicOrderingInstance} (hw : WellFormed i)
    (hf : CyclicOrderingFeasible i) :
    ∃ C, Check i C ∧ (bitEncode C).length ≤ 9 * (bitEncode i).length ^ 2 := by
  obtain ⟨n, T⟩ := i
  obtain ⟨f, -, hf⟩ := hf
  -- `g` extends `f` to all natural numbers.
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ, ∀ v : Fin n, g v = f v :=
    ⟨_, Fin.val_injective.extend_apply (fun v => (f v : ℕ)) 0⟩
  let E := T.flatMap fun t => [t.1, t.2.1, t.2.2]
  refine ⟨E.map fun v => (v, g v), ⟨hw, fun t ht => ?_⟩, ?_⟩
  · obtain ⟨ha, hb, hc, -⟩ := hw t ht
    have hE : ∀ v ∈ [t.1, t.2.1, t.2.2], v ∈ E := fun v hv => List.mem_flatMap.mpr ⟨t, ht, hv⟩
    rw [pos_map g (hE _ (by simp)), pos_map g (hE _ (by simp)), pos_map g (hE _ (by simp)),
      hg ⟨_, ha⟩, hg ⟨_, hb⟩, hg ⟨_, hc⟩]
    exact hf ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, hc⟩ ht
  · have hE : ∀ v ∈ E, v < n := by
      intro v hv
      obtain ⟨t, ht, hv⟩ := List.mem_flatMap.mp hv
      have := hw t ht
      grind
    have hl : E.length = 3 * T.length := by simp [E, List.length_flatMap, mul_comm]
    have hT := PolyRaw.length_le_encode_list T
    refine (PolyRaw.length_encode_list_le _ (3 * (bitEncode n).length + 1) fun p hp => ?_).trans ?_
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      have h₁ := PolyRaw.length_encode_nat_mono (hE v hv).le
      have h₂ : (bitEncode (g v)).length ≤ (bitEncode n).length :=
        PolyRaw.length_encode_nat_mono ((hg ⟨v, hE v hv⟩).trans_le (f _).isLt.le)
      simp only [PolyRaw.length_encode_prod]
      omega
    · rw [List.length_map, hl, PolyRaw.length_encode_prod]
      nlinarith

open Classical in
/-- The check is raw polynomial-time. -/
private theorem polyCheck : PolyRaw fun z : CyclicOrderingInstance × List (ℕ × ℕ) =>
    decide (Check z.1 z.2) := by
  unfold Check WellFormed Cyclic pos
  simp only [Bool.decide_and, Bool.decide_or, List.decide_forall_mem, ne_eq, decide_not]
  fun_prop

/-- **CYCLIC ORDERING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem cyclicOrdering_mem_NP :
    cyclicOrderingDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CyclicOrderingFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat hc)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat hd)))
    (polyCanonical_list hc) (polyDecodable_list hd) (fun x => ?_) polyCheck
    (fun _ _ h => check_sound (of_decide_eq_true h)) (9 * Polynomial.X ^ 2) fun i h => ?_
  · cases hx : bitDecode (α := CyclicOrderingInstance) x <;> simp [cyclicOrderingDec, hx]
  · obtain ⟨C, hC, hl⟩ := check_complete h.1 h.2
    exact ⟨C, decide_eq_true hC, by simpa using hl⟩

end MetaMathlibExt.Complexity.NPComplete.CyclicOrdering
