/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreePartitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# 3-PARTITION belongs to NP

A certificate for an instance `(a, B)` with `N` numbers is a list `g` that gives each number the
index of its triple. The check asks that `3` divides `N`, that `g` has `N` entries, each below
`N / 3`, and that for every `t < N / 3` exactly three numbers have index `t` and that they sum to
`B`.

* `exists_check_iff`: some certificate passes the check of an instance exactly when the instance is
  well formed and feasible.
* `length_le_of_check`: the encoding of a certificate that passes the check of an instance has at
  most `n (2 n + 1)` bits, where `n` is the length of the encoding of the instance.
* `threePartition_mem_NP`: 3-PARTITION belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` applied to this check.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreePartition

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The check of a certificate `g` against an instance `(a, B)` with `N` numbers: `3` divides `N`,
`g` has `N` entries, each below `N / 3`, and for every `t < N / 3` exactly three positions of `g`
hold `t` and the numbers of `a` at these positions sum to `B`. -/
private def check (i : ThreePartitionInstance) (g : List ℕ) : Bool :=
  decide (i.1.length % 3 = 0) && decide (g.length = i.1.length) &&
    ((List.range i.1.length).all fun j => decide (g.getD j 0 < i.1.length / 3)) &&
    (List.range i.1.length).all fun t => !decide (t < i.1.length / 3) ||
      decide (((List.range i.1.length).filter fun j => decide (g.getD j 0 = t)).length = 3) &&
        decide (((List.range i.1.length).map fun j =>
          if g.getD j 0 = t then i.1.getD j 0 else 0).sum = i.2)

attribute [local fun_prop] BinaryNatGcd.mod2 PolyRaw.listSum in
private theorem polyCheck : PolyRaw fun z : ThreePartitionInstance × List ℕ => check z.1 z.2 := by
  unfold check
  fun_prop

/-- **Soundness and completeness.** Some certificate passes the check of an instance exactly when
the instance is well formed and feasible. -/
private theorem exists_check_iff (i : ThreePartitionInstance) :
    (∃ g, check i g = true) ↔ WellFormed i ∧ ThreePartitionFeasible i := by
  have h (p : ℕ → Prop) : (∀ t < i.1.length, i.1.length / 3 ≤ t ∨ p t) ↔
      ∀ t < i.1.length / 3, p t :=
    ⟨fun hp t ht => (hp t (by omega)).resolve_left (by omega),
      fun hp t _ => (le_or_gt _ t).imp_right (hp t)⟩
  have hs (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := rfl
  simp [check, WellFormed, ThreePartitionFeasible, and_assoc, h, hs, beq_eq_decide]

/-- The encoding of a certificate that passes the check of an instance `i` has at most `n (2 n + 1)`
bits, where `n` is the length of the encoding of `i`. -/
private theorem length_le_of_check {i : ThreePartitionInstance} {g : List ℕ}
    (h : check i g = true) :
    (bitEncode g).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have hN := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨-, hg⟩, hlt⟩, -⟩ := h
  refine bounded_nat_list_encode_length_le g _ (hg.le.trans hN) fun l hl => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  have := hlt j (hg ▸ hj)
  rw [List.getD_eq_getElem _ _ hj] at this
  omega

/-- **3-PARTITION belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time.

Source: derived here. -/
public theorem threePartition_mem_NP :
    threePartitionDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ThreePartitionFeasible i)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat) (fun x => ?_)
    polyCheck (fun i g h => (exists_check_iff i).mp ⟨g, h⟩)
    (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases hx : bitDecode (α := ThreePartitionInstance) x <;> simp [threePartitionDec, hx]
  · obtain ⟨g, hg⟩ := (exists_check_iff i).mpr h
    exact ⟨g, hg, by simpa using length_le_of_check hg⟩

end MetaMathlibExt.Complexity.NPComplete.ThreePartition
