/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GateMatrixLayoutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fin.Tuple.Sort

/-!
# GATE MATRIX LAYOUT belongs to NP

In original gate order the certificate gives each gate a rank. A feasible permutation supplies
its positions as ranks. Conversely, ranks need not be distinct: sorting the gates breaks ties, and
every net spanning a gate in sorted order also spans its rank. Thus the verifier need only compare
ranks, not check bijectivity.

The verifier checks that the instance is well formed and that the certificate has one rank for
each gate. For each rank `p` it counts the rows with a one at a gate of rank at most `p` and a one
at a gate of rank at least `p`, and requires that there are at most `k` of them.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GateMatrixLayout

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- Whether `row` has a one at a gate of rank at most `p` and a one at a gate of rank at least
`p`, where `c` lists the ranks of the gates. -/
private def spans (c : List ℕ) (p : ℕ) (row : List Bool) : Bool :=
  (c.zipIdx.any fun g => row.getD g.2 false && !decide (p < g.1)) &&
    c.zipIdx.any fun g => row.getD g.2 false && !decide (g.1 < p)

/-- The check of a list `c` of gate ranks against the instance `i`. -/
private def check (i : GateMatrixLayoutInstance) (c : List ℕ) : Bool :=
  decide (c.length = cols i) && i.1.all (fun row => decide (row.length = cols i)) &&
    decide (0 < i.2) && c.all fun p => !decide (i.2 < (i.1.filter (spans c p)).length)

private theorem polyCheck :
    PolyRaw fun z : GateMatrixLayoutInstance × List ℕ => check z.1 z.2 := by
  unfold check spans cols
  fun_prop

private theorem any_ofFn {m : ℕ} {f : Fin m → ℕ} {q : ℕ × ℕ → Bool} :
    (List.ofFn f).zipIdx.any q = true ↔ ∃ a : Fin m, q (f a, a) = true := by
  simp only [List.any_eq_true, Prod.exists, List.mem_zipIdx_iff_getElem?, List.getElem?_ofFn,
    Option.dite_none_right_eq_some, Option.some.injEq]
  exact ⟨fun ⟨_, j, ⟨hj, h⟩, hq⟩ => ⟨⟨j, hj⟩, h ▸ hq⟩, fun ⟨a, h⟩ => ⟨_, a, ⟨a.isLt, rfl⟩, h⟩⟩

/-- The check passes on the ranks `f` exactly when the instance is well formed and, for each gate
`a`, at most `k` rows have a one at a gate of rank at most `f a` and a one at a gate of rank at
least `f a`. -/
private theorem check_ofFn {i : GateMatrixLayoutInstance} {f : Fin (cols i) → ℕ} :
    check i (List.ofFn f) = true ↔ WellFormed i ∧ ∀ a, (Finset.univ.filter fun r : Fin (rows i) =>
      (∃ b : Fin (cols i), entry i r b = true ∧ f b ≤ f a) ∧
        ∃ b : Fin (cols i), entry i r b = true ∧ f a ≤ f b).card ≤ i.2 := by
  have hcount (p : ℕ) : (i.1.filter (spans (List.ofFn f) p)).length =
      (Finset.univ.filter fun r : Fin (rows i) =>
        (∃ b : Fin (cols i), entry i r b = true ∧ f b ≤ p) ∧
          ∃ b : Fin (cols i), entry i r b = true ∧ p ≤ f b).card := by
    rw [← List.countP_eq_length_filter]
    conv_lhs => rw [← List.ofFn_getElem (xs := i.1)]
    rw [List.countP_ofFn]
    exact congrArg _ (Finset.filter_congr fun r _ => by
      simp only [spans, Bool.and_eq_true, any_ofFn]
      simp [entry])
  simp [check, WellFormed, hcount, Nat.succ_le_iff]

/-- **GATE MATRIX LAYOUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem gateMatrixLayout_mem_NP :
    gateMatrixLayoutDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ GateMatrixLayoutFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_bool))
      polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      polyDecodable_nat)
    hc hd (fun x => ?_) polyCheck (fun i c h => ?_)
    (Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hw, σ, hσ⟩ => ?_
  · cases hx : bitDecode (α := GateMatrixLayoutInstance) x <;> simp [gateMatrixLayoutDec, hx]
  · -- Sorting converts any passing system of ranks into a gate permutation.
    have hl : c.length = cols i := by
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1
    obtain ⟨f, rfl⟩ : ∃ f : Fin (cols i) → ℕ, List.ofFn f = c := hl ▸ ⟨_, List.ofFn_getElem⟩
    obtain ⟨hw, hf⟩ := check_ofFn.mp h
    refine ⟨hw, (Tuple.sort f).symm, fun p => (Finset.card_le_card fun r hr => ?_).trans
      (hf (Tuple.sort f p))⟩
    obtain ⟨a, b, ha, hb, hap, hpb⟩ := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨a, ha, by simpa using Tuple.monotone_sort f hap⟩,
      b, hb, by simpa using Tuple.monotone_sort f hpb⟩
  · refine ⟨List.ofFn fun a => (σ a).val, check_ofFn.mpr ⟨hw, fun a =>
      (Finset.card_le_card fun r hr => ?_).trans (hσ (σ a))⟩, ?_⟩
    · obtain ⟨⟨b, hb, hba⟩, d, hd, had⟩ := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, d, hb, hd, hba, had⟩
    · have hcols : cols i ≤ (bitEncode i).length := by
        obtain ⟨_ | ⟨row, M⟩, k⟩ := i
        · simp [cols]
        · have := PolyRaw.length_le_encode_list row
          simp only [cols, List.headD_cons, PolyRaw.encode_pair, PolyRaw.encode_cons,
            List.length_append, length_delimit]
          omega
      simpa using bounded_nat_list_encode_length_le (List.ofFn fun a => (σ a).val)
        (bitEncode i).length (by simpa using hcols) fun n hn => by
          obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hn
          exact (σ a).isLt.trans_le hcols

end MetaMathlibExt.Complexity.NPComplete.GateMatrixLayout
