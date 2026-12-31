/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConsecutiveBlockMinimizationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.FinRange

/-!
# CONSECUTIVE BLOCK MINIMIZATION belongs to NP

A certificate lists the column indices in the proposed order. The verifier checks that the
instance is well formed, that the list is a permutation of the columns, and that the matrix with
its columns in this order has at most `K` block ends.

When there are no rows the binary column count can be exponentially large. In this case the
verifier accepts a well-formed instance with every list, and completeness uses the empty one.
Otherwise the column count of a well-formed instance is the length of a row, so the list of all
columns that completeness uses has an encoding of length at most quadratic in that of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := ConsecutiveBlockMinimizationInstance

private def order {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun j => (σ j).val

private theorem order_iff {n : ℕ} {L : List ℕ} :
    L.length = n ∧ L.Nodup ∧ (∀ a ∈ L, a < n) ↔ ∃ σ : Equiv.Perm (Fin n), L = order σ := by
  constructor
  · rintro ⟨rfl, hd, hb⟩
    let f : Fin L.length → Fin L.length := fun j => ⟨L.get j, hb _ (List.get_mem _ _)⟩
    have hf : Function.Injective f := fun _ _ h => hd.injective_get (congrArg Fin.val h)
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), (List.ofFn_get L).symm⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨List.length_ofFn, List.nodup_ofFn.mpr (fun _ _ h => σ.injective (Fin.ext h)), ?_⟩
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact (σ j).isLt

/-! ### The check on decoded values -/

-- The entry of row `r` in the column that `L` lists at position `j`, and `false` when there is no
-- such row, position or column.
private def entry (i : Instance) (L : List ℕ) (r j : ℕ) : Bool :=
  (L.map fun c => (i.2.1.getD r []).getD c false).getD j false

-- The pairs of a row and a position in `L` at which a block ends when the columns are read in the
-- order `L`.
private def blockEnds (i : Instance) (L : List ℕ) : List (ℕ × ℕ) :=
  (List.range i.2.1.length ×ˢ List.range L.length).filter fun p =>
    entry i L p.1 p.2 = true ∧ entry i L p.1 (p.2 + 1) = false

-- The instance is well formed and, unless there are no rows, `L` is a permutation of the columns
-- for which the matrix has at most `K` block ends.
private def Check (i : Instance) (L : List ℕ) : Prop :=
  WellFormed i ∧ (i.2.1 = [] ∨
    (L.length = i.1 ∧ L.Nodup ∧ ∀ a ∈ L, a < i.1) ∧ (blockEnds i L).length ≤ i.2.2)

private instance instDecidableCheck (i : Instance) (L : List ℕ) : Decidable (Check i L) := by
  unfold Check WellFormed
  infer_instance

-- For the list of a permutation these are the entries that the problem counts.
private theorem length_blockEnds (i : Instance) (σ : Equiv.Perm (Fin i.1)) :
    (blockEnds i (order σ)).length =
      ((Finset.range i.2.1.length ×ˢ Finset.range i.1).filter fun p =>
        permutedEntry i σ p.1 p.2 = true ∧ permutedEntry i σ p.1 (p.2 + 1) = false).card := by
  have he (r j : ℕ) : entry i (order σ) r j = permutedEntry i σ r j := by
    rw [entry, order, List.map_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn, permutedEntry]
    split <;> rfl
  simp only [blockEnds, he, show (order σ).length = i.1 from List.length_ofFn]
  exact congrArg (fun s => (s.filter fun p : ℕ × ℕ => permutedEntry i σ p.1 p.2 = true ∧
    permutedEntry i σ p.1 (p.2 + 1) = false).card) (Multiset.coe_product _ _).symm

private theorem sound {i : Instance} {L : List ℕ} (h : Check i L) :
    WellFormed i ∧ ConsecutiveBlockMinimizationFeasible i := by
  obtain ⟨hw, h | ⟨hL, hK⟩⟩ := h
  · exact ⟨hw, Equiv.refl _, by simp [h]⟩
  · obtain ⟨σ, rfl⟩ := order_iff.mp hL
    exact ⟨hw, σ, length_blockEnds i σ ▸ hK⟩

-- The certificate is empty without rows. Otherwise it lists the columns in the order of a feasible
-- permutation, and their number is the length of a row since the instance is well formed.
private theorem complete {i : Instance} (hw : WellFormed i)
    (hf : ConsecutiveBlockMinimizationFeasible i) :
    ∃ L, Check i L ∧
      (bitEncode L).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  by_cases h : i.2.1 = []
  · exact ⟨[], ⟨hw, .inl h⟩, Nat.zero_le _⟩
  obtain ⟨σ, hσ⟩ := hf
  have ho := order_iff.mpr ⟨σ, rfl⟩
  refine ⟨order σ, ⟨hw, .inr ⟨ho, (length_blockEnds i σ).trans_le hσ⟩⟩, ?_⟩
  obtain ⟨row, hr⟩ := List.exists_mem_of_ne_nil _ h
  have hn : i.1 ≤ (bitEncode i).length := by
    rw [← hw.1 row hr]
    exact (PolyRaw.length_le_encode_list row).trans ((PolyRaw.length_encode_mem_le hr).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)))
  exact bounded_nat_list_encode_length_le _ _ (ho.1.trans_le hn) fun a ha =>
    (ho.2.2 a ha).trans_le hn

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : Instance × List ℕ => decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, blockEnds, entry, SProd.sprod, List.product, ← List.dedup_eq_self,
    Bool.decide_and, Bool.decide_or, List.decide_forall_mem]
  fun_prop

/-- **CONSECUTIVE BLOCK MINIMIZATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem consecutiveBlockMinimization_mem_NP :
    consecutiveBlockMinimizationDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := Instance) (β := List ℕ)
    (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_bool)) cn))
    (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)) dn))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ ConsecutiveBlockMinimizationFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := Instance) x <;> simp [consecutiveBlockMinimizationDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveBlockMinimization
