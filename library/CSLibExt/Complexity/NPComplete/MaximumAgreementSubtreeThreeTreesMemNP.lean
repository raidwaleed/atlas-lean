/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTreesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MAXIMUM AGREEMENT SUBTREE for three trees belongs to NP

The certificate lists the selected leaves `Y`, in any order; repeated entries count once, and
entries that are not leaves are ignored. In a well-formed instance even the first tree has at least
`n` clusters, since it has a different singleton for every leaf. The verifier checks this bound and
only enumerates numbers below the length of the first cluster list, so it never iterates up to a
potentially huge binary `n`.

To check inclusion of two restricted families, scan the clusters of the first tree. Each must
miss `Y` or match a cluster of the second tree on every leaf of `Y`. This ignores repetitions at
both levels, even when restriction makes previously distinct clusters coincide.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees

open BitstringEncoding
open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### The verifier -/

-- Whether intersecting the clusters in `T` with the leaf list `X` gives a hierarchy on `X`.
private def hierarchy (X : List ℕ) (T : List (List ℕ)) : Bool :=
  decide ((∃ c ∈ T, ∀ x ∈ X, x ∈ c) ∧ (∀ c ∈ T, ∃ x ∈ X, x ∈ c) ∧
    (∀ x ∈ X, ∃ c ∈ T, ∀ y ∈ X, y ∈ c ↔ y = x) ∧
    ∀ c ∈ T, ∀ d ∈ T, (∀ x ∈ X, x ∈ c → x ∈ d) ∨ (∀ x ∈ X, x ∈ d → x ∈ c) ∨
      ∀ x ∈ X, x ∈ c → x ∉ d)

-- Whether every cluster in `U` misses the leaf list `Y` or contains the same leaves of `Y` as some
-- cluster in `V`.
private def covered (Y : List ℕ) (U V : List (List ℕ)) : Bool :=
  decide (∀ c ∈ U, (∀ x ∈ Y, x ∉ c) ∨ ∃ d ∈ V, ∀ x ∈ Y, x ∈ d ↔ x ∈ c)

-- The verifier on an instance `i` and a certificate `M`. If its first condition holds, then `X`
-- lists all leaves of `i`, and `Y` lists the leaves in `M`.
private def check (i : MaximumAgreementSubtreeThreeTreesInstance) (M : List ℕ) : Bool :=
  let X := (List.range i.2.1.length).take i.1
  let Y := X.filter fun x => decide (x ∈ M)
  decide (i.1 ≤ i.2.1.length ∧
    ((∀ T ∈ [i.2.1, i.2.2.1, i.2.2.2.1], ∀ c ∈ T, ∀ x ∈ c, x < i.1) ∧
      hierarchy X i.2.1 ∧ hierarchy X i.2.2.1 ∧ hierarchy X i.2.2.2.1) ∧
    i.2.2.2.2 ≤ Y.length ∧
    (covered Y i.2.1 i.2.2.1 ∧ covered Y i.2.2.1 i.2.1) ∧
    covered Y i.2.2.1 i.2.2.2.1 ∧ covered Y i.2.2.2.1 i.2.2.1)

/-! ### Its specification -/

private abbrev leaves (n : ℕ) (l : List ℕ) : Finset (Fin n) := {x | x.val ∈ l}

private theorem hierarchy_iff {n : ℕ} {T : List (List ℕ)} :
    hierarchy (List.range n) T = true ↔ IsHierarchy Finset.univ (clusters n T) := by
  simp only [IsHierarchy, clusters, List.mem_toFinset, List.mem_map, and_imp,
    forall_exists_index, forall_apply_eq_imp_iff₂]
  simp [hierarchy, Finset.ext_iff, Finset.subset_iff, Finset.disjoint_left, Finset.Nonempty,
    Fin.forall_iff, Fin.exists_iff]

private theorem covered_iff {n : ℕ} {M : List ℕ} {U V : List (List ℕ)} :
    covered ((List.range n).filter fun x => decide (x ∈ M)) U V = true ↔
      restrict (clusters n U) (leaves n M) ⊆ restrict (clusters n V) (leaves n M) := by
  simp only [Finset.subset_iff, restrict, clusters, Finset.mem_filter, Finset.mem_image,
    List.mem_toFinset, List.mem_map, and_imp, forall_exists_index, forall_apply_eq_imp_iff₂,
    imp_and, imp_self, implies_true, and_true, ← Finset.not_disjoint_iff_nonempty_inter,
    ← or_iff_not_imp_left]
  simp [covered, Finset.ext_iff, Finset.disjoint_right, Fin.forall_iff]

private theorem card_leaves (n : ℕ) (M : List ℕ) :
    ((List.range n).filter fun x => decide (x ∈ M)).length = (leaves n M).card := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.length_map]
  rfl

-- The first tree of a well-formed instance has a different singleton cluster for every leaf.
private theorem leaf_bound {i : MaximumAgreementSubtreeThreeTreesInstance} (h : WellFormed i) :
    i.1 ≤ i.2.1.length := by
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := clusters i.1 i.2.1) singleton
    (fun a _ => h.2.1.2.2.1 a (Finset.mem_univ a)) Finset.singleton_injective.injOn
  simpa using this.trans (List.toFinset_card_le _)

private theorem check_iff {i : MaximumAgreementSubtreeThreeTreesInstance} {M : List ℕ} :
    check i M = true ↔ WellFormed i ∧ i.2.2.2.2 ≤ (leaves i.1 M).card ∧
      restrict (clusters i.1 i.2.1) (leaves i.1 M) =
        restrict (clusters i.1 i.2.2.1) (leaves i.1 M) ∧
      restrict (clusters i.1 i.2.2.1) (leaves i.1 M) =
        restrict (clusters i.1 i.2.2.2.1) (leaves i.1 M) := by
  by_cases h : i.1 ≤ i.2.1.length
  · simp only [check, decide_eq_true_eq, h, true_and, List.take_range, min_eq_left h,
      hierarchy_iff, covered_iff, card_leaves, WellFormed, Finset.Subset.antisymm_iff]
  · exact iff_of_false (fun ha => h (of_decide_eq_true ha).1) fun ha => h (leaf_bound ha.1)

/-! ### Polynomial time and membership -/

private theorem polyRaw_check : PolyRaw
    fun z : MaximumAgreementSubtreeThreeTreesInstance × List ℕ => check z.1 z.2 := by
  simp only [check, hierarchy, covered, ← not_lt, ← decide_eq_decide (p := _ ∈ _),
    List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or, decide_not,
    Bool.decide_eq_true]
  simp only [Decidable.imp_iff_not_or, Bool.decide_or, decide_not]
  fun_prop

/-- **MAXIMUM AGREEMENT SUBTREE for three trees belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumAgreementSubtreeThreeTrees_mem_NP :
    maximumAgreementSubtreeThreeTreesDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := MaximumAgreementSubtreeThreeTreesInstance) (β := List ℕ)
    ?_ ?_ ?_ ?_ (P := fun i => WellFormed i ∧ MaximumAgreementSubtreeThreeTreesFeasible i)
    (fun x => ?_) polyRaw_check (fun i M h => ?_)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  iterate 2
    · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
    · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := MaximumAgreementSubtreeThreeTreesInstance) x <;>
      simp [maximumAgreementSubtreeThreeTreesDec, h]
  · obtain ⟨hw, hY⟩ := check_iff.mp h
    exact ⟨hw, _, hY⟩
  · rintro i ⟨hw, Y, hY⟩
    have hn : i.1 ≤ (bitEncode i).length := by
      have h₁ := leaf_bound hw
      have h₂ := length_le_length_bitEncode i.2.1
      rw [length_bitEncode_prod i, length_bitEncode_prod i.2]
      omega
    refine ⟨Y.toList.map Fin.val, check_iff.mpr ⟨hw, ?_⟩,
      (length_bitEncode_list_le (m := (bitEncode i).length) ?_).trans ?_⟩
    · rwa [show leaves i.1 (Y.toList.map Fin.val) = Y by ext; simp [Fin.val_inj]]
    · simp only [List.forall_mem_map, BinaryNatEncoding.length_bitEncode]
      exact fun x _ => (size_le_self _).trans (x.isLt.le.trans hn)
    · simpa using Nat.mul_le_mul_right (2 * (bitEncode i).length + 1)
        ((card_finset_fin_le Y).trans hn)

end MetaMathlibExt.Complexity.NPComplete.MaximumAgreementSubtreeThreeTrees
