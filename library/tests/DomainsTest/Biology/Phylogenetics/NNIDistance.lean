/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.NNIDistance
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to NNI distance
-/

namespace DomainsTest.Biology.Phylogenetics.NNIDistance

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.NNIDistance
open MetaMathlibExt.Complexity.NPComplete.NNIDistance.Internal

example : NPHard nniDistanceDec :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_nniDistance

-- The same function handles the empty conjunction, an empty clause and a failed decode.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    nniDistanceDec (f (encodeCNF [])) = true ∧
    nniDistanceDec (f (encodeCNF [[]])) = false ∧ nniDistanceDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_nniDistance
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

-- A single undirected edge has two distinct arc leaves. Only one of its ends can save a sweep.
example : NNIDistanceFeasible (graphInstance 2 [(0, 1), (1, 0)] 1) ∧
    ¬ NNIDistanceFeasible (graphInstance 2 [(0, 1), (1, 0)] 2) := by
  have g : Input 2 [(0, 1), (1, 0)] := by
    refine ⟨by simp, by simp, ?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
  have h1 := (graphInstance_correct (k := 1) g (by decide)).mpr
    ⟨{0}, by simp, by simp, by simp⟩
  refine ⟨h1.2, fun h2 => ?_⟩
  obtain ⟨I, hi, hc, hind⟩ := (graphInstance_correct (k := 2) g le_rfl).mp ⟨h1.1, h2⟩
  have hs : I ⊆ Finset.range 2 := fun u hu => Finset.mem_range.mpr (hi u hu)
  have he := Finset.eq_of_subset_of_card_le hs (by simpa using hc)
  exact hind (0, 1) (by simp) ⟨he ▸ by simp, he ▸ by simp⟩

end DomainsTest.Biology.Phylogenetics.NNIDistance
