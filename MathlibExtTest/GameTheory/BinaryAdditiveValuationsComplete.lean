/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum.Basic
import MathlibExt.GameTheory.BinaryAdditiveValuationsComplete

open MathlibExt.GameTheory.FairDivision.Indivisible

namespace MathlibExtTest.GameTheory.BinaryAdditiveValuationsComplete

/-- Concrete binary valuation profile on 2 agents and 3 goods:
agent `0` desires goods `0` and `2`, while agent `1` desires goods `1` and `2`. -/
private def vBin : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 1
  | 0, 1 => 0
  | 0, 2 => 1
  | 1, 0 => 0
  | 1, 1 => 1
  | 1, 2 => 1

private lemma isBinary_vBin : IsBinary vBin := by
  intro i g
  fin_cases i <;> fin_cases g <;> simp [vBin]

open Classical in
/-- Positive test: `binaryAdditiveValuations_iff` yields exact nonzero bundle and allocation
values together with the unique bipartite incidence graph for `vBin`. -/
theorem test_binaryAdditiveValuations_positive :
    bundleValue vBin 0 Finset.univ = 2 ∧
    value vBin (fun g : Fin 3 => if g = 0 then (0 : Fin 2) else 1) 0 = 1 ∧
    value vBin (fun g : Fin 3 => if g = 0 then (0 : Fin 2) else 1) 1 = 2 ∧
    ∃! G : SimpleGraph (Fin 2 ⊕ Fin 3),
      G ≤ completeBipartiteGraph (Fin 2) (Fin 3) ∧
      ∀ (i : Fin 2) (g : Fin 3),
        (G.Adj (Sum.inl i) (Sum.inr g) ↔ g ∈ desiredGoods vBin i) ∧
        vBin i g = if G.Adj (Sum.inl i) (Sum.inr g) then 1 else 0 := by
  obtain ⟨_, hbundle, hval, huniq⟩ := (binaryAdditiveValuations_iff vBin).mp isBinary_vBin
  have h0 : bundleValue vBin 0 Finset.univ = 2 := by
    rw [hbundle 0 Finset.univ]
    have hEq : Finset.univ ∩ desiredGoods vBin 0 = ({0, 2} : Finset (Fin 3)) := by
      ext g
      simp only [Finset.mem_inter, Finset.mem_univ, true_and, desiredGoods, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases g <;> simp [vBin]
    rw [hEq]
    norm_num
  let A : Fin 3 → Fin 2 := fun g => if g = 0 then 0 else 1
  have hA0 : value vBin A 0 = 1 := by
    rw [hval A 0]
    have hEq : bundle A 0 ∩ desiredGoods vBin 0 = ({0} : Finset (Fin 3)) := by
      ext g
      simp only [Finset.mem_inter, bundle, desiredGoods, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      fin_cases g <;> simp [A, vBin]
    rw [hEq]
    norm_num
  have hA1 : value vBin A 1 = 2 := by
    rw [hval A 1]
    have hEq : bundle A 1 ∩ desiredGoods vBin 1 = ({1, 2} : Finset (Fin 3)) := by
      ext g
      simp only [Finset.mem_inter, bundle, desiredGoods, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      fin_cases g <;> simp [A, vBin]
    rw [hEq]
    norm_num
  exact ⟨h0, hA0, hA1, huniq⟩

/-- Concrete non-binary valuation taking value `2` on the single good. -/
private def vNonBin : Fin 1 → Fin 1 → ℝ := fun _ _ => 2

/-- Negative boundary test: a non-binary additive valuation (`v = 2`) fails both `IsBinary`
and the bundle-value / bipartite incidence characterization of `binaryAdditiveValuations_iff`. -/
theorem test_binaryAdditiveValuations_negative_nonbinary :
    ¬ IsBinary vNonBin ∧
    bundleValue vNonBin 0 Finset.univ ≠
      ((Finset.univ ∩ desiredGoods vNonBin 0).card : ℝ) := by
  have hnotbin : ¬ IsBinary vNonBin := by
    intro h
    rcases h 0 0 with h0 | h1
    · norm_num [vNonBin] at h0
    · norm_num [vNonBin] at h1
  refine ⟨hnotbin, ?_⟩
  have hdes : desiredGoods vNonBin 0 = ∅ := by
    ext g
    simp [desiredGoods, vNonBin]
  rw [hdes]
  simp [bundleValue, vNonBin]

end MathlibExtTest.GameTheory.BinaryAdditiveValuationsComplete
