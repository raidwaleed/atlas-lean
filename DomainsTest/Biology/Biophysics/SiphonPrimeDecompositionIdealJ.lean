/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.SiphonPrimeDecompositionIdealJ

/-!
# Tests for `isMinimalSiphon_iff_idealJ`

Positive test verifies that for the reversible two-species reaction network $X_0 \rightleftarrows
X_1$, the minimal siphon $\{0, 1\}$ is characterized as a minimal variable set of
$J_G + \langle X_0 X_1 \rangle$. The negative boundary test drops only weak reversibility on the
irreversible network $X_0 \to X_1$, where every species still occurs and $\{0\}$ is a minimal
siphon, yet every prime over $J_G + \langle X_0 X_1 \rangle = \langle X_1 - X_0, X_0 X_1 \rangle$
contains both $X_0$ and $X_1$.
-/

set_option autoImplicit false

namespace WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted.Test

open MathlibExt.Biology.Dynamics.ComplexBalanced MvPolynomial

/-- Reversible two-species reaction network $X_0 \rightleftarrows X_1$. -/
private def reversibleNet : ReactionNetwork (Fin 2) Bool where
  src b i := if b then (if i = 1 then 1 else 0) else (if i = 0 then 1 else 0)
  prod b i := if b then (if i = 0 then 1 else 0) else (if i = 1 then 1 else 0)

/-- Positive nonzero test: for the reversible network $X_0 \rightleftarrows X_1$, $\{0, 1\}$ is a
minimal siphon and hence `IsMinimalVarSet (idealJ reversibleNet) Finset.univ`. -/
example : IsMinimalVarSet (idealJ reversibleNet) (Finset.univ : Finset (Fin 2)) := by
  have hocc : AllSpeciesOccur reversibleNet := by
    intro s
    fin_cases s
    · exact ⟨false, Or.inl (by decide)⟩
    · exact ⟨false, Or.inr (by decide)⟩
  have hwr : reversibleNet.IsWeaklyReversible := by
    intro b
    cases b with
    | false => exact Relation.ReflTransGen.single ⟨true, rfl, rfl⟩
    | true => exact Relation.ReflTransGen.single ⟨false, rfl, rfl⟩
  have hmin : IsMinimalSiphon reversibleNet (Finset.univ : Finset (Fin 2)) := by
    refine ⟨⟨⟨0, Finset.mem_univ 0⟩, fun _ _ r _ => ?_⟩, fun Z' hZ' _ => ?_⟩
    · cases r with
      | false => exact ⟨0, Finset.mem_univ 0, by decide⟩
      | true => exact ⟨1, Finset.mem_univ 1, by decide⟩
    · obtain ⟨⟨z, hz⟩, hcl⟩ := hZ'
      ext i
      simp only [Finset.mem_univ, iff_true]
      fin_cases z <;> fin_cases i
      · exact hz
      · obtain ⟨a, ha, hpos⟩ := hcl 0 hz true (by decide)
        fin_cases a
        · simp [reversibleNet] at hpos
        · exact ha
      · obtain ⟨a, ha, hpos⟩ := hcl 1 hz false (by decide)
        fin_cases a
        · exact ha
        · simp [reversibleNet] at hpos
      · exact hz
  exact (isMinimalSiphon_iff_idealJ reversibleNet hocc hwr Finset.univ).mp hmin

/-- Irreversible two-species reaction network $X_0 \to X_1$. -/
private def irreversibleNet : ReactionNetwork (Fin 2) Unit where
  src _ i := if i = 0 then 1 else 0
  prod _ i := if i = 1 then 1 else 0

/-- Negative boundary test dropping only `IsWeaklyReversible`: in $X_0 \to X_1$, both species
occur (`AllSpeciesOccur`), $\{0\}$ is a minimal siphon, yet `IsMinimalVarSet (idealJ _) {0}` fails
because $X_1 - X_0 \in J_G$ forces every prime containing $X_0$ to also contain $X_1$. -/
example :
    AllSpeciesOccur irreversibleNet ∧
    ¬ irreversibleNet.IsWeaklyReversible ∧
    IsMinimalSiphon irreversibleNet {0} ∧
    ¬ IsMinimalVarSet (idealJ irreversibleNet) {0} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    fin_cases s
    · exact ⟨(), Or.inl (by decide)⟩
    · exact ⟨(), Or.inr (by decide)⟩
  · intro hwr
    rcases Relation.ReflTransGen.cases_tail (hwr ()) with heq | ⟨_, _, _, _, hprod⟩
    · have h0 := congrFun heq 0
      simp [irreversibleNet] at h0
    · have h0 := congrFun hprod 0
      simp [irreversibleNet] at h0
  · refine ⟨⟨⟨0, by simp⟩, fun z hz _ hprod => ?_⟩, fun Z' hZ' hsub => ?_⟩
    · simp only [Finset.mem_singleton] at hz
      subst hz
      simp [irreversibleNet] at hprod
    · obtain ⟨⟨z, hz⟩, _⟩ := hZ'
      have hz0 : z = 0 := Finset.mem_singleton.mp (hsub hz)
      subst hz0
      exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hz)
  · rintro ⟨⟨P, hP, hvar⟩, _⟩
    have hle : idealJ irreversibleNet ⊔ prodIdeal ≤ P := hP.le
    have hJ : idealJ irreversibleNet ≤ P := le_sup_left.trans hle
    have hdiff : mono (irreversibleNet.prod ()) - mono (irreversibleNet.src ()) ∈ P :=
      hJ (Ideal.subset_span ⟨(), rfl⟩)
    have hmono_src : mono (irreversibleNet.src ()) = X 0 := by
      simp [mono, irreversibleNet]
    have hmono_prod : mono (irreversibleNet.prod ()) = X 1 := by
      simp [mono, irreversibleNet]
    rw [hmono_prod, hmono_src] at hdiff
    have hX0 : X (0 : Fin 2) ∈ P := by
      have h0 : (0 : Fin 2) ∈ varSet P := by rw [hvar]; simp
      simpa [varSet] using h0
    have hX1 : X (1 : Fin 2) ∈ P := by
      have hadd := P.add_mem hdiff hX0
      simpa using hadd
    have h1mem : (1 : Fin 2) ∈ varSet P := by simp [varSet, hX1]
    rw [hvar] at h1mem
    simp at h1mem

end WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted.Test
