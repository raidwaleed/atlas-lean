/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Dual.EvaluationMaps
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Broken circuit facets of indexed coordinate forms

The ground set consists of coordinate positions, not distinct forms. A permutation `w`
assigns a rank to every position: the earlier of `i` and `j` has the smaller rank.
-/

@[expose] public section

namespace IndexedNBC

open Module Set Submodule

variable {n : ℕ} (L : Submodule ℂ (Fin n → ℂ))

/-- The restriction of the coordinate at position `i` to the complex subspace `L`. -/
noncomputable def coord (i : Fin n) : Dual ℂ L := (LinearMap.proj i).comp L.subtype

/-- The matroid on all `n` positions whose independent sets index linearly independent
restrictions of the coordinate forms to `L`. Repeated forms retain their separate indices. -/
noncomputable def coordinateMatroid : Matroid (Fin n) := by
  classical
  apply IndepMatroid.matroid
  refine IndepMatroid.ofFinite finite_univ (LinearIndepOn ℂ (coord L))
    (linearIndepOn_empty ..) (fun _ _ h hsub => h.mono hsub) ?_ (fun _ _ => subset_univ _)
  intro I J hI hJ hlt
  have dim (S : Set (Fin n)) (hs : LinearIndepOn ℂ (coord L) S) :
      finrank ℂ (span ℂ (coord L '' S)) = S.ncard :=
    (finrank_span_set_eq_ncard hs.id_image).trans hs.injOn.ncard_image
  by_contra! h
  have le : span ℂ (coord L '' J) ≤ span ℂ (coord L '' I) := by
    apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    by_contra hj'
    obtain ⟨hext, hnot⟩ := hI.notMem_span_iff.mp hj'
    exact h j hj hnot hext
  exact hlt.not_ge ((dim J hJ).symm.trans_le ((Submodule.finrank_mono le).trans_eq (dim I hI)))

variable (w : Equiv.Perm (Fin n))

/-- The broken circuit complex for the order of increasing `w`-rank. A face cannot
contain any circuit of the coordinate matroid with its least position removed. -/
def faces : Set (Set (Fin n)) :=
  {F | ∀ C, (coordinateMatroid L).IsCircuit C → ∀ i ∈ C,
    (∀ j ∈ C, w i ≤ w j) → ¬ C \ {i} ⊆ F}

private theorem facet_isBase {F : Set (Fin n)} (hF : Maximal (· ∈ faces L w) F) :
    (coordinateMatroid L).IsBase F := by
  let M := coordinateMatroid L
  have hground : F ⊆ M.E := subset_univ _
  have hI : M.Indep F := by
    apply (Matroid.indep_iff_forall_subset_not_isCircuit hground).mpr
    intro C hCF hC
    obtain ⟨i, hi, hmin⟩ := C.exists_min_image w C.toFinite hC.nonempty
    exact hF.prop C hC i hi hmin (sdiff_subset.trans hCF)
  apply hI.isBase_of_ground_subset_closure
  by_contra h
  -- A new broken circuit through e would have its deleted minimum already in the closure.
  obtain ⟨e, ⟨_, heout⟩, hmin⟩ := (M.E \ M.closure F).exists_min_image w
    (toFinite _) (not_subset.mp h)
  apply heout
  apply M.subset_closure F hground
  apply hF.mem_of_prop_insert
  intro C hC i hi hleast hsub
  obtain hold | ⟨heC, hrest⟩ := subset_insert_iff.mp hsub
  · exact hF.prop C hC i hi hleast hold
  apply heout
  refine Matroid.closure_subset_closure_of_subset_closure ?_
    (hC.mem_closure_sdiff_singleton_of_mem heC.1)
  rintro j ⟨hj, hje⟩
  by_cases hji : j = i
  · subst j
    by_contra hiout
    exact heC.2 (w.injective (le_antisymm (hmin i ⟨hC.subset_ground hi, hiout⟩)
      (hleast e heC.1)))
  · exact M.subset_closure F hground (hrest ⟨⟨hj, hji⟩, hje⟩)

/-- **Broken circuit facets for indexed nonzero forms.** For a complex subspace `L` of
`ℂⁿ` with every restricted coordinate nonzero, let `w` give the rank of each index in
an arbitrary total order. Equal or proportional forms are allowed. The sets containing
no circuit with its least index removed form a downward-closed family with a facet.
Every inclusion-maximal face `F` has cardinality `dim L` and, enumerated in increasing
`w`-order, its coordinate forms give a basis of the complex dual. If `n = 0` the only
facet is empty and the basis is indexed by `Fin 0`.

Derived here. The following references provide context for the conventions only.

Source: [N. Proudfoot and D. Speyer, *A Broken Circuit Ring* (§§1–2, pp. 1–3, and §3, Lemma 2 and
its proof including Theorem 3, pp. 3–4)][proudfootSpeyer2006brokenCircuit] (not read; unverified).

Source: [W. Bruns and A. Conca, *Gröbner Bases and Determinantal Ideals* (§6, Lemma 6.1
and its proof, p. 40)][brunsConca2003determinantal] (not read; unverified). -/
theorem facet_basis (hne : ∀ i, coord L i ≠ 0) :
    IsLowerSet (faces L w) ∧ (∃ F, Maximal (· ∈ faces L w) F) ∧
    (∀ F, Maximal (· ∈ faces L w) F → F.ncard = finrank ℂ L ∧
      ∃ (e : Fin F.ncard ≃ F) (b : Basis (Fin F.ncard) ℂ (Dual ℂ L)),
        StrictMono (fun j => w (e j)) ∧ ∀ j, b j = coord L (e j)) ∧
    (n = 0 → ∀ F, Maximal (· ∈ faces L w) F ↔ F = ∅) := by
  classical
  have hempty : ∅ ∈ faces L w := by
    intro C hC i _ _ hsub
    have hi : (coordinateMatroid L).Indep {i} := (linearIndepOn_singleton_iff ℂ).mpr (hne i)
    exact hC.not_indep (hi.subset (by simpa using sdiff_singleton_subset_iff.mp hsub))
  refine ⟨?_, (faces L w).toFinite.exists_maximal ⟨∅, hempty⟩, ?_, ?_⟩
  · intro F G hFG hG C hC i hi hmin hsub
    exact hG C hC i hi hmin (hsub.trans hFG)
  · intro F hF
    have hB := facet_isBase L w hF
    have hind : LinearIndepOn ℂ (coord L) F := hB.indep
    have hspan : ⊤ ≤ span ℂ (range fun i : F => coord L i) := by
      have hall : span ℂ (range (coord L)) = ⊤ :=
        (Module.span_range_eq_top_iff_injective_pi (coord L)).mpr L.subtype_injective
      rw [← image_eq_range, ← hall]
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact hind.mem_span_iff.mpr fun hi => hB.mem_of_insert_indep hi
    let b := Basis.mk hind.linearIndependent hspan
    have hc : Fintype.card F = F.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    refine ⟨?_, ?_⟩
    · rw [← hc, ← finrank_eq_card_basis b, Subspace.dual_finrank_eq]
    · let ord : LinearOrder F :=
        LinearOrder.lift' (fun i : F => w i) (w.injective.comp Subtype.val_injective)
      let e := @Fintype.orderIsoFinOfCardEq F ord _ F.ncard hc
      have hmono := @OrderIso.strictMono (Fin F.ncard) F _ ord.toPreorder e
      refine ⟨e.toEquiv, b.reindex e.toEquiv.symm, hmono, fun j => ?_⟩
      rw [Basis.reindex_apply]
      exact Basis.mk_apply _ _ _
  · rintro rfl F
    have empty (S : Set (Fin 0)) : S = ∅ := eq_empty_of_forall_notMem fun i => Fin.elim0 i
    exact ⟨fun _ => empty F, fun h => h.symm ▸ ⟨hempty, fun {S} _ _ => (empty S).le⟩⟩

end IndexedNBC
