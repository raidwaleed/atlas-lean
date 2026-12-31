/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import MathlibExt.Topology.Algebra.RestrictedProduct.DirectLimit

@[expose] public section

/-!
# Compact subgroups of a restricted product

We use the cofinite restricted product. Its topology agrees with the direct limit of the
finite stages `XS` by `RestrictedProduct.homeomorph_directLimit`.
-/

open Filter Set
open scoped RestrictedProduct

namespace RestrictedProduct

variable {ι : Type*} {G : ι → Type*}

/-- **Uniform finite support on compact sets.** In the restricted product of topological spaces
$G_i$ with respect to open sets $A_i$, every compact set lies in one finite stage. For the
empty set the stage can be indexed by the empty set. -/
theorem exists_finset_of_isCompact [∀ i, TopologicalSpace (G i)] {A : ∀ i, Set (G i)}
    (hA : ∀ i, IsOpen (A i)) {C : Set (Πʳ i, [G i, A i])} (hC : IsCompact C) :
    ∃ S : Finset ι, (∀ x ∈ C, ⇑x ∈ XS G A S) ∧ (C = ∅ → S = ∅) := by
  classical
  by_cases h : C = ∅
  · subst C
    exact ⟨∅, fun _ hx => (notMem_empty _ hx).elim, fun _ => rfl⟩
  let F (S : Finset ι) := {x : Πʳ i, [G i, A i] | ⇑x ∈ XS G A S}
  have ho : ∀ S, IsOpen (F S) := fun S => isOpen_forall_imp_mem hA (p := fun i => i ∉ S)
  have hc : C ⊆ ⋃ S, F S := fun x _ => mem_iUnion.mpr (mem_XS_of_restricted G A x)
  have hm : Monotone F := fun _ _ hST _ hx => XS_mono G A hST hx
  obtain ⟨S, hS⟩ := hC.elim_directed_cover F ho hc hm.directed_le
  exact ⟨S, fun _ hx => hS hx, fun he => (h he).elim⟩

variable [∀ i, Group (G i)] {U K : ∀ i, Subgroup (G i)}

/-- **Product subgroup in a restricted product.** For subgroups $U_i, K_i$ of groups $G_i$,
this is the subgroup of the restricted product with respect to $U_i$ consisting of tuples
whose $i$-th entry belongs to $K_i$ for every $i$. -/
def piSubgroup (U K : ∀ i, Subgroup (G i)) : Subgroup (Πʳ i, [G i, U i]) :=
  (Subgroup.pi univ K).comap coeMonoidHom

private theorem le_map_eval {H : Subgroup (Πʳ i, [G i, U i])}
    (h : piSubgroup U K ≤ H) (i : ι) : K i ≤ H.map (evalMonoidHom G i) := by
  classical
  intro x hx
  refine ⟨mulSingle U i x, h ?_, mulSingle_eq_same U i x⟩
  exact (Subgroup.mulSingle_mem_pi i x).mpr fun _ => hx

private theorem empty_product (U : ∀ i, Subgroup (G i)) (h : IsEmpty ι) :
    (∀ x : Πʳ i, [G i, U i], ⇑x ∈ XS G (fun i => ↑(U i)) ∅) ∧
      Subsingleton (Πʳ i, [G i, U i]) ∧ ∀ K, piSubgroup U K = ⊤ := by
  refine ⟨fun _ i => isEmptyElim i, ⟨?_⟩, fun _ => top_unique fun _ _ i => isEmptyElim i⟩
  exact fun _ _ => RestrictedProduct.ext _ _ fun i => isEmptyElim i

variable [∀ i, TopologicalSpace (G i)]

/-- **Compact products of subgroups.** Let $G_i$ be groups with topologies and $U_i$ subgroups.
If the subgroups $K_i$ are compact and $K_i \le U_i$ for all but finitely many $i$, the subgroup
of the restricted product cut out by the $K_i$ is compact. -/
theorem isCompact_piSubgroup (hK : ∀ i, IsCompact (K i : Set (G i)))
    (hle : ∀ᶠ i in cofinite, K i ≤ U i) :
    IsCompact (piSubgroup U K : Set (Πʳ i, [G i, U i])) := by
  let T := {i | K i ≤ U i}
  have hT : cofinite ≤ principal T := le_principal_iff.mpr hle
  let P := Subgroup.pi univ K
  have : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_univ_pi hK)
  let f : P → Πʳ i, [G i, U i]_[principal T] := fun x =>
    mk x.val (eventually_principal.mpr fun i hi => hi (x.property i (mem_univ i)))
  have hf : Continuous f := continuous_rng_of_principal_iff_forall.mpr fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hr : range (inclusion G (fun i => ↑(U i)) hT ∘ f) = piSubgroup U K := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  rw [← hr]
  exact isCompact_range ((continuous_inclusion hT).comp hf)

private theorem compact_product_in_stage (U K : ∀ i, Subgroup (G i)) (S : Finset ι)
    (hK : ∀ i, IsCompact (K i : Set (G i))) (hS : ∀ i, i ∉ S → K i ≤ U i) :
    IsCompact (piSubgroup U K : Set (Πʳ i, [G i, U i])) ∧
      (∀ x ∈ piSubgroup U K, ⇑x ∈ XS G (fun i => ↑(U i)) S) ∧
      (piSubgroup U K).map coeMonoidHom = Subgroup.pi univ K := by
  have hle : ∀ᶠ i in cofinite, K i ≤ U i :=
    mem_of_superset S.finite_toSet.compl_mem_cofinite fun i hi => hS i hi
  refine ⟨isCompact_piSubgroup hK hle, fun _ hx i hi => hS i hi (hx i (mem_univ i)),
    le_antisymm (Subgroup.map_comap_le _ _) ?_⟩
  intro x hx
  exact ⟨mk x (hle.mono fun i hi => hi (hx i (mem_univ i))), hx, rfl⟩

/-- **Compact containment in a restricted product stage.** Let $G_i$ be topological groups
with open subgroups $U_i$. Every compact subset of the restricted product lies in one stage
$G_S$ for a finite set $S$, which may be empty for the empty subset. If compact subgroups
$K_i$ lie in $U_i$ outside a finite set $S$, their product is a compact subgroup of the
restricted product contained in $G_S$ and maps onto the full $\prod_i K_i$. For an empty
index set, the stage indexed by $\varnothing$ and every product subgroup consist of the
unique tuple. The compactness statements hold without continuity of the group operations,
so the topological group hypothesis only specifies the setting. -/
theorem compact_stage_and_piSubgroup (_hG : ∀ i, IsTopologicalGroup (G i))
    (hU : ∀ i, IsOpen (U i : Set (G i))) :
    (∀ C : Set (Πʳ i, [G i, U i]), IsCompact C →
      ∃ S : Finset ι, (∀ x ∈ C, ⇑x ∈ XS G (fun i => ↑(U i)) S) ∧ (C = ∅ → S = ∅)) ∧
    (∀ (K : ∀ i, Subgroup (G i)) (S : Finset ι), (∀ i, IsCompact (K i : Set (G i))) →
      (∀ i, i ∉ S → K i ≤ U i) → IsCompact (piSubgroup U K : Set (Πʳ i, [G i, U i])) ∧
      (∀ x ∈ piSubgroup U K, ⇑x ∈ XS G (fun i => ↑(U i)) S) ∧
      (piSubgroup U K).map coeMonoidHom = Subgroup.pi univ K) ∧
    (IsEmpty ι → (∀ x : Πʳ i, [G i, U i], ⇑x ∈ XS G (fun i => ↑(U i)) ∅) ∧
      Subsingleton (Πʳ i, [G i, U i]) ∧ ∀ K, piSubgroup U K = ⊤) :=
  ⟨fun _ => exists_finset_of_isCompact hU, compact_product_in_stage U, empty_product U⟩

private theorem isCompact_map_eval {H : Subgroup (Πʳ i, [G i, U i])}
    (hH : IsCompact (H : Set (Πʳ i, [G i, U i]))) (i : ι) :
    IsCompact (H.map (evalMonoidHom G i) : Set (G i)) :=
  hH.image (continuous_eval i)

/-- **Maximal compact subgroups via coordinate factors.** Let $G_i$ be groups with topologies
and $U_i$ open subgroups, all but finitely many compact. A subgroup of their restricted
product is maximal among compact subgroups if and only if it is the product of subgroups
maximal among the compact subgroups of their respective $G_i$ and equal to $U_i$ outside
a finite set. -/
theorem maximal_isCompact_iff_piSubgroup (hU : ∀ i, IsOpen (U i : Set (G i)))
    (hc : ∀ᶠ i in cofinite, IsCompact (U i : Set (G i))) (H : Subgroup (Πʳ i, [G i, U i])) :
    Maximal (IsCompact ∘ SetLike.coe) H ↔
      ∃ K : ∀ i, Subgroup (G i), (∀ i, Maximal (IsCompact ∘ SetLike.coe) (K i)) ∧
        {i | K i ≠ U i}.Finite ∧ H = piSubgroup U K := by
  classical
  constructor
  · intro hH
    let K := fun i => H.map (evalMonoidHom G i)
    have hK : ∀ i, IsCompact (K i : Set (G i)) := isCompact_map_eval hH.prop
    obtain ⟨S, hS, -⟩ := exists_finset_of_isCompact hU hH.prop
    have hle : ∀ᶠ i in cofinite, K i ≤ U i := by
      filter_upwards [S.finite_toSet.compl_mem_cofinite] with i hi
      rintro _ ⟨x, hx, rfl⟩
      exact hS x hx i hi
    -- Any compact product containing all the coordinate images must already be H.
    have heq (M : ∀ i, Subgroup (G i)) (hKM : K ≤ M) (hM : ∀ i, IsCompact (M i : Set (G i)))
        (hMU : ∀ᶠ i in cofinite, M i ≤ U i) : H = piSubgroup U M :=
      hH.eq_of_le (isCompact_piSubgroup hM hMU) fun x hx i _ => hKM i ⟨x, hx, rfl⟩
    have hmax (i : ι) : Maximal (IsCompact ∘ SetLike.coe) (K i) := by
      refine ⟨hK i, ?_⟩
      intro L hL hi
      have hM : ∀ j, IsCompact (Function.update K i L j : Set (G j)) :=
        (Function.forall_update_iff K fun j M => IsCompact (M : Set (G j))).mpr
          ⟨hL, fun j _ => hK j⟩
      have hMU : ∀ᶠ j in cofinite, Function.update K i L j ≤ U j := by
        filter_upwards [hle, eventually_cofinite_ne i] with j hj hji
        rwa [Function.update_of_ne hji]
      have h := heq (Function.update K i L) (le_update_self_iff.mpr hi) hM hMU
      have hLK := le_map_eval h.ge i
      rwa [Function.update_self] at hLK
    exact ⟨K, hmax, eventually_cofinite.mp ((hc.and hle).mono fun i hi =>
      (hmax i).eq_of_le hi.1 hi.2), heq K le_rfl hK hle⟩
  · rintro ⟨K, hK, hfin, rfl⟩
    have heq : ∀ᶠ i in cofinite, K i = U i := eventually_cofinite.mpr hfin
    refine ⟨isCompact_piSubgroup (fun i => (hK i).prop) (heq.mono fun _ h => h.le), ?_⟩
    intro L hL hKL x hx i _
    exact (hK i).le_of_ge (isCompact_map_eval hL i) (le_map_eval hKL i) ⟨x, hx, rfl⟩

private theorem unique_maximal_isCompact (U : ∀ i, Subgroup (G i)) (h : IsEmpty ι) :
    ∃! H : Subgroup (Πʳ i, [G i, U i]),
      Maximal (IsCompact ∘ SetLike.coe) H := by
  have hs := (empty_product U h).2.1
  exact ⟨⊤, ⟨(Set.toFinite _).isCompact, fun _ _ _ => le_top⟩,
    fun H _ => (Subgroup.subsingleton_iff.mpr hs).elim H ⊤⟩

/-- **Maximal compact subgroups in a restricted product.** For topological groups $G_i$ and
open subgroups $U_i$ compact outside a finite set, the maximal compact subgroups of the
restricted product are precisely the products of maximal compact subgroups $K_i$ of $G_i$
with $K_i = U_i$ except at finitely many indices. Maximality is by inclusion. For an empty
index set there is exactly one maximal compact subgroup. The topological group hypothesis
is retained here although the characterization needs no continuity of the operations. -/
theorem maximal_compact_subgroups (_hG : ∀ i, IsTopologicalGroup (G i))
    (hU : ∀ i, IsOpen (U i : Set (G i))) (hc : ∀ᶠ i in cofinite, IsCompact (U i : Set (G i))) :
    (∀ H : Subgroup (Πʳ i, [G i, U i]),
      Maximal (IsCompact ∘ SetLike.coe) H ↔
        ∃ K : ∀ i, Subgroup (G i),
          (∀ i, Maximal (IsCompact ∘ SetLike.coe) (K i)) ∧
          {i | K i ≠ U i}.Finite ∧ H = piSubgroup U K) ∧
    (IsEmpty ι → ∃! H : Subgroup (Πʳ i, [G i, U i]),
      Maximal (IsCompact ∘ SetLike.coe) H) :=
  ⟨maximal_isCompact_iff_piSubgroup hU hc, unique_maximal_isCompact U⟩

end RestrictedProduct
