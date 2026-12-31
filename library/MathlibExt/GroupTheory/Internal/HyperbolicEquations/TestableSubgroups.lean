/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.AssemblyStep

/-!
# Infinitely generated abelian subgroups in stable quotients
-/

@[expose] public section

open Group (stableKernel mem_stableKernel)
open Group.Generators (centralizes_closure)
open Group.Generators (exists_centralBounds)
open Group.Generators (CentralBounds)
open MathlibExt.GroupTheory.TreeAction.Internal

open Set Filter Metric
open scoped commutatorElement

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal Approx

variable {G Γ F ι : Type*} [Group G] [Group Γ] [Group F] {B : ℕ}
  {K : Subgroup F} [K.Normal] {P : Group.Generators Γ ι} {δ : ℝ}

private theorem _root_.Group.Generators.CentralBounds.no_torsion_tuple
    (h : CentralBounds Γ B) {a : Fin (B + 1) → Γ}
    (hc : ∀ i j, Commute (a i) (a j)) (ht : ∀ i, IsOfFinOrder (a i)) :
    ¬ Function.Injective a := by
  intro hi
  let A := Subgroup.closure (range a)
  have hle : A ≤ Subgroup.centralizer (A : Set Γ) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    exact fun x hx => (centralizes_closure (hc i) x hx).symm.eq
  have hh := h.torsion A ((h.infinite_closure hi).mono hle)
  have hlt := ((Set.le_encard_iff_exists_fin_injective
    {g : Γ | g ∈ A ∧ IsOfFinOrder g} (B + 1)).mpr
    ⟨a, fun i => ⟨Subgroup.subset_closure (mem_range_self _), ht i⟩, hi⟩).trans hh
  exact Nat.not_succ_le_self _ (ENat.natCast_le_natCast.mp hlt)

-- Every abelian subgroup that is not finitely generated is testable.
def Detects (G : Type*) [Group G] : Prop :=
  ∀ A : Subgroup G, Approx.IsAbelian A → ¬ A.FG → Testable A

-- Hyperbolic target bounds imply detection in realized quotients.
theorem detects_of_realized [Finite ι]
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hr : Realized Γ K) : Detects (F ⧸ K) := by
  obtain ⟨ω, φ, rfl⟩ := hr
  obtain ⟨B, hb⟩ := exists_centralBounds hP
  let q := QuotientGroup.mk' (stableKernel ω φ)
  intro A ha hn
  refine ⟨ha, hn, ?_⟩
  by_contra! ht
  apply hn
  have hfin : Finite ((A.comap q).map q) := by
    apply finite_map_of_forall _ _ B
    intro a h
    have hc : ∀ᶠ k in ω, ∀ i j, Commute (φ k (a i)) (φ k (a j)) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      have he : q (a i * a j) = q (a j * a i) := by rw [map_mul, map_mul]; exact ha _ (h i) _ (h j)
      filter_upwards [mem_stableKernel.mp (QuotientGroup.eq.mp he)] with k hk
      rwa [map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, ← commute_iff_eq] at hk
    have hf : ∀ᶠ k in ω, ∀ i, IsOfFinOrder (φ k (a i)) := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (ht _ (h i))
      have hm : a i ^ n ∈ stableKernel ω φ := (QuotientGroup.eq_one_iff _).mp (by
        change q (a i ^ n) = 1; rwa [map_pow])
      filter_upwards [mem_stableKernel.mp hm] with k hk
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rwa [map_pow] at hk⟩
    by_contra! hh
    have hi : ∀ᶠ k in ω, Function.Injective (fun i => φ k (a i)) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ _ => hij
      · filter_upwards [Ultrafilter.eventually_not.mpr (show ¬ ∀ᶠ k in ω,
          φ k ((a i)⁻¹ * a j) = 1 from hh i j hij)] with k hk he
        exact (hk (by rw [map_mul, map_inv, he, inv_mul_cancel])).elim
    obtain ⟨k, h₁, h₂, h₃⟩ := (hc.and (hf.and hi)).exists
    exact hb.no_torsion_tuple h₁ h₂ h₃
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  rw [Subgroup.map_comap_eq_self_of_surjective hq A] at hfin
  exact (Subgroup.fg_iff A).mpr ⟨A, Subgroup.closure_eq _, Set.finite_coe_iff.mp hfin⟩

-- A finitely generated group with detection has a usable family.
theorem exists_usable [Group.FG G] (h : Detects G) : ∃ M : Set (Subgroup G), Usable M := by
  by_cases hs : SmallAbelian G
  · refine ⟨{⊤}, finite_singleton _, ?_, ?_, fun hn => (hn hs).elim⟩
    · intro N a _
      let T : (↑({⊤} : Set (Subgroup G))) := ⟨⊤, mem_singleton _⟩
      refine ⟨a T, ?_⟩
      rintro ⟨L, hL⟩
      obtain rfl := mem_singleton_iff.mp hL
      exact Eventually.of_forall fun _ _ _ => rfl
    · rintro L hL
      obtain rfl := mem_singleton_iff.mp hL
      exact RelativeFG.of_fg (by infer_instance)
  unfold SmallAbelian at hs
  push Not at hs
  obtain ⟨A, ha, hn⟩ := hs
  have ht := h A ha hn
  let M : Set (Subgroup G) := {⊤, A}
  let T : M := ⟨⊤, mem_insert _ _⟩
  let E : M := ⟨A, mem_insert_of_mem _ (mem_singleton _)⟩
  refine ⟨M, (finite_singleton A).insert _, ?_, ?_, fun _ => ⟨A, E.property, ht⟩⟩
  · intro N a hc
    refine ⟨a T, ?_⟩
    rintro ⟨L, hL⟩
    rcases mem_insert_iff.mp hL with hL | hL
    · subst L; exact Eventually.of_forall fun _ _ _ => rfl
    · have he : L = A := mem_singleton_iff.mp hL
      subst L
      have hh := hc E T 1 A ht le_rfl le_top
      filter_upwards [hh, N.one] with i hi h₁ x hx
      simpa only [one_mul, inv_one, mul_one, h₁] using hi x hx
  · intro L hL
    rcases mem_insert_iff.mp hL with hL | hL
    · subst L; exact RelativeFG.of_fg (by infer_instance)
    · obtain rfl := mem_singleton_iff.mp hL
      exact RelativeFG.of_abelian ha

end MathlibExt.GroupTheory.Shortening.Internal
