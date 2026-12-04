/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.InfinitaryCombinatorics.FiniteDeltaSystem
import Mathlib.SetTheory.Cardinal.Aleph

/-! # The Δ-system lemma for families of finite sets: tests -/

public section

namespace MathlibExtTest.SetTheory.InfinitaryCombinatorics.FiniteDeltaSystem

open Cardinal Ordinal Set MetaMathlibExt

/-- Positive test: at `ℵ₁`, an uncountable family of singletons contains a Δ-system of size
`ℵ₁`. -/
example : ∃ B ⊆ Set.range (fun x : (ℵ₁ : Cardinal.{0}).ord.ToType ↦ ({x} : Set _)),
    #B = ℵ₁ ∧ ∃ r, IsDeltaSystem B r := by
  let A : Set (Set (ℵ₁ : Cardinal.{0}).ord.ToType) :=
    Set.range (fun x : (ℵ₁ : Cardinal.{0}).ord.ToType ↦ ({x} : Set _))
  have hfin : ∀ s ∈ A, s.Finite := by
    rintro s ⟨x, rfl⟩
    exact Set.finite_singleton x
  have hinj : Function.Injective (fun x : (ℵ₁ : Cardinal.{0}).ord.ToType ↦ ({x} : Set _)) :=
    Set.singleton_injective
  have hsize : ℵ₁ ≤ #A := by
    rw [Cardinal.mk_range_eq _ hinj, Cardinal.mk_toType, Cardinal.card_ord]
  exact exists_deltaSystem_of_isRegular aleph0_lt_aleph_one isRegular_aleph_one A hfin hsize

/-- Positive test: at the singular cardinal `ℵ_ ω`, there is a family of `ℵ_ ω` pairs containing
no Δ-system of size `ℵ_ ω`. -/
example : ∃ A : Set (Set (ℵ_ (ω : Ordinal.{0})).ord.ToType),
    #A = ℵ_ ω ∧ (∀ s ∈ A, #s = 2) ∧
      ∀ B ⊆ A, #B = ℵ_ ω → ∀ r, ¬ IsDeltaSystem B r := by
  have hunc : (ℵ₀ : Cardinal.{0}) < ℵ_ ω := by
    rw [← aleph_zero]
    exact aleph_lt_aleph.mpr omega0_pos
  exact exists_family_of_pairs_without_deltaSystem hunc isSingular_aleph_omega0

/-- Negative test: uncountability (`ℵ₀ < κ`) cannot be dropped from
`exists_deltaSystem_of_isRegular` even though `ℵ₀` is regular: the nested chain `Iio n` of finite
subsets of `ℕ` has size `ℵ₀` and contains no infinite (in fact no 3-element) Δ-system. -/
example :
    let A : Set (Set ℕ) := Set.range (fun n : ℕ ↦ Set.Iio n)
    #A = ℵ₀ ∧ (∀ s ∈ A, s.Finite) ∧
      ∀ B ⊆ A, #B = ℵ₀ → ∀ r : Set ℕ, ¬ IsDeltaSystem B r := by
  let A : Set (Set ℕ) := Set.range (fun n : ℕ ↦ Set.Iio n)
  have hinj : Function.Injective (fun n : ℕ ↦ Set.Iio n) := by
    intro m n h
    change Set.Iio m = Set.Iio n at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : m ∈ Set.Iio m := h ▸ (mem_Iio.mpr hlt)
      exact lt_irrefl m this
    · have : n ∈ Set.Iio n := h.symm ▸ (mem_Iio.mpr hlt)
      exact lt_irrefl n this
  refine ⟨by rw [Cardinal.mk_range_eq _ hinj, Cardinal.mk_nat], ?_, ?_⟩
  · rintro s ⟨n, rfl⟩
    exact Set.finite_lt_nat n
  · intro B hBA hBcard r hBΔ
    have hBinf : B.Infinite := by
      intro hfin
      have : Finite B := hfin.to_subtype
      exact (Cardinal.lt_aleph0_of_finite B).ne hBcard
    obtain ⟨s₁, hs₁⟩ := hBinf.nonempty
    obtain ⟨s₂, hs₂B, hs₂ne⟩ := (hBinf.sdiff (Set.finite_singleton s₁)).nonempty
    have h12 : s₁ ≠ s₂ := fun h ↦ hs₂ne (h ▸ mem_singleton s₁)
    obtain ⟨s₃, hs₃B, hs₃ne⟩ := (hBinf.sdiff (Set.toFinite ({s₁, s₂} : Set (Set ℕ)))).nonempty
    have h13 : s₁ ≠ s₃ := fun h ↦ hs₃ne (by simp [h])
    have h23 : s₂ ≠ s₃ := fun h ↦ hs₃ne (by simp [h])
    obtain ⟨n₁, rfl⟩ := hBA hs₁
    obtain ⟨n₂, rfl⟩ := hBA hs₂B
    obtain ⟨n₃, rfl⟩ := hBA hs₃B
    have hne12 : n₁ ≠ n₂ := fun h ↦ h12 (congrArg Set.Iio h)
    have hne13 : n₁ ≠ n₃ := fun h ↦ h13 (congrArg Set.Iio h)
    have hne23 : n₂ ≠ n₃ := fun h ↦ h23 (congrArg Set.Iio h)
    have inter_eq : ∀ a b : ℕ, Set.Iio a ∩ Set.Iio b = Set.Iio (min a b) := fun a b ↦ by
      ext x
      simp [lt_min_iff]
    have e12 : Set.Iio (min n₁ n₂) = r := by rw [← inter_eq]; exact hBΔ hs₁ hs₂B h12
    have e13 : Set.Iio (min n₁ n₃) = r := by rw [← inter_eq]; exact hBΔ hs₁ hs₃B h13
    have e23 : Set.Iio (min n₂ n₃) = r := by rw [← inter_eq]; exact hBΔ hs₂B hs₃B h23
    have m12_13 : min n₁ n₂ = min n₁ n₃ := hinj (e12.trans e13.symm)
    have m12_23 : min n₁ n₂ = min n₂ n₃ := hinj (e12.trans e23.symm)
    omega

end MathlibExtTest.SetTheory.InfinitaryCombinatorics.FiniteDeltaSystem
