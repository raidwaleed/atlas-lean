/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LinkedFrame

/-!
# Simultaneous minimality under families of relative changes
-/

@[expose] public section

open Group (stableKernel mem_stableKernel)

open Set Filter

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal

variable {F Γ : Type*} [Group F] [Group Γ] {K : Subgroup F} {H B : Set (Subgroup F)}
  {cost : (F →* Γ) → ℕ} {ω : Ultrafilter ℕ} {φ ψ : ℕ → F →* Γ}

-- Refinement of marked families after passing to the quotient.
def Refines (K : Subgroup F) [K.Normal] (B H : Set (Subgroup F)) : Prop :=
  ∀ A ∈ images K B, ∃ L ∈ Conjugates (images K H), A ≤ L

private theorem Relative.refine [K.Normal] {U : Type*} [Group U] {f g : F →* U}
    (h : Relative K H f g) (hk : K ≤ f.ker) (hr : Refines K B H) : Relative K B f g := by
  let q := QuotientGroup.mk' K
  have he {u : F →* U} (hu : K ≤ u.ker) {x y : F} (hx : q x = q y) : u x = u y := by
    have hh := MonoidHom.mem_ker.mp (hu (QuotientGroup.eq.mp hx))
    rwa [map_mul, map_inv, inv_mul_eq_one] at hh
  refine ⟨h.1, fun A ha => ?_⟩
  obtain ⟨_, ⟨_, ⟨D, hd, rfl⟩, c, rfl⟩, hle⟩ := hr (A.map q) ⟨A, ha, rfl⟩
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨b, hb⟩ := h.2 D hd
  refine ⟨g t * b * (f t)⁻¹, fun x hx => ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hq⟩ := hle (Subgroup.mem_map_of_mem q hx)
  have hty : q (t * y * t⁻¹) = q x := by rw [map_mul, map_mul, map_inv]; exact hq
  rw [← he h.1 hty, ← he hk hty, map_mul, map_mul, map_inv, hb y hy, map_mul, map_mul, map_inv]
  group

-- A local rule for replacing representations by shorter ones.
def ShortRule (K : Subgroup F) (H : Set (Subgroup F)) (cost : (F →* Γ) → ℕ)
    (R : Set (F →* Γ)) : Prop :=
  ∀ (ω : Ultrafilter ℕ) (φ : ℕ → F →* Γ), stableKernel ω φ = K → (∀ᶠ k in ω, φ k ∈ R) →
    ∃ ψ : ℕ → F →* Γ, Relative K H (germHom ω φ) (germHom ω ψ) ∧
      ∀ᶠ k in ω, cost (ψ k) < cost (φ k)

-- For each sequence `ψ` whose germ is relative to that of `φ` over `K, H`, the cost of `φ k` is
-- at most that of `ψ k` for `ω`-almost every `k`.
def MinimalFor (K : Subgroup F) (H : Set (Subgroup F)) (cost : (F →* Γ) → ℕ)
    (ω : Ultrafilter ℕ) (φ : ℕ → F →* Γ) : Prop :=
  ∀ ψ : ℕ → F →* Γ, Relative K H (germHom ω φ) (germHom ω ψ) →
    ∀ᶠ k in ω, cost (φ k) ≤ cost (ψ k)

private theorem MinimalFor.avoids [K.Normal] (hm : MinimalFor K B cost ω φ)
    (he : stableKernel ω φ = K) (hr : Refines K B H) {R : Set (F →* Γ)}
    (hs : ShortRule K H cost R) : ∀ᶠ k in ω, φ k ∉ R := by
  apply Ultrafilter.eventually_not.mpr
  intro hev
  obtain ⟨ψ, hp, hlt⟩ := hs ω φ he hev
  obtain ⟨k, hle, hgt⟩ := ((hm ψ (hp.refine (by rw [ker_germHom, he]) hr)).and hlt).exists
  exact hgt.not_ge hle

-- Obtain minimality for a marking with finitely generated pieces.
theorem minimalFor_frame (B : Frame K) (hb : B.FinitePieces)
    (hm : ∀ᶠ k in ω, ∀ g, B.Matches (φ k) g → cost (φ k) ≤ cost g) :
    MinimalFor K B.pieces cost ω φ := by
  intro ψ hp
  have hrels : ∀ᶠ k in ω, ∀ x ∈ B.rels, ψ k x = 1 := by
    have hle := hp.1
    rw [ker_germHom] at hle
    exact B.finite.eventually_all.mpr fun _ hx => hle (B.sub hx)
  have hpcs : ∀ᶠ k in ω, ∀ A ∈ B.pieces, ∀ x ∈ A, (φ k x = 1 ↔ ψ k x = 1) := by
    refine hb.1.eventually_all.mpr fun A ha => ?_
    obtain ⟨c, hc⟩ := hp.2 A ha
    exact eventually_ker_eqOn_of_conj (hb.2 A ha) hc
  filter_upwards [hm, hrels, hpcs] with k hk hr hf
  exact hk _ ⟨fun _ hx => hr _ hx, fun _ ha _ _ hx => hf _ ha _ hx⟩

private theorem compact_tests {X : Type*} [Countable X] [Nonempty X] (S : Set (Set X))
    (h : ∀ t ⊆ S, t.Finite → ∃ x : X, ∀ A ∈ t, x ∈ A) :
    ∃ (ω : Ultrafilter ℕ) (φ : ℕ → X), ∀ A ∈ S, ∀ᶠ k in ω, φ k ∈ A := by
  have : (Filter.generate S).NeBot := Filter.generate_neBot_iff.mpr (by
    intro t ht hf
    obtain ⟨x, hx⟩ := h t ht hf
    exact ⟨x, mem_sInter.mpr hx⟩)
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (Filter.generate S)
  obtain ⟨φ, hφ⟩ := exists_surjective_nat X
  refine ⟨u.map (Function.surjInv hφ), φ, fun A ha => ?_⟩
  rw [Ultrafilter.coe_map, eventually_map]
  simpa only [Function.surjInv_eq] using
    (show ∀ᶠ x in u, x ∈ A from hu (Filter.mem_generate_of_mem ha))

-- The basic tests for approximating a kernel.
private def BaseTests (Γ : Type*) [Group Γ] (K : Subgroup F) : Set (Set (F →* Γ)) :=
  {A | (∃ x : F, A = {f | f x = 1 ↔ x ∈ K}) ∨ A = {f | Large K ∨ ¬ K ≤ f.ker}}

private theorem baseTests_iff : (∀ A ∈ BaseTests Γ K, ∀ᶠ k in ω, φ k ∈ A) ↔
    stableKernel ω φ = K ∧ ∀ᶠ k in ω, Large K ∨ ¬ K ≤ (φ k).ker := by
  constructor
  · intro h
    refine ⟨?_, h _ (Or.inr rfl)⟩
    ext x
    have ht : ∀ᶠ k in ω, φ k x = 1 ↔ x ∈ K := h _ (Or.inl ⟨x, rfl⟩)
    exact ⟨fun hx => let ⟨_, h₁, h₂⟩ := (ht.and (mem_stableKernel.mp hx)).exists; h₁.mp h₂,
      fun hx => mem_stableKernel.mpr (ht.mono fun _ hk => hk.mpr hx)⟩
  · rintro ⟨he, hd⟩ _ (⟨x, rfl⟩ | rfl)
    · change ∀ᶠ k in ω, φ k x = 1 ↔ x ∈ K
      rw [← he, mem_stableKernel]
      by_cases hx : ∀ᶠ k in ω, φ k x = 1
      · exact hx.mono fun _ hk => iff_of_true hk hx
      · exact (Ultrafilter.eventually_not.mpr hx).mono fun _ hk => iff_of_false hk hx
    · exact hd

-- Choose representations meeting the joint minimality conditions.
theorem joint_minimum [K.Normal] [Countable (F →* Γ)] (D : Set (Set (Subgroup F)))
    (h : ∀ d ⊆ D, d.Finite → ∃ (B : Set (Subgroup F)) (ω : Ultrafilter ℕ) (φ : ℕ → F →* Γ),
      (∀ H ∈ d, Refines K B H) ∧ stableKernel ω φ = K ∧
      (∀ᶠ k in ω, Large K ∨ ¬ K ≤ (φ k).ker) ∧ MinimalFor K B cost ω φ) :
    ∃ (ω : Ultrafilter ℕ) (φ : ℕ → F →* Γ), stableKernel ω φ = K ∧
      (∀ᶠ k in ω, Large K ∨ ¬ K ≤ (φ k).ker) ∧
      ∀ H ∈ D, ∀ R, ShortRule K H cost R → ∀ᶠ k in ω, φ k ∉ R := by
  classical
  let S := BaseTests Γ K ∪ {A | ∃ H ∈ D, ShortRule K H cost Aᶜ}
  suffices hh : ∀ t ⊆ S, t.Finite → ∃ x : F →* Γ, ∀ A ∈ t, x ∈ A by
    obtain ⟨ω, φ, hφ⟩ := compact_tests S hh
    obtain ⟨he, hb⟩ := baseTests_iff.mp (fun _ ha => hφ _ (Or.inl ha))
    exact ⟨ω, φ, he, hb, fun H hh R hr => hφ Rᶜ (Or.inr ⟨H, hh, by rwa [compl_compl]⟩)⟩
  intro t ht hf
  let I := t \ BaseTests Γ K
  have : Finite I := (show I.Finite from hf.sdiff).to_subtype
  choose L hD hL using fun i : I => (ht i.2.1).resolve_left i.2.2
  obtain ⟨B, ω, φ, hr, he, hb, hm⟩ := h (range L)
    (by rintro _ ⟨i, rfl⟩; exact hD i) (finite_range _)
  have hx : ∀ᶠ k in ω, ∀ A ∈ t, φ k ∈ A := by
    refine hf.eventually_all.mpr ?_
    intro A ha
    by_cases hA : A ∈ BaseTests Γ K
    · exact baseTests_iff.mpr ⟨he, hb⟩ _ hA
    let i : I := ⟨A, ha, hA⟩
    exact (hm.avoids he (hr _ (mem_range_self i)) (hL i)).mono fun _ hk => not_not.mp hk
  obtain ⟨k, hk⟩ := hx.exists
  exact ⟨φ k, hk⟩

end MathlibExt.GroupTheory.Shortening.Internal
