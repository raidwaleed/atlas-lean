/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.ReachMoves
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Partial swaps of reachable isometries

A partial swap of a reachable isometry is reachable: the ported form gets one more block.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N P : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup P]
  {A : Geo X M} {B : Geo X N} {D : Geo X P} {ε : ℤ} {U : HIso (-ε) A B} {T : BHom D D}
    {π : BHom D B}

-- Realisation depends only on the inverse map.
theorem Realises.congr {V : HIso (-ε) A B} (h : Realises U T π) (hUV : ∀ x, U.g x = V.g x) :
    Realises V T π := by
  obtain ⟨h1, Φ, h2⟩ := h
  exact ⟨fun v ξ h3 => by rw [← hUV]; exact h1 v ξ h3, Φ, fun w η => by rw [← hUV]; exact h2 w η⟩

-- Composition with a partial swap.
theorem Realises.swap (hε : ε * ε = 1) (h : Realises U T π) (S : Set B.ι) :
    Realises ((HIso.swap hε S).comp U) (BHom.blocks T (-(π.star.comp (BHom.incl B S))) 0 0)
      (((BHom.id B - HIso.proj B S).comp π).comp (BHom.fst D (B.sub S)) +
        (BHom.incl B S).comp (BHom.snd D (B.sub S))) := by
  obtain ⟨h1, Φ, h2⟩ := h
  set i := BHom.incl B S
  set p := HIso.proj B S
  have hpi : ∀ x, p x = i (i.star x) := fun x => rfl
  have hii : ∀ x, i.star (i x) = x := BHom.star_incl_incl S
  have hε' : ∀ y : N, ε • ε • y = y := fun y => by rw [smul_smul, hε, one_smul]
  -- the swapped point
  have hsw : ∀ b ξ, (HIso.swap hε S).g (b, ξ) = (b - p b - ε • p ξ, p b + (ξ - p ξ)) :=
      fun b ξ => by
    simp only [HIso.swap, BHom.blocks_apply, BHom.sub_apply, BHom.id_apply, BHom.neg_apply,
      BHom.zsmul_apply]
    ext
    · simp only
      abel
    · rfl
  have hps : p.star = p := HIso.star_proj S
  have hlam : ∀ v ζ, lam ε (BHom.blocks T (-(π.star.comp i)) 0 0) (v, ζ) =
      (lam ε T v - π.star (i ζ), -(ε • i.star (π v))) := fun v ζ => by
    rw [lam_apply]
    refine Prod.ext ?_ ?_
    · change (BHom.blocks T (-(π.star.comp i)) 0 0 (v, ζ)).1 +
        ε • ((BHom.blocks T (-(π.star.comp i)) 0 0).star (v, ζ)).1 = _
      simp only [BHom.blocks_apply, BHom.star_blocks, BHom.neg_apply, BHom.comp_apply,
        BHom.zero_apply, BHom.star_neg, BHom.star_comp, BHom.star_star, BHom.star_zero, add_zero,
        lam_apply]
      abel
    · change (BHom.blocks T (-(π.star.comp i)) 0 0 (v, ζ)).2 +
        ε • ((BHom.blocks T (-(π.star.comp i)) 0 0).star (v, ζ)).2 = _
      simp only [BHom.blocks_apply, BHom.star_blocks, BHom.neg_apply, BHom.comp_apply,
        BHom.zero_apply, BHom.star_neg, BHom.star_comp, BHom.star_star, BHom.star_zero, add_zero,
        zero_add, smul_neg]
  have hπ' : ∀ v ζ, (((BHom.id B - p).comp π).comp (BHom.fst D (B.sub S)) + i.comp
    (BHom.snd D (B.sub S))) (v, ζ) =
      π v - p (π v) + i ζ := fun v ζ => by simp
  have hπ'' : ∀ η, (((BHom.id B - p).comp π).comp (BHom.fst D (B.sub S)) + i.comp
    (BHom.snd D (B.sub S))).star η =
      (π.star (η - p η), i.star η) := fun η => by
    simp only [BHom.star_add, BHom.star_comp, BHom.star_fst, BHom.star_snd, BHom.star_sub,
      BHom.star_id, hps, BHom.add_apply, BHom.comp_apply, BHom.inl_apply, BHom.inr_apply,
      BHom.sub_apply, BHom.id_apply, Prod.mk_add_mk,
      add_zero, zero_add]
  have hpp : ∀ x, p (p x) = p x := HIso.proj_proj S
  have hpi' : ∀ x, p (i x) = i x := HIso.proj_incl S
  have hip : ∀ x, i.star (p x) = i.star x := HIso.star_incl_proj S
  refine ⟨fun ⟨v, ζ⟩ η h3 => ?_, ?_⟩
  · rw [hlam, hπ''] at h3
    have h4 : lam ε T v = π.star (η - p η + i ζ) := by
      have h5 := congrArg Prod.fst h3
      simp only at h5
      rw [BHom.map_add, ← h5]
      abel
    have h5 : i.star η = -(ε • i.star (π v)) := (congrArg Prod.snd h3).symm
    have hpη : p η = -(ε • p (π v)) := by rw [hpi, h5, BHom.map_neg, BHom.map_zsmul, ← hpi]
    have h6 : (HIso.swap hε S).g (π v - p (π v) + i ζ, η) = (π v, η - p η + i ζ) := by
      rw [hsw]
      have h7 : p (π v - p (π v) + i ζ) = i ζ := by
        rw [BHom.map_add, BHom.map_sub, hpp, hpi']
        abel
      rw [h7, hpη]
      refine Prod.ext ?_ ?_
      · simp only [smul_neg, hε']
        abel
      · simp only
        abel
    change (U.g ((HIso.swap hε S).g (_, η))).2 = 0
    rw [hπ', h6]
    exact h1 v _ h4
  · let a₁ : BHom ((D.prod (B.sub S)).prod A) D := (BHom.fst D (B.sub S)).comp
      (BHom.fst (D.prod (B.sub S)) A)
    let a₂ : BHom ((D.prod (B.sub S)).prod A) (B.sub S) :=
      (BHom.snd D (B.sub S)).comp (BHom.fst (D.prod (B.sub S)) A)
    let a₃ : BHom ((D.prod (B.sub S)).prod A) A := BHom.snd (D.prod (B.sub S)) A
    let η₀ : BHom ((D.prod (B.sub S)).prod A) A :=
      a₃ - (BHom.fst A A).comp (U.g.comp ((BHom.inl B B).comp ((ε • i).comp a₂)))
    let Ψ : BHom ((D.prod (B.sub S)).prod A) (D.prod A) := (BHom.inl D A).comp a₁ +
      (BHom.inr D A).comp η₀
    let v₀ : BHom ((D.prod (B.sub S)).prod A) D := (BHom.fst D B).comp (Φ.comp Ψ)
    let ξ₀ : BHom ((D.prod (B.sub S)).prod A) B := (BHom.snd D B).comp (Φ.comp Ψ)
    refine ⟨(BHom.inl (D.prod (B.sub S)) B).comp ((BHom.inl D (B.sub S)).comp v₀ +
      (BHom.inr D (B.sub S)).comp (i.star.comp ξ₀)) + (BHom.inr (D.prod (B.sub S)) B).comp
        (ξ₀ - p.comp ξ₀ + i.comp (-(ε • i.star.comp (π.comp v₀)) - a₂)), fun ⟨w₁, w₂⟩ η => ?_⟩
    set V := Φ (w₁, η - (U.g (ε • i w₂, 0)).1) with hV
    have hΨ : Ψ ((w₁, w₂), η) = (w₁, η - (U.g (ε • i w₂, 0)).1) := by
      simp [Ψ, a₁, η₀, a₃, a₂]
    have hv₀ : v₀ ((w₁, w₂), η) =
      V.1 := by rw [hV]; simp only [v₀, BHom.comp_apply, hΨ, BHom.fst_apply]
    have hξ₀ : ξ₀ ((w₁, w₂), η) =
      V.2 := by rw [hV]; simp only [ξ₀, BHom.comp_apply, hΨ, BHom.snd_apply]
    obtain ⟨h3, h4⟩ := h2 w₁ (η - (U.g (ε • i w₂, 0)).1)
    rw [← hV] at h3 h4
    set c := -(ε • i.star (π V.1)) - w₂ with hc
    have hval : ((BHom.inl (D.prod (B.sub S)) B).comp ((BHom.inl D (B.sub S)).comp v₀ +
        (BHom.inr D (B.sub S)).comp (i.star.comp ξ₀)) + (BHom.inr (D.prod (B.sub S)) B).comp
          (ξ₀ - p.comp ξ₀ + i.comp (-(ε • i.star.comp (π.comp v₀)) - a₂))) ((w₁, w₂), η) =
        ((V.1, i.star V.2), V.2 - p V.2 + i c) := by
      simp only [BHom.add_apply, BHom.comp_apply, BHom.inl_apply, BHom.inr_apply, BHom.sub_apply,
        BHom.neg_apply, BHom.zsmul_apply, hv₀, hξ₀, Prod.mk_add_mk, add_zero, zero_add, hc]
      simp [a₂]
    rw [hval]
    have hpc : p (V.2 - p V.2 + i c) = i c := by
      rw [BHom.map_add, BHom.map_sub, hpp, hpi']
      abel
    have hic : i.star (V.2 - p V.2 + i c) = c := by
      rw [BHom.map_add, BHom.map_sub, hip, hii]
      abel
    refine ⟨?_, ?_⟩
    · rw [hlam, hπ'', hpc, hic]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub]
        rw [← hpi, ← h3]
        have : V.2 - p V.2 + i c - i c = V.2 - p V.2 := by abel
        rw [this, BHom.map_sub]
        abel
      · simp only [Prod.snd_sub, hc]
        abel
    · change (U.g ((HIso.swap hε S).g (_, _))).1 = η
      rw [hπ', hsw]
      have h5 : p (π V.1 - p (π V.1) + i (i.star V.2)) = p V.2 := by
        rw [BHom.map_add, BHom.map_sub, hpp, hpi', ← hpi]
        abel
      have h6 : i c = -(ε • p (π V.1)) - i w₂ := by
        rw [hc, BHom.map_sub, BHom.map_neg, BHom.map_zsmul, ← hpi]
      rw [h5, hpc, h6]
      have h7 : (π V.1 - p (π V.1) + i (i.star V.2) - p V.2 - ε • (-(ε • p (π V.1)) - i w₂),
          p V.2 + (V.2 - p V.2 + (-(ε • p (π V.1)) - i w₂) - (-(ε • p (π V.1)) - i w₂))) =
          (π V.1, V.2) + (ε • i w₂, 0) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_add, ← hpi, smul_sub, smul_neg, hε']
          abel
        · simp only [Prod.snd_add, add_zero]
          abel
      rw [h7, BHom.map_add, Prod.fst_add, h4]
      abel

end MathlibExt.Topology.Annulus.Internal
