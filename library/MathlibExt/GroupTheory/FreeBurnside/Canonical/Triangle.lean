/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.Action
import Mathlib.Tactic

/-!
# Canonical triangles from their third side

IH 10 of a rank asks that all three sides of a canonical triangle contain no `τ`-th powers of
primitive words other than roots. Following Atkarskaya, Rips and Tent (arXiv:2303.15997v5, Corollary
7.20), it is enough to know this for the side in the product (`triangle_of_product`), since each of
the three words is a product of the other two. In the same way IH 12, on prefixes, follows from its
part on the new side together with IH 9 and IH 10 (`prefix_of_newSide`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n i : ℕ}

/- The simple induction hypotheses of rank `i` that this file uses: the canonical forms are
canonical words, canonical words are reduced and equal to their canonical forms, `can i` commutes
with inversion and decides equivalence modulo the relators of ranks at most `i`, and the roots of
ranks `1` to `i` are closed under inverses. -/
structure Basic (D : Data) (n i : ℕ) : Prop where
  can_mem : ∀ A, D.can i A ∈ D.Can i
  reduced : ∀ A ∈ D.Can i, FreeGroup.IsReduced A
  idempotent : ∀ A ∈ D.Can i, D.can i A = A
  can_inv : ∀ A, D.can i (FreeGroup.invRev A) = FreeGroup.invRev (D.can i A)
  equiv_iff : ∀ A B, D.Equiv n i A B ↔ D.can i A = D.can i B
  root_inv : ∀ j, 1 ≤ j → j ≤ i → ∀ a ∈ D.Root j, FreeGroup.invRev a ∈ D.Root j

namespace Basic

variable (H : D.Basic n i)

include H

/- The canonical form of a word is equivalent to it. -/
theorem equiv_can (A : Word) : D.Equiv n i (D.can i A) A :=
  (H.equiv_iff _ _).mpr (H.idempotent _ (H.can_mem A))

/- The formal inverse of a canonical word is canonical. -/
theorem inv_mem {A : Word} (hA : A ∈ D.Can i) : FreeGroup.invRev A ∈ D.Can i := by
  rw [← H.idempotent A hA, ← H.can_inv]
  exact H.can_mem _

/- If `C` is the canonical form of `A B`, then `A` is the canonical form of `C B⁻¹`. -/
private theorem can_mul_inv {A B : Word} (hA : A ∈ D.Can i) :
    D.can i (D.can i (A ++ B) ++ FreeGroup.invRev B) = A := by
  refine Eq.trans ?_ (H.idempotent A hA)
  refine (H.equiv_iff _ _).mp ?_
  have h1 := H.equiv_can (A ++ B)
  unfold Equiv at h1 ⊢
  simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk] at h1 ⊢
  convert h1 using 1
  group

/- The formal inverse of a word that is free of `α`-th powers modulo rank `i` is so too. -/
theorem freeModRank_invRev {α : ℕ} {W : Word} (hW : D.FreeModRank α i W) :
    D.FreeModRank α i (FreeGroup.invRev W) := by
  intro b hb hbnot hsub
  refine hW (FreeGroup.invRev b) (primitive_invRev hb) (fun j hj1 hj2 hj => hbnot j hj1 hj2 ?_) ?_
  · have := H.root_inv j hj1 hj2 _ hj
    rwa [FreeGroup.invRev_invRev] at this
  · obtain ⟨s, t, hst⟩ := hsub
    refine ⟨FreeGroup.invRev t, FreeGroup.invRev s, ?_⟩
    have := congrArg FreeGroup.invRev hst
    rw [FreeGroup.invRev_invRev] at this
    rw [← this]
    simp [FreeGroup.invRev_append, invRev_wpow, List.append_assoc]

end Basic

/- The product property of rank `i`: for canonical words `A` and `B` the canonical form of `A B`
arises from the freely reduced product `A' M₁ M₂ B'` when `M₁ M₂` is replaced by a word `M₃` without
`τ`-th powers of primitive words other than roots, where `A'` is a beginning of `A` and `B'` an end
of `B`. -/
def ProductProperty (D : Data) (i : ℕ) : Prop :=
  ∀ A ∈ D.Can i, ∀ B ∈ D.Can i, ∃ A' B' X M₁ M₂ M₃, D.FreeModRank τ i M₃ ∧ A = A' ++ M₁ ++ X ∧
    B = FreeGroup.invRev X ++ M₂ ++ B' ∧ FreeGroup.reduce (A ++ B) = A' ++ M₁ ++ M₂ ++ B' ∧
      D.can i (A ++ B) = A' ++ M₃ ++ B'

/- A common part of `A` and `B⁻¹` at their ends is no longer than the cancellation in `A B`. -/
theorem length_le_of_common_suffix {A B X Y A₀ B₀ C₁ C₂ : Word}
    (hred : FreeGroup.reduce (A ++ B) = A₀ ++ B₀) (hA : A = A₀ ++ X)
    (hB : B = FreeGroup.invRev X ++ B₀) (hA' : A = C₁ ++ Y) (hB' : B = FreeGroup.invRev Y ++ C₂) :
    Y.length ≤ X.length := by
  have h1 : FreeGroup.reduce (A ++ B) = FreeGroup.reduce (C₁ ++ C₂) := by
    refine FreeGroup.reduce.sound (?_ : FreeGroup.mk (A ++ B) = FreeGroup.mk (C₁ ++ C₂))
    rw [hA', hB']
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have h2 : (A₀ ++ B₀).length ≤ (C₁ ++ C₂).length := by
    rw [← hred, h1]
    exact (FreeGroup.reduce.red (L := C₁ ++ C₂)).length_le
  have h3 := congrArg List.length hA
  have h4 := congrArg List.length hB
  have h5 := congrArg List.length hA'
  have h6 := congrArg List.length hB'
  simp only [List.length_append, FreeGroup.invRev_length] at h2 h3 h4 h5 h6
  omega

/- **Folding the first side.** From a decomposition whose third side is good one gets one whose
first side is good as well. -/
private theorem Basic.fold_left (H : D.Basic n i) (hP : D.ProductProperty i) {A B : Word}
    (hA : A ∈ D.Can i) (hB : B ∈ D.Can i) {A' B' X M₁ M₂ M₃ : Word}
    (hM₃ : D.FreeModRank τ i M₃) (hA' : A = A' ++ M₁ ++ X)
    (hB' : B = FreeGroup.invRev X ++ M₂ ++ B')
    (hred : FreeGroup.reduce (A ++ B) = A' ++ M₁ ++ M₂ ++ B')
    (hcan : D.can i (A ++ B) = A' ++ M₃ ++ B') :
    ∃ A'' N₁ N₃, D.FreeModRank τ i N₁ ∧ N₃ <:+ M₃ ∧ A = A'' ++ N₁ ++ X ∧
      FreeGroup.reduce (A ++ B) = A'' ++ N₁ ++ M₂ ++ B' ∧ D.can i (A ++ B) = A'' ++ N₃ ++ B' := by
  set C := D.can i (A ++ B) with hC
  have hCm : C ∈ D.Can i := H.can_mem _
  obtain ⟨C', B'', Y, F₁, F₂, F₃, hF₃, hC', hBi, hredC, hcanC⟩ :=
    hP C hCm (FreeGroup.invRev B) (H.inv_mem hB)
  rw [H.can_mul_inv hA] at hcanC
  -- `B''` is a common suffix of `A` and `B⁻¹`, so it lies in `X`
  have hB'' : B''.length ≤ X.length := by
    refine length_le_of_common_suffix (A := A) (B := B) (A₀ := A' ++ M₁) (B₀ := M₂ ++ B')
      (C₁ := C' ++ F₃) (C₂ := FreeGroup.invRev (FreeGroup.invRev Y ++ F₂)) (by
        rw [hred]; simp only [List.append_assoc]) hA' (by rw [hB', List.append_assoc]) hcanC ?_
    have := congrArg FreeGroup.invRev hBi
    rwa [FreeGroup.invRev_invRev, FreeGroup.invRev_append] at this
  -- `B'` is a common suffix of `C` and `B`, so it lies in `Y`
  have hY : B'.length ≤ Y.length := by
    refine length_le_of_common_suffix (A := C) (B := FreeGroup.invRev B) (A₀ := C' ++ F₁)
      (B₀ := F₂ ++ B'') (C₁ := A' ++ M₃) (C₂ := FreeGroup.invRev (FreeGroup.invRev X ++ M₂)) (by
        rw [hredC]; simp only [List.append_assoc]) hC' (by rw [hBi, List.append_assoc]) hcan ?_
    rw [hB', FreeGroup.invRev_append]
  have lA := congrArg List.length hA'
  have lA2 := congrArg List.length hcanC
  have lC := congrArg List.length hC'
  have lC2 := congrArg List.length hcan
  simp only [List.length_append] at lA lA2 lC lC2
  rcases le_total C'.length A'.length with hle | hle
  · -- `M₁` lies in `F₃`
    refine ⟨A', M₁, M₃, ?_, List.suffix_refl _, hA', hred, hcan⟩
    obtain ⟨Z, rfl⟩ : C' <+: A' := by
      refine List.prefix_of_prefix_length_le (l₃ := A) ?_ ?_ hle
      · rw [hcanC, List.append_assoc]; exact List.prefix_append _ _
      · rw [hA', List.append_assoc]; exact List.prefix_append _ _
    have h1 : Z ++ M₁ <+: F₃ := by
      refine List.prefix_of_prefix_length_le (l₃ := F₃ ++ B'') ?_ (List.prefix_append _ _)
        (by simp only [List.length_append] at *; omega)
      refine ⟨X, List.append_cancel_left (as := C') ?_⟩
      rw [← List.append_assoc C' F₃, ← hcanC, hA']; simp only [List.append_assoc]
    exact hF₃.infix ((List.suffix_append Z M₁).isInfix.trans h1.isInfix)
  · -- `C' = A' W`
    obtain ⟨W, rfl⟩ : A' <+: C' := by
      refine List.prefix_of_prefix_length_le (l₃ := A) ?_ ?_ hle
      · rw [hA', List.append_assoc]; exact List.prefix_append _ _
      · rw [hcanC, List.append_assoc]; exact List.prefix_append _ _
    simp only [List.length_append] at lA2 lC hle
    obtain ⟨N₃, rfl⟩ : W <+: M₃ := by
      refine List.prefix_of_prefix_length_le (l₃ := M₃ ++ B') ?_ (List.prefix_append _ _) (by omega)
      refine ⟨F₁ ++ Y, List.append_cancel_left (as := A') ?_⟩
      rw [← List.append_assoc A' M₃, ← hcan, hC']; simp only [List.append_assoc]
    have eA : M₁ ++ X = W ++ (F₃ ++ B'') := by
      refine List.append_cancel_left (as := A') ?_
      rw [← List.append_assoc, ← hA', hcanC]; simp only [List.append_assoc]
    rcases le_total M₁.length W.length with h | h
    · -- `M₁` lies in `M₃`
      have h1 : M₁ <+: W := List.prefix_of_prefix_length_le (l₃ := M₁ ++ X) (List.prefix_append _ _)
        (eA ▸ List.prefix_append _ _) h
      exact ⟨A', M₁, W ++ N₃, hM₃.infix (h1.isInfix.trans (List.prefix_append _ _).isInfix),
        List.suffix_refl _, hA', hred, hcan⟩
    · obtain ⟨N₁, rfl⟩ : W <+: M₁ := List.prefix_of_prefix_length_le (l₃ := M₁ ++ X)
        (eA ▸ List.prefix_append _ _) (List.prefix_append _ _) h
      refine ⟨A' ++ W, N₁, N₃, ?_, List.suffix_append _ _,
        by rw [hA']; simp only [List.append_assoc],
        by rw [hred]; simp only [List.append_assoc],
        by rw [hcan]; simp only [List.append_assoc]⟩
      have h1 : N₁ <+: F₃ := by
        refine List.prefix_of_prefix_length_le (l₃ := F₃ ++ B'') ⟨X, ?_⟩ (List.prefix_append _ _)
          (by simp only [List.length_append] at *; omega)
        refine List.append_cancel_left (as := W) ?_
        rw [← eA]; simp only [List.append_assoc]
      exact hF₃.infix h1.isInfix

/- **IH 10 from its third side.** -/
theorem Basic.triangle_of_product (H : D.Basic n i) (hi : i ≠ 1) (hP : D.ProductProperty i) :
    ∀ A ∈ D.Can i, ∀ B ∈ D.Can i, ∃ A' B' X D₁ D₂ D₃,
      D.CanTriangle n i D₁ D₂ D₃ ∧ A = A' ++ D₁ ++ X ∧ B = FreeGroup.invRev X ++ D₂ ++ B' ∧
        FreeGroup.reduce (A ++ B) = A' ++ D₁ ++ D₂ ++ B' ∧ D.can i (A ++ B) = A' ++ D₃ ++ B' := by
  intro A hA B hB
  obtain ⟨A₀, B₀, X, M₁, M₂, M₃, hM₃, h1, h2, h3, h4⟩ := hP A hA B hB
  obtain ⟨A', N₁, N₃, hN₁, hN₃, a1, a2, a3⟩ := H.fold_left hP hA hB hM₃ h1 h2 h3 h4
  -- the same for the inverses folds the second side
  have hinv : ∀ W : Word, FreeGroup.invRev (FreeGroup.invRev W) = W := fun W =>
    FreeGroup.invRev_invRev
  have e0 : FreeGroup.invRev B ++ FreeGroup.invRev A = FreeGroup.invRev (A ++ B) := by
    rw [FreeGroup.invRev_append]
  obtain ⟨B'', K₂, K₃, hK₂, hK₃, b1, b2, b3⟩ := H.fold_left hP (H.inv_mem hB) (H.inv_mem hA)
    (A' := FreeGroup.invRev B₀) (B' := FreeGroup.invRev A') (X := X) (M₁ := FreeGroup.invRev M₂)
    (M₂ := FreeGroup.invRev N₁) (M₃ := FreeGroup.invRev N₃)
    (H.freeModRank_invRev (hM₃.infix hN₃.isInfix))
    (by rw [h2]; simp only [FreeGroup.invRev_append, hinv, List.append_assoc])
    (by rw [a1]; simp only [FreeGroup.invRev_append, List.append_assoc])
    (by rw [e0, FreeGroup.reduce_invRev, a2]
        simp only [FreeGroup.invRev_append, List.append_assoc])
    (by rw [e0, H.can_inv, a3]; simp only [FreeGroup.invRev_append, List.append_assoc])
  have c1 := congrArg FreeGroup.invRev b1
  have c2 := congrArg FreeGroup.invRev b2
  have c3 := congrArg FreeGroup.invRev b3
  rw [e0, ← FreeGroup.reduce_invRev] at c2
  rw [e0, H.can_inv] at c3
  simp only [FreeGroup.invRev_append, hinv, List.append_assoc] at c1 c2 c3
  refine ⟨A', FreeGroup.invRev B'', X, N₁, FreeGroup.invRev K₂, FreeGroup.invRev K₃,
    ⟨hN₁, H.freeModRank_invRev hK₂, H.freeModRank_invRev ?_, ?_, fun h => absurd h hi⟩,
    a1, ?_, ?_, ?_⟩
  · exact (H.freeModRank_invRev (hM₃.infix hN₃.isInfix)).infix hK₃.isInfix
  · -- the triangle closes up
    have h5 := H.equiv_can (A ++ B)
    have e1 : FreeGroup.mk (A ++ B) =
        FreeGroup.mk (A' ++ (N₁ ++ (FreeGroup.invRev K₂ ++ FreeGroup.invRev B''))) := by
      rw [← c2]; exact FreeGroup.reduce.self.symm
    unfold Equiv at h5 ⊢
    rw [e1, c3] at h5
    have h6 := (N_normal i).conj_mem _ ((D.N n i).inv_mem h5) (FreeGroup.mk A')⁻¹
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk] at h6 ⊢
    convert h6 using 1
    group
  · rw [c1]; simp only [List.append_assoc]
  · rw [c2]; simp only [List.append_assoc]
  · rw [c3]; simp only [List.append_assoc]

/- **IH 12 from its new side**, IH 9 and the product property. -/
theorem Basic.prefix_of_newSide (H : D.Basic n i) (hi : i ≠ 1) (hP : D.ProductProperty i)
    (hnt : ∀ A ∈ D.Can i, ∀ u, u <:+: A → u ≠ [] → FreeGroup.mk u ∉ D.N n i)
    (hnew : ∀ A ∈ D.Can i, ∀ A₁, A₁ <+: A → ∃ A₁' M₁ M₃, D.FreeModRank τ i M₃ ∧
      A₁ = A₁' ++ M₁ ∧ D.can i A₁ = A₁' ++ M₃) :
    ∀ A ∈ D.Can i, ∀ A₁, A₁ <+: A → ∃ A₁' D₁ D₃,
      D.CanTriangle n i D₁ [] D₃ ∧ A₁ = A₁' ++ D₁ ∧ D.can i A₁ = A₁' ++ D₃ := by
  intro A hA A₁ hA₁
  obtain ⟨A₁', M₁, M₃, hM₃, h1, h2⟩ := hnew A hA A₁ hA₁
  obtain ⟨A₂, rfl⟩ := hA₁
  set E := D.can i A₁ with hE
  have hEm : E ∈ D.Can i := H.can_mem _
  have hEq : D.Equiv n i E A₁ := H.equiv_can A₁
  -- a word equal to `A₁` in both `E` and `A` differs from it by a factor that is trivial
  have htriv : ∀ {Z W V : Word}, W ∈ D.Can i → W = V ++ Z → Z <:+: W → D.Equiv n i (V ++ Z) V →
      Z = [] := by
    intro Z W V hW _ hZ hVZ
    by_contra hne
    refine hnt W hW Z hZ hne ?_
    unfold Equiv at hVZ
    have h3 := (N_normal i).conj_mem _ hVZ (FreeGroup.mk V)⁻¹
    simp only [← FreeGroup.mul_mk] at h3
    convert h3 using 1
    group
  obtain ⟨P', P'', X, D₁, D₂, D₃, htri, a1, a2, a3, a4⟩ :=
    H.triangle_of_product hi hP _ (H.inv_mem hEm) _ hA
  have a1' : E = FreeGroup.invRev X ++ (FreeGroup.invRev D₁ ++ FreeGroup.invRev P') := by
    have := congrArg FreeGroup.invRev a1
    rw [FreeGroup.invRev_invRev] at this
    rw [this]; simp only [FreeGroup.invRev_append]
  -- `A₁'` lies in `X⁻¹`
  have hX : A₁'.length ≤ X.length := by
    have := length_le_of_common_suffix (A := FreeGroup.invRev E) (B := A₁ ++ A₂) (X := X)
      (Y := FreeGroup.invRev A₁') (A₀ := P' ++ D₁) (B₀ := D₂ ++ P'') (C₁ := FreeGroup.invRev M₃)
      (C₂ := M₁ ++ A₂) (by rw [a3]; simp only [List.append_assoc]) a1
      (by rw [a2, List.append_assoc]) (by rw [h2, FreeGroup.invRev_append])
      (by rw [FreeGroup.invRev_invRev, h1, List.append_assoc])
    rwa [FreeGroup.invRev_length] at this
  rcases le_total A₁.length X.length with hle | hle
  · -- `A₁` is a prefix of `E`, so it is `E`
    obtain ⟨Z, hZ⟩ : A₁ <+: E := by
      refine List.IsPrefix.trans (l₂ := FreeGroup.invRev X) ?_ (a1' ▸ List.prefix_append _ _)
      refine List.prefix_of_prefix_length_le (l₃ := A₁ ++ A₂) (List.prefix_append _ _) ?_
        (by rwa [FreeGroup.invRev_length])
      rw [a2, List.append_assoc]; exact List.prefix_append _ _
    obtain rfl : Z = [] := htriv hEm hZ.symm ⟨A₁, [], by simp [hZ]⟩ (hZ ▸ hEq)
    refine ⟨A₁, [], [], ⟨?_, ?_, ?_, equiv_of_mk_eq rfl, fun h => absurd h hi⟩, by simp,
      by rw [← hZ]⟩ <;>
      exact hM₃.infix List.nil_infix
  · obtain ⟨N₁, hN₁⟩ : FreeGroup.invRev X <+: A₁ := by
      refine List.prefix_of_prefix_length_le (l₃ := A₁ ++ A₂) ?_ (List.prefix_append _ _)
        (by rwa [FreeGroup.invRev_length])
      rw [a2, List.append_assoc]; exact List.prefix_append _ _
    -- `P''` lies in `A₂`
    have hP'' : P''.length ≤ A₂.length := by
      by_contra hc
      push Not at hc
      have hsuf : A₂ <:+ P'' := List.suffix_of_suffix_length_le (l₃ := A₁ ++ A₂)
        (List.suffix_append _ _) (a2 ▸ List.suffix_append _ _) hc.le
      obtain ⟨Z, rfl⟩ := hsuf
      have hG : D.can i (FreeGroup.invRev E ++ (A₁ ++ A₂)) ∈ D.Can i := H.can_mem _
      have h3 : D.Equiv n i (P' ++ D₃ ++ (Z ++ A₂)) A₂ := by
        rw [← a4]
        refine equiv_trans (H.equiv_can _) ?_
        unfold Equiv at hEq ⊢
        have h4 := (N_normal i).conj_mem _ ((D.N n i).inv_mem hEq) (FreeGroup.mk E)⁻¹
        simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk] at h4 ⊢
        convert h4 using 1
        group
      have hne : P' ++ D₃ ++ Z ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp only [List.length_append, List.length_nil] at this hc
        omega
      refine hnt _ hG (P' ++ D₃ ++ Z) ⟨[], A₂, by rw [a4]; simp only [List.nil_append,
        List.append_assoc]⟩ hne ?_
      unfold Equiv at h3
      rw [← List.append_assoc, ← FreeGroup.mul_mk, mul_inv_cancel_right] at h3
      exact h3
    have lA := congrArg List.length a2
    have lN := congrArg List.length hN₁
    simp only [List.length_append, FreeGroup.invRev_length] at lA lN
    have hN₁D : N₁ <+: D₂ := by
      refine List.prefix_of_prefix_length_le (l₃ := D₂ ++ P'') ⟨A₂, ?_⟩ (List.prefix_append _ _)
        (by omega)
      refine List.append_cancel_left (as := FreeGroup.invRev X) ?_
      rw [← List.append_assoc, hN₁, a2, List.append_assoc]
    -- the new side
    obtain ⟨N₃, hN₃, hEN⟩ : ∃ N₃, N₃ <:+ M₃ ∧ E = FreeGroup.invRev X ++ N₃ := by
      refine ⟨_, ?_, a1'⟩
      refine List.suffix_of_suffix_length_le (l₃ := E) (a1' ▸ List.suffix_append _ _)
        (h2 ▸ List.suffix_append _ _) ?_
      have l1 := congrArg List.length a1'
      have l2 := congrArg List.length h2
      simp only [List.length_append, FreeGroup.invRev_length] at l1 l2 ⊢
      omega
    refine ⟨FreeGroup.invRev X, N₁, N₃, ⟨htri.2.1.infix hN₁D.isInfix, hM₃.infix List.nil_infix,
      hM₃.infix hN₃.isInfix, ?_, fun h => absurd h hi⟩, hN₁.symm, hEN⟩
    rw [List.append_nil]
    rw [← hN₁, hEN] at hEq
    unfold Equiv at hEq ⊢
    have h4 := (N_normal i).conj_mem _ ((D.N n i).inv_mem hEq) (FreeGroup.mk (FreeGroup.invRev X))⁻¹
    simp only [← FreeGroup.mul_mk] at h4
    convert h4 using 1
    group

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
