/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.StableGen
public import MathlibExt.Topology.Annulus.Internal.IsometryForms
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Isometric embeddings of hyperbolic modules

Orthogonal embeddings add up, a surjective embedding is an isometry, and an isometry that fixes a
hyperbolic summand is the sum of the identity and an isometry of the complements.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N M' N' L K P : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup M']
  [AddCommGroup N'] [AddCommGroup L] [AddCommGroup K] [AddCommGroup P] {A : Geo X M} {B : Geo X N}
    {A' : Geo X M'}
  {B' : Geo X N'} {C : Geo X L} {D : Geo X P} {ε : ℤ} {hε : ε * ε = 1}

-- The map of double modules that is given by the same map on both factors.
@[nolint docBlame]
noncomputable def BHom.dbl (f : BHom A B) : BHom (A.prod A) (B.prod B) := BHom.blocks f 0 0 f

-- The value of the doubled map.
@[simp] theorem BHom.dbl_apply (f : BHom A B) (x : M × M) : f.dbl x = (f x.1, f x.2) := by
    simp [BHom.dbl]

-- The adjoint of the doubled map.
@[simp] theorem BHom.star_dbl (f : BHom A B) : f.dbl.star = f.star.dbl := by simp [BHom.dbl]

-- The value of the symmetrised hyperbolic form.
theorem lam_hyp_apply (x : M × M) : lam ε (hyp A) x = (x.2, ε • x.1) := by
  rw [lam_apply, hyp_apply, star_hyp_apply]
  refine Prod.ext ?_ ?_
  · change x.2 + ε • (0 : M) = x.2
    simp
  · change 0 + ε • x.1 = ε • x.1
    simp

-- The symmetrised hyperbolic form commutes with doubled maps.
theorem lam_hyp_dbl (f : BHom A B) (x : M × M) : lam ε (hyp B)
    (f.dbl x) = f.dbl (lam ε (hyp A) x) := by
  simp only [lam_hyp_apply, BHom.dbl_apply, BHom.map_zsmul]

-- The doubled map of an isometric embedding preserves the hyperbolic form.
theorem pull_dbl_hyp {f : BHom A B} (h : ∀ x, f.star (f x) = x) : pull f.dbl (hyp B) = hyp A :=
    BHom.ext fun x => by
  rw [pull_apply, hyp_apply, hyp_apply, BHom.star_dbl, BHom.dbl_apply, BHom.dbl_apply]
  simp [h]

-- The symmetrised form is preserved.
theorem HIso.lam_f (hε : ε * ε = 1) (U : HIso ε A B) (x : M × M) :
    lam ε (hyp B) (U.f x) = U.g.star (lam ε (hyp A) x) := by
  have h1 := congrArg (fun F : BHom (A.prod A) (A.prod A) => F x) (U.isom.lam_eq hε)
  beta_reduce at h1
  rw [lam_pull, pull_apply] at h1
  rw [← h1, BHom.star_inv U.f_g]

-- The inverse of an isometry in terms of the adjoint.
theorem HIso.lam_g (hε : ε * ε = 1) (U : HIso ε A B) (x : N × N) :
    lam ε (hyp A) (U.g x) = U.f.star (lam ε (hyp B) x) := U.inv.lam_f hε x

-- A surjective embedding is an isometry.
theorem exists_hiso_of_surjective (hε : ε * ε = 1) (f : BHom (A.prod A) (B.prod B))
    (hf : QEq ε (hyp A) (pull f (hyp B))) (hs : ∀ y, ∃ x, f x = y) : ∃ U : HIso ε A B, U.f = f := by
  obtain ⟨ν, -, h2⟩ := isNonsing_hyp hε A
  have h3 : ∀ x, ν (f.star (lam ε (hyp B) (f x))) = x := fun x => by
    have h1 := congrArg (fun F : BHom (A.prod A) (A.prod A) => F x) (hf.lam_eq hε)
    beta_reduce at h1
    rw [lam_pull, pull_apply] at h1
    rw [h1, h2]
  exact ⟨⟨f, ν.comp (f.star.comp (lam ε (hyp B))), fun y => by
    obtain ⟨x, rfl⟩ := hs y
    simp only [BHom.comp_apply, h3], h3, hf⟩, rfl⟩

-- Orthogonal embeddings add up.
theorem qeq_sum {G : Type} [AddCommGroup G] {Γ : Geo X G} {θ : BHom Γ Γ}
    {θ₁ : BHom A A}
    {θ₂ : BHom B B} {f₁ : BHom A Γ} {f₂ : BHom B Γ} (h1 : QEq ε θ₁ (pull f₁ θ))
    (h2 : QEq ε θ₂ (pull f₂ θ))
    (h12 : ∀ x, f₂.star (lam ε θ (f₁ x)) = 0) :
    QEq ε (osum θ₁ θ₂) (pull (f₁.comp (BHom.fst A B) + f₂.comp (BHom.snd A B)) θ) := by
  obtain ⟨χ₁, h1⟩ := h1
  obtain ⟨χ₂, h2⟩ := h2
  have hstar : ∀ y, (f₁.comp (BHom.fst A B) + f₂.comp (BHom.snd A B)).star y =
      (f₁.star y, f₂.star y) := fun y => by
    simp
  refine qeq_prod (χ := BHom.blocks χ₁ (f₁.star.comp (θ.comp f₂)) 0 χ₂) (fun x => ?_) fun x => ?_
  · have h3 := h1 x.1
    rw [pull_apply] at h3
    rw [pull_apply, hstar]
    simp only [BHom.add_apply, BHom.comp_apply, BHom.fst_apply, BHom.snd_apply, BHom.map_add, h3,
      osum_apply, BHom.blocks_apply, BHom.star_blocks, BHom.star_zero, BHom.zero_apply, add_zero]
    abel
  · have h3 := h2 x.2
    have h4 := h12 x.1
    rw [pull_apply] at h3
    rw [lam_apply, BHom.map_add, BHom.map_zsmul] at h4
    rw [pull_apply, hstar]
    simp only [BHom.add_apply, BHom.comp_apply, BHom.fst_apply, BHom.snd_apply, BHom.map_add, h3,
      osum_apply, BHom.blocks_apply, BHom.star_blocks, BHom.zero_apply, zero_add, BHom.star_comp,
      BHom.star_star]
    linear_combination (norm := module) h4

-- A summand of a nonsingular form that is the image of a self-adjoint idempotent is nonsingular.
theorem IsNonsing.of_summand {θ : BHom B B} (hθ : IsNonsing ε θ) (J : BHom A B) (J' : BHom B A)
    (h1 : ∀ x, J' (J x) = x) (h2 : ∀ y, lam ε θ (J (J' y)) = J'.star (J.star (lam ε θ y))) :
    IsNonsing ε (pull J θ) := by
  obtain ⟨ν, h3, h4⟩ := hθ
  refine ⟨J'.comp (ν.comp J'.star), fun x => ?_, fun x => ?_⟩
  · rw [lam_pull, pull_apply, BHom.comp_apply, BHom.comp_apply, h2, h3]
    have h5 : ∀ z, J.star (J'.star z) = z := fun z => BHom.star_inv (u := J') (u' := J) h1 z
    rw [h5, h5]
  · rw [lam_pull, pull_apply, BHom.comp_apply, BHom.comp_apply, ← h2, h4, h1, h1]

-- An isometry that fixes a hyperbolic summand is the sum of the identity and an isometry.
theorem HIso.exists_split (hε : ε * ε = 1) (V : HIso (-ε) (C.prod A) (C.prod B))
    (hV : ∀ x : L × L, V.f ((x.1, 0), (x.2, 0)) = ((x.1, 0), (x.2, 0))) :
    ∃ W : HIso (-ε) A B, V = (HIso.id C).osum W := by
  -- the complement is preserved
  have key : ∀ {M₁ N₁ : Type} [AddCommGroup M₁] [AddCommGroup N₁] {A₁ : Geo X M₁} {B₁ : Geo X N₁}
      (V : HIso (-ε) (C.prod A₁) (C.prod B₁)),
        (∀ x : L × L, V.f ((x.1, 0), (x.2, 0)) = ((x.1, 0), (x.2, 0))) →
        ∀ y : M₁ × M₁, (V.f ((0, y.1), (0, y.2))).1.1 = 0 ∧ (V.f ((0, y.1), (0, y.2))).2.1 = 0 := by
    intro M₁ N₁ _ _ A₁ B₁ V hV y
    have h1 : ∀ x : L × L, C.dot (V.f ((0, y.1), (0, y.2))).2.1 x.1 -
        ε * C.dot (V.f ((0, y.1), (0, y.2))).1.1 x.2 = 0 := fun x => by
      have h2 := V.hb_f hε ((0, y.1), (0, y.2)) ((x.1, 0), (x.2, 0))
      rw [hV, hb, hb, Geo.dot_prod, Geo.dot_prod, Geo.dot_prod, Geo.dot_prod] at h2
      simpa using h2
    refine ⟨C.ext_dot fun z => ?_, C.ext_dot fun z => ?_⟩
    · have h2 := h1 (0, z)
      simp only [map_zero, zero_sub, neg_eq_zero] at h2
      have h3 := congrArg (ε * ·) h2
      simp only [← mul_assoc, hε, one_mul, mul_zero] at h3
      rw [h3, map_zero, LinearMap.zero_apply]
    · have h2 := h1 (z, 0)
      simp only [map_zero, mul_zero, sub_zero] at h2
      rw [h2, map_zero, LinearMap.zero_apply]
  have hV' : ∀ x : L × L, V.inv.f ((x.1, 0), (x.2, 0)) = ((x.1, 0), (x.2, 0)) := fun x => by
    conv_lhs => rw [← hV]
    exact V.g_f _
  let iA := (BHom.inr C A).dbl
  let iB := (BHom.inr C B).dbl
  have hiA : ∀ y, iA y = ((0, y.1), (0, y.2)) := fun y => by simp [iA]
  have hiB : ∀ y, iB y = ((0, y.1), (0, y.2)) := fun y => by simp [iB]
  have hsA : ∀ x, iA.star x = (x.1.2, x.2.2) := fun x => by simp [iA]
  have hsB : ∀ x, iB.star x = (x.1.2, x.2.2) := fun x => by simp [iB]
  let f := iB.star.comp (V.f.comp iA)
  let g := iA.star.comp (V.g.comp iB)
  have hf : ∀ y, V.f (iA y) = iB (f y) := fun y => by
    have h1 := key V hV y
    change _ = iB (iB.star (V.f (iA y)))
    rw [hsB, hiB, hiA]
    exact Prod.ext (Prod.ext h1.1 rfl) (Prod.ext h1.2 rfl)
  have hg : ∀ y, V.g (iB y) = iA (g y) := fun y => by
    have h1 := key V.inv hV' y
    change _ = iA (iA.star (V.g (iB y)))
    rw [hsA, hiA, hiB]
    exact Prod.ext (Prod.ext h1.1 rfl) (Prod.ext h1.2 rfl)
  have hAA : ∀ y, iA.star (iA y) = y := fun y => by rw [hiA, hsA]
  have hBB : ∀ y, iB.star (iB y) = y := fun y => by rw [hiB, hsB]
  have hisom : QEq (-ε) (hyp A) (pull f (hyp B)) := by
    have h1 := V.isom.pull iA
    rw [pull_pull, show V.f.comp iA = iB.comp f from BHom.ext hf, ← pull_pull,
      pull_dbl_hyp (fun x => rfl),
      pull_dbl_hyp (fun x => rfl)] at h1
    exact h1
  refine ⟨⟨f, g, fun y => ?_, fun y => ?_, hisom⟩, HIso.ext_f fun x => ?_⟩
  · rw [← hBB (f (g y)), ← hf, ← hg, V.f_g, hBB]
  · rw [← hAA (g (f y)), ← hg, ← hf, V.g_f, hAA]
  · have h1 : x = ((x.1.1, 0), (x.2.1, 0)) + iA (x.1.2, x.2.2) := by
      rw [hiA]
      simp
    rw [HIso.osum_f]
    conv_lhs => rw [h1, BHom.map_add, hV (x.1.1, x.2.1), hf, hiB]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact add_zero _
    · exact zero_add _
    · exact add_zero _
    · exact zero_add _

end MathlibExt.Topology.Annulus.Internal
