/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.ReachIff
public import MathlibExt.Topology.Annulus.Internal.GlueAug
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Inverses and sums of isometries of hyperbolic modules

Isometries of hyperbolic modules have inverses and orthogonal sums, and forms and pull-backs are
compatible with them.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N M' N' L : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup M']
  [AddCommGroup N'] [AddCommGroup L] {A : Geo X M} {B : Geo X N} {A' : Geo X M'} {B' : Geo X N'}
    {C : Geo X L} {ε : ℤ}

-- An isometry is determined by its underlying map.
theorem HIso.ext_f {V W : HIso ε A B} (h : ∀ x, V.f x = W.f x) : V = W := by
  obtain ⟨f, g, h1, h2, h3⟩ := V
  obtain ⟨f', g', h1', h2', h3'⟩ := W
  obtain rfl : f = f' := BHom.ext h
  obtain rfl : g = g' := BHom.ext fun x => by
    conv_lhs => rw [← h1' x, h2]
  rfl

-- Two isometries with the same inverse are equal.
theorem HIso.ext_g {V W : HIso ε A B} (h : ∀ x, V.g x = W.g x) : V = W :=
  HIso.ext_f fun x => by
    conv_lhs => rw [← W.g_f x, ← h, V.f_g]

-- The pull-back along the identity.
theorem pull_id (θ : BHom A A) : pull (BHom.id A) θ = θ := rfl

-- The inverse isometry.
@[nolint docBlame]
noncomputable def HIso.inv (U : HIso ε A B) : HIso ε B A where
  f := U.g
  g := U.f
  f_g := U.g_f
  g_f := U.f_g
  isom := by
    have h := (U.isom.pull U.g).symm
    rw [pull_pull, show U.f.comp U.g = BHom.id _ from BHom.ext U.f_g, pull_id] at h
    exact h

-- The identity is a right unit for the composition of isometries.
theorem HIso.comp_id (U : HIso ε A B) : U.comp (HIso.id A) = U := HIso.ext_f fun _ => rfl

-- The identity is a left unit for the composition of isometries.
theorem HIso.id_comp (U : HIso ε A B) : (HIso.id B).comp U = U := HIso.ext_f fun _ => rfl

-- The composition of the inverse with an isometry is the identity.
theorem HIso.inv_comp_self (U : HIso ε A B) : U.inv.comp U = HIso.id A := HIso.ext_f U.g_f

-- Equivalences of forms add up.
theorem QEq.osum {θ₁ θ₁' : BHom A A} {θ₂ θ₂' : BHom B B} (h₁ : QEq ε θ₁ θ₁') (h₂ : QEq ε θ₂ θ₂') :
    QEq ε (osum θ₁ θ₂) (osum θ₁' θ₂') := by
  obtain ⟨χ, h1⟩ := h₁
  obtain ⟨χ', h2⟩ := h₂
  exact qeq_prod (χ := Internal.osum χ χ') (fun x => by simp [h1]) fun x => by simp [h2]

-- The hyperbolic form of a direct sum is the orthogonal sum, after an exchange of factors.
theorem pull_swap4_hyp (B : Geo X N) (B' : Geo X N') :
    pull (swap4 B B B' B') (hyp (B.prod B')) = osum (hyp B) (hyp B') := by
  refine BHom.ext fun x => ?_
  rw [pull_apply, swap4_apply, hyp_apply, star_swap4_apply, osum_apply, hyp_apply, hyp_apply]
  rfl

-- The orthogonal sum of two hyperbolic forms is the hyperbolic form of the direct sum, after an
-- exchange of factors.
theorem pull_swap4_osum (A : Geo X M) (A' : Geo X M') :
    pull (swap4 A A' A A') (osum (hyp A) (hyp A')) = hyp (A.prod A') := by
  refine BHom.ext fun x => ?_
  rw [pull_apply, swap4_apply, osum_apply, hyp_apply, hyp_apply, star_swap4_apply, hyp_apply]
  rfl

-- The pull-back of an orthogonal sum along a diagonal map.
theorem pull_osum (f : BHom A B) (f' : BHom A' B') (θ : BHom B B) (θ' : BHom B' B') :
    pull (BHom.blocks f 0 0 f') (osum θ θ') = osum (pull f θ) (pull f' θ') :=
  BHom.ext fun x => by simp

-- The orthogonal sum of two isometries.
@[nolint docBlame]
noncomputable def HIso.osum (U : HIso ε A B) (U' : HIso ε A' B') : HIso ε (A.prod A')
    (B.prod B') where
  f := (swap4 B B B' B').comp ((BHom.blocks U.f 0 0 U'.f).comp (swap4 A A' A A'))
  g := (swap4 A A A' A').comp ((BHom.blocks U.g 0 0 U'.g).comp (swap4 B B' B B'))
  f_g x := by
    simp only [BHom.comp_apply, swap4_apply, BHom.blocks_apply, BHom.zero_apply, add_zero, zero_add,
      Prod.mk.eta, U.f_g, U'.f_g]
  g_f x := by
    simp only [BHom.comp_apply, swap4_apply, BHom.blocks_apply, BHom.zero_apply, add_zero, zero_add,
      Prod.mk.eta, U.g_f, U'.g_f]
  isom := by
    have h := (U.isom.osum U'.isom).pull (swap4 A A' A A')
    rwa [pull_swap4_osum, ← pull_osum, ← pull_swap4_hyp, pull_pull, pull_pull] at h

-- The value of the orthogonal sum of two isometries.
theorem HIso.osum_f (U : HIso ε A B) (U' : HIso ε A' B') (x : (M × M') × (M × M')) :
    (U.osum U').f x = (((U.f (x.1.1, x.2.1)).1, (U'.f (x.1.2, x.2.2)).1), ((U.f (x.1.1, x.2.1)).2,
      (U'.f (x.1.2, x.2.2)).2)) := by
  simp only [HIso.osum, BHom.comp_apply, swap4_apply, BHom.blocks_apply, BHom.zero_apply, add_zero,
    zero_add]

-- The value of the inverse of the orthogonal sum of two isometries.
theorem HIso.osum_g (U : HIso ε A B) (U' : HIso ε A' B') (x : (N × N') × (N × N')) :
    (U.osum U').g x = (((U.g (x.1.1, x.2.1)).1, (U'.g (x.1.2, x.2.2)).1), ((U.g (x.1.1, x.2.1)).2,
      (U'.g (x.1.2, x.2.2)).2)) := by
  simp only [HIso.osum, BHom.comp_apply, swap4_apply, BHom.blocks_apply, BHom.zero_apply, add_zero,
    zero_add]

-- The composition of orthogonal sums of isometries.
theorem HIso.osum_comp {L' : Type} [AddCommGroup L'] {C' : Geo X L'} (V : HIso ε B C)
    (U : HIso ε A B)
    (V' : HIso ε B' C') (U' : HIso ε A' B') : (V.osum V').comp (U.osum U') = (V.comp U).osum
    (V'.comp U') :=
  HIso.ext_f fun x => by
    change (V.osum V').f ((U.osum U').f x) = _
    rw [HIso.osum_f, HIso.osum_f, HIso.osum_f]
    rfl

-- The orthogonal sum of two identities is the identity.
theorem HIso.id_osum_id : (HIso.id A : HIso ε A A).osum (HIso.id A') = HIso.id (A.prod A') :=
  HIso.ext_f fun x => by
    rw [HIso.osum_f]
    rfl

end MathlibExt.Topology.Annulus.Internal
