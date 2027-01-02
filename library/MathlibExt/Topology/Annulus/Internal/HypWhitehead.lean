/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.GenIso
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# A Whitehead lemma for isometries of hyperbolic modules

The sum of an isometry and its conjugate by the sign change of the second lagrangian is a product of
generators.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N M' N' L K : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup M']
  [AddCommGroup N'] [AddCommGroup L] [AddCommGroup K] {A : Geo X M} {B : Geo X N} {A' : Geo X M'}
    {B' : Geo X N'}
  {C : Geo X L} {ε : ℤ} {hε : ε * ε = 1}

-- The exchange of two summands.
@[nolint docBlame]
noncomputable def HIso.flip (A : Geo X M) (B : Geo X N) : HIso ε (A.prod B) (B.prod A) :=
  HIso.hmap (BHom.blocks 0 (BHom.id B) (BHom.id A) 0) (BHom.blocks 0 (BHom.id A) (BHom.id B) 0)
    (fun x => by simp)
    fun x => by simp

-- The value of the exchange of two summands.
theorem HIso.flip_f (x : (M × N) × (M × N)) :
    (HIso.flip A B : HIso ε _ _).f x = ((x.1.2, x.1.1), (x.2.2, x.2.1)) := by
  simp [HIso.flip, HIso.hmap]

-- The exchange of two summands is a product of generators.
theorem Gen.flip (A : Geo X M) (B : Geo X N) : Gen hε (HIso.flip A B) := Gen.hmap _ _ _ _

private theorem Gen.osum_comm {U : HIso (-ε) A B} {U' : HIso (-ε) A' B'} (h : Gen hε (U.osum U')) :
    Gen hε (U'.osum U) := by
  have h1 : U'.osum U = ((HIso.flip B B').comp (U.osum U')).comp (HIso.flip A' A) :=
      HIso.ext_f fun x => by
    change _ = (HIso.flip B B' : HIso (-ε) _ _).f
      ((U.osum U').f ((HIso.flip A' A : HIso (-ε) _ _).f x))
    rw [HIso.flip_f, HIso.osum_f, HIso.osum_f, HIso.flip_f]
  rw [h1]
  exact (Gen.flip A' A).comp (h.comp (Gen.flip B B'))

-- The orthogonal sum of an identity with a product of generators is a product of generators.
theorem Gen.id_osum {G : HIso (-ε) A B} (h : Gen hε G) (Z : Geo X K) :
    Gen hε ((HIso.id Z).osum G) :=
  (h.osum_id Z).osum_comm

-- The sign change of the second lagrangian.
@[nolint docBlame]
noncomputable def signChange (A : Geo X M) : BHom (A.prod A) (A.prod A) :=
    BHom.blocks (BHom.id A) 0 0 (-BHom.id A)

private theorem signChange_apply (x : M × M) : signChange A x = (x.1, -x.2) := by simp [signChange]

-- The sign change is an involution.
theorem signChange_signChange (x : M × M) : signChange A (signChange A x) =
    x := by simp [signChange_apply]

-- The sign change turns the hyperbolic form into its negative.
theorem pull_signChange : pull (signChange A) (hyp A) = -hyp A := BHom.ext fun x => by
  have h : (signChange A).star = signChange A := by simp [signChange]
  rw [pull_apply, h, signChange_apply, hyp_apply, signChange_apply, BHom.neg_apply, hyp_apply]
  simp

-- The negatives of equal quadratic forms are equal.
theorem QEq.neg {θ θ' : BHom A A} (h : QEq ε θ θ') : QEq ε (-θ) (-θ') := by
  obtain ⟨χ, h⟩ := h
  exact ⟨-χ, fun x => by
    simp only [BHom.neg_apply, BHom.star_neg, h]
    module⟩

-- The negative of the negative of a map is the map.
theorem BHom.neg_neg' (f : BHom A B) : - -f = f := BHom.ext fun x => by simp

-- The pull-back of the negative of a form.
theorem pull_neg (U : BHom A B) (θ : BHom B B) : pull U (-θ) = -pull U θ :=
    BHom.ext fun x => by simp

-- The conjugate isometry.
@[nolint docBlame]
noncomputable def HIso.conj (U : HIso ε A B) : HIso ε A B where
  f := (signChange B).comp (U.f.comp (signChange A))
  g := (signChange A).comp (U.g.comp (signChange B))
  f_g x := by simp only [BHom.comp_apply, signChange_signChange, U.f_g]
  g_f x := by simp only [BHom.comp_apply, signChange_signChange, U.g_f]
  isom := by
    have h := (U.isom.pull (signChange A)).neg
    rwa [pull_signChange, BHom.neg_neg', pull_pull, ← pull_neg, ← pull_signChange, pull_pull] at h

private theorem HIso.conj_f (U : HIso ε A B) (x : M × M) : U.conj.f x =
    ((U.f (x.1, -x.2)).1, -(U.f (x.1, -x.2)).2) := by
  simp only [HIso.conj, BHom.comp_apply, signChange_apply]

-- The isometry that takes the diagonal lagrangian of the sum of a hyperbolic module and its
-- negative to the first lagrangian.
private theorem exists_diag_iso (hε : ε * ε = 1) (A : Geo X M) :
    ∃ ψ : HIso (-ε) (A.prod A) (A.prod A), Gen hε ψ ∧
    ∀ a α, ψ.f ((a, a), (α, -α)) = ((a, α), 0) := by
  let u : BHom (A.prod A) (A.prod A) := BHom.blocks (BHom.id A) 0 (-BHom.id A) (BHom.id A)
  let u' : BHom (A.prod A) (A.prod A) := BHom.blocks (BHom.id A) 0 (BHom.id A) (BHom.id A)
  have h1 : ∀ x, u (u' x) = x := fun x => by simp [u, u']
  have h2 : ∀ x, u' (u x) = x := fun x => by simp [u, u']
  have h3 : ∀ x, signChange A (signChange A x) = x := signChange_signChange
  refine ⟨((HIso.hmap (signChange A) (signChange A) h3 h3).comp
    ((HIso.id A).osum (HIso.swap hε univ))).comp
    (HIso.hmap u u' h1 h2), (Gen.hmap _ _ _ _).comp
      (((Gen.swap _).id_osum A).comp (Gen.hmap _ _ _ _)), fun a α => ?_⟩
  change (HIso.hmap (signChange A) (signChange A) h3 h3 : HIso (-ε) _ _).f
    (((HIso.id A).osum (HIso.swap hε univ)).f
    ((HIso.hmap u u' h1 h2 : HIso (-ε) _ _).f ((a, a), (α, -α)))) = _
  have h4 : (HIso.hmap u u' h1 h2 : HIso (-ε) _ _).f ((a, a), (α, -α)) = ((a, 0), (0, -α)) := by
    simp [HIso.hmap, u, u']
  have h5 : ((HIso.id A).osum (HIso.swap hε (B := A) univ)).f ((a, 0), (0, -α)) =
      ((a, -α), (0, 0)) := by
    rw [HIso.osum_f]
    simp [HIso.id, HIso.swap, proj_univ]
  rw [h4, h5]
  simp [HIso.hmap, signChange]

-- A Whitehead lemma for isometries.
theorem gen_osum_conj (U : HIso (-ε) A B) : Gen hε (U.osum U.conj) := by
  obtain ⟨ψA, hA, hA'⟩ := exists_diag_iso hε A
  obtain ⟨ψB, hB, hB'⟩ := exists_diag_iso hε B
  let H : HIso (-ε) (A.prod A) (B.prod B) := HIso.hmap U.f U.g U.f_g U.g_f
  have hH : Gen hε H := Gen.hmap _ _ _ _
  let Φ : HIso (-ε) (B.prod B) (B.prod B) := ((ψB.comp (U.osum U.conj)).comp ψA.inv).comp H.inv
  have hΦ : Gen hε Φ := gen_of_fix Φ fun b => by
    change ψB.f ((U.osum U.conj).f (ψA.g (H.g (b, 0)))) = _
    have h1 : H.g (b, 0) = (U.g b, 0) := by simp [H, HIso.hmap]
    have h2 : ψA.g (U.g b, 0) = (((U.g b).1, (U.g b).1), ((U.g b).2, -(U.g b).2)) := by
      rw [← Prod.mk.eta (p := U.g b), ← hA', ψA.g_f]
    rw [h1, h2, HIso.osum_f, HIso.conj_f]
    simp only [neg_neg, Prod.mk.eta, U.f_g]
    exact hB' _ _
  have h1 : U.osum U.conj = ((ψB.inv.comp Φ).comp H).comp ψA := HIso.ext_f fun x => by
    change _ = ψB.g (ψB.f ((U.osum U.conj).f (ψA.g (H.g (H.f (ψA.f x))))))
    rw [ψB.g_f, H.g_f, ψA.g_f]
  rw [h1]
  exact hA.comp (hH.comp (hΦ.comp hB.inv))

end MathlibExt.Topology.Annulus.Internal
