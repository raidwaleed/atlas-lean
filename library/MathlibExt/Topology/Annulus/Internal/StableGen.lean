/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.HypWhitehead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Isometries that are stably products of generators

These isometries are closed under composition, and they are reachable.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N M' N' L K P : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup M']
  [AddCommGroup N'] [AddCommGroup L] [AddCommGroup K] [AddCommGroup P] {A : Geo X M} {B : Geo X N}
    {A' : Geo X M'}
  {B' : Geo X N'} {C : Geo X L} {D : Geo X P} {ε : ℤ} {hε : ε * ε = 1}

-- Associativity of sums.
@[nolint docBlame]
noncomputable def HIso.assoc (A : Geo X M) (B : Geo X N) (C : Geo X L) :
    HIso ε ((A.prod B).prod C) (A.prod (B.prod C)) :=
  HIso.hmap (BHom.blocks (BHom.fst A B) 0 ((BHom.inl B C).comp (BHom.snd A B)) (BHom.inr B C))
    (BHom.blocks (BHom.inl A B) ((BHom.inr A B).comp (BHom.fst B C)) 0 (BHom.snd B C))
      (fun x => by simp)
    fun x => by simp

-- The value of the associativity isometry.
theorem HIso.assoc_f (x : ((M × N) × L) × ((M × N) × L)) :
    (HIso.assoc A B C : HIso ε _ _).f x =
    ((x.1.1.1, (x.1.1.2, x.1.2)), (x.2.1.1, (x.2.1.2, x.2.2))) := by
  simp [HIso.assoc, HIso.hmap]

-- The value of the inverse of the associativity isometry.
theorem HIso.assoc_g (x : (M × (N × L)) × (M × (N × L))) :
    (HIso.assoc A B C : HIso ε _ _).g x =
    (((x.1.1, x.1.2.1), x.1.2.2), ((x.2.1, x.2.2.1), x.2.2.2)) := by
  simp [HIso.assoc, HIso.hmap]

-- The associativity isometry is a product of generators.
theorem Gen.assoc_iso : Gen hε (HIso.assoc A B C) := Gen.hmap _ _ _ _

-- If `(U ⊕ V) ⊕ W` is a product of generators, so is `U ⊕ (V ⊕ W)`.
theorem Gen.assoc {L' : Type} [AddCommGroup L'] {C' : Geo X L'} {U : HIso (-ε) A A'}
    {V : HIso (-ε) B B'}
    {W : HIso (-ε) C C'} (h : Gen hε ((U.osum V).osum W)) : Gen hε (U.osum (V.osum W)) := by
  have h1 : U.osum (V.osum W) = ((HIso.assoc A' B' C').comp ((U.osum V).osum W)).comp
      (HIso.assoc A B C).inv :=
    HIso.ext_f fun x => by
      change _ = (HIso.assoc A' B' C' : HIso (-ε) _ _).f
        (((U.osum V).osum W).f ((HIso.assoc A B C : HIso (-ε) _ _).g x))
      rw [HIso.assoc_g, HIso.osum_f, HIso.osum_f, HIso.osum_f, HIso.osum_f, HIso.assoc_f]
  rw [h1]
  exact Gen.assoc_iso.inv.comp (h.comp Gen.assoc_iso)

-- The isometry is a product of generators after adding an identity.
@[nolint docBlame]
def StGen (hε : ε * ε = 1) (U : HIso (-ε) A B) : Prop :=
  ∃ (K : Type) (_ : AddCommGroup K) (Z : Geo X K), Gen hε (U.osum (HIso.id Z))

-- A product of generators is also a product of generators after stabilisation.
theorem Gen.stGen {U : HIso (-ε) A B} (h : Gen hε U) : StGen hε U := ⟨M, _, A, h.osum_id A⟩

-- Isometries that are products of generators after stabilisation are closed under composition.
theorem StGen.comp {U : HIso (-ε) A B} {V : HIso (-ε) B C} (h : StGen hε U) (h' : StGen hε V) :
    StGen hε (V.comp U) := by
  obtain ⟨K, _, Z, h⟩ := h
  obtain ⟨K', _, Z', h'⟩ := h'
  have h1 := (h.osum_id Z').assoc
  have h2 := (h'.osum_id Z).assoc
  have h3 := ((Gen.flip (hε := hε) Z Z').id_osum B).comp (h2.comp ((Gen.flip Z' Z).id_osum C))
  rw [HIso.id_osum_id, HIso.osum_comp, HIso.osum_comp, HIso.comp_id, HIso.id_comp, HIso.comp_id]
    at h3
  have h4 : (HIso.flip Z' Z : HIso (-ε) _ _).comp (HIso.flip Z Z') = HIso.id _ :=
      HIso.ext_f fun x => by
    change (HIso.flip Z' Z : HIso (-ε) _ _).f ((HIso.flip Z Z' : HIso (-ε) _ _).f x) = _
    rw [HIso.flip_f, HIso.flip_f]
    rfl
  rw [h4] at h3
  rw [HIso.id_osum_id] at h1
  have h5 := h1.comp h3
  rw [HIso.osum_comp, HIso.id_comp] at h5
  exact ⟨K × K', _, Z.prod Z', h5⟩

-- Removing an identity.
private theorem Realises.of_osum_id (hε : ε * ε = 1) {Z : Geo X K} {U : HIso (-ε) A B}
    {T : BHom D D} {π : BHom D (B.prod Z)}
    (h : Realises (U.osum (HIso.id Z)) T π) :
    Realises U (BHom.blocks T ((BHom.snd B Z).comp π).star 0 (0 : BHom Z Z))
      (((BHom.fst B Z).comp π).comp (BHom.fst D Z)) := by
  obtain ⟨h1, Φ, h2⟩ := h
  have hε' : ∀ y : K, ε • ε • y = y := fun y => by rw [smul_smul, hε, one_smul]
  -- the symmetrisation and the port of the new form
  have hlam : ∀ v k, lam ε (BHom.blocks T ((BHom.snd B Z).comp π).star 0 (0 : BHom Z Z)) (v, k) =
      (lam ε T v + π.star (0, k), ε • (π v).2) := fun v k => by
    have h3 : ((BHom.snd B Z).comp π).star k = π.star (0, k) := rfl
    have h4 : (lam ε (BHom.blocks T ((BHom.snd B Z).comp π).star 0 (0 : BHom Z Z)) (v, k)).1 =
        lam ε T v + π.star (0, k) := by
      rw [← h3]
      simp only [lam_apply, BHom.blocks_apply, BHom.star_blocks, BHom.zero_apply, BHom.star_zero,
        add_zero, Prod.fst_add, Prod.smul_fst]
      abel
    have h5 : (lam ε (BHom.blocks T ((BHom.snd B Z).comp π).star 0 (0 : BHom Z Z)) (v, k)).2 = ε •
        (π v).2 := by
      simp only [lam_apply, BHom.blocks_apply, BHom.star_blocks, BHom.zero_apply, BHom.star_zero,
        add_zero, zero_add, Prod.snd_add, Prod.smul_snd, BHom.star_star, BHom.comp_apply,
        BHom.snd_apply]
    exact Prod.ext h4 h5
  have hport : ∀ ξ, (((BHom.fst B Z).comp π).comp (BHom.fst D Z)).star ξ = (π.star (ξ, 0), 0) :=
    fun ξ => rfl
  have hadd : ∀ ξ k, π.star (ξ, k) = π.star (ξ, 0) + π.star (0, k) := fun ξ k => by
    rw [← BHom.map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hneg : ∀ k, π.star (0, -k) = -π.star (0, k) := fun k => by
    rw [← BHom.map_neg]
    simp
  refine ⟨fun ⟨v, k⟩ ξ h3 => ?_, ?_⟩
  · rw [hlam, hport] at h3
    have h4 : lam ε T v = π.star (ξ, -k) := by
      have h5 : lam ε T v + π.star (0, k) = π.star (ξ, 0) := congrArg Prod.fst h3
      rw [hadd, hneg, ← h5]
      abel
    have h5 := h1 v _ h4
    rw [HIso.osum_g] at h5
    exact congrArg Prod.fst h5
  · -- the solution
    let Θ : BHom ((D.prod Z).prod A) (D.prod (B.prod Z)) := Φ.comp (BHom.blocks (BHom.fst D Z) 0
      ((BHom.inr A Z).comp (ε • BHom.snd D Z)) (BHom.inl A Z))
    have hΘ : ∀ w η, Θ (w, η) = Φ (w.1, (η, ε • w.2)) := fun w η => by
      simp [Θ]
    refine ⟨(BHom.inl (D.prod Z) B).comp ((BHom.inl D Z).comp ((BHom.fst D (B.prod Z)).comp Θ) -
        (BHom.inr D Z).comp ((BHom.snd B Z).comp ((BHom.snd D (B.prod Z)).comp Θ))) +
          (BHom.inr (D.prod Z) B).comp ((BHom.fst B Z).comp ((BHom.snd D (B.prod Z)).comp Θ)),
            fun w η => ?_⟩
    obtain ⟨h3, h4⟩ := h2 w.1 (η, ε • w.2)
    rw [← hΘ] at h3 h4
    have h5 : ((BHom.inl (D.prod Z) B).comp ((BHom.inl D Z).comp ((BHom.fst D (B.prod Z)).comp Θ) -
        (BHom.inr D Z).comp ((BHom.snd B Z).comp ((BHom.snd D (B.prod Z)).comp Θ))) +
          (BHom.inr (D.prod Z) B).comp ((BHom.fst B Z).comp ((BHom.snd D (B.prod Z)).comp Θ)))
            (w, η) =
        (((Θ (w, η)).1, -(Θ (w, η)).2.2), (Θ (w, η)).2.1) := by
      simp [BHom.sub_apply]
    rw [HIso.osum_g] at h4
    have h6 : (U.g ((π (Θ (w, η)).1).1, (Θ (w, η)).2.1)).1 = η := congrArg Prod.fst h4
    have h7 : (π (Θ (w, η)).1).2 = ε • w.2 := congrArg Prod.snd h4
    simp only [h5]
    refine ⟨?_, h6⟩
    rw [hlam, hport, h7, hε', hneg]
    refine Prod.ext ?_ ?_
    · have h8 : π.star (Θ (w, η)).2 = π.star ((Θ (w, η)).2.1, 0) + π.star (0, (Θ (w, η)).2.2) :=
        hadd _ _
      rw [h8] at h3
      refine Eq.trans ?_ h3
      simp only [Prod.fst_sub]
      abel
    · simp

-- An isometry is reachable if its orthogonal sum with an identity is reachable.
theorem Reach.of_osum_id (hε : ε * ε = 1) {Z : Geo X K} {U : HIso (-ε) A B}
    (h : Reach (U.osum (HIso.id Z))) : Reach U := by
  obtain ⟨P, _, D, T, π, h⟩ := h
  exact ⟨_, _, _, _, _, h.of_osum_id hε⟩

-- Stable products of generators are reachable.
theorem StGen.reach {U : HIso (-ε) A B} (h : StGen hε U) : Reach U := by
  obtain ⟨K, _, Z, h⟩ := h
  exact h.reach_self.of_osum_id hε

end MathlibExt.Topology.Annulus.Internal
