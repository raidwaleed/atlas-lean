/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.StableGen
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# The swindle for isometries

Isometries of hyperbolic modules over a half space are stably products of generators.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A : Geo X M} {B : Geo X N} {ε : ℤ}
  {P : ℕ × A.ι → X} {Q : ℕ × B.ι → X}

variable (hP : LocallyFiniteFamily P) (hQ : LocallyFiniteFamily Q)
  (hPQ : ∀ n i k, dist (P (n, i)) (Q (n, k)) ≤ dist (A.pos i) (B.pos k))

/-- The same map of double modules on all copies. -/
private noncomputable def BHom.copies₂ (F : BHom (A.prod A) (B.prod B)) :
    BHom ((A.copies P hP).prod (A.copies P hP)) ((B.copies Q hQ).prod (B.copies Q hQ)) :=
  BHom.blocks (((BHom.fst B B).comp (F.comp (BHom.inl A A))).diag₂ hP hQ hPQ)
    (((BHom.fst B B).comp (F.comp (BHom.inr A A))).diag₂ hP hQ hPQ)
    (((BHom.snd B B).comp (F.comp (BHom.inl A A))).diag₂ hP hQ hPQ)
    (((BHom.snd B B).comp (F.comp (BHom.inr A A))).diag₂ hP hQ hPQ)

private theorem BHom.copies₂_fst (F : BHom (A.prod A) (B.prod B)) (x : (ℕ →₀ M) × (ℕ →₀ M))
    (n : ℕ) :
    (F.copies₂ hP hQ hPQ x).1 n = (F (x.1 n, x.2 n)).1 := by
  have h : (x.1 n, x.2 n) = (x.1 n, 0) + (0, x.2 n) := by simp
  rw [h, BHom.map_add, BHom.copies₂, BHom.blocks_apply]
  rfl

private theorem BHom.copies₂_snd (F : BHom (A.prod A) (B.prod B)) (x : (ℕ →₀ M) × (ℕ →₀ M))
    (n : ℕ) :
    (F.copies₂ hP hQ hPQ x).2 n = (F (x.1 n, x.2 n)).2 := by
  have h : (x.1 n, x.2 n) = (x.1 n, 0) + (0, x.2 n) := by simp
  rw [h, BHom.map_add, BHom.copies₂, BHom.blocks_apply]
  rfl

private theorem BHom.star_copies₂_fst (F : BHom (A.prod A) (B.prod B)) (x : (ℕ →₀ N) × (ℕ →₀ N))
    (n : ℕ) :
    ((F.copies₂ hP hQ hPQ).star x).1 n = (F.star (x.1 n, x.2 n)).1 := by
  have h : (x.1 n, x.2 n) = (x.1 n, 0) + (0, x.2 n) := by simp
  rw [h, BHom.map_add, BHom.copies₂, BHom.star_blocks, BHom.blocks_apply]
  rfl

private theorem BHom.star_copies₂_snd (F : BHom (A.prod A) (B.prod B)) (x : (ℕ →₀ N) × (ℕ →₀ N))
    (n : ℕ) :
    ((F.copies₂ hP hQ hPQ).star x).2 n = (F.star (x.1 n, x.2 n)).2 := by
  have h : (x.1 n, x.2 n) = (x.1 n, 0) + (0, x.2 n) := by simp
  rw [h, BHom.map_add, BHom.copies₂, BHom.star_blocks, BHom.blocks_apply]
  rfl

/-- The same isometry on all copies. -/
private noncomputable def HIso.copies (hPP : ∀ n i k, dist (P (n, i)) (P (n, k)) ≤ dist (A.pos i)
    (A.pos k))
    (hQP : ∀ n i k, dist (Q (n, i)) (P (n, k)) ≤ dist (B.pos i) (A.pos k)) (U : HIso ε A B) :
    HIso ε (A.copies P hP) (B.copies Q hQ) where
  f := U.f.copies₂ hP hQ hPQ
  g := U.g.copies₂ hQ hP hQP
  f_g x := by
    refine Prod.ext (Finsupp.ext fun n => ?_) (Finsupp.ext fun n => ?_)
    · rw [BHom.copies₂_fst, BHom.copies₂_fst, BHom.copies₂_snd, Prod.mk.eta, U.f_g]
    · rw [BHom.copies₂_snd, BHom.copies₂_fst, BHom.copies₂_snd, Prod.mk.eta, U.f_g]
  g_f x := by
    refine Prod.ext (Finsupp.ext fun n => ?_) (Finsupp.ext fun n => ?_)
    · rw [BHom.copies₂_fst, BHom.copies₂_fst, BHom.copies₂_snd, Prod.mk.eta, U.g_f]
    · rw [BHom.copies₂_snd, BHom.copies₂_fst, BHom.copies₂_snd, Prod.mk.eta, U.g_f]
  isom := by
    obtain ⟨χ, hχ⟩ := U.isom
    refine qeq_prod (χ := χ.copies₂ hP hP hPP) (fun x => Finsupp.ext fun n => ?_) fun x =>
      Finsupp.ext fun n => ?_
    · have h := congrArg Prod.fst (hχ (x.1 n, x.2 n))
      rw [pull_apply, hyp_apply, hyp_apply] at h ⊢
      rw [BHom.star_copies₂_fst, BHom.copies₂_snd]
      refine h.trans ?_
      change x.2 n + (χ (x.1 n, x.2 n)).1 - ε • (χ.star (x.1 n, x.2 n)).1 =
        x.2 n + (χ.copies₂ hP hP hPP x).1 n - ε • ((χ.copies₂ hP hP hPP).star x).1 n
      rw [BHom.star_copies₂_fst, BHom.copies₂_fst]
    · have h := congrArg Prod.snd (hχ (x.1 n, x.2 n))
      rw [pull_apply, hyp_apply, hyp_apply] at h ⊢
      rw [BHom.star_copies₂_snd, BHom.copies₂_snd]
      refine h.trans ?_
      change 0 + (χ (x.1 n, x.2 n)).2 - ε • (χ.star (x.1 n, x.2 n)).2 =
        0 + (χ.copies₂ hP hP hPP x).2 n - ε • ((χ.copies₂ hP hP hPP).star x).2 n
      rw [BHom.star_copies₂_snd, BHom.copies₂_snd]

private theorem HIso.copies_f_fst (hPP : ∀ n i k, dist (P (n, i)) (P (n, k)) ≤ dist (A.pos i)
    (A.pos k))
    (hQP : ∀ n i k, dist (Q (n, i)) (P (n, k)) ≤ dist (B.pos i) (A.pos k)) (U : HIso ε A B)
    (x : (ℕ →₀ M) × (ℕ →₀ M)) (n : ℕ) : ((U.copies hP hQ hPQ hPP hQP).f x).1 n =
    (U.f (x.1 n, x.2 n)).1 :=
  BHom.copies₂_fst _ _ _ _ _ _

private theorem HIso.copies_f_snd (hPP : ∀ n i k, dist (P (n, i)) (P (n, k)) ≤ dist (A.pos i)
    (A.pos k))
    (hQP : ∀ n i k, dist (Q (n, i)) (P (n, k)) ≤ dist (B.pos i) (A.pos k)) (U : HIso ε A B)
    (x : (ℕ →₀ M) × (ℕ →₀ M)) (n : ℕ) : ((U.copies hP hQ hPQ hPP hQP).f x).2 n =
    (U.f (x.1 n, x.2 n)).2 :=
  BHom.copies₂_snd _ _ _ _ _ _

variable {d : ℝ}

private theorem BHom.shift_star_shift (h : IsPush A P d) (f : ℕ →₀ M) : BHom.shift h
    ((BHom.shift h).star f) = f :=
  Finsupp.ext fun n => by
    cases n with
    | zero => rw [BHom.shift_apply_zero, BHom.star_shift_apply]
    | succ n =>
      rw [BHom.shift_apply_succ, BHom.star_shift_apply]
      rfl

private theorem BHom.star_shift_shift (h : IsPush A P d) (x : M × (ℕ →₀ M)) : (BHom.shift h).star
    (BHom.shift h x) = x := by
  rw [BHom.star_shift_apply]
  exact Prod.ext (BHom.shift_apply_zero h x) (Finsupp.ext fun n => BHom.shift_apply_succ h x n)

-- The swindle for isometries.
private theorem StGen.of_push {hε : ε * ε = 1} (hP : IsPush A P d) (hQ : IsPush B Q d)
    (hPQ : ∀ n i k, dist (P (n, i)) (Q (n, k)) ≤ dist (A.pos i) (B.pos k))
    (hQP : ∀ n i k, dist (Q (n, i)) (P (n, k)) ≤ dist (B.pos i) (A.pos k)) (U : HIso (-ε) A B) :
    StGen hε U := by
  let V := U.copies hP.lf hQ.lf hPQ hP.layer hQP
  let σA : HIso (-ε) (A.prod (A.copies P hP.lf)) (A.copies P hP.lf) :=
    HIso.hmap (BHom.shift hP) (BHom.shift hP).star (BHom.shift_star_shift hP)
      (BHom.star_shift_shift hP)
  let σB : HIso (-ε) (B.prod (B.copies Q hQ.lf)) (B.copies Q hQ.lf) :=
    HIso.hmap (BHom.shift hQ) (BHom.shift hQ).star (BHom.shift_star_shift hQ)
      (BHom.star_shift_shift hQ)
  have hσA : ∀ x, σA.f x = (BHom.shift hP x.1, BHom.shift hP x.2) :=
    fun x => by simp [σA, HIso.hmap]
  have hσB : ∀ x, σB.f x = (BHom.shift hQ x.1, BHom.shift hQ x.2) :=
    fun x => by simp [σB, HIso.hmap]
  -- one more copy
  have h1 : U.osum V = (σB.inv.comp V).comp σA := by
    have h2 : σB.comp (U.osum V) = V.comp σA := HIso.ext_f fun x => by
      change σB.f ((U.osum V).f x) = V.f (σA.f x)
      rw [hσB, HIso.osum_f, hσA]
      refine Prod.ext (Finsupp.ext fun n => ?_) (Finsupp.ext fun n => ?_)
      · rw [HIso.copies_f_fst]
        cases n with
        | zero => simp only [BHom.shift_apply_zero]
        | succ n =>
          simp only [BHom.shift_apply_succ]
          exact HIso.copies_f_fst _ _ _ _ _ _ _ _
      · rw [HIso.copies_f_snd]
        cases n with
        | zero => simp only [BHom.shift_apply_zero]
        | succ n =>
          simp only [BHom.shift_apply_succ]
          exact HIso.copies_f_snd _ _ _ _ _ _ _ _
    refine HIso.ext_f fun x => ?_
    change _ = σB.g (V.f (σA.f x))
    have h3 := congrArg (fun F : HIso (-ε) _ _ => F.f x) h2
    change σB.f ((U.osum V).f x) = V.f (σA.f x) at h3
    rw [← h3, σB.g_f]
  have h2 : Gen hε (V.osum V.conj) := gen_osum_conj V
  have h3 : Gen hε ((U.osum V).osum V.conj) := by
    have h4 := ((Gen.hmap (BHom.shift hP) (BHom.shift hP).star (BHom.shift_star_shift hP)
      (BHom.star_shift_shift hP) :
      Gen hε σA).osum_id (A.copies P hP.lf)).comp
        (h2.comp ((Gen.hmap (BHom.shift hQ) (BHom.shift hQ).star
        (BHom.shift_star_shift hQ) (BHom.star_shift_shift hQ) : Gen hε σB).inv.osum_id
          (B.copies Q hQ.lf)))
    rw [HIso.osum_comp, HIso.osum_comp, HIso.id_comp, HIso.comp_id] at h4
    rw [h1]
    exact h4
  have h4 := h3.assoc.comp (h2.inv.id_osum B)
  rw [HIso.osum_comp, HIso.id_comp, HIso.inv_comp_self] at h4
  exact ⟨_, _, _, h4⟩

-- Isometries over a half space are stably products of generators.
theorem StGen.of_halfSpace {hε : ε * ε = 1} {A : Geo (X × ℝ) M} {B : Geo (X × ℝ) N} {s c : ℝ}
    (hs : s = 1 ∨ s = -1)
    (hA : ∀ i, c ≤ s * (A.pos i).2) (hB : ∀ i, c ≤ s * (B.pos i).2) (U : HIso (-ε) A B) :
    StGen hε U := by
  refine StGen.of_push (isPush_pushPos hs hA) (isPush_pushPos hs hB) (fun n i k => ?_) (fun n i k =>
    ?_) U <;>
  · simp only [pushPos, Prod.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]
    exact le_rfl

end MathlibExt.Topology.Annulus.Internal
