/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.HypSummand
public import MathlibExt.Topology.Annulus.Internal.WallProjection
public import MathlibExt.Topology.Annulus.Internal.IsometrySwindle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Isometries over a product with the line

If nonsingular forms over `X` are stably hyperbolic and bounded idempotents over `X` are stably
trivial, then isometries of hyperbolic modules over `X × ℝ` are reachable.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix

section General

variable {X : Type} [PseudoMetricSpace X] {M N M' N' L K : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup M']
  [AddCommGroup N'] [AddCommGroup L] [AddCommGroup K] {A : Geo X M} {B : Geo X N} {A' : Geo X M'}
    {B' : Geo X N'}
  {C : Geo X L} {ε : ℤ} {hε : ε * ε = 1}

private theorem Gen.assoc' {L' : Type} [AddCommGroup L'] {C' : Geo X L'} {U : HIso (-ε) A A'}
    {V : HIso (-ε) B B'}
    {W : HIso (-ε) C C'} (h : Gen hε (U.osum (V.osum W))) : Gen hε ((U.osum V).osum W) := by
  have h1 : (U.osum V).osum W = ((HIso.assoc A' B' C').inv.comp (U.osum (V.osum W))).comp
      (HIso.assoc A B C) :=
    HIso.ext_f fun x => by
      change _ = (HIso.assoc A' B' C' : HIso (-ε) _ _).g
        ((U.osum (V.osum W)).f ((HIso.assoc A B C : HIso (-ε) _ _).f x))
      rw [HIso.assoc_f, HIso.osum_f, HIso.osum_f, HIso.osum_f, HIso.osum_f, HIso.assoc_g]
  rw [h1]
  exact Gen.assoc_iso.comp (h.comp Gen.assoc_iso.inv)

private theorem StGen.id_osum {U : HIso (-ε) A B} (h : StGen hε U) (C : Geo X L) :
    StGen hε ((HIso.id C).osum U) := by
  obtain ⟨K, _, Z, h⟩ := h
  exact ⟨K, _, Z, (h.id_osum C).assoc'⟩

/-- The splitting of a module into the parts on a set and its complement, with a further summand. -/
private noncomputable def HIso.part (A : Geo X M) (S : Set A.ι) (Z : Geo X K) :
    HIso ε (A.prod Z) ((A.sub S).prod ((A.sub Sᶜ).prod Z)) :=
  HIso.hmap (BHom.blocks (BHom.incl A S).star 0 ((BHom.inl (A.sub Sᶜ) Z).comp (BHom.incl A Sᶜ).star)
      (BHom.inr (A.sub Sᶜ) Z))
    (BHom.blocks (BHom.incl A S) ((BHom.incl A Sᶜ).comp (BHom.fst (A.sub Sᶜ) Z)) 0
      (BHom.snd (A.sub Sᶜ) Z))
    (fun x => by
      simp only [BHom.blocks_apply, BHom.comp_apply, BHom.zero_apply, add_zero, zero_add,
        BHom.map_add, BHom.star_incl_incl, BHom.star_incl_incl_compl, BHom.star_incl_compl_incl,
        BHom.fst_apply, BHom.snd_apply,
        BHom.inl_apply, BHom.inr_apply, Prod.mk_add_mk, Prod.mk.eta])
    fun x => by
      simp only [BHom.blocks_apply, BHom.comp_apply, BHom.zero_apply, add_zero, zero_add,
        BHom.fst_apply, BHom.snd_apply, BHom.inl_apply, BHom.inr_apply, Prod.mk_add_mk,
        BHom.incl_add_incl, Prod.mk.eta]

private theorem HIso.part_f (S : Set A.ι) (Z : Geo X K) (x : (M × K) × (M × K)) :
    (HIso.part A S Z : HIso ε _ _).f x =
    (((BHom.incl A S).star x.1.1, ((BHom.incl A Sᶜ).star x.1.1, x.1.2)),
      ((BHom.incl A S).star x.2.1, ((BHom.incl A Sᶜ).star x.2.1, x.2.2))) := by
  simp [HIso.part, HIso.hmap]

private theorem HIso.part_g (S : Set A.ι) (Z : Geo X K)
    (x : ((S →₀ ℤ) × ((↥Sᶜ →₀ ℤ) × K)) × ((S →₀ ℤ) × ((↥Sᶜ →₀ ℤ) × K))) :
    (HIso.part A S Z : HIso ε _ _).g x = ((BHom.incl A S x.1.1 + BHom.incl A Sᶜ x.1.2.1, x.1.2.2),
      (BHom.incl A S x.2.1 + BHom.incl A Sᶜ x.2.2.1, x.2.2.2)) := by
  simp [HIso.part, HIso.hmap]

private theorem Gen.part (S : Set A.ι) (Z : Geo X K) : Gen hε (HIso.part A S Z) := Gen.hmap _ _ _ _

/-- The exchange of the first two of three summands. -/
private noncomputable def HIso.swapFirst (A : Geo X M) (B : Geo X N) (C : Geo X L) :
    HIso ε (A.prod (B.prod C)) (B.prod (A.prod C)) :=
  HIso.hmap (BHom.blocks 0 (BHom.fst B C) (BHom.inl A C) ((BHom.inr A C).comp (BHom.snd B C)))
    (BHom.blocks 0 (BHom.fst A C) (BHom.inl B C) ((BHom.inr B C).comp (BHom.snd A C)))
      (fun x => by simp)
    fun x => by simp

private theorem HIso.swapFirst_f (x : (M × (N × L)) × (M × (N × L))) :
    (HIso.swapFirst A B C : HIso ε _ _).f x =
    ((x.1.2.1, (x.1.1, x.1.2.2)), (x.2.2.1, (x.2.1, x.2.2.2))) := by
  simp [HIso.swapFirst, HIso.hmap]

private theorem Gen.swapFirst : Gen hε (HIso.swapFirst A B C) := Gen.hmap _ _ _ _

end General

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A : Geo (X × ℝ) M}
  {B : Geo (X × ℝ) N} {δ : ℤ}

-- The interpolating isometry. If nonsingular forms over `X` are stably hyperbolic and bounded
-- idempotents over `X` are stably trivial, then there is an isometry that agrees with `U` on the
-- lower half and with the inclusion far above the wall.
private theorem exists_hiso_interpolation (hδ : δ * δ = 1)
    (hF : ∀ {M' : Type} [AddCommGroup M'] (A' : Geo X M') (θ : BHom A' A'), IsNonsing δ θ →
      Triv δ θ)
    (hI : IdempotentsStablyTrivial X ℤ) (U : HIso δ A B) :
    ∃ (d : ℝ) (K : Type) (_ : AddCommGroup K) (k : Geo (X × ℝ) K) (L : Type) (_ : AddCommGroup L)
      (l : Geo (X × ℝ) L)
      (V : HIso δ ((A.sub (lowSet A)).prod ((B.sub (highSet B d)).prod l)) (B.prod k)), 0 ≤ d ∧
        (∀ i, (k.pos i).2 = 0) ∧ (∀ i, (l.pos i).2 = 0) ∧
          (∀ a : (lowSet A →₀ ℤ) × (lowSet A →₀ ℤ), V.f ((a.1, 0), (a.2, 0)) =
            (((U.f ((BHom.incl A (lowSet A)).dbl a)).1, 0),
              ((U.f ((BHom.incl A (lowSet A)).dbl a)).2, 0))) ∧
          ∀ b : (highSet B d →₀ ℤ) × (highSet B d →₀ ℤ), V.f ((0, (b.1, 0)), (0, (b.2, 0))) =
            ((BHom.incl B (highSet B d) b.1, 0), (BHom.incl B (highSet B d) b.2, 0)) := by
  obtain ⟨d, hd, e, he, heL, hform⟩ := exists_wall_idem hδ U
  have hwall : ∀ i, |((B.sub (wallSet B d)).pos i).2| ≤ d := fun i => abs_le.2 ⟨i.2.1, i.2.2.le⟩
  obtain ⟨K, _, k, L, _, l, w, w', hk, hl, hw1, hw2, hw3⟩ := exists_hyp_summand hδ hF hI hd hwall e
    he heL
  let iR := BHom.incl B (highSet B d)
  let iN := BHom.incl B (wallSet B d)
  let iM := BHom.incl A (lowSet A)
  let iP := BHom.incl A (lowSet A)ᶜ
  have hform' : ∀ x, U.f (iP.dbl (iP.star.dbl (U.g x))) = iR.dbl (iR.star.dbl x) + iN.dbl
    (e (iN.star.dbl x)) := hform
  have hdis : Disjoint (highSet B d) (wallSet B d) := Set.disjoint_left.2 fun i h h' =>
    absurd h'.2 (not_lt.2 h)
  have hMP : ∀ x, iM.dbl (iM.star.dbl x) + iP.dbl (iP.star.dbl x) = x := fun x => by
    have h : ∀ x, iM (iM.star x) + iP (iP.star x) = x := BHom.incl_add_incl (lowSet A)
    simp only [BHom.dbl_apply, Prod.mk_add_mk, h]
  have hPM : ∀ x, iP.star.dbl (iM.dbl x) = 0 := fun x => by
    rw [BHom.dbl_apply, BHom.dbl_apply]
    exact Prod.ext (BHom.star_incl_compl_incl _ _) (BHom.star_incl_compl_incl _ _)
  have hNR : ∀ x, iN.star.dbl (iR.dbl x) = 0 := fun x => by
    rw [BHom.dbl_apply, BHom.dbl_apply]
    exact Prod.ext (star_incl_of_disjoint hdis.symm _) (star_incl_of_disjoint hdis.symm _)
  have hRN : ∀ x, iR.star.dbl (iN.dbl x) = 0 := fun x => by
    rw [BHom.dbl_apply, BHom.dbl_apply]
    exact Prod.ext (star_incl_of_disjoint hdis _) (star_incl_of_disjoint hdis _)
  have hRR : ∀ x, iR.star.dbl (iR.dbl x) = x := fun x => by
    rw [BHom.dbl_apply, BHom.dbl_apply]
    exact Prod.ext (BHom.star_incl_incl _ _) (BHom.star_incl_incl _ _)
  have hNN : ∀ x, iN.star.dbl (iN.dbl x) = x := fun x => by
    rw [BHom.dbl_apply, BHom.dbl_apply]
    exact Prod.ext (BHom.star_incl_incl _ _) (BHom.star_incl_incl _ _)
  -- the image of the lower half
  have hlow : ∀ a, iR.star.dbl (U.f (iM.dbl a)) = 0 ∧ e (iN.star.dbl (U.f (iM.dbl a))) = 0 :=
      fun a => by
    have h1 := hform' (U.f (iM.dbl a))
    rw [U.g_f, hPM, BHom.map_zero, BHom.map_zero] at h1
    have h2 := congrArg iR.star.dbl h1
    have h3 := congrArg iN.star.dbl h1
    rw [BHom.map_add, hRR, hRN, BHom.map_zero, add_zero] at h2
    rw [BHom.map_add, hNR, hNN, BHom.map_zero, zero_add] at h3
    exact ⟨h2.symm, h3.symm⟩
  -- the three embeddings
  let Γ := (B.prod B).prod (k.prod k)
  let θ : BHom Γ Γ := osum (hyp B) (hyp k)
  let f₁ : BHom ((A.sub (lowSet A)).prod (A.sub (lowSet A))) Γ :=
    (BHom.inl (B.prod B) (k.prod k)).comp (U.f.comp iM.dbl)
  let f₂ : BHom ((B.sub (highSet B d)).prod (B.sub (highSet B d))) Γ :=
    (BHom.inl (B.prod B) (k.prod k)).comp iR.dbl
  let f₃ : BHom (l.prod l) Γ := (BHom.blocks iN.dbl 0 0 (BHom.id (k.prod k))).comp w'
  have hinl : pull (BHom.inl (B.prod B) (k.prod k)) θ = hyp B := BHom.ext fun x => by
    rw [pull_apply, osum_apply]
    rfl
  have q1 : QEq δ (hyp (A.sub (lowSet A))) (pull f₁ θ) := by
    have h1 := U.isom.pull iM.dbl
    rw [pull_dbl_hyp (BHom.star_incl_incl _), pull_pull] at h1
    rw [← pull_pull, hinl]
    exact h1
  have q2 : QEq δ (hyp (B.sub (highSet B d))) (pull f₂ θ) := by
    rw [← pull_pull, hinl, pull_dbl_hyp (BHom.star_incl_incl _)]
    exact .refl _
  have q3 : QEq δ (hyp l) (pull f₃ θ) := by
    rw [← pull_pull, pull_osum, pull_dbl_hyp (BHom.star_incl_incl _), pull_id]
    exact hw3
  -- the embeddings are orthogonal
  have hlamθ : ∀ y : N × N, lam δ θ (y, 0) = (lam δ (hyp B) y, 0) := fun y => by
    rw [lam_osum, osum_apply, BHom.map_zero]
  have hf₂ : ∀ y : N × N, f₂.star (y, 0) = iR.star.dbl y := fun y => by
    simp only [f₂, BHom.star_comp, BHom.star_inl, BHom.comp_apply, BHom.fst_apply, BHom.star_dbl]
  have hf₃ : ∀ y : N × N, f₃.star (y, 0) = w'.star (iN.star.dbl y, 0) := fun y => by
    simp only [f₃, BHom.star_comp, BHom.star_blocks, BHom.comp_apply, BHom.blocks_apply,
      BHom.star_zero, BHom.star_dbl, BHom.zero_apply, BHom.map_zero, add_zero]
  have hw' : ∀ v, w'.star v = w'.star (e.star v.1, v.2) := fun v => by
    have h1 : (osum e (BHom.id (k.prod k))).comp w' = w' := BHom.ext fun n => by
      rw [BHom.comp_apply, osum_apply, BHom.id_apply, ← hw2, hw1]
    have h2 : ((osum e (BHom.id (k.prod k))).comp w').star v = w'.star v := by rw [h1]
    rw [← h2, BHom.star_comp, star_osum, BHom.comp_apply, osum_apply]
    rfl
  have h12 : ∀ x, f₃.star (lam δ θ (f₂ x)) = 0 := fun x => by
    change f₃.star (lam δ θ (iR.dbl x, 0)) = 0
    rw [hlamθ, hf₃, lam_hyp_dbl, hNR]
    exact BHom.map_zero _
  have h11 : ∀ x, f₂.star (lam δ θ (f₁ x)) = 0 := fun x => by
    change f₂.star (lam δ θ (U.f (iM.dbl x), 0)) = 0
    rw [hlamθ, hf₂, ← lam_hyp_dbl, (hlow x).1, BHom.map_zero]
  have h13 : ∀ x, f₃.star (lam δ θ (f₁ x)) = 0 := fun x => by
    change f₃.star (lam δ θ (U.f (iM.dbl x), 0)) = 0
    rw [hlamθ, hf₃, ← lam_hyp_dbl, hw', ← heL, (hlow x).2, BHom.map_zero]
    exact BHom.map_zero _
  let f₂₃ := f₂.comp (BHom.fst _ (l.prod l)) + f₃.comp (BHom.snd _ (l.prod l))
  have q23 : QEq δ (osum (hyp (B.sub (highSet B d))) (hyp l)) (pull f₂₃ θ) := qeq_sum q2 q3 h12
  let f := f₁.comp (BHom.fst _ (((B.sub (highSet B d)).prod (B.sub (highSet B d))).prod (l.prod l)))
    + f₂₃.comp (BHom.snd _ _)
  have q : QEq δ (osum (hyp (A.sub (lowSet A))) (osum (hyp (B.sub (highSet B d))) (hyp l)))
      (pull f θ) :=
    qeq_sum q1 q23 fun x => by
      have h1 : ∀ z, f₂₃.star z = (f₂.star z, f₃.star z) := fun z => by simp [f₂₃]
      rw [h1, h11, h13]
      rfl
  -- the arrangement of the summands
  let σ₁ := swap4 (A.sub (lowSet A)) ((B.sub (highSet B d)).prod l) (A.sub (lowSet A))
    ((B.sub (highSet B d)).prod l)
  let σ₂ := BHom.blocks (BHom.id ((A.sub (lowSet A)).prod (A.sub (lowSet A)))) 0 0
    (swap4 (B.sub (highSet B d)) l (B.sub (highSet B d)) l)
  let F := (swap4 B B k k).comp (f.comp (σ₂.comp σ₁))
  have hF1 : ∀ x, F x = (((f₁ (x.1.1, x.2.1) + (f₂ (x.1.2.1, x.2.2.1) + f₃ (x.1.2.2, x.2.2.2))).1.1,
      (f₁ (x.1.1, x.2.1) + (f₂ (x.1.2.1, x.2.2.1) + f₃ (x.1.2.2, x.2.2.2))).2.1),
        ((f₁ (x.1.1, x.2.1) + (f₂ (x.1.2.1, x.2.2.1) + f₃ (x.1.2.2, x.2.2.2))).1.2,
          (f₁ (x.1.1, x.2.1) + (f₂ (x.1.2.1, x.2.2.1) + f₃ (x.1.2.2, x.2.2.2))).2.2)) := fun x => by
    simp only [F, BHom.comp_apply, σ₁, σ₂, swap4_apply, BHom.blocks_apply, BHom.id_apply,
      BHom.zero_apply, add_zero, zero_add, f, f₂₃, BHom.add_apply, BHom.fst_apply, BHom.snd_apply]
  have qF : QEq δ (hyp ((A.sub (lowSet A)).prod ((B.sub (highSet B d)).prod l)))
      (pull F (hyp (B.prod k))) := by
    have h1 := (q.pull σ₂).pull σ₁
    rw [pull_osum, pull_id, pull_swap4_osum, pull_swap4_osum] at h1
    rw [← pull_pull, pull_swap4_hyp, ← pull_pull, ← pull_pull]
    exact h1
  obtain ⟨V, hV⟩ := exists_hiso_of_surjective hδ F qF fun y => by
    let y₁ : N × N := (y.1.1, y.2.1)
    let a := iM.star.dbl (U.g y₁)
    let b := iR.star.dbl y₁
    let n := w (iN.star.dbl y₁, (y.1.2, y.2.2))
    refine ⟨((a.1, (b.1, n.1)), (a.2, (b.2, n.2))), ?_⟩
    have h1 : f₁ a + (f₂ b + f₃ n) = (y₁, (y.1.2, y.2.2)) := by
      have h2 : f₃ n = (iN.dbl (e (iN.star.dbl y₁)), (y.1.2, y.2.2)) := by
        change BHom.blocks iN.dbl 0 0 (BHom.id (k.prod k)) (w' (w (iN.star.dbl y₁, (y.1.2, y.2.2))))
          = _
        rw [hw2, BHom.blocks_apply]
        simp only [BHom.zero_apply, add_zero, zero_add, BHom.id_apply]
      have h3 : f₁ a + (f₂ b + f₃ n) = (U.f (iM.dbl a) + (iR.dbl b + iN.dbl (e (iN.star.dbl y₁))),
          (y.1.2, y.2.2)) := by
        rw [h2]
        refine Prod.ext rfl ?_
        exact (zero_add _).trans (zero_add _)
      rw [h3, ← hform', ← BHom.map_add, hMP, U.f_g]
    rw [hF1]
    simp only [Prod.mk.eta, h1]
    rfl
  refine ⟨d, K, _, k, L, _, l, V, hd, hk, hl, fun a => ?_, fun b => ?_⟩
  · rw [hV, hF1]
    have h1 : f₂ ((0 : highSet B d →₀ ℤ), (0 : highSet B d →₀ ℤ)) + f₃ ((0 : L), (0 : L)) = 0 := by
      have h2 : f₂ ((0 : highSet B d →₀ ℤ), (0 : highSet B d →₀ ℤ)) = 0 := BHom.map_zero _
      have h3 : f₃ ((0 : L), (0 : L)) = 0 := BHom.map_zero _
      rw [h2, h3, add_zero]
    simp only [Prod.fst_zero, Prod.snd_zero, h1, add_zero, Prod.mk.eta]
    rfl
  · rw [hV, hF1]
    have h2 : f₁ ((0 : lowSet A →₀ ℤ), (0 : lowSet A →₀ ℤ)) = 0 := BHom.map_zero _
    have h3 : f₃ ((0 : L), (0 : L)) = 0 := BHom.map_zero _
    simp only [h2, h3, add_zero, zero_add, Prod.mk.eta]
    change (((iR.dbl b).1, (0 : K)), ((iR.dbl b).2, (0 : K))) = _
    rw [BHom.dbl_apply]

-- Isometries over a product with the line are stably products of generators.
private theorem stGen_prod_real {ε : ℤ} (hε : ε * ε = 1)
    (hF : ∀ {M' : Type} [AddCommGroup M'] (A' : Geo X M') (θ : BHom A' A'), IsNonsing (-ε) θ →
      Triv (-ε) θ)
    (hI : IdempotentsStablyTrivial X ℤ) (U : HIso (-ε) A B) :
    ∃ (K : Type) (_ : AddCommGroup K) (k : Geo (X × ℝ) K), StGen hε (U.osum (HIso.id k)) := by
  have hδ : (-ε) * (-ε) = 1 := by rw [neg_mul_neg, hε]
  obtain ⟨d, K, _, k, L, _, l, V, hd, hk, hl, hV1, hV2⟩ := exists_hiso_interpolation hδ hF hI U
  -- far above the wall, `V` is the identity
  let V₁ : HIso (-ε) ((B.sub (highSet B d)).prod ((A.sub (lowSet A)).prod l))
      ((B.sub (highSet B d)).prod ((B.sub (highSet B d)ᶜ).prod k)) :=
    ((HIso.part B (highSet B d) k).comp V).comp (HIso.swapFirst _ _ _)
  obtain ⟨W₁, hW₁⟩ := V₁.exists_split hε fun x => by
    change (HIso.part B (highSet B d) k : HIso (-ε) _ _).f
      (V.f ((HIso.swapFirst _ _ _ : HIso (-ε) _ _).f _)) = _
    rw [HIso.swapFirst_f]
    simp only [Prod.fst_zero, Prod.snd_zero]
    rw [hV2, HIso.part_f]
    simp only [BHom.star_incl_incl, BHom.star_incl_compl_incl]
    rfl
  have h1 : StGen hε W₁ := StGen.of_halfSpace (s := -1) (c := -d) (Or.inr rfl) (fun i => by
    rcases i with i | i
    · have h2 : (A.pos i.val).2 < 0 := i.2
      change -d ≤ -1 * (A.pos i.val).2
      linarith
    · change -d ≤ -1 * (l.pos i).2
      rw [hl]
      linarith) (fun i => by
    rcases i with i | i
    · have h2 : ¬ d ≤ (B.pos i.val).2 := i.2
      change -d ≤ -1 * (B.pos i.val).2
      linarith
    · change -d ≤ -1 * (k.pos i).2
      rw [hk]
      linarith) W₁
  have h2 : StGen hε V₁ := hW₁ ▸ h1.id_osum _
  have h3 : StGen hε V := by
    have h4 : V = ((HIso.part B (highSet B d) k).inv.comp V₁).comp (HIso.swapFirst _ _ _) :=
        HIso.ext_f fun x => by
      change _ = (HIso.part B (highSet B d) k : HIso (-ε) _ _).g
        ((HIso.part B (highSet B d) k : HIso (-ε) _ _).f
        (V.f ((HIso.swapFirst _ _ _ : HIso (-ε) _ _).f
          ((HIso.swapFirst _ _ _ : HIso (-ε) _ _).f x))))
      rw [(HIso.part B (highSet B d) k : HIso (-ε) _ _).g_f, HIso.swapFirst_f, HIso.swapFirst_f]
    rw [h4]
    exact Gen.swapFirst.stGen.comp (h2.comp (Gen.part _ _).inv.stGen)
  -- on the lower half, `U` and `V` agree
  let V₂ : HIso (-ε) ((A.sub (lowSet A)).prod ((A.sub (lowSet A)ᶜ).prod k))
      ((A.sub (lowSet A)).prod ((B.sub (highSet B d)).prod l)) :=
    (V.inv.comp (U.osum (HIso.id k))).comp (HIso.part A (lowSet A) k).inv
  obtain ⟨W₂, hW₂⟩ := V₂.exists_split hε fun x => by
    change V.g ((U.osum (HIso.id k)).f ((HIso.part A (lowSet A) k : HIso (-ε) _ _).g _)) = _
    have h4 := hV1 x
    have h5 : V.g (V.f ((x.1, 0), (x.2, 0))) = ((x.1, 0), (x.2, 0)) := V.g_f _
    rw [← h5, h4, HIso.part_g, HIso.osum_f]
    simp only [Prod.fst_zero, Prod.snd_zero, BHom.map_zero, add_zero]
    rw [BHom.dbl_apply]
    rfl
  have h4 : StGen hε W₂ := StGen.of_halfSpace (s := 1) (c := 0) (Or.inl rfl) (fun i => by
    rcases i with i | i
    · have h2 : ¬ (A.pos i.val).2 < 0 := i.2
      change 0 ≤ 1 * (A.pos i.val).2
      linarith
    · change 0 ≤ 1 * (k.pos i).2
      rw [hk]
      simp) (fun i => by
    rcases i with i | i
    · have h2 : d ≤ (B.pos i.val).2 := i.2
      change 0 ≤ 1 * (B.pos i.val).2
      linarith
    · change 0 ≤ 1 * (l.pos i).2
      rw [hl]
      simp) W₂
  have h5 : StGen hε V₂ := hW₂ ▸ h4.id_osum _
  refine ⟨K, _, k, ?_⟩
  have h6 : U.osum (HIso.id k) = (V.comp V₂).comp (HIso.part A (lowSet A) k) :=
      HIso.ext_f fun x => by
    change _ = V.f (V.g ((U.osum (HIso.id k)).f ((HIso.part A (lowSet A) k : HIso (-ε) _ _).g
      ((HIso.part A (lowSet A) k : HIso (-ε) _ _).f x))))
    rw [V.f_g, (HIso.part A (lowSet A) k : HIso (-ε) _ _).g_f]
  rw [h6]
  exact (Gen.part _ _).stGen.comp (h5.comp h3)

-- Isometries over a product with the line are reachable.
theorem reach_prod_real {ε : ℤ} (hε : ε * ε = 1)
    (hF : ∀ {M' : Type} [AddCommGroup M'] (A' : Geo X M') (θ : BHom A' A'), IsNonsing (-ε) θ →
      Triv (-ε) θ)
    (hI : IdempotentsStablyTrivial X ℤ) (U : HIso (-ε) A B) : Reach U := by
  obtain ⟨K, _, k, h⟩ := stGen_prod_real hε hF hI U
  exact h.reach.of_osum_id hε

end MathlibExt.Topology.Annulus.Internal
