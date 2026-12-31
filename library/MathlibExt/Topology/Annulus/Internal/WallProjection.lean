/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.HypEmbedding
public import MathlibExt.Topology.Annulus.Internal.ReachPointMoves
import MathlibExt.Topology.Annulus.Internal.IdemBasis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# The projection of a hyperbolic module that is transported by an isometry

Let `U` be an isometry of hyperbolic modules over `X × ℝ`. The projection to the upper half of the
source becomes a projection of the target. It is the identity far above the wall, zero far below the
wall, and it preserves the part near the wall.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

section General

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A : Geo X M} {B : Geo X N} {ε : ℤ}

-- A bounded map does not reach far parts.
private theorem star_incl_far {f : BHom A B} {d : ℝ}
    (hd : ∀ i k, B.basis.repr (f (A.basis i)) k ≠ 0 → dist (A.pos i) (B.pos k) ≤ d) {S : Set A.ι}
    {T : Set B.ι}
    (h : ∀ i ∈ S, ∀ k ∈ T, d < dist (A.pos i) (B.pos k)) (x : S →₀ ℤ) :
    (BHom.incl B T).star (f (BHom.incl A S x)) = 0 := by
  have h1 : (BHom.incl B T).star.comp (f.comp (BHom.incl A S)) = 0 := BHom.ext_sub fun i =>
      Finsupp.ext fun k => by
    rw [BHom.comp_apply, BHom.comp_apply, BHom.incl_single, BHom.star_incl_apply]
    by_contra h2
    exact absurd (hd _ _ h2) (not_le.2 (h _ i.2 _ k.2))
  exact congrArg (fun F : BHom (A.sub S) (B.sub T) => F x) h1

-- A bounded map of double modules does not reach far parts.
private theorem star_dbl_incl_far {F : BHom (A.prod A) (B.prod B)} {d : ℝ}
    (hd : ∀ i k, (B.prod B).basis.repr (F ((A.prod A).basis i)) k ≠ 0 →
      dist ((A.prod A).pos i) ((B.prod B).pos k) ≤ d) {S : Set A.ι} {T : Set B.ι}
    (h : ∀ i ∈ S, ∀ k ∈ T, d < dist (A.pos i) (B.pos k)) (x : (S →₀ ℤ) × (S →₀ ℤ)) :
    (BHom.incl B T).star.dbl (F ((BHom.incl A S).dbl x)) = 0 := by
  have h1 : F ((BHom.incl A S).dbl x) = F (BHom.incl A S x.1, 0) + F (0, BHom.incl A S x.2) := by
    rw [← BHom.map_add, BHom.dbl_apply]
    simp
  have h11 := star_incl_far (f := (BHom.fst B B).comp (F.comp (BHom.inl A A))) (d := d)
    (fun i k hik => hd (Sum.inl i)
    (Sum.inl k) (by rw [Geo.prod_basis_inl, prod_repr_inl]; exact hik)) h x.1
  have h12 := star_incl_far (f := (BHom.fst B B).comp (F.comp (BHom.inr A A))) (d := d)
    (fun i k hik => hd (Sum.inr i)
    (Sum.inl k) (by rw [Geo.prod_basis_inr, prod_repr_inl]; exact hik)) h x.2
  have h21 := star_incl_far (f := (BHom.snd B B).comp (F.comp (BHom.inl A A))) (d := d)
    (fun i k hik => hd (Sum.inl i)
    (Sum.inr k) (by rw [Geo.prod_basis_inl, prod_repr_inr]; exact hik)) h x.1
  have h22 := star_incl_far (f := (BHom.snd B B).comp (F.comp (BHom.inr A A))) (d := d)
    (fun i k hik => hd (Sum.inr i)
    (Sum.inr k) (by rw [Geo.prod_basis_inr, prod_repr_inr]; exact hik)) h x.2
  rw [h1, BHom.dbl_apply]
  refine Prod.ext ?_ ?_
  · change (BHom.incl B T).star ((F (BHom.incl A S x.1, 0)).1 + (F (0, BHom.incl A S x.2)).1) = 0
    rw [BHom.map_add]
    exact (congrArg₂ (· + ·) h11 h12).trans (add_zero _)
  · change (BHom.incl B T).star ((F (BHom.incl A S x.1, 0)).2 + (F (0, BHom.incl A S x.2)).2) = 0
    rw [BHom.map_add]
    exact (congrArg₂ (· + ·) h21 h22).trans (add_zero _)

-- A partition of the basis into three parts.
private theorem incl_three {S T R : Set A.ι} (h1 : ∀ i, i ∈ S ∨ i ∈ T ∨ i ∈ R) (hST : Disjoint S T)
    (hSR : Disjoint S R)
    (hTR : Disjoint T R) (x : M) : BHom.incl A S ((BHom.incl A S).star x) + BHom.incl A T
    ((BHom.incl A T).star x) +
      BHom.incl A R ((BHom.incl A R).star x) = x := by
  classical
  refine A.basis.ext_elem fun k => ?_
  have h2 : ∀ Q : Set A.ι, A.basis.repr (BHom.incl A Q ((BHom.incl A Q).star x)) k =
      if k ∈ Q then A.basis.repr x k else 0 := fun Q => repr_proj Q x k
  rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, h2, h2, h2]
  rcases h1 k with hk | hk | hk
  · rw [ite_eq_left hk, ite_eq_right fun h => hST.le_bot ⟨hk, h⟩, ite_eq_right fun h =>
      hSR.le_bot ⟨hk, h⟩]
    simp
  · rw [ite_eq_left hk, ite_eq_right fun h => hST.le_bot ⟨h, hk⟩, ite_eq_right fun h =>
      hTR.le_bot ⟨hk, h⟩]
    simp
  · rw [ite_eq_left hk, ite_eq_right fun h => hSR.le_bot ⟨h, hk⟩, ite_eq_right fun h =>
      hTR.le_bot ⟨h, hk⟩]
    simp

end General

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A : Geo (X × ℝ) M}
  {B : Geo (X × ℝ) N} {δ : ℤ}

-- The basis elements of negative height.
@[nolint docBlame]
def lowSet (A : Geo (X × ℝ) M) : Set A.ι := {i | (A.pos i).2 < 0}

-- The basis elements of height at least `d`.
@[nolint docBlame]
def highSet (B : Geo (X × ℝ) N) (d : ℝ) : Set B.ι := {i | d ≤ (B.pos i).2}

-- The basis elements near the wall.
@[nolint docBlame]
def wallSet (B : Geo (X × ℝ) N) (d : ℝ) : Set B.ι := {i | -d ≤ (B.pos i).2 ∧ (B.pos i).2 < d}

private theorem abs_snd_sub_le (x y : X × ℝ) : |x.2 - y.2| ≤ dist x y := by
  rw [← Real.dist_eq, Prod.dist_eq]
  exact le_max_right _ _

private theorem lam_hyp_injective (hδ : δ * δ = 1) {x y : N × N}
    (h : lam δ (hyp B) x = lam δ (hyp B) y) : x = y := by
  rw [lam_hyp_apply, lam_hyp_apply] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun z : N × N => δ • z.2) h
  simp only [smul_smul, hδ, one_smul] at h1 h2
  exact Prod.ext h2 h1

-- The transported projection.
theorem exists_wall_idem (hδ : δ * δ = 1) (U : HIso δ A B) : ∃ d : ℝ, 0 ≤ d ∧
    ∃ e : BHom ((B.sub (wallSet B d)).prod (B.sub (wallSet B d)))
      ((B.sub (wallSet B d)).prod (B.sub (wallSet B d))),
      (∀ x, e (e x) = e x) ∧
      (∀ x, lam δ (hyp (B.sub (wallSet B d))) (e x) = e.star (lam δ (hyp (B.sub (wallSet B d))) x))
      ∧
        ∀ x, U.f ((BHom.incl A (lowSet A)ᶜ).dbl ((BHom.incl A (lowSet A)ᶜ).star.dbl (U.g x))) =
          (BHom.incl B (highSet B d)).dbl ((BHom.incl B (highSet B d)).star.dbl x) +
            (BHom.incl B (wallSet B d)).dbl (e ((BHom.incl B (wallSet B d)).star.dbl x)) := by
  obtain ⟨d₀, hd₀⟩ := U.g.bdd
  let d := max d₀ 0
  have hd : ∀ i k, (A.prod A).basis.repr (U.g ((B.prod B).basis i)) k ≠ 0 →
      dist ((B.prod B).pos i) ((A.prod A).pos k) ≤ d := fun i k h =>
        (hd₀ i k h).trans (le_max_left _ _)
  have hd0 : 0 ≤ d := le_max_right _ _
  let SL : Set B.ι := {i | (B.pos i).2 < -d}
  let iR := BHom.incl B (highSet B d)
  let iN := BHom.incl B (wallSet B d)
  let iL := BHom.incl B SL
  let iM := BHom.incl A (lowSet A)
  let iP := BHom.incl A (lowSet A)ᶜ
  -- the partition of the basis
  have hthree : ∀ x, iR (iR.star x) + iN (iN.star x) + iL (iL.star x) = x := by
    refine incl_three (fun i => ?_) ?_ ?_ ?_
    · rcases le_or_gt d (B.pos i).2 with h | h
      · exact Or.inl h
      · rcases le_or_gt (-d) (B.pos i).2 with h' | h'
        · exact Or.inr (Or.inl ⟨h', h⟩)
        · exact Or.inr (Or.inr h')
    · exact Set.disjoint_left.2 fun i h h' => absurd h'.2 (not_lt.2 h)
    · refine Set.disjoint_left.2 fun i h h' => ?_
      have h1 : d ≤ (B.pos i).2 := h
      have h2 : (B.pos i).2 < -d := h'
      linarith
    · exact Set.disjoint_left.2 fun i h h' => absurd h' (not_lt.2 h.1)
  have hthree' : ∀ x, iR.dbl (iR.star.dbl x) + iN.dbl (iN.star.dbl x) + iL.dbl (iL.star.dbl x) =
      x := fun x => by
    simp only [BHom.dbl_apply, Prod.mk_add_mk, hthree]
  have hMP : ∀ x, iM.dbl (iM.star.dbl x) + iP.dbl (iP.star.dbl x) = x := fun x => by
    have h : ∀ x, iM (iM.star x) + iP (iP.star x) = x := BHom.incl_add_incl (lowSet A)
    simp only [BHom.dbl_apply, Prod.mk_add_mk, h]
  have hNR : ∀ x, iN.star.dbl (iR.dbl x) = 0 := fun x => by
    have h : Disjoint (wallSet B d) (highSet B d) := Set.disjoint_left.2 fun i h h' =>
      absurd h.2 (not_lt.2 h')
    rw [BHom.dbl_apply, BHom.dbl_apply]
    exact Prod.ext (star_incl_of_disjoint h _) (star_incl_of_disjoint h _)
  have hRN : ∀ x, iR.star.dbl (iN.dbl x) = 0 := fun x => by
    have h : Disjoint (highSet B d) (wallSet B d) := Set.disjoint_left.2 fun i h h' =>
      absurd h'.2 (not_lt.2 h)
    rw [BHom.dbl_apply, BHom.dbl_apply]
    exact Prod.ext (star_incl_of_disjoint h _) (star_incl_of_disjoint h _)
  have hPP : ∀ x, iP.star.dbl (iP.dbl x) = x := fun x => by
    rw [BHom.dbl_apply, BHom.dbl_apply]
    exact Prod.ext (BHom.star_incl_incl _ _) (BHom.star_incl_incl _ _)
  -- far from the wall
  have hR : ∀ x, iM.star.dbl (U.g (iR.dbl x)) = 0 := star_dbl_incl_far hd fun i hi k hk => by
    have h1 := (le_abs_self _).trans (abs_snd_sub_le (B.pos i) (A.pos k))
    have h2 : d ≤ (B.pos i).2 := hi
    have h3 : (A.pos k).2 < 0 := hk
    linarith
  have hL : ∀ x, iP.star.dbl (U.g (iL.dbl x)) = 0 := star_dbl_incl_far hd fun i hi k hk => by
    have h1 := (neg_abs_le _).trans' (neg_le_neg (abs_snd_sub_le (B.pos i) (A.pos k)))
    have h2 : (B.pos i).2 < -d := hi
    have h3 : 0 ≤ (A.pos k).2 := not_lt.1 hk
    linarith
  let P : BHom (B.prod B) (B.prod B) := U.f.comp ((iP.comp iP.star).dbl.comp U.g)
  have hP : ∀ x, P x = U.f (iP.dbl (iP.star.dbl (U.g x))) := fun x => by
    simp only [P, BHom.comp_apply, BHom.dbl_apply]
  have hPR : ∀ x, P (iR.dbl x) = iR.dbl x := fun x => by
    have h1 := hMP (U.g (iR.dbl x))
    rw [hR, BHom.map_zero, zero_add] at h1
    rw [hP, h1, U.f_g]
  have hPL : ∀ x, P (iL.dbl x) = 0 := fun x => by rw [hP, hL, BHom.map_zero, BHom.map_zero]
  have hPP' : ∀ x, P (P x) = P x := fun x => by rw [hP, hP, U.g_f, hPP]
  -- the projection is self-adjoint
  have hPs : ∀ x, lam δ (hyp B) (P x) = P.star (lam δ (hyp B) x) := fun x => by
    have h1 : P.star (lam δ (hyp B) x) = U.g.star
        ((iP.comp iP.star).dbl (U.f.star (lam δ (hyp B) x))) := by
      simp only [P, BHom.star_comp, BHom.star_dbl, BHom.star_star, BHom.comp_apply]
    rw [h1, ← U.lam_g hδ, ← lam_hyp_dbl, ← U.lam_f hδ]
    rfl
  have hRP : ∀ x, iR.star.dbl (P x) = iR.star.dbl x := fun x => lam_hyp_injective hδ (by
    have h1 : P.comp iR.dbl = iR.dbl := BHom.ext hPR
    have h2 : ∀ z, iR.star.dbl (P.star z) = iR.star.dbl z := fun z => by
      rw [← BHom.star_dbl]
      exact congrArg (fun F : BHom ((B.sub (highSet B d)).prod (B.sub (highSet B d))) (B.prod B) =>
        F.star z) h1
    rw [lam_hyp_dbl, lam_hyp_dbl, hPs, h2])
  have hLP : ∀ x, iL.star.dbl (P x) = 0 := fun x => lam_hyp_injective hδ (by
    have h1 : P.comp iL.dbl = 0 := BHom.ext hPL
    have h2 : ∀ z, iL.star.dbl (P.star z) = 0 := fun z => by
      rw [← BHom.star_dbl]
      change (P.comp iL.dbl).star z = 0
      rw [h1]
      rfl
    rw [lam_hyp_dbl, hPs, h2, BHom.map_zero])
  -- the part near the wall
  let e := iN.star.dbl.comp (P.comp iN.dbl)
  have he : ∀ x, e x = iN.star.dbl (P (iN.dbl x)) := fun x => rfl
  have hform : ∀ x, P x = iR.dbl (iR.star.dbl x) + iN.dbl (e (iN.star.dbl x)) := fun x => by
    have h1 := hthree' (P x)
    rw [hRP, hLP, BHom.map_zero, add_zero] at h1
    have h2 : iN.star.dbl (P x) = e (iN.star.dbl x) := by
      conv_lhs => rw [← hthree' x]
      simp only [BHom.map_add, hPR, hPL, hNR, add_zero, zero_add]
      rfl
    rw [← h1, h2]
  refine ⟨d, hd0, e, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have h1 : iN.dbl (e x) = P (iN.dbl x) := by
      have h2 := hthree' (P (iN.dbl x))
      rw [hRP, hRN, hLP, BHom.map_zero, BHom.map_zero, add_zero, zero_add] at h2
      exact h2
    rw [he (e x), h1, hPP', he]
  · have h1 : e.star (lam δ (hyp (B.sub (wallSet B d))) x) =
        iN.star.dbl (P.star (iN.dbl (lam δ (hyp (B.sub (wallSet B d))) x))) := by
      simp only [e, BHom.star_comp, BHom.star_dbl, BHom.star_star, BHom.comp_apply]
    rw [h1, he, lam_hyp_dbl, hPs, lam_hyp_dbl]
  · rw [← hP, hform]

end MathlibExt.Topology.Annulus.Internal
