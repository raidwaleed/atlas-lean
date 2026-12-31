/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.ReachPointMoves
public import MathlibExt.Topology.Annulus.Internal.IntFinsetGcd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
/-!
# Isometries over a point: one step of the Euclidean algorithm

If the image of the next basis vector is not yet a basis vector up to sign on the remaining
coordinates, one of the moves decreases a lexicographic measure.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A : Geo X M} {B : Geo X N} {ε : ℤ}
  [Fintype B.ι] [DecidableEq B.ι]

-- A coordinate of the first part of the image of a basis vector.
@[nolint docBlame]
noncomputable def pco (W : HIso (-ε) A B) (a : A.ι) (b : B.ι) : ℤ :=
    B.basis.repr (W.f (A.basis a, 0)).1 b

-- A coordinate of the second part of the image of a basis vector.
@[nolint docBlame]
noncomputable def qco (W : HIso (-ε) A B) (a : A.ι) (b : B.ι) : ℤ :=
    B.basis.repr (W.f (A.basis a, 0)).2 b

-- The order of the Euclidean algorithm.
@[nolint docBlame]
def Lex4 : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))

-- The lexicographic order on quadruples of natural numbers is well-founded.
theorem wellFounded_lex4 : WellFounded Lex4 :=
  WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt
    (WellFounded.prod_lex wellFounded_lt
    wellFounded_lt))

-- The measure of the Euclidean algorithm.
@[nolint docBlame]
noncomputable def emeas (W : HIso (-ε) A B) (a : A.ι) (T : Finset B.ι) : ℕ × ℕ × ℕ × ℕ :=
  (if ∀ b ∈ T, pco W a b = 0 then 1 + ∑ b ∈ T, (qco W a b).natAbs else (T.gcd (pco W a)).natAbs,
    (T.filter fun b => pco W a b ≠ 0).card, (T.filter fun b => qco W a b ≠ 0 ∧ pco W a b = 0).card,
      ∑ b ∈ T, (qco W a b).natAbs)

-- The image of the basis vector is a basis vector up to sign on the remaining coordinates.
@[nolint docBlame]
def EDone (W : HIso (-ε) A B) (a : A.ι) (T : Finset B.ι) : Prop :=
  ∃ j ∈ T, (pco W a j = 1 ∨ pco W a j = -1) ∧ (∀ b ∈ T, b ≠ j → pco W a b = 0) ∧ ∀ b ∈ T,
    qco W a b = 0

private theorem lex4_fst {x y : ℕ × ℕ × ℕ × ℕ} (h : x.1 < y.1) : Lex4 x y := Prod.Lex.left _ _ h

private theorem lex4_snd {x y : ℕ × ℕ × ℕ × ℕ} (h1 : x.1 = y.1) (h : x.2.1 < y.2.1) : Lex4 x y := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only at h1 h
  subst h1
  exact Prod.Lex.right _ (Prod.Lex.left _ _ h)

private theorem lex4_thd {x y : ℕ × ℕ × ℕ × ℕ} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1)
    (h : x.2.2.1 < y.2.2.1) : Lex4 x y := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  simp only at h1 h2 h
  subst h1 h2
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h))

private theorem lex4_fth {x y : ℕ × ℕ × ℕ × ℕ} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1)
    (h3 : x.2.2.1 = y.2.2.1)
    (h : x.2.2.2 < y.2.2.2) : Lex4 x y := by
  obtain ⟨x1, x2, x3, x4⟩ := x
  obtain ⟨y1, y2, y3, y4⟩ := y
  simp only at h1 h2 h3 h
  subst h1 h2 h3
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ h))

omit [Fintype B.ι] [DecidableEq B.ι] in
-- The cardinality of a filter decreases when one element leaves it.
private theorem card_filter_lt {T : Finset B.ι} {p p' : B.ι → Prop} [DecidablePred p]
    [DecidablePred p'] {l : B.ι} (hl : l ∈ T)
    (hpl : p l) (hpl' : ¬ p' l) (h : ∀ b ∈ T, b ≠ l → (p' b ↔ p b)) :
    (T.filter p').card < (T.filter p).card := by
  refine Finset.card_lt_card ⟨fun b hb => ?_, fun h1 =>
    hpl' (Finset.mem_filter.1 (h1 (Finset.mem_filter.2 ⟨hl, hpl⟩))).2⟩
  obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
  refine Finset.mem_filter.2 ⟨hb1, ?_⟩
  by_cases hbl : b = l
  · exact absurd (hbl ▸ hb2) hpl'
  · exact (h b hb1 hbl).1 hb2

omit [Fintype B.ι] [DecidableEq B.ι] in
private theorem card_filter_eq {T : Finset B.ι} {p p' : B.ι → Prop} [DecidablePred p]
    [DecidablePred p']
    (h : ∀ b ∈ T, (p' b ↔ p b)) : (T.filter p').card = (T.filter p).card :=
  congrArg Finset.card (Finset.filter_congr h)

-- One step of the algorithm: a move that keeps the old vectors and decreases the measure.
@[nolint docBlame]
def StepOK (W : HIso (-ε) A B) (S : Finset A.ι) (σ : A.ι → B.ι) (a : A.ι) : Prop :=
  ∃ G : HIso (-ε) B B, (∀ a' ∈ S, G.f (B.basis (σ a'), 0) = (B.basis (σ a'), 0)) ∧
    (Reach (G.comp W) → Reach W) ∧
    Lex4 (emeas (G.comp W) a (restCoords S σ)) (emeas W a (restCoords S σ))

variable {W : HIso (-ε) A B} {S : Finset A.ι} {σ : A.ι → B.ι} {a : A.ι}

-- The remaining indices differ from the images of the treated ones.
theorem ne_of_mem_restCoords {j : B.ι} (hj : j ∈ restCoords S σ) {a' : A.ι} (ha' : a' ∈ S) : σ a' ≠
    j :=
  (mem_restCoords.1 hj) a' ha'

-- Two nonzero first coordinates: an invertible block makes one of them zero.
private theorem stepOK_block {j l : B.ι} (hj : j ∈ restCoords S σ) (hl : l ∈ restCoords S σ)
    (hjl : j ≠ l)
    (hPj : pco W a j ≠ 0) (hPl : pco W a l ≠ 0) : StepOK W S σ a := by
  set x := pco W a j with hxdef
  set y := pco W a l with hydef
  set g : ℤ := (Int.gcd x y : ℤ) with hgdef
  have hg : g ≠ 0 := by
    rw [hgdef, Int.natCast_ne_zero, Ne, Int.gcd_eq_zero_iff, not_and_or]
    exact Or.inl hPj
  set s := Int.gcdA x y
  set t := Int.gcdB x y
  set a₀ := x / g
  set b₀ := y / g
  have hx : x = a₀ * g := (Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)).symm
  have hy : y = b₀ * g := (Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)).symm
  have hbez0 : g = x * s + y * t := Int.gcd_eq_gcd_ab x y
  have hbez : s * a₀ + t * b₀ = 1 := by
    have h2 : (s * a₀ + t * b₀ - 1) * g = 0 := by linear_combination -hbez0 - s * hx - t * hy
    have h3 := (mul_eq_zero.1 h2).resolve_right hg
    linarith
  let G : HIso (-ε) B B := HIso.block hjl hbez
  have hP' : ∀ k, pco (G.comp W) a k = if k = j then s * x + t * y else
      if k = l then -b₀ * x + a₀ * y else pco W a k := fun k => by
    have h1 : (G.comp W).f (A.basis a, 0) = G.f (W.f (A.basis a, 0)) := rfl
    simp only [pco, h1, G, HIso.block_f_fst, repr_blockMap hjl]
    rfl
  have hPj' : pco (G.comp W) a j = g := by
    rw [hP', ite_eq_left rfl]
    linear_combination -hbez0
  have hPl' : pco (G.comp W) a l = 0 := by
    rw [hP', ite_eq_right hjl.symm, ite_eq_left rfl, hx, hy]
    ring
  have hPk' : ∀ k, k ≠ j → k ≠ l → pco (G.comp W) a k = pco W a k := fun k hkj hkl => by
    rw [hP', ite_eq_right hkj, ite_eq_right hkl]
  refine ⟨G, fun a' ha' => HIso.block_f_basis hjl hbez (ne_of_mem_restCoords hj ha')
    (ne_of_mem_restCoords hl ha'), fun h1 => (reach_hmap_iff _ _ _ _).1 h1, ?_⟩
  have hne : ¬ ∀ b ∈ restCoords S σ, pco W a b = 0 := fun h' => hPj (h' j hj)
  have hne' : ¬ ∀ b ∈ restCoords S σ, pco (G.comp W) a b = 0 := fun h' => hg (hPj' ▸ h' j hj)
  refine lex4_snd ?_ ?_
  · simp only [emeas, ite_eq_right hne, ite_eq_right hne']
    refine (natAbs_finsetGcd_eq fun d => ⟨fun hd b hb => ?_, fun hd b hb => ?_⟩).symm
    · by_cases hbj : b = j
      · subst hbj
        rw [hPj']
        exact Int.dvd_coe_gcd (hd _ hj) (hd _ hl)
      · by_cases hbl : b = l
        · subst hbl
          rw [hPl']
          exact dvd_zero _
        · rw [hPk' b hbj hbl]
          exact hd b hb
    · have hdg : d ∣ g := by
        have := hd j hj
        rwa [hPj'] at this
      by_cases hbj : b = j
      · subst hbj
        exact hdg.trans (Int.gcd_dvd_left _ _)
      · by_cases hbl : b = l
        · subst hbl
          exact hdg.trans (Int.gcd_dvd_right _ _)
        · rw [← hPk' b hbj hbl]
          exact hd b hb
  · simp only [emeas]
    refine card_filter_lt hl hPl (by rw [hPl']; simp) fun b hb hbl => ?_
    by_cases hbj : b = j
    · subst hbj
      rw [hPj']
      exact ⟨fun _ => hPj, fun _ => hg⟩
    · rw [hPk' b hbj hbl]

-- No nonzero first coordinate: a swap brings a second coordinate to the first part.
private theorem stepOK_swap_zero (hε : ε * ε = 1) {j : B.ι} (hj : j ∈ restCoords S σ)
    (hQj : qco W a j ≠ 0)
    (hP : ∀ b ∈ restCoords S σ, pco W a b = 0) : StepOK W S σ a := by
  let G : HIso (-ε) B B := HIso.swap hε {j}
  have hP' : ∀ k, pco (G.comp W) a k = if k = j then qco W a k else pco W a k := fun k => by
    have h1 : (G.comp W).f (A.basis a, 0) = G.f (W.f (A.basis a, 0)) := rfl
    simp only [pco, h1, G, (HIso.swap_f_repr hε j (W.f (A.basis a, 0)) k).1]
    rfl
  refine ⟨G, fun a' ha' => HIso.swap_f_basis hε (ne_of_mem_restCoords hj ha'), fun h1 =>
    (reach_swap_iff hε _).1 h1, ?_⟩
  have hPj' : pco (G.comp W) a j = qco W a j := by rw [hP', ite_eq_left rfl]
  have hne' : ¬ ∀ b ∈ restCoords S σ, pco (G.comp W) a b = 0 := fun h' => hQj (hPj' ▸ h' j hj)
  refine lex4_fst ?_
  simp only [emeas, ite_eq_left hP, ite_eq_right hne']
  rw [natAbs_finsetGcd_single hj fun b hb hbj => by rw [hP', ite_eq_right hbj, hP b hb], hPj']
  have := Finset.single_le_sum (f := fun b => (qco W a b).natAbs) (fun b _ => Nat.zero_le _) hj
  omega

omit [Fintype B.ι] in
private theorem pco_swap (hε : ε * ε = 1) (j k : B.ι) :
    pco ((HIso.swap hε {j}).comp W) a k = if k = j then qco W a k else pco W a k := by
  have h1 : ((HIso.swap hε {j}).comp W).f (A.basis a, 0) = (HIso.swap hε {j}).f
    (W.f (A.basis a, 0)) := rfl
  simp only [pco, h1, (HIso.swap_f_repr hε j (W.f (A.basis a, 0)) k).1]
  rfl

omit [Fintype B.ι] [DecidableEq B.ι] in
private theorem pco_elem (μ : BHom B B) (k : B.ι) : pco ((HIso.elem (ε := ε) μ).comp W) a k =
    pco W a k := by
  have h1 : ((HIso.elem (ε := ε) μ).comp W).f (A.basis a, 0) = (HIso.elem μ).f
    (W.f (A.basis a, 0)) := rfl
  simp only [pco, h1, HIso.elem_f]

omit [Fintype B.ι] in
private theorem qco_elem_unit [Finite B.ι] (c : ℤ) (i l k : B.ι) :
    qco ((HIso.elem (ε := ε) (c • BHom.ofLin (A := B) (B := B) (B.unit i l))).comp W) a k =
      c * (if k = l then pco W a i else 0) + ε * c * (if k = i then pco W a l else 0) +
        qco W a k := by
  have h1 : ((HIso.elem (ε := ε) (c • BHom.ofLin (A := B) (B := B) (B.unit i l))).comp W).f
    (A.basis a, 0) =
      (HIso.elem (c • BHom.ofLin (A := B) (B := B) (B.unit i l))).f (W.f (A.basis a, 0)) := rfl
  simp only [qco, h1, HIso.elem_f, map_add, Finsupp.add_apply, repr_lam_unit]
  rfl

private theorem natAbs_gcd_lt {g q : ℤ} (hg : g ≠ 0) (hd : ¬ g ∣ q) : Int.gcd g q < g.natAbs := by
  have h1 : 0 < g.natAbs := Int.natAbs_pos.2 hg
  refine lt_of_le_of_ne (Nat.gcd_le_left _ h1) fun h2 => hd ?_
  have h3 : g.natAbs ∣ q.natAbs := Nat.gcd_eq_left_iff_dvd.1 h2
  exact Int.natAbs_dvd_natAbs.1 h3

variable {j₀ : B.ι}

-- One first coordinate, and a second coordinate elsewhere that it does not divide: a swap lowers
-- the gcd.
private theorem stepOK_swap_ndvd (hε : ε * ε = 1) (hj₀ : j₀ ∈ restCoords S σ) (hg : pco W a j₀ ≠ 0)
    (hP : ∀ b ∈ restCoords S σ, b ≠ j₀ → pco W a b = 0) {l : B.ι} (hl : l ∈ restCoords S σ)
    (hlj : l ≠ j₀)
    (hnd : ¬ pco W a j₀ ∣ qco W a l) : StepOK W S σ a := by
  refine ⟨HIso.swap hε {l}, fun a' ha' => HIso.swap_f_basis hε (ne_of_mem_restCoords hl ha'),
    fun h1 => (reach_swap_iff hε _).1 h1, lex4_fst ?_⟩
  have hne : ¬ ∀ b ∈ restCoords S σ, pco W a b = 0 := fun h' => hg (h' j₀ hj₀)
  have hne' : ¬ ∀ b ∈ restCoords S σ, pco ((HIso.swap hε {l}).comp W) a b = 0 := fun h' => hg (by
    have := h' j₀ hj₀
    rwa [pco_swap, ite_eq_right hlj.symm] at this)
  simp only [emeas, ite_eq_right hne, ite_eq_right hne']
  rw [natAbs_finsetGcd_single hj₀ hP, natAbs_finsetGcd_pair hj₀ hl fun b hb hbj hbl => by
    rw [pco_swap, ite_eq_right hbl, hP b hb hbj], pco_swap, pco_swap, ite_eq_right hlj.symm,
      ite_eq_left rfl]
  exact natAbs_gcd_lt hg hnd

-- One first coordinate that divides a second coordinate elsewhere: an elementary isometry kills
-- it.
private theorem stepOK_elem_kill (hj₀ : j₀ ∈ restCoords S σ) (hg : pco W a j₀ ≠ 0)
    (hP : ∀ b ∈ restCoords S σ, b ≠ j₀ → pco W a b = 0) {l : B.ι}
    (hl : l ∈ restCoords S σ) (hlj : l ≠ j₀) (hQl : qco W a l ≠ 0) (hd : pco W a j₀ ∣ qco W a l) :
    StepOK W S σ a := by
  set c : ℤ := -(qco W a l / pco W a j₀)
  let G : HIso (-ε) B B := HIso.elem (c • BHom.ofLin (A := B) (B := B) (B.unit j₀ l))
  have hP' : ∀ k, pco (G.comp W) a k = pco W a k := fun k => pco_elem _ k
  have hQ' : ∀ k, qco (G.comp W) a k = if k = l then 0 else qco W a k := fun k => by
    rw [qco_elem_unit]
    by_cases hkl : k = l
    · subst hkl
      rw [ite_eq_left rfl, ite_eq_right hlj, ite_eq_left rfl]
      have := Int.ediv_mul_cancel hd
      simp only [c]
      linear_combination -this
    · rw [ite_eq_right hkl, ite_eq_right hkl]
      by_cases hkj : k = j₀
      · subst hkj
        rw [ite_eq_left rfl, hP l hl hlj]
        ring
      · rw [ite_eq_right hkj]
        ring
  refine ⟨G, fun a' ha' => HIso.elem_unit_f_basis c (ne_of_mem_restCoords hj₀ ha')
    (ne_of_mem_restCoords hl ha'),
    fun h1 => (reach_elem_iff _).1 h1, lex4_thd ?_ ?_ ?_⟩
  · have hne : ¬ ∀ b ∈ restCoords S σ, pco W a b = 0 := fun h' => hg (h' j₀ hj₀)
    have hPf : pco (G.comp W) a = pco W a := funext hP'
    simp only [emeas, hPf, ite_eq_right hne]
  · simp only [emeas, hP']
  · simp only [emeas]
    refine card_filter_lt hl ⟨hQl, hP l hl hlj⟩ (by rw [hQ', ite_eq_left rfl]; simp) fun b hb hbl =>
      ?_
    rw [hQ', ite_eq_right hbl, hP']

-- One first and one second coordinate, the second larger: an elementary isometry makes it
-- smaller.
private theorem stepOK_elem_reduce (hε1 : ε = 1) (hj₀ : j₀ ∈ restCoords S σ) (hg : pco W a j₀ ≠ 0)
    (hlt : (pco W a j₀).natAbs < (qco W a j₀).natAbs) :
    StepOK W S σ a := by
  set c : ℤ := -(Int.sign (qco W a j₀) * Int.sign (pco W a j₀))
  let G : HIso (-ε) B B := HIso.elem (c • BHom.ofLin (A := B) (B := B) (B.unit j₀ j₀))
  have hP' : ∀ k, pco (G.comp W) a k = pco W a k := fun k => pco_elem _ k
  have hPf : pco (G.comp W) a = pco W a := funext hP'
  have hQ' : ∀ k, qco (G.comp W) a k = if k = j₀ then qco W a j₀ + 2 * c * pco W a j₀ else qco W a
      k := fun k => by
    rw [qco_elem_unit]
    by_cases hkj : k = j₀
    · subst hkj
      simp only [↓reduceIte, hε1]
      ring
    · simp only [ite_eq_right hkj]
      ring
  have hred : (qco W a j₀ + 2 * c * pco W a j₀).natAbs < (qco W a j₀).natAbs := by
    have hQ0 : qco W a j₀ ≠ 0 := fun h0 => by rw [h0] at hlt; simp at hlt
    simp only [c]
    rcases lt_or_gt_of_ne hQ0 with h1 | h1 <;> rcases lt_or_gt_of_ne hg with h2 | h2 <;>
      simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h1, h2] <;> omega
  refine ⟨G, fun a' ha' => HIso.elem_unit_f_basis c (ne_of_mem_restCoords hj₀ ha')
    (ne_of_mem_restCoords hj₀ ha'),
    fun h1 => (reach_elem_iff _).1 h1, lex4_fth ?_ ?_ ?_ ?_⟩
  · have hne : ¬ ∀ b ∈ restCoords S σ, pco W a b = 0 := fun h' => hg (h' j₀ hj₀)
    simp only [emeas, hPf, ite_eq_right hne]
  · simp only [emeas, hPf]
  · simp only [emeas, hPf]
    refine card_filter_eq fun b hb => ?_
    rw [hQ']
    by_cases hbj : b = j₀
    · subst hbj
      simp [hg]
    · rw [ite_eq_right hbj]
  · simp only [emeas]
    refine Finset.sum_lt_sum (fun b hb => ?_) ⟨j₀, hj₀, ?_⟩
    · rw [hQ']
      by_cases hbj : b = j₀
      · subst hbj
        rw [ite_eq_left rfl]
        exact hred.le
      · rw [ite_eq_right hbj]
    · rw [hQ', ite_eq_left rfl]
      exact hred

-- One first and one second coordinate, the second smaller and nonzero: a swap lowers the gcd.
private theorem stepOK_swap_small (hε : ε * ε = 1) (hj₀ : j₀ ∈ restCoords S σ) (hg : pco W a j₀ ≠ 0)
    (hP : ∀ b ∈ restCoords S σ, b ≠ j₀ → pco W a b = 0) (hQj : qco W a j₀ ≠ 0)
    (hlt : (qco W a j₀).natAbs < (pco W a j₀).natAbs) : StepOK W S σ a := by
  refine ⟨HIso.swap hε {j₀}, fun a' ha' => HIso.swap_f_basis hε (ne_of_mem_restCoords hj₀ ha'),
    fun h1 => (reach_swap_iff hε _).1 h1, lex4_fst ?_⟩
  have hne : ¬ ∀ b ∈ restCoords S σ, pco W a b = 0 := fun h' => hg (h' j₀ hj₀)
  have hne' : ¬ ∀ b ∈ restCoords S σ, pco ((HIso.swap hε {j₀}).comp W) a b = 0 := fun h' => hQj (by
    have := h' j₀ hj₀
    rwa [pco_swap, ite_eq_left rfl] at this)
  simp only [emeas, ite_eq_right hne, ite_eq_right hne']
  rw [natAbs_finsetGcd_single hj₀ hP, natAbs_finsetGcd_single hj₀ fun b hb hbj => by
    rw [pco_swap, ite_eq_right hbj, hP b hb hbj], pco_swap, ite_eq_left rfl]
  exact hlt

-- One step of the Euclidean algorithm.
theorem Good.stepOK (hε : ε * ε = 1) (h : Good W S σ) (ha : a ∉ S)
    (hnd : ¬ EDone W a (restCoords S σ)) :
    StepOK W S σ a := by
  obtain ⟨α, β, hprim⟩ := h.exists_primitive hε ha
  obtain ⟨c, hiso⟩ := h.exists_isotropic hε
  change ∑ b ∈ restCoords S σ, (α b * pco W a b + β b * qco W a b) = 1 at hprim
  change ∑ b ∈ restCoords S σ, qco W a b * pco W a b = (1 + ε) * c at hiso
  by_cases hA : ∃ j ∈ restCoords S σ, ∃ l ∈ restCoords S σ, j ≠ l ∧ pco W a j ≠ 0 ∧ pco W a l ≠ 0
  · obtain ⟨j, hj, l, hl, hjl, hPj, hPl⟩ := hA
    exact stepOK_block hj hl hjl hPj hPl
  by_cases hB : ∀ b ∈ restCoords S σ, pco W a b = 0
  · by_cases hQ : ∃ j ∈ restCoords S σ, qco W a j ≠ 0
    · obtain ⟨j, hj, hQj⟩ := hQ
      exact stepOK_swap_zero hε hj hQj hB
    · push Not at hQ
      rw [Finset.sum_eq_zero fun b hb => by rw [hB b hb, hQ b hb, mul_zero, mul_zero, add_zero]]
        at hprim
      exact absurd hprim zero_ne_one
  push Not at hA hB
  obtain ⟨j₀, hj₀, hg⟩ := hB
  have hP : ∀ b ∈ restCoords S σ, b ≠ j₀ → pco W a b = 0 := fun b hb hbj =>
    hA j₀ hj₀ b hb (Ne.symm hbj) hg
  by_cases hC : ∃ l ∈ restCoords S σ, l ≠ j₀ ∧ qco W a l ≠ 0
  · obtain ⟨l, hl, hlj, hQl⟩ := hC
    by_cases hd : pco W a j₀ ∣ qco W a l
    · exact stepOK_elem_kill hj₀ hg hP hl hlj hQl hd
    · exact stepOK_swap_ndvd hε hj₀ hg hP hl hlj hd
  push Not at hC
  have hzero : ∀ b ∈ restCoords S σ, b ≠ j₀ → α b * pco W a b + β b * qco W a b = 0 :=
      fun b hb hbj => by
    rw [hP b hb hbj, hC b hb hbj, mul_zero, mul_zero, add_zero]
  rw [Finset.sum_eq_single_of_mem j₀ hj₀ hzero] at hprim
  rw [Finset.sum_eq_single_of_mem j₀ hj₀ fun b hb hbj => by rw [hP b hb hbj, mul_zero]] at hiso
  by_cases hQ0 : qco W a j₀ = 0
  · refine absurd ⟨j₀, hj₀, ?_, hP, fun b hb => ?_⟩ hnd
    · rw [hQ0, mul_zero, add_zero] at hprim
      exact Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact hprim)
    · by_cases hbj : b = j₀
      · rw [hbj, hQ0]
      · exact hC b hb hbj
  rcases lt_trichotomy (qco W a j₀).natAbs (pco W a j₀).natAbs with hlt | heq | hgt
  · exact stepOK_swap_small hε hj₀ hg hP hQ0 hlt
  · exfalso
    have h1 : qco W a j₀ = pco W a j₀ ∨ qco W a j₀ = -pco W a j₀ := Int.natAbs_eq_natAbs_iff.1 heq
    have h2 : pco W a j₀ = 1 ∨ pco W a j₀ = -1 := by
      rcases h1 with h1 | h1
      · rw [h1] at hprim
        exact Int.eq_one_or_neg_one_of_mul_eq_one (show pco W a j₀ * (α j₀ + β j₀) = 1 by
          linear_combination hprim)
      · rw [h1] at hprim
        exact Int.eq_one_or_neg_one_of_mul_eq_one (show pco W a j₀ * (α j₀ - β j₀) = 1 by
          linear_combination hprim)
    have key : ∀ q p e c : ℤ, (e = 1 ∨ e = -1) → (q = p ∨ q = -p) → (p = 1 ∨ p = -1) →
        q * p = (1 + e) * c → False := by
      intro q p e c he h1 h2 h
      rcases he with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> omega
    exact key _ _ _ c (Int.eq_one_or_neg_one_of_mul_eq_one hε) h1 h2 hiso
  · rcases Int.eq_one_or_neg_one_of_mul_eq_one hε with hε1 | hε1
    · exact stepOK_elem_reduce hε1 hj₀ hg hgt
    · exfalso
      have h3 : qco W a j₀ * pco W a j₀ = 0 := by rw [hiso, hε1]; ring
      exact mul_ne_zero hQ0 hg h3

end MathlibExt.Topology.Annulus.Internal
