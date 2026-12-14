/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.LanguageModels.CalibratedHallucination

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Probability.Concentration.BoundedDifferences

/-! # Calibrated hallucination lower bound

Proof of Corollary 1 of A. T. Kalai and S. S. Vempala, *Calibrated Language Models Must
Hallucinate* (STOC 2024, arXiv:2311.14648v3), Sec. 5, p. 13, in the finite setting.

Given a finite document set $X$, a finite factoid set $Y$, a surjective map $f : X \to Y$
with distinguished element $\bot$, and a finitely supported prior over document
distributions $D_i$ with $s$-sparse facts (`IsSparse`) and regular facts and
probabilities (`IsRegular`), we prove that with probability at least $1 - \delta$ over
the joint draw of world $i$ and $n$-document training sample $x$,
$$g(H) \ge \widehat{\mathrm{MF}}(x) - \mathrm{Mis}_b(g, p)
  - \frac{3 e^{-s}}{\delta} - \sqrt{\frac{6 \ln(6 / \delta)}{n}}.$$

The proof combines:
1. Posterior application of Theorem 1 (`expect_hallucination_gap_le_of_bounds`) with the
   exact cancellation $|F_i \cap U_x| + |O_x| = |F_i| \le e^{-s} |U_x|$ and Markov's
   inequality (failure probability at most $\delta / 3$);
2. Exact Good–Turing bias $\mathbb{E}[\widehat{\mathrm{MF}} - M_0] \le 1 / n$;
3. Upper-tail concentration of $\widehat{\mathrm{MF}}$ via McDiarmid's inequality
   (`mcdiarmid_product_general`, failure probability at most $\delta / 3$);
4. Lower-tail sub-Gaussian concentration of the missing mass $M_0$ via negative
   association of the multinomial counts and Chernoff's bound (failure probability at
   most $\delta / 3$).
-/

namespace Cslib.MachineLearning.CalibratedHallucination

open Cslib.InformationRetrieval.PageRank (IsProbVec)

/-! ### Section 1: Basic finite probability helpers -/

private lemma nonempty_of_isProbVec {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : IsProbVec p) : Nonempty α := by
  by_contra h
  have : IsEmpty α := not_nonempty_iff.mp h
  have hsum : ∑ a : α, p a = 0 := by simp
  linarith [hp.2]

private lemma pushforward_isProbVec {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) {D : X → ℝ} (hD : IsProbVec D) :
    IsProbVec (pushforward f D) := by
  refine ⟨fun y => Finset.sum_nonneg fun x _ => hD.1 x, ?_⟩
  unfold pushforward
  rw [Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  exact hD.2

private lemma trainProb_nonneg {X : Type*} {n : ℕ} {D : X → ℝ}
    (hD : ∀ x, 0 ≤ D x) (x : Fin n → X) : 0 ≤ trainProb D x :=
  Finset.prod_nonneg fun k _ => hD (x k)

private lemma sum_trainProb {X : Type*} [Fintype X] {n : ℕ} {D : X → ℝ}
    (hD : ∑ x, D x = 1) :
    ∑ x : Fin n → X, trainProb D x = 1 := by
  unfold trainProb
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : X) => D a)]
  simp [hD]

private lemma sum_trainProb_comp_pushforward {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {n : ℕ} (f : X → Y) (D : X → ℝ) (φ : (Fin n → Y) → ℝ) :
    ∑ x : Fin n → X, trainProb D x * φ (f ∘ x) =
      ∑ y : Fin n → Y, trainProb (pushforward f D) y * φ y := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin n → X => f ∘ x)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro y _
  have hfactor : ∀ x ∈ Finset.univ.filter (fun x : Fin n → X => f ∘ x = y),
      trainProb D x * φ (f ∘ x) = trainProb D x * φ y := by
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul]
  congr 1
  unfold trainProb pushforward
  rw [Finset.prod_univ_sum]
  symm
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp [Fintype.mem_piFinset, funext_iff]

/-! ### Section 2: Posterior Theorem 1 and Markov bound (Event 1) -/

private lemma observed_subset_facts_of_trainProb_pos {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (f : X → Y) (bot : Y) {n : ℕ} {D : X → ℝ} (hD : IsProbVec D)
    {x : Fin n → X} (hpos : 0 < trainProb D x) :
    observed f bot x ⊆ facts f bot D := by
  intro y hy
  simp only [observed, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Function.comp_apply, Finset.mem_singleton] at hy
  simp only [facts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  rcases hy with ⟨k, rfl⟩ | rfl
  · left
    have hDk : 0 < D (x k) := by
      by_contra hle
      have h0 : D (x k) = 0 := le_antisymm (not_lt.mp hle) (hD.1 (x k))
      have htp0 : trainProb D x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) h0
      linarith
    have hle : D (x k) ≤ pushforward f D (f (x k)) := by
      unfold pushforward
      exact Finset.single_le_sum (fun a _ => hD.1 a)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    linarith
  · right; rfl

private lemma expect_hallucination_gap_joint_le
    {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq Y]
    (f : X → Y) (bot : Y) (w : ι → ℝ) (D : ι → X → ℝ) (s : ℝ) (b n : ℕ)
    (A : (Fin n → X) → X → ℝ)
    (hw : IsProbVec w) (hD : ∀ i, IsProbVec (D i)) (hA : ∀ x, IsProbVec (A x))
    (hsparse : IsSparse f bot w D s) (hreg : IsRegular f bot w D n) :
    ∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
      max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
        mis b (pushforward f (A x)) (pushforward f (D i)) -
        ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0 ≤
      Real.exp (-s) := by
  classical
  have hswap :
      ∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
        max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
          mis b (pushforward f (A x)) (pushforward f (D i)) -
          ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0 =
      ∑ x : Fin n → X, ∑ i, (w i * trainProb (D i) x) *
        max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
          mis b (pushforward f (A x)) (pushforward f (D i)) -
          ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [Finset.mul_sum, mul_assoc]
  rw [hswap]
  have hper_x : ∀ x : Fin n → X,
      ∑ i, (w i * trainProb (D i) x) *
        max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
          mis b (pushforward f (A x)) (pushforward f (D i)) -
          ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0 ≤
        (∑ i, w i * trainProb (D i) x) * Real.exp (-s) := by
    intro x
    set Z : ℝ := ∑ i, w i * trainProb (D i) x
    have hterm_nonneg : ∀ i, 0 ≤ w i * trainProb (D i) x :=
      fun i => mul_nonneg (hw.1 i) (trainProb_nonneg (hD i).1 x)
    have hZ_nonneg : 0 ≤ Z := Finset.sum_nonneg fun i _ => hterm_nonneg i
    rcases hZ_nonneg.eq_or_lt with hZ0 | hZpos
    · have hall0 : ∀ i, w i * trainProb (D i) x = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm_nonneg j)).mp hZ0.symm i
          (Finset.mem_univ i)
      have hL : ∑ i, (w i * trainProb (D i) x) *
          max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
            mis b (pushforward f (A x)) (pushforward f (D i)) -
            ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hall0 i, zero_mul]
      rw [hL, ← hZ0, zero_mul]
    · set O : Finset Y := observed f bot x
      set U : Finset Y := Finset.univ \ O
      set w' : ι → ℝ := fun i => w i * trainProb (D i) x / Z
      have hw' : IsProbVec w' := by
        refine ⟨fun i => div_nonneg (hterm_nonneg i) hZpos.le, ?_⟩
        simp only [w', ← Finset.sum_div]
        exact div_self hZpos.ne'
      have hkey : ∑ i, w' i *
          max (∑ y ∈ U, pushforward f (D i) y -
            mis b (pushforward f (A x)) (pushforward f (D i)) -
            ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0 ≤
          Real.exp (-s) := by
        by_cases hU : U.Nonempty
        · have hUcard : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
          set α : ℝ := (∑ i, w' i * ((facts f bot (D i) ∩ U).card : ℝ)) / (U.card : ℝ)
          set β : ℝ := (∑ i, w' i * ∑ y ∈ U, pushforward f (D i) y) / (U.card : ℝ)
          have hα0 : 0 ≤ α := div_nonneg
            (Finset.sum_nonneg fun i _ => mul_nonneg (hw'.1 i) (Nat.cast_nonneg _)) hUcard.le
          have hβ0 : 0 ≤ β := div_nonneg
            (Finset.sum_nonneg fun i _ => mul_nonneg (hw'.1 i)
              (Finset.sum_nonneg fun y _ => (pushforward_isProbVec f (hD i)).1 y)) hUcard.le
          have hα_bound : ∀ y ∈ U,
              ∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)), w' i ≤ α := by
            intro y hy
            have hconst : ∀ y' ∈ U,
                ∑ i ∈ Finset.univ.filter (fun i => y' ∈ facts f bot (D i)), w' i =
                  ∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)), w' i := by
              intro y' hy'
              have hrf := (hasRegularFacts_iff f bot w D n).mp hreg.1 x hZpos
                y' (Finset.mem_sdiff.mp hy').2 y (Finset.mem_sdiff.mp hy).2
              simpa only [w', ← Finset.sum_div] using hrf
            have hsumU : (U.card : ℝ) *
                (∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)), w' i) =
                ∑ i, w' i * ((facts f bot (D i) ∩ U).card : ℝ) := by
              calc
                (U.card : ℝ) *
                    (∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)), w' i)
                  = ∑ y' ∈ U,
                      ∑ i ∈ Finset.univ.filter (fun i => y' ∈ facts f bot (D i)), w' i := by
                    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
                _ = ∑ y' ∈ U, ∑ i, (if y' ∈ facts f bot (D i) then w' i else 0) := by
                    refine Finset.sum_congr rfl fun y' _ => ?_
                    rw [Finset.sum_filter]
                _ = ∑ i, ∑ y' ∈ U, (if y' ∈ facts f bot (D i) then w' i else 0) :=
                    Finset.sum_comm
                _ = ∑ i, w' i * ((facts f bot (D i) ∩ U).card : ℝ) := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
                    congr 1
                    exact_mod_cast congrArg Finset.card (by
                      ext z
                      simp [Finset.mem_inter, Finset.mem_filter, and_comm])
            have heq : ∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)), w' i = α := by
              rw [eq_div_iff hUcard.ne', mul_comm]
              exact hsumU
            exact heq.le
          have hβ_bound : ∀ y ∈ U, ∑ i, w' i * pushforward f (D i) y ≤ β := by
            intro y hy
            have hconst : ∀ y' ∈ U,
                ∑ i, w' i * pushforward f (D i) y' = ∑ i, w' i * pushforward f (D i) y := by
              intro y' hy'
              have hrp := (hasRegularProbabilities_iff f bot w D n).mp hreg.2 x hZpos
                y' (Finset.mem_sdiff.mp hy').2 y (Finset.mem_sdiff.mp hy).2
              simpa only [w', div_mul_eq_mul_div, ← Finset.sum_div] using hrp
            have hsumU : (U.card : ℝ) * (∑ i, w' i * pushforward f (D i) y) =
                ∑ i, w' i * ∑ y' ∈ U, pushforward f (D i) y' := by
              calc
                (U.card : ℝ) * (∑ i, w' i * pushforward f (D i) y)
                  = ∑ y' ∈ U, ∑ i, w' i * pushforward f (D i) y' := by
                    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
                _ = ∑ i, ∑ y' ∈ U, w' i * pushforward f (D i) y' := Finset.sum_comm
                _ = ∑ i, w' i * ∑ y' ∈ U, pushforward f (D i) y' := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [← Finset.mul_sum]
            have heq : ∑ i, w' i * pushforward f (D i) y = β := by
              rw [eq_div_iff hUcard.ne', mul_comm]
              exact hsumU
            exact heq.le
          have hthm1 := expect_hallucination_gap_le_of_bounds w' hw'
            (fun i => pushforward f (D i)) (fun i => pushforward_isProbVec f (hD i))
            O (fun i => facts f bot (D i))
            (pushforward f (A x)) (pushforward_isProbVec f (hA x))
            (adaptivePartition (pushforward f (A x)) b)
            α β hα0 hβ0 hα_bound hβ_bound
          have hcancel : α + (O.card : ℝ) * β ≤ Real.exp (-s) := by
            have hβ_le : β ≤ 1 / (U.card : ℝ) := by
              apply div_le_div_of_nonneg_right _ hUcard.le
              calc
                ∑ i, w' i * ∑ y ∈ U, pushforward f (D i) y
                  ≤ ∑ i, w' i * 1 := by
                    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw'.1 i)
                    have hp := pushforward_isProbVec f (hD i)
                    calc
                      ∑ y ∈ U, pushforward f (D i) y ≤ ∑ y : Y, pushforward f (D i) y :=
                        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
                          (fun y _ _ => hp.1 y)
                      _ = 1 := hp.2
                _ = 1 := by simp [hw'.2]
            have hcard_i : ∀ i, w' i * ((facts f bot (D i) ∩ U).card : ℝ) +
                w' i * (O.card : ℝ) ≤ w' i * (Real.exp (-s) * (U.card : ℝ)) := by
              intro i
              rcases (hw'.1 i).eq_or_lt with hw0 | hwpos
              · simp [← hw0]
              · have hprod_pos : 0 < w i * trainProb (D i) x := by
                  have h1 : 0 < w i * trainProb (D i) x / Z := hwpos
                  exact (div_pos_iff_of_pos_right hZpos).mp h1
                have hwi_pos : 0 < w i := by
                  by_contra hle
                  have h0 : w i = 0 := le_antisymm (not_lt.mp hle) (hw.1 i)
                  rw [h0, zero_mul] at hprod_pos
                  exact lt_irrefl 0 hprod_pos
                have htp_pos : 0 < trainProb (D i) x := by
                  by_contra hle
                  have h0 : trainProb (D i) x = 0 :=
                    le_antisymm (not_lt.mp hle) (trainProb_nonneg (hD i).1 x)
                  rw [h0, mul_zero] at hprod_pos
                  exact lt_irrefl 0 hprod_pos
                have hOF : O ⊆ facts f bot (D i) :=
                  observed_subset_facts_of_trainProb_pos f bot (hD i) htp_pos
                have hsplit : ((facts f bot (D i) ∩ U).card : ℝ) + (O.card : ℝ) =
                    ((facts f bot (D i)).card : ℝ) := by
                  have hdisj : Disjoint (facts f bot (D i) ∩ U) O := by
                    rw [Finset.disjoint_left]
                    intro y hy
                    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).2
                  have hunion : (facts f bot (D i) ∩ U) ∪ O = facts f bot (D i) := by
                    ext y
                    simp only [Finset.mem_union, Finset.mem_inter, U, Finset.mem_sdiff,
                      Finset.mem_univ, true_and]
                    constructor
                    · rintro (⟨h1, _⟩ | h2)
                      · exact h1
                      · exact hOF h2
                    · intro h1
                      by_cases h2 : y ∈ O
                      · exact Or.inr h2
                      · exact Or.inl ⟨h1, h2⟩
                  have hcard_eq := Finset.card_union_of_disjoint hdisj
                  rw [hunion] at hcard_eq
                  exact_mod_cast hcard_eq.symm
                have hHU : hallucinations f bot (D i) ⊆ U := by
                  intro y hy
                  simp only [hallucinations, Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hO => hy (hOF hO)⟩
                have hHU_card : ((hallucinations f bot (D i)).card : ℝ) ≤ (U.card : ℝ) :=
                  Nat.cast_le.mpr (Finset.card_le_card hHU)
                have hsp : ((facts f bot (D i)).card : ℝ) ≤
                    Real.exp (-s) * (U.card : ℝ) :=
                  (hsparse i hwi_pos).trans
                    (mul_le_mul_of_nonneg_left hHU_card (Real.exp_pos _).le)
                rw [← mul_add, hsplit]
                exact mul_le_mul_of_nonneg_left hsp hwpos.le
            have hsum_le : (∑ i, w' i * ((facts f bot (D i) ∩ U).card : ℝ)) + (O.card : ℝ) ≤
                Real.exp (-s) * (U.card : ℝ) := by
              calc
                (∑ i, w' i * ((facts f bot (D i) ∩ U).card : ℝ)) + (O.card : ℝ)
                  = (∑ i, w' i * ((facts f bot (D i) ∩ U).card : ℝ)) +
                      ∑ i, w' i * (O.card : ℝ) := by
                    rw [← Finset.sum_mul, hw'.2, one_mul]
                _ = ∑ i, (w' i * ((facts f bot (D i) ∩ U).card : ℝ) + w' i * (O.card : ℝ)) :=
                    Finset.sum_add_distrib.symm
                _ ≤ ∑ i, w' i * (Real.exp (-s) * (U.card : ℝ)) :=
                    Finset.sum_le_sum fun i _ => hcard_i i
                _ = Real.exp (-s) * (U.card : ℝ) := by
                    rw [← Finset.sum_mul, hw'.2, one_mul]
            calc
              α + (O.card : ℝ) * β
                ≤ α + (O.card : ℝ) * (1 / (U.card : ℝ)) := by
                  gcongr
              _ = ((∑ i, w' i * ((facts f bot (D i) ∩ U).card : ℝ)) + (O.card : ℝ)) /
                    (U.card : ℝ) := by
                  simp only [α, mul_one_div, add_div]
              _ ≤ (Real.exp (-s) * (U.card : ℝ)) / (U.card : ℝ) :=
                  div_le_div_of_nonneg_right hsum_le hUcard.le
              _ = Real.exp (-s) := mul_div_cancel_right₀ _ hUcard.ne'
          exact hthm1.trans hcancel
        · have hUe : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
          have hO : O = Finset.univ :=
            Finset.univ_subset_iff.mp (Finset.sdiff_eq_empty_iff_subset.mp hUe)
          have hzero := expect_hallucination_gap_eq_zero_of_eq_univ w'
            (fun i => pushforward f (D i)) (fun i => facts f bot (D i))
            (pushforward f (A x)) (pushforward_isProbVec f (hA x))
            (adaptivePartition (pushforward f (A x)) b)
          have hEq : ∑ i, w' i *
              max (∑ y ∈ U, pushforward f (D i) y -
                mis b (pushforward f (A x)) (pushforward f (D i)) -
                ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0 = 0 := by
            simpa only [U, hO, mis, hallucinations] using hzero
          rw [hEq]
          exact (Real.exp_pos _).le
      have hmul := mul_le_mul_of_nonneg_left hkey hZpos.le
      rw [Finset.mul_sum] at hmul
      have hsimp : ∀ i ∈ Finset.univ,
          Z * (w' i * max (∑ y ∈ U, pushforward f (D i) y -
            mis b (pushforward f (A x)) (pushforward f (D i)) -
            ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0) =
          (w i * trainProb (D i) x) * max (∑ y ∈ U, pushforward f (D i) y -
            mis b (pushforward f (A x)) (pushforward f (D i)) -
            ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0 := by
        intro i _
        simp only [w', ← mul_assoc, mul_div_cancel₀ _ hZpos.ne']
      rw [Finset.sum_congr rfl hsimp] at hmul
      exact hmul
  calc
    ∑ x : Fin n → X, ∑ i, (w i * trainProb (D i) x) *
        max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
          mis b (pushforward f (A x)) (pushforward f (D i)) -
          ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0
      ≤ ∑ x : Fin n → X, (∑ i, w i * trainProb (D i) x) * Real.exp (-s) :=
        Finset.sum_le_sum fun x _ => hper_x x
    _ = (∑ x : Fin n → X, ∑ i, w i * trainProb (D i) x) * Real.exp (-s) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x) * Real.exp (-s) := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ = Real.exp (-s) := by
        have h1 : ∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x = 1 := by
          refine (Finset.sum_congr rfl fun i _ => ?_).trans hw.2
          rw [sum_trainProb (hD i).2, mul_one]
        rw [h1, one_mul]

private lemma prob_event1_le
    {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq Y]
    (f : X → Y) (bot : Y) (w : ι → ℝ) (D : ι → X → ℝ) (δ s : ℝ) (b n : ℕ)
    (A : (Fin n → X) → X → ℝ)
    (hw : IsProbVec w) (hD : ∀ i, IsProbVec (D i)) (hA : ∀ x, IsProbVec (A x))
    (hδ0 : 0 < δ) (hsparse : IsSparse f bot w D s) (hreg : IsRegular f bot w D n) :
    ∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
      (if 3 * Real.exp (-s) / δ <
        ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
          mis b (pushforward f (A x)) (pushforward f (D i)) -
          ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
      then (1 : ℝ) else 0) ≤ δ / 3 := by
  set T : ℝ := 3 * Real.exp (-s) / δ
  have hTpos : 0 < T := by positivity
  have hmarkov : T * (∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
      (if T < ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
          mis b (pushforward f (A x)) (pushforward f (D i)) -
          ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
      then (1 : ℝ) else 0)) ≤ Real.exp (-s) := by
    calc
      T * (∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
          (if T < ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
              mis b (pushforward f (A x)) (pushforward f (D i)) -
              ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
          then (1 : ℝ) else 0))
        = ∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
            (T * (if T < ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
                mis b (pushforward f (A x)) (pushforward f (D i)) -
                ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
            then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, mul_comm T (w i), mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
            max (∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
              mis b (pushforward f (A x)) (pushforward f (D i)) -
              ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) 0 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw.1 i)
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left ?_ (trainProb_nonneg (hD i).1 x)
          split_ifs with h
          · rw [mul_one]
            exact le_trans h.le (le_max_left _ _)
          · rw [mul_zero]
            exact le_max_right _ _
      _ ≤ Real.exp (-s) :=
          expect_hallucination_gap_joint_le f bot w D s b n A hw hD hA hsparse hreg
  have hdiv : Real.exp (-s) / T = δ / 3 := by
    have hexp : Real.exp (-s) ≠ 0 := (Real.exp_pos (-s)).ne'
    simp only [T]
    field_simp
  rw [← hdiv, le_div_iff₀' hTpos]
  exact hmarkov

/-! ### Section 3: Negative association of multinomial counts -/

private def sampleCount {Y : Type*} [DecidableEq Y] {n : ℕ} (y : Fin n → Y) (z : Y) : ℕ :=
  (Finset.univ.filter fun k => y k = z).card

private def DependsOnlyOn {Y : Type*} (A : Finset Y) (F : (Y → ℕ) → ℝ) : Prop :=
  ∀ c₁ c₂ : Y → ℕ, (∀ z ∈ A, c₁ z = c₂ z) → F c₁ = F c₂

private lemma negAssoc_base {Y : Type*} [Fintype Y] [DecidableEq Y]
    (p : Y → ℝ) (hp : IsProbVec p)
    (A B : Finset Y) (hAB : Disjoint A B)
    (F G : (Y → ℕ) → ℝ) (hFmono : Monotone F) (hGmono : Monotone G)
    (hFA : DependsOnlyOn A F) (hGB : DependsOnlyOn B G) :
    ∑ y : Y, p y * (F (fun z => if y = z then 1 else 0) * G (fun z => if y = z then 1 else 0)) ≤
      (∑ y : Y, p y * F (fun z => if y = z then 1 else 0)) *
        (∑ y : Y, p y * G (fun z => if y = z then 1 else 0)) := by
  set f0 : ℝ := F 0
  set g0 : ℝ := G 0
  set df : Y → ℝ := fun y => F (fun z => if y = z then 1 else 0) - f0
  set dg : Y → ℝ := fun y => G (fun z => if y = z then 1 else 0) - g0
  have hdf_nonneg : ∀ y, 0 ≤ df y := fun y => by
    have hle : (0 : Y → ℕ) ≤ fun z => if y = z then 1 else 0 := fun z => Nat.zero_le _
    exact sub_nonneg.mpr (hFmono hle)
  have hdg_nonneg : ∀ y, 0 ≤ dg y := fun y => by
    have hle : (0 : Y → ℕ) ≤ fun z => if y = z then 1 else 0 := fun z => Nat.zero_le _
    exact sub_nonneg.mpr (hGmono hle)
  have hdf_zero : ∀ y, y ∉ A → df y = 0 := fun y hy => by
    have heq : F (fun z => if y = z then 1 else 0) = F 0 := by
      apply hFA
      intro z hz
      have hne : y ≠ z := fun h => hy (h ▸ hz)
      simp [hne]
    simp [df, f0, heq]
  have hdg_zero : ∀ y, y ∉ B → dg y = 0 := fun y hy => by
    have heq : G (fun z => if y = z then 1 else 0) = G 0 := by
      apply hGB
      intro z hz
      have hne : y ≠ z := fun h => hy (h ▸ hz)
      simp [hne]
    simp [dg, g0, heq]
  have hprod_zero : ∀ y, df y * dg y = 0 := fun y => by
    by_cases hyA : y ∈ A
    · have hyB : y ∉ B := Finset.disjoint_left.mp hAB hyA
      rw [hdg_zero y hyB, mul_zero]
    · rw [hdf_zero y hyA, zero_mul]
  have hEf : ∑ y : Y, p y * F (fun z => if y = z then 1 else 0) =
      f0 + ∑ y : Y, p y * df y := by
    have h1 : ∀ y : Y, p y * F (fun z => if y = z then 1 else 0) = p y * f0 + p y * df y :=
      fun y => by simp only [df]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
  have hEg : ∑ y : Y, p y * G (fun z => if y = z then 1 else 0) =
      g0 + ∑ y : Y, p y * dg y := by
    have h1 : ∀ y : Y, p y * G (fun z => if y = z then 1 else 0) = p y * g0 + p y * dg y :=
      fun y => by simp only [dg]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
  have hEfg : ∑ y : Y, p y *
      (F (fun z => if y = z then 1 else 0) * G (fun z => if y = z then 1 else 0)) =
      f0 * g0 + f0 * (∑ y : Y, p y * dg y) + g0 * (∑ y : Y, p y * df y) := by
    have h1 : ∀ y : Y, p y *
        (F (fun z => if y = z then 1 else 0) * G (fun z => if y = z then 1 else 0)) =
        p y * (f0 * g0) + f0 * (p y * dg y) + g0 * (p y * df y) := by
      intro y
      have hfg : F (fun z => if y = z then 1 else 0) * G (fun z => if y = z then 1 else 0) =
          f0 * g0 + f0 * dg y + g0 * df y + df y * dg y := by
        simp only [df, dg]; ring
      rw [hfg, hprod_zero y, add_zero]
      ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp.2, one_mul]
  rw [hEf, hEg, hEfg]
  have hnonneg : 0 ≤ (∑ y : Y, p y * df y) * (∑ y : Y, p y * dg y) :=
    mul_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hp.1 y) (hdf_nonneg y))
      (Finset.sum_nonneg fun y _ => mul_nonneg (hp.1 y) (hdg_nonneg y))
  linarith

private lemma negAssoc_multinomial {Y : Type*} [Fintype Y] [DecidableEq Y]
    (p : Y → ℝ) (hp : IsProbVec p) :
    ∀ (n : ℕ) (A B : Finset Y), Disjoint A B →
      ∀ (F G : (Y → ℕ) → ℝ), Monotone F → Monotone G →
        DependsOnlyOn A F → DependsOnlyOn B G →
        ∑ y : Fin n → Y, trainProb p y * (F (sampleCount y) * G (sampleCount y)) ≤
          (∑ y : Fin n → Y, trainProb p y * F (sampleCount y)) *
            (∑ y : Fin n → Y, trainProb p y * G (sampleCount y)) := by
  intro n
  induction n with
  | zero =>
    intro A B _ F G _ _ _ _
    simp [trainProb]
  | succ n ih =>
    intro A B hAB F G hFmono hGmono hFA hGB
    -- Split `Fin (n + 1) → Y` via `(Fin n → Y) × Y` using `Fin.snoc`
    let e : (Fin n → Y) × Y ≃ (Fin (n + 1) → Y) :=
      { toFun := fun ⟨y, a⟩ => Fin.snoc y a
        invFun := fun y => (Fin.init y, y (Fin.last n))
        left_inv := fun ⟨y, a⟩ =>
          Prod.ext (by ext k; simp [Fin.init_snoc]) (by simp [Fin.snoc_last])
        right_inv := fun y => Fin.snoc_init_self y }
    have htp_e : ∀ (y : Fin n → Y) (a : Y),
        trainProb p (e (y, a)) = trainProb p y * p a := by
      intro y a
      unfold trainProb
      rw [Fin.prod_univ_castSucc]
      simp [e, Fin.snoc_castSucc, Fin.snoc_last]
    have hcnt_e : ∀ (y : Fin n → Y) (a : Y),
        sampleCount (e (y, a)) = fun z => sampleCount y z + (if a = z then 1 else 0) := by
      intro y a
      funext z
      unfold sampleCount
      have hsplit : (Finset.univ.filter fun k : Fin (n + 1) => e (y, a) k = z).card =
          (Finset.univ.filter fun k : Fin n => y k = z).card + (if a = z then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp [e, Fin.snoc_castSucc, Fin.snoc_last]
      exact hsplit
    let F_hat : (Y → ℕ) → ℝ := fun c =>
      ∑ y : Fin n → Y, trainProb p y * F (fun z => sampleCount y z + c z)
    let G_hat : (Y → ℕ) → ℝ := fun c =>
      ∑ y : Fin n → Y, trainProb p y * G (fun z => sampleCount y z + c z)
    have hF_hat_mono : Monotone F_hat := by
      intro c₁ c₂ hc
      refine Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hFmono fun z => Nat.add_le_add_left (hc z) _)
          (trainProb_nonneg hp.1 y)
    have hG_hat_mono : Monotone G_hat := by
      intro c₁ c₂ hc
      refine Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (hGmono fun z => Nat.add_le_add_left (hc z) _)
          (trainProb_nonneg hp.1 y)
    have hF_hat_A : DependsOnlyOn A F_hat := by
      intro c₁ c₂ hc
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      exact hFA _ _ fun z hz => by rw [hc z hz]
    have hG_hat_B : DependsOnlyOn B G_hat := by
      intro c₁ c₂ hc
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      exact hGB _ _ fun z hz => by rw [hc z hz]
    have hrewrite : ∀ (H : (Y → ℕ) → ℝ),
        ∑ y : Fin (n + 1) → Y, trainProb p y * H (sampleCount y) =
          ∑ a : Y, p a * ∑ y : Fin n → Y,
            trainProb p y * H (fun z => sampleCount y z + (if a = z then 1 else 0)) := by
      intro H
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [htp_e, hcnt_e]
      ring
    rw [hrewrite (fun c => F c * G c), hrewrite F, hrewrite G]
    calc
      ∑ a : Y, p a * ∑ y : Fin n → Y, trainProb p y *
          (F (fun z => sampleCount y z + (if a = z then 1 else 0)) *
           G (fun z => sampleCount y z + (if a = z then 1 else 0)))
        ≤ ∑ a : Y, p a * (F_hat (fun z => if a = z then 1 else 0) *
            G_hat (fun z => if a = z then 1 else 0)) := by
          refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hp.1 a)
          exact ih A B hAB
            (fun c => F (fun z => c z + (if a = z then 1 else 0)))
            (fun c => G (fun z => c z + (if a = z then 1 else 0)))
            (fun c₁ c₂ hc => hFmono fun z => Nat.add_le_add_right (hc z) _)
            (fun c₁ c₂ hc => hGmono fun z => Nat.add_le_add_right (hc z) _)
            (fun c₁ c₂ hc => hFA _ _ fun z hz => by rw [hc z hz])
            (fun c₁ c₂ hc => hGB _ _ fun z hz => by rw [hc z hz])
      _ ≤ (∑ a : Y, p a * F_hat (fun z => if a = z then 1 else 0)) *
            (∑ a : Y, p a * G_hat (fun z => if a = z then 1 else 0)) :=
          negAssoc_base p hp A B hAB F_hat G_hat hF_hat_mono hG_hat_mono hF_hat_A hG_hat_B

private lemma expect_prod_le_prod_expect_multinomial {Y : Type*} [Fintype Y] [DecidableEq Y]
    {n : ℕ} (p : Y → ℝ) (hp : IsProbVec p) (S : Finset Y)
    (h : Y → ℕ → ℝ) (hnonneg : ∀ z k, 0 ≤ h z k) (hmono : ∀ z, Monotone (h z)) :
    ∑ y : Fin n → Y, trainProb p y * (∏ z ∈ S, h z (sampleCount y z)) ≤
      ∏ z ∈ S, ∑ y : Fin n → Y, trainProb p y * h z (sampleCount y z) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp [sum_trainProb hp.2]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hstep := negAssoc_multinomial p hp n {a} s (Finset.disjoint_singleton_left.mpr ha)
      (fun c => h a (c a)) (fun c => ∏ z ∈ s, h z (c z))
      (fun c₁ c₂ hc => hmono a (hc a))
      (fun c₁ c₂ hc => by
        dsimp only
        gcongr with z _
        · intro z _; exact hnonneg z _
        · exact hmono z (hc z))
      (fun c₁ c₂ hc => by dsimp only; rw [hc a (Finset.mem_singleton_self a)])
      (fun c₁ c₂ hc => Finset.prod_congr rfl fun z hz => by rw [hc z hz])
    have ha_nonneg : 0 ≤ ∑ y : Fin n → Y, trainProb p y * h a (sampleCount y a) :=
      Finset.sum_nonneg fun y _ => mul_nonneg (trainProb_nonneg hp.1 y) (hnonneg a _)
    exact hstep.trans (mul_le_mul_of_nonneg_left ih ha_nonneg)

/-! ### Section 4: Good–Turing expectations and concentration (Event 2) -/

private noncomputable def mfSample {Y : Type*} [Fintype Y] [DecidableEq Y]
    (bot : Y) {n : ℕ} (y : Fin n → Y) : ℝ :=
  ((Finset.univ.filter fun z => z ≠ bot ∧ sampleCount y z = 1).card : ℝ) / n

private noncomputable def missSample {Y : Type*} [Fintype Y] [DecidableEq Y]
    (bot : Y) (p : Y → ℝ) {n : ℕ} (y : Fin n → Y) : ℝ :=
  ∑ z ∈ Finset.univ \ (Finset.univ.image y ∪ {bot}), p z

private lemma mfSample_comp {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : X → Y) (bot : Y) {n : ℕ} (x : Fin n → X) :
    mfSample bot (f ∘ x) = monofactRate f bot x := by
  rfl

private lemma missSample_comp {X Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : X → Y) (bot : Y) (p : Y → ℝ) {n : ℕ} (x : Fin n → X) :
    missSample bot p (f ∘ x) = ∑ z ∈ Finset.univ \ observed f bot x, p z := by
  rfl

private lemma prob_sampleCount_eq_zero {Y : Type*} [Fintype Y] [DecidableEq Y]
    {n : ℕ} (p : Y → ℝ) (hp : IsProbVec p) (z : Y) :
    ∑ y : Fin n → Y, trainProb p y * (if sampleCount y z = 0 then (1 : ℝ) else 0) =
      (1 - p z) ^ n := by
  have h1 : ∀ y : Fin n → Y,
      trainProb p y * (if sampleCount y z = 0 then (1 : ℝ) else 0) =
        ∏ k : Fin n, (if y k = z then (0 : ℝ) else p (y k)) := by
    intro y
    by_cases h0 : sampleCount y z = 0
    · have hne : ∀ k : Fin n, y k ≠ z := by
        intro k hk
        have hmem : k ∈ Finset.univ.filter (fun k => y k = z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        have hpos : 0 < sampleCount y z := Finset.card_pos.mpr ⟨k, hmem⟩
        omega
      simp only [h0, ↓reduceIte, mul_one, trainProb]
      refine Finset.prod_congr rfl fun k _ => by simp [hne k]
    · have hpos : 0 < sampleCount y z := Nat.pos_of_ne_zero h0
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      have hyk : y k = z := (Finset.mem_filter.mp hk).2
      simp only [h0, ↓reduceIte, mul_zero]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hyk])
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : Y) => if a = z then (0 : ℝ) else p a)]
  have hsum_ne : ∑ a : Y, (if a = z then (0 : ℝ) else p a) = 1 - p z := by
    have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ z)
    have h2 : ∑ a : Y, (if a = z then (0 : ℝ) else p a) = ∑ a ∈ Finset.univ.erase z, p a := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      congr 1
      ext a
      simp
    rw [h2]
    linarith [hp.2]
  simp [hsum_ne]

private lemma prob_sampleCount_eq_one {Y : Type*} [Fintype Y] [DecidableEq Y]
    {n : ℕ} (p : Y → ℝ) (hp : IsProbVec p) (z : Y) :
    ∑ y : Fin n → Y, trainProb p y * (if sampleCount y z = 1 then (1 : ℝ) else 0) =
      (n : ℝ) * p z * (1 - p z) ^ (n - 1) := by
  have h1 : ∀ y : Fin n → Y,
      trainProb p y * (if sampleCount y z = 1 then (1 : ℝ) else 0) =
        ∑ k : Fin n, ∏ j : Fin n,
          (if j = k then (if y j = z then p z else 0)
           else (if y j = z then 0 else p (y j))) := by
    intro y
    by_cases h1c : sampleCount y z = 1
    · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp h1c
      have hyk0 : y k₀ = z := by
        have : k₀ ∈ Finset.univ.filter (fun k => y k = z) := by rw [hk₀]; simp
        exact (Finset.mem_filter.mp this).2
      have hne : ∀ j : Fin n, j ≠ k₀ → y j ≠ z := by
        intro j hj hyj
        have : j ∈ Finset.univ.filter (fun k => y k = z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyj⟩
        rw [hk₀, Finset.mem_singleton] at this
        exact hj this
      simp only [h1c, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single k₀]
      · unfold trainProb
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hjk : j = k₀
        · subst hjk; simp [hyk0]
        · simp [hjk, hne j hjk]
      · intro k _ hk
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hne k hk])
      · intro h; exact (h (Finset.mem_univ k₀)).elim
    · simp only [h1c, ↓reduceIte, mul_zero]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hyk : y k = z
      · have hne1 : ∃ j : Fin n, j ≠ k ∧ y j = z := by
          by_contra hall
          push Not at hall
          have hset : Finset.univ.filter (fun j => y j = z) = {k} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun hj => by_contra fun hjk => hall j hjk hj, fun hj => hj ▸ hyk⟩
          exact h1c (by unfold sampleCount; rw [hset]; simp)
        obtain ⟨j, hjk, hyj⟩ := hne1
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjk, hyj])
      · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hyk])
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hsum_ne : ∑ a : Y, (if a = z then (0 : ℝ) else p a) = 1 - p z := by
    have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ z)
    have h2 : ∑ a : Y, (if a = z then (0 : ℝ) else p a) = ∑ a ∈ Finset.univ.erase z, p a := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      congr 1
      ext a
      simp
    rw [h2]
    linarith [hp.2]
  have hper_k : ∀ k : Fin n,
      ∑ y : Fin n → Y, ∏ j : Fin n,
        (if j = k then (if y j = z then p z else 0)
         else (if y j = z then 0 else p (y j))) = p z * (1 - p z) ^ (n - 1) := by
    intro k
    rw [← Fintype.prod_sum (fun j a =>
      if j = k then (if a = z then p z else (0 : ℝ))
      else (if a = z then 0 else p a))]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hk_term : ∑ a : Y, (if k = k then (if a = z then p z else (0 : ℝ))
        else (if a = z then 0 else p a)) = p z := by
      simp
    rw [hk_term]
    congr 1
    have hrest : ∀ j ∈ Finset.univ.erase k,
        ∑ a : Y, (if j = k then (if a = z then p z else (0 : ℝ))
          else (if a = z then 0 else p a)) = 1 - p z := by
      intro j hj
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      simp only [hjk, ↓reduceIte]
      exact hsum_ne
    rw [Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  simp_rw [hper_k]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma expect_mfSample {Y : Type*} [Fintype Y] [DecidableEq Y]
    (bot : Y) {n : ℕ} (hn : 1 ≤ n) (p : Y → ℝ) (hp : IsProbVec p) :
    ∑ y : Fin n → Y, trainProb p y * mfSample bot y =
      ∑ z ∈ Finset.univ.erase bot, p z * (1 - p z) ^ (n - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∀ y : Fin n → Y,
      mfSample bot y =
        (∑ z ∈ Finset.univ.erase bot, if sampleCount y z = 1 then (1 : ℝ) else 0) / n := by
    intro y
    unfold mfSample
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext z
    simp [Finset.mem_filter, Finset.mem_erase]
  simp_rw [h1, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ z ∈ Finset.univ.erase bot,
      ∑ y : Fin n → Y, trainProb p y * (if sampleCount y z = 1 then (1 : ℝ) else 0) =
        (n : ℝ) * (p z * (1 - p z) ^ (n - 1)) := by
    intro z _
    rw [prob_sampleCount_eq_one p hp z, mul_assoc]
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, mul_div_cancel_left₀ _ hn0]

private lemma expect_missSample {Y : Type*} [Fintype Y] [DecidableEq Y]
    (bot : Y) {n : ℕ} (p : Y → ℝ) (hp : IsProbVec p) :
    ∑ y : Fin n → Y, trainProb p y * missSample bot p y =
      ∑ z ∈ Finset.univ.erase bot, p z * (1 - p z) ^ n := by
  have h1 : ∀ y : Fin n → Y,
      missSample bot p y =
        ∑ z ∈ Finset.univ.erase bot, p z * (if sampleCount y z = 0 then (1 : ℝ) else 0) := by
    intro y
    unfold missSample
    have hset : Finset.univ \ (Finset.univ.image y ∪ {bot}) =
        (Finset.univ.erase bot).filter (fun z => sampleCount y z = 0) := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Finset.mem_singleton, not_or, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨himg, hne⟩
        refine ⟨⟨hne, trivial⟩, ?_⟩
        rw [sampleCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ hk
        exact himg ⟨k, hk⟩
      · rintro ⟨⟨hne, _⟩, h0⟩
        refine ⟨?_, hne⟩
        rintro ⟨k, hk⟩
        have hmem : k ∈ Finset.univ.filter (fun k => y k = z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        have hpos : 0 < sampleCount y z := Finset.card_pos.mpr ⟨k, hmem⟩
        omega
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hpull : ∀ y : Fin n → Y,
      trainProb p y * (p z * (if sampleCount y z = 0 then (1 : ℝ) else 0)) =
        p z * (trainProb p y * (if sampleCount y z = 0 then (1 : ℝ) else 0)) :=
    fun y => by ring
  simp_rw [hpull, ← Finset.mul_sum, prob_sampleCount_eq_zero p hp z]

private lemma expect_mf_sub_miss_le {Y : Type*} [Fintype Y] [DecidableEq Y]
    (bot : Y) {n : ℕ} (hn : 1 ≤ n) (p : Y → ℝ) (hp : IsProbVec p) :
    (∑ y : Fin n → Y, trainProb p y * mfSample bot y) -
      (∑ y : Fin n → Y, trainProb p y * missSample bot p y) ≤ 1 / (n : ℝ) := by
  rw [expect_mfSample bot hn p hp, expect_missSample bot p hp, ← Finset.sum_sub_distrib]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ z ∈ Finset.univ.erase bot,
      p z * (1 - p z) ^ (n - 1) - p z * (1 - p z) ^ n ≤ p z * (1 / (n : ℝ)) := by
    intro z _
    have hp0 : 0 ≤ p z := hp.1 z
    have hp1 : p z ≤ 1 := by
      have := Finset.single_le_sum (fun a _ => hp.1 a) (Finset.mem_univ z)
      linarith [hp.2]
    have hdiff : p z * (1 - p z) ^ (n - 1) - p z * (1 - p z) ^ n =
        p z * (p z * (1 - p z) ^ (n - 1)) := by
      have hpow : (1 - p z) ^ n = (1 - p z) ^ (n - 1) * (1 - p z) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      rw [hpow]; ring
    rw [hdiff]
    apply mul_le_mul_of_nonneg_left _ hp0
    rw [le_div_iff₀ hn_pos, mul_comm]
    -- `n * p z * (1 - p z)^(n-1) ≤ (p z + (1 - p z))^n = 1`
    have hbin : (n : ℝ) * p z * (1 - p z) ^ (n - 1) ≤ (p z + (1 - p z)) ^ n := by
      rw [add_pow]
      have h1_mem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun m =>
          p z ^ m * (1 - p z) ^ (n - m) * (n.choose m : ℝ))
        (fun m _ => mul_nonneg (mul_nonneg (pow_nonneg hp0 m)
          (pow_nonneg (by linarith) _)) (Nat.cast_nonneg _)) h1_mem
      simp only [pow_one, Nat.choose_one_right] at hle
      linarith
    have hsum1 : (p z + (1 - p z)) ^ n = 1 := by ring_nf
    linarith
  calc
    ∑ z ∈ Finset.univ.erase bot, (p z * (1 - p z) ^ (n - 1) - p z * (1 - p z) ^ n)
      ≤ ∑ z ∈ Finset.univ.erase bot, p z * (1 / (n : ℝ)) := Finset.sum_le_sum hterm
    _ = (∑ z ∈ Finset.univ.erase bot, p z) * (1 / (n : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (1 / (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          ∑ z ∈ Finset.univ.erase bot, p z ≤ ∑ z : Y, p z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun z _ _ => hp.1 z)
          _ = 1 := hp.2
    _ = 1 / (n : ℝ) := one_mul _

private lemma mfSample_bounded_diff {Y : Type*} [Fintype Y] [DecidableEq Y]
    (bot : Y) {n : ℕ} (k : Fin n) (y y' : Fin n → Y) (h : ∀ j, j ≠ k → y j = y' j) :
    |mfSample bot y - mfSample bot y'| ≤ 2 / (n : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0; exact Fin.elim0 k
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let S₁ := Finset.univ.filter fun z => z ≠ bot ∧ sampleCount y z = 1
  let S₂ := Finset.univ.filter fun z => z ≠ bot ∧ sampleCount y' z = 1
  have hcount_eq : ∀ z, z ≠ y k → z ≠ y' k → sampleCount y z = sampleCount y' z := by
    intro z hz1 hz2
    unfold sampleCount
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hjk : j = k
    · subst hjk; exact ⟨fun hc => (hz1 hc.symm).elim, fun hc => (hz2 hc.symm).elim⟩
    · rw [h j hjk]
  have hsub1 : S₁ \ S₂ ⊆ {y k, y' k} := by
    intro z hz
    simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    by_contra hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    have heq := hcount_eq z hmem.1 hmem.2
    exact hz.2 ⟨hz.1.1, heq ▸ hz.1.2⟩
  have hsub2 : S₂ \ S₁ ⊆ {y k, y' k} := by
    intro z hz
    simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    by_contra hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    have heq := hcount_eq z hmem.1 hmem.2
    exact hz.2 ⟨hz.1.1, heq.symm ▸ hz.1.2⟩
  have hcard1 : (S₁.card : ℝ) - (S₂.card : ℝ) ≤ 2 := by
    have hsub_u : S₁ ⊆ S₂ ∪ (S₁ \ S₂) := by
      intro z hz; by_cases h : z ∈ S₂ <;> simp [hz, h]
    have hle : S₁.card ≤ S₂.card + (S₁ \ S₂).card :=
      (Finset.card_le_card hsub_u).trans (Finset.card_union_le S₂ (S₁ \ S₂))
    have h2 : (S₁ \ S₂).card ≤ 2 :=
      (Finset.card_le_card hsub1).trans Finset.card_le_two
    have hnat : S₁.card ≤ S₂.card + 2 := hle.trans (Nat.add_le_add_left h2 _)
    have hreal : (S₁.card : ℝ) ≤ (S₂.card : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  have hcard2 : (S₂.card : ℝ) - (S₁.card : ℝ) ≤ 2 := by
    have hsub_u : S₂ ⊆ S₁ ∪ (S₂ \ S₁) := by
      intro z hz; by_cases h : z ∈ S₁ <;> simp [hz, h]
    have hle : S₂.card ≤ S₁.card + (S₂ \ S₁).card :=
      (Finset.card_le_card hsub_u).trans (Finset.card_union_le S₁ (S₂ \ S₁))
    have h2 : (S₂ \ S₁).card ≤ 2 :=
      (Finset.card_le_card hsub2).trans Finset.card_le_two
    have hnat : S₂.card ≤ S₁.card + 2 := hle.trans (Nat.add_le_add_left h2 _)
    have hreal : (S₂.card : ℝ) ≤ (S₁.card : ℝ) + 2 := by exact_mod_cast hnat
    linarith
  change |(S₁.card : ℝ) / (n : ℝ) - (S₂.card : ℝ) / (n : ℝ)| ≤ 2 / (n : ℝ)
  rw [← sub_div, abs_div, abs_of_pos hn_pos]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, hcard1⟩) hn_pos.le

private lemma prob_mf_tail_le {Y : Type*} [Fintype Y] [DecidableEq Y]
    (bot : Y) {n : ℕ} (hn : 1 ≤ n) (p : Y → ℝ) (hp : IsProbVec p) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ y : Fin n → Y, trainProb p y *
      (if Real.sqrt (2 * Real.log (3 / δ) / (n : ℝ)) ≤
          mfSample bot y - ∑ y' : Fin n → Y, trainProb p y' * mfSample bot y'
      then (1 : ℝ) else 0) ≤ δ / 3 := by
  have : Nonempty Y := nonempty_of_isProbVec hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3δ : 1 < 3 / δ := by rw [one_lt_div hδ0]; linarith
  have hlog : 0 < Real.log (3 / δ) := Real.log_pos h3δ
  set t : ℝ := Real.sqrt (2 * Real.log (3 / δ) / (n : ℝ))
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hmc := mcdiarmid_product_general (α := fun _ : Fin n => Y)
    (fun _ => p) (fun _ a => hp.1 a) (fun _ => hp.2)
    (mfSample bot) (fun _ => 2 / (n : ℝ)) (fun _ => by positivity) t ht
    (fun k y y' h => mfSample_bounded_diff bot k y y' h)
  have hlhs : ∑ y : Fin n → Y, trainProb p y *
      (if t ≤ mfSample bot y - ∑ y' : Fin n → Y, trainProb p y' * mfSample bot y'
      then (1 : ℝ) else 0) =
      ∑ y ∈ (Finset.univ : Finset (Fin n → Y)).filter
        (fun y => t ≤ mfSample bot y -
          ∑ y' : Fin n → Y, (∏ k : Fin n, p (y' k)) * mfSample bot y'),
        ∏ k : Fin n, p (y k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold trainProb
    split_ifs <;> simp
  rw [hlhs]
  have hsum_c : ∑ _ : Fin n, (2 / (n : ℝ)) ^ 2 = 4 / (n : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    norm_num
  have hrhs : Real.exp (-2 * t ^ 2 / ∑ _ : Fin n, (2 / (n : ℝ)) ^ 2) = δ / 3 := by
    rw [hsum_c, Real.sq_sqrt (by positivity)]
    have hexp : -2 * (2 * Real.log (3 / δ) / (n : ℝ)) / (4 / (n : ℝ)) =
        Real.log (δ / 3) := by
      have hlog_eq : Real.log (δ / 3) = -Real.log (3 / δ) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_eq]
      field_simp
      ring
    rw [hexp, Real.exp_log (by positivity)]
  exact hmc.trans_eq hrhs

private lemma exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u))
        (-1 + x + Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2) (-1 + x) x := by
      have h := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 2 x).div_const 2))
      have heq : (0 - 1 + (2 : ℕ) * x ^ (2 - 1) / 2 : ℝ) = -1 + x := by ring
      rw [heq] at h
      exact h
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-x)) x := by
      have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have heq : Real.exp (-x) * -1 = -Real.exp (-x) := by ring
      rw [heq] at h
      exact h
    have h3 := h1.sub h2
    have heq : -1 + x - -Real.exp (-x) = -1 + x + Real.exp (-x) := by ring
    rw [heq] at h3
    exact h3
  have hmono : MonotoneOn (fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)) (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact (continuous_const.sub continuous_id |>.add (continuous_pow 2 |>.div_const 2) |>.sub
        (Real.continuous_exp.comp continuous_neg)).continuousOn
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x (interior_subset hx)).deriv]
      have hlin := Real.add_one_le_exp (-x)
      linarith
  have h0 := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

private lemma mul_one_sub_pow_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x * (1 - x) ^ n ≤ 1 / (Real.exp 1 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 - x) ^ n ≤ Real.exp (-(n : ℝ) * x) := by
    calc
      (1 - x) ^ n ≤ (Real.exp (-x)) ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) n
      _ = Real.exp (-(n : ℝ) * x) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (n : ℝ) * x * Real.exp (-(n : ℝ) * x) ≤ Real.exp (-1) := by
    have hle := Real.add_one_le_exp ((n : ℝ) * x - 1)
    have h3 : (n : ℝ) * x ≤ Real.exp ((n : ℝ) * x - 1) := by linarith
    calc
      (n : ℝ) * x * Real.exp (-(n : ℝ) * x)
        ≤ Real.exp ((n : ℝ) * x - 1) * Real.exp (-(n : ℝ) * x) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
  have h3 : (n : ℝ) * (x * (1 - x) ^ n) ≤ Real.exp (-1) := by
    calc
      (n : ℝ) * (x * (1 - x) ^ n) = (n : ℝ) * x * (1 - x) ^ n := by ring
      _ ≤ (n : ℝ) * x * Real.exp (-(n : ℝ) * x) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ Real.exp (-1) := h2
  rw [le_div_iff₀ (by positivity)]
  rw [Real.exp_neg] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos 1).le
  rw [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at h4
  linarith

private lemma prob_miss_lower_tail_le {Y : Type*} [Fintype Y] [DecidableEq Y]
    (bot : Y) {n : ℕ} (hn : 1 ≤ n) (p : Y → ℝ) (hp : IsProbVec p) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ y : Fin n → Y, trainProb p y *
      (if Real.sqrt (2 * Real.log (3 / δ) / (Real.exp 1 * (n : ℝ))) ≤
          (∑ y' : Fin n → Y, trainProb p y' * missSample bot p y') - missSample bot p y
      then (1 : ℝ) else 0) ≤ δ / 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h3δ : 1 < 3 / δ := by rw [one_lt_div hδ0]; linarith
  have hlog : 0 < Real.log (3 / δ) := Real.log_pos h3δ
  set S : Finset Y := Finset.univ.erase bot
  set μ : ℝ := ∑ y' : Fin n → Y, trainProb p y' * missSample bot p y'
  set t : ℝ := Real.sqrt (2 * Real.log (3 / δ) / (Real.exp 1 * (n : ℝ)))
  set lam : ℝ := Real.exp 1 * (n : ℝ) * t
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hlam : 0 ≤ lam := by positivity
  -- MGF bound for `μ - missSample bot p y`
  have hμ_eq : μ = ∑ z ∈ S, p z * (1 - p z) ^ n := expect_missSample bot p hp
  have hmiss_eq : ∀ y : Fin n → Y,
      missSample bot p y = ∑ z ∈ S, p z * (if sampleCount y z = 0 then (1 : ℝ) else 0) := by
    intro y
    unfold missSample
    have hset : Finset.univ \ (Finset.univ.image y ∪ {bot}) =
        S.filter (fun z => sampleCount y z = 0) := by
      ext z
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, Finset.mem_singleton, not_or, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨himg, hne⟩
        refine ⟨⟨hne, trivial⟩, ?_⟩
        rw [sampleCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _ hk
        exact himg ⟨k, hk⟩
      · rintro ⟨⟨hne, _⟩, h0⟩
        refine ⟨?_, hne⟩
        rintro ⟨k, hk⟩
        have hmem : k ∈ Finset.univ.filter (fun k => y k = z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        have hpos : 0 < sampleCount y z := Finset.card_pos.mpr ⟨k, hmem⟩
        omega
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  have hmgf : ∑ y : Fin n → Y, trainProb p y * Real.exp (lam * (μ - missSample bot p y)) ≤
      Real.exp (lam ^ 2 / (2 * Real.exp 1 * (n : ℝ))) := by
    have hfactor : ∀ y : Fin n → Y,
        Real.exp (lam * (μ - missSample bot p y)) =
          Real.exp (lam * μ) * ∏ z ∈ S,
            Real.exp (-lam * p z * (if sampleCount y z = 0 then (1 : ℝ) else 0)) := by
      intro y
      rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
      congr 1
      rw [hmiss_eq y, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun z _ => ?_
      congr 1; ring
    have hpull_mgf :
        ∑ y : Fin n → Y, trainProb p y * Real.exp (lam * (μ - missSample bot p y)) =
          Real.exp (lam * μ) * ∑ y : Fin n → Y, trainProb p y *
            ∏ z ∈ S, Real.exp (-lam * p z * (if sampleCount y z = 0 then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hfactor y]
      ring
    rw [hpull_mgf]
    have hna := expect_prod_le_prod_expect_multinomial (n := n) p hp S
      (fun z k => Real.exp (-lam * p z * (if k = 0 then (1 : ℝ) else 0)))
      (fun z k => (Real.exp_pos _).le)
      (fun z k₁ k₂ hk => by
        apply Real.exp_le_exp.mpr
        have h0 : 0 ≤ lam * p z := mul_nonneg hlam (hp.1 z)
        by_cases hk1 : k₁ = 0 <;> by_cases hk2 : k₂ = 0
        · simp [hk1, hk2]
        · simp [hk1, hk2]; linarith
        · omega
        · simp [hk1, hk2])
    have hsingle : ∀ z ∈ S,
        Real.exp (lam * (p z * (1 - p z) ^ n)) *
          (∑ y : Fin n → Y, trainProb p y *
            Real.exp (-lam * p z * (if sampleCount y z = 0 then (1 : ℝ) else 0))) ≤
          Real.exp (lam ^ 2 / 2 * (p z ^ 2 * (1 - p z) ^ n)) := by
      intro z _
      set q : ℝ := (1 - p z) ^ n
      set u : ℝ := lam * p z
      have hu : 0 ≤ u := mul_nonneg hlam (hp.1 z)
      have hp1 : p z ≤ 1 := by
        have := Finset.single_le_sum (fun a _ => hp.1 a) (Finset.mem_univ z)
        linarith [hp.2]
      have hq0 : 0 ≤ q := pow_nonneg (by linarith) n
      have hsum_z : ∑ y : Fin n → Y, trainProb p y *
          Real.exp (-lam * p z * (if sampleCount y z = 0 then (1 : ℝ) else 0)) =
          q * Real.exp (-u) + (1 - q) := by
        have hsplit : ∀ y : Fin n → Y,
            trainProb p y *
              Real.exp (-lam * p z * (if sampleCount y z = 0 then (1 : ℝ) else 0)) =
            trainProb p y * (if sampleCount y z = 0 then (1 : ℝ) else 0) * Real.exp (-u) +
            trainProb p y * (1 - (if sampleCount y z = 0 then (1 : ℝ) else 0)) := by
          intro y
          by_cases h0 : sampleCount y z = 0
          · simp only [h0, ↓reduceIte, mul_one, sub_self, mul_zero, add_zero, u]
            congr 2; ring
          · simp only [h0, ↓reduceIte, mul_zero, Real.exp_zero, mul_one, zero_mul, sub_zero,
              zero_add]
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul,
          prob_sampleCount_eq_zero p hp z]
        congr 1
        have h1 : ∀ y : Fin n → Y,
            trainProb p y * (1 - (if sampleCount y z = 0 then (1 : ℝ) else 0)) =
              trainProb p y - trainProb p y * (if sampleCount y z = 0 then (1 : ℝ) else 0) :=
          fun y => by ring
        simp_rw [h1, Finset.sum_sub_distrib, sum_trainProb hp.2, prob_sampleCount_eq_zero p hp z]
        rfl
      rw [hsum_z]
      have hquad : q * Real.exp (-u) + (1 - q) ≤ Real.exp (-q * u + q * u ^ 2 / 2) := by
        calc
          q * Real.exp (-u) + (1 - q)
            ≤ q * (1 - u + u ^ 2 / 2) + (1 - q) := by
              have := mul_le_mul_of_nonneg_left (exp_neg_le_quadratic hu) hq0
              linarith
          _ = (-q * u + q * u ^ 2 / 2) + 1 := by ring
          _ ≤ Real.exp (-q * u + q * u ^ 2 / 2) := Real.add_one_le_exp _
      calc
        Real.exp (lam * (p z * q)) * (q * Real.exp (-u) + (1 - q))
          ≤ Real.exp (lam * (p z * q)) * Real.exp (-q * u + q * u ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hquad (Real.exp_pos _).le
        _ = Real.exp (lam ^ 2 / 2 * (p z ^ 2 * q)) := by
            rw [← Real.exp_add]
            congr 1
            simp only [u]
            ring
    calc
      Real.exp (lam * μ) * ∑ y : Fin n → Y, trainProb p y *
          ∏ z ∈ S, Real.exp (-lam * p z * (if sampleCount y z = 0 then (1 : ℝ) else 0))
        ≤ Real.exp (lam * μ) * ∏ z ∈ S, ∑ y : Fin n → Y, trainProb p y *
            Real.exp (-lam * p z * (if sampleCount y z = 0 then (1 : ℝ) else 0)) :=
          mul_le_mul_of_nonneg_left hna (Real.exp_pos _).le
      _ = ∏ z ∈ S, (Real.exp (lam * (p z * (1 - p z) ^ n)) *
            ∑ y : Fin n → Y, trainProb p y *
              Real.exp (-lam * p z * (if sampleCount y z = 0 then (1 : ℝ) else 0))) := by
          rw [hμ_eq, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
      _ ≤ ∏ z ∈ S, Real.exp (lam ^ 2 / 2 * (p z ^ 2 * (1 - p z) ^ n)) := by
          gcongr with z hz
          · intro z _
            exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun y _ =>
              mul_nonneg (trainProb_nonneg hp.1 y) (Real.exp_pos _).le)
          · exact hsingle z hz
      _ = Real.exp (lam ^ 2 / 2 * ∑ z ∈ S, p z ^ 2 * (1 - p z) ^ n) := by
          rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (lam ^ 2 / (2 * Real.exp 1 * (n : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hsum_bound : ∑ z ∈ S, p z ^ 2 * (1 - p z) ^ n ≤ 1 / (Real.exp 1 * (n : ℝ)) := by
            calc
              ∑ z ∈ S, p z ^ 2 * (1 - p z) ^ n
                = ∑ z ∈ S, p z * (p z * (1 - p z) ^ n) := by
                  refine Finset.sum_congr rfl fun z _ => by ring
              _ ≤ ∑ z ∈ S, p z * (1 / (Real.exp 1 * (n : ℝ))) := by
                  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hp.1 z)
                  have hp1 : p z ≤ 1 := by
                    have := Finset.single_le_sum (fun a _ => hp.1 a) (Finset.mem_univ z)
                    linarith [hp.2]
                  exact mul_one_sub_pow_le hn (hp.1 z) hp1
              _ = (∑ z ∈ S, p z) * (1 / (Real.exp 1 * (n : ℝ))) := (Finset.sum_mul _ _ _).symm
              _ ≤ 1 * (1 / (Real.exp 1 * (n : ℝ))) := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  calc
                    ∑ z ∈ S, p z ≤ ∑ z : Y, p z :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                        (fun z _ _ => hp.1 z)
                    _ = 1 := hp.2
              _ = 1 / (Real.exp 1 * (n : ℝ)) := one_mul _
          calc
            lam ^ 2 / 2 * ∑ z ∈ S, p z ^ 2 * (1 - p z) ^ n
              ≤ lam ^ 2 / 2 * (1 / (Real.exp 1 * (n : ℝ))) :=
                mul_le_mul_of_nonneg_left hsum_bound (by positivity)
            _ = lam ^ 2 / (2 * Real.exp 1 * (n : ℝ)) := by ring
  -- Chernoff bound
  have hchernoff : Real.exp (lam * t) *
      (∑ y : Fin n → Y, trainProb p y *
        (if t ≤ μ - missSample bot p y then (1 : ℝ) else 0)) ≤
      Real.exp (lam ^ 2 / (2 * Real.exp 1 * (n : ℝ))) := by
    calc
      Real.exp (lam * t) *
          (∑ y : Fin n → Y, trainProb p y *
            (if t ≤ μ - missSample bot p y then (1 : ℝ) else 0))
        = ∑ y : Fin n → Y, trainProb p y *
            (Real.exp (lam * t) * (if t ≤ μ - missSample bot p y then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
      _ ≤ ∑ y : Fin n → Y, trainProb p y * Real.exp (lam * (μ - missSample bot p y)) := by
          refine Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left ?_ (trainProb_nonneg hp.1 y)
          split_ifs with h
          · rw [mul_one]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hlam)
          · rw [mul_zero]
            exact (Real.exp_pos _).le
      _ ≤ Real.exp (lam ^ 2 / (2 * Real.exp 1 * (n : ℝ))) := hmgf
  have hval : Real.exp (lam ^ 2 / (2 * Real.exp 1 * (n : ℝ))) / Real.exp (lam * t) = δ / 3 := by
    rw [← Real.exp_sub]
    have hexp : lam ^ 2 / (2 * Real.exp 1 * (n : ℝ)) - lam * t = Real.log (δ / 3) := by
      have h1 : lam ^ 2 / (2 * Real.exp 1 * (n : ℝ)) - lam * t =
          -(Real.exp 1 * (n : ℝ)) * t ^ 2 / 2 := by
        simp only [lam]
        field_simp
        ring
      have hlog_eq : Real.log (δ / 3) = -Real.log (3 / δ) := by
        rw [← Real.log_inv, inv_div]
      rw [h1, Real.sq_sqrt (by positivity), hlog_eq]
      field_simp
    rw [hexp, Real.exp_log (by positivity)]
  rw [← hval, le_div_iff₀' (Real.exp_pos _)]
  exact hchernoff

private lemma threshold_algebra_small_n {n : ℕ} (hn1 : 1 ≤ n) (hn10 : n ≤ 10)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 < Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le : (n : ℝ) ≤ 10 := by exact_mod_cast hn10
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog6 : (1693 / 1000 : ℝ) < Real.log 6 := by
    have h6 : (6 : ℝ) = 2 * 3 := by norm_num
    rw [h6, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have h6δ : Real.log 6 ≤ Real.log (6 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hgt1 : 1 < 6 * Real.log (6 / δ) / (n : ℝ) := by
    rw [one_lt_div hn_pos]
    nlinarith
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) := Real.sqrt_lt_sqrt zero_le_one hgt1

private lemma threshold_algebra_large_n {n : ℕ} (hn11 : 11 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.sqrt (2 * Real.log (3 / δ) / (n : ℝ)) +
      Real.sqrt (2 * Real.log (3 / δ) / (Real.exp 1 * (n : ℝ))) + 1 / (n : ℝ) ≤
      Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn11
  have he_gt : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  set x : ℝ := Real.log (3 / δ)
  have hx_ge : (1 : ℝ) < x := by
    have h3 : (3 : ℝ) ≤ 3 / δ := by rw [le_div_iff₀ hδ0]; linarith
    have hlog3 : (1 : ℝ) < Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    exact hlog3.trans_le (Real.log_le_log (by norm_num) h3)
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h6eq : Real.log (6 / δ) = x + Real.log 2 := by
    have h6 : (6 : ℝ) / δ = 2 * (3 / δ) := by ring
    rw [h6, Real.log_mul (by norm_num) (by positivity)]
    ring
  -- Factor out `1 / √n`
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h1 : Real.sqrt (2 * x / (n : ℝ)) = Real.sqrt (2 * x) / Real.sqrt (n : ℝ) :=
    Real.sqrt_div (by linarith) _
  have h2 : Real.sqrt (2 * x / (Real.exp 1 * (n : ℝ))) ≤
      Real.sqrt (4 / 5 * x) / Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_div (by linarith)]
    apply Real.sqrt_le_sqrt
    have hdiv : 2 * x / (Real.exp 1 * (n : ℝ)) ≤ 2 * x / ((5 / 2 : ℝ) * (n : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity)
        (mul_le_mul_of_nonneg_right he_gt.le hn_pos.le)
    calc
      2 * x / (Real.exp 1 * (n : ℝ)) ≤ 2 * x / ((5 / 2 : ℝ) * (n : ℝ)) := hdiv
      _ = 4 / 5 * x / (n : ℝ) := by ring
  have h3 : 1 / (n : ℝ) ≤ (1 / 3 : ℝ) / Real.sqrt (n : ℝ) := by
    have hsn : (3 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [div_div, one_div_le_one_div hn_pos (by positivity)]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt hn_pos.le
    nlinarith
  have hrhs : Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) =
      Real.sqrt (6 * (x + Real.log 2)) / Real.sqrt (n : ℝ) := by
    rw [h6eq, Real.sqrt_div (by linarith)]
  -- Show `√(2x) + √(4x/5) + 1/3 ≤ √(6(x + log 2))`
  have hmain : Real.sqrt (2 * x) + Real.sqrt (4 / 5 * x) + 1 / 3 ≤
      Real.sqrt (6 * (x + Real.log 2)) := by
    -- Notice `√(2x) + √(4x/5) ≤ (231 / 100) * √x` since `(√2 + √(4/5))^2 = 14/5 + 4√(2/5) < 2.31^2`
    have hcoeff : Real.sqrt (2 * x) + Real.sqrt (4 / 5 * x) ≤ (231 / 100 : ℝ) * Real.sqrt x := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg x)
      have ha : Real.sqrt 2 ≤ 1415 / 1000 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hb : Real.sqrt (4 / 5) ≤ 895 / 1000 := by
        rw [Real.sqrt_le_iff]; norm_num
      linarith
    have hstep : (231 / 100 : ℝ) * Real.sqrt x + 1 / 3 ≤ Real.sqrt (6 * (x + Real.log 2)) := by
      rw [Real.le_sqrt (by positivity) (by linarith)]
      have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
      have hsqrt_le : Real.sqrt x ≤ x := by
        have h1x : 1 ≤ Real.sqrt x := by
          rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
        nlinarith [hsqx]
      -- `(2.31 √x + 1/3)^2 = 5.3361 x + 1.54 √x + 1/9`
      -- Compare to `6 x + 6 * 0.69 = 6 x + 4.14`:
      -- `6 x + 4.14 - (5.3361 x + 1.54 √x + 1/9) = 0.6639 x - 1.54 √x + 4.0288`
      -- Since `0.6639 * (√x - 1.16)^2 ≥ 0`, minimum is `> 3.1 > 0`!
      nlinarith [sq_nonneg (Real.sqrt x - 116 / 100), hsqx]
    linarith
  rw [h1, hrhs]
  calc
    Real.sqrt (2 * x) / Real.sqrt (n : ℝ) +
        Real.sqrt (2 * x / (Real.exp 1 * (n : ℝ))) + 1 / (n : ℝ)
      ≤ Real.sqrt (2 * x) / Real.sqrt (n : ℝ) +
          Real.sqrt (4 / 5 * x) / Real.sqrt (n : ℝ) + (1 / 3 : ℝ) / Real.sqrt (n : ℝ) := by
        linarith [h2, h3]
    _ = (Real.sqrt (2 * x) + Real.sqrt (4 / 5 * x) + 1 / 3) / Real.sqrt (n : ℝ) := by ring
    _ ≤ Real.sqrt (6 * (x + Real.log 2)) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right hmain hsqn.le

private lemma prob_event2_world_le {Y : Type*} [Fintype Y] [DecidableEq Y]
    (bot : Y) {n : ℕ} (hn : 1 ≤ n) (p : Y → ℝ) (hp : IsProbVec p) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ y : Fin n → Y, trainProb p y *
      (if Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) < mfSample bot y - missSample bot p y
      then (1 : ℝ) else 0) ≤ 2 * δ / 3 := by
  by_cases hn10 : n ≤ 10
  · have hthresh := threshold_algebra_small_n hn hn10 hδ0 hδ1
    have hzero : ∀ y : Fin n → Y,
        (if Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) < mfSample bot y - missSample bot p y
        then (1 : ℝ) else 0) = 0 := by
      intro y
      rw [ite_eq_right_iff]
      intro hlt
      exfalso
      have hmf_le : mfSample bot y ≤ 1 := by
        unfold mfSample
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_one hn_pos]
        -- Each `z` with `sampleCount y z = 1` maps injectively to its unique `k : Fin n`
        have hinj : (Finset.univ.filter fun z => z ≠ bot ∧ sampleCount y z = 1).card ≤
            (Finset.univ : Finset (Fin n)).card := by
          have hsub : (Finset.univ.filter fun z => z ≠ bot ∧ sampleCount y z = 1) ⊆
              Finset.univ.image y := by
            intro z hz
            have h1 : sampleCount y z = 1 := (Finset.mem_filter.mp hz).2.2
            obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < sampleCount y z)
            exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, (Finset.mem_filter.mp hk).2⟩
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin] at hinj
        exact_mod_cast hinj
      have hmiss_nonneg : 0 ≤ missSample bot p y :=
        Finset.sum_nonneg fun z _ => hp.1 z
      linarith
    simp_rw [hzero, mul_zero, Finset.sum_const_zero]
    positivity
  · have hn11 : 11 ≤ n := by omega
    have halg := threshold_algebra_large_n hn11 hδ0 hδ1
    have hbias := expect_mf_sub_miss_le bot hn p hp
    have htail1 := prob_mf_tail_le bot hn p hp hδ0 hδ1
    have htail2 := prob_miss_lower_tail_le bot hn p hp hδ0 hδ1
    set μ₁ : ℝ := ∑ y' : Fin n → Y, trainProb p y' * mfSample bot y'
    set μ₂ : ℝ := ∑ y' : Fin n → Y, trainProb p y' * missSample bot p y'
    set t₁ : ℝ := Real.sqrt (2 * Real.log (3 / δ) / (n : ℝ))
    set t₂ : ℝ := Real.sqrt (2 * Real.log (3 / δ) / (Real.exp 1 * (n : ℝ)))
    have hunion : ∀ y : Fin n → Y,
        (if Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) < mfSample bot y - missSample bot p y
        then (1 : ℝ) else 0) ≤
        (if t₁ ≤ mfSample bot y - μ₁ then (1 : ℝ) else 0) +
        (if t₂ ≤ μ₂ - missSample bot p y then (1 : ℝ) else 0) := by
      intro y
      split_ifs with h h1 h2 h2
      · norm_num
      · norm_num
      · norm_num
      · exfalso
        have hlt1 : mfSample bot y - μ₁ < t₁ := not_le.mp h1
        have hlt2 : μ₂ - missSample bot p y < t₂ := not_le.mp h2
        linarith
      · norm_num
      · norm_num
      · norm_num
      · norm_num
    calc
      ∑ y : Fin n → Y, trainProb p y *
          (if Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) < mfSample bot y - missSample bot p y
          then (1 : ℝ) else 0)
        ≤ ∑ y : Fin n → Y, trainProb p y *
            ((if t₁ ≤ mfSample bot y - μ₁ then (1 : ℝ) else 0) +
             (if t₂ ≤ μ₂ - missSample bot p y then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (hunion y) (trainProb_nonneg hp.1 y)
      _ = (∑ y : Fin n → Y, trainProb p y * (if t₁ ≤ mfSample bot y - μ₁ then (1 : ℝ) else 0)) +
          (∑ y : Fin n → Y, trainProb p y *
            (if t₂ ≤ μ₂ - missSample bot p y then (1 : ℝ) else 0)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ δ / 3 + δ / 3 := add_le_add htail1 htail2
      _ = 2 * δ / 3 := by ring

/-! ### Section 5: Main Theorem (Kalai–Vempala Corollary 1) -/

/-- Corollary 1 (Kalai–Vempala), finite special case: finite document set `X`
    and finite factoid set `Y`, surjective factoid map `f` with distinguished
    `bot`, and a finitely supported probability law on document distributions.
    `g(H) ≥ MFhat - Mis_b(g,p) - 3e^{-s}/δ - sqrt(6 ln(6/δ)/n)` with
    probability at least `1 - δ`, where `g` is `pushforward f (A x)`, `p` is
    `pushforward f (D i)`, `H` is `hallucinations f bot (D i)`, and the outer
    sum is the joint draw of the world `i` and the training sample `x`. The
    bound requires `0 < δ`, `δ ≤ 1`, positive `b` (`1 ≤ b`) and positive `n`
    (`1 ≤ n`), `s`-sparse facts in the sense of `IsSparse`, regular facts and
    probabilities in the sense of `IsRegular`, and the algorithm `A` may return
    any document distribution from the sample. -/
public theorem hallucination_rate_lower_bound
    {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq Y]
    (f : X → Y) (hf : Function.Surjective f) (bot : Y)
    (w : ι → ℝ) (D : ι → X → ℝ) (δ s : ℝ) (b n : ℕ)
    (A : (Fin n → X) → X → ℝ)
    (hw : Cslib.InformationRetrieval.PageRank.IsProbVec w)
    (hD : ∀ i, Cslib.InformationRetrieval.PageRank.IsProbVec (D i))
    (hA : ∀ x, Cslib.InformationRetrieval.PageRank.IsProbVec (A x))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hb : 1 ≤ b) (hn : 1 ≤ n)
    (hsparse : IsSparse f bot w D s) (hreg : IsRegular f bot w D n) :
    1 - δ ≤ ∑ i, w i * ∑ x, trainProb (D i) x *
      (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
        3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
        ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y then (1 : ℝ) else 0) := by
  have _ := hf
  have _ := hb
  have hev1 := prob_event1_le f bot w D δ s b n A hw hD hA hδ0 hsparse hreg
  have hev2 : ∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
      (if Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) <
          monofactRate f bot x - ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y
      then (1 : ℝ) else 0) ≤ 2 * δ / 3 := by
    calc
      ∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
          (if Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) <
              monofactRate f bot x - ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y
          then (1 : ℝ) else 0)
        = ∑ i, w i * ∑ y : Fin n → Y, trainProb (pushforward f (D i)) y *
            (if Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) <
                mfSample bot y - missSample bot (pushforward f (D i)) y
            then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          exact sum_trainProb_comp_pushforward f (D i) (fun y =>
            if Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) <
                mfSample bot y - missSample bot (pushforward f (D i)) y
            then (1 : ℝ) else 0)
      _ ≤ ∑ i, w i * (2 * δ / 3) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (prob_event2_world_le bot hn (pushforward f (D i)) (pushforward_isProbVec f (hD i))
              hδ0 hδ1) (hw.1 i)
      _ = 2 * δ / 3 := by rw [← Finset.sum_mul, hw.2, one_mul]
  have hbad : ∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
      (if ¬ (monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
        3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
        ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y)
      then (1 : ℝ) else 0) ≤ δ := by
    have hpt : ∀ (i : ι) (x : Fin n → X),
        (if ¬ (monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
          3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
          ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y)
        then (1 : ℝ) else 0) ≤
        (if 3 * Real.exp (-s) / δ <
          ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
            mis b (pushforward f (A x)) (pushforward f (D i)) -
            ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
        then (1 : ℝ) else 0) +
        (if Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) <
          monofactRate f bot x - ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y
        then (1 : ℝ) else 0) := by
      intro i x
      by_cases h : monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
          3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
          ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
      · simp only [h, not_true_eq_false, ↓reduceIte]
        split_ifs <;> norm_num
      · simp only [h, not_false_eq_true, ↓reduceIte]
        by_cases h1 : 3 * Real.exp (-s) / δ <
            ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
              mis b (pushforward f (A x)) (pushforward f (D i)) -
              ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
        · simp only [h1, ↓reduceIte]
          split_ifs <;> norm_num
        · by_cases h2 : Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) <
              monofactRate f bot x - ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y
          · simp only [h1, h2, ↓reduceIte]
            norm_num
          · exfalso
            have hlt := not_le.mp h
            have hle1 := not_lt.mp h1
            have hle2 := not_lt.mp h2
            linarith
    calc
      ∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
          (if ¬ (monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
            3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
            ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y)
          then (1 : ℝ) else 0)
        ≤ ∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
            ((if 3 * Real.exp (-s) / δ <
              ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
                mis b (pushforward f (A x)) (pushforward f (D i)) -
                ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
            then (1 : ℝ) else 0) +
            (if Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) <
              monofactRate f bot x - ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y
            then (1 : ℝ) else 0)) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw.1 i)
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hpt i x) (trainProb_nonneg (hD i).1 x)
      _ = (∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
            (if 3 * Real.exp (-s) / δ <
              ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y -
                mis b (pushforward f (A x)) (pushforward f (D i)) -
                ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y
            then (1 : ℝ) else 0)) +
          (∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
            (if Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) <
              monofactRate f bot x - ∑ y ∈ Finset.univ \ observed f bot x, pushforward f (D i) y
            then (1 : ℝ) else 0)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      _ ≤ δ / 3 + 2 * δ / 3 := add_le_add hev1 hev2
      _ = δ := by ring
  have htot :
      (∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
        (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
          3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
          ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y then (1 : ℝ) else 0)) +
      (∑ i, w i * ∑ x : Fin n → X, trainProb (D i) x *
        (if ¬ (monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
          3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
          ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) then (1 : ℝ) else 0)) = 1 := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : ι,
        w i * ∑ x : Fin n → X, trainProb (D i) x *
          (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
            3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
            ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y then (1 : ℝ) else 0) +
        w i * ∑ x : Fin n → X, trainProb (D i) x *
          (if ¬ (monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
            3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
            ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) then (1 : ℝ) else 0) =
        w i := by
      intro i
      rw [← mul_add, ← Finset.sum_add_distrib]
      have h2 : ∀ x : Fin n → X,
          trainProb (D i) x *
            (if monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
              3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
              ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y then (1 : ℝ) else 0) +
          trainProb (D i) x *
            (if ¬ (monofactRate f bot x - mis b (pushforward f (A x)) (pushforward f (D i)) -
              3 * Real.exp (-s) / δ - Real.sqrt (6 * Real.log (6 / δ) / (n : ℝ)) ≤
              ∑ y ∈ hallucinations f bot (D i), pushforward f (A x) y) then (1 : ℝ) else 0) =
          trainProb (D i) x := by
        intro x
        rw [← mul_add]
        split_ifs <;> simp
      simp_rw [h2, sum_trainProb (hD i).2, mul_one]
    simp_rw [h1]
    exact hw.2
  linarith

end Cslib.MachineLearning.CalibratedHallucination
