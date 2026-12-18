/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ComplexDetailedBalance
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith

/-!
# Hárs–Tóth Hungarian lemma characterizing mass-action polynomial ODEs

This module proves the Hárs–Tóth (1981) Hungarian lemma characterizing mass-action realizable
polynomial vector fields on the nonnegative orthant $[0, \infty)^n$:

1. `harsToth_massActionRealizable_iff`: a polynomial vector field $P = (P_1, \dots, P_n)$ is
   realized on $[0, \infty)^n$ by a finite mass-action reaction network with positive rate
   constants if and only if every monomial with negative coefficient in $P_i$ has $\alpha_i \ge 1$.
2. `harsToth_noNegativeCrossEffect_iff_substitution`: equivalence of the exponent condition with
   nonnegativity of coefficients after substituting $x_i = 0$ into $P_i$.
3. `harsToth_massActionRealizable_zero`: the zero vector field is mass-action realizable.

Source: G. Craciun, M. D. Johnston, G. Szederkényi, E. Tonello, J. Tóth and P. Y. Yu, *Realizations
of kinetic differential equations*, arXiv:1907.07266v2 (2019), §3, Definition 6 and Lemma 1.
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

open Domains.Biology.Dynamics.ComplexDetailedBalance

private lemma eval_finSuccEquiv {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (t : ℝ) (x' : Fin n → ℝ) :
    ((MvPolynomial.finSuccEquiv ℝ n p).map (MvPolynomial.eval x')).eval t =
      MvPolynomial.eval (Fin.cons t x') p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hC : MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.C a) =
        Polynomial.C (MvPolynomial.C a) := by
      simpa [MvPolynomial.algebraMap_eq] using
        (MvPolynomial.finSuccEquiv ℝ n).commutes a
    simp [hC]
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p j ih =>
    cases j using Fin.cases with
    | zero => simp [ih, MvPolynomial.finSuccEquiv_X_zero]
    | succ j => simp [ih, MvPolynomial.finSuccEquiv_X_succ]

private lemma mvPolynomial_eq_zero_of_eval_nonneg :
    ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ),
      (∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) → MvPolynomial.eval x p = 0) → p = 0
  | 0, p, hp => by
    have h0 := hp Fin.elim0 (fun j => Fin.elim0 j)
    have h := MvPolynomial.eq_C_of_isEmpty p
    rw [h] at h0 ⊢
    simp only [MvPolynomial.eval_C] at h0
    rw [h0, map_zero]
  | n + 1, p, hp => by
    let F : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n p
    have hF_coeff : ∀ k : ℕ, F.coeff k = 0 := by
      intro k
      apply mvPolynomial_eq_zero_of_eval_nonneg (F.coeff k)
      intro x' hx'
      let q : Polynomial ℝ := F.map (MvPolynomial.eval x')
      have hroot : ∀ t : ℝ, 0 ≤ t → q.IsRoot t := by
        intro t ht
        rw [Polynomial.IsRoot]
        change ((MvPolynomial.finSuccEquiv ℝ n p).map (MvPolynomial.eval x')).eval t = 0
        rw [eval_finSuccEquiv]
        exact hp (Fin.cons t x') (Fin.cases ht hx')
      have hq0 : q = 0 := by
        by_contra hne
        let S : Finset ℝ := q.roots.toFinset
        let t : ℝ := if hS : S.Nonempty then max 0 (S.max' hS) + 1 else 0
        have ht0 : 0 ≤ t := by
          dsimp only [t]
          split_ifs with hS
          · linarith [le_max_left (0 : ℝ) (S.max' hS)]
          · exact le_rfl
        have ht_mem : t ∈ S := by
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
          exact hroot t ht0
        have hS : S.Nonempty := ⟨t, ht_mem⟩
        have hle : t ≤ S.max' hS := Finset.le_max' S t ht_mem
        have hgt : S.max' hS < t := by
          simp only [t, hS, ↓reduceDIte]
          linarith [le_max_right (0 : ℝ) (S.max' hS)]
        linarith
      have hc := congrArg (fun r => r.coeff k) hq0
      simpa [q] using hc
    have hF0 : F = 0 := by ext k; simp [hF_coeff k]
    exact (MvPolynomial.finSuccEquiv ℝ n).injective (by simpa [F] using hF0)

private lemma eval_monomial_equivFunOnFinite {n : ℕ} (x : Fin n → ℝ) (y : Fin n → ℕ) (c : ℝ) :
    MvPolynomial.eval x (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm y) c) =
      c * monomial x y := by
  rw [MvPolynomial.eval_monomial]
  congr 1
  unfold monomial
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

private lemma coeff_aeval_update_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n)
    (α : Fin n →₀ ℕ) :
    (MvPolynomial.aeval
      (Function.update (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ) i 0) p).coeff α =
      if α i = 0 then p.coeff α else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [MvPolynomial.aeval_monomial]
    by_cases hdi : d i = 0
    · have hprod : (d.prod fun j k =>
          (Function.update (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ) i 0 j) ^ k) =
          d.prod fun j k => (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ k := by
        refine Finsupp.prod_congr fun j hj => ?_
        have hji : j ≠ i := fun h => by
          subst h
          exact Finsupp.mem_support_iff.mp hj hdi
        rw [Function.update_of_ne hji]
      rw [hprod, MvPolynomial.algebraMap_eq, ← MvPolynomial.monomial_eq,
        MvPolynomial.coeff_monomial]
      split_ifs with h1 h2
      · rfl
      · exfalso; exact h2 (h1 ▸ hdi)
      · rfl
      · rfl
    · have hmem : i ∈ d.support := Finsupp.mem_support_iff.mpr hdi
      have hprod0 : (d.prod fun j k =>
          (Function.update (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ) i 0 j) ^ k) = 0 := by
        unfold Finsupp.prod
        refine Finset.prod_eq_zero hmem ?_
        dsimp only
        rw [Function.update_self, zero_pow hdi]
      rw [hprod0, mul_zero, MvPolynomial.coeff_monomial]
      simp only [AddMonoidAlgebra.coeff_zero]
      split_ifs with h1 h2
      · exfalso
        exact hdi (h2 ▸ h1)
      · rfl
      · rfl
  | add p q ihp ihq =>
    rw [map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihp, ihq]
    split_ifs <;> simp

/-- **The Hungarian lemma.** Let $P = (P_1, \dots, P_n)$ be polynomials with real coefficients
in $x_1, \dots, x_n$. Then $P$ is mass-action realizable, that is, there are a finite set $R$ of
reactions $y \to y'$ with $y \ne y'$ in $\mathbb N^n$ and rate constants
$\kappa_{y \to y'} > 0$ such that for every $x \in [0, \infty)^n$ and every $i$

$$P_i(x) = \sum_{(y \to y') \in R} \kappa_{y \to y'}\, x^{y}\, (y'_i - y_i), \qquad
  x^{y} = \prod_{j} x_j^{y_j} \ (0^0 = 1),$$

if and only if, for every $i$ and every exponent $\alpha \in \mathbb N^n$ whose coefficient in
$P_i$ is negative, $\alpha_i \ge 1$.

Source: G. Craciun, M. D. Johnston, G. Szederkényi, E. Tonello, J. Tóth and P. Y. Yu, *Realizations
of kinetic differential equations*, arXiv:1907.07266v2 (2019), §3, Definition 6 and Lemma 1 (the
Hungarian lemma), which credit the lemma to V. Hárs and J. Tóth, *On the inverse problem of reaction
kinetics*, in: Qualitative Theory of Differential Equations (Szeged, 1979), Colloquia Mathematica
Societatis János Bolyai 30, North-Holland, Amsterdam, 1981, 363–379 (not read; unverified). The
source writes the equations for positive concentrations. -/
public theorem harsToth_massActionRealizable_iff {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) ℝ) :
    (∃ (R : Finset ((Fin n → ℕ) × (Fin n → ℕ))) (κ : (Fin n → ℕ) × (Fin n → ℕ) → ℝ),
      (∀ r ∈ R, r.1 ≠ r.2 ∧ 0 < κ r) ∧
      ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) →
        ∀ i, MvPolynomial.eval x (P i) =
          ∑ r ∈ R, κ r * monomial x r.1 * ((r.2 i : ℝ) - (r.1 i : ℝ))) ↔
      ∀ (i : Fin n) (α : Fin n →₀ ℕ), (P i).coeff α < 0 → 1 ≤ α i := by
  classical
  constructor
  · rintro ⟨R, κ, hR, heval⟩ i α hneg
    let Q : MvPolynomial (Fin n) ℝ :=
      ∑ r ∈ R, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm r.1)
        (κ r * ((r.2 i : ℝ) - (r.1 i : ℝ)))
    have hPQ : P i = Q := by
      apply sub_eq_zero.mp
      apply mvPolynomial_eq_zero_of_eval_nonneg
      intro x hx
      rw [map_sub, heval x hx i, map_sum]
      have hQeval : ∑ r ∈ R, MvPolynomial.eval x
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm r.1)
            (κ r * ((r.2 i : ℝ) - (r.1 i : ℝ)))) =
          ∑ r ∈ R, κ r * monomial x r.1 * ((r.2 i : ℝ) - (r.1 i : ℝ)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [eval_monomial_equivFunOnFinite]
        ring
      rw [hQeval, sub_self]
    by_contra hlt
    have hα0 : α i = 0 := by omega
    have hcoeff_nonneg : 0 ≤ (P i).coeff α := by
      rw [hPQ, MvPolynomial.coeff_sum]
      refine Finset.sum_nonneg fun r hr => ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · have hr1i : r.1 i = 0 := by
          have := congrFun (congrArg DFunLike.coe heq) i
          simpa [Finsupp.equivFunOnFinite, hα0] using this
        rw [hr1i, Nat.cast_zero, sub_zero]
        exact mul_nonneg (hR r hr).2.le (Nat.cast_nonneg _)
      · exact le_rfl
    linarith
  · intro hnce
    let stepPos : Fin n → (Fin n →₀ ℕ) → (Fin n → ℕ) × (Fin n → ℕ) :=
      fun i α => (⇑α, fun j => α j + if j = i then 1 else 0)
    let stepNeg : Fin n → (Fin n →₀ ℕ) → (Fin n → ℕ) × (Fin n → ℕ) :=
      fun i α => (⇑α, fun j => if j = i then α i - 1 else α j)
    let Rpos : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
      Finset.univ.biUnion fun i =>
        ((P i).support.filter fun α => 0 < (P i).coeff α).image (stepPos i)
    let Rneg : Finset ((Fin n → ℕ) × (Fin n → ℕ)) :=
      Finset.univ.biUnion fun i =>
        ((P i).support.filter fun α => (P i).coeff α < 0).image (stepNeg i)
    let R : Finset ((Fin n → ℕ) × (Fin n → ℕ)) := Rpos ∪ Rneg
    let κ : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun r =>
      if h : ∃ i, r.2 i = r.1 i + 1 then
        (P h.choose).coeff (Finsupp.equivFunOnFinite.symm r.1)
      else if h' : ∃ i, r.1 i = r.2 i + 1 then
        -((P h'.choose).coeff (Finsupp.equivFunOnFinite.symm r.1))
      else 0
    have hdisj_pos_neg : Disjoint Rpos Rneg := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Rpos, Rneg, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter] at hr1 hr2
      rcases hr1 with ⟨i, α, ⟨_, hpos⟩, rfl⟩
      rcases hr2 with ⟨j, β, ⟨_, hneg⟩, heq⟩
      have h1 : (⇑β : Fin n → ℕ) = ⇑α := congrArg Prod.fst heq
      have h2 := congrFun (congrArg Prod.snd heq) i
      have h1i : β i = α i := congrFun h1 i
      by_cases hij : i = j
      · subst hij
        have hβi : 1 ≤ β i := hnce i β hneg
        simp only [stepPos, stepNeg, ↓reduceIte] at h2
        omega
      · simp only [stepPos, stepNeg, hij, ↓reduceIte] at h2
        omega
    have hκ_pos : ∀ (i : Fin n) (α : Fin n →₀ ℕ),
        κ (stepPos i α) = (P i).coeff α := by
      intro i α
      have hex : ∃ k, (stepPos i α).2 k = (stepPos i α).1 k + 1 := ⟨i, by simp [stepPos]⟩
      have huniq : hex.choose = i := by
        have h := hex.choose_spec
        by_contra hne
        simp only [stepPos, hne, ↓reduceIte, add_zero] at h
        omega
      simp only [κ, hex, ↓reduceDIte, huniq, stepPos]
      congr 1
      exact Finsupp.equivFunOnFinite.symm_apply_apply α
    have hκ_neg : ∀ (i : Fin n) (α : Fin n →₀ ℕ), 1 ≤ α i →
        κ (stepNeg i α) = -((P i).coeff α) := by
      intro i α hαi
      have hnot : ¬ ∃ k, (stepNeg i α).2 k = (stepNeg i α).1 k + 1 := by
        rintro ⟨k, hk⟩
        by_cases hki : k = i
        · subst hki; simp only [stepNeg, ↓reduceIte] at hk; omega
        · simp only [stepNeg, hki, ↓reduceIte] at hk; omega
      have hex : ∃ k, (stepNeg i α).1 k = (stepNeg i α).2 k + 1 :=
        ⟨i, by simp only [stepNeg, ↓reduceIte]; omega⟩
      have huniq : hex.choose = i := by
        have h := hex.choose_spec
        by_contra hne
        simp only [stepNeg, hne, ↓reduceIte] at h
        omega
      simp only [κ, hnot, ↓reduceDIte, hex, huniq, stepNeg]
      congr 2
      exact Finsupp.equivFunOnFinite.symm_apply_apply α
    refine ⟨R, κ, ?_, ?_⟩
    · intro r hr
      simp only [R, Rpos, Rneg, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_filter] at hr
      rcases hr with ⟨i, α, ⟨_, hpos⟩, rfl⟩ | ⟨i, α, ⟨_, hneg⟩, rfl⟩
      · refine ⟨fun h => ?_, by rw [hκ_pos]; exact hpos⟩
        have := congrFun h i
        simp only [stepPos, ↓reduceIte] at this
        omega
      · have hαi : 1 ≤ α i := hnce i α hneg
        refine ⟨fun h => ?_, by rw [hκ_neg i α hαi]; linarith⟩
        have := congrFun h i
        simp only [stepNeg, ↓reduceIte] at this
        omega
    · intro x _ i
      rw [Finset.sum_union hdisj_pos_neg]
      have hdisj_pos : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
          (fun k => ((P k).support.filter fun α => 0 < (P k).coeff α).image (stepPos k)) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_image, Finset.mem_filter] at hr1 hr2
        rcases hr1 with ⟨α₁, _, rfl⟩
        rcases hr2 with ⟨α₂, _, heq⟩
        have h1 : α₂ k₁ = α₁ k₁ := congrFun (congrArg Prod.fst heq) k₁
        have h2 := congrFun (congrArg Prod.snd heq) k₁
        simp only [stepPos, hne, ↓reduceIte, add_zero] at h2
        omega
      have hdisj_neg : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
          (fun k => ((P k).support.filter fun α => (P k).coeff α < 0).image (stepNeg k)) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_image, Finset.mem_filter] at hr1 hr2
        rcases hr1 with ⟨α₁, ⟨_, hneg₁⟩, rfl⟩
        rcases hr2 with ⟨α₂, _, heq⟩
        have hα₁ : 1 ≤ α₁ k₁ := hnce k₁ α₁ hneg₁
        have h1 : α₂ k₁ = α₁ k₁ := congrFun (congrArg Prod.fst heq) k₁
        have h2 := congrFun (congrArg Prod.snd heq) k₁
        simp only [stepNeg, hne, ↓reduceIte] at h2
        omega
      have hsum_pos : ∑ r ∈ Rpos, κ r * monomial x r.1 * ((r.2 i : ℝ) - (r.1 i : ℝ)) =
          ∑ α ∈ (P i).support.filter (fun α => 0 < (P i).coeff α),
            (P i).coeff α * monomial x (⇑α) := by
        rw [Finset.sum_biUnion hdisj_pos, Finset.sum_eq_single i]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun α _ => ?_
            rw [hκ_pos]
            simp [stepPos]
          · intro α₁ _ α₂ _ h
            exact DFunLike.coe_injective (congrArg Prod.fst h)
        · intro k _ hki
          refine Finset.sum_eq_zero fun r hr => ?_
          simp only [Finset.mem_image, Finset.mem_filter] at hr
          rcases hr with ⟨α, _, rfl⟩
          simp [stepPos, Ne.symm hki]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hsum_neg : ∑ r ∈ Rneg, κ r * monomial x r.1 * ((r.2 i : ℝ) - (r.1 i : ℝ)) =
          ∑ α ∈ (P i).support.filter (fun α => (P i).coeff α < 0),
            (P i).coeff α * monomial x (⇑α) := by
        rw [Finset.sum_biUnion hdisj_neg, Finset.sum_eq_single i]
        · rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun α hα => ?_
            have hαi : 1 ≤ α i := hnce i α (Finset.mem_filter.mp hα).2
            rw [hκ_neg i α hαi]
            simp only [stepNeg, ↓reduceIte, Nat.cast_sub hαi, Nat.cast_one]
            ring
          · intro α₁ _ α₂ _ h
            exact DFunLike.coe_injective (congrArg Prod.fst h)
        · intro k _ hki
          refine Finset.sum_eq_zero fun r hr => ?_
          simp only [Finset.mem_image, Finset.mem_filter] at hr
          rcases hr with ⟨α, _, rfl⟩
          simp [stepNeg, Ne.symm hki]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsum_pos, hsum_neg]
      have hpart : (P i).support =
          ((P i).support.filter fun α => 0 < (P i).coeff α) ∪
          ((P i).support.filter fun α => (P i).coeff α < 0) := by
        ext α
        simp only [Finset.mem_union, Finset.mem_filter, MvPolynomial.mem_support_iff]
        constructor
        · intro hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inr ⟨hne, hlt⟩
          · exact Or.inl ⟨hne, hgt⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj_part : Disjoint
          ((P i).support.filter fun α => 0 < (P i).coeff α)
          ((P i).support.filter fun α => (P i).coeff α < 0) := by
        rw [Finset.disjoint_left]
        intro α h1 h2
        linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
      rw [← Finset.sum_union hdisj_part, ← hpart, MvPolynomial.eval_eq']
      rfl

/-- **The substitution form of the no-negative-cross-effect condition.** For polynomials
$P_1, \dots, P_n$ with real coefficients in $x_1, \dots, x_n$, the following are equivalent:
for every $i$, every exponent $\alpha \in \mathbb N^n$ whose coefficient in $P_i$ is negative
has $\alpha_i \ge 1$; and for every $i$, the polynomial
$P_i(x_1, \dots, x_{i-1}, 0, x_{i+1}, \dots, x_n)$, obtained from $P_i$ by substituting $0$ for
$x_i$, has only nonnegative coefficients.

Source: G. Craciun, M. D. Johnston, G. Szederkényi, E. Tonello, J. Tóth and P. Y. Yu, *Realizations
of kinetic differential equations*, arXiv:1907.07266v2 (2019), §3, Definition 6, which states the
first form of the condition. The source does not state the substitution form. -/
public theorem harsToth_noNegativeCrossEffect_iff_substitution {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) ℝ) :
    (∀ (i : Fin n) (α : Fin n →₀ ℕ), (P i).coeff α < 0 → 1 ≤ α i) ↔
      ∀ (i : Fin n) (α : Fin n →₀ ℕ),
        0 ≤ (MvPolynomial.aeval
          (Function.update (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ) i 0)
          (P i)).coeff α := by
  constructor
  · intro h i α
    rw [coeff_aeval_update_zero]
    split_ifs with h0
    · by_contra hlt
      have := h i α (lt_of_not_ge hlt)
      omega
    · exact le_rfl
  · intro h i α hneg
    by_contra hlt
    have h0 : α i = 0 := by omega
    have hge := h i α
    rw [coeff_aeval_update_zero] at hge
    simp only [h0, ↓reduceIte] at hge
    linarith

/-- **The zero vector field is mass-action realizable.** For every $n$, there are a finite set
$R$ of reactions $y \to y'$ with $y \ne y'$ in $\mathbb N^n$ and rate constants
$\kappa_{y \to y'} > 0$ whose mass-action vector field
$\sum_{(y \to y') \in R} \kappa_{y \to y'}\, x^{y}\, (y' - y)$ vanishes at every
$x \in [0, \infty)^n$; the empty network is one.

Source: G. Craciun, M. D. Johnston, G. Szederkényi, E. Tonello, J. Tóth and P. Y. Yu, *Realizations
of kinetic differential equations*, arXiv:1907.07266v2 (2019), §3, Lemma 1 (the Hungarian lemma),
which credits the lemma to V. Hárs and J. Tóth, *On the inverse problem of reaction kinetics*, in:
Qualitative Theory of Differential Equations (Szeged, 1979), Colloquia Mathematica Societatis János
Bolyai 30, North-Holland, Amsterdam, 1981, 363–379 (not read; unverified). The source does not state
this case. -/
public theorem harsToth_massActionRealizable_zero (n : ℕ) :
    ∃ (R : Finset ((Fin n → ℕ) × (Fin n → ℕ))) (κ : (Fin n → ℕ) × (Fin n → ℕ) → ℝ),
      (∀ r ∈ R, r.1 ≠ r.2 ∧ 0 < κ r) ∧
      ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) →
        ∀ i, MvPolynomial.eval x ((0 : Fin n → MvPolynomial (Fin n) ℝ) i) =
          ∑ r ∈ R, κ r * monomial x r.1 * ((r.2 i : ℝ) - (r.1 i : ℝ)) :=
  ⟨∅, fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, fun _ _ _ => by simp⟩

end WantedExt.Chemistry.StoichiometricKinetics
