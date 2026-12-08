/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import MathlibExt.NumberTheory.RLucasPolynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Binet formula for the $r$-Lucas polynomials with a double root

This file proves the double-root Binet formula for the $r$-Lucas polynomials `rLucasPolynomial`
via Hermite–Lagrange interpolation of the polynomial remainders $Q_n \bmod P$, where
$P(t) = t^{r+1} - x t^r - y = (t - \alpha)^2 \prod_{k} (t - \beta_k)$ and
$Q_n(t) = t^{n+r-1}((s+1)t - sx)$.

## References

* Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion Sequences Linked with Some
  Classical Sequences*, INTEGERS 25 (2025), Article A38, Theorem 1.
-/

namespace MetaMathlibExt

open Polynomial

@[expose] public section

private lemma prod_X_sub_C_monic {K : Type*} [Field K] {m : ℕ} (β : Fin m → K) :
    (∏ k : Fin m, (X - C (β k))).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private lemma prod_X_sub_C_natDegree {K : Type*} [Field K] {m : ℕ} (β : Fin m → K) :
    (∏ k : Fin m, (X - C (β k))).natDegree = m := by
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

private lemma prod_X_sub_C_eval {K : Type*} [Field K] {m : ℕ} (β : Fin m → K) (t : K) :
    (∏ k : Fin m, (X - C (β k))).eval t = ∏ k : Fin m, (t - β k) := by
  simp [eval_prod]

private lemma deriv_charPoly_eval {K : Type*} [Field K] {r : ℕ} (hr : 1 ≤ r) (x y t : K) :
    (derivative (X ^ (r + 1) - C x * X ^ r - C y : K[X])).eval t =
      t ^ (r - 1) * (((r : K) + 1) * t - (r : K) * x) := by
  simp only [derivative_sub, derivative_X_pow, derivative_C_mul_X_pow, derivative_C, sub_zero,
    eval_sub, eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_cancel]
  have hpow : t ^ r = t ^ (r - 1) * t := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
  rw [hpow]
  push_cast
  ring

private lemma dvd_sq_X_sub_C_of_eval_and_deriv {K : Type*} [Field K] (f : K[X]) (α : K)
    (h0 : f.eval α = 0) (h1 : (derivative f).eval α = 0) :
    (X - C α) ^ 2 ∣ f := by
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr h0
  have hg : g.eval α = 0 := by
    have hd := h1
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
    exact hd
  obtain ⟨h, rfl⟩ := dvd_iff_isRoot.mpr hg
  exact ⟨h, by ring⟩

private lemma deriv_sq_mul_eval_self {K : Type*} [Field K] (α : K) (g : K[X]) :
    (derivative ((X - C α) ^ 2 * g)).eval α = 0 := by
  simp [derivative_mul, derivative_pow]

private lemma eval_finset_sum' {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (a : K) : (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a :=
  map_sum (evalRingHom a) f s

private lemma coeff_finset_sum' {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (f : ι → K[X]) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (lcoeff K n) f s

private lemma hermite_coeff_r {K : Type*} [Field K] {r : ℕ} (hr : 1 ≤ r)
    (α : K) (β : Fin (r - 1) → K) (hβ : Function.Injective β) (hβα : ∀ k, β k ≠ α)
    (R : K[X]) (hR : R.natDegree ≤ r) :
    let Ptilde : K[X] := ∏ k, (X - C (β k))
    let P : K[X] := (X - C α) ^ 2 * Ptilde
    R.coeff r =
      ((derivative R).eval α * Ptilde.eval α - R.eval α * (derivative Ptilde).eval α) /
        (Ptilde.eval α) ^ 2 +
      ∑ k, R.eval (β k) / (derivative P).eval (β k) := by
  classical
  intro Ptilde P
  have hPt_monic : Ptilde.Monic := prod_X_sub_C_monic β
  have hPt_deg : Ptilde.natDegree = r - 1 := prod_X_sub_C_natDegree β
  have hPt_ne : Ptilde.eval α ≠ 0 := by
    rw [prod_X_sub_C_eval]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hβα k).symm
  have hP_monic : P.Monic := ((monic_X_sub_C α).pow 2).mul hPt_monic
  have hP_deg : P.natDegree = r + 1 := by
    rw [show P = (X - C α) ^ 2 * Ptilde from rfl,
      ((monic_X_sub_C α).pow 2).natDegree_mul' hPt_monic.ne_zero,
      (monic_X_sub_C α).natDegree_pow, natDegree_X_sub_C, hPt_deg]
    omega
  have hdP_beta : ∀ k,
      (derivative P).eval (β k) =
        (β k - α) ^ 2 * ∏ j ∈ Finset.univ.erase k, (β k - β j) := by
    intro k
    have hnodal : Ptilde = Lagrange.nodal Finset.univ β := rfl
    have hPt_bk : Ptilde.eval (β k) = 0 := by
      rw [prod_X_sub_C_eval]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
    have hdPt_bk : (derivative Ptilde).eval (β k) =
        ∏ j ∈ Finset.univ.erase k, (β k - β j) := by
      rw [hnodal, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ k),
        Lagrange.eval_nodal]
    simp only [P, derivative_mul, eval_add, eval_mul, hPt_bk, mul_zero, zero_add,
      eval_pow, eval_sub, eval_X, eval_C, hdPt_bk]
  have hdP_ne : ∀ k, (derivative P).eval (β k) ≠ 0 := by
    intro k
    rw [hdP_beta k]
    refine mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (hβα k))) ?_
    exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun he => (Finset.mem_erase.mp hj).1 (hβ he).symm
  let c0 : K := R.eval α / Ptilde.eval α
  let c1 : K :=
    ((derivative R).eval α * Ptilde.eval α - R.eval α * (derivative Ptilde).eval α) /
      (Ptilde.eval α) ^ 2
  let d : Fin (r - 1) → K := fun k => R.eval (β k) / (derivative P).eval (β k)
  let B : Fin (r - 1) → K[X] := fun k =>
    (X - C α) ^ 2 * ∏ j ∈ Finset.univ.erase k, (X - C (β j))
  let H : K[X] := (C c0 + C c1 * (X - C α)) * Ptilde + ∑ k, C (d k) * B k
  have hB_monic : ∀ k, (B k).Monic := fun k =>
    ((monic_X_sub_C α).pow 2).mul (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)
  have hB_deg : ∀ k, (B k).natDegree = r := by
    intro k
    have hprod_monic : (∏ j ∈ Finset.univ.erase k, (X - C (β j))).Monic :=
      monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have hprod_deg : (∏ j ∈ Finset.univ.erase k, (X - C (β j))).natDegree = r - 2 := by
      rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
      simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
      omega
    rw [show B k = (X - C α) ^ 2 * ∏ j ∈ Finset.univ.erase k, (X - C (β j)) from rfl,
      ((monic_X_sub_C α).pow 2).natDegree_mul' hprod_monic.ne_zero,
      (monic_X_sub_C α).natDegree_pow, natDegree_X_sub_C, hprod_deg]
    have hpos : 0 < r - 1 := Fin.pos k
    omega
  have hH_alpha : H.eval α = R.eval α := by
    have hsum : (∑ k, C (d k) * B k).eval α = 0 := by
      rw [eval_finset_sum']
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [B]
    simp only [H, eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, add_zero,
      hsum, c0]
    exact div_mul_cancel₀ _ hPt_ne
  have hdH_alpha : (derivative H).eval α = (derivative R).eval α := by
    have hsum : (derivative (∑ k, C (d k) * B k)).eval α = 0 := by
      rw [derivative_sum, eval_finset_sum']
      refine Finset.sum_eq_zero fun k _ => ?_
      have hmul : C (d k) * B k =
          (X - C α) ^ 2 * (C (d k) * ∏ j ∈ Finset.univ.erase k, (X - C (β j))) := by
        simp only [B]; ring
      rw [hmul, deriv_sq_mul_eval_self]
    simp only [H, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_sub, derivative_X, sub_zero, mul_one, eval_add, eval_mul, eval_C,
      eval_sub, eval_X, sub_self, mul_zero, add_zero, hsum]
    simp only [c0, c1]
    field_simp [hPt_ne]
    ring
  have hH_beta : ∀ k, H.eval (β k) = R.eval (β k) := by
    intro k
    have hPt_bk : Ptilde.eval (β k) = 0 := by
      rw [prod_X_sub_C_eval]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
    have hB_eval : ∀ j, (B j).eval (β k) = if j = k then (derivative P).eval (β k) else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        simp only [ite_true, B, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_prod,
          hdP_beta j]
      · simp only [hjk, ite_false, B, eval_mul, eval_prod]
        have hmem : k ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_univ k⟩
        rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
    simp only [H, eval_add, eval_mul, hPt_bk, mul_zero, zero_add, eval_finset_sum', eval_C,
      hB_eval, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, d]
    exact div_mul_cancel₀ _ (hdP_ne k)
  have hP_dvd : P ∣ H - R := by
    have hsq : (X - C α) ^ 2 ∣ H - R :=
      dvd_sq_X_sub_C_of_eval_and_deriv (H - R) α
        (by simp [hH_alpha]) (by simp [hdH_alpha])
    have hprod : Ptilde ∣ H - R := by
      refine Finset.prod_dvd_of_coprime ?_ fun k _ => dvd_iff_isRoot.mpr (by simp [hH_beta k])
      intro i _ j _ hij
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (fun he => hij (hβ he))))
    have hcop : IsCoprime ((X - C α) ^ 2) Ptilde := by
      refine IsCoprime.pow_left (IsCoprime.prod_right fun k _ => ?_)
      exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (hβα k).symm))
    exact hcop.mul_dvd hsq hprod
  have hH_deg : H.natDegree ≤ r := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have h1 : (C c0 * Ptilde).natDegree ≤ r := by
        calc (C c0 * Ptilde).natDegree ≤ Ptilde.natDegree := natDegree_C_mul_le _ _
          _ = r - 1 := hPt_deg
          _ ≤ r := Nat.sub_le r 1
      have h2 : (C c1 * (X - C α) * Ptilde).natDegree ≤ r := by
        calc (C c1 * (X - C α) * Ptilde).natDegree
            ≤ ((X - C α) * Ptilde).natDegree := by
              rw [mul_assoc]; exact natDegree_C_mul_le _ _
          _ = 1 + (r - 1) := by
              rw [(monic_X_sub_C α).natDegree_mul' hPt_monic.ne_zero,
                natDegree_X_sub_C, hPt_deg]
          _ = r := by omega
      have hrew : (C c0 + C c1 * (X - C α)) * Ptilde =
          C c0 * Ptilde + C c1 * (X - C α) * Ptilde := by ring
      rw [hrew]
      exact (natDegree_add_le _ _).trans (max_le h1 h2)
    · exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
        (natDegree_C_mul_le _ _).trans (le_of_eq (hB_deg k))
  have hHR : H = R := by
    by_contra hne
    have hsub_ne : H - R ≠ 0 := sub_ne_zero.mpr hne
    have hle : P.natDegree ≤ (H - R).natDegree := natDegree_le_of_dvd hP_dvd hsub_ne
    have hlt : (H - R).natDegree ≤ r := (natDegree_sub_le H R).trans (max_le hH_deg hR)
    omega
  conv_lhs => rw [← hHR]
  have hterm1 : ((C c0 + C c1 * (X - C α)) * Ptilde).coeff r = c1 := by
    have hrew : (C c0 + C c1 * (X - C α)) * Ptilde =
        C c0 * Ptilde + C c1 * ((X - C α) * Ptilde) := by ring
    rw [hrew, coeff_add, coeff_C_mul, coeff_C_mul]
    have h0 : Ptilde.coeff r = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h1 : ((X - C α) * Ptilde).coeff r = 1 := by
      have hm : ((X - C α) * Ptilde).Monic := (monic_X_sub_C α).mul hPt_monic
      have hd : ((X - C α) * Ptilde).natDegree = r := by
        rw [(monic_X_sub_C α).natDegree_mul' hPt_monic.ne_zero, natDegree_X_sub_C, hPt_deg]; omega
      rw [← hd]
      exact hm.leadingCoeff
    rw [h0, h1, mul_zero, zero_add, mul_one]
  have hterm2 : (∑ k, C (d k) * B k).coeff r = ∑ k, d k := by
    rw [coeff_finset_sum']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_C_mul, ← hB_deg k, ← leadingCoeff, (hB_monic k).leadingCoeff, mul_one]
  simp only [H, coeff_add, hterm1, hterm2, c1, d]

private lemma rLucas_mod_coeff_eq_rLucas {K : Type*} [Field K] {r : ℕ} (hr : 1 ≤ r)
    (s : ℕ) (x y : K) (n : ℕ) :
    let P : K[X] := X ^ (r + 1) - C x * X ^ r - C y
    let Q : ℕ → K[X] := fun m => X ^ (m + r - 1) * (C ((s : K) + 1) * X - C ((s : K) * x))
    (Q n %ₘ P).coeff r = rLucasPolynomial r s x y n := by
  intro P Q
  have hP_monic : P.Monic := by
    have h1 : (X ^ (r + 1) - C x * X ^ r : K[X]).Monic :=
      (monic_X_pow (r + 1)).sub_of_left
        ((degree_C_mul_X_pow_le r x).trans_lt
          (by rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_self r))
    exact h1.sub_of_left (degree_C_le.trans_lt (by
      rw [degree_eq_natDegree h1.ne_zero]
      have hd : (X ^ (r + 1) - C x * X ^ r : K[X]).natDegree = r + 1 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow _
        · exact (natDegree_C_mul_X_pow_le x r).trans_lt (by rw [natDegree_X_pow]; omega)
      rw [hd]; exact_mod_cast Nat.succ_pos r))
  have hP_deg : P.natDegree = r + 1 := by
    have hsub : (C x * X ^ r + C y : K[X]).natDegree < (X ^ (r + 1) : K[X]).natDegree := by
      rw [natDegree_X_pow]
      exact (natDegree_add_le _ _).trans_lt
        (max_lt ((natDegree_C_mul_X_pow_le x r).trans_lt (by omega))
          (by rw [natDegree_C]; omega))
    have hrew : P = X ^ (r + 1) - (C x * X ^ r + C y) := by simp only [P]; ring
    rw [hrew, natDegree_sub_eq_left_of_natDegree_lt hsub, natDegree_X_pow]
  have hmod_eq_of_dvd : ∀ f g : K[X], P ∣ f - g → g.natDegree ≤ r → f %ₘ P = g := by
    intro f g ⟨q, hq⟩ hg
    have hf : f = g + P * q := by linear_combination hq
    have hPq : (P * q) %ₘ P = 0 := (modByMonic_eq_zero_iff_dvd hP_monic).mpr (dvd_mul_right P q)
    rw [hf, add_modByMonic, hPq, add_zero, modByMonic_eq_self_iff hP_monic]
    rw [degree_eq_natDegree hP_monic.ne_zero, hP_deg]
    exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hg)).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self r))
  have hsmall : ∀ m, 1 ≤ m → m ≤ r →
      ∃ E : K[X], E.natDegree < m ∧ Q m %ₘ P = C (x ^ m) * X ^ r + E := by
    intro m hm1 hmr
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        refine ⟨C (((s : K) + 1) * y), by rw [natDegree_C]; omega, ?_⟩
        refine hmod_eq_of_dvd (Q 1) (C (x ^ 1) * X ^ r + C (((s : K) + 1) * y))
          ⟨C ((s : K) + 1), ?_⟩ ?_
        · simp only [Q, P, show 1 + r - 1 = r by omega, pow_one, map_mul, map_add, map_one]
          ring
        · refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
          exact natDegree_C_mul_X_pow_le _ r
      · obtain ⟨E, hE, hmodk⟩ := ih (by omega) (by omega)
        have hQsucc : Q (k + 1) = X * Q k := by
          simp only [Q, show k + 1 + r - 1 = (k + r - 1) + 1 by omega, pow_succ']
          ring
        refine ⟨X * E + C (x ^ k * y), ?_, ?_⟩
        · refine (natDegree_add_le _ _).trans_lt (max_lt ?_ (by rw [natDegree_C]; omega))
          exact (natDegree_mul_le).trans_lt (by rw [natDegree_X]; omega)
        · have hdvd_k : P ∣ Q k - (C (x ^ k) * X ^ r + E) := by
            rw [← hmodk]
            exact ⟨Q k /ₘ P, by linear_combination (modByMonic_add_div (Q k) P).symm⟩
          have hdvd_next :
              P ∣ Q (k + 1) - (C (x ^ (k + 1)) * X ^ r + (X * E + C (x ^ k * y))) := by
            have h1 : P ∣ X * (Q k - (C (x ^ k) * X ^ r + E)) := dvd_mul_of_dvd_right hdvd_k X
            have h2 : P ∣ C (x ^ k) * P := dvd_mul_left P _
            have hEq : Q (k + 1) - (C (x ^ (k + 1)) * X ^ r + (X * E + C (x ^ k * y))) =
                X * (Q k - (C (x ^ k) * X ^ r + E)) + C (x ^ k) * P := by
              rw [hQsucc]
              simp only [P, pow_succ, C_mul]
              ring
            rw [hEq]
            exact dvd_add h1 h2
          refine hmod_eq_of_dvd _ _ hdvd_next ?_
          refine (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le _ r) ?_)
          refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; omega))
          exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have hQ0_deg : (Q 0).natDegree ≤ r := by
        have hrew : Q 0 = C ((s : K) + 1) * X ^ r - C ((s : K) * x) * X ^ (r - 1) := by
          simp only [Q, zero_add]
          have hp : (X : K[X]) ^ r = X ^ (r - 1) * X := by
            conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
          rw [hp]; ring
        rw [hrew]
        exact (natDegree_sub_le _ _).trans
          (max_le (natDegree_C_mul_X_pow_le _ r)
            ((natDegree_C_mul_X_pow_le _ (r - 1)).trans (Nat.sub_le r 1)))
      have hQ0_mod : Q 0 %ₘ P = Q 0 := hmod_eq_of_dvd _ _ (by simp) hQ0_deg
      rw [hQ0_mod, rLucasPolynomial_zero]
      have hrew : Q 0 = C ((s : K) + 1) * X ^ r - C ((s : K) * x) * X ^ (r - 1) := by
        simp only [Q, zero_add]
        have hp : (X : K[X]) ^ r = X ^ (r - 1) * X := by
          conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
        rw [hp]; ring
      rw [hrew, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
      simp [show r ≠ r - 1 by omega]
    | succ k =>
      by_cases hk : k < r
      · obtain ⟨E, hE, hmod⟩ := hsmall (k + 1) (by omega) (by omega)
        rw [hmod, rLucasPolynomial_succ_of_lt s x y hk, coeff_add, coeff_C_mul_X_pow,
          coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
      · have hkr : r ≤ k := Nat.le_of_not_gt hk
        rw [rLucasPolynomial_succ_of_le s x y hkr, ← ih k (by omega), ← ih (k - r) (by omega)]
        have hrec_Q : P ∣ Q (k + 1) - C x * Q k - C y * Q (k - r) := by
          refine ⟨X ^ (k - r + r - 1) * (C ((s : K) + 1) * X - C ((s : K) * x)), ?_⟩
          simp only [Q, P]
          have h1 : k + 1 + r - 1 = (k - r + r - 1) + (r + 1) := by omega
          have h2 : k + r - 1 = (k - r + r - 1) + r := by omega
          rw [h1, h2, pow_add, pow_add]
          ring
        have hrec_R : Q (k + 1) %ₘ P = C x * (Q k %ₘ P) + C y * (Q (k - r) %ₘ P) := by
          have hdeg_le : ∀ m, (Q m %ₘ P).natDegree ≤ r := fun m => by
            have hlt : (Q m %ₘ P).degree < P.degree := degree_modByMonic_lt (Q m) hP_monic
            rw [degree_eq_natDegree hP_monic.ne_zero, hP_deg] at hlt
            by_cases h0 : Q m %ₘ P = 0
            · simp [h0]
            · rw [degree_eq_natDegree h0] at hlt
              exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
          refine hmod_eq_of_dvd _ _ ?_ ?_
          · have hsub1 : P ∣ Q k - Q k %ₘ P :=
              ⟨Q k /ₘ P, by linear_combination (modByMonic_add_div (Q k) P).symm⟩
            have hsub2 : P ∣ Q (k - r) - Q (k - r) %ₘ P :=
              ⟨Q (k - r) /ₘ P, by linear_combination (modByMonic_add_div (Q (k - r)) P).symm⟩
            have hEq : Q (k + 1) - (C x * (Q k %ₘ P) + C y * (Q (k - r) %ₘ P)) =
                (Q (k + 1) - C x * Q k - C y * Q (k - r)) +
                  C x * (Q k - Q k %ₘ P) + C y * (Q (k - r) - Q (k - r) %ₘ P) := by ring
            rw [hEq]
            exact dvd_add (dvd_add hrec_Q (dvd_mul_of_dvd_right hsub1 _))
              (dvd_mul_of_dvd_right hsub2 _)
          · exact (natDegree_add_le _ _).trans
              (max_le ((natDegree_C_mul_le _ _).trans (hdeg_le k))
                ((natDegree_C_mul_le _ _).trans (hdeg_le (k - r))))
        rw [hrec_R, coeff_add, coeff_C_mul, coeff_C_mul]

/-- **Binet formula for the $r$-Lucas polynomials (one double zero).** Let $K$ be a field of
characteristic zero, let $r \ge 1$ and $s$ be natural numbers, and let $x, y, \alpha \in K$ with
$\alpha \ne 0$. Suppose that $t^{r+1} - x t^r - y = (t - \alpha)^2 \tilde P(t)$ in $K[t]$, where
$\tilde P(t) = \prod_{k=1}^{r-1} (t - \beta_k)$ for pairwise distinct
$\beta_1, \dots, \beta_{r-1} \in K$, all different from $\alpha$. Then for every $n \ge 0$ the
$r$-Lucas polynomials of type $s$ satisfy
$$V^{(r,s)}_n(x, y) = \frac{\alpha^{n+r-1}}{\tilde P(\alpha)} \left( n \, \frac{r-s}{r} + r +
\frac{s}{r} - \alpha \, \frac{r-s}{r} \, \frac{\tilde P'(\alpha)}{\tilde P(\alpha)} \right) +
\sum_{k=1}^{r-1} \frac{\beta_k^n ((s+1) \beta_k - s x)}{(r+1) \beta_k - r x}.$$

The paper's hypothesis $y = -\frac{1}{r} \left( \frac{rx}{r+1} \right)^{r+1}$ (which makes
$\alpha = rx/(r+1)$ the double zero) is replaced by the factorization it yields. The paper takes
$1 \le s \le r$; the identity holds for every $s$. The hypothesis $\alpha \ne 0$ is added: for
$r = 2$, $y = 0$ the factorization $t^2 (t - x)$ has $\alpha = 0$ and the formula fails at $n = 0$
(for $x = s = 1$: $V_0 = 2$, right side $1$). In the paper's setting $\alpha = rx/(r+1)$ with
$x \ne 0$, so $\alpha \ne 0$; the only other $\alpha = 0$ case, $r = 1$, $x = y = 0$, is dropped.

Source: Abbad and Belbachir, *The r-Fibonacci Polynomial and Its Companion
Sequences Linked with Some Classical Sequences*, INTEGERS 25 (2025),
Article A38, Theorem 1 (`integers-2025-A38-thm-1`). -/
public theorem rLucasPolynomial_eq_of_double_root {K : Type*} [Field K]
    [CharZero K] {r : ℕ} (hr : 1 ≤ r) (s : ℕ) (x y α : K) (hα : α ≠ 0) (β : Fin (r - 1) → K)
    (hβ : Function.Injective β) (hβα : ∀ k, β k ≠ α)
    (hP : (Polynomial.X ^ (r + 1) - Polynomial.C x * Polynomial.X ^ r - Polynomial.C y
      : Polynomial K) = (Polynomial.X - Polynomial.C α) ^ 2 *
        ∏ k, (Polynomial.X - Polynomial.C (β k))) (n : ℕ) :
    rLucasPolynomial r s x y n
      = α ^ (n + r - 1) / (∏ k, (Polynomial.X - Polynomial.C (β k))).eval α *
          (n * ((r - s) / r) + (r + s / r) - α * ((r - s) / r) *
            (Polynomial.derivative (∏ k, (Polynomial.X - Polynomial.C (β k)))).eval α /
              (∏ k, (Polynomial.X - Polynomial.C (β k))).eval α)
        + ∑ k, β k ^ n * ((s + 1) * β k - s * x) / ((r + 1) * β k - r * x) := by
  let Ptilde : K[X] := ∏ k, (X - C (β k))
  let P : K[X] := X ^ (r + 1) - C x * X ^ r - C y
  let Q : K[X] := X ^ (n + r - 1) * (C ((s : K) + 1) * X - C ((s : K) * x))
  let R : K[X] := Q %ₘ P
  have hPt_monic : Ptilde.Monic := prod_X_sub_C_monic β
  have hPt_deg : Ptilde.natDegree = r - 1 := prod_X_sub_C_natDegree β
  have hPt_ne : Ptilde.eval α ≠ 0 := by
    rw [prod_X_sub_C_eval]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (hβα k).symm
  have hP_monic : P.Monic := by
    rw [show P = (X - C α) ^ 2 * Ptilde from hP]
    exact ((monic_X_sub_C α).pow 2).mul hPt_monic
  have hP_deg : P.natDegree = r + 1 := by
    rw [show P = (X - C α) ^ 2 * Ptilde from hP,
      ((monic_X_sub_C α).pow 2).natDegree_mul' hPt_monic.ne_zero,
      (monic_X_sub_C α).natDegree_pow, natDegree_X_sub_C, hPt_deg]
    omega
  have hr_ne : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP_alpha : P.eval α = 0 := by
    rw [show P = (X - C α) ^ 2 * Ptilde from hP]; simp
  have hdP_alpha : (derivative P).eval α = 0 := by
    rw [show P = (X - C α) ^ 2 * Ptilde from hP]
    exact deriv_sq_mul_eval_self α Ptilde
  have hx_eq : x = ((r : K) + 1) * α / (r : K) := by
    have h0 := hdP_alpha
    rw [show P = X ^ (r + 1) - C x * X ^ r - C y from rfl, deriv_charPoly_eval hr] at h0
    have hfac : ((r : K) + 1) * α - (r : K) * x = 0 :=
      (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα)
    field_simp [hr_ne]
    linear_combination -hfac
  have hP_beta : ∀ k, P.eval (β k) = 0 := fun k => by
    rw [show P = (X - C α) ^ 2 * Ptilde from hP, eval_mul, prod_X_sub_C_eval,
      Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _), mul_zero]
  have hdP_beta_ne : ∀ k, (derivative P).eval (β k) ≠ 0 := fun k => by
    have hnodal : Ptilde = Lagrange.nodal Finset.univ β := rfl
    have hPt_bk : Ptilde.eval (β k) = 0 := by
      rw [prod_X_sub_C_eval]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
    have hdPt_bk : (derivative Ptilde).eval (β k) =
        ∏ j ∈ Finset.univ.erase k, (β k - β j) := by
      rw [hnodal, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ k),
        Lagrange.eval_nodal]
    rw [show P = (X - C α) ^ 2 * Ptilde from hP, derivative_mul, eval_add, eval_mul,
      hPt_bk, mul_zero, zero_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, hdPt_bk]
    refine mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (hβα k))) ?_
    exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun he => (Finset.mem_erase.mp hj).1 (hβ he).symm
  have hR_deg : R.natDegree ≤ r := by
    have hlt : R.degree < P.degree := degree_modByMonic_lt Q hP_monic
    rw [degree_eq_natDegree hP_monic.ne_zero, hP_deg] at hlt
    by_cases h0 : R = 0
    · simp [h0]
    · rw [degree_eq_natDegree h0] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  have hQR : Q = R + P * (Q /ₘ P) := (modByMonic_add_div Q P).symm
  have hR_alpha : R.eval α = Q.eval α := by
    have := congrArg (eval α) hQR
    simp [hP_alpha] at this
    exact this.symm
  have hdR_alpha : (derivative R).eval α = (derivative Q).eval α := by
    have := congrArg (fun f => (derivative f).eval α) hQR
    simp [derivative_add, derivative_mul, hP_alpha, hdP_alpha] at this
    exact this.symm
  have hR_beta : ∀ k, R.eval (β k) = Q.eval (β k) := fun k => by
    have := congrArg (eval (β k)) hQR
    simp [hP_beta k] at this
    exact this.symm
  have hQ_alpha : Q.eval α = α ^ (n + r - 1) * (α * (((r : K) - (s : K)) / (r : K))) := by
    simp only [Q, eval_mul, eval_pow, eval_X, eval_sub, eval_C, hx_eq]
    field_simp [hr_ne]
    ring
  have hdQ_alpha : (derivative Q).eval α =
      α ^ (n + r - 1) *
        ((n : K) * (((r : K) - (s : K)) / (r : K)) + ((r : K) + (s : K) / (r : K))) := by
    have hQ_rew : Q = C ((s : K) + 1) * X ^ (n + r) - C ((s : K) * x) * X ^ (n + r - 1) := by
      simp only [Q]
      have hp : (X : K[X]) ^ (n + r) = X ^ (n + r - 1) * X := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n + r), pow_succ]
      rw [hp]; ring
    rw [hQ_rew, derivative_sub, derivative_C_mul_X_pow, derivative_C_mul_X_pow]
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, hx_eq]
    have hcast : ((n + r - 1 : ℕ) : K) = (n : K) + (r : K) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n + r), Nat.cast_add, Nat.cast_one]
    have hnr1 : n + r - 1 = 0 ∨ 1 ≤ n + r - 1 := by omega
    rcases hnr1 with h0 | h1
    · have hn0 : n = 0 := by omega
      have hr1 : r = 1 := by omega
      subst hn0; subst hr1
      simp only [zero_add, Nat.sub_self, pow_zero, Nat.cast_zero, Nat.cast_one]
      field_simp [hr_ne]
      ring
    · have hpow1 : α ^ (n + r - 1 - 1) * α = α ^ (n + r - 1) := by
        rw [← pow_succ, Nat.sub_add_cancel h1]
      have hmul_sub : (s : K) * (((r : K) + 1) * α / (r : K)) * ((n + r - 1 : ℕ) : K) *
          α ^ (n + r - 1 - 1) =
          α ^ (n + r - 1) * ((s : K) * (((r : K) + 1) / (r : K)) * ((n : K) + (r : K) - 1)) := by
        rw [← hpow1, hcast]; ring
      rw [hmul_sub, Nat.cast_add]
      field_simp [hr_ne]
      ring
  have hcoeff : R.coeff r =
      ((derivative R).eval α * Ptilde.eval α - R.eval α * (derivative Ptilde).eval α) /
        (Ptilde.eval α) ^ 2 +
      ∑ k, R.eval (β k) / (derivative P).eval (β k) := by
    have h := hermite_coeff_r hr α β hβ hβα R hR_deg
    simpa only [← hP] using h
  rw [← rLucas_mod_coeff_eq_rLucas hr s x y n, hcoeff, hR_alpha, hdR_alpha, hQ_alpha, hdQ_alpha]
  congr 1
  · dsimp only [Ptilde] at hPt_ne ⊢
    field_simp [hPt_ne, hr_ne]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hR_beta k]
    have hne := hdP_beta_ne k
    rw [show P = X ^ (r + 1) - C x * X ^ r - C y from rfl, deriv_charPoly_eval hr] at hne ⊢
    have hpow_ne : β k ^ (r - 1) ≠ 0 := (mul_ne_zero_iff.mp hne).1
    have hden_ne : ((r : K) + 1) * β k - (r : K) * x ≠ 0 := (mul_ne_zero_iff.mp hne).2
    simp only [Q, eval_mul, eval_pow, eval_X, eval_sub, eval_C]
    have hpow : β k ^ (n + r - 1) = β k ^ n * β k ^ (r - 1) := by
      rw [show n + r - 1 = n + (r - 1) by omega, pow_add]
    rw [hpow]
    field_simp [hpow_ne, hden_ne]

end

end MetaMathlibExt
