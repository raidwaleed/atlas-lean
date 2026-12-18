/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import PhyslibExt.CondensedMatter.IsingModel.LeeYang.LeeYangAsano
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Grace–Walsh–Szegő coincidence theorem on a centred disc

Proves `grace_walsh_szego_disc`: a symmetric multi-affine complex polynomial in `d ≥ 1` variables
that vanishes in the open polydisc `D(0, R)^d` has a diagonal zero in `D(0, R)`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics

open scoped ComplexConjugate

/-- Every multi-affine function on `Fin n → ℂ` admits a multilinear expansion over subsets of
`Fin n`. -/
private lemma multiAffine_expansion :
    ∀ (n : ℕ) (p : (Fin n → ℂ) → ℂ), StatMech.LeeYang.IsMultiAffine p →
      ∃ c : Finset (Fin n) → ℂ, ∀ z : Fin n → ℂ,
        p z = ∑ S : Finset (Fin n), c S * ∏ j ∈ S, z j
  | 0, p, _ => by
    refine ⟨fun _ ↦ p Fin.elim0, fun z ↦ ?_⟩
    have hz : z = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hz
    simp [Finset.univ_unique, Finset.eq_empty_of_isEmpty]
  | n + 1, p, hp => by
    let p0 : (Fin n → ℂ) → ℂ := fun u ↦ p (Fin.cons 0 u)
    let p1 : (Fin n → ℂ) → ℂ := fun u ↦ p (Fin.cons 1 u)
    have hcons_upd : ∀ (a : ℂ) (i : Fin n) (u : Fin n → ℂ) (t : ℂ),
        (Fin.cons a (Function.update u i t) : Fin (n + 1) → ℂ) =
          Function.update (Fin.cons a u : Fin (n + 1) → ℂ) i.succ t := by
      intro a i u t
      ext j
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · simp [(Fin.succ_ne_zero i).symm]
      · by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
    have hp0 : StatMech.LeeYang.IsMultiAffine p0 := fun i u t ↦ by
      simp only [p0, hcons_upd]
      exact hp i.succ (Fin.cons 0 u) t
    have hp1 : StatMech.LeeYang.IsMultiAffine p1 := fun i u t ↦ by
      simp only [p1, hcons_upd]
      exact hp i.succ (Fin.cons 1 u) t
    obtain ⟨c0, hc0⟩ := multiAffine_expansion n p0 hp0
    obtain ⟨c1, hc1⟩ := multiAffine_expansion n p1 hp1
    let c : Finset (Fin (n + 1)) → ℂ := fun S ↦
      if 0 ∈ S then
        c1 (S.preimage Fin.succ (Fin.succ_injective n).injOn) -
          c0 (S.preimage Fin.succ (Fin.succ_injective n).injOn)
      else c0 (S.preimage Fin.succ (Fin.succ_injective n).injOn)
    refine ⟨c, fun z ↦ ?_⟩
    have hupd0 : Function.update z 0 0 = Fin.cons 0 (Fin.tail z) := by
      ext j; refine Fin.cases (by simp) (fun k ↦ by simp [Fin.tail]) j
    have hupd1 : Function.update z 0 1 = Fin.cons 1 (Fin.tail z) := by
      ext j; refine Fin.cases (by simp) (fun k ↦ by simp [Fin.tail]) j
    have hz_eq : p z = p0 (Fin.tail z) + z 0 * (p1 (Fin.tail z) - p0 (Fin.tail z)) := by
      have h := hp 0 z (z 0)
      rw [Function.update_eq_self, hupd0, hupd1] at h
      exact h
    rw [hz_eq, hc0, hc1, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hsplit : (∑ S : Finset (Fin (n + 1)), c S * ∏ j ∈ S, z j) =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ 0 ∉ S),
          c S * ∏ j ∈ S, z j) +
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n + 1)) ↦ 0 ∈ S),
          c S * ∏ j ∈ S, z j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : Finset (Fin (n + 1)) ↦ 0 ∉ S)]
      simp only [not_not]
    rw [hsplit]
    congr 1
    · refine Finset.sum_bij (fun T _ ↦ T.map ⟨Fin.succ, Fin.succ_injective n⟩)
        (fun T _ ↦ by simp)
        (fun T₁ _ T₂ _ h ↦ Finset.map_injective _ h)
        (fun S hS ↦ ?_)
        (fun T _ ↦ ?_)
      · have h0S : (0 : Fin (n + 1)) ∉ S := (Finset.mem_filter.mp hS).2
        refine ⟨S.preimage Fin.succ (Fin.succ_injective n).injOn, Finset.mem_univ _, ?_⟩
        ext j
        refine Fin.cases ?_ (fun k ↦ by simp) j
        simp [h0S]
      · have h0m : (0 : Fin (n + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective n⟩ := by simp
        have hpre : (T.map ⟨Fin.succ, Fin.succ_injective n⟩).preimage Fin.succ
            (Fin.succ_injective n).injOn = T := by
          ext k; simp
        simp only [c, h0m, ↓reduceIte, hpre, Finset.prod_map, Function.Embedding.coeFn_mk]
        rfl
    · refine Finset.sum_bij (fun T _ ↦ insert 0 (T.map ⟨Fin.succ, Fin.succ_injective n⟩))
        (fun T _ ↦ by simp)
        (fun T₁ _ T₂ _ h ↦ ?_)
        (fun S hS ↦ ?_)
        (fun T _ ↦ ?_)
      · ext k
        have hk : Fin.succ k ∈ insert (0 : Fin (n + 1))
            (T₁.map ⟨Fin.succ, Fin.succ_injective n⟩) ↔
            Fin.succ k ∈ insert (0 : Fin (n + 1))
              (T₂.map ⟨Fin.succ, Fin.succ_injective n⟩) := by rw [h]
        simpa using hk
      · have h0S : (0 : Fin (n + 1)) ∈ S := (Finset.mem_filter.mp hS).2
        refine ⟨S.preimage Fin.succ (Fin.succ_injective n).injOn, Finset.mem_univ _, ?_⟩
        ext j
        refine Fin.cases ?_ (fun k ↦ by simp) j
        simp [h0S]
      · have h0m : (0 : Fin (n + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective n⟩ := by simp
        have hpre : (insert (0 : Fin (n + 1)) (T.map ⟨Fin.succ, Fin.succ_injective n⟩)).preimage
            Fin.succ (Fin.succ_injective n).injOn = T := by
          ext k; simp
        simp only [c, Finset.mem_insert_self, ↓reduceIte, hpre, Finset.prod_insert h0m,
          Finset.prod_map, Function.Embedding.coeFn_mk]
        change z 0 * (c1 T * ∏ x ∈ T, z x.succ - c0 T * ∏ x ∈ T, z x.succ) =
          (c1 T - c0 T) * (z 0 * ∏ x ∈ T, z x.succ)
        ring

/-- Polar derivative identity for a symmetric multi-affine function `p : (Fin n → ℂ) → ℂ`:
its diagonal polynomial `P` has `P.natDegree ≤ n` and satisfies
`n * p(w₀, y, ..., y) = n * P(y) + (w₀ - y) * P'(y)`. -/
private lemma polar_derivative_identity {n : ℕ} (hn : 1 ≤ n) {p : (Fin n → ℂ) → ℂ}
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ), p (z ∘ σ) = p z)
    (haff : StatMech.LeeYang.IsMultiAffine p) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧
      (∀ t : ℂ, P.eval t = p (fun _ ↦ t)) ∧
      (∀ w₀ y : ℂ, (n : ℂ) * p (Function.update (fun _ ↦ y) ⟨0, hn⟩ w₀) =
        (n : ℂ) * P.eval y + (w₀ - y) * P.derivative.eval y) := by
  obtain ⟨c, hc⟩ := multiAffine_expansion n p haff
  let P : Polynomial ℂ :=
    ∑ S : Finset (Fin n), Polynomial.C (c S) * Polynomial.X ^ S.card
  have hdeg : P.natDegree ≤ n := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun S _ ↦ ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le S.card).trans (by
        simpa [Fintype.card_fin] using Finset.card_le_univ S))
  have heval : ∀ t : ℂ, P.eval t = p (fun _ ↦ t) := fun t ↦ by
    rw [hc, ← Polynomial.coe_evalRingHom]
    simp [P]
  have hderiv : ∀ y : ℂ, P.derivative.eval y =
      ∑ S : Finset (Fin n), c S * (S.card : ℂ) * y ^ (S.card - 1) := fun y ↦ by
    rw [← Polynomial.coe_evalRingHom]
    simp only [P, map_sum, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun S _ ↦ by ring
  refine ⟨P, hdeg, heval, fun w₀ y ↦ ?_⟩
  have hcoord : ∀ i : Fin n,
      p (Function.update (fun _ ↦ y) i w₀) - p (fun _ ↦ y) =
        ∑ S : Finset (Fin n),
          if i ∈ S then c S * ((w₀ - y) * y ^ (S.card - 1)) else 0 := fun i ↦ by
    rw [hc, hc, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      have hprod1 : (∏ j ∈ S, Function.update (fun _ ↦ y) i w₀ j) = w₀ * y ^ (S.card - 1) := by
        rw [← Finset.mul_prod_erase S _ hi, Function.update_self]
        congr 1
        have hrest : (∏ j ∈ S.erase i, Function.update (fun _ ↦ y) i w₀ j) =
            ∏ _j ∈ S.erase i, y :=
          Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
        rw [hrest, Finset.prod_const, Finset.card_erase_of_mem hi]
      have hprod2 : (∏ _j ∈ S, y) = y * y ^ (S.card - 1) := by
        rw [Finset.prod_const, ← pow_succ', Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩)]
      rw [hprod1, hprod2]
      ring
    · simp only [hi, ↓reduceIte]
      have hprod : (∏ j ∈ S, Function.update (fun _ ↦ y) i w₀ j) = ∏ _j ∈ S, y :=
        Finset.prod_congr rfl fun j hj ↦ by simp [show j ≠ i from fun h ↦ hi (h ▸ hj)]
      rw [hprod, sub_self]
  have hsym_eq : ∀ i : Fin n,
      p (Function.update (fun _ ↦ y) i w₀) = p (Function.update (fun _ ↦ y) ⟨0, hn⟩ w₀) := by
    intro i
    have hcomp : Function.update (fun _ ↦ y) i w₀ =
        (Function.update (fun _ ↦ y) ⟨0, hn⟩ w₀) ∘ Equiv.swap i ⟨0, hn⟩ := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · by_cases hj0 : j = ⟨0, hn⟩
        · subst hj0; simp [hji, Ne.symm hji]
        · simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hji hj0, hji, hj0]
    rw [hcomp, hsym]
  have hsum_lhs : (∑ i : Fin n, (p (Function.update (fun _ ↦ y) i w₀) - p (fun _ ↦ y))) =
      (n : ℂ) * (p (Function.update (fun _ ↦ y) ⟨0, hn⟩ w₀) - p (fun _ ↦ y)) := by
    simp only [hsym_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_rhs : (∑ i : Fin n, ∑ S : Finset (Fin n),
        if i ∈ S then c S * ((w₀ - y) * y ^ (S.card - 1)) else 0) =
      (w₀ - y) * P.derivative.eval y := by
    rw [Finset.sum_comm, hderiv y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hflt : (Finset.univ.filter fun i : Fin n ↦ i ∈ S) = S := by ext i; simp
    rw [hflt]
    ring
  have htot : (n : ℂ) * (p (Function.update (fun _ ↦ y) ⟨0, hn⟩ w₀) - p (fun _ ↦ y)) =
      (w₀ - y) * P.derivative.eval y := by
    rw [← hsum_lhs, ← hsum_rhs]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord i
  rw [← heval y] at htot
  linear_combination htot

/-- Key complex disc separation lemma: for `‖w₀‖ < R` and `‖y‖ < R`, there exists `c : ℂ` such
that `Re(conj c * 1) > 0` and `Re(conj c * ((w₀ - r) / (y - r))) > 0` for all `r` with `‖r‖ ≥ R`.
Geometrically, `r ↦ (w₀ - r) / (y - r)` maps `{‖r‖ ≥ R}` into a closed disc of center `c` and
radius `ρ < ‖c‖` containing `1`. -/
private lemma exists_halfplane_disc {R : ℝ} (hR : 0 < R) {w₀ y : ℂ}
    (hw₀ : ‖w₀‖ < R) (hy : ‖y‖ < R) :
    ∃ c : ℂ, 0 < (conj c * 1).re ∧
      ∀ r : ℂ, R ≤ ‖r‖ → y - r ≠ 0 ∧ 0 < (conj c * ((w₀ - r) / (y - r))).re := by
  set D : ℝ := R ^ 2 - ‖y‖ ^ 2
  have hD : 0 < D := by
    dsimp only [D]
    nlinarith [norm_nonneg y]
  have hDw : 0 < R ^ 2 - ‖w₀‖ ^ 2 := by nlinarith [norm_nonneg w₀]
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  set c : ℂ := ((R ^ 2 : ℝ) - conj y * w₀) / (D : ℂ)
  set ρ : ℝ := R * ‖y - w₀‖ / D
  -- Check `ρ < ‖c‖` via `|R^2 - conj y * w₀|^2 - R^2 |y - w₀|^2 = (R^2 - |y|^2)(R^2 - |w₀|^2) > 0`
  have hρ_lt_c : ρ < ‖c‖ := by
    have hnum_lt : R * ‖y - w₀‖ < ‖(R ^ 2 : ℂ) - conj y * w₀‖ := by
      have hsq : (R * ‖y - w₀‖) ^ 2 < ‖(R ^ 2 : ℂ) - conj y * w₀‖ ^ 2 := by
        have h1 : ‖(R ^ 2 : ℂ) - conj y * w₀‖ ^ 2 =
            R ^ 4 - 2 * R ^ 2 * (conj y * w₀).re + ‖y‖ ^ 2 * ‖w₀‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
          have hR2 : ((R ^ 2 : ℂ)).re = R ^ 2 := by norm_cast
          have hR2i : ((R ^ 2 : ℂ)).im = 0 := by norm_cast
          rw [hR2, hR2i]
          ring
        have h2 : (R * ‖y - w₀‖) ^ 2 =
            R ^ 2 * (‖y‖ ^ 2 - 2 * (conj y * w₀).re + ‖w₀‖ ^ 2) := by
          rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
            Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
          ring
        rw [h1, h2]
        nlinarith
      nlinarith [norm_nonneg (y - w₀), norm_nonneg ((R ^ 2 : ℂ) - conj y * w₀)]
    have hc_norm : ‖c‖ = ‖(R ^ 2 : ℂ) - conj y * w₀‖ / D := by
      dsimp only [c]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le]
      simp
    rw [hc_norm]
    exact div_lt_div_of_pos_right hnum_lt hD
  -- General fact: any `z` with `‖z - c‖ ≤ ρ` satisfies `0 < (conj c * z).re`
  have hball_pos : ∀ z : ℂ, ‖z - c‖ ≤ ρ → 0 < (conj c * z).re := fun z hz ↦ by
    have hre_decomp : (conj c * z).re = ‖c‖ ^ 2 + (conj c * (z - c)).re := by
      have h1 : conj c * z = conj c * c + conj c * (z - c) := by ring
      rw [h1, Complex.add_re]
      congr 1
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hcs : -(‖c‖ * ‖z - c‖) ≤ (conj c * (z - c)).re := by
      have h1 : (conj c * (z - c)).re ≥ -‖conj c * (z - c)‖ :=
        neg_le_of_abs_le (Complex.abs_re_le_norm _)
      rw [norm_mul, Complex.norm_conj] at h1
      linarith
    have hc_pos : 0 < ‖c‖ := lt_of_le_of_lt (by positivity) hρ_lt_c
    nlinarith
  refine ⟨c, ?_, fun r hr ↦ ?_⟩
  · -- `‖1 - c‖ ≤ ρ`
    apply hball_pos 1
    have h1c : (1 : ℂ) - c = conj y * (w₀ - y) / (D : ℂ) := by
      dsimp only [c]
      field_simp [hDc]
      have hconj : conj y * y = (‖y‖ : ℂ) ^ 2 := Complex.conj_mul' y
      dsimp only [D]
      push_cast
      linear_combination hconj
    rw [h1c, norm_div, norm_mul, Complex.norm_conj, norm_sub_rev, Complex.norm_real,
      Real.norm_of_nonneg hD.le]
    dsimp only [ρ]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)) hD.le
  · have hyr : y - r ≠ 0 := fun h ↦ by
      have : y = r := sub_eq_zero.mp h
      subst this; linarith
    refine ⟨hyr, hball_pos _ ?_⟩
    -- Express `(w₀ - r) / (y - r) - c = (y - w₀) * ((r - y)⁻¹ - conj y / D)`
    have hry : r - y ≠ 0 := fun h ↦ hyr (by linear_combination -h)
    have hdiff : (w₀ - r) / (y - r) - c =
        (y - w₀) * ((r - y)⁻¹ - conj y / (D : ℂ)) := by
      dsimp only [c]
      have hconj : conj y * y = (‖y‖ : ℂ) ^ 2 := Complex.conj_mul' y
      have hneg : (r - y)⁻¹ = -(y - r)⁻¹ := by rw [← neg_sub, inv_neg]
      rw [hneg]
      field_simp [hyr, hDc]
      dsimp only [D]
      push_cast
      linear_combination (y - r) * hconj
    rw [hdiff, norm_mul]
    have hinv_le : ‖(r - y)⁻¹ - conj y / (D : ℂ)‖ ≤ R / D := by
      have hfactor : (r - y)⁻¹ - conj y / (D : ℂ) =
          ((D : ℂ) - conj y * (r - y)) / ((r - y) * (D : ℂ)) := by
        field_simp [hry, hDc]
      rw [hfactor, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD.le]
      rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr hry) hD) hD]
      -- Need `‖D - conj y * (r - y)‖ ≤ R * ‖r - y‖`
      suffices hsq : ‖(D : ℂ) - conj y * (r - y)‖ ^ 2 ≤ (R * ‖r - y‖) ^ 2 by
        have h0 : 0 ≤ R * ‖r - y‖ := by positivity
        have hle : ‖(D : ℂ) - conj y * (r - y)‖ ≤ R * ‖r - y‖ := by
          nlinarith [norm_nonneg ((D : ℂ) - conj y * (r - y))]
        nlinarith
      have h1 : ‖(D : ℂ) - conj y * (r - y)‖ ^ 2 =
          D ^ 2 - 2 * D * (conj y * (r - y)).re + ‖y‖ ^ 2 * ‖r - y‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
          Complex.normSq_apply]
        ring
      have h2 : ‖r‖ ^ 2 = ‖r - y‖ ^ 2 + 2 * (conj y * (r - y)).re + ‖y‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
        ring
      have hr2 : R ^ 2 ≤ ‖r‖ ^ 2 := by nlinarith [norm_nonneg r]
      rw [h1, mul_pow]
      dsimp only [D] at h1 ⊢
      nlinarith
    dsimp only [ρ]
    calc ‖y - w₀‖ * ‖(r - y)⁻¹ - conj y / (D : ℂ)‖
        ≤ ‖y - w₀‖ * (R / D) := mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)
      _ = R * ‖y - w₀‖ / D := by ring

/-- Logarithmic derivative of a product of linear factors `∏ r ∈ ms, (X - C r)`. -/
private lemma derivative_eval_div_prod_linear (ms : Multiset ℂ) (y : ℂ)
    (hy : ∀ r ∈ ms, y - r ≠ 0) :
    (ms.map fun r ↦ Polynomial.X - Polynomial.C r).prod.derivative.eval y /
      (ms.map fun r ↦ Polynomial.X - Polynomial.C r).prod.eval y =
      (ms.map fun r ↦ (y - r)⁻¹).sum := by
  induction ms using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hya : y - a ≠ 0 := hy a (Multiset.mem_cons_self a s)
    have hys : ∀ r ∈ s, y - r ≠ 0 := fun r hr ↦ hy r (Multiset.mem_cons_of_mem hr)
    have hprod_ne : (s.map fun r ↦ Polynomial.X - Polynomial.C r).prod.eval y ≠ 0 := by
      rw [Polynomial.eval_multiset_prod]
      apply Multiset.prod_ne_zero
      intro h0
      obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp (by simpa [Multiset.map_map] using h0)
      exact hys r hr (by simpa using hr0)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [← ih hys]
    field_simp [hya, hprod_ne]

/-- Laguerre's polar-derivative theorem on an open disc: if `P ∈ ℂ[X]` has `P.natDegree ≤ n`
(`1 ≤ n`) and `n * P(y) + (w₀ - y) * P'(y) = 0` with `‖w₀‖ < R` and `‖y‖ < R`, then `P` has a
root in `D(0, R)`. -/
private lemma laguerre_polar_zero_in_disc {n : ℕ} (hn : 1 ≤ n) {P : Polynomial ℂ}
    (hdeg : P.natDegree ≤ n) {R : ℝ} (hR : 0 < R) {w₀ y : ℂ}
    (hw₀ : ‖w₀‖ < R) (hy : ‖y‖ < R)
    (hpolar : (n : ℂ) * P.eval y + (w₀ - y) * P.derivative.eval y = 0) :
    ∃ x : ℂ, ‖x‖ < R ∧ P.eval x = 0 := by
  by_contra hno
  push Not at hno
  have hP0 : P ≠ 0 := fun h ↦ hno 0 (by simpa using hR) (by simp [h])
  have hPy : P.eval y ≠ 0 := hno y hy
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hPfac : P = Polynomial.C P.leadingCoeff *
      (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod :=
    hsplits.eq_prod_roots
  have hcard_le : P.roots.card ≤ n := by
    rw [← hsplits.natDegree_eq_card_roots]
    exact hdeg
  have hroots_ge : ∀ r ∈ P.roots, R ≤ ‖r‖ := fun r hr ↦ by
    by_contra hlt
    push Not at hlt
    exact hno r hlt ((Polynomial.mem_roots hP0).mp hr)
  obtain ⟨c, hc1, hcr⟩ := exists_halfplane_disc hR hw₀ hy
  have hlog : P.derivative.eval y / P.eval y = (P.roots.map fun r ↦ (y - r)⁻¹).sum := by
    have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hprodeval_ne : (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.eval y ≠ 0 := by
      intro h0
      apply hPy
      rw [hPfac, Polynomial.eval_mul, h0, mul_zero]
    calc P.derivative.eval y / P.eval y
        = (P.leadingCoeff *
            (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.derivative.eval y) /
          (P.leadingCoeff *
            (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.eval y) := by
          conv_lhs => rw [hPfac]
          simp
      _ = (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.derivative.eval y /
          (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod.eval y :=
          mul_div_mul_left _ _ hlc
      _ = (P.roots.map fun r ↦ (y - r)⁻¹).sum :=
          derivative_eval_div_prod_linear P.roots y fun r hr ↦ (hcr r (hroots_ge r hr)).1
  have hdiv : (n : ℂ) + (w₀ - y) * (P.roots.map fun r ↦ (y - r)⁻¹).sum = 0 := by
    rw [← hlog]
    have h1 : ((n : ℂ) * P.eval y + (w₀ - y) * P.derivative.eval y) / P.eval y = 0 := by
      rw [hpolar, zero_div]
    rw [add_div, mul_div_cancel_right₀ _ hPy, mul_div_assoc] at h1
    exact h1
  have hsum_eq : ((n - P.roots.card : ℕ) : ℂ) +
      (P.roots.map fun r ↦ (w₀ - r) / (y - r)).sum = 0 := by
    have hstep : (P.roots.map fun r ↦ (w₀ - r) / (y - r)).sum =
        (P.roots.card : ℂ) + (w₀ - y) * (P.roots.map fun r ↦ (y - r)⁻¹).sum := by
      have hterm : ∀ r ∈ P.roots, (w₀ - r) / (y - r) = 1 + (w₀ - y) * (y - r)⁻¹ := fun r hr ↦ by
        have hne := (hcr r (hroots_ge r hr)).1
        field_simp [hne]
        ring
      have hmap_eq : (P.roots.map fun r ↦ (w₀ - r) / (y - r)) =
          (P.roots.map fun r ↦ 1 + (w₀ - y) * (y - r)⁻¹) :=
        Multiset.map_congr rfl hterm
      rw [hmap_eq, Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
        mul_one, ← Multiset.sum_map_mul_left]
    rw [hstep, ← add_assoc, ← Nat.cast_add, Nat.sub_add_cancel hcard_le]
    exact hdiv
  -- Multiply by `conj c` and take real parts to get a strictly positive sum equal to `0`
  have hre0 : ((n - P.roots.card : ℕ) : ℝ) * (conj c * 1).re +
      (P.roots.map fun r ↦ (conj c * ((w₀ - r) / (y - r))).re).sum = 0 := by
    have hmul : conj c * (((n - P.roots.card : ℕ) : ℂ) +
        (P.roots.map fun r ↦ (w₀ - r) / (y - r)).sum) = 0 := by
      rw [hsum_eq, mul_zero]
    have hre := congrArg Complex.re hmul
    rw [mul_add, Complex.add_re, Complex.zero_re] at hre
    have h1 : (conj c * ((n - P.roots.card : ℕ) : ℂ)).re =
        ((n - P.roots.card : ℕ) : ℝ) * (conj c * 1).re := by
      simp [mul_comm]
    have h2 : (conj c * (P.roots.map fun r ↦ (w₀ - r) / (y - r)).sum).re =
        (P.roots.map fun r ↦ (conj c * ((w₀ - r) / (y - r))).re).sum := by
      rw [← Multiset.sum_map_mul_left]
      have hre_sum : ∀ ms : Multiset ℂ, ms.sum.re = (ms.map Complex.re).sum := fun ms ↦ by
        induction ms using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp [ih]
      rw [hre_sum, Multiset.map_map]
      rfl
    rw [h1, h2] at hre
    exact hre
  have hms_nonneg : 0 ≤ (P.roots.map fun r ↦ (conj c * ((w₀ - r) / (y - r))).re).sum := by
    apply Multiset.sum_nonneg
    intro z hz
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hz
    exact (hcr r (hroots_ge r hr)).2.le
  rcases eq_or_lt_of_le hcard_le with hcard_eq | hcard_lt
  · have hne : P.roots ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hcard_eq
      omega
    obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hne
    have hms_pos : 0 < (P.roots.map fun r ↦ (conj c * ((w₀ - r) / (y - r))).re).sum := by
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hr₀
      rw [hs, Multiset.map_cons, Multiset.sum_cons]
      have h0 : 0 < (conj c * ((w₀ - r₀) / (y - r₀))).re := (hcr r₀ (hroots_ge r₀ hr₀)).2
      have hrest : 0 ≤ (s.map fun r ↦ (conj c * ((w₀ - r) / (y - r))).re).sum := by
        apply Multiset.sum_nonneg
        intro z hz
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hz
        exact (hcr r (hroots_ge r (hs ▸ Multiset.mem_cons_of_mem hr))).2.le
      linarith
    have hfirst : 0 ≤ ((n - P.roots.card : ℕ) : ℝ) * (conj c * 1).re :=
      mul_nonneg (Nat.cast_nonneg _) hc1.le
    linarith
  · have hsub_pos : (0 : ℝ) < ((n - P.roots.card : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hcard_lt
    have hfirst : 0 < ((n - P.roots.card : ℕ) : ℝ) * (conj c * 1).re :=
      mul_pos hsub_pos hc1
    linarith

/-- Induction on `d ≥ 1` for symmetric multi-affine functions `p : (Fin d → ℂ) → ℂ`. -/
private lemma grace_walsh_szego_disc_aux :
    ∀ (d : ℕ), 1 ≤ d → ∀ (R : ℝ), 0 < R → ∀ (p : (Fin d → ℂ) → ℂ),
      (∀ (σ : Equiv.Perm (Fin d)) (z : Fin d → ℂ), p (z ∘ σ) = p z) →
      StatMech.LeeYang.IsMultiAffine p →
      (∃ w : Fin d → ℂ, (∀ j, ‖w j‖ < R) ∧ p w = 0) →
      ∃ x : ℂ, ‖x‖ < R ∧ p (fun _ ↦ x) = 0
  | 0, hd, _, _, _, _, _, _ => by omega
  | 1, _, R, _, p, _, _, ⟨w, hw, hpw⟩ => by
    refine ⟨w 0, hw 0, ?_⟩
    have hfun : (fun _ : Fin 1 ↦ w 0) = w := funext fun j ↦ by
      rw [Subsingleton.elim j 0]
    rw [hfun, hpw]
  | k + 2, _, R, hR, p, hsym, haff, ⟨w, hw, hpw⟩ => by
    -- Fix `w 0` and apply the induction hypothesis to the remaining `k + 1` variables
    let q : (Fin (k + 1) → ℂ) → ℂ := fun u ↦ p (Fin.cons (w 0) u)
    have hq_sym : ∀ (σ : Equiv.Perm (Fin (k + 1))) (u : Fin (k + 1) → ℂ), q (u ∘ σ) = q u := by
      intro σ u
      let τ : Equiv.Perm (Fin (k + 2)) :=
        { toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
          invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
          left_inv := fun j ↦ Fin.cases (by simp) (fun i ↦ by simp) j
          right_inv := fun j ↦ Fin.cases (by simp) (fun i ↦ by simp) j }
      have hcomp : Fin.cons (w 0) (u ∘ σ) = (Fin.cons (w 0) u) ∘ τ := by
        ext j
        refine Fin.cases (by simp [τ]) (fun i ↦ by simp [τ]) j
      dsimp only [q]
      rw [hcomp, hsym]
    have hq_aff : StatMech.LeeYang.IsMultiAffine q := fun i u t ↦ by
      have hupd : ∀ a : ℂ,
          (Fin.cons (w 0) (Function.update u i a) : Fin (k + 2) → ℂ) =
            Function.update (Fin.cons (w 0) u : Fin (k + 2) → ℂ) i.succ a := by
        intro a; ext j
        refine Fin.cases (by simp [(Fin.succ_ne_zero i).symm])
          (fun m ↦ by by_cases h : m = i <;> simp [h]) j
      simp only [q, hupd]
      exact haff i.succ (Fin.cons (w 0) u) t
    have hq_zero : ∃ u : Fin (k + 1) → ℂ, (∀ j, ‖u j‖ < R) ∧ q u = 0 := by
      refine ⟨Fin.tail w, fun j ↦ hw j.succ, ?_⟩
      dsimp only [q]
      have hcons : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
      rw [hcons, hpw]
    obtain ⟨y, hy, hqy⟩ :=
      grace_walsh_szego_disc_aux (k + 1) (by omega) R hR q hq_sym hq_aff hq_zero
    obtain ⟨P, hPdeg, hPeval, hPpolar⟩ := polar_derivative_identity (by omega : 1 ≤ k + 2) hsym haff
    have hupd_eq : Function.update (fun _ : Fin (k + 2) ↦ y) ⟨0, by omega⟩ (w 0) =
        Fin.cons (w 0) (fun _ ↦ y) := by
      ext j; refine Fin.cases (by simp) (fun m ↦ by simp) j
    have hpolar0 : ((k + 2 : ℕ) : ℂ) * P.eval y + (w 0 - y) * P.derivative.eval y = 0 := by
      rw [← hPpolar (w 0) y, hupd_eq]
      change ((k + 2 : ℕ) : ℂ) * q (fun _ ↦ y) = 0
      rw [hqy, mul_zero]
    obtain ⟨x, hx, hPx⟩ :=
      laguerre_polar_zero_in_disc (by omega : 1 ≤ k + 2) hPdeg hR (hw 0) hy hpolar0
    exact ⟨x, hx, by rw [← hPeval x, hPx]⟩

/-- **Grace–Walsh–Szegő coincidence theorem on a centred disc.** Let $d \ge 1$ be an integer,
$R > 0$ a real number and $Q \in \mathbb{C}[z_1, \dots, z_d]$ a complex polynomial in $d$
variables. Suppose that $Q$ is symmetric, meaning that permuting its variables does not change
it, and multi-affine, meaning that for each $j$, once the variables other than $z_j$ are fixed,
what remains is a function $a + b z_j$ of $z_j$ with $a, b \in \mathbb{C}$; for a polynomial,
this says that no variable occurs in a monomial with an exponent above $1$. If $Q$ vanishes at
a point $(w_1, \dots, w_d) \in \mathbb{C}^d$ with $|w_j| < R$ for all $j$, then its diagonal
restriction $t \mapsto Q(t, t, \dots, t)$ vanishes at some $t \in \mathbb{C}$ with $|t| < R$.

This is the open-disc case of the coincidence theorem; other circular regions are not covered.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(§6.4, Lemma 6.43, p. 175)][pemantle2024acsv], stated there for symmetric multi-affine polynomials,
with no condition on $d$ or $R$. -/
public theorem grace_walsh_szego_disc (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (Q : MvPolynomial (Fin d) ℂ) (hQ : Q.IsSymmetric)
    (hQaff : StatMech.LeeYang.IsMultiAffine fun z : Fin d → ℂ => MvPolynomial.eval z Q)
    (hzero : ∃ w : Fin d → ℂ, (∀ j, ‖w j‖ < R) ∧ MvPolynomial.eval w Q = 0) :
    ∃ x : ℂ, ‖x‖ < R ∧ MvPolynomial.eval (fun _ => x) Q = 0 := by
  have hsym : ∀ (σ : Equiv.Perm (Fin d)) (z : Fin d → ℂ),
      MvPolynomial.eval (z ∘ σ) Q = MvPolynomial.eval z Q := fun σ z ↦ by
    rw [← MvPolynomial.eval_rename, hQ σ]
  exact grace_walsh_szego_disc_aux d hd R hR _ hsym hQaff hzero

end MathlibExt.Combinatorics
