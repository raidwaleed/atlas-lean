/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Conjugate reversal and root multiplicity

`MathlibExt.reflected_rootMultiplicity_eq` compares the multiplicities of individual points,
not just the total numbers of roots inside and outside the unit circle.
-/

open Polynomial
open scoped ComplexConjugate

namespace MathlibExt

/-- **Conjugate reversal preserves root multiplicities.** Let $p$ be a complex polynomial of
degree $n\ge 1$ with coefficients $a_{n-k}=w\overline{a_k}$ for $0\le k\le n$, where $|w|=1$.
With roots listed with multiplicity,
$$
p(X)=w\overline{a_n}\prod_{j=1}^n(1-\overline{\zeta_j}X).
$$
Zero is not a root. Every nonzero $a$ has the same root multiplicity as $1/\overline a$,
and reflection fixes every point on the unit circle. The nonzero restriction gives reflection
its geometric domain; Lean's total inverse also fixes zero, where the multiplicity is zero. -/
public theorem reflected_rootMultiplicity_eq (p : ℂ[X]) (w : ℂ) (hn : 1 ≤ p.natDegree)
    (hw : ‖w‖ = 1) (hs : ∀ k ≤ p.natDegree, p.coeff (p.natDegree - k) = w * conj (p.coeff k)) :
    p = C (w * conj p.leadingCoeff) * (p.roots.map (fun a ↦ 1 - C (conj a) * X)).prod ∧
      0 ∉ p.roots ∧ (∀ a : ℂ, a ≠ 0 → p.rootMultiplicity a = p.rootMultiplicity (1 / conj a)) ∧
      (∀ a : ℂ, ‖a‖ = 1 → 1 / conj a = a) := by
  classical
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt hn
  have hc : w * conj p.leadingCoeff ≠ 0 := by
    have hw0 := norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)
    exact mul_ne_zero hw0 (by simpa using leadingCoeff_ne_zero.mpr hp)
  have h0 : 0 ∉ p.roots := by
    have h := hs p.natDegree le_rfl
    rw [Nat.sub_self, coeff_zero_eq_eval_zero, coeff_natDegree] at h
    exact fun hroot ↦ hc (h.symm.trans ((mem_roots hp).mp hroot))
  let rev : ℂ[X] →* ℂ[X] :=
    { toFun := fun f ↦ f.reverse.map (starRingEnd ℂ)
      map_one' := by simp [reverse]
      map_mul' := fun f g ↦ by rw [reverse_mul_of_domain, Polynomial.map_mul] }
  have hrev : p = C w * rev p := by
    ext k
    change p.coeff k = (C w * p.reverse.map (starRingEnd ℂ)).coeff k
    rw [coeff_C_mul, coeff_map, coeff_reverse]
    rcases le_or_gt k p.natDegree with hk | hk
    · rw [revAt_le hk]
      simpa only [Nat.sub_sub_self hk] using hs (p.natDegree - k) (Nat.sub_le _ _)
    · rw [revAt_eq_self_of_lt hk, coeff_eq_zero_of_natDegree_lt hk, map_zero, mul_zero]
  have linear (a : ℂ) : rev (X - C a) = 1 - C (conj a) * X := by
    have hx : reflect 1 (X : ℂ[X]) = 1 := by simp
    change (X - C a).reverse.map (starRingEnd ℂ) = _
    rw [reverse, natDegree_X_sub_C, reflect_sub, hx, reflect_C, pow_one, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  have fac : p = C (w * conj p.leadingCoeff) *
      (p.roots.map (fun a ↦ 1 - C (conj a) * X)).prod := by
    have hlead : rev (C p.leadingCoeff) = C (conj p.leadingCoeff) := by
      change (C p.leadingCoeff).reverse.map (starRingEnd ℂ) = _
      rw [reverse_C, Polynomial.map_C]
    have h := congrArg rev (IsAlgClosed.splits p).eq_prod_roots
    rw [map_mul, hlead, ← Multiset.prod_hom _ rev, Multiset.map_map] at h
    simpa only [Function.comp_def, linear, ← mul_assoc, ← C.map_mul] using
      hrev.trans (congrArg (C w * ·) h)
  -- Each linear factor contributes one reflected root, with repetitions retained.
  let r := fun a : ℂ ↦ 1 / conj a
  have roots_eq : p.roots = p.roots.map r := by
    refine (congrArg Polynomial.roots fac).trans ?_
    rw [roots_C_mul _ hc, roots_multiset_prod, Multiset.bind_map, ← Multiset.bind_singleton]
    · refine Multiset.bind_congr fun a ha ↦ ?_
      have ha0 : a ≠ 0 := fun he ↦ h0 (he ▸ ha)
      have hca : conj a ≠ 0 := by simpa using ha0
      rw [show 1 - C (conj a) * X = C (-conj a) * X + C 1 by simp [sub_eq_neg_add],
        roots_C_mul_X_add_C 1 (neg_ne_zero.mpr hca)]
      simp [r, one_div]
    · intro h
      exact hp (fac.trans (by rw [Multiset.prod_eq_zero h, mul_zero]))
  refine ⟨fac, h0, ?_, ?_⟩
  · intro a _
    have hr : Function.Involutive r := by intro z; simp [r, one_div]
    have h := Multiset.count_map_eq_count' r p.roots hr.injective a
    rw [← roots_eq, count_roots, count_roots] at h
    exact h.symm
  · intro a ha
    rw [one_div, ← Complex.inv_eq_conj ha, inv_inv]

end MathlibExt
