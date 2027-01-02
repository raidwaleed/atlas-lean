/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Signed summation by parts with adjacent denominators

`MathlibExt.signed_discrete_green_orthogonal` gives the boundary term and the resulting
orthogonality for polynomial eigenfunctions, without a sign restriction on the weights.
-/

open Filter Polynomial
open scoped Topology

namespace MathlibExt

-- Absorb the polynomial in an exponential factor, leaving the factorial series summable.
private lemma summable_factorial_mul_eval_div (a : ℝ) (P D : ℝ[X])
    (hD : ∀ x : ℕ, D.eval (x : ℝ) ≠ 0) :
    Summable (fun x : ℕ ↦ a ^ x / ((x.factorial : ℝ) * D.eval (x : ℝ)) * P.eval (x : ℝ)) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, Tendsto (fun x : ℕ ↦ (D.eval (x : ℝ))⁻¹) atTop (𝓝 c) := by
    rcases le_or_gt D.degree 0 with hd | hd
    · rw [eq_C_of_degree_le_zero hd]
      simp only [eval_C]
      exact ⟨_, tendsto_const_nhds⟩
    · refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
      simp only [norm_inv]
      have hnat : Tendsto (fun x : ℕ ↦ ‖(x : ℝ)‖) atTop atTop := by
        simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
      exact (D.tendsto_norm_atTop hd hnat).inv_tendsto_atTop
  have hp : Tendsto (fun x : ℕ ↦ P.eval (x : ℝ) / Real.exp x) atTop (𝓝 0) :=
    P.tendsto_div_exp_atTop.comp tendsto_natCast_atTop_atTop
  have h := hp.mul hc
  rw [← Nat.cofinite_eq_atTop] at h
  have hs : Summable (fun x : ℕ ↦ ‖(a * Real.exp 1) ^ x / (x.factorial : ℝ)‖) :=
    (Real.summable_pow_div_factorial (a * Real.exp 1)).abs
  refine (hs.mul_tendsto_const h).congr fun x ↦ ?_
  rw [mul_pow, ← Real.exp_nat_mul, mul_one]
  have he := Real.exp_ne_zero (x : ℝ)
  have hf : (x.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero x)
  field_simp [hD x]

/-- **Signed summation by parts.** Let $a\ne 0$ be real, $Q,p,q$ real polynomials with
$Q(x)\ne 0$ at every nonnegative integer, and $h$ any real sequence. Set
$w_x=a^x/(x!Q(x)Q(x+1))$ and
$$
(Lp)(x)=-a\frac{Q(x)}{Q(x+1)}p(x+1)+h_xp(x)-x\frac{Q(x+1)}{Q(x)}p(x-1),
$$
omitting the last term at zero. For $N\ge 0$ the sum of $w_x((Lp)(x)q(x)-p(x)(Lq)(x))$
from zero through $N$ equals
$$
-\frac{a^{N+1}}{N!Q(N+1)^2}\big(p(N+1)q(N)-p(N)q(N+1)\big).
$$
This boundary tends to zero, and the series of $w_xp(x)q(x)$ converges absolutely. Its sum
is zero if $p,q$ satisfy the eigenvalue equations for distinct real eigenvalues on the lattice.
The hypothesis `_ha` retains the page's nonzero parameter, though the identity and estimates
also hold at zero because they never divide by $a$. -/
public theorem signed_discrete_green_orthogonal (a : ℝ) (Q : ℝ[X]) (h : ℕ → ℝ) (p q : ℝ[X])
    (_ha : a ≠ 0) (hQ : ∀ x : ℕ, Q.eval (x : ℝ) ≠ 0) :
    let e := fun (p : ℝ[X]) (x : ℕ) ↦ p.eval (x : ℝ)
    let w := fun x : ℕ ↦ a ^ x / ((x.factorial : ℝ) * e Q x * e Q (x + 1))
    let L := fun (p : ℝ[X]) (x : ℕ) ↦ -a * e Q x / e Q (x + 1) * e p (x + 1) + h x * e p x +
      (if x = 0 then 0 else -(x : ℝ) * e Q (x + 1) / e Q x * e p (x - 1))
    let F := fun N : ℕ ↦ -a ^ (N + 1) / ((N.factorial : ℝ) * e Q (N + 1) ^ 2) *
      (e p (N + 1) * e q N - e p N * e q (N + 1))
    (∀ N, (∑ x ∈ Finset.range (N + 1), w x * (L p x * e q x - e p x * L q x)) = F N) ∧
      Tendsto F atTop (𝓝 0) ∧ Summable (fun x ↦ |w x * e p x * e q x|) ∧
      ∀ l m : ℝ, l ≠ m → (∀ x, L p x = l * e p x) → (∀ x, L q x = m * e q x) →
        (∑' x, w x * e p x * e q x) = 0 := by
  intro e w L F
  have hq (x : ℕ) : e Q x ≠ 0 := hQ x
  let c (x : ℕ) := -a ^ (x + 1) / ((x.factorial : ℝ) * e Q (x + 1) ^ 2)
  have flux (x : ℕ) :
      w x * (-a * e Q x / e Q (x + 1)) = c x ∧
      w (x + 1) * (-((x + 1 : ℕ) : ℝ) * e Q (x + 1 + 1) / e Q (x + 1)) = c x := by
    have hf : (x.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero x)
    have hx : ((x + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero x)
    constructor
    · dsimp only [w, c]
      rw [pow_succ]
      field_simp [hq]
    · dsimp only [w, c]
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hq]
  have F_eq (x : ℕ) : F x = c x * (e p (x + 1) * e q x - e p x * e q (x + 1)) := rfl
  -- Index the boundary by prefix length, including the empty prefix.
  let G : ℕ → ℝ := fun | 0 => 0 | x + 1 => F x
  have step (x : ℕ) : w x * (L p x * e q x - e p x * L q x) = G (x + 1) - G x := by
    cases x with
    | zero =>
      change _ = F 0 - 0
      rw [F_eq, ← (flux 0).1]
      simp only [L, ite_true]
      ring
    | succ x =>
      change _ = F (x + 1) - F x
      rw [F_eq, F_eq, ← (flux (x + 1)).1, ← (flux x).2]
      simp only [L, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      ring
  have telescope (n : ℕ) :
      (∑ x ∈ Finset.range n, w x * (L p x * e q x - e p x * L q x)) = G n - G 0 := by
    simp_rw [step]
    exact Finset.sum_range_sub G n
  have finite (N : ℕ) :
      (∑ x ∈ Finset.range (N + 1), w x * (L p x * e q x - e p x * L q x)) = F N := by
    rw [telescope]
    exact sub_zero _
  have shift (x : ℕ) : (Q.comp (X + 1)).eval (x : ℝ) ≠ 0 := by
    simpa only [eval_comp, eval_add, eval_X, eval_one, Nat.cast_succ] using hQ (x + 1)
  have hw : Summable (fun x ↦ w x * e p x * e q x) := by
    have hs := summable_factorial_mul_eval_div a (p * q) (Q * Q.comp (X + 1))
      (fun x ↦ by rw [eval_mul]; exact mul_ne_zero (hQ x) (shift x))
    simpa only [w, e, eval_mul, eval_comp, eval_add, eval_X, eval_one, Nat.cast_succ,
      mul_assoc] using hs
  have hF : Tendsto F atTop (𝓝 0) := by
    have hs := summable_factorial_mul_eval_div a (p.comp (X + 1) * q - p * q.comp (X + 1))
      (Q.comp (X + 1) ^ 2) (fun x ↦ by rw [eval_pow]; exact pow_ne_zero _ (shift x))
    apply Summable.tendsto_atTop_zero
    refine (hs.mul_left (-a)).congr fun x ↦ ?_
    simp only [F, e, eval_sub, eval_mul, eval_pow, eval_comp, eval_add, eval_X, eval_one,
      Nat.cast_succ, pow_succ a]
    ring
  refine ⟨finite, hF, hw.abs, ?_⟩
  intro l m hlm hp hq'
  have sums (N : ℕ) : (l - m) * (∑ x ∈ Finset.range (N + 1), w x * e p x * e q x) = F N := by
    rw [← finite N, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hp x, hq' x]
    ring
  have ht := (hw.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (l - m)
  have hz := tendsto_nhds_unique (ht.congr' (Eventually.of_forall sums)) hF
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hlm)

end MathlibExt
