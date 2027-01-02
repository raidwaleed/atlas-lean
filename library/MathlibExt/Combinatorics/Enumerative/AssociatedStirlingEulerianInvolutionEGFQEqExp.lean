/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import MathlibExt.Combinatorics.RCyclePermCount
public import MathlibExt.Combinatorics.FixedPointFreeInvolutionWeights
public import MathlibExt.Combinatorics.UniformCycleLengthSeries
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularEulerianEqEulerian
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedStirlingEulerianSucc
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRMinusPermEGFEq
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianInvolutionExcedanceCycleSum
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFixedPointFreeInvolutionEGFQEqExp
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianExpEulerianEGFPrimitive
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc

/-!
# Excedance generating function of involutions

The exponential generating function of involutions, weighted by `x` to the number of
excedances and `q` to the number of cycles, is the formal exponential of
`q * (u + x * u^2 / 2)` (`MetaMathlibExt.involutionEGF_q_eq_exp`).

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 39.
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial

section Helpers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The exponential over `ℚ`, substituted into series with zero constant term, is additive. -/
private theorem subst_expQ_add {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp ℚ).subst (f + g) =
      (PowerSeries.exp ℚ).subst f * (PowerSeries.exp ℚ).subst g := by
  let x : Fin 2 → MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X
  have hxy : (PowerSeries.exp ℚ).subst (x 0 + x 1) =
      (PowerSeries.exp ℚ).subst (x 0) * (PowerSeries.exp ℚ).subst (x 1) := by
    ext e
    rw [PowerSeries.coeff_subst_X_zero_add_X_one,
      PowerSeries.coeff_subst_X_zero_subst_mul_X_one]
    simp only [PowerSeries.coeff_exp, Algebra.algebraMap_self_apply]
    have h : ((e 0 + e 1).choose (e 0) : ℚ) * (e 0).factorial * (e 1).factorial =
        (e 0 + e 1).factorial := by
      exact_mod_cast (show (e 0 + e 1).choose (e 0) * (e 0).factorial * (e 1).factorial =
        (e 0 + e 1).factorial by
        simpa only [Nat.add_sub_cancel_left] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (e 0) (e 1)))
    field_simp
    exact h
  let inputs : Fin 2 → PowerSeries R := ![f, g]
  have hinputs : MvPowerSeries.HasSubst inputs :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by
      intro i
      fin_cases i
      · exact hf
      · exact hg)
  have hx (i : Fin 2) : PowerSeries.HasSubst (x i) := .X i
  have hsum : PowerSeries.HasSubst (x 0 + x 1) := .of_constantCoeff_zero (by simp [x])
  have hcomp {z : MvPowerSeries (Fin 2) ℚ} (hz : PowerSeries.HasSubst z) :
      MvPowerSeries.subst inputs ((PowerSeries.exp ℚ).subst z) =
        (PowerSeries.exp ℚ).subst (MvPowerSeries.subst inputs z) :=
    MvPowerSeries.subst_comp_subst_apply hz.const hinputs _
  have h := congrArg (MvPowerSeries.substAlgHom (R := ℚ) hinputs) hxy
  rw [map_mul] at h
  simp only [MvPowerSeries.substAlgHom_apply] at h
  rw [hcomp hsum, hcomp (hx 0), hcomp (hx 1), MvPowerSeries.subst_add hinputs] at h
  simpa [x, inputs, MvPowerSeries.subst_X hinputs] using h

/-- Substituting into `exp R` agrees with substituting into `exp ℚ`. -/
private theorem subst_expR_eq_expQ {f : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) :
    (PowerSeries.exp R).subst f = (PowerSeries.exp ℚ).subst f := by
  ext n
  rw [PowerSeries.coeff_subst' (.of_constantCoeff_zero' hf),
    PowerSeries.coeff_subst' (.of_constantCoeff_zero' hf)]
  refine finsum_congr fun d => ?_
  simp [PowerSeries.coeff_exp, Algebra.smul_def]

private theorem subst_exp_add {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp R).subst (f + g) =
      (PowerSeries.exp R).subst f * (PowerSeries.exp R).subst g := by
  rw [subst_expR_eq_expQ hf, subst_expR_eq_expQ hg,
    subst_expR_eq_expQ (by simp [hf, hg]), subst_expQ_add hf hg]

private theorem coeff_exp_linear (a : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst (PowerSeries.C a * PowerSeries.X)
      (PowerSeries.exp R)) = (n.factorial : ℚ)⁻¹ • a ^ n := by
  rw [← PowerSeries.smul_eq_C_mul, ← PowerSeries.rescale_eq_subst, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  simp [Algebra.smul_def, mul_comm]

private theorem coeff_exp_quadratic (a : R) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.subst (PowerSeries.C a * PowerSeries.X ^ 2) (PowerSeries.exp R)) =
      if 2 ∣ n then ((n / 2).factorial : ℚ)⁻¹ • a ^ (n / 2) else 0 := by
  have hseries :
      PowerSeries.subst (PowerSeries.C a * PowerSeries.X ^ 2) (PowerSeries.exp R) =
        PowerSeries.subst (PowerSeries.X ^ 2) (PowerSeries.rescale a (PowerSeries.exp R)) := by
    rw [PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' a)
        (PowerSeries.HasSubst.X_pow (by decide)),
      PowerSeries.subst_smul (PowerSeries.HasSubst.X_pow (by decide)),
      PowerSeries.subst_X (PowerSeries.HasSubst.X_pow (by decide)),
      PowerSeries.smul_eq_C_mul]
  rw [hseries, PowerSeries.coeff_subst_X_pow (by decide)]
  simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.smul_def, mul_comm]

omit [Algebra ℚ R] in
/-- Grouping a sum over the antidiagonal by the parity of the second index. -/
private theorem antidiagonal_parity_sum (f g : ℕ → R) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, f p.1 * (if 2 ∣ p.2 then g (p.2 / 2) else 0) =
      ∑ t ∈ Finset.range (n / 2 + 1), f (n - 2 * t) * g t := by
  let F : ℕ × ℕ → R := fun p => f p.1 * (if 2 ∣ p.2 then g (p.2 / 2) else 0)
  let e : ℕ → ℕ × ℕ := fun t => (n - 2 * t, 2 * t)
  have hinj : Set.InjOn e (Finset.range (n / 2 + 1) : Set ℕ) := by
    intro a _ b _ h
    simp only [e, Prod.mk.injEq] at h
    omega
  symm
  calc
    ∑ t ∈ Finset.range (n / 2 + 1), f (n - 2 * t) * g t =
        ∑ t ∈ Finset.range (n / 2 + 1), F (e t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [F, e]
    _ = ∑ p ∈ (Finset.range (n / 2 + 1)).image e, F p := (Finset.sum_image hinj).symm
    _ = ∑ p ∈ Finset.antidiagonal n, F p := by
      apply Finset.sum_subset
      · intro p hp
        simp only [Finset.mem_image, Finset.mem_range, e] at hp
        obtain ⟨t, ht, rfl⟩ := hp
        rw [Finset.mem_antidiagonal]
        omega
      · intro p hp hnot
        rw [Finset.mem_antidiagonal] at hp
        by_cases h2 : 2 ∣ p.2
        · exfalso
          apply hnot
          obtain ⟨k, hk⟩ := h2
          rw [Finset.mem_image]
          refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
          ext <;> simp [e] <;> omega
        · simp [F, h2]

/-- Uniform form of the weighted count of involutions, grouped by the number of two-cycles. -/
private theorem involution_weight_sum (x q : R) (m : ℕ) :
    ∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm 2 m),
        x ^ excedanceCount m σ * q ^ cycleQuotientCount σ =
      ∑ t ∈ Finset.range (m / 2 + 1),
        ((m.factorial : ℚ) / (2 ^ t * (m - 2 * t).factorial * t.factorial)) •
          (q ^ (m - t) * x ^ t) := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [(involution_excedance_cycle_sum x q n).1, show 2 * n / 2 = n by omega]
    refine (Finset.sum_range_reflect _ _).symm.trans (Finset.sum_congr rfl fun t ht => ?_)
    have ht' : t ≤ n := by have := Finset.mem_range.mp ht; omega
    rw [show n + 1 - 1 - t = n - t by omega, show n - (n - t) = t by omega,
      show 2 * (n - t) = 2 * n - 2 * t by omega, show n + (n - t) = 2 * n - t by omega]
  · rw [(involution_excedance_cycle_sum x q n).2, show (2 * n + 1) / 2 = n by omega]
    refine (Finset.sum_range_reflect _ _).symm.trans (Finset.sum_congr rfl fun t ht => ?_)
    have ht' : t ≤ n := by have := Finset.mem_range.mp ht; omega
    rw [show n + 1 - 1 - t = n - t by omega, show n - (n - t) = t by omega,
      show 2 * (n - t) + 1 = 2 * n + 1 - 2 * t by omega,
      show n + (n - t) + 1 = 2 * n + 1 - t by omega]

end Helpers

/-! ### Corollary 39

Here `R` is a commutative `ℚ`-algebra and `x q : R`. `permExcedanceCycleEGF P x q` is the
series `∑_n ∑_{σ ∈ P_n} x^{e(σ)} q^{c(σ)} u^n/n!`, and `exp F` for `F` with zero constant
term is `PowerSeries.subst F (PowerSeries.exp R)`. -/

/-- **Excedance generating function of involutions.** Let $R$ be a commutative
$\mathbb{Q}$-algebra and $x, q \in R$. For a permutation $\sigma$ write $e(\sigma)$ for the number
of $i$ with $\sigma(i) > i$ and $c(\sigma)$ for its number of cycles, fixed points included.
Summing over the involutions $\sigma$ of $\{0, \dots, n-1\}$ (permutations all of whose cycles
have length at most $2$), the following identity of formal power series in $u$ over $R$ holds:
$$\sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} \frac{u^n}{n!} = \exp(q(u + x u^2/2)).$$

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 39 (`jis-2025-25.5.7-cor-39`). -/
public theorem involutionEGF_q_eq_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (x q : R) :
    permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) x q =
      PowerSeries.subst
        (PowerSeries.C q * (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • x) * PowerSeries.X ^ 2))
        (PowerSeries.exp R)
    := by
  have hsplit : PowerSeries.C q * (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • x) *
      PowerSeries.X ^ 2) = PowerSeries.C q * PowerSeries.X +
        PowerSeries.C (q * ((2 : ℚ)⁻¹ • x)) * PowerSeries.X ^ 2 := by
    rw [map_mul]
    ring
  rw [hsplit, subst_exp_add (by simp) (by simp)]
  ext n
  rw [coeff_permExcedanceCycleEGF, PowerSeries.coeff_mul]
  simp only [coeff_exp_linear, coeff_exp_quadratic]
  refine Eq.trans ?_ (antidiagonal_parity_sum (fun i => ((i.factorial : ℚ)⁻¹ • q ^ i))
    (fun t => (t.factorial : ℚ)⁻¹ • (q * ((2 : ℚ)⁻¹ • x)) ^ t) n).symm
  rw [involution_weight_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : 2 * t ≤ n := by have := Finset.mem_range.mp ht; omega
  simp only [mul_smul_comm, smul_pow, mul_pow, smul_mul_assoc, smul_smul]
  rw [← mul_assoc, ← pow_add, show n - 2 * t + t = n - t by omega]
  congr 1
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  have hm : ((n - 2 * t).factorial : ℚ) ≠ 0 := by positivity
  have hk : (t.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  rw [← mul_pow]
  norm_num

end

end MetaMathlibExt
