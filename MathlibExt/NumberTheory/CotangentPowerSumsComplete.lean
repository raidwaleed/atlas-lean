/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import MathlibExt.NumberTheory.CotangentPowerSums
public import MathlibExt.NumberTheory.CotangentPowerSumsBernoulli
public import MathlibExt.NumberTheory.CotangentPowerSumsIMulCotPowEqSumIteratedDerivCot
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Girstmair's cotangent power sums

Proofs of the odd and even cases of Theorem 1 from Kurt Girstmair, *Cotangent Power Sums and
Character Coordinates*, INTEGERS 25 (2025), Article A63.
-/

namespace MetaMathlibExt

@[expose] public section

/-! ### Section 1: Raabe's multiplication theorem for Bernoulli polynomials -/

private lemma bernoulli_mul_sum (d : ℕ) (hd : 0 < d) (j : ℕ) (x : ℚ) :
    (d : ℚ) ^ j * ∑ u ∈ Finset.range d, (Polynomial.bernoulli j).eval ((x + u) / d) =
      (d : ℚ) * (Polynomial.bernoulli j).eval x := by
  open PowerSeries in
  let F (t : ℚ) : PowerSeries ℚ :=
    PowerSeries.mk fun n => Polynomial.aeval t ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)
  have hgen (t : ℚ) : F t * (PowerSeries.exp ℚ - 1) =
      PowerSeries.X * PowerSeries.rescale t (PowerSeries.exp ℚ) :=
    Polynomial.bernoulli_generating_function t
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hexp_ne : PowerSeries.exp ℚ - 1 ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    simp [PowerSeries.coeff_exp] at h1
  have hres_ne : PowerSeries.rescale ((d : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1 ≠ 0 := by
    intro h
    have h1 := congrArg (PowerSeries.coeff 1) h
    simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, hd0] at h1
  have hres_add (a b : ℚ) : PowerSeries.rescale (a + b) (PowerSeries.exp ℚ) =
      PowerSeries.rescale a (PowerSeries.exp ℚ) * PowerSeries.rescale b (PowerSeries.exp ℚ) := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_mul]
    simp_rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hbin : (a + b) ^ n = ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * a ^ k * b ^ (n - k) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hbin]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch := Nat.choose_mul_factorial_mul_factorial hkn
    have hchQ : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast hch
    have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfnk : ((n - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hch0 : (n.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    rw [← hchQ]
    field_simp [hfk, hfnk, hch0]
  have hres_pow (a : ℚ) (u : ℕ) :
      PowerSeries.rescale ((u : ℚ) * a) (PowerSeries.exp ℚ) =
        (PowerSeries.rescale a (PowerSeries.exp ℚ)) ^ u := by
    induction u with
    | zero =>
      ext n; cases n <;> simp
    | succ u ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hres_add, ih, pow_succ]
  -- Compute `(∑ u ∈ range d, F ((x + u) / d)) * (rescale d⁻¹ exp - 1) * (exp - 1)`:
  have hgeom : (∑ u ∈ Finset.range d,
        (PowerSeries.rescale ((d : ℚ)⁻¹) (PowerSeries.exp ℚ)) ^ u) *
      (PowerSeries.rescale ((d : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1) = PowerSeries.exp ℚ - 1 := by
    rw [geom_sum_mul, ← hres_pow, mul_inv_cancel₀ hd0]
    have h1 : PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ) = PowerSeries.exp ℚ := by
      ext n; simp
    rw [h1]
  have hsum_F : (∑ u ∈ Finset.range d, F ((x + u) / d)) *
      (PowerSeries.rescale ((d : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1) =
      PowerSeries.X * PowerSeries.rescale (x / d) (PowerSeries.exp ℚ) := by
    apply mul_right_cancel₀ hexp_ne
    calc ((∑ u ∈ Finset.range d, F ((x + u) / d)) *
            (PowerSeries.rescale ((d : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1)) *
          (PowerSeries.exp ℚ - 1)
        = ((∑ u ∈ Finset.range d, F ((x + u) / d)) * (PowerSeries.exp ℚ - 1)) *
            (PowerSeries.rescale ((d : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1) := by ring
      _ = (∑ u ∈ Finset.range d, PowerSeries.X *
            PowerSeries.rescale ((x + u) / d) (PowerSeries.exp ℚ)) *
            (PowerSeries.rescale ((d : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1) := by
          rw [Finset.sum_mul]; simp_rw [hgen]
      _ = PowerSeries.X * PowerSeries.rescale (x / d) (PowerSeries.exp ℚ) *
            ((∑ u ∈ Finset.range d,
              (PowerSeries.rescale ((d : ℚ)⁻¹) (PowerSeries.exp ℚ)) ^ u) *
            (PowerSeries.rescale ((d : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1)) := by
          have hpull : ∑ u ∈ Finset.range d,
              PowerSeries.X * PowerSeries.rescale ((x + u) / d) (PowerSeries.exp ℚ) =
              PowerSeries.X * PowerSeries.rescale (x / d) (PowerSeries.exp ℚ) *
                ∑ u ∈ Finset.range d,
                  (PowerSeries.rescale ((d : ℚ)⁻¹) (PowerSeries.exp ℚ)) ^ u := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hadd : (x + (u : ℚ)) / d = x / d + (u : ℚ) * (d : ℚ)⁻¹ := by ring
            rw [hadd, hres_add, hres_pow]; ring
          rw [hpull]; ring
      _ = PowerSeries.X * PowerSeries.rescale (x / d) (PowerSeries.exp ℚ) *
            (PowerSeries.exp ℚ - 1) := by rw [hgeom]
  have hres_F : PowerSeries.C (d : ℚ) * PowerSeries.rescale ((d : ℚ)⁻¹) (F x) *
      (PowerSeries.rescale ((d : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1) =
      PowerSeries.X * PowerSeries.rescale (x / d) (PowerSeries.exp ℚ) := by
    have h1 := congrArg (PowerSeries.rescale ((d : ℚ)⁻¹)) (hgen x)
    simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X,
      PowerSeries.rescale_rescale] at h1
    have h2 : x * (d : ℚ)⁻¹ = x / d := by ring
    rw [h2] at h1
    calc PowerSeries.C (d : ℚ) * PowerSeries.rescale ((d : ℚ)⁻¹) (F x) *
            (PowerSeries.rescale ((d : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1)
        = PowerSeries.C (d : ℚ) * (PowerSeries.rescale ((d : ℚ)⁻¹) (F x) *
            (PowerSeries.rescale ((d : ℚ)⁻¹) (PowerSeries.exp ℚ) - 1)) := by ring
      _ = PowerSeries.C (d : ℚ) * (PowerSeries.C ((d : ℚ)⁻¹) * PowerSeries.X *
            PowerSeries.rescale (x / d) (PowerSeries.exp ℚ)) := by rw [h1]
      _ = (PowerSeries.C (d : ℚ) * PowerSeries.C ((d : ℚ)⁻¹)) *
            (PowerSeries.X * PowerSeries.rescale (x / d) (PowerSeries.exp ℚ)) := by ring
      _ = PowerSeries.X * PowerSeries.rescale (x / d) (PowerSeries.exp ℚ) := by
          rw [← map_mul, mul_inv_cancel₀ hd0, map_one, one_mul]
  have hseries : ∑ u ∈ Finset.range d, F ((x + u) / d) =
      PowerSeries.C (d : ℚ) * PowerSeries.rescale ((d : ℚ)⁻¹) (F x) :=
    mul_right_cancel₀ hres_ne (hsum_F.trans hres_F.symm)
  have hcoeff := congrArg (PowerSeries.coeff j) hseries
  simp only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, F,
    PowerSeries.coeff_mk, map_smul, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id, smul_eq_mul, one_div] at hcoeff
  have hfj : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have h1 : (j.factorial : ℚ)⁻¹ *
      ∑ u ∈ Finset.range d, (Polynomial.bernoulli j).eval ((x + u) / d) =
      (d : ℚ) * ((d : ℚ)⁻¹ ^ j * ((j.factorial : ℚ)⁻¹ * (Polynomial.bernoulli j).eval x)) := by
    rw [Finset.mul_sum]; exact hcoeff
  have h2 : ∑ u ∈ Finset.range d, (Polynomial.bernoulli j).eval ((x + u) / d) =
      (d : ℚ) * ((d : ℚ)⁻¹ ^ j * (Polynomial.bernoulli j).eval x) := by
    have := congrArg (fun z => (j.factorial : ℚ) * z) h1
    rw [← mul_assoc, mul_inv_cancel₀ hfj, one_mul] at this
    rw [this]; field_simp [hfj]
  rw [h2]
  have hdj : (d : ℚ) ^ j * (d : ℚ)⁻¹ ^ j = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hd0, one_pow]
  linear_combination ((d : ℚ) * (Polynomial.bernoulli j).eval x) * hdj

/-! ### Section 2: Finite Bernoulli–cotangent derivative identity -/

private lemma contDiffAt_iteratedDeriv_of_top {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜}
    (hf : ContDiffAt 𝕜 ⊤ f x) (k : ℕ) : ContDiffAt 𝕜 ⊤ (iteratedDeriv k f) x := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

/-- For `ζ ≠ 1` with `ζ^n = 1` (`n ≥ 2`), the `j`-th Bernoulli sum equals the `(j - 1)`-th
derivative of `t ↦ (ζ * exp (t / n) - 1)⁻¹` at `0`. -/
private lemma sum_exp_mul_bernoulli_eq_iteratedDeriv {n : ℕ} (hn : 2 ≤ n) {ζ : ℂ}
    (hζ1 : ζ ≠ 1) (hζn : ζ ^ n = 1) (j : ℕ) (hj : 1 ≤ j) :
    (∑ a ∈ Finset.range n,
        ζ ^ a * (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ)) / (j : ℂ) =
      iteratedDeriv (j - 1) (fun t : ℝ => (ζ * Complex.exp ((t : ℂ) / n) - 1)⁻¹) 0 := by
  let g : ℝ → ℂ := fun t => (ζ * Complex.exp ((t : ℂ) / n) - 1)⁻¹
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcexp_cd : ∀ c : ℂ, ContDiffAt ℝ ⊤ (fun t : ℝ => Complex.exp (c * (t : ℂ))) 0 := fun c =>
    (contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt).cexp
  -- `g` is `C^∞` near `0` because `ζ * exp 0 - 1 = ζ - 1 ≠ 0`:
  have hg_contDiff : ContDiffAt ℝ ⊤ g 0 := by
    have h1 : ContDiffAt ℝ ⊤ (fun t : ℝ => ζ * Complex.exp ((t : ℂ) / n) - 1) 0 := by
      have hexp : ContDiffAt ℝ ⊤ (fun t : ℝ => Complex.exp ((t : ℂ) / n)) 0 :=
        (Complex.ofRealCLM.contDiff.contDiffAt.div_const (n : ℂ)).cexp
      exact (contDiffAt_const.mul hexp).sub contDiffAt_const
    refine h1.inv ?_
    simp [sub_ne_zero, hζ1]
  -- Product identity on `nhds 0` where `ζ * exp (t / n) - 1 ≠ 0`:
  have hprod_ev : (fun t : ℝ => (Complex.exp (t : ℂ) - 1) * g t) =ᶠ[nhds (0 : ℝ)]
      fun t : ℝ => ∑ a ∈ Finset.range n, ζ ^ a * Complex.exp (((a : ℂ) / n) * (t : ℂ)) := by
    have hcont : Continuous (fun t : ℝ => ζ * Complex.exp ((t : ℂ) / n) - 1) := by fun_prop
    have hne0 : ζ * Complex.exp (((0 : ℝ) : ℂ) / n) - 1 ≠ 0 := by simp [sub_ne_zero, hζ1]
    filter_upwards [hcont.continuousAt.eventually_ne hne0] with t ht
    have hgeom : (∑ a ∈ Finset.range n, (ζ * Complex.exp ((t : ℂ) / n)) ^ a) *
        (ζ * Complex.exp ((t : ℂ) / n) - 1) =
        (ζ * Complex.exp ((t : ℂ) / n)) ^ n - 1 := geom_sum_mul _ n
    have hpow : (ζ * Complex.exp ((t : ℂ) / n)) ^ n = Complex.exp (t : ℂ) := by
      rw [mul_pow, hζn, one_mul, ← Complex.exp_nat_mul]
      congr 1; field_simp [hn0]
    rw [hpow] at hgeom
    have hsum_eq : ∑ a ∈ Finset.range n, (ζ * Complex.exp ((t : ℂ) / n)) ^ a =
        ∑ a ∈ Finset.range n, ζ ^ a * Complex.exp (((a : ℂ) / n) * (t : ℂ)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 2; ring
    rw [← hsum_eq]; dsimp only [g]
    rw [mul_comm, ← div_eq_inv_mul, div_eq_iff ht, hgeom]
  -- Helper: `iteratedDeriv m (fun t : ℝ => Complex.exp (c * t)) 0 = c ^ m`:
  have hderiv_exp : ∀ (c : ℂ) (m : ℕ),
      iteratedDeriv m (fun t : ℝ => Complex.exp (c * (t : ℂ))) 0 = c ^ m := by
    intro c m
    have hfun : ∀ m : ℕ, iteratedDeriv m (fun t : ℝ => Complex.exp (c * (t : ℂ))) =
        fun t : ℝ => c ^ m * Complex.exp (c * (t : ℂ)) := by
      intro k
      induction k with
      | zero => ext t; simp
      | succ k ih =>
        rw [iteratedDeriv_succ, ih]
        ext t
        have hd : HasDerivAt (fun s : ℝ => c ^ k * Complex.exp (c * (s : ℂ)))
            (c ^ k * (Complex.exp (c * (t : ℂ)) * (c * 1))) t := by
          refine HasDerivAt.const_mul (c ^ k) ?_
          have hlin : HasDerivAt (fun s : ℝ => c * (s : ℂ)) (c * 1) t :=
            (Complex.ofRealCLM.hasDerivAt).const_mul c
          exact hlin.cexp
        rw [hd.deriv]; ring
    rw [hfun m]; simp
  -- Helper: `iteratedDeriv l (fun t : ℝ => Complex.exp t - 1) 0 = if l = 0 then 0 else 1`:
  have hderiv_exp_sub : ∀ l : ℕ,
      iteratedDeriv l (fun t : ℝ => Complex.exp (t : ℂ) - 1) 0 = if l = 0 then 0 else 1 := by
    intro l
    cases l with
    | zero => simp
    | succ l =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have h1 : iteratedDeriv (l + 1) (fun t : ℝ => Complex.exp (t : ℂ) - 1) =
          iteratedDeriv l (fun t : ℝ => Complex.exp (t : ℂ)) := by
        rw [iteratedDeriv_succ']
        congr 1
        ext t
        have hd : HasDerivAt (fun s : ℝ => Complex.exp (s : ℂ) - 1)
            (Complex.exp (t : ℂ) * 1 - 0) t :=
          (Complex.ofRealCLM.hasDerivAt.cexp).sub (hasDerivAt_const t (1 : ℂ))
        simpa using hd.deriv
      rw [h1]
      have := hderiv_exp 1 l
      simpa using this
  -- Triangular recurrence for `iteratedDeriv r g 0`:
  have hrec_g : ∀ m : ℕ, 1 ≤ m →
      ∑ r ∈ Finset.range m, (m.choose r : ℂ) * iteratedDeriv r g 0 =
        ∑ a ∈ Finset.range n, ζ ^ a * ((a : ℂ) / n) ^ m := by
    intro m hm
    have h1 := hprod_ev.iteratedDeriv_eq m
    have hLHS : iteratedDeriv m (fun t : ℝ => (Complex.exp (t : ℂ) - 1) * g t) 0 =
        ∑ r ∈ Finset.range m, (m.choose r : ℂ) * iteratedDeriv r g 0 := by
      have hexp1 : ContDiffAt ℝ m (fun t : ℝ => Complex.exp (t : ℂ) - 1) 0 :=
        ((Complex.ofRealCLM.contDiff.contDiffAt.cexp).sub contDiffAt_const).of_le le_top
      rw [iteratedDeriv_fun_mul hexp1 (hg_contDiff.of_le le_top)]
      rw [Finset.sum_range_succ']
      simp only [hderiv_exp_sub, Nat.choose_zero_right, Nat.sub_zero, ite_true]
      have hflip : ∑ k ∈ Finset.range m,
          (m.choose (k + 1) : ℂ) *
            (if k + 1 = 0 then (0 : ℂ) else 1) * iteratedDeriv (m - (k + 1)) g 0 =
          ∑ r ∈ Finset.range m, (m.choose r : ℂ) * iteratedDeriv r g 0 := by
        refine Finset.sum_bij (fun k _ => m - 1 - k)
          (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ h => by
            have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
          (fun r hr => ⟨m - 1 - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
            by have := Finset.mem_range.mp hr; omega⟩)
          (fun k hk => ?_)
        have hkm : k < m := Finset.mem_range.mp hk
        have hsub : m - (k + 1) = m - 1 - k := by omega
        have hch : m.choose (k + 1) = m.choose (m - 1 - k) := by
          rw [← Nat.choose_symm (by omega : k + 1 ≤ m), hsub]
        simp [hsub, hch]
      simpa [mul_assoc] using hflip
    have hRHS : iteratedDeriv m
        (fun t : ℝ => ∑ a ∈ Finset.range n, ζ ^ a * Complex.exp (((a : ℂ) / n) * (t : ℂ))) 0 =
        ∑ a ∈ Finset.range n, ζ ^ a * ((a : ℂ) / n) ^ m := by
      rw [iteratedDeriv_fun_sum
        (f := fun (a : ℕ) (t : ℝ) => ζ ^ a * Complex.exp (((a : ℂ) / n) * (t : ℂ)))
        (fun a _ => (contDiffAt_const.mul (hcexp_cd ((a : ℂ) / n))).of_le le_top)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [iteratedDeriv_const_mul _ ((hcexp_cd ((a : ℂ) / n)).of_le le_top), hderiv_exp]
    rw [← hLHS, h1, hRHS]
  -- Identical triangular recurrence for `B r = (∑ a, ζ^a * B_{r+1}(a/n)) / (r + 1)`:
  let B (r : ℕ) : ℂ :=
    (∑ a ∈ Finset.range n,
      ζ ^ a * (((Polynomial.bernoulli (r + 1)).eval ((a : ℚ) / n) : ℚ) : ℂ)) / ((r + 1 : ℕ) : ℂ)
  have hsum_ζ : ∑ a ∈ Finset.range n, ζ ^ a = 0 := by
    have h := geom_sum_mul ζ n
    rw [hζn, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hζ1)
  have hrec_B : ∀ m : ℕ, 1 ≤ m →
      ∑ r ∈ Finset.range m, (m.choose r : ℂ) * B r =
        ∑ a ∈ Finset.range n, ζ ^ a * ((a : ℂ) / n) ^ m := by
    intro m hm
    -- From `Polynomial.sum_bernoulli (m + 1)`:
    -- `∑ i ∈ range (m + 1), (m + 1).choose i * B_i(x) = (m + 1) * x ^ m`.
    have hbern (a : ℕ) : ∑ i ∈ Finset.range (m + 1),
        (((m + 1).choose i : ℕ) : ℂ) *
          (((Polynomial.bernoulli i).eval ((a : ℚ) / n) : ℚ) : ℂ) =
        ((m + 1 : ℕ) : ℂ) * ((a : ℂ) / n) ^ m := by
      have hQ := congrArg (Polynomial.eval ((a : ℚ) / n)) (Polynomial.sum_bernoulli m)
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul,
        Polynomial.eval_monomial] at hQ
      have hC := congrArg (Rat.cast : ℚ → ℂ) hQ
      simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_div,
        Rat.cast_add, Rat.cast_one] at hC
      simpa only [Nat.cast_add, Nat.cast_one] using hC
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    apply mul_left_cancel₀ hm1
    calc ((m + 1 : ℕ) : ℂ) * ∑ r ∈ Finset.range m, (m.choose r : ℂ) * B r
        = ∑ r ∈ Finset.range m, (((m + 1).choose (r + 1) : ℕ) : ℂ) *
            ∑ a ∈ Finset.range n,
              ζ ^ a * (((Polynomial.bernoulli (r + 1)).eval ((a : ℚ) / n) : ℚ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [B]
          have hch := Nat.add_one_mul_choose_eq m r
          have hchC : ((m + 1 : ℕ) : ℂ) * (m.choose r : ℂ) =
              (((m + 1).choose (r + 1) : ℕ) : ℂ) * ((r + 1 : ℕ) : ℂ) := by
            exact_mod_cast hch
          have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
          let S : ℂ := ∑ a ∈ Finset.range n,
            ζ ^ a * (((Polynomial.bernoulli (r + 1)).eval ((a : ℚ) / n) : ℚ) : ℂ)
          calc ((m + 1 : ℕ) : ℂ) * ((m.choose r : ℂ) * (S / ((r + 1 : ℕ) : ℂ)))
              = (((m + 1 : ℕ) : ℂ) * (m.choose r : ℂ)) / ((r + 1 : ℕ) : ℂ) * S := by ring
            _ = (((m + 1).choose (r + 1) : ℕ) : ℂ) * S := by
                rw [hchC, mul_div_cancel_right₀ _ hr1]
      _ = ∑ i ∈ Finset.range (m + 1), (((m + 1).choose i : ℕ) : ℂ) *
            ∑ a ∈ Finset.range n,
              ζ ^ a * (((Polynomial.bernoulli i).eval ((a : ℚ) / n) : ℚ) : ℂ) := by
          rw [Finset.sum_range_succ']
          simp [hsum_ζ]
      _ = ∑ a ∈ Finset.range n, ζ ^ a *
            ∑ i ∈ Finset.range (m + 1), (((m + 1).choose i : ℕ) : ℂ) *
              (((Polynomial.bernoulli i).eval ((a : ℚ) / n) : ℚ) : ℂ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ((m + 1 : ℕ) : ℂ) * ∑ a ∈ Finset.range n, ζ ^ a * ((a : ℂ) / n) ^ m := by
          simp_rw [hbern]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
  -- Strong induction: `B r = iteratedDeriv r g 0` for all `r : ℕ`:
  have hBg : ∀ r : ℕ, B r = iteratedDeriv r g 0 := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      have h1 := hrec_B (r + 1) (Nat.succ_pos r)
      have h2 := hrec_g (r + 1) (Nat.succ_pos r)
      rw [Finset.sum_range_succ] at h1 h2
      have hpre : ∑ i ∈ Finset.range r, (((r + 1).choose i : ℕ) : ℂ) * B i =
          ∑ i ∈ Finset.range r, (((r + 1).choose i : ℕ) : ℂ) * iteratedDeriv i g 0 :=
        Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
      have hch : (((r + 1).choose r : ℕ) : ℂ) ≠ 0 := by
        rw [Nat.choose_succ_self_right]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      have heq : (((r + 1).choose r : ℕ) : ℂ) * B r =
          (((r + 1).choose r : ℕ) : ℂ) * iteratedDeriv r g 0 := by
        linear_combination h1 - h2 - hpre
      exact mul_left_cancel₀ hch heq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simpa [B] using hBg r

/-- Complex-analytic bridge relating `iteratedDeriv m (fun t : ℝ => (exp(2πik/n + t/n) - 1)⁻¹) 0`
to `iteratedDeriv m Real.cot (π k / n)`. -/
private lemma iteratedDeriv_inv_exp_sub_one_eq_cot {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k < n) (m : ℕ) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / n)
    iteratedDeriv m (fun t : ℝ => (ζ * Complex.exp ((t : ℂ) / n) - 1)⁻¹) 0 =
      (if m = 0 then (-1 / 2 : ℂ) else 0) +
        (-Complex.I / (2 * (n : ℂ))) ^ m * (-Complex.I / 2) *
          ((iteratedDeriv m Real.cot (Real.pi * k / n) : ℝ) : ℂ) := by
  intro ζ
  let G : ℂ → ℂ := fun z => (Complex.exp (2 * Complex.I * z) - 1)⁻¹
  let z₀ : ℝ := Real.pi * k / n
  have hsin_ne : Real.sin z₀ ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
    · positivity
    · have hklt : (k : ℝ) < n := by exact_mod_cast hkn
      have hn_pos : (0 : ℝ) < n := by positivity
      calc Real.pi * k / n = Real.pi * ((k : ℝ) / n) := by ring
        _ < Real.pi * 1 := mul_lt_mul_of_pos_left ((div_lt_one hn_pos).mpr hklt) Real.pi_pos
        _ = Real.pi := mul_one _
  -- On real `x` with `Real.sin x ≠ 0`, `G x = -1/2 - (I / 2) * Real.cot x`:
  have hG_real : ∀ x : ℝ, Real.sin x ≠ 0 →
      G (x : ℂ) = (-1 / 2 : ℂ) + (-Complex.I / 2) * ((Real.cot x : ℝ) : ℂ) := by
    intro x hx
    have hsinC : Complex.sin (x : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hx
    have hden : Complex.exp (2 * Complex.I * (x : ℂ)) - 1 =
        2 * Complex.I * Complex.exp (Complex.I * (x : ℂ)) * Complex.sin (x : ℂ) := by
      rw [Complex.sin]
      rw [show -(x : ℂ) * Complex.I = -(Complex.I * (x : ℂ)) by ring,
        show (x : ℂ) * Complex.I = Complex.I * (x : ℂ) by ring]
      have h1 : Complex.exp (2 * Complex.I * (x : ℂ)) =
          Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (-(Complex.I * (x : ℂ))) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have h4 : Complex.exp (Complex.I * (x : ℂ)) *
          ((Complex.exp (-(Complex.I * (x : ℂ))) - Complex.exp (Complex.I * (x : ℂ))) *
            Complex.I / 2) =
          Complex.I * (1 - Complex.exp (2 * Complex.I * (x : ℂ))) / 2 := by
        rw [h1]; linear_combination (Complex.I / 2) * h2
      have h5 : 2 * Complex.I * Complex.exp (Complex.I * (x : ℂ)) *
          ((Complex.exp (-(Complex.I * (x : ℂ))) - Complex.exp (Complex.I * (x : ℂ))) *
            Complex.I / 2) =
          Complex.I ^ 2 * (1 - Complex.exp (2 * Complex.I * (x : ℂ))) := by
        linear_combination (2 * Complex.I) * h4
      rw [h5, Complex.I_sq]; ring
    dsimp only [G]
    rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin]
    have hprod1 : (Complex.exp (2 * Complex.I * (x : ℂ)) - 1) *
        ((-1 / 2 : ℂ) + (-Complex.I / 2) * (Complex.cos (x : ℂ) / Complex.sin (x : ℂ))) = 1 := by
      rw [hden]
      have hcs : Complex.exp (Complex.I * (x : ℂ)) =
          Complex.cos (x : ℂ) + Complex.I * Complex.sin (x : ℂ) := by
        rw [mul_comm Complex.I, Complex.exp_mul_I]; ring
      have hpyth : Complex.cos (x : ℂ) ^ 2 + Complex.sin (x : ℂ) ^ 2 = 1 :=
        Complex.cos_sq_add_sin_sq _
      rw [hcs]
      have hsimp : 2 * Complex.I * (Complex.cos (x : ℂ) + Complex.I * Complex.sin (x : ℂ)) *
          Complex.sin (x : ℂ) *
          (-1 / 2 + -Complex.I / 2 * (Complex.cos (x : ℂ) / Complex.sin (x : ℂ))) =
          -(Complex.I ^ 2) * (Complex.cos (x : ℂ) ^ 2 + Complex.sin (x : ℂ) ^ 2) -
            Complex.I * (Complex.I ^ 2 + 1) * Complex.cos (x : ℂ) * Complex.sin (x : ℂ) := by
        field_simp [hsinC]; ring
      rw [hsimp, Complex.I_sq, hpyth]; ring
    exact inv_eq_of_mul_eq_one_right hprod1
  -- `G` is analytic at `(z₀ : ℂ)`:
  have hG_den_ne : Complex.exp (2 * Complex.I * (z₀ : ℂ)) - 1 ≠ 0 := by
    have h := hG_real z₀ hsin_ne
    intro h0
    rw [show G (z₀ : ℂ) = (Complex.exp (2 * Complex.I * (z₀ : ℂ)) - 1)⁻¹ from rfl,
      h0, inv_zero] at h
    have hre := congrArg Complex.re h
    simp only [Complex.zero_re, Complex.add_re, Complex.div_ofNat_re, Complex.neg_re,
      Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.ofReal_im] at hre
    norm_num at hre
  have hG_ana : AnalyticAt ℂ G (z₀ : ℂ) := by
    have h1 : AnalyticAt ℂ (fun z : ℂ => Complex.exp (2 * Complex.I * z) - 1) (z₀ : ℂ) := by
      fun_prop
    exact h1.inv hG_den_ne
  -- Chain rule for `iteratedDeriv m (fun t => G (z₀ + c * t)) 0 = c ^ m * iteratedDeriv m G z₀`:
  have hchain : ∀ (c : ℂ) (k : ℕ),
      iteratedDeriv k (fun t : ℝ => G ((z₀ : ℂ) + c * (t : ℂ))) 0 =
        c ^ k * iteratedDeriv k G (z₀ : ℂ) := by
    intro c k
    have hana_all : ∀ᶠ z in nhds (z₀ : ℂ), AnalyticAt ℂ G z :=
      hG_ana.eventually_analyticAt
    have hrec : ∀ k : ℕ, ∀ᶠ t in nhds (0 : ℝ),
        iteratedDeriv k (fun s : ℝ => G ((z₀ : ℂ) + c * (s : ℂ))) t =
          c ^ k * iteratedDeriv k G ((z₀ : ℂ) + c * (t : ℂ)) := by
      intro k
      induction k with
      | zero =>
        refine Filter.Eventually.of_forall fun t => by simp
      | succ k ih =>
        have hcont_aff : Continuous (fun s : ℝ => (z₀ : ℂ) + c * (s : ℂ)) := by fun_prop
        have hana_t : ∀ᶠ t : ℝ in nhds (0 : ℝ),
            AnalyticAt ℂ G ((z₀ : ℂ) + c * (t : ℂ)) := by
          have h0 : (z₀ : ℂ) + c * ((0 : ℝ) : ℂ) = (z₀ : ℂ) := by simp
          exact hcont_aff.continuousAt.tendsto (h0.symm ▸ hana_all)
        filter_upwards [ih.eventually_nhds, hana_t] with t ht_ev ht_ana
        rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq ht_ev]
        have hderiv_G : HasDerivAt (iteratedDeriv k G)
            (iteratedDeriv (k + 1) G ((z₀ : ℂ) + c * (t : ℂ)))
            ((z₀ : ℂ) + c * (t : ℂ)) := by
          rw [iteratedDeriv_succ]
          exact ((contDiffAt_iteratedDeriv_of_top ht_ana.contDiffAt k).differentiableAt
            (by simp)).hasDerivAt
        have hlin : HasDerivAt (fun s : ℝ => (z₀ : ℂ) + c * (s : ℂ)) c t := by
          have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
          simpa using (h1.const_mul c).const_add (z₀ : ℂ)
        have hcomp : HasDerivAt (fun s : ℝ => c ^ k * iteratedDeriv k G ((z₀ : ℂ) + c * (s : ℂ)))
            (c ^ k * (iteratedDeriv (k + 1) G ((z₀ : ℂ) + c * (t : ℂ)) * c)) t :=
          (hderiv_G.comp t hlin).const_mul (c ^ k)
        rw [hcomp.deriv]; ring
    have h0 := (hrec k).self_of_nhds
    simpa using h0
  -- Compare `c = -I / (2 * n)` and `c = 1`:
  have hfun_g : (fun t : ℝ => (ζ * Complex.exp ((t : ℂ) / n) - 1)⁻¹) =
      fun t : ℝ => G ((z₀ : ℂ) + (-Complex.I / (2 * (n : ℂ))) * (t : ℂ)) := by
    ext t
    dsimp only [G, ζ, z₀]
    congr 2
    rw [← Complex.exp_add]
    congr 1
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hn0]
    linear_combination (t : ℂ) * hI2
  have hreal_deriv : iteratedDeriv m G (z₀ : ℂ) =
      (if m = 0 then (-1 / 2 : ℂ) else 0) +
        (-Complex.I / 2) * ((iteratedDeriv m Real.cot z₀ : ℝ) : ℂ) := by
    have h1 := hchain 1 m
    simp only [one_pow, one_mul] at h1
    rw [← h1]
    have hev : (fun t : ℝ => G ((z₀ : ℂ) + (t : ℂ))) =ᶠ[nhds (0 : ℝ)]
        fun t : ℝ => (-1 / 2 : ℂ) + (-Complex.I / 2) * ((Real.cot (z₀ + t) : ℝ) : ℂ) := by
      have hcont : Continuous (fun t : ℝ => Real.sin (z₀ + t)) := by fun_prop
      have hne0 : Real.sin (z₀ + 0) ≠ 0 := by simpa using hsin_ne
      filter_upwards [hcont.continuousAt.eventually_ne hne0] with t ht
      have hcast : (z₀ : ℂ) + (t : ℂ) = ((z₀ + t : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]
      exact hG_real (z₀ + t) ht
    rw [hev.iteratedDeriv_eq m]
    have hcot_smooth : ContDiffAt ℝ ⊤ (fun t : ℝ => ((Real.cot (z₀ + t) : ℝ) : ℂ)) 0 := by
      have hsin_ne0 : Real.sin (z₀ + 0) ≠ 0 := by simpa using hsin_ne
      have hcot_eq : (fun t : ℝ => Real.cot (z₀ + t)) =
          fun t => Real.cos (z₀ + t) / Real.sin (z₀ + t) :=
        funext fun t => Real.cot_eq_cos_div_sin _
      have hR : ContDiffAt ℝ ⊤ (fun t : ℝ => Real.cot (z₀ + t)) 0 := by
        rw [hcot_eq]
        exact (ContDiffAt.div (by fun_prop) (by fun_prop) hsin_ne0)
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hR
    rw [iteratedDeriv_fun_add contDiffAt_const
      ((contDiffAt_const.mul hcot_smooth).of_le le_top)]
    have hconst : iteratedDeriv m (fun _ : ℝ => (-1 / 2 : ℂ)) 0 =
        if m = 0 then (-1 / 2 : ℂ) else 0 := by
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [iteratedDeriv_succ']
        have h0 : deriv (fun _ : ℝ => (-1 / 2 : ℂ)) = fun _ => (0 : ℂ) := by
          ext t; exact deriv_const t (-1 / 2 : ℂ)
        rw [h0]
        clear h0 h1 hev
        induction m with
        | zero => simp
        | succ m ih =>
          rw [iteratedDeriv_succ']
          have h0 : deriv (fun _ : ℝ => (0 : ℂ)) = fun _ => (0 : ℂ) := by
            ext t; exact deriv_const t (0 : ℂ)
          rwa [h0]
    rw [hconst, iteratedDeriv_const_mul _ (hcot_smooth.of_le le_top)]
    congr 2
    -- `iteratedDeriv m (fun t => (Real.cot (z₀ + t) : ℂ)) 0 = iteratedDeriv m Real.cot z₀`:
    have hcast_deriv : iteratedDeriv m (fun t : ℝ => ((Real.cot (z₀ + t) : ℝ) : ℂ)) 0 =
        ((iteratedDeriv m (fun t : ℝ => Real.cot (z₀ + t)) 0 : ℝ) : ℂ) := by
      have hind : ∀ k : ℕ, ∀ᶠ t in nhds (0 : ℝ),
          iteratedDeriv k (fun s : ℝ => ((Real.cot (z₀ + s) : ℝ) : ℂ)) t =
            ((iteratedDeriv k (fun s : ℝ => Real.cot (z₀ + s)) t : ℝ) : ℂ) := by
        intro k
        induction k with
        | zero => exact Filter.Eventually.of_forall fun t => by simp
        | succ k ih =>
          have hR_all : ∀ᶠ t in nhds (0 : ℝ),
              ContDiffAt ℝ ⊤ (fun s : ℝ => Real.cot (z₀ + s)) t := by
            have hcot_eq : (fun s : ℝ => Real.cot (z₀ + s)) =
                fun s => Real.cos (z₀ + s) / Real.sin (z₀ + s) :=
              funext fun s => Real.cot_eq_cos_div_sin _
            have hcont : Continuous (fun s : ℝ => Real.sin (z₀ + s)) := by fun_prop
            filter_upwards [hcont.continuousAt.eventually_ne (by simpa using hsin_ne)] with t ht
            rw [hcot_eq]
            exact ContDiffAt.div (by fun_prop) (by fun_prop) ht
          filter_upwards [ih.eventually_nhds, hR_all] with t ht_ev ht_smooth
          rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq ht_ev, iteratedDeriv_succ]
          have hd : HasDerivAt (iteratedDeriv k (fun s : ℝ => Real.cot (z₀ + s)))
              (deriv (iteratedDeriv k (fun s : ℝ => Real.cot (z₀ + s))) t) t :=
            ((contDiffAt_iteratedDeriv_of_top ht_smooth k).differentiableAt (by simp)).hasDerivAt
          exact (HasDerivAt.ofReal_comp hd).deriv
      exact (hind m).self_of_nhds
    have htrans : ∀ (k : ℕ) (x : ℝ),
        iteratedDeriv k (fun t : ℝ => Real.cot (z₀ + t)) x = iteratedDeriv k Real.cot (z₀ + x) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
        exact deriv_comp_const_add (iteratedDeriv k Real.cot) z₀ x
    rw [hcast_deriv, htrans m 0, add_zero]
  rw [hfun_g, hchain (-Complex.I / (2 * (n : ℂ))) m, hreal_deriv]
  cases m with
  | zero => simp [z₀]
  | succ m => simp [z₀, mul_assoc]

/-- Combined finite identity for `I^j * iteratedDeriv (j - 1) Real.cot (π k / n)`. -/
private lemma I_pow_mul_iteratedDeriv_cot_eq_bernoulli_sum {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k < n) {j : ℕ} (hj : 1 ≤ j) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / n)
    Complex.I ^ j * ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ) =
      (if j = 1 then (1 : ℂ) else 0) +
        (-1 : ℂ) ^ j * (2 * (n : ℂ)) ^ j / ((j : ℂ) * (n : ℂ)) *
          ∑ a ∈ Finset.Icc 1 n,
            ζ ^ a * (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ) := by
  intro ζ
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζn : ζ ^ n = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have h : (n : ℂ) * (2 * Real.pi * Complex.I * k / n) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hn0]
    rw [h]
    exact Complex.exp_nat_mul_two_pi_mul_I k
  have hζ1 : ζ ≠ 1 := by
    dsimp only [ζ]
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hkn_eq : (k : ℂ) / (n : ℂ) = (m : ℂ) := by
      have : ((k : ℂ) / (n : ℂ)) * (2 * Real.pi * Complex.I) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination hm
      exact mul_right_cancel₀ h2piI this
    have hkm : (k : ℂ) = (m : ℂ) * (n : ℂ) := (div_eq_iff hn0).mp hkn_eq
    have hre := congrArg Complex.re hkm
    simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.natCast_im, mul_zero, sub_zero] at hre
    have hm_int : (k : ℤ) = m * (n : ℤ) := by exact_mod_cast hre
    have h1 : (0 : ℤ) < m * (n : ℤ) := by omega
    have h2 : (1 : ℤ) ≤ m := by nlinarith
    nlinarith
  have h1 := sum_exp_mul_bernoulli_eq_iteratedDeriv hn hζ1 hζn j hj
  have h2 := iteratedDeriv_inv_exp_sub_one_eq_cot hn hk1 hkn (j - 1)
  rw [h2] at h1
  -- Shift `∑ a ∈ range n` to `∑ a ∈ Icc 1 n`:
  have hshift : ∑ a ∈ Finset.range n,
        ζ ^ a * (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ) =
      (∑ a ∈ Finset.Icc 1 n,
        ζ ^ a * (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ)) -
      (if j = 1 then (1 : ℂ) else 0) := by
    have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hrange, hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega)]
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [pow_zero, one_mul, hζn, one_mul, Nat.cast_zero, zero_div, div_self hnQ,
      Polynomial.bernoulli_eval_zero, Polynomial.bernoulli_eval_one]
    by_cases hj1 : j = 1
    · subst hj1
      simp [bernoulli_one, bernoulli'_one]
      ring
    · simp only [hj1, ↓reduceIte, sub_zero, bernoulli_eq_bernoulli'_of_ne_one hj1]
  rw [hshift] at h1
  -- Multiply by `(-1)^j * (2 * n)^j / n` and simplify!
  have hpow_fac : (-Complex.I / (2 * (n : ℂ))) ^ (j - 1) * (-Complex.I / 2) =
      (-1 : ℂ) ^ j * Complex.I ^ j / (2 ^ j * (n : ℂ) ^ (j - 1)) := by
    have hstep : (-Complex.I / (2 * (n : ℂ))) ^ (j - 1) * (-Complex.I / 2) =
        (-1 : ℂ) ^ ((j - 1) + 1) * Complex.I ^ ((j - 1) + 1) /
          (2 ^ ((j - 1) + 1) * (n : ℂ) ^ (j - 1)) := by
      rw [div_pow, neg_eq_neg_one_mul, mul_pow, mul_pow, pow_succ, pow_succ, pow_succ]
      field_simp [hn0]
    rwa [show (j - 1) + 1 = j by omega] at hstep
  rw [hpow_fac] at h1
  by_cases hj1 : j = 1
  · subst hj1
    simp only [Nat.sub_self, ↓reduceIte, Nat.cast_one, div_one, pow_one, pow_zero, mul_one] at h1 ⊢
    have h2n : (-1 : ℂ) * (2 * (n : ℂ)) / (1 * (n : ℂ)) = -2 := by
      rw [one_mul, show (-1 : ℂ) * (2 * (n : ℂ)) = (-2 : ℂ) * (n : ℂ) by ring]
      exact mul_div_cancel_right₀ (-2 : ℂ) hn0
    rw [h2n]
    linear_combination 2 * h1
  · have hjm0 : j - 1 ≠ 0 := by omega
    simp only [hj1, hjm0, ↓reduceIte, sub_zero, zero_add] at h1 ⊢
    have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnpow : (n : ℂ) ^ (j - 1) ≠ 0 := pow_ne_zero _ hn0
    have h2pow : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
    have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have hnj : (n : ℂ) ^ j = (n : ℂ) ^ (j - 1) * (n : ℂ) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    calc Complex.I ^ j * ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ)
        = ((-1 : ℂ) ^ j * (2 ^ j * (n : ℂ) ^ (j - 1))) *
            ((-1 : ℂ) ^ j * Complex.I ^ j / (2 ^ j * (n : ℂ) ^ (j - 1)) *
              ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ)) := by
          have hden0 : (2 : ℂ) ^ j * (n : ℂ) ^ (j - 1) ≠ 0 := mul_ne_zero h2pow hnpow
          calc Complex.I ^ j * ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ)
              = 1 * 1 * (Complex.I ^ j *
                  ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ)) := by ring
            _ = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) *
                  ((2 ^ j * (n : ℂ) ^ (j - 1)) / (2 ^ j * (n : ℂ) ^ (j - 1))) *
                  (Complex.I ^ j *
                    ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ)) := by
                rw [hsign, div_self hden0]
            _ = _ := by ring
      _ = ((-1 : ℂ) ^ j * (2 ^ j * (n : ℂ) ^ (j - 1))) *
            ((∑ a ∈ Finset.Icc 1 n,
              ζ ^ a * (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ)) / (j : ℂ)) := by
          rw [← h1]
      _ = (-1 : ℂ) ^ j * (2 * (n : ℂ)) ^ j / ((j : ℂ) * (n : ℂ)) *
            ∑ a ∈ Finset.Icc 1 n,
              ζ ^ a * (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ) := by
          rw [mul_pow, hnj]; field_simp [hn0, hj0]

/-! ### Section 3: Dirichlet character, Gauss sum, and Möbius reduction -/

/-- For a complex Dirichlet character `χ`, conjugation equals inversion. -/
private lemma star_dirichletCharacter_eq_inv {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)
    (x : ZMod n) :
    starRingEnd ℂ (χ x) = χ⁻¹ x := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hpow : χ (u : ZMod n) ^ Fintype.card (ZMod n)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ (u : ZMod n)‖ = 1 := by
      have h1 : ‖χ (u : ZMod n)‖ ^ Fintype.card (ZMod n)ˣ = 1 := by
        rw [← norm_pow, hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp h1
    have hmul : χ (u : ZMod n) * starRingEnd ℂ (χ (u : ZMod n)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
    have hinv : χ⁻¹ (u : ZMod n) = (χ (u : ZMod n))⁻¹ := by
      rw [MulChar.inv_apply_eq_inv']
    rw [hinv]
    exact eq_inv_of_mul_eq_one_right hmul
  · rw [MulChar.map_nonunit χ hx, map_zero, MulChar.map_nonunit χ⁻¹ hx]

/-- `χ⁻¹` is primitive whenever `χ` is primitive. -/
private lemma isPrimitive_inv_of_isPrimitive {f : ℕ} [NeZero f] {χ : DirichletCharacter ℂ f}
    (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def] at hχ ⊢
  refine le_antisymm (Nat.le_of_dvd (NeZero.pos f) χ⁻¹.conductor_dvd_level) ?_
  have hfac : χ.FactorsThrough χ⁻¹.conductor := by
    have h1 := χ⁻¹.factorsThrough_conductor
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap χ⁻¹.conductor_dvd_level] at h1 ⊢
    intro u hu
    have h2 := h1 hu
    rw [MonoidHom.mem_ker] at h2 ⊢
    have h2' := congrArg Units.val h2
    simp only [MulChar.coe_toUnitHom, Units.val_one, MulChar.inv_apply_eq_inv',
      inv_eq_one] at h2'
    exact Units.ext (by simpa [MulChar.coe_toUnitHom] using h2')
  have hle : χ.conductor ≤ χ⁻¹.conductor := Nat.sInf_le hfac
  omega

/-- Gauss sum separability for the conjugate of the primitive character `χ.primitiveCharacter`. -/
private lemma gaussSum_conj_primitiveCharacter {n : ℕ} (hn : 2 ≤ n) (χ : DirichletCharacter ℂ n)
    (b : ℕ) :
    let f := χ.conductor
    ∑ r ∈ Finset.Icc 1 f, starRingEnd ℂ (χ.primitiveCharacter r) *
        Complex.exp (2 * Real.pi * Complex.I * b * r / f) =
      χ.primitiveCharacter b *
        ∑ r ∈ Finset.Icc 1 f, starRingEnd ℂ (χ.primitiveCharacter r) *
          Complex.exp (2 * Real.pi * Complex.I * r / f) := by
  intro f
  have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (by omega)
  have : NeZero f := ⟨hf_pos.ne'⟩
  -- Rewrite sums over `Icc 1 f` as sums over `ZMod f` using periodicity mod `f`:
  have hsum_zmod : ∀ (c : ℕ),
      ∑ r ∈ Finset.Icc 1 f, starRingEnd ℂ (χ.primitiveCharacter r) *
          Complex.exp (2 * Real.pi * Complex.I * c * r / f) =
        gaussSum (χ.primitiveCharacter)⁻¹ (ZMod.stdAddChar.mulShift (c : ZMod f)) := by
    intro c
    have heq_Icc : ∑ r ∈ Finset.Icc 1 f, starRingEnd ℂ (χ.primitiveCharacter r) *
          Complex.exp (2 * Real.pi * Complex.I * c * r / f) =
        ∑ r ∈ Finset.range f, starRingEnd ℂ (χ.primitiveCharacter r) *
          Complex.exp (2 * Real.pi * Complex.I * c * r / f) := by
      have h1 : Finset.Icc 1 f = insert f (Finset.Icc 1 (f - 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.range f = insert 0 (Finset.Icc 1 (f - 1)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h1, h2, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      congr 1
      have hchar : (f : ZMod f) = 0 := ZMod.natCast_self f
      have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
      have hexp : Complex.exp (2 * Real.pi * Complex.I * c * f / f) = 1 := by
        have h : 2 * (Real.pi : ℂ) * Complex.I * c * f / f =
            (c : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hf0]
        rw [h]; exact Complex.exp_nat_mul_two_pi_mul_I c
      rw [hchar, hexp]
      simp
    rw [heq_Icc, gaussSum]
    refine Finset.sum_bij (fun r _ => (r : ZMod f))
      (fun _ _ => Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ h => by
        have h1 : r₁ < f := Finset.mem_range.mp hr₁
        have h2 : r₂ < f := Finset.mem_range.mp hr₂
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this)
      (fun x _ => ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩)
      (fun r _ => ?_)
    rw [star_dirichletCharacter_eq_inv, AddChar.mulShift_apply, ZMod.stdAddChar_apply]
    congr 1
    rw [← Nat.cast_mul]
    have hmod : ((c * r : ℕ) : ZMod f).val ≡ c * r [MOD f] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    have hdiff : ∃ q : ℤ, ((c * r : ℕ) : ℂ) = ((((c * r : ℕ) : ZMod f).val : ℕ) : ℂ) + q * f := by
      refine ⟨((c * r : ℕ) / f : ℕ), ?_⟩
      have hdiv := Nat.div_add_mod (c * r) f
      have hval : ((c * r : ℕ) : ZMod f).val = (c * r) % f := @ZMod.val_natCast f (c * r)
      rw [hval]
      have hnat : c * r = (c * r) % f + (c * r) / f * f := by linarith
      have hC : ((c * r : ℕ) : ℂ) = (((c * r) % f + (c * r) / f * f : ℕ) : ℂ) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_add, Nat.cast_mul, Int.cast_natCast] using hC
    obtain ⟨q, hq⟩ := hdiff
    have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
    have hexp_eq : 2 * (Real.pi : ℂ) * Complex.I * c * r / f =
        2 * Real.pi * Complex.I * (((c * r : ℕ) : ZMod f).val : ℂ) / f +
          q * (2 * Real.pi * Complex.I) := by
      have hcr : (c : ℂ) * (r : ℂ) = ((c * r : ℕ) : ℂ) := by push_cast; rfl
      calc 2 * (Real.pi : ℂ) * Complex.I * c * r / f
          = 2 * Real.pi * Complex.I * ((c * r : ℕ) : ℂ) / f := by rw [← hcr]; ring
        _ = 2 * Real.pi * Complex.I * ((((c * r : ℕ) : ZMod f).val : ℂ) + q * f) / f := by
            rw [hq]
        _ = 2 * Real.pi * Complex.I * (((c * r : ℕ) : ZMod f).val : ℂ) / f +
              q * (2 * Real.pi * Complex.I) := by field_simp [hf0]
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    congr 1
    simp only [f, ZMod.cast_eq_val]
    push_cast
    ring
  rw [hsum_zmod b]
  have h1 := hsum_zmod 1
  simp only [Nat.cast_one, mul_one, AddChar.mulShift_one] at h1
  rw [h1]
  have hprim : (χ.primitiveCharacter)⁻¹.IsPrimitive :=
    isPrimitive_inv_of_isPrimitive χ.primitiveCharacter_isPrimitive
  have hsep := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hprim (b : ZMod f)
  simpa using hsep

/-- Euler product identity `∑ d ∈ n.divisors, μ(d) * f(d) = ∏ p ∈ n.primeFactors, (1 - f(p))`
for any completely multiplicative function `f : ℕ → ℂ`. -/
private lemma sum_divisors_moebius_mul_eq_prod {n : ℕ} (hn : n ≠ 0) {f : ℕ → ℂ}
    (hf1 : f 1 = 1) (hfmul : ∀ a b : ℕ, f (a * b) = f a * f b) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) * f d =
      ∏ p ∈ n.primeFactors, (1 - f p) := by
  -- Expand `∏ p ∈ n.primeFactors, (1 - f p)` over `n.primeFactors.powerset`:
  have hexpand : ∏ p ∈ n.primeFactors, (1 - f p) =
      ∑ S ∈ n.primeFactors.powerset, (-1 : ℂ) ^ S.card * ∏ p ∈ S, f p := by
    have h := Finset.prod_add (fun p => -f p) (fun _ => (1 : ℂ)) n.primeFactors
    have hcomm : ∏ p ∈ n.primeFactors, (1 - f p) = ∏ p ∈ n.primeFactors, (-f p + 1) :=
      Finset.prod_congr rfl fun p _ => by ring
    rw [hcomm, h]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.prod_const_one, mul_one, Finset.prod_neg]
  rw [hexpand]
  -- Drop non-squarefree divisors from the LHS (where `moebius d = 0`):
  have hdrop : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) * f d =
      ∑ d ∈ n.divisors.filter Squarefree, (ArithmeticFunction.moebius d : ℂ) * f d := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnot => ?_
    have hnsq : ¬Squarefree d := fun h => hnot (Finset.mem_filter.mpr ⟨hd, h⟩)
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
  rw [hdrop]
  have hdvd_prod : ∀ {q : ℕ} {S : Finset ℕ}, Nat.Prime q → q ∣ ∏ p ∈ S, p → ∃ p ∈ S, q ∣ p := by
    intro q S hq
    induction S using Finset.cons_induction with
    | empty => intro h; exact absurd (Nat.le_of_dvd one_pos h) (not_le.mpr hq.one_lt)
    | cons p s hps ih =>
      rw [Finset.prod_cons]
      intro h
      rcases hq.dvd_mul.mp h with hp | hs
      · exact ⟨p, Finset.mem_cons_self p s, hp⟩
      · obtain ⟨r, hr, hqr⟩ := ih hs
        exact ⟨r, Finset.mem_cons_of_mem hr, hqr⟩
  have hprod_f_all : ∀ S : Finset ℕ, f (∏ p ∈ S, p) = ∏ p ∈ S, f p := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simp [hf1]
    | cons p s hps ih =>
      rw [Finset.prod_cons, Finset.prod_cons, hfmul, ih]
  have hsq_of_prime : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → Squarefree (∏ p ∈ S, p) := by
    intro S hprime
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hq2
    have hq_mem : q ∈ S := by
      have hdvd : q ∣ ∏ p ∈ S, p := dvd_trans (dvd_mul_left q q) hq2
      obtain ⟨p, hpS, hqp⟩ := hdvd_prod hq hdvd
      have hpeq : q = p := (Nat.prime_dvd_prime_iff_eq hq (hprime p hpS)).mp hqp
      exact hpeq ▸ hpS
    rw [← Finset.mul_prod_erase S (fun p => p) hq_mem] at hq2
    have hq_erase : q ∣ ∏ p ∈ S.erase q, p := (mul_dvd_mul_iff_left hq.ne_zero).mp hq2
    obtain ⟨p, hpS, hqp⟩ := hdvd_prod hq hq_erase
    have hpeq : q = p := (Nat.prime_dvd_prime_iff_eq hq
      (hprime p (Finset.mem_of_mem_erase hpS))).mp hqp
    exact (Finset.mem_erase.mp hpS).1 hpeq.symm
  -- Bijection `S ↦ ∏ p ∈ S, p` from `n.primeFactors.powerset` to squarefree divisors:
  symm
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
  · intro S hS
    have hS_sub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hprime : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hS_sub hp)
    have hsq : Squarefree (∏ p ∈ S, p) := hsq_of_prime S hprime
    have hdvd : (∏ p ∈ S, p) ∣ n := by
      clear hS hsq
      induction S using Finset.cons_induction with
      | empty => simp
      | cons p s hps ih =>
        rw [Finset.prod_cons]
        have hp_mem : p ∈ n.primeFactors := hS_sub (Finset.mem_cons_self p s)
        have hs_sub : s ⊆ n.primeFactors := fun q hq => hS_sub (Finset.mem_cons_of_mem hq)
        have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp_mem)
            (Nat.prime_of_mem_primeFactors (hs_sub hq))).mpr fun h => hps (h ▸ hq)
        exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
          (ih hs_sub fun q hq => Nat.prime_of_mem_primeFactors (hs_sub hq))
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩, hsq⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hS₁_sub := Finset.mem_powerset.mp hS₁
    have hS₂_sub := Finset.mem_powerset.mp hS₂
    ext p
    constructor
    · intro hp
      have hp_prime := Nat.prime_of_mem_primeFactors (hS₁_sub hp)
      have hdvd : p ∣ ∏ q ∈ S₂, q := heq ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hqS₂, hpq⟩ := hdvd_prod hp_prime hdvd
      have hq_prime := Nat.prime_of_mem_primeFactors (hS₂_sub hqS₂)
      rwa [(Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq]
    · intro hp
      have hp_prime := Nat.prime_of_mem_primeFactors (hS₂_sub hp)
      have hdvd : p ∣ ∏ q ∈ S₁, q := heq.symm ▸ Finset.dvd_prod_of_mem _ hp
      obtain ⟨q, hqS₁, hpq⟩ := hdvd_prod hp_prime hdvd
      have hq_prime := Nat.prime_of_mem_primeFactors (hS₁_sub hqS₁)
      rwa [(Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq]
  · intro d hd
    obtain ⟨hd_div, hd_sq⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd_div
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd_dvd hn), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hd_sq
  · intro S hS
    have hS_sub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    have hprime : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hS_sub hp)
    have hmoeb : (ArithmeticFunction.moebius (∏ p ∈ S, p) : ℂ) = (-1 : ℂ) ^ S.card := by
      have hsq : Squarefree (∏ p ∈ S, p) := hsq_of_prime S hprime
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq,
        ArithmeticFunction.cardFactors_apply]
      have hpf : (∏ p ∈ S, p).primeFactors = S := by
        ext q
        rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hq, hdvd, _⟩
          obtain ⟨p, hpS, hqp⟩ := hdvd_prod hq hdvd
          exact ((Nat.prime_dvd_prime_iff_eq hq (hprime p hpS)).mp hqp) ▸ hpS
        · intro hq
          refine ⟨hprime q hq, Finset.dvd_prod_of_mem _ hq, ?_⟩
          exact Finset.prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero
      have hnd : (∏ p ∈ S, p).primeFactorsList.Nodup :=
        (Nat.squarefree_iff_nodup_primeFactorsList
          (Finset.prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero)).mp hsq
      have hcard : (∏ p ∈ S, p).primeFactorsList.length = S.card := by
        rw [← List.toFinset_card_of_nodup hnd]
        exact congrArg Finset.card hpf
      rw [hcard]; push_cast; rfl
    rw [hmoeb, hprod_f_all S]

/-- Core double-sum reduction: summing `conj(χ k) * exp(2πi a k / n) * B_j(a / n)` over
`(k, n) = 1` and `1 ≤ a ≤ n` factors into the Gauss sum `τ(conj χ_f)`, the Euler factor,
and the generalized Bernoulli number `B_{j, χ_f}`. -/
private lemma sum_conj_dirichletCharacter_mul_bernoulli {n : ℕ} (hn : 2 ≤ n)
    (χ : DirichletCharacter ℂ n) {j : ℕ} (_hj : 1 ≤ j) :
    let f := χ.conductor
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
      starRingEnd ℂ (χ k) *
        ∑ a ∈ Finset.Icc 1 n,
          Complex.exp (2 * Real.pi * Complex.I * k / n) ^ a *
            (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ) =
      (∑ k ∈ Finset.Icc 1 f, starRingEnd ℂ (χ.primitiveCharacter k) *
          Complex.exp (2 * Real.pi * Complex.I * k / f)) *
        ((n : ℂ) / (f : ℂ) *
          (∏ p ∈ n.primeFactors, (1 - starRingEnd ℂ (χ.primitiveCharacter p) / (p : ℂ) ^ j)) *
          ∑ c ∈ Finset.Icc 1 f,
            (((Polynomial.bernoulli j).eval ((c : ℚ) / f) : ℚ) : ℂ) *
              χ.primitiveCharacter c) := by
  intro f
  have hn_pos : 0 < n := by omega
  have hf_dvd : f ∣ n := χ.conductor_dvd_level
  have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos hf_dvd hn_pos
  have : NeZero f := ⟨hf_pos.ne'⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
  -- Step A: Swap sums and use Möbius inversion on `Nat.Coprime k n`:
  -- For any `a ∈ Icc 1 n`, rewrite `∑_{k ∈ Icc 1 n, (k, n) = 1} conj(χ k) * exp(2πi a k / n)`:
  have hinner : ∀ a : ℕ,
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
          starRingEnd ℂ (χ k) * Complex.exp (2 * Real.pi * Complex.I * k / n) ^ a =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) *
          starRingEnd ℂ (χ.primitiveCharacter d) *
          ∑ r ∈ Finset.Icc 1 (n / d),
            starRingEnd ℂ (χ.primitiveCharacter r) *
              Complex.exp (2 * Real.pi * Complex.I * a * r / (n / d : ℕ)) := by
    intro a
    -- For `(k, n) = 1`, `χ k = χ.primitiveCharacter k`:
    have hcop_eq : ∀ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
        starRingEnd ℂ (χ k) * Complex.exp (2 * Real.pi * Complex.I * k / n) ^ a =
        starRingEnd ℂ (χ.primitiveCharacter k) *
          Complex.exp (2 * Real.pi * Complex.I * a * k / n) := by
      intro k hk
      have hcop : Nat.Coprime k n := (Finset.mem_filter.mp hk).2
      have hprim : χ.primitiveCharacter (k : ℤ) = χ (k : ℤ) :=
        χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hcop)
      rw [← Complex.exp_nat_mul]
      have h1 : χ.primitiveCharacter (k : ZMod f) = χ (k : ZMod n) := by
        simpa using hprim
      rw [h1]
      congr 2; ring
    rw [Finset.sum_congr rfl hcop_eq]
    -- Insert `∑ d ∣ Nat.gcd k n, μ(d)` indicator:
    have hind : ∀ k : ℕ,
        (if Nat.Coprime k n then (1 : ℂ) else 0) =
          ∑ d ∈ (Nat.gcd k n).divisors, (ArithmeticFunction.moebius d : ℂ) := by
      intro k
      have h := congrArg (fun g : ArithmeticFunction ℤ => g (Nat.gcd k n))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
      have hsum_anti : ∑ x ∈ (Nat.gcd k n).divisorsAntidiagonal,
            ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
          ∑ d ∈ (Nat.gcd k n).divisors, ArithmeticFunction.moebius d := by
        rw [Nat.sum_divisorsAntidiagonal (fun d e =>
          ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hpos : 0 < Nat.gcd k n / d :=
          Nat.div_pos (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right k hn_pos)
            (Nat.mem_divisors.mp hd).1)
            (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.gcd_pos_of_pos_right k hn_pos))
        simp [ArithmeticFunction.zeta_apply, hpos.ne']
      rw [hsum_anti] at h
      have hC := congrArg (Int.cast : ℤ → ℂ) h
      simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] at hC
      change (if Nat.gcd k n = 1 then (1 : ℂ) else 0) = _
      exact hC.symm
    have hsum1 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
          starRingEnd ℂ (χ.primitiveCharacter k) *
            Complex.exp (2 * Real.pi * Complex.I * a * k / n) =
        ∑ k ∈ Finset.Icc 1 n,
          (∑ d ∈ n.divisors.filter (· ∣ k), (ArithmeticFunction.moebius d : ℂ)) *
          (starRingEnd ℂ (χ.primitiveCharacter k) *
            Complex.exp (2 * Real.pi * Complex.I * a * k / n)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfilt : n.divisors.filter (· ∣ k) = (Nat.gcd k n).divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hdn, hn'⟩, hdk⟩
          exact ⟨⟨hdk, hdn⟩, (Nat.gcd_pos_of_pos_right k hn_pos).ne'⟩
        · rintro ⟨⟨hdk, hdn⟩, _⟩
          exact ⟨⟨hdn, hn_pos.ne'⟩, hdk⟩
      rw [hfilt, ← hind k]
      split_ifs <;> ring
    rw [hsum1]
    simp_rw [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn_pos
    rw [← Finset.sum_filter, Finset.mul_sum]
    -- Bijection `r ∈ Icc 1 (n / d) ↦ d * r ∈ (Icc 1 n).filter (d ∣ ·)`:
    symm
    refine Finset.sum_bij (fun r _ => d * r) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d r⟩
      calc d * r ≤ d * (n / d) := Nat.mul_le_mul_left d hr2
        _ = n := Nat.mul_div_cancel' hdn
    · intro r₁ _ r₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hd_pos h
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkn⟩, ⟨r, rfl⟩⟩ := hk
      have hr1 : 1 ≤ r := by
        by_contra h0; push Not at h0
        have : r = 0 := by omega
        subst this; simp at hk1
      have hr2 : r ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hkn)
      exact ⟨r, Finset.mem_Icc.mpr ⟨hr1, hr2⟩, rfl⟩
    · intro r _
      have hchar : χ.primitiveCharacter ((d * r : ℕ) : ZMod f) =
          χ.primitiveCharacter (d : ZMod f) * χ.primitiveCharacter (r : ZMod f) := by
        rw [Nat.cast_mul, map_mul]
      rw [hchar, map_mul]
      have hnd : (n : ℂ) = (d : ℂ) * ((n / d : ℕ) : ℂ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdn).symm
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hq0 : ((n / d : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hn_pos hdn) hd_pos).ne'
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * a * r / ((n / d : ℕ) : ℂ) =
          2 * Real.pi * Complex.I * a * (d * r : ℕ) / n := by
        rw [hnd, Nat.cast_mul]; field_simp [hd0, hq0]
      rw [hexp]; ring
  -- Step B: Swap the outer `k` and `a` sums, substitute `hinner`, and swap `a` and `d`:
  have hswap1 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
        starRingEnd ℂ (χ k) *
          ∑ a ∈ Finset.Icc 1 n,
            Complex.exp (2 * Real.pi * Complex.I * k / n) ^ a *
              (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) *
        starRingEnd ℂ (χ.primitiveCharacter d) *
        ∑ a ∈ Finset.Icc 1 n,
          (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ) *
          ∑ r ∈ Finset.Icc 1 (n / d),
            starRingEnd ℂ (χ.primitiveCharacter r) *
              Complex.exp (2 * Real.pi * Complex.I * a * r / (n / d : ℕ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hfactor : ∀ a ∈ Finset.Icc 1 n,
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
            starRingEnd ℂ (χ k) *
              (Complex.exp (2 * Real.pi * Complex.I * k / n) ^ a *
                (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ)) =
          (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ) *
            ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
              starRingEnd ℂ (χ k) * Complex.exp (2 * Real.pi * Complex.I * k / n) ^ a := by
      intro a _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl hfactor]
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by ring
  rw [hswap1]
  -- Step C: For each `d ∈ n.divisors`, evaluate the `a`-sum!
  -- If `¬ Nat.Coprime d f`, then `χ.primitiveCharacter d = 0`!
  -- If `Nat.Coprime d f`, then `f * d ∣ n`; let `q = n / (f * d)`, so `n / d = f * q`.
  -- The `r`-sum vanishes unless `q ∣ a`, in which case `a = q * b` (`1 ≤ b ≤ f * d`)
  -- and the `r`-sum equals `q * χ_f(b) * τ(conj χ_f)`!
  -- Then Raabe's theorem evaluates the `b`-sum as `d^(1-j) * ∑_{c=1}^f B_j(c/f) χ_f(c)`!
  have hd_term : ∀ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℂ) * starRingEnd ℂ (χ.primitiveCharacter d) *
        ∑ a ∈ Finset.Icc 1 n,
          (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ) *
          ∑ r ∈ Finset.Icc 1 (n / d),
            starRingEnd ℂ (χ.primitiveCharacter r) *
              Complex.exp (2 * Real.pi * Complex.I * a * r / (n / d : ℕ)) =
      (∑ k ∈ Finset.Icc 1 f, starRingEnd ℂ (χ.primitiveCharacter k) *
          Complex.exp (2 * Real.pi * Complex.I * k / f)) *
        ((n : ℂ) / (f : ℂ) *
          ((ArithmeticFunction.moebius d : ℂ) *
            (starRingEnd ℂ (χ.primitiveCharacter d) / (d : ℂ) ^ j)) *
          ∑ c ∈ Finset.Icc 1 f,
            (((Polynomial.bernoulli j).eval ((c : ℚ) / f) : ℚ) : ℂ) *
              χ.primitiveCharacter c) := by
    intro d hd
    obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn_pos
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    by_cases hcop : Nat.Coprime d f
    · have hfd_dvd : f * d ∣ n := hcop.symm.mul_dvd_of_dvd_of_dvd hf_dvd hdn
      let q := n / (f * d)
      have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn_pos hfd_dvd) (Nat.mul_pos hf_pos hd_pos)
      have hfdq : f * d * q = n := Nat.mul_div_cancel' hfd_dvd
      have hnd_eq : n / d = f * q := by
        have : n = d * (f * q) := by linarith
        rw [this, Nat.mul_div_cancel_left _ hd_pos]
      -- Evaluate the `r`-sum over `Icc 1 (f * q)` by writing `r = t * f + r₀`:
      have hr_sum : ∀ a : ℕ,
          ∑ r ∈ Finset.Icc 1 (n / d),
              starRingEnd ℂ (χ.primitiveCharacter r) *
                Complex.exp (2 * Real.pi * Complex.I * a * r / (n / d : ℕ)) =
            if q ∣ a then
              (q : ℂ) * χ.primitiveCharacter (a / q) *
                ∑ r₀ ∈ Finset.Icc 1 f, starRingEnd ℂ (χ.primitiveCharacter r₀) *
                  Complex.exp (2 * Real.pi * Complex.I * r₀ / f)
            else 0 := by
        intro a
        rw [hnd_eq]
        -- Bijection `(t, r₀) ∈ range q ×ˢ Icc 1 f ↦ t * f + r₀ ∈ Icc 1 (f * q)`:
        have hbij : ∑ r ∈ Finset.Icc 1 (f * q),
              starRingEnd ℂ (χ.primitiveCharacter r) *
                Complex.exp (2 * Real.pi * Complex.I * a * r / (f * q : ℕ)) =
            (∑ t ∈ Finset.range q, Complex.exp (2 * Real.pi * Complex.I * a / q) ^ t) *
            ∑ r₀ ∈ Finset.Icc 1 f,
              starRingEnd ℂ (χ.primitiveCharacter r₀) *
                Complex.exp (2 * Real.pi * Complex.I * a * r₀ / (f * q : ℕ)) := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          symm
          refine Finset.sum_bij (fun p _ => p.1 * f + p.2) ?_ ?_ ?_ ?_
          · rintro ⟨t, r₀⟩ hp
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
            rw [Finset.mem_Icc]
            exact ⟨by omega, by nlinarith⟩
          · rintro ⟨t₁, r₁⟩ hp₁ ⟨t₂, r₂⟩ hp₂ heq
            dsimp only at heq
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp₁ hp₂
            have h1 : t₁ = t₂ := by
              have hdiv1 : (t₁ * f + (r₁ - 1)) / f = t₁ := by
                rw [mul_comm, Nat.mul_add_div hf_pos, Nat.div_eq_of_lt (by omega), add_zero]
              have hdiv2 : (t₂ * f + (r₂ - 1)) / f = t₂ := by
                rw [mul_comm, Nat.mul_add_div hf_pos, Nat.div_eq_of_lt (by omega), add_zero]
              have heq' : t₁ * f + (r₁ - 1) = t₂ * f + (r₂ - 1) := by omega
              rw [← hdiv1, ← hdiv2, heq']
            subst h1
            exact Prod.ext rfl (by omega)
          · intro r hr
            obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
            refine ⟨⟨(r - 1) / f, (r - 1) % f + 1⟩, ?_, ?_⟩
            · rw [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
              refine ⟨(Nat.div_lt_iff_lt_mul hf_pos).mpr (by rw [mul_comm]; omega),
                by omega, by have := Nat.mod_lt (r - 1) hf_pos; omega⟩
            · dsimp only
              have hdm := Nat.div_add_mod (r - 1) f
              rw [mul_comm ((r - 1) / f) f]
              omega
          · rintro ⟨t, r₀⟩ _
            have hchar : χ.primitiveCharacter ((t * f + r₀ : ℕ) : ZMod f) =
                χ.primitiveCharacter (r₀ : ZMod f) := by
              simp [Nat.cast_add, Nat.cast_mul]
            rw [hchar, ← Complex.exp_nat_mul]
            have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
            have hexp : Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I * a / q)) *
                Complex.exp (2 * Real.pi * Complex.I * a * r₀ / (f * q : ℕ)) =
                Complex.exp
                  (2 * Real.pi * Complex.I * a * ((t * f + r₀ : ℕ) : ℂ) / (f * q : ℕ)) := by
              rw [← Complex.exp_add]
              congr 1
              push_cast
              field_simp [hf0, hq0]
            calc Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I * a / q)) *
                  (starRingEnd ℂ (χ.primitiveCharacter r₀) *
                    Complex.exp (2 * Real.pi * Complex.I * a * r₀ / (f * q : ℕ)))
                = starRingEnd ℂ (χ.primitiveCharacter r₀) *
                    (Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I * a / q)) *
                      Complex.exp (2 * Real.pi * Complex.I * a * r₀ / (f * q : ℕ))) := by ring
              _ = _ := by rw [hexp]
        rw [hbij]
        by_cases hqa : q ∣ a
        · simp only [hqa, ↓reduceIte]
          obtain ⟨b, rfl⟩ := hqa
          have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
          have hgeom1 : ∑ t ∈ Finset.range q,
              Complex.exp (2 * Real.pi * Complex.I * (q * b : ℕ) / q) ^ t = (q : ℂ) := by
            have h1 : Complex.exp (2 * Real.pi * Complex.I * (q * b : ℕ) / q) = 1 := by
              have h : 2 * (Real.pi : ℂ) * Complex.I * (q * b : ℕ) / q =
                  (b : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hq0]
              rw [h]; exact Complex.exp_nat_mul_two_pi_mul_I b
            simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          rw [hgeom1, Nat.mul_div_cancel_left b hq_pos]
          have harg : ∀ r₀ ∈ Finset.Icc 1 f,
              Complex.exp (2 * Real.pi * Complex.I * (q * b : ℕ) * r₀ / (f * q : ℕ)) =
                Complex.exp (2 * Real.pi * Complex.I * b * r₀ / f) := by
            intro r₀ _
            congr 1; push_cast; field_simp [hf0, hq0]
          rw [Finset.sum_congr rfl fun r₀ hr₀ => by rw [harg r₀ hr₀]]
          rw [gaussSum_conj_primitiveCharacter hn χ b]; ring
        · simp only [hqa, ↓reduceIte]
          have hne1 : Complex.exp (2 * Real.pi * Complex.I * a / q) ≠ 1 := by
            intro h
            rw [Complex.exp_eq_one_iff] at h
            obtain ⟨m, hm⟩ := h
            have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
              mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
                Complex.I_ne_zero
            have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
            have haq : (a : ℂ) / (q : ℂ) = (m : ℂ) := by
              have : ((a : ℂ) / (q : ℂ)) * (2 * Real.pi * Complex.I) =
                  (m : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hm
              exact mul_right_cancel₀ h2piI this
            have ham : (a : ℂ) = (m : ℂ) * (q : ℂ) := (div_eq_iff hq0).mp haq
            have hre := congrArg Complex.re ham
            simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
              Complex.natCast_im, mul_zero, sub_zero] at hre
            have hm_int : (a : ℤ) = m * (q : ℤ) := by exact_mod_cast hre
            have hm_nn : 0 ≤ m := by nlinarith
            exact hqa ⟨m.toNat, by zify; rw [Int.toNat_of_nonneg hm_nn]; linarith⟩
          have hgeom0 : ∑ t ∈ Finset.range q,
              Complex.exp (2 * Real.pi * Complex.I * a / q) ^ t = 0 := by
            have h := geom_sum_mul (Complex.exp (2 * Real.pi * Complex.I * a / q)) q
            have hpow : Complex.exp (2 * Real.pi * Complex.I * a / q) ^ q = 1 := by
              rw [← Complex.exp_nat_mul]
              have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
              have h1 : (q : ℂ) * (2 * Real.pi * Complex.I * a / q) =
                  (a : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hq0]
              rw [h1]; exact Complex.exp_nat_mul_two_pi_mul_I a
            rw [hpow, sub_self] at h
            exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne1)
          rw [hgeom0, zero_mul]
      simp_rw [hr_sum]
      -- Filter to `q ∣ a`, reindex `a = q * b` (`b ∈ Icc 1 (f * d)`), then split `b = u * f + c`:
      have ha_sum : ∑ a ∈ Finset.Icc 1 n,
            (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ) *
            (if q ∣ a then
              (q : ℂ) * χ.primitiveCharacter (a / q) *
                ∑ r₀ ∈ Finset.Icc 1 f, starRingEnd ℂ (χ.primitiveCharacter r₀) *
                  Complex.exp (2 * Real.pi * Complex.I * r₀ / f)
            else 0) =
          (q : ℂ) *
            (∑ r₀ ∈ Finset.Icc 1 f, starRingEnd ℂ (χ.primitiveCharacter r₀) *
              Complex.exp (2 * Real.pi * Complex.I * r₀ / f)) *
            ∑ b ∈ Finset.Icc 1 (f * d),
              (((Polynomial.bernoulli j).eval ((b : ℚ) / (f * d : ℕ)) : ℚ) : ℂ) *
                χ.primitiveCharacter b := by
        have hite : ∀ a : ℕ,
            (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ) *
            (if q ∣ a then
              (q : ℂ) * χ.primitiveCharacter (a / q) *
                ∑ r₀ ∈ Finset.Icc 1 f, starRingEnd ℂ (χ.primitiveCharacter r₀) *
                  Complex.exp (2 * Real.pi * Complex.I * r₀ / f)
            else 0) =
            if q ∣ a then
              (q : ℂ) *
                (∑ r₀ ∈ Finset.Icc 1 f, starRingEnd ℂ (χ.primitiveCharacter r₀) *
                  Complex.exp (2 * Real.pi * Complex.I * r₀ / f)) *
                ((((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ) *
                  χ.primitiveCharacter (a / q))
            else 0 := fun a => by split_ifs <;> ring
        simp_rw [hite]
        rw [← Finset.sum_filter]
        symm
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun b _ => q * b) ?_ ?_ ?_ ?_
        · intro b hb
          obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by nlinarith, by nlinarith⟩, dvd_mul_right q b⟩
        · intro b₁ _ b₂ _ h; exact Nat.eq_of_mul_eq_mul_left hq_pos h
        · intro a ha
          rw [Finset.mem_filter, Finset.mem_Icc] at ha
          obtain ⟨⟨ha1, han⟩, ⟨b, rfl⟩⟩ := ha
          have hb1 : 1 ≤ b := by
            by_contra h0; push Not at h0
            have : b = 0 := by omega
            subst this; simp at ha1
          have hb2 : b ≤ f * d := by nlinarith
          exact ⟨b, Finset.mem_Icc.mpr ⟨hb1, hb2⟩, rfl⟩
        · intro b _
          rw [Nat.mul_div_cancel_left b hq_pos]
          have hfrac : ((q * b : ℕ) : ℚ) / (n : ℚ) = (b : ℚ) / ((f * d : ℕ) : ℚ) := by
            have hnQ : (n : ℚ) = ((f * d : ℕ) : ℚ) * (q : ℚ) := by exact_mod_cast hfdq.symm
            have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
            have hfdQ : ((f * d : ℕ) : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.mul_pos hf_pos hd_pos).ne'
            rw [hnQ, Nat.cast_mul]; field_simp [hqQ, hfdQ]
          rw [hfrac]
      rw [ha_sum]
      -- Apply Raabe's multiplication theorem to `∑ b ∈ Icc 1 (f * d), B_j(b / (f * d)) * χ_f(b)`:
      have hraabe : (d : ℂ) ^ j * ∑ b ∈ Finset.Icc 1 (f * d),
            (((Polynomial.bernoulli j).eval ((b : ℚ) / (f * d : ℕ)) : ℚ) : ℂ) *
              χ.primitiveCharacter b =
          (d : ℂ) * ∑ c ∈ Finset.Icc 1 f,
            (((Polynomial.bernoulli j).eval ((c : ℚ) / f) : ℚ) : ℂ) *
              χ.primitiveCharacter c := by
        -- Split `b = u * f + c` (`u ∈ range d`, `c ∈ Icc 1 f`):
        have hsplit_b : ∑ b ∈ Finset.Icc 1 (f * d),
              (((Polynomial.bernoulli j).eval ((b : ℚ) / (f * d : ℕ)) : ℚ) : ℂ) *
                χ.primitiveCharacter b =
            ∑ c ∈ Finset.Icc 1 f, χ.primitiveCharacter c *
              ∑ u ∈ Finset.range d,
                (((Polynomial.bernoulli j).eval (((c : ℚ) / f + u) / d) : ℚ) : ℂ) := by
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          symm
          refine Finset.sum_bij (fun p _ => p.2 * f + p.1) ?_ ?_ ?_ ?_
          · rintro ⟨c, u⟩ hp
            rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
            rw [Finset.mem_Icc]
            exact ⟨by omega, by nlinarith⟩
          · rintro ⟨c₁, u₁⟩ hp₁ ⟨c₂, u₂⟩ hp₂ heq
            dsimp only at heq
            rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp₁ hp₂
            have hu : u₁ = u₂ := by
              have hdiv1 : (u₁ * f + (c₁ - 1)) / f = u₁ := by
                rw [mul_comm, Nat.mul_add_div hf_pos, Nat.div_eq_of_lt (by omega), add_zero]
              have hdiv2 : (u₂ * f + (c₂ - 1)) / f = u₂ := by
                rw [mul_comm, Nat.mul_add_div hf_pos, Nat.div_eq_of_lt (by omega), add_zero]
              have heq' : u₁ * f + (c₁ - 1) = u₂ * f + (c₂ - 1) := by omega
              rw [← hdiv1, ← hdiv2, heq']
            subst hu
            exact Prod.ext (by omega) rfl
          · intro b hb
            obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
            refine ⟨⟨(b - 1) % f + 1, (b - 1) / f⟩, ?_, ?_⟩
            · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
              refine ⟨⟨by omega, by have := Nat.mod_lt (b - 1) hf_pos; omega⟩,
                (Nat.div_lt_iff_lt_mul hf_pos).mpr (by rw [mul_comm]; omega)⟩
            · dsimp only
              have hdm := Nat.div_add_mod (b - 1) f
              rw [mul_comm ((b - 1) / f) f]
              omega
          · rintro ⟨c, u⟩ _
            have hchar : χ.primitiveCharacter ((u * f + c : ℕ) : ZMod f) =
                χ.primitiveCharacter (c : ZMod f) := by
              simp [Nat.cast_add, Nat.cast_mul]
            have hfrac : ((u * f + c : ℕ) : ℚ) / ((f * d : ℕ) : ℚ) =
                ((c : ℚ) / f + u) / d := by
              have hfQ : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
              have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
              push_cast; field_simp [hfQ, hdQ]; ring
            rw [hchar, hfrac]; ring
        rw [hsplit_b, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hrC := congrArg (Rat.cast : ℚ → ℂ) (bernoulli_mul_sum d hd_pos j ((c : ℚ) / f))
        simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sum] at hrC
        calc (d : ℂ) ^ j * (χ.primitiveCharacter c *
                ∑ u ∈ Finset.range d,
                  (((Polynomial.bernoulli j).eval (((c : ℚ) / f + u) / d) : ℚ) : ℂ))
            = χ.primitiveCharacter c * ((d : ℂ) ^ j *
                ∑ u ∈ Finset.range d,
                  (((Polynomial.bernoulli j).eval (((c : ℚ) / f + u) / d) : ℚ) : ℂ)) := by ring
          _ = χ.primitiveCharacter c *
                ((d : ℂ) * (((Polynomial.bernoulli j).eval ((c : ℚ) / f) : ℚ) : ℂ)) := by rw [hrC]
          _ = _ := by ring
      have hq_val : (q : ℂ) = (n : ℂ) / ((f : ℂ) * (d : ℂ)) := by
        have : (f : ℂ) * (d : ℂ) * (q : ℂ) = (n : ℂ) := by exact_mod_cast hfdq
        rw [eq_div_iff (mul_ne_zero hf0 hd0)]; linear_combination this
      have hdpow : (d : ℂ) ^ j ≠ 0 := pow_ne_zero j hd0
      have hb_eq : ∑ b ∈ Finset.Icc 1 (f * d),
            (((Polynomial.bernoulli j).eval ((b : ℚ) / (f * d : ℕ)) : ℚ) : ℂ) *
              χ.primitiveCharacter b =
          (d : ℂ) / (d : ℂ) ^ j * ∑ c ∈ Finset.Icc 1 f,
            (((Polynomial.bernoulli j).eval ((c : ℚ) / f) : ℚ) : ℂ) *
              χ.primitiveCharacter c := by
        rw [div_mul_eq_mul_div, eq_div_iff hdpow, mul_comm, hraabe]
      rw [hb_eq, hq_val]
      field_simp [hf0, hd0, hdpow]
    · -- `¬ Nat.Coprime d f`: `χ.primitiveCharacter d = 0`!
      have hnu : ¬IsUnit (d : ZMod f) := by
        rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit _ hnu, map_zero]
      simp
  rw [Finset.sum_congr rfl hd_term]
  -- Factor out constants from the `d`-sum and apply `sum_divisors_moebius_mul_eq_prod`:
  let T : ℂ := ∑ k ∈ Finset.Icc 1 f, starRingEnd ℂ (χ.primitiveCharacter k) *
      Complex.exp (2 * Real.pi * Complex.I * k / f)
  let Bsum : ℂ := ∑ c ∈ Finset.Icc 1 f,
      (((Polynomial.bernoulli j).eval ((c : ℚ) / f) : ℚ) : ℂ) * χ.primitiveCharacter c
  have hfactor_d : ∑ d ∈ n.divisors,
        T * ((n : ℂ) / (f : ℂ) *
          ((ArithmeticFunction.moebius d : ℂ) *
            (starRingEnd ℂ (χ.primitiveCharacter d) / (d : ℂ) ^ j)) * Bsum) =
      T * ((n : ℂ) / (f : ℂ) *
        (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) *
          (starRingEnd ℂ (χ.primitiveCharacter d) / (d : ℂ) ^ j)) * Bsum) := by
    rw [Finset.mul_sum (a := (n : ℂ) / (f : ℂ)), Finset.sum_mul (a := Bsum),
      Finset.mul_sum (a := T)]
  change ∑ d ∈ n.divisors, T * ((n : ℂ) / (f : ℂ) *
      ((ArithmeticFunction.moebius d : ℂ) *
        (starRingEnd ℂ (χ.primitiveCharacter d) / (d : ℂ) ^ j)) * Bsum) =
    T * ((n : ℂ) / (f : ℂ) *
      (∏ p ∈ n.primeFactors, (1 - starRingEnd ℂ (χ.primitiveCharacter p) / (p : ℂ) ^ j)) * Bsum)
  rw [hfactor_d]
  have heuler := sum_divisors_moebius_mul_eq_prod hn_pos.ne'
    (f := fun d => starRingEnd ℂ (χ.primitiveCharacter d) / (d : ℂ) ^ j)
    (by simp) (fun a b => by
      rw [Nat.cast_mul, map_mul, map_mul, Nat.cast_mul, mul_pow, mul_div_mul_comm])
  rw [heuler]

/-! ### Section 4: Character orthogonality and master cotangent derivative sum -/

open Classical in
/-- Orthogonality of `conj(χ)` over `(Icc 1 n).filter (Nat.Coprime · n)`. -/
private lemma sum_conj_dirichletCharacter_coprime {n : ℕ} (hn : 2 ≤ n)
    (χ : DirichletCharacter ℂ n) :
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), starRingEnd ℂ (χ k) =
      if χ = 1 then (n.totient : ℂ) else 0 := by
  have : NeZero n := ⟨by omega⟩
  -- Rewrite as sum over `ZMod n`:
  have hsum_zmod : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
        starRingEnd ℂ (χ k) = ∑ x : ZMod n, χ⁻¹ x := by
    have hdrop : ∑ x : ZMod n, χ⁻¹ x = ∑ x ∈ Finset.univ.filter IsUnit, χ⁻¹ x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hnot => ?_
      exact MulChar.map_nonunit χ⁻¹ (fun hu => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))
    rw [hdrop]
    refine Finset.sum_bij (fun k _ => (k : ZMod n)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime k n).mpr hk.2⟩
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
      have hk₁_lt : k₁ < n := lt_of_le_of_ne hk₁.1.2 fun heq => by
        rw [heq, Nat.coprime_self] at hk₁; omega
      have hk₂_lt : k₂ < n := lt_of_le_of_ne hk₂.1.2 fun heq => by
        rw [heq, Nat.coprime_self] at hk₂; omega
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hk₁_lt, ZMod.val_natCast_of_lt hk₂_lt] at this
    · intro x hx
      have hu : IsUnit x := (Finset.mem_filter.mp hx).2
      have hcop : Nat.Coprime x.val n := (ZMod.isUnit_iff_coprime x.val n).mp (by simpa using hu)
      have hpos : 1 ≤ x.val := by
        by_contra h0; push Not at h0
        have hx0 : x.val = 0 := by omega
        rw [hx0, Nat.coprime_zero_left] at hcop; omega
      exact ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, (ZMod.val_lt x).le⟩, hcop⟩,
        ZMod.natCast_zmod_val x⟩
    · intro k _
      exact star_dirichletCharacter_eq_inv χ k
  rw [hsum_zmod]
  by_cases h1 : χ = 1
  · subst h1
    simp only [↓reduceIte, inv_one]
    have hsum1 : ∑ x : ZMod n, (1 : DirichletCharacter ℂ n) x =
        ((Finset.univ.filter (fun x : ZMod n => IsUnit x)).card : ℂ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hu : IsUnit x
      · simp [hu, MulChar.one_apply hu]
      · simp [hu, MulChar.map_nonunit _ hu]
    rw [hsum1]
    have hcard : (Finset.univ.filter (fun x : ZMod n => IsUnit x)).card = n.totient := by
      rw [← ZMod.card_units_eq_totient n]
      refine Finset.card_bij (fun x hx => (Finset.mem_filter.mp hx).2.unit)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h => by
          have := congrArg Units.val h
          simpa using this)
        (fun u _ => ⟨(u : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩,
          by simp⟩)
    rw [hcard]
  · simp only [h1, ↓reduceIte]
    have hinv_ne : χ⁻¹ ≠ 1 := fun h => h1 (inv_eq_one.mp h)
    exact MulChar.sum_eq_zero_of_ne_one hinv_ne

/-- Master identity for `j ≥ 1` (assuming `χ ≠ 1` when `j = 1`). -/
private lemma sum_conj_dirichletCharacter_mul_I_pow_iteratedDeriv_cot {n : ℕ} (hn : 2 ≤ n)
    (χ : DirichletCharacter ℂ n) {j : ℕ} (hj : 1 ≤ j) (hj1 : j = 1 → χ ≠ 1) :
    let f := χ.conductor
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
        starRingEnd ℂ (χ k) * (Complex.I ^ j *
          ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ)) =
      (∑ k ∈ Finset.Icc 1 f, starRingEnd ℂ (χ.primitiveCharacter k) *
          Complex.exp (2 * Real.pi * Complex.I * k / f)) *
        ((-1 : ℂ) ^ j * (2 * (n : ℂ)) ^ j / ((j : ℂ) * (f : ℂ) ^ j) *
          (∏ p ∈ n.primeFactors, (1 - starRingEnd ℂ (χ.primitiveCharacter p) / (p : ℂ) ^ j)) *
          ((f : ℂ) ^ (j - 1) * ∑ c ∈ Finset.Icc 1 f,
            (((Polynomial.bernoulli j).eval ((c : ℚ) / f) : ℚ) : ℂ) *
              χ.primitiveCharacter c)) := by
  intro f
  have hn_pos : 0 < n := by omega
  have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hn_pos
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
  have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
      starRingEnd ℂ (χ k) * (Complex.I ^ j *
        ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ)) =
      starRingEnd ℂ (χ k) * (if j = 1 then (1 : ℂ) else 0) +
      (-1 : ℂ) ^ j * (2 * (n : ℂ)) ^ j / ((j : ℂ) * (n : ℂ)) *
        (starRingEnd ℂ (χ k) * ∑ a ∈ Finset.Icc 1 n,
          Complex.exp (2 * Real.pi * Complex.I * k / n) ^ a *
            (((Polynomial.bernoulli j).eval ((a : ℚ) / n) : ℚ) : ℂ)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hkn : k < n := lt_of_le_of_ne hk.1.2 fun heq => by
      rw [heq, Nat.coprime_self] at hk; omega
    rw [I_pow_mul_iteratedDeriv_cot_eq_bernoulli_sum hn hk.1.1 hkn hj]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hconst0 : (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), starRingEnd ℂ (χ k)) *
      (if j = 1 then (1 : ℂ) else 0) = 0 := by
    by_cases h : j = 1
    · rw [sum_conj_dirichletCharacter_coprime hn χ]
      simp only [hj1 h, ↓reduceIte, zero_mul]
    · simp only [h, ↓reduceIte, mul_zero]
  rw [hconst0, zero_add, sum_conj_dirichletCharacter_mul_bernoulli hn χ hj]
  have hfj : (f : ℂ) ^ j = (f : ℂ) ^ (j - 1) * (f : ℂ) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
  have hfj0 : (f : ℂ) ^ (j - 1) ≠ 0 := pow_ne_zero _ hf0
  rw [hfj]
  dsimp only [f] at hn0 hf0 hj0 hfj0 ⊢
  field_simp [hn0, hf0, hj0, hfj0]

/-! ### Section 5: Main theorems (Girstmair, Theorem 1, odd and even cases) -/

/-- **Girstmair's cotangent power sums, odd case.** Let $n \ge 2$, let $r$ be odd, and let $\chi$
be a complex Dirichlet character modulo $n$ with $\chi(-1) = -1$. Let $f$ be the conductor of
$\chi$, $\chi_f$ the primitive character modulo $f$ attached to $\chi$, and $c_{r,j}$
Girstmair's cotangent power coefficients. Write
$\tau(\overline{\chi_f}) = \sum_{k=1}^{f} \overline{\chi_f(k)} e^{2 \pi i k/f}$ for the Gauss sum
and $B_{j,\chi_f} = f^{j-1} \sum_{k=1}^{f} B_j(k/f) \chi_f(k)$, where $B_j$ is the $j$-th
Bernoulli polynomial. Then
$$\sum_{k} \overline{\chi(k)} \left(i \cot \frac{\pi k}{n}\right)^r = -\tau(\overline{\chi_f})
\sum_{j} \frac{c_{r,j} (2n)^j}{j f^j}
\prod_{p \mid n} \Bigl(1 - \frac{\overline{\chi_f(p)}}{p^j}\Bigr) B_{j,\chi_f},$$
where $k$ runs over $1 \le k \le n$ with $\gcd(k, n) = 1$, $j$ runs over the odd numbers with
$1 \le j \le r$, and $p$ runs over the primes dividing $n$.

The left side is $\tau(\overline{\chi_f})$ times the character coordinate
$y(\chi \mid i^r \cot^r(\pi/n))$ of the source, defined by Equation (3), since
$\sigma_k(i^r \cot^r(\pi/n)) = i^r \cot^r(\pi k/n)$ (Equation (4)).

Source: Kurt Girstmair, *Cotangent Power Sums and Character Coordinates*, INTEGERS 25 (2025),
Article A63, Theorem 1, first case (`integers-2025-A63-thm-1`). -/
public theorem sum_conj_dirichletCharacter_mul_I_mul_cot_pow_of_odd {n : ℕ} (hn : 2 ≤ n)
    {r : ℕ} (hr : Odd r) (χ : DirichletCharacter ℂ n) (hχ : χ (-1) = -1) :
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
        starRingEnd ℂ (χ k) * (Complex.I * Real.cot (Real.pi * k / n)) ^ r =
      (∑ k ∈ Finset.Icc 1 χ.conductor, starRingEnd ℂ (χ.primitiveCharacter k) *
          Complex.exp (2 * Real.pi * Complex.I * k / χ.conductor)) *
        -∑ j ∈ (Finset.Icc 1 r).filter Odd,
          (cotangentPowerCoeff r j : ℂ) * (2 * n : ℂ) ^ j / (j * (χ.conductor : ℂ) ^ j) *
            (∏ p ∈ n.primeFactors,
              (1 - starRingEnd ℂ (χ.primitiveCharacter p) / (p : ℂ) ^ j)) *
            ((χ.conductor : ℂ) ^ (j - 1) * ∑ k ∈ Finset.Icc 1 χ.conductor,
              (((Polynomial.bernoulli j).eval ((k : ℚ) / χ.conductor) : ℚ) : ℂ) *
                χ.primitiveCharacter k) := by
  have hr1 : 1 ≤ r := by obtain ⟨m, rfl⟩ := hr; omega
  have hχ_ne1 : χ ≠ 1 := by
    intro h1; subst h1
    have hu : IsUnit (-1 : ZMod n) := isUnit_one.neg
    rw [MulChar.one_apply hu] at hχ
    norm_num at hχ
  have hstep : ∀ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
      starRingEnd ℂ (χ k) * (Complex.I * Real.cot (Real.pi * k / n)) ^ r =
      ∑ j ∈ (Finset.Icc 1 r).filter Odd,
        (cotangentPowerCoeff r j : ℂ) *
          (starRingEnd ℂ (χ k) * (Complex.I ^ j *
            ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ))) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hkn : k < n := lt_of_le_of_ne hk.1.2 fun heq => by
      rw [heq, Nat.coprime_self] at hk; omega
    have hsin : Real.sin (Real.pi * k / n) ≠ 0 := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      have hklt : (k : ℝ) < n := by exact_mod_cast hkn
      calc Real.pi * k / n = Real.pi * ((k : ℝ) / n) := by ring
        _ < Real.pi * 1 := mul_lt_mul_of_pos_left ((div_lt_one hn_pos).mpr hklt) Real.pi_pos
        _ = Real.pi := mul_one _
    rw [I_mul_cot_pow_eq_sum_iteratedDeriv_cot r hr1 _ hsin]
    have hconst : ((-1 : ℂ) ^ r + 1) / 2 = 0 := by rw [hr.neg_one_pow]; norm_num
    rw [hconst, zero_add]
    have hdrop : ∑ j ∈ Finset.Icc 1 r,
          (cotangentPowerCoeff r j : ℂ) * Complex.I ^ j *
            ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ) =
        ∑ j ∈ (Finset.Icc 1 r).filter Odd,
          (cotangentPowerCoeff r j : ℂ) * Complex.I ^ j *
            ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
      have hj_even : ¬Odd j := fun ho => hnot (Finset.mem_filter.mpr ⟨hj, ho⟩)
      have hpar : r % 2 ≠ j % 2 := by
        rw [Nat.odd_iff] at hr hj_even; omega
      obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hj
      rw [cotangentPowerCoeff_eq_zero_of_mod_two_ne hj1 hjr hpar]; simp
    rw [hdrop, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [mul_neg, ← neg_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hj_Icc, hj_odd⟩ := Finset.mem_filter.mp hj
  obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj_Icc
  rw [sum_conj_dirichletCharacter_mul_I_pow_iteratedDeriv_cot hn χ hj1 (fun _ => hχ_ne1),
    hj_odd.neg_one_pow]
  ring

open Classical in
/-- **Girstmair's cotangent power sums, even case.** Let $n \ge 2$, let $r \ge 2$ be even, and let
$\chi$ be a complex Dirichlet character modulo $n$ with $\chi(-1) = 1$. Let $f$ be the conductor
of $\chi$, $\chi_f$ the primitive character modulo $f$ attached to $\chi$, and $c_{r,j}$
Girstmair's cotangent power coefficients. Write
$\tau(\overline{\chi_f}) = \sum_{k=1}^{f} \overline{\chi_f(k)} e^{2 \pi i k/f}$ for the Gauss sum,
$B_{j,\chi_f} = f^{j-1} \sum_{k=1}^{f} B_j(k/f) \chi_f(k)$, where $B_j$ is the $j$-th Bernoulli
polynomial, and $\varepsilon_\chi = \varphi(n)$ if $\chi$ is the principal character modulo $n$
and $\varepsilon_\chi = 0$ otherwise. Then
$$\sum_{k} \overline{\chi(k)} \left(i \cot \frac{\pi k}{n}\right)^r = \tau(\overline{\chi_f}) \,
\Bigl(\varepsilon_\chi + \sum_{j} \frac{c_{r,j} (2n)^j}{j f^j}
\prod_{p \mid n} \Bigl(1 - \frac{\overline{\chi_f(p)}}{p^j}\Bigr) B_{j,\chi_f}\Bigr),$$
where $k$ runs over $1 \le k \le n$ with $\gcd(k, n) = 1$, $j$ runs over the even numbers with
$1 \le j \le r$, and $p$ runs over the primes dividing $n$.

The left side is $\tau(\overline{\chi_f})$ times the character coordinate
$y(\chi \mid i^r \cot^r(\pi/n))$ of the source (Equation (3)), and $\varepsilon_\chi$ is
$y(\chi \mid 1)$ (Equation (11)).

Source: Kurt Girstmair, *Cotangent Power Sums and Character Coordinates*, INTEGERS 25 (2025),
Article A63, Theorem 1, second case (`integers-2025-A63-thm-1`). -/
public theorem sum_conj_dirichletCharacter_mul_I_mul_cot_pow_of_even {n : ℕ} (hn : 2 ≤ n)
    {r : ℕ} (hr0 : r ≠ 0) (hr : Even r) (χ : DirichletCharacter ℂ n) (hχ : χ (-1) = 1) :
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
        starRingEnd ℂ (χ k) * (Complex.I * Real.cot (Real.pi * k / n)) ^ r =
      (∑ k ∈ Finset.Icc 1 χ.conductor, starRingEnd ℂ (χ.primitiveCharacter k) *
          Complex.exp (2 * Real.pi * Complex.I * k / χ.conductor)) *
        ((if χ = 1 then (n.totient : ℂ) else 0) +
          ∑ j ∈ (Finset.Icc 1 r).filter Even,
            (cotangentPowerCoeff r j : ℂ) * (2 * n : ℂ) ^ j / (j * (χ.conductor : ℂ) ^ j) *
              (∏ p ∈ n.primeFactors,
                (1 - starRingEnd ℂ (χ.primitiveCharacter p) / (p : ℂ) ^ j)) *
              ((χ.conductor : ℂ) ^ (j - 1) * ∑ k ∈ Finset.Icc 1 χ.conductor,
                (((Polynomial.bernoulli j).eval ((k : ℚ) / χ.conductor) : ℚ) : ℂ) *
                  χ.primitiveCharacter k)) := by
  have _ := hχ
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hstep : ∀ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
      starRingEnd ℂ (χ k) * (Complex.I * Real.cot (Real.pi * k / n)) ^ r =
      starRingEnd ℂ (χ k) +
      ∑ j ∈ (Finset.Icc 1 r).filter Even,
        (cotangentPowerCoeff r j : ℂ) *
          (starRingEnd ℂ (χ k) * (Complex.I ^ j *
            ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ))) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hkn : k < n := lt_of_le_of_ne hk.1.2 fun heq => by
      rw [heq, Nat.coprime_self] at hk; omega
    have hsin : Real.sin (Real.pi * k / n) ≠ 0 := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      have hklt : (k : ℝ) < n := by exact_mod_cast hkn
      calc Real.pi * k / n = Real.pi * ((k : ℝ) / n) := by ring
        _ < Real.pi * 1 := mul_lt_mul_of_pos_left ((div_lt_one hn_pos).mpr hklt) Real.pi_pos
        _ = Real.pi := mul_one _
    rw [I_mul_cot_pow_eq_sum_iteratedDeriv_cot r hr1 _ hsin]
    have hconst : ((-1 : ℂ) ^ r + 1) / 2 = 1 := by rw [hr.neg_one_pow]; norm_num
    rw [hconst]
    have hdrop : ∑ j ∈ Finset.Icc 1 r,
          (cotangentPowerCoeff r j : ℂ) * Complex.I ^ j *
            ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ) =
        ∑ j ∈ (Finset.Icc 1 r).filter Even,
          (cotangentPowerCoeff r j : ℂ) * Complex.I ^ j *
            ((iteratedDeriv (j - 1) Real.cot (Real.pi * k / n) : ℝ) : ℂ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
      have hj_odd : ¬Even j := fun he => hnot (Finset.mem_filter.mpr ⟨hj, he⟩)
      have hpar : r % 2 ≠ j % 2 := by
        rw [Nat.even_iff] at hr hj_odd; omega
      obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hj
      rw [cotangentPowerCoeff_eq_zero_of_mod_two_ne hj1 hjr hpar]; simp
    rw [hdrop, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [sum_conj_dirichletCharacter_coprime hn χ]
    by_cases h1 : χ = 1
    · subst h1
      have : NeZero n := ⟨by omega⟩
      have hcond1 : (1 : DirichletCharacter ℂ n).conductor = 1 :=
        DirichletCharacter.conductor_one
      have htau1 : ∑ k ∈ Finset.Icc 1 (1 : DirichletCharacter ℂ n).conductor,
            starRingEnd ℂ ((1 : DirichletCharacter ℂ n).primitiveCharacter k) *
              Complex.exp (2 * Real.pi * Complex.I * k / (1 : DirichletCharacter ℂ n).conductor) =
          1 := by
        have hIcc : Finset.Icc 1 (1 : DirichletCharacter ℂ n).conductor = {1} := by
          rw [hcond1]; rfl
        rw [hIcc, Finset.sum_singleton, Nat.cast_one, map_one, map_one, one_mul, hcond1,
          Nat.cast_one, mul_one, div_one, Complex.exp_two_pi_mul_I]
      rw [htau1]
      simp
    · simp [h1]
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hj_Icc, hj_even⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj_Icc
    have hj_ne1 : j ≠ 1 := by
      rintro rfl; exact Nat.not_even_one hj_even
    rw [sum_conj_dirichletCharacter_mul_I_pow_iteratedDeriv_cot hn χ hj1
      (fun h => (hj_ne1 h).elim), hj_even.neg_one_pow]
    ring

end

end MetaMathlibExt
