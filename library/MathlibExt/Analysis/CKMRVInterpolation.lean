/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fourier interpolation in dimensions 8 and 24

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Analysis.CKMRVInterpolation` —
ckmrv_fourier_interpolation (manifest `manifests/problems/ckmrv_fourier_interpolation.toml`, rev 1,
submitter Kim Morrison, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.Analysis.CKMRVInterpolationWanted` namespace.
Mathematical statements are unchanged. Source: H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, and
M. Viazovska, 'Universal optimality of the E8 and Leech lattices and interpolation formulas', Ann.
of Math. 196 (2022), 983-1082, Theorem 1.9, https://doi.org/10.4007/annals.2022.196.3.3.
The present module holds these definitions and the statement, moved here from the wanted library
with their documentation unchanged, and supplies the proof, which the notice does not cover.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Analysis.CKMRVInterpolation.Internal.Sampling

/-!
# Fourier interpolation in dimensions 8 and 24

This file defines the sampling map which sends a radial Schwartz function `f` on `ℝⁿ` to the values
and the radial derivatives of `f` and of its Fourier transform at the radii `√(2m)`, `m ≥ k₀`, and
proves that it is a bijection onto the quadruples of rapidly decreasing sequences for
`(n, k₀) = (8, 1)` and `(n, k₀) = (24, 2)`.

## Main results

* `ckmrv_fourier_interpolation`: the sampling map is a bijection in both cases.

The theorem was first proved by H. Cohn, A. Kumar, S. D. Miller, D. Radchenko and M. Viazovska,
Universal optimality of the E8 and Leech lattices and interpolation formulas, Ann. of Math. 196
(2022), 983-1082, Theorem 1.9, and is formalized here. This formalisation makes no claim of
independence or priority.

The proof here was written without consulting that paper, though its general approach was known. The
route here is of the same kind as the known proof of this theorem: it works with functional
equations for the slash action of the generators `S` and `T` of the modular group on functions on
the upper half-plane, and with the Gaussians `exp(π i z |x|²)` and their samples. Here the equations
are solved through a Bergman projection, the solutions are corrected at the cusp by functions built
from modular forms and the Eisenstein series `E₂`, and uniqueness comes from a Wronskian. No
step-by-step comparison with the paper has been made.

## How the files fit together

The theorem is at the end of this file. Its proof is in the files of
`MathlibExt/Analysis/CKMRVInterpolation/Internal`, in three groups:

* `Growth`, `System`, `GrowthRecursion`, `Bergman` and `Holomorphic` solve two functional equations
  on the upper half-plane by holomorphic functions whose growth at the cusp is not yet controlled
  (`exists_hol_solution`).
* `Periodic`, `StripContour`, `SingularPart`, `CuspData`, `Uniqueness`, `LevelForms`, `Homogeneous`
  and `CuspCorrection` correct these solutions at the cusp (`exists_moderate_solution`). With
  `FourierSeries`, `Decomposition` deduces that every holomorphic function of moderate growth on the
  upper half-plane is in exactly one way a series, with polynomially bounded coefficients, in the
  samples at the radii `√(2m)`, `m ≥ k₀`, of the Gaussians `exp(π i z |x|²)` as functions of `z`
  (`exists_interpolation`, `eq_zero_of_interpolation`).
* `RadialProfile`, `GaussianSamples`, `RadialDensity` and `Sampling` pass from Gaussians to all
  radial Schwartz functions (`eq_zero_of_samp_eq_zero`, `exists_samp_eq`).
-/

@[expose] public section

namespace MathlibExt.Analysis.CKMRVInterpolationWanted
namespace Analysis.CKMRVInterpolation

open Filter Topology
open scoped FourierTransform SchwartzMap

/-- A function is radial if it takes the same value at points with the same norm. -/
def Radial {E F : Type*} [Norm E] (f : E → F) : Prop :=
  ∀ e e' : E, ‖e‖ = ‖e'‖ → f e = f e'

/-- **Embedding of the first coordinate axis.** For a positive integer $n$, this is the map
$\mathbb{R} \to \mathbb{R}^n$ sending $r$ to $(r, 0, \dots, 0)$, whose image is the first
coordinate axis. -/
abbrev realIncl {n : ℕ} [NeZero n] (r : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (if · = 0 then r else 0)

/-- **Fourier sample sequences.** Let $n \ge 1$ and $k_0 \ge 0$ be integers, let $f$ be a
complex-valued Schwartz function on $\mathbb{R}^n$ with Fourier transform
$\hat f(\xi) = \int f(x) e^{-2\pi i \langle x, \xi \rangle}\,dx$, let $e_1$ be the first
standard basis vector and let $r_k = \sqrt{2k}$. The samples of $f$ are the four complex
sequences indexed by the integers $k \ge k_0$ whose $k$-th terms are, in this order,
$f(r_k e_1)$, $\hat f(r_k e_1)$, the derivative at $r = r_k$ of $r \mapsto f(r e_1)$, and the
derivative at $r = r_k$ of $r \mapsto \hat f(r e_1)$. -/
noncomputable def coeffs (n k₀ : ℕ) [NeZero n]
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (Set.Ici k₀ × Fin 4) → ℂ :=
  Function.uncurry fun k ↦
    let r := Real.sqrt (2 * k)
    let fhat :=
      FourierTransform.fourierCLM ℂ (𝓢(EuclideanSpace ℝ (Fin n), ℂ)) f
    ![f (realIncl r), fhat (realIncl r),
      deriv (f ∘ realIncl) r, deriv (fhat ∘ realIncl) r]

/-- **Rapidly decreasing sequences.** For a natural number $k_0$, a complex sequence
$(a_k)_{k \ge k_0}$ indexed by the integers $k \ge k_0$ is rapidly decreasing if
$k^m |a_k| \to 0$ as $k \to \infty$ for every natural number $m$. -/
def RapidlyDecreasing {k₀ : ℕ} (a : Set.Ici k₀ → ℂ) : Prop :=
  ∀ m : ℕ,
    Tendsto (fun k ↦ (k.1 : ℝ) ^ m * ‖a k‖) atTop (𝓝 0)

/-- **Rapidly decreasing sample quadruples.** For a natural number $k_0$, a family $(a_{k,j})$
of complex numbers indexed by the integers $k \ge k_0$ and $j \in \{0, 1, 2, 3\}$ is a rapidly
decreasing quadruple if each of its four sequences $(a_{k,j})_{k \ge k_0}$ is rapidly
decreasing, that is, $k^m |a_{k,j}| \to 0$ as $k \to \infty$ for every $j$ and every natural
number $m$. -/
def RapidlyDecreasingSamples {k₀ : ℕ}
    (a : (Set.Ici k₀ × Fin 4) → ℂ) : Prop :=
  ∀ j, RapidlyDecreasing fun k ↦ a (k, j)

/-- **Radial Schwartz functions.** For a natural number $n$, this is the set of complex-valued
Schwartz functions $f$ on $\mathbb{R}^n$ that are radial: $f(x) = f(y)$ whenever $|x| = |y|$. -/
abbrev RadialSchwartz (n : ℕ) :=
  {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) // Radial f}

/-- **Rapidly decreasing sample data.** For a natural number $k_0$, this is the set of families
$(a_{k,j})$ of complex numbers indexed by the integers $k \ge k_0$ and $j \in \{0, 1, 2, 3\}$
whose four sequences $(a_{k,j})_{k \ge k_0}$ are all rapidly decreasing: $k^m |a_{k,j}| \to 0$
as $k \to \infty$ for every $j$ and every natural number $m$. -/
abbrev RapidSampleData (k₀ : ℕ) :=
  {a : (Set.Ici k₀ × Fin 4) → ℂ // RapidlyDecreasingSamples a}

/-- **Radial Fourier interpolation property.** Let $n \ge 1$ and $k_0 \ge 0$ be integers. For a
complex-valued Schwartz function $f$ on $\mathbb{R}^n$, let
$\hat f(\xi) = \int f(x) e^{-2\pi i \langle x, \xi \rangle}\,dx$ be its Fourier transform, let
$e_1$ be the first standard basis vector and let $r_k = \sqrt{2k}$. The sampling map from index
$k_0$ sends $f$ to the four complex sequences indexed by the integers $k \ge k_0$ whose $k$-th
terms are $f(r_k e_1)$, $\hat f(r_k e_1)$ and the derivatives at $r = r_k$ of
$r \mapsto f(r e_1)$ and of $r \mapsto \hat f(r e_1)$. Call $f$ radial if $f(x) = f(y)$ whenever
$|x| = |y|$, and call a sequence $(a_k)_{k \ge k_0}$ rapidly decreasing if $k^m |a_k| \to 0$ as
$k \to \infty$ for every natural number $m$. The property $\mathrm{CKMRV}(n, k_0)$ holds when
the sampling map from index $k_0$ is a bijection from the radial Schwartz functions on
$\mathbb{R}^n$ onto the quadruples of rapidly decreasing sequences indexed by $k \ge k_0$.

The bijection is required to be the sampling map itself, so no interpolation basis is hidden
in the definition. -/
def CKMRV (n k₀ : ℕ) [NeZero n] : Prop :=
  ∃ e : RadialSchwartz n ≃ RapidSampleData k₀,
    ∀ f, (e f).1 = coeffs n k₀ f.1

end Analysis.CKMRVInterpolation

end MathlibExt.Analysis.CKMRVInterpolationWanted

end

open Filter Topology
open scoped FourierTransform SchwartzMap

namespace MathlibExt.Analysis.CKMRVInterpolationWanted
namespace Analysis.CKMRVInterpolation

open MathlibExt.Analysis.CKMRVInterpolation.Internal (IsPair samp exists_samp_bound
  eq_zero_of_samp_eq_zero exists_samp_eq samp_sub smpMap)

section

variable {n : ℕ} [NeZero n]

private lemma realIncl_eq (r : ℝ) :
    (realIncl r : EuclideanSpace ℝ (Fin n)) = r • realIncl 1 := by
  ext i
  simp [realIncl]

private lemma norm_realIncl_one : ‖(realIncl 1 : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp

-- The samples of the statement are those of the internal files.
private lemma coeffs_eq (k₀ : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    coeffs n k₀ f = samp (realIncl 1) f := by
  have hd : ∀ (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (r : ℝ),
      deriv (g ∘ realIncl) r = fderiv ℝ g (r • realIncl 1) (realIncl 1) := by
    intro g r
    have h1 : (g ∘ realIncl : ℝ → ℂ) = fun r ↦ g (r • realIncl 1) := by
      funext r; rw [Function.comp_apply, realIncl_eq]
    have h2 : HasDerivAt (fun r : ℝ ↦ r • (realIncl 1 : EuclideanSpace ℝ (Fin n)))
        (realIncl 1) r := by
      simpa using (hasDerivAt_id r).smul_const (realIncl 1 : EuclideanSpace ℝ (Fin n))
    rw [h1]
    exact ((g.hasFDerivAt (r • realIncl 1)).comp_hasDerivAt r h2).deriv
  funext ⟨m, i⟩
  simp only [coeffs, Function.uncurry]
  rw [hd, hd, realIncl_eq]
  fin_cases i <;> rfl

private lemma exists_le_of_tendsto {k₀ : ℕ} {u : Set.Ici k₀ → ℝ} (h : Tendsto u atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ k, u k ≤ C := by
  have h1 : Tendsto (fun m : ℕ ↦ (⟨m + k₀, Nat.le_add_left _ _⟩ : Set.Ici k₀)) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ by
      filter_upwards [eventually_ge_atTop (b : ℕ)] with m hm
      exact Subtype.coe_le_coe.mp (hm.trans (Nat.le_add_right m k₀))
  obtain ⟨C, hC⟩ := (h.comp h1).bddAbove_range
  refine ⟨C, fun k ↦ ?_⟩
  have h2 : (⟨(k : ℕ) - k₀ + k₀, Nat.le_add_left _ _⟩ : Set.Ici k₀) = k :=
    Subtype.ext (Nat.sub_add_cancel k.2)
  have h3 := hC ⟨(k : ℕ) - k₀, rfl⟩
  rwa [Function.comp_apply, h2] at h3

private lemma rapidlyDecreasing_iff {k₀ : ℕ} {a : Set.Ici k₀ → ℂ} :
    RapidlyDecreasing a ↔
      ∀ m : ℕ, ∃ C : ℝ, ∀ k : Set.Ici k₀, (((k : ℕ) : ℝ) + 1) ^ m * ‖a k‖ ≤ C := by
  constructor
  · intro h m
    obtain ⟨C₁, h₁⟩ := exists_le_of_tendsto (h m)
    obtain ⟨C₂, h₂⟩ := exists_le_of_tendsto (h 0)
    refine ⟨2 ^ m * (C₁ + C₂), fun k ↦ ?_⟩
    have hk : (0 : ℝ) ≤ (k : ℕ) := by positivity
    have h3 : (((k : ℕ) : ℝ) + 1) ^ m ≤ 2 ^ m * (((k : ℕ) : ℝ) ^ m + 1) := by
      rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | h0
      · rw [h0, Nat.cast_zero, zero_add, one_pow]
        have h4 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
        have h5 : (0 : ℝ) ≤ 0 ^ m := by positivity
        nlinarith
      · have h4 : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast h0
        calc (((k : ℕ) : ℝ) + 1) ^ m ≤ (2 * ((k : ℕ) : ℝ)) ^ m := by gcongr; linarith
          _ = 2 ^ m * ((k : ℕ) : ℝ) ^ m := mul_pow _ _ _
          _ ≤ _ := by gcongr; linarith
    have h4 := h₁ k
    have h5 := h₂ k
    rw [pow_zero, one_mul] at h5
    calc _ ≤ 2 ^ m * (((k : ℕ) : ℝ) ^ m + 1) * ‖a k‖ := by gcongr
      _ = 2 ^ m * (((k : ℕ) : ℝ) ^ m * ‖a k‖ + ‖a k‖) := by ring
      _ ≤ _ := by gcongr
  · intro h m
    obtain ⟨C, hC⟩ := h (m + 1)
    have h1 : Tendsto (fun k : Set.Ici k₀ ↦ C * (1 / (((k : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
      rw [mul_zero] at h2
      exact tendsto_comp_val_Ici_atTop.mpr h2
    refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) h1
    have hk : (0 : ℝ) < ((k : ℕ) : ℝ) + 1 := by positivity
    rw [mul_one_div, le_div_iff₀ hk]
    calc ((k : ℕ) : ℝ) ^ m * ‖a k‖ * (((k : ℕ) : ℝ) + 1)
        ≤ (((k : ℕ) : ℝ) + 1) ^ m * ‖a k‖ * (((k : ℕ) : ℝ) + 1) := by gcongr; linarith
      _ = (((k : ℕ) : ℝ) + 1) ^ (m + 1) * ‖a k‖ := by ring
      _ ≤ C := hC k

private lemma ckmrv_of_isPair {k k₀ : ℕ} (hn : n = 2 * k) (hk : IsPair k k₀) : CKMRV n k₀ := by
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 2 * k := by
    rw [finrank_euclideanSpace_fin, hn]
  have he : ‖(realIncl 1 : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_realIncl_one
  let Ψ : RadialSchwartz n → RapidSampleData k₀ := fun f ↦ ⟨coeffs n k₀ f.1, fun j ↦ by
    rw [rapidlyDecreasing_iff]
    intro m
    obtain ⟨C, hC⟩ := exists_samp_bound hk he f.1 m
    exact ⟨C, fun l ↦ by rw [coeffs_eq]; exact hC (l, j)⟩⟩
  have hinj : Function.Injective Ψ := by
    intro f g hfg
    have h1 : coeffs n k₀ f.1 = coeffs n k₀ g.1 := congrArg Subtype.val hfg
    have h2 := eq_zero_of_samp_eq_zero hk hV he (f := f.1 - g.1)
      (fun x y hxy ↦ by rw [sub_apply, sub_apply, f.2 x y hxy, g.2 x y hxy])
      fun j ↦ by rw [samp_sub, ← coeffs_eq, ← coeffs_eq, h1, sub_self]
    exact Subtype.ext (sub_eq_zero.mp h2)
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨s, hs⟩
    obtain ⟨f, hf, hfs⟩ := exists_samp_eq hk hV he (s := s) fun m ↦ by
      choose C hC using fun j ↦ rapidlyDecreasing_iff.mp (hs j) m
      refine ⟨∑ j, |C j|, fun j ↦ (hC j.2 j.1).trans ((le_abs_self _).trans ?_)⟩
      exact Finset.single_le_sum (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j.2)
    refine ⟨⟨f, hf⟩, Subtype.ext ?_⟩
    change coeffs n k₀ f = s
    rw [coeffs_eq]
    exact funext hfs
  exact ⟨Equiv.ofBijective Ψ ⟨hinj, hsurj⟩, fun f ↦ rfl⟩

end

/- **Cohn-Kumar-Miller-Radchenko-Viazovska Fourier interpolation theorem.**
In dimension 8 sampling starts at `sqrt 2`, while in dimension 24 it starts
at radius `2`. In both cases the four sample sequences give a bijection
between radial Schwartz functions and rapidly decreasing data. -/
/-- **Cohn–Kumar–Miller–Radchenko–Viazovska Fourier interpolation theorem.** Let
$(n, k_0)$ be $(8, 1)$ or $(24, 2)$. For a complex-valued Schwartz function $f$ on
$\mathbb{R}^n$, let $\hat f(\xi) = \int f(x) e^{-2\pi i \langle x, \xi \rangle}\,dx$ be its
Fourier transform, let $e_1$ be the first standard basis vector and let $r_k = \sqrt{2k}$.
The sampling map sends $f$ to the four complex sequences indexed by the integers $k \ge k_0$
whose $k$-th terms are $f(r_k e_1)$, $\hat f(r_k e_1)$ and the derivatives at $r = r_k$ of
$r \mapsto f(r e_1)$ and of $r \mapsto \hat f(r e_1)$. Call $f$ radial if $f(x) = f(y)$
whenever $|x| = |y|$, and call a sequence $(a_k)_{k \ge k_0}$ rapidly decreasing if
$k^m |a_k| \to 0$ as $k \to \infty$ for every natural number $m$. Then the sampling map is a
bijection from the radial Schwartz functions on $\mathbb{R}^n$ onto the quadruples of rapidly
decreasing sequences indexed by $k \ge k_0$. So sampling starts at radius $\sqrt 2$ in
dimension $8$ and at radius $2$ in dimension $24$.

Source: H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, and M. Viazovska, 'Universal optimality of
the E8 and Leech lattices and interpolation formulas', Ann. of Math. 196 (2022), 983-1082, Theorem
1.9, https://doi.org/10.4007/annals.2022.196.3.3. Via leanprover/lean-eval@38361be, problem
`ckmrv_fourier_interpolation`. -/
public theorem ckmrv_fourier_interpolation :
    CKMRV 8 1 ∧ CKMRV 24 2 :=
  ⟨ckmrv_of_isPair (k := 4) rfl (Or.inl ⟨rfl, rfl⟩),
    ckmrv_of_isPair (k := 12) rfl (Or.inr ⟨rfl, rfl⟩)⟩

end Analysis.CKMRVInterpolation

end MathlibExt.Analysis.CKMRVInterpolationWanted
