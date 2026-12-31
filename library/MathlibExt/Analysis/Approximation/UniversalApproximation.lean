/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section

section
open scoped BigOperators Pointwise

namespace MetaMathlibExt.UniversalApprox

open Filter MeasureTheory
open scoped ContDiff Convolution Topology

/-- Let `V` be a closed subspace of a real Banach space `B`, and let `G : ℝ → B` take all its
values in `V`. Then `∫ s, G s ∈ V`. (If `G` is not integrable, this integral is `0`.) -/
private theorem integral_mem {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {V : Submodule ℝ B} (hV : IsClosed (V : Set B)) {G : ℝ → B} (hG : ∀ s, G s ∈ V) :
    ∫ s, G s ∈ V := by
  have : CompleteSpace V := hV.completeSpace_coe
  exact V.subtypeₗᵢ.integral_comp_comm (fun s => (⟨G s, hG s⟩ : V)) ▸ Subtype.property _

variable {X F : Type*} [TopologicalSpace X] [CompactSpace X] [AddCommGroup F] [Module ℝ F]

/-- Let `X` be compact, let `V` be a closed subspace of `C(X, ℝ)`, and let `G : ℝ → C(X, ℝ)` take
all its values in `V`. If `G' : ℝ → C(X, ℝ)` is continuous and, for every `x : X`, the function
`s ↦ G s x` has derivative `G' s x` at every `s`, then `G' 0 ∈ V`. -/
private theorem deriv_mem {V : Submodule ℝ C(X, ℝ)} (hV : IsClosed (V : Set C(X, ℝ)))
    {G G' : ℝ → C(X, ℝ)} (hG : ∀ s, G s ∈ V) (hG' : Continuous G')
    (h : ∀ x s, HasDerivAt (fun s => G s x) (G' s x) s) : G' 0 ∈ V := by
  have hint (s : ℝ) : ∫ u in (0 : ℝ)..s, G' u = G s - G 0 := by
    ext x
    exact ((ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm
      (hG'.intervalIntegrable 0 s)).symm.trans
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h x u)
        (((ContinuousMap.evalCLM ℝ x).continuous.comp hG').intervalIntegrable _ _))
  refine hV.mem_of_tendsto (hG'.integral_hasStrictDerivAt 0 0).hasDerivAt.tendsto_slope
    (.of_forall fun s => ?_)
  rw [slope_def_module, hint, hint]
  exact V.smul_mem _ (V.sub_mem (V.sub_mem (hG s) (hG 0)) (V.sub_mem (hG 0) (hG 0)))

/-- Let `k` be a natural number, and let `g 0, g 1, …` be `C^k` functions `ℝ → ℝ` whose `k`-th
derivatives vanish everywhere. If `g j x` tends to `σ x` as `j → ∞` for every real `x`, then
`σ : ℝ → ℝ` is a polynomial function. -/
private theorem exists_polynomial_of_tendsto {k : ℕ} {g : ℕ → ℝ → ℝ} {σ : ℝ → ℝ}
    (hg : ∀ j, ContDiff ℝ k (g j)) (h0 : ∀ j x, iteratedDeriv k (g j) x = 0)
    (hlim : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 (σ x))) :
    ∃ p : Polynomial ℝ, ∀ x, σ x = p.eval x := by
  -- The span `S` of the monomials `x ^ i` with `i < k` is finite-dimensional, so it is closed under
  -- pointwise limits. By Taylor's theorem it contains every `g j`.
  let S : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range fun (i : Fin k) x => x ^ (i : ℕ))
  have : FiniteDimensional ℝ S := .span_of_finite ℝ (Set.finite_range _)
  have hS (j) : g j ∈ S := by
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2
      ⟨fun i => iteratedDeriv i (g j) 0 / (i : ℕ).factorial, funext fun x => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rcases k with _ | n
    · simpa using (h0 j x).symm
    rcases eq_or_ne x 0 with rfl | hx
    · simp [Fin.sum_univ_succ]
    obtain ⟨y, -, hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hx.symm
      (hg j).contDiffOn
    rw [h0, zero_mul, zero_div, sub_eq_zero, taylor_within_apply, Finset.sum_range] at hy
    rw [hy]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx.symm)
      ((hg j).of_le (by exact_mod_cast i.isLt.le)).contDiffAt Set.left_mem_uIcc, sub_zero,
      smul_eq_mul]
    ring
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (S.isClosed_of_finiteDimensional.mem_of_tendsto (tendsto_pi_nhds.2 hlim) (.of_forall hS))
  exact ⟨∑ i : Fin k, .C (c i) * .X ^ (i : ℕ), fun x => by simp [← hc, Polynomial.eval_finsetSum]⟩

/-- Let `X` be compact, let `F` be a real vector space, and let `L : F → C(X, ℝ)` be a linear map
whose range contains the constant function `1` and separates the points of `X`. If `σ : ℝ → ℝ` is
continuous and is not a polynomial function, then the functions `σ ∘ L u`, for `u : F`, span a
dense subspace of `C(X, ℝ)`. -/
private theorem dense_span_comp (L : F →ₗ[ℝ] C(X, ℝ)) {e : F} (he : L e = 1)
    (hL : ∀ x y, x ≠ y → ∃ u, L u x ≠ L u y) {σ : C(ℝ, ℝ)}
    (hσ : ¬ ∃ p : Polynomial ℝ, ∀ x, σ x = p.eval x) :
    Dense (Submodule.span ℝ (Set.range fun u => σ.comp (L u)) : Set C(X, ℝ)) := by
  let V := (Submodule.span ℝ (Set.range fun u => σ.comp (L u))).topologicalClosure
  have hV : IsClosed (V : Set C(X, ℝ)) := Submodule.isClosed_topologicalClosure _
  -- The convolutions `g j` of `σ` with normalised bump functions are smooth and tend to `σ`
  -- pointwise. Let `D j k` be the `k`-th derivative of `g j`.
  let φ : ℕ → ContDiffBump (0 : ℝ) := fun j =>
    ⟨1 / ((j : ℝ) + 2), 1 / ((j : ℝ) + 1), by positivity,
      one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  let g (j : ℕ) : ℝ → ℝ := (φ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ] σ
  have hg (j) : ContDiff ℝ ∞ (g j) :=
    (φ j).hasCompactSupport_normed.contDiff_convolution_left _ (φ j).contDiff_normed
      σ.continuous.locallyIntegrable
  let D (j k : ℕ) : C(ℝ, ℝ) :=
    ⟨iteratedDeriv k (g j), (hg j).continuous_iteratedDeriv k (by exact_mod_cast le_top)⟩
  have hD (j k : ℕ) (t : ℝ) : HasDerivAt (D j k) (D j (k + 1) t) t := by
    simpa [D, iteratedDeriv_succ] using ((hg j).differentiable_iteratedDeriv k
      (by exact_mod_cast WithTop.coe_lt_top k) t).hasDerivAt
  -- `g j ∘ L u` is an integral of multiples of the functions `σ ∘ L (u - s • e)`, so it is in `V`.
  have h0 (j : ℕ) (u : F) : (D j 0).comp (L u) ∈ V := by
    have h := integral_mem hV (G := fun s => (φ j).normed volume s • σ.comp (L (u - s • e)))
      fun s => V.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩))
    convert h using 1
    ext x
    rw [ContinuousMap.integral_apply]
    · simp [D, g, convolution_def, he]
    · refine Continuous.integrable_of_hasCompactSupport ?_
        (φ j).hasCompactSupport_normed.smul_right
      simp only [map_sub, map_smul]
      exact (φ j).continuous_normed.smul (by fun_prop)
  -- If `m` is a product of `k` functions `L v`, then differentiating `k` times in `u`, in the
  -- directions `v`, shows that `(D j k ∘ L u) * m` is in `V`.
  have hDV {m : C(X, ℝ)} (hm : m ∈ Submonoid.closure (Set.range L)) :
      ∃ k, ∀ j u, (D j k).comp (L u) * m ∈ V := by
    induction hm using Submonoid.closure_induction_left with
    | one => exact ⟨0, by simpa using h0⟩
    | mul_left _ hv m _ ih =>
      obtain ⟨v, rfl⟩ := hv
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, fun j u => ?_⟩
      have h := deriv_mem hV (G := fun s => (D j k).comp (L u + s • L v) * m)
        (G' := fun s => (D j (k + 1)).comp (L u + s • L v) * (L v * m))
        (fun s => by simpa using hk j (u + s • v)) (by fun_prop) fun x s => ?_
      · simpa using h
      · refine (((hD j k _).comp s (((hasDerivAt_id' s).mul_const (L v x)).const_add
          (L u x))).mul_const (m x)).congr_deriv ?_
        rw [one_mul, mul_assoc]
        rfl
  -- At `u = b • e` the first factor is the constant `D j k b`. These constants are not all zero,
  -- since otherwise `σ` would be a polynomial function. So `m` is in `V`.
  have hLV (m) (hm : m ∈ Submonoid.closure (Set.range L)) : m ∈ V := by
    obtain ⟨k, hk⟩ := hDV hm
    by_cases hz : ∀ j b, D j k b = 0
    · exact absurd (exists_polynomial_of_tendsto (fun j => (hg j).of_le (by exact_mod_cast le_top))
        hz fun x => ContDiffBump.convolution_tendsto_right_of_continuous
          tendsto_one_div_add_atTop_nhds_zero_nat σ.continuous x) hσ
    · push Not at hz
      obtain ⟨j, b, hb⟩ := hz
      convert V.smul_mem (D j k b)⁻¹ (hk j (b • e)) using 1
      ext x
      simp [he, hb]
  -- These products span the algebra generated by the range of `L`, which is dense by the
  -- Stone–Weierstrass theorem.
  have hle : Subalgebra.toSubmodule (Algebra.adjoin ℝ (Set.range L)) ≤ V :=
    (Algebra.adjoin_eq_span ℝ _).trans_le (Submodule.span_le.2 hLV)
  have hsep : (Algebra.adjoin ℝ (Set.range L)).SeparatesPoints := fun x y hxy =>
    have ⟨u, hu⟩ := hL x y hxy
    ⟨_, ⟨L u, Algebra.subset_adjoin ⟨u, rfl⟩, rfl⟩, hu⟩
  exact fun f => closure_minimal hle hV
    (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ hsep f)

end MetaMathlibExt.UniversalApprox

namespace MetaMathlibExt

/-- **Universal approximation theorem.** Let $n$ be a natural number, let $\mathbb{R}^n$ carry its
standard inner product $\langle \cdot, \cdot \rangle$, let $K \subseteq \mathbb{R}^n$ be compact,
and let $\sigma : \mathbb{R} \to \mathbb{R}$ be continuous and not a polynomial, that is, there is
no real polynomial $p$ with $\sigma(x) = p(x)$ for all real $x$. Then for every function
$f : \mathbb{R}^n \to \mathbb{R}$ that is continuous on $K$ and every $\varepsilon > 0$ there exist
$m \in \mathbb{N}$, real numbers $c_1, \dots, c_m$ and $b_1, \dots, b_m$, and vectors
$w_1, \dots, w_m \in \mathbb{R}^n$ such that
$\left| f(x) - \sum_{i=1}^{m} c_i \, \sigma(\langle w_i, x \rangle + b_i) \right| < \varepsilon$
for every $x \in K$.

In words: single-hidden-layer feedforward networks with a continuous, non-polynomial activation
approximate every continuous function uniformly on every compact set.

Proves `Wanted` entry `universal_approximation`.

Source: `universal-approximation-s1` from
https://en.wikipedia.org/wiki/Universal_approximation_theorem; the continuous-activation case of
M. Leshno, V. Ya. Lin, A. Pinkus and S. Schocken, *Multilayer feedforward networks with a
nonpolynomial activation function can approximate any function*, Neural Networks 6(6) (1993),
861–867, doi:10.1016/S0893-6080(05)80131-5, which allows any locally bounded, piecewise
continuous activation that is not almost everywhere equal to a polynomial; for continuous
activations this is the same as the pointwise non-polynomial hypothesis.
-/
theorem universal_approximation :
    ∀ {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (_hK : IsCompact K)
      {σ : ℝ → ℝ} (_hσ : Continuous σ)
      (_hnp : ¬ ∃ p : Polynomial ℝ, ∀ x, σ x = p.eval x)
      {f : EuclideanSpace ℝ (Fin n) → ℝ} (_hf : ContinuousOn f K)
      {ε : ℝ} (_hε : 0 < ε),
      ∃ (m : ℕ) (c : Fin m → ℝ) (W : Fin m → EuclideanSpace ℝ (Fin n))
        (b : Fin m → ℝ),
        ∀ x ∈ K, |f x - ∑ i, c i * σ (@inner ℝ _ _ (W i) x + b i)| < ε := by
  intro n K hK σ hσ hnp f hf ε hε
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  -- The functions `x ↦ ⟪w, x⟫ + b` on `K` form the range of a linear map `L`. The range contains
  -- the constant `1 = L (0, 1)`, and `L (x - y, 0)` separates `x` from `y`.
  let L : EuclideanSpace ℝ (Fin n) × ℝ →ₗ[ℝ] C(K, ℝ) :=
    { toFun := fun p => ⟨fun x => inner ℝ p.1 x.val + p.2, by fun_prop⟩
      map_add' := fun p q => by ext; simp [inner_add_left, add_add_add_comm]
      map_smul' := fun c p => by ext; simp [real_inner_smul_left, mul_add] }
  have hL (x y : K) (hxy : x ≠ y) : ∃ u, L u x ≠ L u y := by
    refine ⟨(x.val - y.val, 0), fun h => hxy (Subtype.ext (sub_eq_zero.1 ?_))⟩
    rw [← inner_self_eq_zero (𝕜 := ℝ), inner_sub_right, sub_eq_zero]
    simpa [L] using h
  obtain ⟨g, hg, hgf⟩ := (UniversalApprox.dense_span_comp L (e := (0, 1)) (by ext; simp [L]) hL
    (σ := ⟨σ, hσ⟩) hnp).exists_dist_lt ⟨K.domRestrict f, hf.domRestrict⟩ hε
  obtain ⟨m, c, p, rfl⟩ := Submodule.mem_span_set'.1 hg
  choose q hq using fun i => (p i).property
  refine ⟨m, c, fun i => (q i).1, fun i => (q i).2, fun x hx => ?_⟩
  have h := (ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : K)).trans_lt hgf
  rw [Real.dist_eq] at h
  simpa [← hq, L, ContinuousMap.sum_apply] using h

end MetaMathlibExt
end
