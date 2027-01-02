/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-!
# Bessel sequences and their analysis and synthesis operators

A family `e : ι → E` in an inner product space over `𝕜 = ℝ` or `ℂ` is a *Bessel sequence with
Bessel bound `B`* (`IsBesselSequence 𝕜 e B`) if `0 < B` and, for every `f : E`, the squares
`‖⟪e i, f⟫_𝕜‖ ^ 2` are summable with `∑' i, ‖⟪e i, f⟫_𝕜‖ ^ 2 ≤ B * ‖f‖ ^ 2`.

Mathlib's inner product `⟪x, y⟫_𝕜` is conjugate-linear in its *first* argument, so the
coefficient written `⟨f, e i⟩` under the convention "linear in the first argument" is
`⟪e i, f⟫_𝕜` here: it is linear in `f`. Its absolute value is the same under either convention.

Main results:

* `IsBesselSequence.analysis`: the analysis operator `f ↦ (⟪e i, f⟫_𝕜)_i` of a Bessel sequence, as
  a continuous linear map `E →L[𝕜] ℓ²(ι, 𝕜)`.
* `IsBesselSequence.analysis_synthesis`: for complete `E`, the analysis operator `C` satisfies
  `(C f) i = ⟪e i, f⟫_𝕜` and `‖C‖ ≤ √B`, its Hilbert adjoint `D = C†` (the synthesis operator)
  satisfies `HasSum (fun i => c i • e i) (D c)`, an unconditionally convergent series, for every
  `c ∈ ℓ²(ι, 𝕜)`, and `‖D‖ = ‖C‖`.
* `isBesselSequence_iff_exists_analysis`: for `0 < B`, `e` is a Bessel sequence with bound `B`
  if and only if `f ↦ (⟪e i, f⟫_𝕜)_i` is a continuous linear map into `ℓ²(ι, 𝕜)` of norm at
  most `√B`.
* `IsBesselSequence.of_hasSum`: conversely, if `∑ i, c i • e i` converges (unconditionally) for
  every `c ∈ ℓ²(ι, 𝕜)` with sum of norm at most `√B * ‖c‖`, and `0 < B`, then `e` is a Bessel
  sequence with bound `B`.

The index type `ι` is arbitrary: no countability is needed.

## References

* O. Christensen, *An Introduction to Frames and Riesz Bases*, 2nd ed., Birkhäuser, 2016,
  §3.2, Theorem 3.2.3 (not read; unverified).
* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, §5.1 (not
  read; unverified).
-/

open scoped InnerProductSpace ENNReal lp

namespace MathlibExt.Analysis.InnerProductSpace.BesselSequence

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable (𝕜) in
/-- **Bessel sequences and analysis–synthesis operators.** A family `e : ι → E` in an inner
product space over `𝕜 = ℝ` or `ℂ` is a *Bessel sequence with Bessel bound `B`* if `0 < B` and,
for every `f : E`, the family `‖⟪e i, f⟫_𝕜‖ ^ 2` is summable with
`∑' i, ‖⟪e i, f⟫_𝕜‖ ^ 2 ≤ B * ‖f‖ ^ 2`.

Mathlib's inner product is conjugate-linear in its first argument, so `⟪e i, f⟫_𝕜` is the
coefficient that is linear in `f`. The summability clause is part of the definition, so the
bound never refers to the value `0` that `tsum` gives a non-summable family. Neither
countability of the index type nor completeness of `E` is needed, and the empty index type gives
a Bessel sequence for every `B > 0`.

The analysis operator is `IsBesselSequence.analysis`. `IsBesselSequence.analysis_synthesis` gives,
for complete `E`, its norm bound and its adjoint, the synthesis operator;
`isBesselSequence_iff_exists_analysis` characterises Bessel sequences through the analysis
operator; and `IsBesselSequence.of_hasSum` derives the Bessel bound from a bounded synthesis
map. -/
def IsBesselSequence (e : ι → E) (B : ℝ) : Prop :=
  0 < B ∧ ∀ f : E, (Summable fun i => ‖⟪e i, f⟫_𝕜‖ ^ 2) ∧ ∑' i, ‖⟪e i, f⟫_𝕜‖ ^ 2 ≤ B * ‖f‖ ^ 2

/-- In `ℓ²`, the squared norms of the entries sum to the squared norm. -/
private theorem hasSum_norm_sq (c : ℓ²(ι, 𝕜)) : HasSum (fun i => ‖c i‖ ^ 2) (‖c‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
  simpa [Real.rpow_two] using h

namespace IsBesselSequence

variable {e : ι → E} {B : ℝ}

/-- The **analysis operator** of a Bessel sequence `e` with bound `B`: the continuous linear map
`E →L[𝕜] ℓ²(ι, 𝕜)` sending `f` to the coefficient sequence `(⟪e i, f⟫_𝕜)_i` (linear in `f`). It
is built with the operator-norm bound `√B`. -/
noncomputable def analysis (h : IsBesselSequence 𝕜 e B) : E →L[𝕜] ℓ²(ι, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun i => ⟪e i, f⟫_𝕜, by
        change Memℓp (fun i => ⟪e i, f⟫_𝕜) 2
        rw [memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        simpa [Real.rpow_two] using (h.2 f).1⟩
      map_add' := fun f g => by
        ext i
        exact inner_add_right _ _ _
      map_smul' := fun a f => by
        ext i
        exact inner_smul_right _ _ _ }
    (Real.sqrt B) fun f => by
      have key : ∀ c : ℓ²(ι, 𝕜), (∀ i, c i = ⟪e i, f⟫_𝕜) → ‖c‖ ≤ Real.sqrt B * ‖f‖ := by
        intro c hc
        have hs := lp.hasSum_norm (p := 2) (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal) c
        simp only [show (2 : ℝ≥0∞).toReal = 2 by simp, Real.rpow_two, hc] at hs
        refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
        rw [mul_pow, Real.sq_sqrt h.1.le, ← hs.tsum_eq]
        exact (h.2 f).2
      exact key _ fun i => rfl

@[simp]
theorem analysis_apply (h : IsBesselSequence 𝕜 e B) (f : E) (i : ι) :
    h.analysis f i = ⟪e i, f⟫_𝕜 :=
  rfl

/-- The adjoint of the analysis operator sends the `i`-th unit sequence, scaled by `a`, to
`a • e i`. -/
private theorem adjoint_analysis_single [CompleteSpace E] (h : IsBesselSequence 𝕜 e B)
    [DecidableEq ι] (i : ι) (a : 𝕜) :
    ContinuousLinearMap.adjoint h.analysis (lp.single 2 i a) = a • e i := by
  refine ext_inner_right 𝕜 fun f => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left, analysis_apply,
    inner_smul_left, RCLike.inner_apply']

/-- **Analysis and synthesis operators of a Bessel sequence.** Let `e : ι → E` be a Bessel
sequence with bound `B` (so `0 < B`) in a complete inner product space (a Hilbert space) `E`
over `𝕜 = ℝ` or `ℂ`, and let `C = h.analysis : E →L[𝕜] ℓ²(ι, 𝕜)` be its analysis operator. Then

* `(C f) i = ⟪e i, f⟫_𝕜` for all `f` and `i`, and `‖C‖ ≤ √B`;
* for every `c ∈ ℓ²(ι, 𝕜)`, the series `∑ i, c i • e i` converges unconditionally (`HasSum`,
  convergence along the finite subsets of `ι`) to `D c`, where `D = C†` is the Hilbert adjoint
  of `C` (the synthesis operator);
* `‖D‖ = ‖C‖`. -/
theorem analysis_synthesis [CompleteSpace E] (h : IsBesselSequence 𝕜 e B) :
    (∀ f i, h.analysis f i = ⟪e i, f⟫_𝕜) ∧ ‖h.analysis‖ ≤ Real.sqrt B ∧
      (∀ c : ℓ²(ι, 𝕜),
        HasSum (fun i => c i • e i) (ContinuousLinearMap.adjoint h.analysis c)) ∧
      ‖ContinuousLinearMap.adjoint h.analysis‖ = ‖h.analysis‖ := by
  classical
  refine ⟨fun f i => rfl, ?_, fun c => ?_, LinearIsometryEquiv.norm_map _ _⟩
  · exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg B) _
  · have hs := (lp.hasSum_single (p := 2) (by simp) c).mapL
      (ContinuousLinearMap.adjoint h.analysis)
    simpa only [adjoint_analysis_single h] using hs

end IsBesselSequence

/-- **Bessel sequences via the analysis operator.** For `0 < B`, a family `e : ι → E` is a Bessel
sequence with bound `B` if and only if there is a continuous linear map
`C : E →L[𝕜] ℓ²(ι, 𝕜)` with `(C f) i = ⟪e i, f⟫_𝕜` for all `f` and `i` and `‖C‖ ≤ √B`. No
completeness of `E` is needed. -/
theorem isBesselSequence_iff_exists_analysis {e : ι → E} {B : ℝ} (hB : 0 < B) :
    IsBesselSequence 𝕜 e B ↔
      ∃ C : E →L[𝕜] ℓ²(ι, 𝕜), (∀ f i, C f i = ⟪e i, f⟫_𝕜) ∧ ‖C‖ ≤ Real.sqrt B := by
  refine ⟨fun h => ⟨h.analysis, fun f i => rfl,
    LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg B) _⟩, ?_⟩
  rintro ⟨C, hC, hCB⟩
  refine ⟨hB, fun f => ?_⟩
  have hs := hasSum_norm_sq (C f)
  simp only [hC] at hs
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  calc ‖C f‖ ^ 2 ≤ (Real.sqrt B * ‖f‖) ^ 2 := by
        gcongr
        exact (C.le_opNorm f).trans (by gcongr)
    _ = B * ‖f‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB.le]

/-- **Bessel sequences from a bounded synthesis map.** Let `0 < B` and `e : ι → E`. If for every
`c ∈ ℓ²(ι, 𝕜)` the series `∑ i, c i • e i` converges unconditionally (`HasSum`) to some `x` with
`‖x‖ ≤ √B * ‖c‖`, then `e` is a Bessel sequence with bound `B`. No completeness of `E` is
needed. -/
theorem IsBesselSequence.of_hasSum {e : ι → E} {B : ℝ} (hB : 0 < B)
    (h : ∀ c : ℓ²(ι, 𝕜), ∃ x : E, HasSum (fun i => c i • e i) x ∧
      ‖x‖ ≤ Real.sqrt B * ‖c‖) :
    IsBesselSequence 𝕜 e B := by
  classical
  refine ⟨hB, fun f => ?_⟩
  have key : ∀ s : Finset ι, ∑ i ∈ s, ‖⟪e i, f⟫_𝕜‖ ^ 2 ≤ B * ‖f‖ ^ 2 := by
    intro s
    set c : ℓ²(ι, 𝕜) := ∑ i ∈ s, lp.single 2 i ⟪e i, f⟫_𝕜
    have hcapp : ∀ j, c j = if j ∈ s then ⟪e j, f⟫_𝕜 else 0 := fun j => by
      simp only [c, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single]
    obtain ⟨x, hx, hxn⟩ := h c
    have hx' : HasSum (fun j => c j • e j) (∑ i ∈ s, ⟪e i, f⟫_𝕜 • e i) := by
      have h0 : ∀ j ∉ s, c j • e j = 0 := fun j hj => by simp [hcapp, hj]
      have h1 : HasSum (fun j => c j • e j) (∑ j ∈ s, c j • e j) :=
        hasSum_sum_of_ne_finset_zero h0
      rwa [show ∑ j ∈ s, c j • e j = ∑ j ∈ s, ⟪e j, f⟫_𝕜 • e j from
        Finset.sum_congr rfl fun j hj => by simp [hcapp, hj]] at h1
    have hxeq : x = ∑ i ∈ s, ⟪e i, f⟫_𝕜 • e i := hx.unique hx'
    set S := ∑ i ∈ s, ‖⟪e i, f⟫_𝕜‖ ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
    have hcn : ‖c‖ = Real.sqrt S := by
      have h2 : ‖c‖ ^ 2 = S := by
        have := lp.norm_sum_single (p := 2) (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          (fun i => ⟪e i, f⟫_𝕜) s
        simpa only [show (2 : ℝ≥0∞).toReal = 2 by simp, Real.rpow_two] using this
      rw [← h2, Real.sqrt_sq (norm_nonneg _)]
    have hinner : ⟪x, f⟫_𝕜 = (S : 𝕜) := by
      rw [hxeq, sum_inner, hS, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, RCLike.conj_mul, RCLike.ofReal_pow]
    have hle : S ≤ Real.sqrt B * Real.sqrt S * ‖f‖ := by
      have h1 := norm_inner_le_norm (𝕜 := 𝕜) x f
      rw [hinner, RCLike.norm_ofReal, abs_of_nonneg hS0] at h1
      calc S ≤ ‖x‖ * ‖f‖ := h1
        _ ≤ Real.sqrt B * ‖c‖ * ‖f‖ := by gcongr
        _ = Real.sqrt B * Real.sqrt S * ‖f‖ := by rw [hcn]
    -- From `t ^ 2 ≤ k * t` with `t = √S ≥ 0` and `k = √B * ‖f‖ ≥ 0`, deduce `t ≤ k`.
    set t := Real.sqrt S
    set k := Real.sqrt B * ‖f‖
    have ht : 0 ≤ t := Real.sqrt_nonneg S
    have hk : 0 ≤ k := by positivity
    have htS : t ^ 2 = S := Real.sq_sqrt hS0
    have htk : t ≤ k := by
      by_contra hlt
      have hkt := not_le.mp hlt
      nlinarith
    calc S = t ^ 2 := htS.symm
      _ ≤ k ^ 2 := by gcongr
      _ = B * ‖f‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hB.le]
  have hnn : 0 ≤ fun i => ‖⟪e i, f⟫_𝕜‖ ^ 2 := fun i => by positivity
  exact ⟨summable_of_sum_le hnn key, Real.tsum_le_of_sum_le hnn key⟩

end MathlibExt.Analysis.InnerProductSpace.BesselSequence
