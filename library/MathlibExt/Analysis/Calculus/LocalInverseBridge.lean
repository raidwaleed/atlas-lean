/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Local injectivity from a nonsingular derivative

Mathlib's inverse function theorem already constructs a local inverse from a strict derivative
that is a continuous linear equivalence (`HasStrictFDerivAt.localInverse`, with
`HasStrictFDerivAt.eventually_left_inverse` and `HasStrictFDerivAt.eventually_right_inverse`).
That construction needs a complete domain. This file names the injectivity consequence, which
holds without completeness: such a map is injective on a neighbourhood of the base point. The
proof uses `HasStrictFDerivAt.approximates_deriv_on_nhds` and `ApproximatesLinearOn.injOn`
instead of the local inverse.

The second theorem is the `C¹` form on real normed spaces. It converts `C¹` hypotheses to strict
differentiability with `ContDiffAt.hasStrictFDerivAt` before applying the strict form. The third
is the immersion form: an injective derivative on a finite-dimensional domain has a continuous
left inverse, because its range is finite-dimensional and hence closed-complemented.

## Main results

* `exists_mem_nhds_injOn_of_hasStrictFDerivAt`: local injectivity from a nonsingular strict
  derivative; the complete case is a special case.
* `exists_mem_nhds_injOn_of_contDiffAt`: the real `C¹` form; the finite-dimensional case is a
  special case.
* `exists_mem_nhds_injOn_of_contDiffAt_injective`: the immersion form, with finite-dimensional
  domain and arbitrary real normed codomain.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MathlibExt.Analysis.Calculus.LocalInverseBridge

/-- **Local injectivity.** If `f` has a strict Fréchet derivative at `a` that is a continuous
linear equivalence `f' : E ≃L[𝕜] F`, then `f` is injective on a neighbourhood of `a`. Completeness
of `E` is not needed; the case of a complete `E`, where Mathlib's local inverse
`HasStrictFDerivAt.toOpenPartialHomeomorph` exists, is a special case. -/
theorem exists_mem_nhds_injOn_of_hasStrictFDerivAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {f' : E ≃L[𝕜] F} {a : E}
    (hf : HasStrictFDerivAt f (f' : E →L[𝕜] F) a) :
    ∃ s ∈ 𝓝 a, InjOn f s := by
  rcases f'.subsingleton_or_nnNorm_symm_pos with hE | hpos
  · exact ⟨univ, univ_mem, fun x _ y _ _ => Subsingleton.elim x y⟩
  · obtain ⟨s, hs, hfs⟩ := hf.approximates_deriv_on_nhds
      (c := ‖(f'.symm : F →L[𝕜] E)‖₊⁻¹ / 2) (Or.inr (half_pos (inv_pos.2 hpos)))
    exact ⟨s, hs, hfs.injOn (Or.inr (NNReal.half_lt_self (inv_pos.2 hpos).ne'))⟩

/-- **Local injectivity, `C¹` form.** Between real normed spaces, if `f` is `Cⁿ` at `a` for some
`n ≠ 0` and its derivative at `a` is a continuous linear equivalence, then `f` is injective on a
neighbourhood of `a`. The case of finite-dimensional spaces is a special case. -/
theorem exists_mem_nhds_injOn_of_contDiffAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E ≃L[ℝ] F} {a : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f a) (hf' : HasFDerivAt f (f' : E →L[ℝ] F) a) (hn : n ≠ 0) :
    ∃ s ∈ 𝓝 a, InjOn f s :=
  exists_mem_nhds_injOn_of_hasStrictFDerivAt (hf.hasStrictFDerivAt hf' hn)

/-- **Local injectivity from an injective derivative** (immersion form).
Let `E` be a finite-dimensional real normed space and `F` any real normed space. If
`f : E → F` is `Cⁿ` at `a` for some `n ≠ 0` and its derivative at `a` is injective,
then `f` is injective on a neighbourhood of `a`. The case of a finite-dimensional `F`
is a special case. -/
theorem exists_mem_nhds_injOn_of_contDiffAt_injective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {a : E} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f a) (hf' : HasFDerivAt f f' a) (hn : n ≠ 0)
    (hinj : Function.Injective f') :
    ∃ s ∈ 𝓝 a, InjOn f s := by
  -- The finite-dimensional range of `f'` is closed-complemented, by a projection `P`.
  obtain ⟨P, hP⟩ :=
    Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) (LinearMap.range (f' : E →ₗ[ℝ] F))
  let e : E ≃ₗ[ℝ] LinearMap.range (f' : E →ₗ[ℝ] F) := LinearEquiv.ofInjective _ hinj
  let G : F →L[ℝ] E :=
    (⟨e.symm.toLinearMap, LinearMap.continuous_of_finiteDimensional _⟩ :
      LinearMap.range (f' : E →ₗ[ℝ] F) →L[ℝ] E).comp P
  have hGf : G.comp f' = ContinuousLinearMap.id ℝ E := by
    ext x
    have h1 : P (f' x) = e x := hP (e x)
    change e.symm (P (f' x)) = x
    rw [h1, e.symm_apply_apply]
  have hcont : ContDiffAt ℝ n (fun x => G (f x)) a :=
    G.contDiff.contDiffAt.comp a hf
  have hderiv : HasFDerivAt (fun x => G (f x))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) a := by
    have h := G.hasFDerivAt.comp a hf'
    rw [hGf] at h
    exact h
  obtain ⟨s, hs, hinjs⟩ := exists_mem_nhds_injOn_of_contDiffAt hcont hderiv hn
  refine ⟨s, hs, fun x hx y hy hxy => hinjs hx hy ?_⟩
  change G (f x) = G (f y)
  rw [hxy]

end MathlibExt.Analysis.Calculus.LocalInverseBridge
