/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Analysis.Calculus.HigherPartials
public import MathlibExt.Analysis.Fourier.HalfSpaceLaplaceDecayEstimate
public import MathlibExt.Analysis.PDE.HarmonicDecay

/-!
# The Laplace equation in cylindrical coordinates

Let $u$ be a $C^2$ function on an open subset $\Omega$ of $\mathbb R^3$. On an open patch of
cylindrical coordinates $(r,\theta,z)$ with $r>0$ whose image lies in $\Omega$, the function
$v(r,\theta,z)=u(r\cos\theta,r\sin\theta,z)$ satisfies
$v_{rr}+r^{-1}v_r+r^{-2}v_{\theta\theta}+v_{zz}=0$ if and only if $u_{xx}+u_{yy}+u_{zz}=0$ on the
image.

## References

* J. Kinnunen, *Partial Differential Equations*, Aalto University, 2025, §4.14 (not read;
  unverified).
-/

@[expose] public section

namespace WantedExt.Analysis.PotentialTheory

open MathlibExt.Analysis.AMR22Problem3027Wanted (IsHarmonicOn)
open MathlibExt.Analysis.Fourier.HalfSpaceLaplaceDecayEstimateWanted (R3)
open MetaMathlibExt (partialDeriv)
open scoped Topology

-- The first two derivatives at `0` of `u ∘ c`, for a function `u` that is `C²` on an open set `Ω`
-- and a twice differentiable curve `c` with `c 0` in `Ω`.
private theorem deriv_deriv_comp {Ω : Set R3} (hΩ : IsOpen Ω) {u : R3 → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) {c c' : ℝ → R3} {c'' : R3}
    (hc : ∀ t, HasDerivAt c (c' t) t) (hc' : HasDerivAt c' c'' 0) (h₀ : c 0 ∈ Ω) :
    deriv (fun t => u (c t)) 0 = fderiv ℝ u (c 0) (c' 0) ∧
      deriv (deriv fun t => u (c t)) 0 =
        fderiv ℝ (fderiv ℝ u) (c 0) (c' 0) (c' 0) + fderiv ℝ u (c 0) c'' := by
  have hu' (x : R3) (hx : x ∈ Ω) : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hx)
  have h₁ (t : ℝ) (ht : c t ∈ Ω) :
      HasDerivAt (fun t => u (c t)) (fderiv ℝ u (c t) (c' t)) t :=
    ((hu' _ ht).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t (hc t)
  have hev : deriv (fun t => u (c t)) =ᶠ[𝓝 0] fun t => fderiv ℝ u (c t) (c' t) := by
    filter_upwards [(hc 0).continuousAt.preimage_mem_nhds (hΩ.mem_nhds h₀)] with t ht
    exact (h₁ t ht).deriv
  have hd : DifferentiableAt ℝ (fderiv ℝ u) (c 0) :=
    ((hu' _ h₀).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine ⟨(h₁ 0 h₀).deriv, ?_⟩
  rw [hev.deriv_eq]
  exact ((hd.hasFDerivAt.comp_hasDerivAt 0 (hc 0)).clm_apply hc').deriv

-- Second derivatives along a coordinate axis, as derivatives of a function of one variable.
private theorem partialDeriv_partialDeriv_eq_deriv_deriv (v : (Fin 3 → ℝ) → ℝ) (i : Fin 3)
    (q : Fin 3 → ℝ) : partialDeriv (partialDeriv v i) i q =
      deriv (deriv fun t : ℝ => v (q + t • Pi.single i (1 : ℝ))) 0 := by
  have h (s : ℝ) : partialDeriv v i (q + s • Pi.single i (1 : ℝ)) =
      deriv (fun t : ℝ => v (q + t • Pi.single i (1 : ℝ))) s := by
    have h := deriv_comp_const_add (fun t : ℝ => v (q + t • Pi.single i (1 : ℝ))) s 0
    rw [add_zero] at h
    rw [← h, MetaMathlibExt.partialDeriv_spec]
    simp only [add_assoc, ← add_smul]
  rw [MetaMathlibExt.partialDeriv_spec]
  simp only [h]

private theorem hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun t => (!₂[f t, g t, h t] : R3)) !₂[f', g', h'] t := by
  have hφ : HasDerivAt (fun t => ![f t, g t, h t]) ![f', g', h'] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] R3).hasFDerivAt.comp_hasDerivAt
    t hφ

-- The Laplacian of `u` at `Φ q` in terms of the derivatives of `v = u ∘ Φ` at `q`, for `q` with
-- `0 < q 0` and `Φ q` in the open set `Ω` on which `u` is `C²`.
private theorem laplacian_eq {Ω : Set R3} (hΩ : IsOpen Ω) {u : R3 → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    {q : Fin 3 → ℝ} (hr : 0 < q 0) :
    let Φ : (Fin 3 → ℝ) → R3 := fun q =>
      !₂[q 0 * Real.cos (q 1), q 0 * Real.sin (q 1), q 2]
    let v : (Fin 3 → ℝ) → ℝ := fun q => u (Φ q)
    Φ q ∈ Ω → partialDeriv (partialDeriv v 0) 0 q + (q 0)⁻¹ * partialDeriv v 0 q +
        (q 0 ^ 2)⁻¹ * partialDeriv (partialDeriv v 1) 1 q + partialDeriv (partialDeriv v 2) 2 q =
      ∑ i : Fin 3, iteratedFDeriv ℝ 2 u (Φ q)
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] := by
  intro Φ v hq
  obtain ⟨r, θ, z, rfl⟩ : ∃ r θ z, q = ![r, θ, z] :=
    ⟨q 0, q 1, q 2, by funext i; fin_cases i <;> rfl⟩
  have hr : 0 < r := hr
  have hid := hasDerivAt_id (𝕜 := ℝ)
  have hΦ : Φ ![r, θ, z] = !₂[r * Real.cos θ, r * Real.sin θ, z] := rfl
  rw [hΦ] at hq ⊢
  -- The three coordinate curves through the point.
  have h₀ := deriv_deriv_comp hΩ hu
    (c := fun t => !₂[(r + t) * Real.cos θ, (r + t) * Real.sin θ, z])
    (c' := fun _ => !₂[1 * Real.cos θ, 1 * Real.sin θ, 0]) (c'' := 0)
    (fun t => hasDerivAt_vec (((hid t).const_add r).mul_const _) (((hid t).const_add r).mul_const _)
      (hasDerivAt_const t z)) (hasDerivAt_const 0 _) (by simpa using hq)
  have h₁ := deriv_deriv_comp hΩ hu
    (c := fun t => !₂[r * Real.cos (θ + t), r * Real.sin (θ + t), z])
    (c' := fun t => !₂[r * (-Real.sin (θ + t) * 1), r * (Real.cos (θ + t) * 1), 0])
    (c'' := !₂[r * (-(Real.cos (θ + 0) * 1) * 1), r * (-Real.sin (θ + 0) * 1 * 1), 0])
    (fun t => hasDerivAt_vec (((hid t).const_add θ).cos.const_mul r)
      (((hid t).const_add θ).sin.const_mul r) (hasDerivAt_const t z))
    (hasDerivAt_vec ((((hid 0).const_add θ).sin.neg.mul_const 1).const_mul r)
      ((((hid 0).const_add θ).cos.mul_const 1).const_mul r) (hasDerivAt_const 0 _))
    (by simpa using hq)
  have h₂ := deriv_deriv_comp hΩ hu
    (c := fun t => !₂[r * Real.cos θ, r * Real.sin θ, z + t])
    (c' := fun _ => !₂[0, 0, 1]) (c'' := 0)
    (fun t => hasDerivAt_vec (hasDerivAt_const t _) (hasDerivAt_const t _) ((hid t).const_add z))
    (hasDerivAt_const 0 _) (by simpa using hq)
  have e₀ : (fun t : ℝ => v (![r, θ, z] + t • Pi.single 0 (1 : ℝ))) = fun t =>
      u !₂[(r + t) * Real.cos θ, (r + t) * Real.sin θ, z] := by
    funext t
    exact congrArg v (by ext i; fin_cases i <;> simp :
      ![r, θ, z] + t • Pi.single 0 (1 : ℝ) = ![r + t, θ, z])
  have e₁ : (fun t : ℝ => v (![r, θ, z] + t • Pi.single 1 (1 : ℝ))) = fun t =>
      u !₂[r * Real.cos (θ + t), r * Real.sin (θ + t), z] := by
    funext t
    exact congrArg v (by ext i; fin_cases i <;> simp :
      ![r, θ, z] + t • Pi.single 1 (1 : ℝ) = ![r, θ + t, z])
  have e₂ : (fun t : ℝ => v (![r, θ, z] + t • Pi.single 2 (1 : ℝ))) = fun t =>
      u !₂[r * Real.cos θ, r * Real.sin θ, z + t] := by
    funext t
    exact congrArg v (by ext i; fin_cases i <;> simp :
      ![r, θ, z] + t • Pi.single 2 (1 : ℝ) = ![r, θ, z + t])
  rw [partialDeriv_partialDeriv_eq_deriv_deriv, partialDeriv_partialDeriv_eq_deriv_deriv,
    partialDeriv_partialDeriv_eq_deriv_deriv, MetaMathlibExt.partialDeriv_spec, e₀, e₁, e₂, h₀.2,
    h₀.1, h₁.2, h₂.2]
  simp only [add_zero, one_mul, mul_one, map_zero, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.sum_univ_three]
  set B := fderiv ℝ (fderiv ℝ u) !₂[r * Real.cos θ, r * Real.sin θ, z]
  set D := fderiv ℝ u !₂[r * Real.cos θ, r * Real.sin θ, z]
  have hvec (x y w : ℝ) : (!₂[x, y, w] : R3) = x • EuclideanSpace.single 0 (1 : ℝ) +
      y • EuclideanSpace.single 1 (1 : ℝ) + w • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  rw [hvec (Real.cos θ), hvec (r * -Real.sin θ), hvec (r * -Real.cos θ), hvec 0]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  have hs := Real.sin_sq_add_cos_sq θ
  have hr' := hr.ne'
  change _ + r⁻¹ * _ + (r ^ 2)⁻¹ * _ + _ = _
  field_simp
  linear_combination r ^ 2 * (B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
    B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)) * hs

/-- **Harmonic equation in cylindrical coordinates.** Let $\Omega\subseteq\mathbb R^3$ be open
and let $u:\mathbb R^3\to\mathbb R$ be $C^2$ on $\Omega$. Write points of the coordinate space
$\mathbb R^3$ as $(r,\theta,z)$, let $\Phi(r,\theta,z)=(r\cos\theta,\,r\sin\theta,\,z)$ and
$v=u\circ\Phi$. Let $U$ be an open coordinate patch on which $r>0$, with
$\Phi(U)\subseteq\Omega$. Then $u$ is harmonic on $\Phi(U)$ ($C^2$ there, with
$u_{xx}+u_{yy}+u_{zz}=0$ at every point of $\Phi(U)$) if and only if
$$v_{rr}+\frac1r v_r+\frac1{r^2}v_{\theta\theta}+v_{zz}=0$$
at every point of $U$.

Here $u_{xx}+u_{yy}+u_{zz}$ is the sum of the second iterated Fréchet derivative of $u$ on the
standard basis vectors, and the derivatives of $v$ are partial derivatives along the coordinate
axes $r$, $\theta$ and $z$. The angle $\theta$ ranges over all real numbers. The patch $U$ is
taken open; the equivalence holds point by point, so this openness is not needed.

Source: [J. Kinnunen, *Partial Differential Equations* (§4.14, cylindrical coordinates,
pp. 140–142)][kinnunen2025pde]. -/
theorem isHarmonicOn_image_iff_cylindrical
    (Ω : Set R3) (hΩ : IsOpen Ω) (u : R3 → ℝ) (hu : ContDiffOn ℝ 2 u Ω)
    (U : Set (Fin 3 → ℝ)) (_hU : IsOpen U) (hr : ∀ q ∈ U, 0 < q 0) :
    let Φ : (Fin 3 → ℝ) → R3 := fun q =>
      !₂[q 0 * Real.cos (q 1), q 0 * Real.sin (q 1), q 2]
    let v : (Fin 3 → ℝ) → ℝ := fun q => u (Φ q)
    Set.MapsTo Φ U Ω →
      (IsHarmonicOn (Φ '' U) u ↔
        ∀ q ∈ U,
          partialDeriv (partialDeriv v 0) 0 q + (q 0)⁻¹ * partialDeriv v 0 q +
            (q 0 ^ 2)⁻¹ * partialDeriv (partialDeriv v 1) 1 q +
            partialDeriv (partialDeriv v 2) 2 q = 0) := by
  intro Φ v hΦ
  constructor
  · rintro ⟨-, h⟩ q hq
    exact (laplacian_eq hΩ hu (hr q hq) (hΦ hq)).trans (h _ ⟨q, hq, rfl⟩)
  · refine fun h => ⟨hu.mono hΦ.image_subset, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (laplacian_eq hΩ hu (hr q hq) (hΦ hq)).symm.trans (h q hq)

end WantedExt.Analysis.PotentialTheory
