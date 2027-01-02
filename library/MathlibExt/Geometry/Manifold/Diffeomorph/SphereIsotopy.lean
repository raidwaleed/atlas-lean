/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
import MathlibExt.Geometry.Manifold.Diffeomorph.Internal.SphereFamilyIsotopy

@[expose] public section

/-!
# Isotopies of diffeomorphisms of the two-sphere

Let `S²` be the unit sphere of `EuclideanSpace ℝ (Fin 3)`.

* `Diffeomorph.exists_family_isotopy_linearIsometryEquiv_sphere_two`: a smooth family of
  diffeomorphisms of `S²` with smooth inverses, parametrized by a finite-dimensional real normed
  space, whose maps are the identity for all parameters outside a compact set is smoothly isotopic
  to a smooth family of linear isometries, through diffeomorphisms that are the identity for all
  parameters outside a common compact set.
* `Diffeomorph.exists_isotopy_linearIsometryEquiv_sphere_two`: every diffeomorphism of `S²` is
  smoothly isotopic to a linear isometry.

In both statements, the time of the isotopy runs through all real numbers.

## References

* [S. Smale, *Diffeomorphisms of the 2-sphere*, Proceedings of the American Mathematical Society 10
  (1959), 621–626][smale1959diffeomorphisms]
-/

noncomputable section

open scoped ContDiff Manifold
open Metric (sphere)
open Diffeomorph.Internal

namespace Diffeomorph

/-- The Euclidean space of dimension three. -/
local notation "E³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of the Euclidean space of dimension three. -/
local notation "S²" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- **Compactly supported smooth families of diffeomorphisms of the two-sphere are isotopic to
families of linear isometries.** Let $P$ be a finite-dimensional real normed space and let $S^2$ be
the Euclidean unit sphere in $\mathbb{R}^3$. Let $F, F' : P \times S^2 \to S^2$ be $C^\infty$ maps
such that, for every $p \in P$, the maps $F(p, \cdot)$ and $F'(p, \cdot)$ are inverse to each other,
and suppose that $F(p, \cdot)$ is the identity for all $p$ outside a compact subset of $P$. Then
there are linear isometries $A_p$ of $\mathbb{R}^3$, $p \in P$, such that $p \mapsto A_p$ is a
$C^\infty$ map to the space of linear endomorphisms of $\mathbb{R}^3$, and $C^\infty$ maps
$H, H' : \mathbb{R} \times P \times S^2 \to S^2$ such that, for all $t \in \mathbb{R}$ and
$p \in P$, the maps $H(t, p, \cdot)$ and $H'(t, p, \cdot)$ are inverse to each other,
$H(0, p, x) = A_p x$ and $H(1, p, x) = F(p, x)$ for all $p \in P$ and $x \in S^2$, and
$H(t, p, \cdot)$ is the identity for all $t \in \mathbb{R}$ and all $p$ outside one compact subset
of $P$.

Source: [S. Smale, *Diffeomorphisms of the 2-sphere*, Proceedings of the American Mathematical
Society 10 (1959), 621–626][smale1959diffeomorphisms]; this version for families is formalized
here. -/
theorem exists_family_isotopy_linearIsometryEquiv_sphere_two {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {F F' : P × S² → S²}
    (hF : ContMDiff (𝓘(ℝ, P).prod (𝓡 2)) (𝓡 2) ∞ F)
    (hF' : ContMDiff (𝓘(ℝ, P).prod (𝓡 2)) (𝓡 2) ∞ F')
    (h : ∀ p x, F (p, F' (p, x)) = x) (h' : ∀ p x, F' (p, F (p, x)) = x)
    (hc : ∃ K : Set P, IsCompact K ∧ ∀ p ∉ K, ∀ x, F (p, x) = x) :
    ∃ (A : P → E³ ≃ₗᵢ[ℝ] E³) (H H' : ℝ × P × S² → S²),
      ContDiff ℝ ∞ (fun p ↦ ((A p).toContinuousLinearEquiv : E³ →L[ℝ] E³)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, P).prod (𝓡 2))) (𝓡 2) ∞ H ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, P).prod (𝓡 2))) (𝓡 2) ∞ H' ∧
      (∀ t p x, H (t, p, H' (t, p, x)) = x) ∧ (∀ t p x, H' (t, p, H (t, p, x)) = x) ∧
      (∀ p x, (H (0, p, x) : E³) = A p x) ∧ (∀ p x, H (1, p, x) = F (p, x)) ∧
      ∃ K : Set P, IsCompact K ∧ ∀ t, ∀ p ∉ K, ∀ x, H (t, p, x) = x := by
  have : Fact (Module.finrank ℝ E³ = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨K, hK, hFK⟩ := hc
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  obtain ⟨A, H, H', hA, hH, hH', h1, h2, h3, h4, R, hHR⟩ :=
    exists_sphere_family_isotopy hF hF' h h' (R := C + 1) fun p x hp ↦
      hFK p (fun hpK ↦ by linarith [hC p hpK]) x
  have hι : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, P).prod (𝓡 2))) (𝓘(ℝ, ℝ × P).prod (𝓡 2)) ∞
      fun z : ℝ × P × S² ↦ ((z.1, z.2.1), z.2.2) :=
    (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  exact ⟨A, _, _, hA, hH.comp hι, hH'.comp hι, fun t p ↦ h1 (t, p), fun t p ↦ h2 (t, p), h3, h4,
    Metric.closedBall 0 R, isCompact_closedBall _ _, fun t p hp x ↦
      hHR t p x (by simpa using (not_le.mp (by simpa using hp)).le)⟩

/-- **Diffeomorphisms of the two-sphere are isotopic to linear isometries.** Let $S^2$ be the
Euclidean unit sphere in $\mathbb{R}^3$ and let $\varphi : S^2 \to S^2$ be a $C^\infty$
diffeomorphism. Then there are a linear isometry $A$ of $\mathbb{R}^3$ and $C^\infty$
diffeomorphisms $\Phi_t : S^2 \to S^2$, $t \in \mathbb{R}$, such that $\Phi_t(x)$ and
$\Phi_t^{-1}(x)$ are $C^\infty$ functions of $(t, x) \in \mathbb{R} \times S^2$, $\Phi_0(x) = A x$
for all $x \in S^2$, and $\Phi_1 = \varphi$.

Source: [S. Smale, *Diffeomorphisms of the 2-sphere*, Proceedings of the American Mathematical
Society 10 (1959), 621–626][smale1959diffeomorphisms]; formalized here. -/
theorem exists_isotopy_linearIsometryEquiv_sphere_two (φ : S² ≃ₘ⟮𝓡 2, 𝓡 2⟯ S²) :
    ∃ (A : E³ ≃ₗᵢ[ℝ] E³) (Φ : ℝ → S² ≃ₘ⟮𝓡 2, 𝓡 2⟯ S²),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × S² ↦ Φ z.1 z.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun z : ℝ × S² ↦ (Φ z.1).symm z.2) ∧
      (∀ x, (Φ 0 x : E³) = A x) ∧ Φ 1 = φ := by
  -- apply the theorem for families with a space of parameters that has only one point
  obtain ⟨A, H, H', -, hH, hH', h1, h2, h3, h4, -⟩ :=
    exists_family_isotopy_linearIsometryEquiv_sphere_two (P := Fin 0 → ℝ) (F := fun z ↦ φ z.2)
      (F' := fun z ↦ φ.symm z.2) (φ.contMDiff.comp contMDiff_snd)
      (φ.symm.contMDiff.comp contMDiff_snd) (fun _ x ↦ φ.apply_symm_apply x)
      (fun _ x ↦ φ.symm_apply_apply x)
      ⟨Set.univ, isCompact_univ, fun p hp ↦ (hp trivial).elim⟩
  have hι : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Fin 0 → ℝ).prod (𝓡 2))) ∞
      fun z : ℝ × S² ↦ (z.1, (0 : Fin 0 → ℝ), z.2) :=
    contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)
  have hs : ∀ {G : ℝ × S² → S²}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ G → ∀ t : ℝ,
      ContMDiff (𝓡 2) (𝓡 2) ∞ fun x ↦ G (t, x) := fun hG t ↦
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  let Φ : ℝ → S² ≃ₘ⟮𝓡 2, 𝓡 2⟯ S² := fun t ↦
    { toFun := fun x ↦ H (t, 0, x)
      invFun := fun x ↦ H' (t, 0, x)
      left_inv := h2 t 0
      right_inv := h1 t 0
      contMDiff_toFun := hs (hH.comp hι) t
      contMDiff_invFun := hs (hH'.comp hι) t }
  exact ⟨A 0, Φ, hH.comp hι, hH'.comp hι, h3 0, Diffeomorph.ext (h4 0)⟩

end Diffeomorph
