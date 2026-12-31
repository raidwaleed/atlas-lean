/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
import MathlibExt.Geometry.Manifold.Diffeomorph.Internal.PlanarIsotopy

@[expose] public section

/-!
# Isotopies of compactly supported diffeomorphisms of the plane

Let `E` be a two-dimensional real normed space.

* `Diffeomorph.exists_family_isotopy_of_finrank_eq_two`: a smooth family of diffeomorphisms of `E`
  with smooth inverses, parametrized by a finite-dimensional real normed space `P`, that is the
  identity outside a compact subset of `P × E` is smoothly isotopic to the constant family of
  identity maps, through such families with a common compact set.
* `Diffeomorph.exists_isotopy_refl_of_finrank_eq_two`: a diffeomorphism of `E` that is the identity
  outside a compact set is smoothly isotopic to the identity, through diffeomorphisms that are the
  identity outside a common compact set.

In both statements, the time of the isotopy runs through all real numbers.

## References

* [S. Smale, *Diffeomorphisms of the 2-sphere*, Proceedings of the American Mathematical Society 10
  (1959), 621–626][smale1959diffeomorphisms]
-/

noncomputable section

open scoped ContDiff Manifold
open Diffeomorph.Internal

namespace Diffeomorph

/-- **Compactly supported smooth families of diffeomorphisms of the plane are isotopic to the
identity.** Let $P$ be a finite-dimensional real normed space and let $E$ be a real normed space of
dimension two. Let $f, f' : P \times E \to E$ be $C^\infty$ maps such that, for every $p \in P$, the
maps $f(p, \cdot)$ and $f'(p, \cdot)$ are inverse to each other, and suppose that $f(p, x) = x$ for
all $(p, x)$ outside a compact subset of $P \times E$. Then there are $C^\infty$ maps
$H, H' : \mathbb{R} \times P \times E \to E$ such that, for all $t \in \mathbb{R}$ and $p \in P$,
the maps $H(t, p, \cdot)$ and $H'(t, p, \cdot)$ are inverse to each other, $H(0, p, x) = x$ and
$H(1, p, x) = f(p, x)$ for all $p \in P$ and $x \in E$, and $H(t, p, x) = x$ for all
$t \in \mathbb{R}$ and all $(p, x)$ outside one compact subset of $P \times E$.

Source: [S. Smale, *Diffeomorphisms of the 2-sphere*, Proceedings of the American Mathematical
Society 10 (1959), 621–626][smale1959diffeomorphisms]; this version for families is formalized
here. -/
theorem exists_family_isotopy_of_finrank_eq_two {P E : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Module.finrank ℝ E = 2) {f f' : P × E → E} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f')
    (h : ∀ p x, f (p, f' (p, x)) = x) (h' : ∀ p x, f' (p, f (p, x)) = x)
    (hc : ∃ K : Set (P × E), IsCompact K ∧ ∀ z ∉ K, f z = z.2) :
    ∃ H H' : ℝ × P × E → E, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H' ∧
      (∀ t p x, H (t, p, H' (t, p, x)) = x) ∧ (∀ t p x, H' (t, p, H (t, p, x)) = x) ∧
      (∀ p x, H (0, p, x) = x) ∧ (∀ p x, H (1, p, x) = f (p, x)) ∧
      ∃ K : Set (P × E), IsCompact K ∧ ∀ t, ∀ z ∉ K, H (t, z) = z.2 := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hE]; exact two_pos)
  -- read the family in coordinates
  let e : E ≃L[ℝ] ℝ × ℝ := .ofFinrankEq (by rw [hE, Module.finrank_prod, Module.finrank_self])
  let u : (P × E) ≃L[ℝ] P × (ℝ × ℝ) := (ContinuousLinearEquiv.refl ℝ P).prodCongr e
  have hu : ∀ p v, u.symm (p, v) = (p, e.symm v) := fun p v ↦ rfl
  obtain ⟨K, hK, hfK⟩ := hc
  obtain ⟨C, hC⟩ := (hK.image u.continuous).isBounded.exists_norm_le
  obtain ⟨G, G', hG, hG', h1, h2, h3, h4, R, hR⟩ := exists_planar_family_isotopy
    (f := fun z ↦ e (f (u.symm z))) (f' := fun z ↦ e (f' (u.symm z))) (R := |C| + 1)
    (e.contDiff.comp (hf.comp u.symm.contDiff)) (e.contDiff.comp (hf'.comp u.symm.contDiff))
    (fun p v ↦ by simp [hu, h]) (fun p v ↦ by simp [hu, h']) (by positivity) fun z hz ↦ by
      have hz' : u.symm z ∉ K := fun hz' ↦ by
        have := hC _ ⟨_, hz', u.apply_symm_apply z⟩
        linarith [le_abs_self C]
      rw [hfK _ hz', hu z.1 z.2, e.apply_symm_apply]
  refine ⟨fun r ↦ e.symm (G (r.1, r.2.1, e r.2.2)), fun r ↦ e.symm (G' (r.1, r.2.1, e r.2.2)),
    e.symm.contDiff.comp (hG.comp (contDiff_fst.prodMk (u.contDiff.comp contDiff_snd))),
    e.symm.contDiff.comp (hG'.comp (contDiff_fst.prodMk (u.contDiff.comp contDiff_snd))),
    fun t p x ↦ by simp [h1], fun t p x ↦ by simp [h2], fun p x ↦ by simp [h3],
    fun p x ↦ by simp [h4, hu], u.symm '' Metric.closedBall 0 R,
    (isCompact_closedBall _ _).image u.symm.continuous, fun t z hz ↦ ?_⟩
  have hz' : R ≤ ‖u z‖ := by
    by_contra hlt
    exact hz ⟨u z, by simpa using (not_le.mp hlt).le, u.symm_apply_apply z⟩
  exact (congrArg e.symm (hR t (u z) hz')).trans (e.symm_apply_apply z.2)

/-- **Compactly supported diffeomorphisms of the plane are isotopic to the identity.** Let $E$ be a
real normed space of dimension two and let $\varphi : E \to E$ be a $C^\infty$ diffeomorphism that
is the identity outside a compact set. Then there are $C^\infty$ diffeomorphisms
$\Phi_t : E \to E$, $t \in \mathbb{R}$, such that $\Phi_t(x)$ and $\Phi_t^{-1}(x)$ are $C^\infty$
functions of $(t, x) \in \mathbb{R} \times E$, $\Phi_0$ is the identity, $\Phi_1 = \varphi$, and all
$\Phi_t$ are the identity outside one compact set.

Source: [S. Smale, *Diffeomorphisms of the 2-sphere*, Proceedings of the American Mathematical
Society 10 (1959), 621–626][smale1959diffeomorphisms]; formalized here. -/
theorem exists_isotopy_refl_of_finrank_eq_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Module.finrank ℝ E = 2) (φ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (hφ : ∃ K : Set E, IsCompact K ∧ ∀ x ∉ K, φ x = x) :
    ∃ Φ : ℝ → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ContDiff ℝ ∞ (fun z : ℝ × E ↦ Φ z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × E ↦ (Φ z.1).symm z.2) ∧ Φ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧
      Φ 1 = φ ∧ ∃ K : Set E, IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ t x = x := by
  obtain ⟨K, hK, hφK⟩ := hφ
  -- apply the theorem for families with a space of parameters that has only one point
  obtain ⟨H, H', hH, hH', h1, h2, h3, h4, C, hC, hHC⟩ :=
    exists_family_isotopy_of_finrank_eq_two (P := Fin 0 → ℝ) hE (f := fun z ↦ φ z.2)
      (f' := fun z ↦ φ.symm z.2) (φ.contDiff.comp contDiff_snd) (φ.symm.contDiff.comp contDiff_snd)
      (fun _ x ↦ φ.apply_symm_apply x) (fun _ x ↦ φ.symm_apply_apply x)
      ⟨Set.univ ×ˢ K, isCompact_univ.prod hK, fun z hz ↦ hφK z.2 fun h ↦ hz ⟨trivial, h⟩⟩
  have hs : ∀ {G : ℝ × (Fin 0 → ℝ) × E → E}, ContDiff ℝ ∞ G → ∀ t : ℝ,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun x ↦ G (t, 0, x) := fun hG t ↦
    (hG.comp (by fun_prop)).contMDiff
  let Φ : ℝ → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun t ↦
    { toFun := fun x ↦ H (t, 0, x)
      invFun := fun x ↦ H' (t, 0, x)
      left_inv := h2 t 0
      right_inv := h1 t 0
      contMDiff_toFun := hs hH t
      contMDiff_invFun := hs hH' t }
  exact ⟨Φ, hH.comp (by fun_prop : ContDiff ℝ ∞ fun z : ℝ × E ↦ (z.1, (0 : Fin 0 → ℝ), z.2)),
    hH'.comp (by fun_prop : ContDiff ℝ ∞ fun z : ℝ × E ↦ (z.1, (0 : Fin 0 → ℝ), z.2)),
    Diffeomorph.ext (h3 0), Diffeomorph.ext (h4 0), Prod.snd '' C, hC.image continuous_snd,
    fun t x hx ↦ hHC t (0, x) fun h ↦ hx ⟨_, h, rfl⟩⟩

end Diffeomorph
