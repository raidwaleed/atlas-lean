/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Degenerate first-order Rayleigh–Schrödinger perturbation theory -/

open Asymptotics Filter Topology
open scoped BigOperators ContDiff

namespace WantedExt.Physics

section BlockDiagonal

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

/-- **Analytic block diagonalization.** Let `A` be a finite-dimensional real normed algebra, let
`T : ℝ → A` be real-analytic at `0` (`ContDiffAt ℝ ω`), and let `p` be an idempotent that commutes
with every element commuting with `T 0`. Then there are `W D : ℝ → A`, real-analytic at `0`, such
that `W 0 = 1`, every `D t` commutes with `p`, and `T t * W t = W t * D t` for all `t` near `0`. -/
private lemma exists_blockDiagonal {T : ℝ → A} (hT : ContDiffAt ℝ ω T 0) {p : A}
    (hp : IsIdempotentElem p) (hpT : ∀ K, Commute (T 0) K → Commute p K) :
    ∃ W D : ℝ → A, ContDiffAt ℝ ω W 0 ∧ ContDiffAt ℝ ω D 0 ∧ W 0 = 1 ∧ (∀ t, Commute p (D t)) ∧
      ∀ᶠ t in 𝓝 0, T t * W t = W t * D t := by
  -- the commutator with `p`; its values are the off-diagonal elements
  let δ : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A p - (ContinuousLinearMap.mul ℝ A).flip p
  have hδ (Z : A) : δ Z = p * Z - Z * p := rfl
  have hpp (Z : A) : p * (p * Z) = p * Z := by rw [← mul_assoc, hp.eq]
  have hδ3 (Z : A) : δ (δ (δ Z)) = δ Z := by
    simp only [hδ, mul_sub, sub_mul, mul_assoc, hpp, hp.eq]
    abel
  have hT0 : p * T 0 = T 0 * p := hpT _ (.refl _)
  have hT0' (Z : A) : p * (T 0 * Z) = T 0 * (p * Z) := by rw [← mul_assoc, hT0, mul_assoc]
  have hδT : δ (T 0) = 0 := sub_eq_zero.2 hT0
  -- the implicit function theorem solves `T t * W = W * D` for `W = 1 + δ Z`, `D = Z - δ (δ Z)`,
  -- starting from `Z = T 0` at `t = 0`
  let F (x : ℝ × A) : A := T x.1 * (1 + δ x.2) - (1 + δ x.2) * (x.2 - δ (δ x.2))
  have hF : ContDiffAt ℝ ω F (0, T 0) := by
    have h : ContDiffAt ℝ ω (fun x : ℝ × A => T x.1) (0, T 0) :=
      ContDiffAt.comp (0, T 0) (g := T) hT contDiffAt_fst
    fun_prop
  have h0 : (ω : ℕ∞ω) ≠ 0 := by simp
  have h1 : HasFDerivAt (fun Z => 1 + δ Z) δ (T 0) := δ.hasFDerivAt.const_add 1
  have h2 : HasFDerivAt (fun Z => Z - δ (δ Z)) (.id ℝ A - δ ∘L δ) (T 0) :=
    (hasFDerivAt_id _).sub (δ ∘L δ).hasFDerivAt
  have h3 := ((hF.differentiableAt h0).hasFDerivAt.comp (T 0)
    (hasFDerivAt_prodMk_right 0 (T 0))).unique ((h1.const_mul (T 0)).sub (h1.mul' h2))
  have hinj : Function.Injective (fderiv ℝ F (0, T 0) ∘L .inr ℝ ℝ A) := by
    refine (injective_iff_map_eq_zero _).2 fun Z h => ?_
    simp only [h3, hδT] at h
    replace h : T 0 * δ Z - (Z - δ (δ Z) + δ Z * T 0) = 0 := by simpa using h
    have h4 := congrArg δ h
    rw [map_sub, map_add, map_sub, hδ3, sub_self, zero_add, map_zero, sub_eq_zero] at h4
    have h5 : δ Z = 0 := hδ3 Z ▸ sub_eq_zero.2 (hpT _ (by
      simpa only [Commute, SemiconjBy, hδ, mul_sub, sub_mul, mul_assoc, hT0, hT0'] using h4))
    simpa [h5] using h
  have hinv : (fderiv ℝ F (0, T 0) ∘L .inr ℝ ℝ A).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, rfl⟩
  let Z := hF.implicitFunction h0 hinv
  have hZ : ContDiffAt ℝ ω Z 0 := hF.contDiffAt_implicitFunction h0 hinv
  have hZ0 : Z 0 = T 0 := hF.implicitFunction_apply_self h0 hinv
  refine ⟨fun t => 1 + δ (Z t), fun t => Z t - δ (δ (Z t)), by fun_prop, by fun_prop,
    by simp [hZ0, hδT], fun t => sub_eq_zero.1 ?_, ?_⟩
  · rw [← hδ, map_sub, hδ3, sub_self]
  · filter_upwards [hF.eventually_apply_implicitFunction h0 hinv] with t ht
    exact sub_eq_zero.1 (ht.trans (by simp [F, hδT]))

end BlockDiagonal

section Rellich

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- If two families of continuous `ℂ`-linear maps are real-analytic at `x`, then so is the family of
their composites. -/
private lemma contDiffAt_clm_comp {f : ℝ → F →L[ℂ] G} {g : ℝ → E →L[ℂ] F} {x : ℝ}
    (hf : ContDiffAt ℝ ω f x) (hg : ContDiffAt ℝ ω g x) :
    ContDiffAt ℝ ω (fun t => (f t).comp (g t)) x :=
  ((isBoundedBilinearMap_comp (𝕜 := ℂ)).contDiff.restrict_scalars ℝ).comp₂_contDiffAt hf hg

/-- If a family of continuous `ℂ`-linear maps and a family of vectors are real-analytic at `x`, then
so is the family of the values of the maps at the vectors. -/
private lemma contDiffAt_clm_apply {f : ℝ → F →L[ℂ] G} {g : ℝ → F} {x : ℝ}
    (hf : ContDiffAt ℝ ω f x) (hg : ContDiffAt ℝ ω g x) :
    ContDiffAt ℝ ω (fun t => f t (g t)) x :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ)).contDiff.restrict_scalars ℝ).comp₂_contDiffAt hf hg

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- `T` is symmetric for the form `⟪R x, R y⟫`: for all `x` and `y`,
`⟪R (T x), R y⟫ = ⟪R x, R (T y)⟫`. -/
private def IsSymmetricFor (T : E →L[ℂ] E) (R : E →L[ℂ] ℋ) : Prop :=
  ∀ x y, inner ℂ (R (T x)) (R y) = inner ℂ (R x) (R (T y))

/-- Let `T` be an operator on a nontrivial finite-dimensional complex normed space that is not a
scalar and is symmetric for the form `⟪R x, R y⟫` of an injective `R`. Then some idempotent other
than `0` and `1` commutes with every operator that commutes with `T`. The proof takes the projection
onto `range (T - z)` along `ker (T - z)` for an eigenvalue `z`. -/
private lemma IsSymmetricFor.exists_idempotent [FiniteDimensional ℂ E] [Nontrivial E]
    {T : E →L[ℂ] E} {R : E →L[ℂ] ℋ} (hT : IsSymmetricFor T R) (hR : Function.Injective R)
    (hns : ∀ z : ℂ, T ≠ z • 1) :
    ∃ p : E →L[ℂ] E, IsIdempotentElem p ∧ p ≠ 0 ∧ p ≠ 1 ∧ ∀ K, Commute T K → Commute p K := by
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (T : E →ₗ[ℂ] E)
  obtain ⟨x, hx, hx0⟩ := hz.exists_hasEigenvector
  replace hx : T x = z • x := Module.End.mem_eigenspace_iff.1 hx
  have hzr : (starRingEnd ℂ) z = z := by
    simpa [hx, inner_smul_left, inner_smul_right, (map_ne_zero_iff R hR).2 hx0] using hT x x
  let N := T - z • 1
  have hN : IsSymmetricFor N R := fun u v => by
    simp [N, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hzr, hT u v]
  have hc : IsCompl N.range N.ker := by
    refine (Submodule.isCompl_iff_disjoint _ _
      (LinearMap.finrank_range_add_finrank_ker _).ge).2 (Submodule.disjoint_def.2 ?_)
    rintro _ ⟨y, rfl⟩ hy
    exact hR (by simpa [show N (N y) = 0 from hy] using hN y (N y))
  let p := (N.range.projection N.ker hc).toContinuousLinearMap
  have hp : IsIdempotentElem p := ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.1
    (Submodule.isIdempotentElem_projection hc)
  refine ⟨p, hp, fun h => hns z (sub_eq_zero.1 (ContinuousLinearMap.ext fun y => ?_)),
    fun h => hx0 ?_, fun K hK => (ContinuousLinearMap.IsIdempotentElem.commute_iff hp).2 ?_⟩
  · exact (Submodule.projection_apply_of_mem_left hc ⟨y, rfl⟩).symm.trans (congrArg (· (N y)) h)
  · exact (congrArg (· x) h).symm.trans
      ((Submodule.projection_apply_eq_zero_iff hc).2 (by simp [N, hx]))
  · have hNK y : N (K y) = K (N y) :=
      congrArg (· y) (hK.sub_left ((Commute.one_left K).smul_left z)).eq
    rw [show p.range = N.range from Submodule.range_projection hc,
      show p.ker = N.ker from Submodule.ker_projection hc]
    refine ⟨?_, fun y hy => (hNK y).trans (by rw [show N y = 0 from hy, map_zero])⟩
    rintro _ ⟨y, rfl⟩
    exact ⟨K y, hNK y⟩

/-- Let `E` be a finite-dimensional complex normed space and `ℋ` a complex inner-product space, and
let `T : ℝ → E →L[ℂ] E` and `R : ℝ → E →L[ℂ] ℋ` be real-analytic at `0`, with `R 0` injective and
with `T t` symmetric for the form `⟪R t x, R t y⟫` for all `t ≠ 0` near `0`. Suppose that no
`c : ℝ → ℝ` that is real-analytic at `0` satisfies `T t = c t • 1` for all `t` near `0`. Then there
are an idempotent `p` other than `0` and `1` and `W D : ℝ → E →L[ℂ] E`, real-analytic at `0`, such
that `W 0 = 1`, every `D t` commutes with `p`, and `T t * W t = W t * D t` for all `t` near `0`. -/
private lemma exists_splitting [FiniteDimensional ℂ E] {T : ℝ → E →L[ℂ] E} {R : ℝ → E →L[ℂ] ℋ}
    (hT : ContDiffAt ℝ ω T 0) (hR : ContDiffAt ℝ ω R 0) (hinj : Function.Injective (R 0))
    (hsym : ∀ᶠ t in 𝓝[≠] 0, IsSymmetricFor (T t) (R t))
    (hns : ¬∃ c : ℝ → ℝ, ContDiffAt ℝ ω c 0 ∧ ∀ᶠ t in 𝓝 0, T t = c t • 1) :
    ∃ (p : E →L[ℂ] E) (W D : ℝ → E →L[ℂ] E), IsIdempotentElem p ∧ p ≠ 0 ∧ p ≠ 1 ∧
      ContDiffAt ℝ ω W 0 ∧ ContDiffAt ℝ ω D 0 ∧ W 0 = 1 ∧ (∀ t, Commute p (D t)) ∧
      ∀ᶠ t in 𝓝 0, T t * W t = W t * D t := by
  have : Nontrivial E := not_subsingleton_iff_nontrivial.1 fun _ =>
    hns ⟨0, contDiffAt_const, .of_forall fun t => Subsingleton.elim _ _⟩
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hRe : ContDiffAt ℝ ω (fun t => R t e) 0 := contDiffAt_clm_apply hR contDiffAt_const
  have hRe0 : R 0 e ≠ 0 := (map_ne_zero_iff _ hinj).2 he
  -- subtract the Rayleigh quotient `c` of `e`, then divide by the leading power of `t`
  let c (t : ℝ) : ℝ := (inner ℂ (R t e) (R t (T t e))).re / ‖R t e‖ ^ 2
  have hc : ContDiffAt ℝ ω c 0 :=
    (Complex.reCLM.contDiff.contDiffAt.comp (0 : ℝ) (hRe.inner ℂ (contDiffAt_clm_apply hR
      (contDiffAt_clm_apply hT contDiffAt_const)))).div (hRe.norm_sq ℂ) (by simpa using hRe0)
  obtain ⟨k, B, hB, hB0, hTB⟩ := (hT.sub (hc.smul
    contDiffAt_const)).analyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff.2 fun h =>
      hns ⟨c, hc, h.mono fun t ht => sub_eq_zero.1 ht⟩
  replace hB := hB.contDiffAt (n := ω)
  replace hTB : ∀ᶠ t in 𝓝 0, T t = c t • 1 + t ^ k • B t :=
    hTB.mono fun t ht => eq_add_of_sub_eq' (by simpa using ht)
  have hev : ∀ᶠ t in 𝓝[≠] 0, IsSymmetricFor (B t) (R t) ∧ inner ℂ (R t e) (R t (B t e)) = 0 := by
    filter_upwards [hTB.filter_mono nhdsWithin_le_nhds, hsym,
      (hRe.continuousAt.eventually_ne hRe0).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h1 h2 h3 (ht : t ≠ 0)
    refine ⟨fun x y => by simpa [h1, inner_add_left, inner_add_right, inner_smul_left_eq_smul,
      inner_smul_right_eq_smul, ht] using h2 x y, ?_⟩
    have h4 : c t * (‖R t e‖ : ℂ) ^ 2 = inner ℂ (R t e) (R t (T t e)) := by
      rw [← Complex.conj_eq_iff_re.1 ((inner_conj_symm _ _).trans (h2 e e))]
      exact_mod_cast div_mul_cancel₀ _ (by simpa using h3)
    simpa [h1, inner_add_right, inner_smul_right_eq_smul, ht] using h4
  -- both properties pass to the limit, so `B 0` is symmetric and not a scalar
  have hcl : IsClosed {X : (E →L[ℂ] E) × (E →L[ℂ] ℋ) |
      IsSymmetricFor X.1 X.2 ∧ inner ℂ (X.2 e) (X.2 (X.1 e)) = 0} := by
    simp only [IsSymmetricFor, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  obtain ⟨hsym0, he0⟩ : IsSymmetricFor (B 0) (R 0) ∧ inner ℂ (R 0 e) (R 0 (B 0 e)) = 0 :=
    hcl.mem_of_tendsto
      ((hB.continuousAt.prodMk hR.continuousAt).tendsto.mono_left nhdsWithin_le_nhds) hev
  obtain ⟨p, hp, hp0, hp1, hpB⟩ := hsym0.exists_idempotent hinj fun z hz => hB0 (by
    have : z = 0 := by simpa [hz, inner_smul_right, hRe0] using he0
    rw [hz, this, zero_smul])
  obtain ⟨W, D, hW, hD, hW0, hpD, hWD⟩ := exists_blockDiagonal hB hp hpB
  refine ⟨p, W, fun t => c t • 1 + t ^ k • D t, hp, hp0, hp1, hW, by fun_prop, hW0, fun t =>
    ((Commute.one_right p).smul_right _).add_right ((hpD t).smul_right _), ?_⟩
  filter_upwards [hTB, hWD] with t h1 h2
  simp only [h1, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h2]

/-- **Rellich's theorem** for a varying inner product. Let `E` be a finite-dimensional complex
normed space and `ℋ` a complex inner-product space, and let `T : ℝ → E →L[ℂ] E` and
`R : ℝ → E →L[ℂ] ℋ` be real-analytic at `0`, with `R 0` injective and with `T t` symmetric for the
form `⟪R t x, R t y⟫` for all `t ≠ 0` near `0`. Then there are a finite basis `b` of `E` and, for
each index `i`, an eigenvalue branch `lam i : ℝ → ℝ` and an eigenvector branch `v i : ℝ → E`, both
real-analytic at `0`, such that `v i 0 = b i` and `T t (v i t) = lam i t • v i t` for all `t` near
`0`. The proof is by induction on the dimension. -/
private lemma exists_analytic_eigenbasis [FiniteDimensional ℂ E] {T : ℝ → E →L[ℂ] E}
    {R : ℝ → E →L[ℂ] ℋ} (hT : ContDiffAt ℝ ω T 0) (hR : ContDiffAt ℝ ω R 0)
    (hinj : Function.Injective (R 0)) (hsym : ∀ᶠ t in 𝓝[≠] 0, IsSymmetricFor (T t) (R t)) :
    ∃ (ι : Type) (_ : Finite ι) (b : Module.Basis ι ℂ E) (lam : ι → ℝ → ℝ) (v : ι → ℝ → E),
      (∀ i, ContDiffAt ℝ ω (lam i) 0 ∧ ContDiffAt ℝ ω (v i) 0 ∧ v i 0 = b i) ∧
      ∀ᶠ t in 𝓝 0, ∀ i, T t (v i t) = lam i t • v i t := by
  induction hn : Module.finrank ℂ E using Nat.strong_induction_on generalizing E with
  | _ n ih =>
  by_cases h : ∃ c : ℝ → ℝ, ContDiffAt ℝ ω c 0 ∧ ∀ᶠ t in 𝓝 0, T t = c t • 1
  · obtain ⟨c, hc, h⟩ := h
    let b := Module.finBasis ℂ E
    exact ⟨_, inferInstance, b, fun _ => c, fun i _ => b i,
      fun i => ⟨hc, contDiffAt_const, rfl⟩, h.mono fun t ht i => by simp [ht]⟩
  obtain ⟨p, W, D, hp, hp0, hp1, hW, hD, hW0, hpD, hWD⟩ := exists_splitting hT hR hinj hsym h
  have hTW : ∀ᶠ t in 𝓝 0, ∀ x, T t (W t x) = W t (D t x) :=
    hWD.mono fun t ht x => congrArg (· x) ht
  -- the induction hypothesis on the range of an idempotent that commutes with every `D t`
  have piece {q : E →L[ℂ] E} (hq : IsIdempotentElem q) (hq1 : q ≠ 1) (hqD : ∀ t, Commute q (D t))
      {M : Submodule ℂ E} (hM : q.range = M) :
      ∃ (ι : Type) (_ : Finite ι) (b : Module.Basis ι ℂ M) (lam : ι → ℝ → ℝ) (v : ι → ℝ → E),
        (∀ i, ContDiffAt ℝ ω (lam i) 0 ∧ ContDiffAt ℝ ω (v i) 0 ∧ v i 0 = b i) ∧
        ∀ᶠ t in 𝓝 0, ∀ i, T t (v i t) = lam i t • v i t := by
    subst hM
    have hqx : ∀ x : q.range, q x = x := by
      rintro ⟨_, y, rfl⟩
      exact congrArg (· y) hq.eq
    have hqD' t (x : q.range) : q (D t x) = D t x :=
      (congrArg (· (x : E)) (hqD t).eq).trans (congrArg (D t) (hqx x))
    obtain ⟨ι, hι, b, lam, v, hv, hev⟩ := ih (Module.finrank ℂ q.range)
      (hn ▸ Submodule.finrank_lt fun h => hq1 (ContinuousLinearMap.ext fun x =>
        hqx ⟨x, h ▸ Submodule.mem_top⟩))
      (T := fun t => q.rangeRestrict.comp ((D t).comp q.range.subtypeL))
      (R := fun t => (R t).comp ((W t).comp q.range.subtypeL))
      (contDiffAt_clm_comp contDiffAt_const (contDiffAt_clm_comp hD contDiffAt_const))
      (contDiffAt_clm_comp hR (contDiffAt_clm_comp hW contDiffAt_const))
      (by rw [hW0]; exact hinj.comp Subtype.val_injective) (by
        filter_upwards [hTW.filter_mono nhdsWithin_le_nhds, hsym] with t h1 h2 x y
        change inner ℂ (R t (W t (q (D t x)))) (R t (W t y)) =
          inner ℂ (R t (W t x)) (R t (W t (q (D t y))))
        rw [hqD', hqD', ← h1, ← h1]
        exact h2 _ _) rfl
    refine ⟨ι, hι, b, lam, fun i t => W t (v i t), fun i => ⟨(hv i).1, contDiffAt_clm_apply hW
      ((q.range.subtypeL.contDiff.restrict_scalars ℝ).contDiffAt.comp (0 : ℝ) (hv i).2.1),
      by simp [hW0, (hv i).2.2]⟩, ?_⟩
    filter_upwards [hTW, hev] with t h1 h2 i
    have h3 : q (D t (v i t)) = lam i t • (v i t : E) := congrArg Subtype.val (h2 i)
    rw [h1, ← hqD', h3, ContinuousLinearMap.map_smul_of_tower]
  have hp' : IsIdempotentElem p.toLinearMap := ContinuousLinearMap.IsIdempotentElem.toLinearMap hp
  obtain ⟨ι₁, _, b₁, lam₁, v₁, h₁, hev₁⟩ := piece hp hp1 hpD rfl
  obtain ⟨ι₂, _, b₂, lam₂, v₂, h₂, hev₂⟩ := piece hp.one_sub (by simpa using hp0)
    (fun t => (Commute.one_left _).sub_left (hpD t))
    (LinearMap.IsIdempotentElem.ker_eq_range_one_sub hp').symm
  refine ⟨ι₁ ⊕ ι₂, inferInstance, (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl _ _
    (LinearMap.IsIdempotentElem.isCompl hp')), Sum.elim lam₁ lam₂, Sum.elim v₁ v₂,
    by simpa using ⟨h₁, h₂⟩, ?_⟩
  filter_upwards [hev₁, hev₂] with t h1 h2
  simpa using ⟨h1, h2⟩

/-- **Rellich's Theorem (Kato Ch. II §6.2)**: Every family `A : ℝ → ℋ →L[ℂ] ℋ` of Hermitian
operators on a finite-dimensional complex inner-product space that is real-analytic at `0` admits,
on a neighborhood of `0`, real-analytic eigenvalue branches and orthonormal real-analytic
eigenvector branches, as many as the dimension of the space. -/
private lemma rellich_analytic_diagonalization [FiniteDimensional ℂ ℋ] {A : ℝ → ℋ →L[ℂ] ℋ}
    (hA : ContDiffAt ℝ ω A 0) (hs : ∀ t x y, inner ℂ (A t x) y = inner ℂ x (A t y)) :
    ∃ (lam : Fin (Module.finrank ℂ ℋ) → ℝ → ℝ) (ψ : Fin (Module.finrank ℂ ℋ) → ℝ → ℋ),
      (∀ i, ContDiffAt ℝ ω (lam i) 0 ∧ ContDiffAt ℝ ω (ψ i) 0) ∧
      ∀ᶠ t in 𝓝 0, Orthonormal ℂ (fun i => ψ i t) ∧ ∀ i, A t (ψ i t) = lam i t • ψ i t := by
  obtain ⟨ι, _, b, lam, v, hv, hev⟩ := exists_analytic_eigenbasis hA (R := fun _ => .id ℂ ℋ)
    contDiffAt_const Function.injective_id (.of_forall hs)
  have := Fintype.ofFinite ι
  let e := (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm).symm
  let g i t := InnerProductSpace.gramSchmidt ℂ (fun j => v (e j) t) i
  have hg_def i t : g i t = v (e i) t - ∑ j ∈ Finset.Iio i,
      ((inner ℂ (g j t) (g j t))⁻¹ * inner ℂ (g j t) (v (e i) t)) • g j t := by
    refine (InnerProductSpace.gramSchmidt_def ℂ _ i).trans
      (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))
    rw [Submodule.starProjection_singleton, inner_self_eq_norm_sq_to_K, div_eq_inv_mul]
    simp [g]
  have hg0 i : g i 0 ≠ 0 := InnerProductSpace.gramSchmidt_ne_zero _ (by
    simpa [(hv _).2.2, Function.comp_def] using b.linearIndependent.comp e e.injective)
  have hg i : ContDiffAt ℝ ω (g i) 0 := by
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      rw [show g i = _ from funext (hg_def i)]
      refine (hv _).2.1.sub (ContDiffAt.sum fun j hj => ?_)
      have hj := ih j (Finset.mem_Iio.1 hj)
      exact (((hj.inner ℂ hj).inv (by simpa using hg0 j)).mul (hj.inner ℂ (hv _).2.1)).smul hj
  -- by symmetry, Gram–Schmidt only combines eigenvectors with equal eigenvalues
  have hgev : ∀ᶠ t in 𝓝 0, ∀ i, A t (g i t) = lam (e i) t • g i t := by
    filter_upwards [hev] with t ht i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      rw [hg_def, map_sub, map_sum, ht, smul_sub, Finset.smul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
      have h := hs t (g j t) (v (e i) t)
      rw [ih j (Finset.mem_Iio.1 hj), ht, inner_smul_left_eq_smul, inner_smul_right_eq_smul] at h
      rw [map_smul, ih j (Finset.mem_Iio.1 hj), smul_comm, ← smul_assoc, ← smul_assoc,
        ← mul_smul_comm, ← mul_smul_comm, h]
  refine ⟨fun i => lam (e i), fun i t => ‖g i t‖⁻¹ • g i t, fun i => ⟨(hv _).1,
    (((hg i).norm ℂ (hg0 i)).inv (norm_ne_zero_iff.2 (hg0 i))).smul (hg i)⟩, ?_⟩
  filter_upwards [hgev, eventually_all.2 fun i => (hg i).continuousAt.eventually_ne (hg0 i)]
    with t h1 h2
  refine ⟨⟨fun i => by simp [norm_smul, h2 i], fun i j hij => ?_⟩, fun i => ?_⟩
  · simp [inner_smul_left_eq_smul, inner_smul_right_eq_smul, g,
      InnerProductSpace.gramSchmidt_orthogonal ℂ _ hij]
  · rw [ContinuousLinearMap.map_smul_of_tower, h1, smul_comm]

end Rellich

section MainTheorem

/-- Quadratic Taylor remainder of a function `f : ℝ → ℝ` that is real-analytic at `0`:
`f t - (f 0 + t * deriv f 0) = O(t ^ 2)` as `t → 0`. -/
private lemma isBigO_taylor_two {f : ℝ → ℝ} (hf : ContDiffAt ℝ ω f 0) :
    (fun t : ℝ => f t - (f 0 + t * deriv f 0)) =O[𝓝 0] (fun t : ℝ => t ^ 2) := by
  obtain ⟨p, hp⟩ := hf.analyticAt
  refine (hp.isBigO_sub_partialSum_pow 2).congr (fun t => ?_) fun t => by simp
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, hp.deriv,
    show p.coeff 0 = f 0 from hp.coeff_zero _]

/-- If a linear operator `T` on a complex vector space is diagonal in a finite basis `b`, with real
eigenvalues `s i`, then its eigenspace for a real number `μ` has as dimension the number of indices
`i` with `s i = μ`. -/
private lemma finrank_eigenspace_of_basis {ι E : Type*} [Finite ι] [AddCommGroup E] [Module ℂ E]
    (b : Module.Basis ι ℂ E) {T : Module.End ℂ E} {s : ι → ℝ} (h : ∀ i, T (b i) = (s i : ℂ) • b i)
    (μ : ℝ) : Module.finrank ℂ (Module.End.eigenspace T (μ : ℂ)) = Nat.card {i // s i = μ} := by
  have := Fintype.ofFinite ι
  have hT u i : b.repr (T u) i = s i * b.repr u i := by
    refine LinearMap.congr_fun (b.ext fun j => ?_ : b.coord i ∘ₗ T = (s i : ℂ) • b.coord i) u
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have hspan : Module.End.eigenspace T (μ : ℂ) = Submodule.span ℂ (b '' {i | s i = μ}) := by
    ext u
    rw [Module.End.mem_eigenspace_iff, b.mem_span_image, ← b.repr.injective.eq_iff, map_smul,
      Finsupp.ext_iff]
    simp [hT, Set.subset_def, or_iff_not_imp_right]
  rw [hspan, Set.image_eq_range, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)

/-- For a finite-dimensional complex inner-product space, Hermitian operators `H₀` and `V`,
and a real eigenvalue `E₀` of `H₀` with full eigenspace of dimension `g ≥ 1`, the compression
`W` of `V` to that eigenspace is Hermitian. Its real eigenvalues `shift`, listed increasingly
with multiplicity, are the first-order energy shifts of `H₀ + λ V`.

There are real-analytic energy and eigenvector branches on an interval about zero, orthonormal
at each parameter, with quadratic big-O energy remainders. Their values at zero form an
orthonormal eigenbasis of `W`. A simple shift determines its normalized zeroth-order state
up to a unit complex phase and gives a linear lower bound on its energy separation from every
other branch emerging from `E₀`. In every orthonormal basis of the full eigenspace, the secular
determinant factors as the product of the shifts minus the spectral parameter, including
multiplicity. Only the shifts are ordered; the energy branches need not remain ordered for
negative parameters.

Sources: T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed., Springer, 1976,
Chapter II, Sections 6.1–6.2, https://doi.org/10.1007/978-3-642-66282-9;
J. J. Sakurai and J. Napolitano, *Modern Quantum Mechanics*, 3rd ed., Cambridge University
Press, 2020, Section 5.2, https://doi.org/10.1017/9781108587280. -/
public theorem degenerate_first_order_rayleigh_schrodinger
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [FiniteDimensional ℂ ℋ] (H₀ V : Module.End ℂ ℋ)
    (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric) (E₀ : ℝ)
    (hE₀ : Module.End.HasEigenvalue H₀ (E₀ : ℂ)) (g : ℕ) (hg : 1 ≤ g)
    (hdim : Module.finrank ℂ (Module.End.eigenspace H₀ (E₀ : ℂ)) = g) :
    let S := Module.End.eigenspace H₀ (E₀ : ℂ)
    let P₀ := S.orthogonalProjectionOnto
    let W : Module.End ℂ S := P₀.toLinearMap ∘ₗ V ∘ₗ S.subtype
    let H : ℝ → Module.End ℂ ℋ := fun t => H₀ + (t : ℂ) • V
    W.IsSymmetric ∧
    ∃ (shift : Fin g → ℝ) (b : OrthonormalBasis (Fin g) ℂ S)
      (energy : Fin g → ℝ → ℝ) (ψ : Fin g → ℝ → ℋ) (ε : ℝ),
      0 < ε ∧
      Monotone shift ∧
      (∀ μ : ℝ, Module.finrank ℂ (Module.End.eigenspace W (μ : ℂ)) =
        Nat.card {i : Fin g // shift i = μ}) ∧
      (∀ i : Fin g, W (b i) = (shift i : ℂ) • b i) ∧
      (∀ i : Fin g, AnalyticOnNhd ℝ (energy i) (Set.Ioo (-ε) ε) ∧
        AnalyticOnNhd ℝ (ψ i) (Set.Ioo (-ε) ε)) ∧
      (∀ t : ℝ, |t| < ε → Orthonormal ℂ (fun i : Fin g => ψ i t) ∧
        ∀ i : Fin g, H t (ψ i t) = (energy i t : ℂ) • ψ i t) ∧
      (∀ i : Fin g, energy i 0 = E₀ ∧ ψ i 0 = (b i : ℋ) ∧
        (fun t : ℝ => energy i t - (E₀ + t * shift i)) =O[𝓝 0]
          (fun t : ℝ => t ^ 2)) ∧
      (∀ i : Fin g, Module.finrank ℂ (Module.End.eigenspace W (shift i : ℂ)) = 1 →
        (∀ u : S, ‖u‖ = 1 → W u = (shift i : ℂ) • u →
          ∃ c : ℂ, ‖c‖ = 1 ∧ u = c • b i) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
          ∀ j : Fin g, j ≠ i → shift j ≠ shift i ∧
            ∀ t : ℝ, 0 < |t| → |t| < δ →
              |shift i - shift j| / 2 * |t| ≤ |energy i t - energy j t| ∧
              energy i t ≠ energy j t) ∧
      (∀ (φ : OrthonormalBasis (Fin g) ℂ S) (z : ℂ),
        Matrix.det (fun a b : Fin g =>
          inner ℂ (φ a : ℋ) (V (φ b : ℋ)) - (if a = b then z else 0)) =
          ∏ i : Fin g, ((shift i : ℂ) - z)) := by
  intro S P₀ W H
  have hWin (x y : S) : inner ℂ x (W y) = inner ℂ (x : ℋ) (V y) :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x (V y)
  have hW_sym : W.IsSymmetric := fun u v => by
    rw [hWin, ← inner_conj_symm, hWin, inner_conj_symm]
    exact hV u v
  refine ⟨hW_sym, ?_⟩
  obtain ⟨lam, φ, hana, hev⟩ := rellich_analytic_diagonalization
    (A := fun t => LinearMap.toContinuousLinearMap (H t))
    (by simp only [H, map_add, map_smul, Complex.coe_smul (E := ℋ →L[ℂ] ℋ)]; fun_prop)
    fun t => hH₀.add (hV.smul (Complex.conj_ofReal t))
  simp only [LinearMap.coe_toContinuousLinearMap', ← Complex.coe_smul] at hev
  have hon := hev.self_of_nhds.1
  have hH0 i : H₀ (φ i 0) = (lam i 0 : ℂ) • φ i 0 := by simpa [H] using hev.self_of_nhds.2 i
  -- exactly `g` branches start at `E₀`; order them by their slopes at `0`
  have hJ : Nat.card {i // lam i 0 = E₀} = g := by
    let b := Module.Basis.mk hon.linearIndependent
      (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
    rw [← hdim, finrank_eigenspace_of_basis b (s := (lam · 0)) fun i => by simp [b, hH0]]
  obtain ⟨σ, hσ, hσ0, hmono⟩ : ∃ σ : Fin g → Fin (Module.finrank ℂ ℋ), Function.Injective σ ∧
      (∀ i, lam (σ i) 0 = E₀) ∧ Monotone fun i => deriv (lam (σ i)) 0 := by
    let e := (Finite.equivFinOfCardEq hJ).symm
    exact ⟨fun i => e (Tuple.sort (fun i => deriv (lam (e i)) 0) i),
      Subtype.val_injective.comp (e.injective.comp (Equiv.injective _)), fun i => (e _).2,
      Tuple.monotone_sort fun i => deriv (lam (e i)) 0⟩
  let shift (i : Fin g) : ℝ := deriv (lam (σ i)) 0
  have hslope i : Tendsto (slope (lam (σ i)) 0) (𝓝[≠] 0) (𝓝 (shift i)) :=
    hasDerivAt_iff_tendsto_slope.1 ((hana _).1.differentiableAt (by simp)).hasDerivAt
  let u (i : Fin g) : S := ⟨φ (σ i) 0, Module.End.mem_eigenspace_iff.2 (by rw [hH0, hσ0])⟩
  have hu : Orthonormal ℂ u := S.subtypeₗᵢ.orthonormal_comp_iff.1 (hon.comp σ hσ)
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  let b : OrthonormalBasis (Fin g) ℂ S := (basisOfOrthonormalOfCardEqFinrank hu
    (by simp [S, hdim])).toOrthonormalBasis (by simpa using hu)
  have hb i : (b i : ℋ) = φ (σ i) 0 := by simp [b, u]
  -- the first-order (Hellmann–Feynman) relation: for `t ≠ 0` and `w` in the eigenspace, the slope
  -- of the energy branch times `⟪w, φ t⟫` is `⟪w, V (φ t)⟫`; let `t → 0`
  have hWb i : W (b i) = (shift i : ℂ) • b i := by
    refine ext_inner_left ℂ fun w => ?_
    have hφ : Tendsto (φ (σ i)) (𝓝[≠] 0) (𝓝 (φ (σ i) 0)) :=
      (hana (σ i)).2.continuousAt.continuousWithinAt
    rw [hWin, inner_smul_right, ← Complex.real_smul, Submodule.coe_inner, hb]
    refine tendsto_nhds_unique_of_eventuallyEq
      (tendsto_const_nhds.inner ((V.continuous_of_finiteDimensional.tendsto _).comp hφ))
      ((hslope i).smul (tendsto_const_nhds.inner hφ)) ?_
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht (h0 : t ≠ 0)
    have hw : H₀ w = (E₀ : ℂ) • (w : ℋ) := Module.End.mem_eigenspace_iff.1 w.2
    have h1 := congrArg (inner ℂ (w : ℋ)) (ht.2 (σ i))
    simp only [H, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right,
      ← hH₀ (w : ℋ) _, hw, inner_smul_left, hH₀.conj_eigenvalue_eq_self hE₀] at h1
    rw [Function.comp_apply, slope_def_field, hσ0, sub_zero, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_sub, div_mul_eq_mul_div, eq_div_iff (Complex.ofReal_ne_zero.2 h0)]
    linear_combination h1
  have hcard := finrank_eigenspace_of_basis b.toBasis (T := W) (s := shift) (by simpa using hWb)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and (eventually_all.2 fun i =>
    (hana i).1.analyticAt.eventually_analyticAt.and (hana i).2.analyticAt.eventually_analyticAt))
  simp only [dist_zero_right, Real.norm_eq_abs] at hball
  refine ⟨shift, b, fun i => lam (σ i), fun i => φ (σ i), ε, hε, hmono, hcard, hWb,
    fun i => ⟨fun t ht => ((hball (abs_lt.2 ht)).2 _).1, fun t ht => ((hball (abs_lt.2 ht)).2 _).2⟩,
    fun t ht => ⟨(hball ht).1.1.comp σ hσ, fun i => (hball ht).1.2 _⟩,
    fun i => ⟨hσ0 i, (hb i).symm, ?_⟩, fun i hi => ?_, fun φ z => ?_⟩
  · simpa only [hσ0] using isBigO_taylor_two (hana (σ i)).1
  · -- a simple shift: its state is unique up to a phase, and its branch separates linearly
    have hmem {x : S} (hx : W x = (shift i : ℂ) • x) := Module.End.mem_eigenspace_iff.2 hx
    refine ⟨fun x hx hWx => ?_, ?_⟩
    · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨b i, hmem (hWb i)⟩
        (by simpa using b.orthonormal.ne_zero i)).1 hi ⟨x, hmem hWx⟩
      have h : x = c • b i := (congrArg Subtype.val hc).symm
      exact ⟨c, by simpa [hx, norm_smul] using (congrArg norm h).symm, h⟩
    rw [hcard] at hi
    have huniq j (hj : j ≠ i) : shift j ≠ shift i := fun h =>
      hj (congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 hi).1.elim ⟨j, h⟩ ⟨i, rfl⟩))
    have hgap : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ j, j ≠ i →
        |shift i - shift j| / 2 * |t| < |lam (σ i) t - lam (σ j) t| := by
      refine eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => ?_
      have hd : 0 < |shift i - shift j| := abs_pos.2 (sub_ne_zero.2 (huniq j hj).symm)
      filter_upwards [((hslope i).sub (hslope j)).abs.eventually_const_lt (half_lt_self hd),
        self_mem_nhdsWithin] with t h1 h0
      rwa [slope_def_field, slope_def_field, hσ0, hσ0, ← sub_div, sub_sub_sub_cancel_right,
        sub_zero, abs_div, lt_div_iff₀ (abs_pos.2 h0)] at h1
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hgap)
    refine ⟨min δ ε, lt_min hδ hε, min_le_right _ _, fun j hj => ⟨huniq j hj, fun t h0 ht => ?_⟩⟩
    have h1 := h (by simpa using ht.trans_le (min_le_left _ _)) (abs_pos.1 h0) j hj
    exact ⟨h1.le, sub_ne_zero.1 (abs_pos.1 (h1.trans_le' (by positivity)))⟩
  · -- the secular determinant does not depend on the basis
    have h1 : (fun a c : Fin g => inner ℂ (φ a : ℋ) (V (φ c : ℋ)) - (if a = c then z else 0)) =
        LinearMap.toMatrix φ.toBasis φ.toBasis (W - z • LinearMap.id) := by
      ext a c
      simp [LinearMap.toMatrix_apply, φ.repr_apply_apply, hWin]
    have h2 : W - z • LinearMap.id =
        Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal fun i => (shift i : ℂ) - z) :=
      b.toBasis.ext fun i => by
        rw [Matrix.toLin_self]
        simp [hWb, sub_smul, Matrix.diagonal_apply]
    rw [h1, LinearMap.det_toMatrix, h2, LinearMap.det_toLin, Matrix.det_diagonal]

end MainTheorem

end WantedExt.Physics
