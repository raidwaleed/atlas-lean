/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.ConnectomeLaplacian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Eigenmode relaxation of the connectome network diffusion model

Let `W` be a symmetric `N × N` matrix of nonnegative weights, `N ≥ 2`, with zero diagonal, positive
row sums and a connected graph of positive weights, and let `L` be its normalized Laplacian. The
equation is `x' = -β L x` on `ℝ^N`, with `β > 0`.

## Main results

* `connectome_network_diffusion`: the lowest eigenvalue of `L` is `0` and the others lie in
  `(0, 2]`; `exp (-β t L) x₀` is the only solution on `[0, ∞)` from `x₀`; and it equals the
  eigenmode expansion in every orthonormal eigenbasis of `L` whose eigenvalues are in nondecreasing
  order.

## Implementation notes

* An eigenvalue of a symmetric linear map is one of the eigenvalues of any given orthonormal
  eigenbasis. This carries the bounds `[0, 2]` of `WeightedGraphSignal.eigenvalues_mem_Icc` and the
  eigenvalue `0` over to the basis `u`. By `Connectome.normalizedLaplacian_spectrum` the kernel is
  spanned by one vector, so two orthogonal unit eigenvectors cannot both have the eigenvalue `0`.
* Uniqueness is that of a Lipschitz equation, and the eigenmode expansion solves the equation.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.ConnectomeNetworkDiffusionWanted

open scoped BigOperators RealInnerProductSpace
open Matrix

section Spectrum

variable {V : Type*} [Fintype V]

/-- If an orthonormal basis consists of eigenvectors of a symmetric linear map, then the eigenvalue
of every nonzero eigenvector is one of the eigenvalues of the basis. -/
private lemma exists_eigenvalue_eq {ι : Type*} [Fintype ι]
    {T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V}
    (hT : T.IsSymmetric) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) {l : ι → ℝ}
    (hb : ∀ i, T (b i) = l i • b i) {w : EuclideanSpace ℝ V} (hw : w ≠ 0) {t : ℝ}
    (ht : T w = t • w) : ∃ i, l i = t := by
  obtain ⟨i, hi⟩ : ∃ i, ⟪b i, w⟫ ≠ 0 := by
    by_contra! hcon
    refine hw ?_
    rw [← b.sum_repr' w]
    exact Finset.sum_eq_zero fun i _ => by rw [hcon i, zero_smul]
  refine ⟨i, ?_⟩
  have h1 : ⟪T (b i), w⟫ = ⟪b i, T w⟫ := hT _ _
  rw [hb, ht, real_inner_smul_left, real_inner_smul_right] at h1
  exact mul_right_cancel₀ hi h1

variable [DecidableEq V] {W : Matrix V V ℝ}

/-- Let `W` be a symmetric matrix of nonnegative weights on a finite set of at least two regions,
with zero diagonal, positive degrees and a connected graph of positive weights. For an orthonormal
eigenbasis of its normalized Laplacian with eigenvalues in nondecreasing order, the first eigenvalue
is `0` and all others are in `(0, 2]`. -/
private lemma eigenvalue_facts (hW : W.IsSymm) (hw : ∀ i j, 0 ≤ W i j) (hdiag : ∀ i, W i i = 0)
    (hd : ∀ i, 0 < WeightedGraphSignal.degree W i) (hN : 2 ≤ Fintype.card V)
    (hconn : (Connectome.posWeightGraph W).Connected)
    (u : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    {l : Fin (Fintype.card V) → ℝ} (hl : Monotone l)
    (hu : ∀ k, (WeightedGraphSignal.normalized W).toEuclideanLin (u k) = l k • u k)
    (z : Fin (Fintype.card V)) (hz : z.val = 0) :
    l z = 0 ∧ ∀ k ≠ z, 0 < l k ∧ l k ≤ 2 := by
  have hT := WeightedGraphSignal.normalized_symmetric W hW
  have hIcc : ∀ k, 0 ≤ l k ∧ l k ≤ 2 := fun k => by
    obtain ⟨i, hi⟩ := exists_eigenvalue_eq hT (hT.eigenvectorBasis finrank_euclideanSpace)
      (fun i => hT.apply_eigenvectorBasis finrank_euclideanSpace i) (u.orthonormal.ne_zero k) (hu k)
    have h1 := WeightedGraphSignal.eigenvalues_mem_Icc W hW hw hd i
    simp only [RCLike.ofReal_real_eq_id, id] at hi
    rw [← hi]
    exact h1
  -- the kernel is spanned by one vector
  have hker := (Connectome.normalizedLaplacian_spectrum W hW hw hdiag hd hN).2.2.1 hconn
  set e : V → ℝ := ‖WeightedGraphSignal.scaled W 1‖⁻¹ • ⇑(WeightedGraphSignal.scaled W 1) with he
  have hspan : ∀ k, l k = 0 → ∃ c : ℝ, u k = c • WithLp.toLp 2 e := fun k hk => by
    have h1 : WeightedGraphSignal.normalized W *ᵥ (u k).ofLp = 0 := by
      have h2 := congrArg WithLp.ofLp (hu k)
      rw [hk, zero_smul] at h2
      exact h2
    obtain ⟨c, hc⟩ := (hker _).1 h1
    exact ⟨c, by ext v; exact congrFun hc v⟩
  have hzero : l z = 0 := by
    have hne : WeightedGraphSignal.scaled W 1 ≠ 0 := fun h => by
      obtain ⟨v⟩ := hconn.nonempty
      have h1 := congrArg (fun x : EuclideanSpace ℝ V => x v) h
      simp only [WeightedGraphSignal.scaled, Pi.one_apply, mul_one, PiLp.zero_apply] at h1
      exact (Real.sqrt_pos.2 (hd v)).ne' h1
    have h2 : (WeightedGraphSignal.normalized W).toEuclideanLin (WeightedGraphSignal.scaled W 1) =
        (0 : ℝ) • WeightedGraphSignal.scaled W 1 := by
      rw [zero_smul]
      exact congrArg (WithLp.toLp 2) (WeightedGraphSignal.normalized_mulVec_scaled_one W hW hd)
    obtain ⟨k, hk⟩ := exists_eigenvalue_eq hT u hu hne h2
    exact le_antisymm (hk ▸ hl (Fin.le_def.2 (by omega))) (hIcc z).1
  refine ⟨hzero, fun k hk => ⟨lt_of_le_of_ne (hIcc k).1 fun h => ?_, (hIcc k).2⟩⟩
  obtain ⟨c, hc⟩ := hspan k h.symm
  obtain ⟨c', hc'⟩ := hspan z hzero
  have h1 : ⟪u k, u z⟫ = 0 := u.orthonormal.2 hk
  have h2 := u.orthonormal.ne_zero k
  have h3 := u.orthonormal.ne_zero z
  rw [hc, hc', real_inner_smul_left, real_inner_smul_right] at h1
  rw [hc] at h2
  rw [hc'] at h3
  obtain ⟨h4, h5⟩ := smul_ne_zero_iff.1 h2
  exact mul_ne_zero h4 (mul_ne_zero (smul_ne_zero_iff.1 h3).1 (inner_self_ne_zero.2 h5)) h1

end Spectrum

section Flow

variable {V : Type*} [Fintype V]

/-- For a linear map `T`, two solutions of `x' = T x` on `[0, ∞)` with the same initial value agree
there. -/
private lemma linear_unique (T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V)
    {y z : ℝ → EuclideanSpace ℝ V} (h0 : y 0 = z 0)
    (hy : IsIntegralCurveOn y (fun _ x => T x) (Set.Ici 0))
    (hz : IsIntegralCurveOn z (fun _ x => T x) (Set.Ici 0)) : Set.EqOn y z (Set.Ici 0) := by
  intro t ht
  have hlip := (LinearMap.toContinuousLinearMap T).lipschitzWith
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ x => T x) (s := fun _ => Set.univ)
    (a := 0) (b := t) (fun _ _ => hlip.lipschitzOnWith)
    (fun s hs => (hy s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
    (fun s hs => (hy s hs.1).mono (Set.Ici_subset_Ici.2 hs.1)) (fun _ _ => Set.mem_univ _)
    (fun s hs => (hz s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
    (fun s hs => (hz s hs.1).mono (Set.Ici_subset_Ici.2 hs.1)) (fun _ _ => Set.mem_univ _)
    h0 ⟨ht, le_rfl⟩

variable [DecidableEq V]

private lemma toEuclideanLin_mul_apply (A B : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext v
  exact congrFun (Matrix.mulVec_mulVec x.ofLp A B).symm v

/-- The curve `t ↦ exp (t A) x₀` solves `x' = A x`. -/
private lemma hasDerivAt_exp_apply (A : Matrix V V ℝ) (x₀ : EuclideanSpace ℝ V) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A)).toEuclideanLin x₀)
      (A.toEuclideanLin ((NormedSpace.exp (t • A)).toEuclideanLin x₀)) t := by
  let : NormedRing (Matrix V V ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix V V ℝ) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
  let Φ : Matrix V V ℝ →ₗ[ℝ] EuclideanSpace ℝ V :=
    { toFun := fun M => M.toEuclideanLin x₀
      map_add' := fun M N => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun c M => by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have h2 := (LinearMap.toContinuousLinearMap Φ).hasFDerivAt.comp_hasDerivAt t h
  rw [← toEuclideanLin_mul_apply]
  exact h2

end Flow

/-- **Eigenmode relaxation of the connectome network diffusion model.** Let `V` be the finite
set of `N ≥ 2` regions of a structural connectome with symmetric nonnegative weights `W`, zero
diagonal and positive strengths `dᵢ = ∑ⱼ Wᵢⱼ`. Assume the graph of positive weights is connected.
Write `L = D⁻¹ᐟ² (D − W) D⁻¹ᐟ²` for the normalized Laplacian, with `D = diag(dᵢ)`. Let `u`
be any orthonormal eigenbasis of `L`, indexed in increasing eigenvalue order, so index zero
in Lean is the paper's index one. The eigenvalue there is zero, and all remaining eigenvalues
are strictly positive and at most two.

For any positive diffusivity `β` and initial vector `x₀`, the curve `x(t) = exp(−β t L) x₀`
is the unique solution of `x' = −β L x`, `x(0) = x₀`, on `t ≥ 0`. Its eigenmode expansion is
`⟪u₀, x₀⟫ u₀ + ∑ₖ₌₁ᴺ⁻¹ exp(−β t λₖ) ⟪uₖ, x₀⟫ uₖ`. At zero the ODE uses a right derivative;
uniqueness compares solutions only on the nonnegative half-line, not their extensions to
negative times. `β > 0` is the source's diffusivity hypothesis; no clause needs it: the
solution, its uniqueness and its expansion hold for every real `β`.

Sources: A. Raj, A. Kuceyeski and M. Weiner, “A network diffusion model of disease progression
in dementia”, *Neuron* 73(6) (2012), 1204–1215, Eqs. (2)–(5),
https://doi.org/10.1016/j.neuron.2011.12.040, for the evolution and modal expansion;
F. Abdelnour, H. U. Voss and A. Raj, “Network diffusion accurately models the relationship between
structural and functional brain connectivity networks”, *NeuroImage* 90 (2014), 335–347,
§2.4, Eqs. (4)–(5) and the solution following them, https://doi.org/10.1016/j.neuroimage.2013.12.039,
for the symmetric normalization, matrix-exponential solution and spectral bounds. The sources
do not prove the uniqueness clause. The single zero mode and positivity of the other modes
use the connected case of `Connectome.normalizedLaplacian_spectrum`. -/
theorem connectome_network_diffusion {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (hW : W.IsSymm) (hw : ∀ i j, 0 ≤ W i j) (hdiag : ∀ i, W i i = 0)
    (hd : ∀ i, 0 < WeightedGraphSignal.degree W i) (hN : 2 ≤ Fintype.card V)
    (hconn : (Connectome.posWeightGraph W).Connected) (β : ℝ) (_hβ : 0 < β)
    (u : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (eigenvalue : Fin (Fintype.card V) → ℝ) (hOrder : Monotone eigenvalue)
    (hMode : ∀ k, (WeightedGraphSignal.normalized W).toEuclideanLin (u k) = eigenvalue k • u k)
    (x₀ : EuclideanSpace ℝ V) :
    let L := WeightedGraphSignal.normalized W
    let zeroMode : Fin (Fintype.card V) := ⟨0, lt_of_lt_of_le (by decide) hN⟩
    let rhs := fun (_ : ℝ) (x : EuclideanSpace ℝ V) => (-β) • L.toEuclideanLin x
    let x := fun t : ℝ => (NormedSpace.exp ((-β * t) • L)).toEuclideanLin x₀
    eigenvalue zeroMode = 0 ∧ (∀ k ≠ zeroMode, 0 < eigenvalue k ∧ eigenvalue k ≤ 2) ∧
      x 0 = x₀ ∧ IsIntegralCurveOn x rhs (Set.Ici 0) ∧
      (∀ y : ℝ → EuclideanSpace ℝ V, y 0 = x₀ → IsIntegralCurveOn y rhs (Set.Ici 0) →
        Set.EqOn y x (Set.Ici 0)) ∧
      ∀ t : ℝ, 0 ≤ t → x t =
        ⟪u zeroMode, x₀⟫ • u zeroMode +
          ∑ k ∈ Finset.univ.erase zeroMode, (Real.exp (-β * t * eigenvalue k) * ⟪u k, x₀⟫) • u k
    := by
  intro L zeroMode rhs x
  obtain ⟨hz, hpos⟩ := eigenvalue_facts hW hw hdiag hd hN hconn u hOrder hMode zeroMode rfl
  have hrhs : rhs = fun _ v => ((-β) • L).toEuclideanLin v := by
    funext _ v
    simp only [rhs, map_smul, LinearMap.smul_apply]
  have hx : x = fun t : ℝ => (NormedSpace.exp (t • ((-β) • L))).toEuclideanLin x₀ := by
    funext t
    simp only [x, smul_smul, mul_comm t (-β)]
  have hx0 : x 0 = x₀ := by
    rw [hx]
    simp only [zero_smul, NormedSpace.exp_zero]
    ext v
    exact congrFun (Matrix.one_mulVec x₀.ofLp) v
  have hxc : IsIntegralCurveOn x rhs (Set.Ici 0) := fun t _ => by
    rw [hrhs, hx]
    exact (hasDerivAt_exp_apply _ x₀ t).hasDerivWithinAt
  refine ⟨hz, hpos, hx0, hxc, fun y hy0 hy => ?_, fun t ht => ?_⟩
  · rw [hrhs] at hy hxc
    exact linear_unique _ (hy0.trans hx0.symm) hy hxc
  · -- the eigenmode expansion solves the same equation
    set e : ℝ → EuclideanSpace ℝ V :=
      fun t => ∑ k, (Real.exp (-β * t * eigenvalue k) * ⟪u k, x₀⟫) • u k with he
    have hec : IsIntegralCurveOn e rhs (Set.Ici 0) := fun t _ => by
      refine HasDerivAt.hasDerivWithinAt ?_
      have h1 : ∀ k ∈ Finset.univ, HasDerivAt
          (fun t => (Real.exp (-β * t * eigenvalue k) * ⟪u k, x₀⟫) • u k)
          ((-β) • ((Real.exp (-β * t * eigenvalue k) * ⟪u k, x₀⟫) • (eigenvalue k • u k))) t := by
        intro k _
        have h2 : HasDerivAt (fun t : ℝ => -β * t * eigenvalue k) (-β * eigenvalue k) t := by
          simpa using ((hasDerivAt_id' t).const_mul (-β)).mul_const (eigenvalue k)
        refine ((h2.exp.mul_const ⟪u k, x₀⟫).smul_const (u k)).congr_deriv ?_
        module
      refine (HasDerivAt.fun_sum h1).congr_deriv ?_
      simp only [rhs, he, map_sum, map_smul, L, hMode, Finset.smul_sum]
    have he0 : e 0 = x₀ := by
      simp only [he, mul_zero, zero_mul, Real.exp_zero, one_mul]
      exact u.sum_repr' x₀
    rw [hrhs] at hxc hec
    have h3 := linear_unique _ (hx0.trans he0.symm) hxc hec ht
    rw [h3, he]
    simp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ zeroMode), hz, mul_zero, Real.exp_zero, one_mul]

end WantedExt.Biology.Neuroscience.ConnectomeNetworkDiffusionWanted
