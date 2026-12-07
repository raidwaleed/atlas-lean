/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral characterizations of finite reversible chains

This file proves the two remaining spectral characterizations of finite reversible Markov chains
on a finite state space with at least two states and a strictly positive stationary probability
law:

* `meanZero_eigenvalues_iff_of_irreducible`: under irreducibility, `1` is a simple root of the
  characteristic polynomial and the mean-zero eigenvalues are precisely the eigenvalues other
  than `1`.
* `spectralGap_eq_and_lazy`: the Dirichlet spectral gap equals `1 - signedRayleighSup π P`, and
  for the lazy chain `(I + P)/2` the absolute and Dirichlet spectral gaps agree and equal half
  the original Dirichlet spectral gap.

## References

* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, 2017, Chapter 12.
-/

public section

open Matrix ProbabilityTheory

namespace MathlibExt.Probability.AbsoluteSpectralGap

section Symmetrization

variable {S : Type*} [Fintype S]

/-- The symmetrized matrix `A x y = √(π x) * P x y / √(π y)` of a reversible kernel. -/
private noncomputable def symMatrix (π : S → ℝ) (P : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y => √(π x) * P x y / √(π y)

/-- Diagonal scaling `D^{1/2}` with entries `√(π x)`. -/
private noncomputable def diagSqrt [DecidableEq S] (π : S → ℝ) : Matrix S S ℝ :=
  Matrix.diagonal fun x => √(π x)

/-- Diagonal scaling `D^{-1/2}` with entries `(√(π x))⁻¹`. -/
private noncomputable def diagInvSqrt [DecidableEq S] (π : S → ℝ) : Matrix S S ℝ :=
  Matrix.diagonal fun x => (√(π x))⁻¹

private lemma symMatrix_eq_mul [DecidableEq S] (π : S → ℝ) (P : Matrix S S ℝ) :
    symMatrix π P = diagSqrt π * P * diagInvSqrt π := by
  ext x y
  simp [symMatrix, diagSqrt, diagInvSqrt, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]

private lemma diagInvSqrt_mul_diagSqrt [DecidableEq S] {π : S → ℝ} (hπ : ∀ x, 0 < π x) :
    diagInvSqrt π * diagSqrt π = 1 := by
  ext x y
  by_cases h : x = y
  · subst h
    have hsq : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
    simp [diagInvSqrt, diagSqrt, hsq]
  · simp [diagInvSqrt, diagSqrt, h]

private lemma charpoly_symMatrix [DecidableEq S] {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (P : Matrix S S ℝ) : (symMatrix π P).charpoly = P.charpoly := by
  rw [symMatrix_eq_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    diagInvSqrt_mul_diagSqrt hπ, Matrix.one_mul]

omit [Fintype S] in
private lemma symMatrix_transpose {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hrev : IsDetailedBalance π P) :
    (symMatrix π P)ᵀ = symMatrix π P := by
  ext x y
  have hx : 0 < √(π x) := Real.sqrt_pos.mpr (hπ x)
  have hy : 0 < √(π y) := Real.sqrt_pos.mpr (hπ y)
  simp only [Matrix.transpose_apply, symMatrix, Matrix.of_apply]
  rw [div_eq_div_iff hx.ne' hy.ne']
  have hsqx : √(π x) * √(π x) = π x := Real.mul_self_sqrt (hπ x).le
  have hsqy : √(π y) * √(π y) = π y := Real.mul_self_sqrt (hπ y).le
  calc √(π y) * P y x * √(π y) = (√(π y) * √(π y)) * P y x := by ring
    _ = π y * P y x := by rw [hsqy]
    _ = π x * P x y := (hrev x y).symm
    _ = (√(π x) * √(π x)) * P x y := by rw [hsqx]
    _ = √(π x) * P x y * √(π x) := by ring

/-- Map `f : S → ℝ` to `EuclideanSpace ℝ S` via `x ↦ √(π x) * f x`. -/
private noncomputable def toEuc (π : S → ℝ) (f : S → ℝ) : EuclideanSpace ℝ S :=
  WithLp.toLp 2 fun x => √(π x) * f x

/-- Inverse map `v : EuclideanSpace ℝ S` to `S → ℝ` via `x ↦ v x / √(π x)`. -/
private noncomputable def fromEuc (π : S → ℝ) (v : EuclideanSpace ℝ S) : S → ℝ :=
  fun x => v x / √(π x)

omit [Fintype S] in
private lemma toEuc_fromEuc {π : S → ℝ} (hπ : ∀ x, 0 < π x) (v : EuclideanSpace ℝ S) :
    toEuc π (fromEuc π v) = v := by
  ext x
  have hx : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
  simp [fromEuc, toEuc, mul_div_cancel₀ _ hx]

omit [Fintype S] in
private lemma fromEuc_toEuc {π : S → ℝ} (hπ : ∀ x, 0 < π x) (f : S → ℝ) :
    fromEuc π (toEuc π f) = f := by
  ext x
  have hx : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
  simp [fromEuc, toEuc, mul_div_cancel_left₀ _ hx]

private lemma inner_toEuc {π : S → ℝ} (hπ : ∀ x, 0 < π x) (f g : S → ℝ) :
    inner ℝ (toEuc π f) (toEuc π g) = weightedPairing π f g := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, weightedPairing_eq_sum]
  simp only [star_trivial, toEuc, WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsq : √(π x) * √(π x) = π x := Real.mul_self_sqrt (hπ x).le
  calc (√(π x) * g x) * (√(π x) * f x) = (√(π x) * √(π x)) * f x * g x := by ring
    _ = π x * f x * g x := by rw [hsq]

/-- The linear operator on `EuclideanSpace ℝ S` induced by `symMatrix π P`. -/
private noncomputable def symOp (π : S → ℝ) (P : Matrix S S ℝ) :
    EuclideanSpace ℝ S →ₗ[ℝ] EuclideanSpace ℝ S where
  toFun v := WithLp.toLp 2 (symMatrix π P *ᵥ v.ofLp)
  map_add' u v := by ext x; simp [Matrix.mulVec_add]
  map_smul' c v := by ext x; simp [Matrix.mulVec_smul]

private lemma symOp_toEuc {π : S → ℝ} (hπ : ∀ x, 0 < π x) (P : Matrix S S ℝ) (f : S → ℝ) :
    symOp π P (toEuc π f) = toEuc π (P *ᵥ f) := by
  ext x
  simp only [symOp, LinearMap.coe_mk, AddHom.coe_mk, toEuc, WithLp.ofLp_toLp,
    Matrix.mulVec, dotProduct, symMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'
  field_simp [hy]

private lemma fromEuc_symOp {π : S → ℝ} (hπ : ∀ x, 0 < π x) (P : Matrix S S ℝ)
    (v : EuclideanSpace ℝ S) :
    fromEuc π (symOp π P v) = P *ᵥ fromEuc π v := by
  have h := symOp_toEuc hπ P (fromEuc π v)
  rw [toEuc_fromEuc hπ] at h
  have h' := congrArg (fromEuc π) h
  rwa [fromEuc_toEuc hπ] at h'

private lemma symOp_isSymmetric {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hrev : IsDetailedBalance π P) :
    (symOp π P).IsSymmetric := by
  intro u v
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, symOp,
    LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hsym := congrFun (congrFun (symMatrix_transpose hπ hrev) y) x
  simp only [Matrix.transpose_apply] at hsym
  rw [hsym]
  ring

private lemma charpoly_symOp [DecidableEq S] {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (P : Matrix S S ℝ) : (symOp π P).charpoly = P.charpoly := by
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun S ℝ).toBasis
      (EuclideanSpace.basisFun S ℝ).toBasis (symOp π P) = symMatrix π P := by
    ext x y
    simp [LinearMap.toMatrix_apply, symOp, EuclideanSpace.basisFun_apply]
  rw [← LinearMap.charpoly_toMatrix (symOp π P) (EuclideanSpace.basisFun S ℝ).toBasis,
    hmat, charpoly_symMatrix hπ P]

/-- The stationary unit vector `u₀ x = √(π x)` in `EuclideanSpace ℝ S`. -/
private noncomputable def statVec (π : S → ℝ) : EuclideanSpace ℝ S :=
  toEuc π (fun _ => 1)

private lemma symOp_statVec [DecidableEq S] {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hP : P ∈ rowStochastic ℝ S) :
    symOp π P (statVec π) = statVec π := by
  rw [statVec, symOp_toEuc hπ]
  congr 1
  ext x
  simp [Matrix.mulVec, dotProduct, sum_row_of_mem_rowStochastic hP]

private lemma inner_statVec_self {π : S → ℝ} (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1) :
    inner ℝ (statVec π) (statVec π) = 1 := by
  rw [statVec, inner_toEuc hπ, weightedPairing_eq_sum]
  simpa using hπ₁

private lemma statVec_ne_zero {π : S → ℝ} (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1) :
    statVec π ≠ 0 := by
  intro h0
  have h1 := inner_statVec_self hπ hπ₁
  rw [h0, inner_zero_left] at h1
  norm_num at h1

private lemma weightedPairing_self_pos {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    {f : S → ℝ} (hf : f ≠ 0) : 0 < weightedPairing π f f := by
  rw [weightedPairing_eq_sum]
  have ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (funext h)
  refine Finset.sum_pos' (fun x _ => ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  · have : π x * f x * f x = π x * (f x * f x) := by ring
    rw [this]
    exact mul_nonneg (hπ x).le (mul_self_nonneg (f x))
  · have : π x₀ * f x₀ * f x₀ = π x₀ * (f x₀ * f x₀) := by ring
    rw [this]
    exact mul_pos (hπ x₀) (mul_self_pos.mpr hx₀)

private lemma exists_meanZeroVector [Nontrivial S] {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) : Nonempty (MeanZeroVector π) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let f : S → ℝ := fun x => if x = a then π b else if x = b then -π a else 0
  have hf_ne : f ≠ 0 := by
    intro h0
    have ha := congrFun h0 a
    simp only [f, ↓reduceIte, Pi.zero_apply] at ha
    exact (hπ b).ne' ha
  have hf_mean : ∑ x, π x * f x = 0 := by
    have h1 : ∀ x, π x * f x =
        (if x = a then π a * π b else 0) + (if x = b then -(π b * π a) else 0) := by
      intro x
      by_cases hxa : x = a
      · subst hxa; simp [f, hab]
      · by_cases hxb : x = b
        · subst hxb; simp [f, hxa]
        · simp [f, hxa, hxb]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  exact ⟨⟨f, hf_ne, hf_mean⟩⟩

end Symmetrization

section IrreducibleSpectrum

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma pow_mulVec_of_mulVec_eq {P : Matrix S S ℝ} {f : S → ℝ}
    (hf : P *ᵥ f = f) (n : ℕ) : (P ^ n) *ᵥ f = f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hf, ih]

private lemma harmonic_eq_const_of_irreducible [Nonempty S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) (hirr : ∀ x y : S, ∃ n : ℕ, 0 < (P ^ n) x y)
    {f : S → ℝ} (hf : P *ᵥ f = f) :
    ∃ c : ℝ, f = fun _ => c := by
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨f x₀, funext fun y => ?_⟩
  obtain ⟨n, hn⟩ := hirr x₀ y
  have hPn : P ^ n ∈ rowStochastic ℝ S := pow_mem hP n
  have hrow : ∑ z, (P ^ n) x₀ z = 1 := sum_row_of_mem_rowStochastic hPn x₀
  have hfix : ∑ z, (P ^ n) x₀ z * f z = f x₀ := by
    have := congrFun (pow_mulVec_of_mulVec_eq hf n) x₀
    simpa [Matrix.mulVec, dotProduct] using this
  have hsum0 : ∑ z, (P ^ n) x₀ z * (f x₀ - f z) = 0 := by
    have : ∑ z, (P ^ n) x₀ z * (f x₀ - f z) =
        (∑ z, (P ^ n) x₀ z) * f x₀ - ∑ z, (P ^ n) x₀ z * f z := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [this, hrow, one_mul, hfix, sub_self]
  have hnonneg : ∀ z ∈ Finset.univ, 0 ≤ (P ^ n) x₀ z * (f x₀ - f z) := fun z _ =>
    mul_nonneg (nonneg_of_mem_rowStochastic hPn) (sub_nonneg.mpr (hx₀ z (Finset.mem_univ z)))
  have hy0 : (P ^ n) x₀ y * (f x₀ - f y) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 y (Finset.mem_univ y)
  rcases mul_eq_zero.mp hy0 with h0 | hdiff
  · exact absurd h0 hn.ne'
  · linarith

/-- For an irreducible stochastic matrix on at least two states and a strictly positive
probability law satisfying detailed balance with it, `1` is a simple characteristic root.
The spectrum on mean-zero functions consists exactly of the eigenvalues other than `1`.
Here irreducibility means positive-probability reachability in finitely many steps. -/
public theorem meanZero_eigenvalues_iff_of_irreducible [Nontrivial S]
    (π : S → ℝ) (P : Matrix S S ℝ)
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P)
    (hirr : ∀ x y : S, ∃ n : ℕ, 0 < (P ^ n) x y) :
    Polynomial.rootMultiplicity 1 P.charpoly = 1 ∧ ∀ r : ℝ,
      (∃ f : MeanZeroVector π, P *ᵥ f.val = r • f.val) ↔
        r ≠ 1 ∧ ∃ f : S → ℝ, f ≠ 0 ∧ P *ᵥ f = r • f := by
  have hne_S : Nonempty S := inferInstance
  -- Helper: any `1`-eigenvector of `symOp π P` is a scalar multiple of `statVec π`.
  have heig1_span : ∀ v : EuclideanSpace ℝ S, symOp π P v = v →
      v ∈ Submodule.span ℝ {statVec π} := by
    intro v hv
    have hf : P *ᵥ fromEuc π v = fromEuc π v := by
      rw [← fromEuc_symOp hπ P v, hv]
    obtain ⟨c, hc⟩ := harmonic_eq_const_of_irreducible hP hirr hf
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    rw [← toEuc_fromEuc hπ v, hc, statVec]
    ext x
    simp [toEuc]
    ring
  constructor
  · -- Part 1: `Polynomial.rootMultiplicity 1 P.charpoly = 1`.
    let T := symOp π P
    have hT : T.IsSymmetric := symOp_isSymmetric hπ hrev
    let N := Fintype.card S
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ S) = N := finrank_euclideanSpace
    let b := hT.eigenvectorBasis hdim
    let ev := hT.eigenvalues hdim
    have hcp : P.charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (ev i)) := by
      rw [← charpoly_symOp hπ P, hT.charpoly_eq hdim]
      rfl
    -- Show that `ev i = 1` holds for a unique index `i : Fin N`:
    have hex1 : ∃ i₀ : Fin N, ev i₀ = 1 := by
      have hu : statVec π ≠ 0 := statVec_ne_zero hπ hπ₁
      have hne_repr : b.repr (statVec π) ≠ 0 :=
        fun h0 => hu (b.repr.injective (by simpa using h0))
      have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin N, b.repr (statVec π) i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hne_repr (by ext i; exact h i)
      refine ⟨i₀, ?_⟩
      have happly := hT.eigenvectorBasis_apply_self_apply hdim (statVec π) i₀
      rw [show T (statVec π) = statVec π from symOp_statVec hπ hP] at happly
      have happly' : b.repr (statVec π) i₀ = ev i₀ * b.repr (statVec π) i₀ := happly
      have hprod0 : (ev i₀ - 1) * b.repr (statVec π) i₀ = 0 := by linarith
      rcases mul_eq_zero.mp hprod0 with h0 | h0
      · linarith
      · exact absurd h0 hi₀
    obtain ⟨i₀, hi₀⟩ := hex1
    have huniq : ∀ i : Fin N, ev i = 1 → i = i₀ := by
      intro i hi
      by_contra hne
      have hi_eig : symOp π P (b i) = b i := by
        have h := hT.apply_eigenvectorBasis hdim i
        change symOp π P (b i) = ev i • b i at h
        rw [hi, one_smul] at h
        exact h
      have hi₀_eig : symOp π P (b i₀) = b i₀ := by
        have h := hT.apply_eigenvectorBasis hdim i₀
        change symOp π P (b i₀) = ev i₀ • b i₀ at h
        rw [hi₀, one_smul] at h
        exact h
      have hi_mem : b i ∈ Submodule.span ℝ {statVec π} := heig1_span (b i) hi_eig
      have hi₀_mem : b i₀ ∈ Submodule.span ℝ {statVec π} := heig1_span (b i₀) hi₀_eig
      rw [Submodule.mem_span_singleton] at hi_mem hi₀_mem
      obtain ⟨c₁, hc₁⟩ := hi_mem
      obtain ⟨c₂, hc₂⟩ := hi₀_mem
      have horth : inner ℝ (b i) (b i₀) = 0 := b.orthonormal.2 hne
      rw [← hc₁, ← hc₂, inner_smul_left, inner_smul_right, inner_statVec_self hπ hπ₁] at horth
      simp only [conj_trivial, mul_one] at horth
      rcases mul_eq_zero.mp horth with hc1 | hc2
      · have hnorm := b.orthonormal.1 i
        rw [← hc₁, hc1, zero_smul, norm_zero] at hnorm
        norm_num at hnorm
      · have hnorm := b.orthonormal.1 i₀
        rw [← hc₂, hc2, zero_smul, norm_zero] at hnorm
        norm_num at hnorm
    rw [hcp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀]
    have hprod_ne : (∏ i ∈ Finset.univ.erase i₀,
        (Polynomial.X - Polynomial.C (ev i))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      exact Polynomial.X_sub_C_ne_zero (ev i)
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) hprod_ne),
      Polynomial.rootMultiplicity_X_sub_C]
    simp only [↓reduceIte]
    have hzero : Polynomial.rootMultiplicity 1
        (∏ i ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (ev i))) = 0 := by
      apply Polynomial.rootMultiplicity_eq_zero
      rw [Polynomial.IsRoot.def, Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      intro heq
      exact (Finset.mem_erase.mp hi).1 (huniq i heq.symm)
    omega
  · -- Part 2: characterization of mean-zero eigenvalues.
    intro r
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨?_, f.val, f.2.1, hf⟩
      rintro rfl
      rw [one_smul] at hf
      obtain ⟨c, hc⟩ := harmonic_eq_const_of_irreducible hP hirr hf
      have hmean := f.2.2
      rw [hc] at hmean
      have hc0 : c = 0 := by
        have : ∑ x, π x * c = (∑ x, π x) * c := by rw [Finset.sum_mul]
        rw [this, hπ₁, one_mul] at hmean
        exact hmean
      apply f.2.1
      rw [hc, hc0]
      rfl
    · rintro ⟨hr, f, hf_ne, hf_eig⟩
      -- Detailed balance + row-stochastic implies `∑ x, π x * (P *ᵥ f) x = ∑ x, π x * f x`:
      have hstat : ∑ x, π x * (P *ᵥ f) x = ∑ x, π x * f x := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        calc ∑ x, ∑ y, π x * (P x y * f y)
            = ∑ x, ∑ y, (π y * P y x) * f y := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [← mul_assoc, hrev x y]
          _ = ∑ y, ∑ x, (π y * P y x) * f y := Finset.sum_comm
          _ = ∑ y, (π y * ∑ x, P y x) * f y := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ y, π y * f y := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [sum_row_of_mem_rowStochastic hP y, mul_one]
      have hscaled : ∑ x, π x * (P *ᵥ f) x = r * ∑ x, π x * f x := by
        rw [hf_eig, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have hmean : ∑ x, π x * f x = 0 := by
        have : (r - 1) * ∑ x, π x * f x = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd (sub_eq_zero.mp h0) hr
        · exact h0
      exact ⟨⟨f, hf_ne, hmean⟩, hf_eig⟩

end IrreducibleSpectrum

section SpectralGapAndLazy

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
private lemma weightedVariance_eq_weightedPairing_sub_mean {π : S → ℝ}
    (hπ₁ : ∑ x, π x = 1) (f : S → ℝ) :
    let c := ∑ x, π x * f x
    DirichletForm.weightedVariance π f = weightedPairing π (f - fun _ => c) (f - fun _ => c) := by
  intro c
  rw [DirichletForm.weightedVariance, weightedPairing_eq_sum]
  have h1 : ∑ x, ∑ y, (f x - f y) ^ 2 * (π x * π y) =
      2 * (∑ x, π x * f x ^ 2) - 2 * c ^ 2 := by
    have hexp : ∀ x y, (f x - f y) ^ 2 * (π x * π y) =
        (π x * f x ^ 2) * π y - 2 * (π x * f x) * (π y * f y) + π x * (π y * f y ^ 2) := by
      intro x y; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hπ₁, mul_one, one_mul]
    have hc2 : ∑ x, 2 * (π x * f x) = 2 * c := by rw [← Finset.mul_sum]
    change (∑ x, π x * f x ^ 2) - (∑ x, 2 * (π x * f x)) * c + (∑ x, π x * f x ^ 2) = _
    rw [hc2]
    ring
  have h2 : ∑ x, π x * (f x - c) * (f x - c) = (∑ x, π x * f x ^ 2) - c ^ 2 := by
    have hexp : ∀ x, π x * (f x - c) * (f x - c) =
        π x * f x ^ 2 - 2 * c * (π x * f x) + c ^ 2 * π x := fun x => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ₁]
    change (∑ x, π x * f x ^ 2) - 2 * c * c + c ^ 2 * 1 = _
    ring
  rw [h1]
  simpa only [Pi.sub_apply] using (by linarith [h2] :
    1 / 2 * (2 * ∑ x, π x * f x ^ 2 - 2 * c ^ 2) = ∑ x, π x * (f x - c) * (f x - c))

private lemma form_sub_one_eq_weightedPairing_sub {π : S → ℝ} {P : Matrix S S ℝ}
    (hrev : IsDetailedBalance π P) (f : S → ℝ) :
    DirichletForm.form π (P - 1) f f =
      weightedPairing π f f - weightedPairing π f (P *ᵥ f) := by
  have hrev_sub : IsDetailedBalance π (P - 1) := by
    intro x y
    by_cases h : x = y
    · subst h; rfl
    · simp [Matrix.sub_apply, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), hrev x y]
  rw [DirichletForm.form_eq_neg_sum_mul_mulVec hrev_sub, weightedPairing_eq_sum,
    weightedPairing_eq_sum]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

private lemma form_sub_one_shift_const {π : S → ℝ} {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) (f : S → ℝ) (c : ℝ) :
    DirichletForm.form π (P - 1) (f - fun _ => c) (f - fun _ => c) =
      DirichletForm.form π (P - 1) f f := by
  rw [DirichletForm.form_sub_one π (sum_row_of_mem_rowStochastic hP),
    DirichletForm.form_sub_one π (sum_row_of_mem_rowStochastic hP)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.sub_apply]
  ring

private lemma spectralGap_eq_one_sub_signedRayleighSup [Nontrivial S]
    (π : S → ℝ) (P : Matrix S S ℝ)
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    DirichletForm.spectralGap π (fun x => (hπ x).le) hπ₁ P = 1 - signedRayleighSup π P := by
  have ⟨g₀⟩ := exists_meanZeroVector hπ
  have hray_bdd : ∀ g : MeanZeroVector π,
      weightedPairing π g.val (P *ᵥ g.val) / weightedPairing π g.val g.val ≤ 1 := by
    intro g
    have hden : 0 < weightedPairing π g.val g.val := weightedPairing_self_pos hπ g.2.1
    have hform_nonneg : 0 ≤ DirichletForm.form π (P - 1) g.val g.val :=
      DirichletForm.form_sub_one_self_nonneg (fun x => (hπ x).le)
        (fun x y => nonneg_of_mem_rowStochastic hP) (sum_row_of_mem_rowStochastic hP) g.val
    rw [form_sub_one_eq_weightedPairing_sub hrev] at hform_nonneg
    rw [div_le_one hden]
    linarith
  have hS_ne : (Set.range fun g : MeanZeroVector π =>
      weightedPairing π g.val (P *ᵥ g.val) / weightedPairing π g.val g.val).Nonempty :=
    ⟨_, g₀, rfl⟩
  have hS_bdd : BddAbove (Set.range fun g : MeanZeroVector π =>
      weightedPairing π g.val (P *ᵥ g.val) / weightedPairing π g.val g.val) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact hray_bdd g
  -- Show the Dirichlet ratio set equals `(1 - ·) '' (signed Rayleigh range)`:
  have hset_eq : ((fun f => DirichletForm.form π (P - 1) f f /
      DirichletForm.weightedVariance π f) '' {f | DirichletForm.weightedVariance π f ≠ 0}) =
      (fun t => 1 - t) '' (Set.range fun g : MeanZeroVector π =>
        weightedPairing π g.val (P *ᵥ g.val) / weightedPairing π g.val g.val) := by
    ext y
    constructor
    · rintro ⟨f, hf_var, rfl⟩
      let c := ∑ x, π x * f x
      let g_val := f - fun _ => c
      have hvar_eq : DirichletForm.weightedVariance π f = weightedPairing π g_val g_val :=
        weightedVariance_eq_weightedPairing_sub_mean hπ₁ f
      have hg_ne : g_val ≠ 0 := by
        intro h0
        apply hf_var
        rw [hvar_eq, h0, weightedPairing_eq_sum]
        simp
      have hg_mean : ∑ x, π x * g_val x = 0 := by
        simp only [g_val, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ₁,
          one_mul, c, sub_self]
      let g : MeanZeroVector π := ⟨g_val, hg_ne, hg_mean⟩
      refine ⟨weightedPairing π g.val (P *ᵥ g.val) / weightedPairing π g.val g.val, ⟨g, rfl⟩, ?_⟩
      dsimp only
      have hden : weightedPairing π g_val g_val ≠ 0 := (weightedPairing_self_pos hπ hg_ne).ne'
      rw [← form_sub_one_shift_const hP f c, form_sub_one_eq_weightedPairing_sub hrev, hvar_eq]
      change 1 - weightedPairing π g_val (P *ᵥ g_val) / weightedPairing π g_val g_val =
        (weightedPairing π g_val g_val - weightedPairing π g_val (P *ᵥ g_val)) /
          weightedPairing π g_val g_val
      field_simp [hden]
    · rintro ⟨t, ⟨g, rfl⟩, rfl⟩
      have hvar_eq : DirichletForm.weightedVariance π g.val = weightedPairing π g.val g.val := by
        have h := weightedVariance_eq_weightedPairing_sub_mean hπ₁ g.val
        have hsub : (g.val - fun _ => ∑ x, π x * g.val x) = g.val := by
          ext x; simp [g.2.2]
        dsimp only at h
        rwa [hsub] at h
      have hden_pos : 0 < weightedPairing π g.val g.val := weightedPairing_self_pos hπ g.2.1
      refine ⟨g.val, ?_, ?_⟩
      · change DirichletForm.weightedVariance π g.val ≠ 0
        rw [hvar_eq]
        exact hden_pos.ne'
      · dsimp only
        rw [form_sub_one_eq_weightedPairing_sub hrev, hvar_eq]
        field_simp [hden_pos.ne']
  rw [DirichletForm.spectralGap, signedRayleighSup_eq_sSup, hset_eq]
  apply le_antisymm
  · refine le_sub_iff_add_le.mpr ?_
    have hle : ∀ t ∈ Set.range (fun g : MeanZeroVector π =>
        weightedPairing π g.val (P *ᵥ g.val) / weightedPairing π g.val g.val),
        sInf ((fun x => 1 - x) '' Set.range (fun g : MeanZeroVector π =>
          weightedPairing π g.val (P *ᵥ g.val) / weightedPairing π g.val g.val)) ≤ 1 - t := by
      intro t ht
      refine csInf_le ⟨0, ?_⟩ ⟨t, ht, rfl⟩
      rintro _ ⟨s, ⟨g, rfl⟩, rfl⟩
      linarith [hray_bdd g]
    have hsup : sSup (Set.range fun g : MeanZeroVector π =>
        weightedPairing π g.val (P *ᵥ g.val) / weightedPairing π g.val g.val) ≤
        1 - sInf ((fun x => 1 - x) '' Set.range (fun g : MeanZeroVector π =>
          weightedPairing π g.val (P *ᵥ g.val) / weightedPairing π g.val g.val)) := by
      refine csSup_le hS_ne fun t ht => ?_
      linarith [hle t ht]
    linarith
  · refine le_csInf (hS_ne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    have := le_csSup hS_bdd ht
    linarith

/-- For a stochastic matrix on at least two states and a strictly positive probability law
satisfying detailed balance with it, the ordinary Dirichlet gap is one minus the signed Rayleigh
supremum on nonzero mean-zero functions. On the lazy matrix `(I + P)/2`, the absolute and
ordinary gaps agree and equal half the original ordinary gap. -/
public theorem spectralGap_eq_and_lazy [Nontrivial S] (π : S → ℝ) (P : Matrix S S ℝ)
    (hπ : ∀ x, 0 < π x) (hπ₁ : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ S) (hrev : IsDetailedBalance π P) :
    let γ := DirichletForm.spectralGap π (fun x => (hπ x).le) hπ₁ P
    let lazyP : Matrix S S ℝ := (1 / 2 : ℝ) • (1 + P)
    γ = 1 - signedRayleighSup π P ∧
      absoluteGap π lazyP = DirichletForm.spectralGap π (fun x => (hπ x).le) hπ₁ lazyP ∧
      absoluteGap π lazyP = γ / 2 := by
  intro γ lazyP
  have hγ : γ = 1 - signedRayleighSup π P :=
    spectralGap_eq_one_sub_signedRayleighSup π P hπ hπ₁ hP hrev
  obtain ⟨hlazyP, hlazyRev⟩ := PoincareMixing.lazy_mem_rowStochastic_and_detailedBalance hP hrev
  have hγ_lazy : DirichletForm.spectralGap π (fun x => (hπ x).le) hπ₁ lazyP =
      1 - signedRayleighSup π lazyP :=
    spectralGap_eq_one_sub_signedRayleighSup π lazyP hπ hπ₁ hlazyP hlazyRev
  -- For every `f : MeanZeroVector π`, the Rayleigh quotient of `lazyP` is `(1 + R_P(f))/2 ≥ 0`:
  have hray_lazy : ∀ f : MeanZeroVector π,
      weightedPairing π f.val (lazyP *ᵥ f.val) / weightedPairing π f.val f.val =
        (1 + weightedPairing π f.val (P *ᵥ f.val) / weightedPairing π f.val f.val) / 2 := by
    intro f
    have hden : (weightedPairing π f.val f.val) ≠ 0 := (weightedPairing_self_pos hπ f.2.1).ne'
    have hnum : weightedPairing π f.val (lazyP *ᵥ f.val) =
        (weightedPairing π f.val f.val + weightedPairing π f.val (P *ᵥ f.val)) / 2 := by
      rw [weightedPairing_eq_sum, weightedPairing_eq_sum, weightedPairing_eq_sum]
      simp only [lazyP, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hnum]
    field_simp [hden]
  have hray_nonneg : ∀ f : MeanZeroVector π,
      0 ≤ weightedPairing π f.val (lazyP *ᵥ f.val) / weightedPairing π f.val f.val := by
    intro f
    rw [hray_lazy f]
    have hden : 0 < weightedPairing π f.val f.val := weightedPairing_self_pos hπ f.2.1
    have hcs : |weightedPairing π f.val (P *ᵥ f.val)| ≤ weightedPairing π f.val f.val := by
      have h1 : |inner ℝ (toEuc π f.val) (toEuc π (P *ᵥ f.val))| ≤
          ‖toEuc π f.val‖ * ‖toEuc π (P *ᵥ f.val)‖ := abs_real_inner_le_norm _ _
      rw [inner_toEuc hπ] at h1
      have hn1 : ‖toEuc π f.val‖ ^ 2 = weightedPairing π f.val f.val := by
        rw [← real_inner_self_eq_norm_sq, inner_toEuc hπ]
      have hn2 : ‖toEuc π (P *ᵥ f.val)‖ ^ 2 ≤ weightedPairing π f.val f.val := by
        rw [← real_inner_self_eq_norm_sq, inner_toEuc hπ]
        exact weightedPairing_mulVec_self_le (fun x => (hπ x).le) hP hrev f.val
      have hle_n : ‖toEuc π (P *ᵥ f.val)‖ ≤ ‖toEuc π f.val‖ := by
        nlinarith [norm_nonneg (toEuc π f.val), norm_nonneg (toEuc π (P *ᵥ f.val))]
      calc |weightedPairing π f.val (P *ᵥ f.val)|
          ≤ ‖toEuc π f.val‖ * ‖toEuc π (P *ᵥ f.val)‖ := h1
        _ ≤ ‖toEuc π f.val‖ * ‖toEuc π f.val‖ :=
            mul_le_mul_of_nonneg_left hle_n (norm_nonneg _)
        _ = ‖toEuc π f.val‖ ^ 2 := by ring
        _ = weightedPairing π f.val f.val := hn1
    have hge : -1 ≤ weightedPairing π f.val (P *ᵥ f.val) / weightedPairing π f.val f.val := by
      rw [le_div_iff₀ hden]
      linarith [neg_abs_le (weightedPairing π f.val (P *ᵥ f.val))]
    linarith
  -- Hence `contractionFactor π lazyP = signedRayleighSup π lazyP`:
  have hcf_eq_signed : contractionFactor π lazyP = signedRayleighSup π lazyP := by
    rw [contractionFactor_eq_sSup, signedRayleighSup_eq_sSup]
    congr 1
    ext y
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨f, ?_⟩
      have hden : 0 < weightedPairing π f.val f.val := weightedPairing_self_pos hπ f.2.1
      have hnum_nn : 0 ≤ weightedPairing π f.val (lazyP *ᵥ f.val) := by
        have := hray_nonneg f
        exact (div_nonneg_iff.mp this).resolve_right (fun h => by linarith) |>.1
      dsimp only
      rw [absRayleigh_eq, abs_of_nonneg hnum_nn]
    · rintro ⟨f, rfl⟩
      refine ⟨f, ?_⟩
      have hden : 0 < weightedPairing π f.val f.val := weightedPairing_self_pos hπ f.2.1
      have hnum_nn : 0 ≤ weightedPairing π f.val (lazyP *ᵥ f.val) := by
        have := hray_nonneg f
        exact (div_nonneg_iff.mp this).resolve_right (fun h => by linarith) |>.1
      dsimp only
      rw [absRayleigh_eq, abs_of_nonneg hnum_nn]
  -- And `signedRayleighSup π lazyP = (1 + signedRayleighSup π P) / 2`:
  have ⟨g₀⟩ := exists_meanZeroVector hπ
  have hS_ne : (Set.range fun f : MeanZeroVector π =>
      weightedPairing π f.val (P *ᵥ f.val) / weightedPairing π f.val f.val).Nonempty :=
    ⟨_, g₀, rfl⟩
  have hS_bdd : BddAbove (Set.range fun f : MeanZeroVector π =>
      weightedPairing π f.val (P *ᵥ f.val) / weightedPairing π f.val f.val) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨f, rfl⟩
    have hden : 0 < weightedPairing π f.val f.val := weightedPairing_self_pos hπ f.2.1
    have hform := DirichletForm.form_sub_one_self_nonneg (fun x => (hπ x).le)
      (fun x y => nonneg_of_mem_rowStochastic hP) (sum_row_of_mem_rowStochastic hP) f.val
    rw [form_sub_one_eq_weightedPairing_sub hrev] at hform
    rw [div_le_one hden]; linarith
  have hSlazy_ne : (Set.range fun f : MeanZeroVector π =>
      weightedPairing π f.val (lazyP *ᵥ f.val) / weightedPairing π f.val f.val).Nonempty :=
    ⟨_, g₀, rfl⟩
  have hSlazy_bdd : BddAbove (Set.range fun f : MeanZeroVector π =>
      weightedPairing π f.val (lazyP *ᵥ f.val) / weightedPairing π f.val f.val) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨f, rfl⟩
    dsimp only
    rw [hray_lazy f]
    have : weightedPairing π f.val (P *ᵥ f.val) / weightedPairing π f.val f.val ≤ 1 := by
      have hden : 0 < weightedPairing π f.val f.val := weightedPairing_self_pos hπ f.2.1
      have hform := DirichletForm.form_sub_one_self_nonneg (fun x => (hπ x).le)
        (fun x y => nonneg_of_mem_rowStochastic hP) (sum_row_of_mem_rowStochastic hP) f.val
      rw [form_sub_one_eq_weightedPairing_sub hrev] at hform
      rw [div_le_one hden]; linarith
    linarith
  have hsup_lazy : signedRayleighSup π lazyP = (1 + signedRayleighSup π P) / 2 := by
    rw [signedRayleighSup_eq_sSup, signedRayleighSup_eq_sSup]
    apply le_antisymm
    · refine csSup_le hSlazy_ne ?_
      rintro _ ⟨f, rfl⟩
      dsimp only
      rw [hray_lazy f]
      have := le_csSup hS_bdd ⟨f, rfl⟩
      linarith
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have hsub : sSup (Set.range fun f : MeanZeroVector π =>
          weightedPairing π f.val (P *ᵥ f.val) / weightedPairing π f.val f.val) ≤
          2 * sSup (Set.range fun f : MeanZeroVector π =>
            weightedPairing π f.val (lazyP *ᵥ f.val) / weightedPairing π f.val f.val) - 1 := by
        refine csSup_le hS_ne ?_
        rintro _ ⟨f, rfl⟩
        have hle := le_csSup hSlazy_bdd ⟨f, rfl⟩
        dsimp only at hle ⊢
        rw [hray_lazy f] at hle
        linarith
      linarith
  refine ⟨hγ, ?_, ?_⟩
  · rw [absoluteGap_eq_one_sub, hcf_eq_signed, hγ_lazy]
  · rw [absoluteGap_eq_one_sub, hcf_eq_signed, hsup_lazy, hγ]
    ring

end SpectralGapAndLazy

end MathlibExt.Probability.AbsoluteSpectralGap
