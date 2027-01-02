/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Physlib.QuantumMechanics.HarmonicOscillator.Eigenstates
public import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Completeness
public import Physlib.QuantumMechanics.Operators.EssentiallySelfAdjoint
public import Physlib.QuantumMechanics.Operators.Unbounded
public import Physlib.QuantumMechanics.Operators.UnitaryConj

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Equivalence of wave and matrix formulations of quantum mechanics

Unconditional completeness of the one-dimensional harmonic oscillator eigenfunctions, the
explicit Hermite unitary isomorphism $L^2(\mathbb{R}) \simeq \ell^2(\mathbb{N})$, the
Heisenberg–Born–Jordan matrix representations of position, momentum, ladder operators, and
Hamiltonian, essential self-adjointness and unitary equivalence of the wave and matrix
Hamiltonians, and dynamical equivalence via Heisenberg's equations of motion.

## i. Overview

In 1925–1926, Heisenberg, Born, and Jordan formulated quantum mechanics in terms of infinite
matrices acting on sequence space $\ell^2(\mathbb{N})$, while Schrödinger formulated wave
mechanics in terms of differential operators on $L^2(\mathbb{R})$. Schrödinger (1926) and
von Neumann (1927, 1932) established the mathematical equivalence of the two formulations via
the unitary isomorphism induced by a complete orthonormal basis of $L^2(\mathbb{R})$.

This module proves the equivalence concretely over Physlib's one-dimensional quantum harmonic
oscillator `HarmonicOscillator 1` on `SpaceDHilbertSpace 1` ($L^2(\mathbb{R}, \mathbb{C})$):

1. **Unconditional completeness:** We remove the external Plancherel hypothesis from Physlib's
   `OneDimension.HarmonicOscillator.eigenfunction_completeness` using Mathlib's Schwartz Fourier
   inversion and `VectorFourier.integral_fourierIntegral_smul_eq_flip`, and transport completeness
   to `SpaceDHilbertSpace 1` via `Space.oneEquiv`.
2. **Hermite Hilbert basis and unitary isomorphism:** We construct the explicit Hilbert basis
   `hermiteHilbertBasis Q : HilbertBasis ℕ ℂ Q.HS` and unitary equivalence
   `waveToMatrixEquiv Q : Q.HS ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)` sending each wave eigenstate $\psi_n$ to the
   standard basis vector $e_n \in \ell^2(\mathbb{N}, \mathbb{C})$.
3. **Heisenberg–Born–Jordan matrix mechanics:** We define the explicit infinite matrices
   $A$, $A^\dagger$, $Q$, $P$, $H$ on $\mathbb{N} \times \mathbb{N}$, prove they equal the exact
   matrix elements $\langle \psi_m, \hat{O} \psi_n \rangle$ of Physlib's wave operators, prove
   Hermiticity of $Q$ and $P$, the matrix canonical commutation relation
   $[Q, P]_{m,n} = i\hbar \delta_{m,n}$, and the diagonal matrix Hamiltonian identity
   $\frac{1}{2m} P^2 + \frac{1}{2}m\omega^2 Q^2 = \mathrm{diag}(E_n)$.
4. **Unbounded self-adjoint equivalence:** We extend Physlib's `LinearIsometryEquiv.unitaryConj` to
   preserve adjoints, closures, self-adjointness, and essential self-adjointness; prove that the
   unbounded diagonal matrix operator `matrixDiagonalOp E` on $\ell^2(\mathbb{N}, \mathbb{C})$ is
   self-adjoint with the finite-support span as a core; deduce that the wave harmonic oscillator
   Hamiltonian `Q.hamiltonian` is essentially self-adjoint on `SpaceDHilbertSpace 1`; and prove
   that conjugation by `waveToMatrixEquiv Q` maps `Q.hamiltonian.closure` identically onto
   `matrixDiagonalOp (fun n => Q.eigenEnergy (fun _ => n))`, fixing its point spectrum to be
   $\{E_n : n \in \mathbb{N}\}$.
5. **Dynamical equivalence:** We construct the strongly continuous one-parameter unitary
   time-evolution groups `waveTimeEvolution Q t` and `matrixTimeEvolution Q t`, prove they are
   intertwined by `waveToMatrixEquiv Q`, prove that `waveTimeEvolution Q t` preserves
   `Q.hamiltonian.closure.domain` and solves the exact time-dependent Schrödinger equation
   $\frac{d}{dt} U_{\mathrm{wave}}(t)\psi = -\frac{i}{\hbar}\overline{\hat{H}}
   U_{\mathrm{wave}}(t)\psi$,
   identify the Heisenberg-picture matrices $Q_H(t)_{m,n}$ and $P_H(t)_{m,n}$ with the evolved
   wave-mechanics matrix elements
   $\langle U_{\mathrm{wave}}(t)\psi_m, \hat{x}(U_{\mathrm{wave}}(t)\psi_n)\rangle$ and
   $\langle U_{\mathrm{wave}}(t)\psi_m, \hat{p}(U_{\mathrm{wave}}(t)\psi_n)\rangle$, and prove
   Heisenberg's matrix equations of motion $\frac{d}{dt} Q_H(t) = \frac{1}{m} P_H(t)$,
   $\frac{d}{dt} P_H(t) = -m\omega^2 Q_H(t)$, and time-invariance of the matrix CCR
   $[Q_H(t), P_H(t)]_{m,n} = i\hbar \delta_{m,n}$ for all $t \in \mathbb{R}$.

## ii. Key results

- `oneDim_eigenfunction_completeness` : unconditional completeness of 1D QHO eigenfunctions in
  `OneDimension.HilbertSpace`.
- `eigenstates_complete_oneDim` : completeness of `Q.eigenstate` in `SpaceDHilbertSpace 1`.
- `hermiteHilbertBasis`, `waveToMatrixEquiv` : explicit Hilbert basis and unitary isomorphism
  `Q.HS ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)`.
- `inner_eigenstate_position`, `inner_eigenstate_momentum`, `inner_eigenstate_hamiltonian` :
  exact wave-to-matrix correspondence for position, momentum, and Hamiltonian.
- `matrix_canonical_commutation_relation` : $[Q, P]_{m,n} = i\hbar \delta_{m,n}$.
- `matrix_hamiltonian_eq_kinetic_add_potential` :
  $\frac{1}{2m} P^2 + \frac{1}{2}m\omega^2 Q^2 = \mathrm{diag}(E_n)$.
- `matrixDiagonalOp_isSelfAdjoint` : self-adjointness of diagonal matrix operators on
  $\ell^2(\mathbb{N}, \mathbb{C})$.
- `hamiltonian_isEssentiallySelfAdjoint` : essential self-adjointness of `Q.hamiltonian` in 1D.
- `unitaryConj_hamiltonian_closure_eq_matrixDiagonalOp` : exact unitary equivalence between the
  self-adjoint wave Hamiltonian closure and the diagonal matrix Hamiltonian.
- `hamiltonian_closure_eigenvalue_iff` : the point spectrum of `Q.hamiltonian.closure` is
  `Set.range (fun n => (Q.eigenEnergy (fun _ => n) : ℂ))`.
- `continuous_waveTimeEvolution`, `waveTimeEvolution_eigenstate`, `hasDerivAt_waveTimeEvolution` :
  strongly continuous unitary wave time evolution solving the time-dependent Schrödinger equation
  for `Q.hamiltonian.closure`.
- `positionMatrixHeisenberg_eq_wave_inner`, `momentumMatrixHeisenberg_eq_wave_inner` :
  identification of the Heisenberg position and momentum matrices with evolved wave-operator matrix
  elements.
- `hasDerivAt_positionMatrixHeisenberg`, `hasDerivAt_momentumMatrixHeisenberg`,
  `matrix_canonical_commutation_relation_heisenberg` : Heisenberg's matrix equations of motion
  and time-invariance of the matrix canonical commutation relation.

## iii. Table of contents

- A. Unconditional completeness of the harmonic oscillator eigenfunctions
- B. Hermite Hilbert basis and wave-to-matrix unitary isomorphism
- C. Heisenberg–Born–Jordan infinite matrices and wave-mechanics matrix elements
- D. Unbounded operator equivalence and essential self-adjointness
- E. Dynamical equivalence and Heisenberg's matrix equations of motion

## iv. References

- E. Schrödinger, "Über das Verhältnis der Heisenberg–Born–Jordanschen Quantenmechanik zu der
  meinen", *Annalen der Physik* 384 (1926), 734–756.
- M. Born, W. Heisenberg, and P. Jordan, "Zur Quantenmechanik. II.", *Zeitschrift für Physik*
  35 (1926), 557–615.
- J. von Neumann, *Mathematische Grundlagen der Quantenmechanik*, Springer (1932),
  Chapters I–II.
- B. C. Hall, *Quantum Theory for Mathematicians*, Springer (2013), Chapters 9 and 11.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Chapter VIII.

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics
namespace WaveMatrixEquivalence

open Complex Constants InnerProductSpace MeasureTheory SchwartzMap Space SpaceDHilbertSpace
open Filter Topology
open scoped Real ComplexConjugate ENNReal InnerProductSpace lp FourierTransform

/-!

## A. Unconditional completeness of the harmonic oscillator eigenfunctions

-/

/-- **Unconditional completeness of the 1D harmonic oscillator eigenfunctions.** For any
one-dimensional quantum harmonic oscillator `Q` with positive mass and frequency, the closed
complex linear span of its Hermite eigenfunctions is all of `OneDimension.HilbertSpace`
($L^2(\mathbb{R}, \mathbb{C})$). This discharges the Plancherel hypothesis of Physlib's
`OneDimension.HarmonicOscillator.eigenfunction_completeness`. -/
theorem oneDim_eigenfunction_completeness (Q : OneDimension.HarmonicOscillator) :
    (Submodule.span ℂ (Set.range (fun n : ℕ =>
      OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n)))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  refine (Submodule.eq_bot_iff _).mpr ?_
  intro ψ hψ
  obtain ⟨f, hf, rfl⟩ := OneDimension.HilbertSpace.mk_surjective ψ
  have hOrth : ∀ n : ℕ,
      ⟪OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n),
        OneDimension.HilbertSpace.mk hf⟫_ℂ = 0 := by
    intro n
    rw [Submodule.mem_orthogonal'] at hψ
    rw [← inner_conj_symm]
    have hl : ⟪OneDimension.HilbertSpace.mk hf,
        OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n)⟫_ℂ = 0 :=
      hψ _ (Submodule.subset_span ⟨n, rfl⟩)
    rw [hl, map_zero]
  have hF := Q.fourierIntegral_zero_of_mem_orthogonal f hf hOrth
  have hgauss_eq :
      (fun x : ℝ => f x * (Real.exp (-x ^ 2 / (2 * Q.ξ ^ 2)) : ℂ)) =
        fun x : ℝ => f x * (Real.exp (-(1 / (2 * Q.ξ ^ 2)) * (x - 0) ^ 2) : ℂ) := by
    funext x
    congr 2
    ring
  have hInt1 : Integrable (fun x : ℝ => f x * (Real.exp (-x ^ 2 / (2 * Q.ξ ^ 2)) : ℂ)) volume := by
    rw [hgauss_eq]
    exact memLp_one_iff_integrable.mp
      (OneDimension.HilbertSpace.mul_gaussian_mem_Lp_one f hf (1 / (2 * Q.ξ ^ 2)) 0
        (by have := Q.ξ_pos; positivity))
  let F := fun x : ℝ => f x * (Real.exp (-x ^ 2 / (2 * Q.ξ ^ 2)) : ℂ)
  have hae : F =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hInt1.locallyIntegrable ?_
    intro g hg hgc
    let η : 𝓢(ℝ, ℂ) := (hgc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
    let φ : 𝓢(ℝ, ℂ) := 𝓕⁻ η
    have hflip : (∫ ξ, 𝓕 F ξ • φ ξ) = ∫ x, F x • 𝓕 φ x := by
      simpa only [flip_innerₗ] using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (μ := volume) (ν := volume) (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner hInt1 φ.integrable
    rw [hF, FourierTransform.fourier_fourierInv_eq] at hflip
    have hη (x : ℝ) : η x = (g x : ℂ) := rfl
    simpa [hη, Complex.real_smul, mul_comm] using hflip.symm
  have hf0 : f =ᵐ[volume] 0 := by
    filter_upwards [hae] with x hx
    simp only [F, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero, Real.exp_ne_zero,
      or_false] at hx
    exact hx
  exact OneDimension.HilbertSpace.ext_iff.mpr
    ((OneDimension.HilbertSpace.coe_mk_ae hf).trans (hf0.trans (Lp.coeFn_zero ℂ 2 volume).symm))

/-- Unitary isomorphism between `SpaceDHilbertSpace 1` ($L^2(\mathrm{Space}\,1, \mathbb{C})$)
and `OneDimension.HilbertSpace` ($L^2(\mathbb{R}, \mathbb{C})$), induced by the measure-preserving
isometry `Space.oneEquiv : Space 1 ≃ₗᵢ[ℝ] ℝ`. -/
def spaceOneHilbertEquiv : SpaceDHilbertSpace 1 ≃ₗᵢ[ℂ] OneDimension.HilbertSpace where
  toFun := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ Space.oneEquiv.symm
    Space.oneEquiv_symm_measurePreserving
  invFun := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ Space.oneEquiv
    Space.oneEquiv_measurePreserving
  map_add' φ ψ := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ Space.oneEquiv.symm
    Space.oneEquiv_symm_measurePreserving).map_add φ ψ
  map_smul' c ψ := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ Space.oneEquiv.symm
    Space.oneEquiv_symm_measurePreserving).map_smul c ψ
  left_inv ψ := by
    refine (Lp.compMeasurePreserving_comp_apply (g := ψ) Space.oneEquiv_symm_measurePreserving
      Space.oneEquiv_measurePreserving).symm.trans ?_
    simp only [LinearIsometryEquiv.symm_comp_self, Lp.compMeasurePreserving_id_apply]
  right_inv ψ := by
    refine (Lp.compMeasurePreserving_comp_apply (g := ψ) Space.oneEquiv_measurePreserving
      Space.oneEquiv_symm_measurePreserving).symm.trans ?_
    simp only [LinearIsometryEquiv.self_comp_symm, Lp.compMeasurePreserving_id_apply]
  norm_map' ψ := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ Space.oneEquiv.symm
    Space.oneEquiv_symm_measurePreserving).norm_map ψ

/-- `spaceOneHilbertEquiv` sends the `n`-th eigenstate of a 1D `HarmonicOscillator 1` to the
`n`-th eigenfunction class of `Q.oneDim 0` in `OneDimension.HilbertSpace`. -/
lemma spaceOneHilbertEquiv_eigenstate (Q : HarmonicOscillator 1) (n : ℕ) :
    spaceOneHilbertEquiv (Q.eigenstate (fun _ => n) : Q.HS) =
      OneDimension.HilbertSpace.mk ((Q.oneDim 0).eigenfunction_memHS n) := by
  refine OneDimension.HilbertSpace.ext_iff.mpr ?_
  have h1 := Lp.coeFn_compMeasurePreserving (Q.eigenstate (fun _ => n) : Q.HS)
    Space.oneEquiv_symm_measurePreserving
  have h2 := SchwartzSubmodule.schwartzEquiv_coe_ae (μ := volume) (Q.eigenfunction (fun _ => n))
  have h2' : ((Q.eigenstate (fun _ => n) : Q.HS) : Space 1 → ℂ) ∘ Space.oneEquiv.symm =ᵐ[volume]
      (Q.eigenfunction (fun _ => n) : Space 1 → ℂ) ∘ Space.oneEquiv.symm :=
    Space.oneEquiv_symm_measurePreserving.quasiMeasurePreserving.ae_eq_comp h2
  have h3 := OneDimension.HilbertSpace.coe_mk_ae ((Q.oneDim 0).eigenfunction_memHS n)
  filter_upwards [h1, h2', h3] with x hx1 hx2 hx3
  change (Lp.compMeasurePreserving Space.oneEquiv.symm Space.oneEquiv_symm_measurePreserving
    (Q.eigenstate (fun _ => n) : Q.HS)) x = _
  rw [hx1, hx2, hx3]
  simp only [Function.comp_apply, HarmonicOscillator.eigenfunction_eq_prod_oneDim,
    Fin.prod_univ_one]
  congr 1

/-- **Completeness of the 1D harmonic oscillator eigenstates in `SpaceDHilbertSpace 1`.** For any
one-dimensional quantum harmonic oscillator `Q : HarmonicOscillator 1`, the closed complex linear
span of the eigenstates `Q.eigenstate (fun _ => n)` ($n \in \mathbb{N}$) is all of `Q.HS`. -/
theorem eigenstates_complete_oneDim (Q : HarmonicOscillator 1) :
    (Submodule.span ℂ
      (Set.range (fun n : ℕ => (Q.eigenstate (fun _ => n) : Q.HS)))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro ψ hψ
  have hspan : Submodule.span ℂ (Set.range fun n : ℕ =>
      OneDimension.HilbertSpace.mk ((Q.oneDim 0).eigenfunction_memHS n)) ≤
        (ℂ ∙ spaceOneHilbertEquiv ψ)ᗮ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right,
      ← spaceOneHilbertEquiv_eigenstate Q n, spaceOneHilbertEquiv.inner_map_map]
    exact (Submodule.mem_orthogonal' _ _).mp hψ _ (Submodule.subset_span ⟨n, rfl⟩)
  have hψ' := (Submodule.mem_orthogonal' _ _).2 fun u hu =>
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hspan hu)
  rw [Submodule.topologicalClosure_eq_top_iff.mp (oneDim_eigenfunction_completeness (Q.oneDim 0))]
    at hψ'
  exact spaceOneHilbertEquiv.injective (by simpa using hψ')

/-!

## B. Hermite Hilbert basis and wave-to-matrix unitary isomorphism

-/

/-- The eigenstates of a 1D harmonic oscillator form an orthonormal sequence indexed by `ℕ`. -/
lemma eigenstates_orthonormal_nat (Q : HarmonicOscillator 1) :
    Orthonormal ℂ (fun n : ℕ => (Q.eigenstate (fun _ => n) : Q.HS)) := by
  rw [orthonormal_iff_ite]
  intro m n
  simp [Q.eigenstates_orthonormal, KroneckerDelta.kroneckerDelta, funext_iff]

/-- **The Hermite Hilbert basis of $L^2(\mathbb{R})$.** For any 1D harmonic oscillator
`Q : HarmonicOscillator 1`, the eigenstates `Q.eigenstate (fun _ => n)` ($n \in \mathbb{N}$) form
a `HilbertBasis ℕ ℂ Q.HS`. -/
def hermiteHilbertBasis (Q : HarmonicOscillator 1) : HilbertBasis ℕ ℂ Q.HS :=
  HilbertBasis.mk (eigenstates_orthonormal_nat Q) (eigenstates_complete_oneDim Q).ge

/-- The `n`-th vector of `hermiteHilbertBasis Q` is `Q.eigenstate (fun _ => n)`. -/
@[simp]
lemma hermiteHilbertBasis_apply (Q : HarmonicOscillator 1) (n : ℕ) :
    hermiteHilbertBasis Q n = (Q.eigenstate (fun _ => n) : Q.HS) := by
  simp [hermiteHilbertBasis]

/-- **The wave-to-matrix unitary isomorphism $L^2(\mathbb{R}) \simeq_{\ell i} \ell^2(\mathbb{N})$.**
For any 1D harmonic oscillator `Q : HarmonicOscillator 1`, `waveToMatrixEquiv Q` maps a wave
function $\psi \in L^2(\mathbb{R})$ to its sequence of expansion coefficients
$(\langle \psi_n, \psi \rangle)_{n \in \mathbb{N}} \in \ell^2(\mathbb{N}, \mathbb{C})$ in the
Hermite eigenbasis. -/
def waveToMatrixEquiv (Q : HarmonicOscillator 1) : Q.HS ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ) :=
  (hermiteHilbertBasis Q).repr

/-- Coordinate formula for `waveToMatrixEquiv`: $(U_Q \psi)_n = \langle \psi_n, \psi \rangle$. -/
@[simp]
lemma waveToMatrixEquiv_apply (Q : HarmonicOscillator 1) (ψ : Q.HS) (n : ℕ) :
    waveToMatrixEquiv Q ψ n = ⟪(Q.eigenstate (fun _ => n) : Q.HS), ψ⟫_ℂ := by
  simpa [waveToMatrixEquiv] using (hermiteHilbertBasis Q).repr_apply_apply ψ n

/-- `waveToMatrixEquiv` sends the `n`-th wave eigenstate to the `n`-th standard basis vector
`lp.single 2 n 1` of $\ell^2(\mathbb{N}, \mathbb{C})$. -/
@[simp]
lemma waveToMatrixEquiv_eigenstate (Q : HarmonicOscillator 1) (n : ℕ) :
    waveToMatrixEquiv Q (Q.eigenstate (fun _ => n) : Q.HS) = lp.single 2 n (1 : ℂ) := by
  simpa [waveToMatrixEquiv] using (hermiteHilbertBasis Q).repr_self n

/-- Inverse of `waveToMatrixEquiv` on a standard basis vector:
$U_Q^{-1}(e_n) = \psi_n$. -/
@[simp]
lemma waveToMatrixEquiv_symm_single (Q : HarmonicOscillator 1) (n : ℕ) :
    (waveToMatrixEquiv Q).symm (lp.single 2 n (1 : ℂ)) = (Q.eigenstate (fun _ => n) : Q.HS) := by
  simp [waveToMatrixEquiv]

/-- **Preservation of inner products and transition amplitudes** between wave mechanics
($L^2(\mathbb{R})$) and matrix mechanics ($\ell^2(\mathbb{N})$); for unit vectors this gives
identical Born transition probabilities. -/
lemma waveToMatrixEquiv_inner (Q : HarmonicOscillator 1) (φ ψ : Q.HS) :
    ⟪waveToMatrixEquiv Q φ, waveToMatrixEquiv Q ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  (waveToMatrixEquiv Q).inner_map_map φ ψ

/-- **Wavefunction expansion from $\ell^2$ amplitudes:** for every
$c \in \ell^2(\mathbb{N}, \mathbb{C})$, $U_Q^{-1} c = \sum_{n=0}^\infty c_n \psi_n$ with
unconditional $L^2$-convergence. -/
lemma waveToMatrixEquiv_symm_eq_tsum (Q : HarmonicOscillator 1) (c : ℓ²(ℕ, ℂ)) :
    (waveToMatrixEquiv Q).symm c = ∑' n : ℕ, c n • (Q.eigenstate (fun _ => n) : Q.HS) := by
  simpa [waveToMatrixEquiv] using ((hermiteHilbertBasis Q).hasSum_repr_symm c).tsum_eq.symm

/-!

## C. Heisenberg–Born–Jordan infinite matrices and wave-mechanics matrix elements

-/

/-- **Heisenberg–Born–Jordan lowering (annihilation) matrix**
$A_{m,n} = \sqrt{n}\,\delta_{m+1,n}$. -/
def loweringMatrix (m n : ℕ) : ℂ :=
  if m + 1 = n then ((Real.sqrt (n : ℝ) : ℝ) : ℂ) else 0

/-- **Heisenberg–Born–Jordan raising (creation) matrix**
$(A^\dagger)_{m,n} = \sqrt{n+1}\,\delta_{m,n+1}$. -/
def raisingMatrix (m n : ℕ) : ℂ :=
  if m = n + 1 then ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) else 0

/-- **Heisenberg–Born–Jordan position matrix** for a 1D harmonic oscillator `Q`:
$$
Q_{m,n} = \frac{\xi}{\sqrt{2}}\bigl(\sqrt{n}\,\delta_{m+1,n} + \sqrt{n+1}\,\delta_{m,n+1}\bigr).
$$ -/
def positionMatrix (Q : HarmonicOscillator 1) (m n : ℕ) : ℂ :=
  ((Q.ξ 0 : ℝ) : ℂ) / (Real.sqrt 2 : ℂ) * (loweringMatrix m n + raisingMatrix m n)

/-- **Heisenberg–Born–Jordan momentum matrix** for a 1D harmonic oscillator `Q`:
$$
P_{m,n} = \frac{i\hbar}{\sqrt{2}\,\xi}
  \bigl(\sqrt{n+1}\,\delta_{m,n+1} - \sqrt{n}\,\delta_{m+1,n}\bigr).
$$ -/
def momentumMatrix (Q : HarmonicOscillator 1) (m n : ℕ) : ℂ :=
  (I * (ℏ : ℂ) / ((Real.sqrt 2 : ℂ) * ((Q.ξ 0 : ℝ) : ℂ))) * (raisingMatrix m n - loweringMatrix m n)

/-- **Heisenberg–Born–Jordan diagonal harmonic oscillator energy matrix**:
$H_{m,n} = \hbar\omega(n + \tfrac{1}{2})\,\delta_{m,n}$. -/
def hamiltonianMatrix (Q : HarmonicOscillator 1) (m n : ℕ) : ℂ :=
  if m = n then (Q.eigenEnergy (fun _ => n) : ℂ) else 0

/-- The raising matrix is the conjugate transpose of the lowering matrix:
$(A^\dagger)_{m,n} = \overline{A_{n,m}}$. -/
lemma raisingMatrix_eq_conj_transpose_loweringMatrix (m n : ℕ) :
    raisingMatrix m n = starRingEnd ℂ (loweringMatrix n m) := by
  unfold raisingMatrix loweringMatrix
  by_cases h : m = n + 1
  · subst h
    simp [Complex.conj_ofReal]
  · have h' : n + 1 ≠ m := fun he => h he.symm
    simp [h, h']

/-- The Heisenberg position matrix is Hermitian: $Q_{m,n} = \overline{Q_{n,m}}$. -/
lemma positionMatrix_hermitian (Q : HarmonicOscillator 1) (m n : ℕ) :
    positionMatrix Q m n = starRingEnd ℂ (positionMatrix Q n m) := by
  unfold positionMatrix
  rw [map_mul, map_div₀, map_add, Complex.conj_ofReal, Complex.conj_ofReal,
    ← raisingMatrix_eq_conj_transpose_loweringMatrix m n,
    ← Complex.conj_conj (loweringMatrix m n), ← raisingMatrix_eq_conj_transpose_loweringMatrix n m,
    add_comm]

/-- The Heisenberg momentum matrix is Hermitian: $P_{m,n} = \overline{P_{n,m}}$. -/
lemma momentumMatrix_hermitian (Q : HarmonicOscillator 1) (m n : ℕ) :
    momentumMatrix Q m n = starRingEnd ℂ (momentumMatrix Q n m) := by
  unfold momentumMatrix
  rw [map_mul, map_div₀, map_mul, map_mul, map_sub, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_ofReal,
    ← raisingMatrix_eq_conj_transpose_loweringMatrix m n,
    ← Complex.conj_conj (loweringMatrix m n), ← raisingMatrix_eq_conj_transpose_loweringMatrix n m]
  ring

private lemma update_const_fin1 (n k : ℕ) :
    Function.update (fun _ : Fin 1 => n) 0 k = (fun _ : Fin 1 => k) := by
  funext j
  rw [Subsingleton.elim j 0, Function.update_self]

/-- **Matrix elements of the wave lowering operator:**
$\langle \psi_m, a \psi_n \rangle = A_{m,n}$. -/
lemma inner_eigenstate_lowering (Q : HarmonicOscillator 1) (m n : ℕ) :
    ⟪(Q.eigenstate (fun _ => m) : Q.HS), Q.loweringOperator 0 (Q.eigenstate (fun _ => n))⟫_ℂ =
      loweringMatrix m n := by
  simp only [HarmonicOscillator.loweringOperator_apply, HarmonicOscillator.eigenstate_eq,
    LinearEquiv.symm_apply_apply, HarmonicOscillator.lowering_eigenfunction, update_const_fin1,
    map_smul, Submodule.coe_smul, inner_smul_right]
  rw [← HarmonicOscillator.eigenstate_eq, ← HarmonicOscillator.eigenstate_eq,
    Q.eigenstates_orthonormal]
  rcases n with _ | n <;>
    simp [loweringMatrix, KroneckerDelta.kroneckerDelta, funext_iff]

/-- **Matrix elements of the wave raising operator:**
$\langle \psi_m, a^\dagger \psi_n \rangle = (A^\dagger)_{m,n}$. -/
lemma inner_eigenstate_raising (Q : HarmonicOscillator 1) (m n : ℕ) :
    ⟪(Q.eigenstate (fun _ => m) : Q.HS), Q.raisingOperator 0 (Q.eigenstate (fun _ => n))⟫_ℂ =
      raisingMatrix m n := by
  simp only [HarmonicOscillator.raisingOperator_apply, HarmonicOscillator.eigenstate_eq,
    LinearEquiv.symm_apply_apply, HarmonicOscillator.raising_eigenfunction, update_const_fin1,
    map_smul, Submodule.coe_smul, inner_smul_right]
  rw [← HarmonicOscillator.eigenstate_eq, ← HarmonicOscillator.eigenstate_eq,
    Q.eigenstates_orthonormal]
  simp [raisingMatrix, KroneckerDelta.kroneckerDelta, funext_iff]

private lemma schwartzEquiv_loweringCLM (Q : HarmonicOscillator 1) (n : ℕ) :
    (schwartzEquiv volume (Q.loweringCLM 0 (Q.eigenfunction (fun _ => n))) : Q.HS) =
      Q.loweringOperator 0 (Q.eigenstate (fun _ => n)) := by
  rw [HarmonicOscillator.loweringOperator_apply, HarmonicOscillator.eigenstate_eq,
    LinearEquiv.symm_apply_apply]

private lemma schwartzEquiv_raisingCLM (Q : HarmonicOscillator 1) (n : ℕ) :
    (schwartzEquiv volume (Q.raisingCLM 0 (Q.eigenfunction (fun _ => n))) : Q.HS) =
      Q.raisingOperator 0 (Q.eigenstate (fun _ => n)) := by
  rw [HarmonicOscillator.raisingOperator_apply, HarmonicOscillator.eigenstate_eq,
    LinearEquiv.symm_apply_apply]

/-- **Wave-to-matrix correspondence for the position operator:** in the Hermite eigenbasis, the
wave multiplication operator $\hat{x}$ has exact matrix elements equal to the Heisenberg–Born–Jordan
position matrix $Q_{m,n}$. -/
theorem inner_eigenstate_position (Q : HarmonicOscillator 1) (m n : ℕ) :
    ⟪(Q.eigenstate (fun _ => m) : Q.HS),
        (schwartzEquiv volume (𝐱 0 (Q.eigenfunction (fun _ => n))) : Q.HS)⟫_ℂ =
      positionMatrix Q m n := by
  have hpos := Q.position_eq_lowering_add_raising 0
  rw [hpos]
  simp only [_root_.smul_apply, _root_.add_apply, map_smul, map_add,
    Submodule.coe_smul, Submodule.coe_add, inner_smul_right, inner_add_right]
  rw [schwartzEquiv_loweringCLM, schwartzEquiv_raisingCLM, inner_eigenstate_lowering,
    inner_eigenstate_raising, positionMatrix]

/-- **Wave-to-matrix correspondence for the momentum operator:** in the Hermite eigenbasis, the
wave differential operator $\hat{p} = -i\hbar\frac{d}{dx}$ has exact matrix elements equal to the
Heisenberg–Born–Jordan momentum matrix $P_{m,n}$. -/
theorem inner_eigenstate_momentum (Q : HarmonicOscillator 1) (m n : ℕ) :
    ⟪(Q.eigenstate (fun _ => m) : Q.HS), 𝓟 0 (Q.eigenstate (fun _ => n))⟫_ℂ =
      momentumMatrix Q m n := by
  simp only [momentumOperator_apply, HarmonicOscillator.eigenstate_eq, LinearEquiv.symm_apply_apply,
    Q.momentum_eq_raising_sub_lowering 0, _root_.smul_apply, _root_.sub_apply, map_smul, map_sub,
    Submodule.coe_smul, Submodule.coe_sub, inner_smul_right, inner_sub_right]
  rw [schwartzEquiv_loweringCLM, schwartzEquiv_raisingCLM, ← HarmonicOscillator.eigenstate_eq,
    inner_eigenstate_raising, inner_eigenstate_lowering, momentumMatrix]

/-- **Wave-to-matrix correspondence for the harmonic oscillator Hamiltonian:** in the Hermite
eigenbasis, the wave Hamiltonian $\hat{H} = \frac{\hat{p}^2}{2m} + \frac{1}{2}m\omega^2 \hat{x}^2$
has diagonal matrix elements equal to $H_{m,n} = E_n\,\delta_{m,n}$. -/
theorem inner_eigenstate_hamiltonian (Q : HarmonicOscillator 1) (m n : ℕ) :
    ⟪(Q.eigenstate (fun _ => m) : Q.HS),
        Q.hamiltonian ⟨Q.eigenstate (fun _ => n), Q.eigenstate_mem_hamiltonian_domain _⟩⟫_ℂ =
      hamiltonianMatrix Q m n := by
  rw [Q.hamiltonian_eigenstate, inner_smul_right, Q.eigenstates_orthonormal]
  simp [hamiltonianMatrix, KroneckerDelta.kroneckerDelta, funext_iff]

/-- **Intertwining of wave position with the Heisenberg position matrix on eigenstates.** -/
lemma waveToMatrixEquiv_position_eigenstate (Q : HarmonicOscillator 1) (m n : ℕ) :
    waveToMatrixEquiv Q (schwartzEquiv volume (𝐱 0 (Q.eigenfunction (fun _ => n))) : Q.HS) m =
      positionMatrix Q m n := by
  rw [waveToMatrixEquiv_apply, inner_eigenstate_position]

/-- **Intertwining of wave momentum with the Heisenberg momentum matrix on eigenstates.** -/
lemma waveToMatrixEquiv_momentum_eigenstate (Q : HarmonicOscillator 1) (m n : ℕ) :
    waveToMatrixEquiv Q (𝓟 0 (Q.eigenstate (fun _ => n))) m = momentumMatrix Q m n := by
  rw [waveToMatrixEquiv_apply, inner_eigenstate_momentum]

/-- **Intertwining of wave Hamiltonian with the Heisenberg diagonal matrix on eigenstates.** -/
lemma waveToMatrixEquiv_hamiltonian_eigenstate (Q : HarmonicOscillator 1) (m n : ℕ) :
    waveToMatrixEquiv Q
        (Q.hamiltonian ⟨Q.eigenstate (fun _ => n), Q.eigenstate_mem_hamiltonian_domain _⟩) m =
      hamiltonianMatrix Q m n := by
  rw [waveToMatrixEquiv_apply, inner_eigenstate_hamiltonian]

private lemma hasSum_lowering_mul_raising (m n : ℕ) :
    HasSum (fun k : ℕ => loweringMatrix m k * raisingMatrix k n)
      (if m = n then ((n : ℂ) + 1) else 0) := by
  convert hasSum_single (f := fun k : ℕ => loweringMatrix m k * raisingMatrix k n) (m + 1)
    (fun k hk => by simp [loweringMatrix, hk.symm]) using 1
  split_ifs with h
  · subst h
    simp only [loweringMatrix, raisingMatrix, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  · simp [raisingMatrix, h]

private lemma hasSum_raising_mul_lowering (m n : ℕ) :
    HasSum (fun k : ℕ => raisingMatrix m k * loweringMatrix k n)
      (if m = n then (n : ℂ) else 0) := by
  convert hasSum_single (f := fun k : ℕ => raisingMatrix m k * loweringMatrix k n) (m - 1)
    (fun k hk => by simp [raisingMatrix, show m ≠ k + 1 by lia]) using 1
  rcases m with _ | m
  · simp +contextual [raisingMatrix, eq_comm]
  · split_ifs with h
    · subst h
      simp only [loweringMatrix, raisingMatrix, Nat.add_sub_cancel, ↓reduceIte, Nat.cast_add,
        Nat.cast_one]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; rfl
    · simp [loweringMatrix, h]

private lemma sqrt_two_ofReal_ne_zero : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (by positivity)

/-- **Heisenberg–Born–Jordan matrix canonical commutation relation.** For any 1D harmonic
oscillator `Q : HarmonicOscillator 1` and all $m, n \in \mathbb{N}$, the Heisenberg position
and momentum matrices satisfy
$$
\sum_{k=0}^\infty \bigl(Q_{m,k} P_{k,n} - P_{m,k} Q_{k,n}\bigr) = i\hbar\,\delta_{m,n}.
$$ -/
theorem matrix_canonical_commutation_relation (Q : HarmonicOscillator 1) (m n : ℕ) :
    (∑' k : ℕ, (positionMatrix Q m k * momentumMatrix Q k n -
        momentumMatrix Q m k * positionMatrix Q k n)) =
      if m = n then I * (ℏ : ℂ) else 0 := by
  have hcoeff :
      ((Q.ξ 0 : ℝ) : ℂ) / (Real.sqrt 2 : ℂ) *
          (I * (ℏ : ℂ) / ((Real.sqrt 2 : ℂ) * ((Q.ξ 0 : ℝ) : ℂ))) =
        I * (ℏ : ℂ) / 2 := by
    have hξ := Q.ξ_ofReal_ne_zero 0
    have hs := sqrt_two_ofReal_ne_zero
    rw [← HarmonicOscillator.sqrt_two_sq_ofReal]
    field_simp
  refine (((hasSum_lowering_mul_raising m n).sub (hasSum_raising_mul_lowering m n)).mul_left
    (I * (ℏ : ℂ))).congr_fun (fun k => ?_) |>.tsum_eq.trans ?_
  · rw [positionMatrix, momentumMatrix, momentumMatrix, positionMatrix]
    linear_combination (2 * (loweringMatrix m k * raisingMatrix k n -
      raisingMatrix m k * loweringMatrix k n)) * hcoeff
  · split_ifs <;> simp

/-- **Heisenberg–Born–Jordan matrix Hamiltonian identity.** For any 1D harmonic oscillator
`Q : HarmonicOscillator 1` and all $m, n \in \mathbb{N}$,
$$
\frac{1}{2m}(P^2)_{m,n} + \frac{1}{2}m\omega^2 (Q^2)_{m,n} = E_n\,\delta_{m,n} = H_{m,n}.
$$ -/
theorem matrix_hamiltonian_eq_kinetic_add_potential (Q : HarmonicOscillator 1) (m n : ℕ) :
    ((2 * Q.m : ℝ) : ℂ)⁻¹ * (∑' k : ℕ, momentumMatrix Q m k * momentumMatrix Q k n) +
        ((2⁻¹ * Q.m * (Q.ω 0) ^ 2 : ℝ) : ℂ) *
          (∑' k : ℕ, positionMatrix Q m k * positionMatrix Q k n) =
      hamiltonianMatrix Q m n := by
  have hfin (A B : ℕ → ℕ → ℂ) (hA : ∀ k, k ≠ m + 1 → k ≠ m - 1 → A m k = 0) :
      Summable fun k => A m k * B k n :=
    summable_of_ne_finset_zero (s := {m + 1, m - 1}) fun k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hA k hk.1 hk.2, zero_mul]
  have hsP := hfin (momentumMatrix Q) (momentumMatrix Q) fun k h1 h2 => by
    simp [momentumMatrix, loweringMatrix, raisingMatrix, h1.symm, show m ≠ k + 1 by lia]
  have hsQ := hfin (positionMatrix Q) (positionMatrix Q) fun k h1 h2 => by
    simp [positionMatrix, loweringMatrix, raisingMatrix, h1.symm, show m ≠ k + 1 by lia]
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hsP.mul_left _).tsum_add (hsQ.mul_left _)]
  have hξ := Q.ξ_sq_mul_ofReal 0
  have hξ0 := Q.ξ_ofReal_ne_zero 0
  have hm0 : ((Q.m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Q.m_ne_zero
  have hs := sqrt_two_ofReal_ne_zero
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := HarmonicOscillator.sqrt_two_sq_ofReal
  have hc1 :
      ((2 * Q.m : ℝ) : ℂ)⁻¹ * (I * (ℏ : ℂ) / ((Real.sqrt 2 : ℂ) * ((Q.ξ 0 : ℝ) : ℂ))) ^ 2 =
        -((ℏ * Q.ω 0 : ℝ) : ℂ) / 4 := by
    push_cast
    rw [← hξ]
    field_simp [hξ0, hm0, hs]
    rw [hs2, I_sq]
    ring
  have hc2 :
      ((2⁻¹ * Q.m * (Q.ω 0) ^ 2 : ℝ) : ℂ) * (((Q.ξ 0 : ℝ) : ℂ) / (Real.sqrt 2 : ℂ)) ^ 2 =
        ((ℏ * Q.ω 0 : ℝ) : ℂ) / 4 := by
    push_cast
    rw [← hξ]
    field_simp [hs]
    rw [hs2]
    ring
  refine (((hasSum_lowering_mul_raising m n).add (hasSum_raising_mul_lowering m n)).mul_left
    (((ℏ * Q.ω 0 : ℝ) : ℂ) / 2)).congr_fun (fun k => ?_) |>.tsum_eq.trans ?_
  · rw [positionMatrix, momentumMatrix, momentumMatrix, positionMatrix]
    linear_combination (raisingMatrix m k - loweringMatrix m k) *
      (raisingMatrix k n - loweringMatrix k n) * hc1 +
      (loweringMatrix m k + raisingMatrix m k) * (loweringMatrix k n + raisingMatrix k n) * hc2
  · rw [hamiltonianMatrix]
    split_ifs
    · simp only [HarmonicOscillator.eigenEnergy_eq, Fin.sum_univ_one]
      push_cast
      ring
    · simp

/-!

## D. Unbounded operator equivalence and essential self-adjointness

-/

section UnitaryConjExt

/-- Conjugating by `u` and then `u.symm` recovers the original partially-defined operator. -/
lemma unitaryConj_symm_unitaryConj {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (u : H ≃ₗᵢ[ℂ] H') (A : H →ₗ.[ℂ] H) :
    LinearIsometryEquiv.unitaryConj u.symm (LinearIsometryEquiv.unitaryConj u A) = A := by
  apply LinearPMap.ext
  · ext x
    simp [LinearIsometryEquiv.mem_unitaryConj_domain_iff]
  · intro x hx hg
    simp only [LinearIsometryEquiv.unitaryConj_map_apply, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.symm_apply_apply]

/-- Unitary conjugation is monotone in the extension order on partially-defined operators. -/
lemma unitaryConj_mono {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    (u : H ≃ₗᵢ[ℂ] H') {A B : H →ₗ.[ℂ] H} (h : A ≤ B) :
    LinearIsometryEquiv.unitaryConj u A ≤ LinearIsometryEquiv.unitaryConj u B := by
  refine ⟨fun x hx => h.1 hx, fun x y hxy => ?_⟩
  simp only [LinearIsometryEquiv.unitaryConj_map_apply]
  congr 1
  exact h.2 (congrArg u.symm hxy)

/-- **Unitary conjugation commutes with the Hilbert-space adjoint:**
$(u A u^{-1})^\dagger = u A^\dagger u^{-1}$ for every densely defined operator `A`. -/
lemma unitaryConj_adjoint {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (u : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H} (hdense : A.HasDenseDomain) :
    (LinearIsometryEquiv.unitaryConj u A).adjoint =
      LinearIsometryEquiv.unitaryConj u A.adjoint := by
  have hdense' : (LinearIsometryEquiv.unitaryConj u A).HasDenseDomain :=
    hdense.unitaryConj u
  apply le_antisymm
  · have h1 : A.IsFormalAdjoint
        (LinearIsometryEquiv.unitaryConj u.symm (LinearIsometryEquiv.unitaryConj u A).adjoint) := by
      have hfa := ((LinearPMap.adjoint_isFormalAdjoint hdense').unitaryConj (u := u.symm)).symm
      rwa [unitaryConj_symm_unitaryConj] at hfa
    have h2 : LinearIsometryEquiv.unitaryConj u.symm
        (LinearIsometryEquiv.unitaryConj u A).adjoint ≤ A.adjoint :=
      h1.le_adjoint hdense
    have h3 := unitaryConj_mono u h2
    exact (unitaryConj_symm_unitaryConj u.symm _).symm.trans_le h3
  · exact (((LinearPMap.adjoint_isFormalAdjoint hdense).unitaryConj (u := u)).symm).le_adjoint
      hdense'

/-- **Unitary conjugation preserves self-adjointness** of unbounded operators. -/
lemma isSelfAdjoint_unitaryConj {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (u : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (LinearIsometryEquiv.unitaryConj u A) := by
  rw [LinearPMap.isSelfAdjoint_def, unitaryConj_adjoint u hA.dense_domain,
    LinearPMap.isSelfAdjoint_def.mp hA]

/-- **Unitary conjugation commutes with operator closure** for unbounded (densely defined and
closable) operators. -/
lemma unitaryConj_closure {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (u : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H} (hA : A.IsUnbounded) :
    (LinearIsometryEquiv.unitaryConj u A).closure =
      LinearIsometryEquiv.unitaryConj u A.closure := by
  have hA' : (LinearIsometryEquiv.unitaryConj u A).IsUnbounded := by
    refine ⟨hA.1.unitaryConj u, ?_⟩
    exact LinearPMap.isClosable_of_exists_dense_formalAdjoint
      (hA.1.unitaryConj u)
      ⟨LinearIsometryEquiv.unitaryConj u A.adjoint, hA.adjoint.1.unitaryConj u,
        (LinearPMap.adjoint_isFormalAdjoint hA.1).unitaryConj (u := u)⟩
  rw [← hA'.adjoint_adjoint_eq_closure, unitaryConj_adjoint u hA.1,
    unitaryConj_adjoint u hA.adjoint.1, hA.adjoint_adjoint_eq_closure]

/-- **Unitary conjugation preserves essential self-adjointness** of unbounded operators. -/
lemma isEssentiallySelfAdjoint_unitaryConj {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (u : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H}
    (hA : A.IsEssentiallySelfAdjoint) :
    (LinearIsometryEquiv.unitaryConj u A).IsEssentiallySelfAdjoint := by
  rw [LinearPMap.isEssentiallySelfAdjoint_def, unitaryConj_closure u hA.isUnbounded]
  exact isSelfAdjoint_unitaryConj u hA

end UnitaryConjExt

/-- Maximal domain of the unbounded diagonal matrix operator with real eigenvalues `E : ℕ → ℝ`
on $\ell^2(\mathbb{N}, \mathbb{C})$:
$\{c \in \ell^2(\mathbb{N}, \mathbb{C}) \mid (E_n c_n) \in \ell^2(\mathbb{N}, \mathbb{C})\}$. -/
def matrixDiagonalDomain (E : ℕ → ℝ) : Submodule ℂ (ℓ²(ℕ, ℂ)) where
  carrier := {c : ℓ²(ℕ, ℂ) | Memℓp (fun n => (E n : ℂ) * c n) 2}
  zero_mem' := by
    have h0 : (fun n : ℕ => (E n : ℂ) * ((0 : ℓ²(ℕ, ℂ)) n)) = ⇑(0 : ℓ²(ℕ, ℂ)) := by
      funext n; simp
    change Memℓp (fun n : ℕ => (E n : ℂ) * ((0 : ℓ²(ℕ, ℂ)) n)) 2
    rw [h0]
    exact (0 : ℓ²(ℕ, ℂ)).2
  add_mem' {c d} hc hd := by
    change Memℓp (fun n : ℕ => (E n : ℂ) * ((c + d) n)) 2
    have heq : (fun n : ℕ => (E n : ℂ) * ((c + d) n)) =
        (fun n => (E n : ℂ) * c n) + (fun n => (E n : ℂ) * d n) := by
      funext n; simp [mul_add]
    rw [heq]
    exact hc.add hd
  smul_mem' a {c} hc := by
    change Memℓp (fun n : ℕ => (E n : ℂ) * ((a • c) n)) 2
    have heq : (fun n : ℕ => (E n : ℂ) * ((a • c) n)) =
        a • (fun n => (E n : ℂ) * c n) := by
      funext n; simp [lp.coeFn_smul, mul_left_comm]
    rw [heq]
    exact hc.const_smul a

/-- **Unbounded diagonal matrix operator on $\ell^2(\mathbb{N}, \mathbb{C})$** with real
eigenvalues `E : ℕ → ℝ`, acting as $(D_E c)_n = E_n c_n$ on its maximal domain
`matrixDiagonalDomain E`. -/
def matrixDiagonalOp (E : ℕ → ℝ) : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) where
  domain := matrixDiagonalDomain E
  toFun := {
    toFun c := ⟨fun n => (E n : ℂ) * c.1 n, c.2⟩
    map_add' c d := by
      ext n
      change (E n : ℂ) * ((c : ℓ²(ℕ, ℂ)) + (d : ℓ²(ℕ, ℂ))) n = (E n : ℂ) * c.1 n + (E n : ℂ) * d.1 n
      rw [lp.coeFn_add, Pi.add_apply]
      ring
    map_smul' a c := by
      ext n
      change (E n : ℂ) * (a • (c : ℓ²(ℕ, ℂ))) n = a * ((E n : ℂ) * c.1 n)
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring
  }

@[simp]
lemma matrixDiagonalOp_apply (E : ℕ → ℝ) (c : (matrixDiagonalOp E).domain) (n : ℕ) :
    matrixDiagonalOp E c n = (E n : ℂ) * (c : ℓ²(ℕ, ℂ)) n :=
  rfl

/-- The standard basis vector `lp.single 2 n 1` lies in `matrixDiagonalDomain E`. -/
lemma single_mem_matrixDiagonalDomain (E : ℕ → ℝ) (n : ℕ) :
    lp.single 2 n (1 : ℂ) ∈ matrixDiagonalDomain E := by
  refine memℓp_gen ?_
  refine summable_of_ne_finset_zero (s := {n}) fun k hk => ?_
  simp only [Finset.mem_singleton] at hk
  simp [lp.single_apply, hk]

/-- Action of `matrixDiagonalOp E` on a standard basis vector: $D_E e_n = E_n e_n$. -/
lemma matrixDiagonalOp_single (E : ℕ → ℝ) (n : ℕ) :
    matrixDiagonalOp E ⟨lp.single 2 n (1 : ℂ), single_mem_matrixDiagonalDomain E n⟩ =
      (E n : ℂ) • lp.single 2 n (1 : ℂ) := by
  ext k
  simp only [matrixDiagonalOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases h : k = n
  · subst h; simp
  · simp [h]

/-- The finite linear span of the standard basis vectors `lp.single 2 n 1` in
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
def finiteBasisSpan : Submodule ℂ (ℓ²(ℕ, ℂ)) :=
  Submodule.span ℂ (Set.range fun n : ℕ => lp.single 2 n (1 : ℂ))

/-- `finiteBasisSpan` is dense in $\ell^2(\mathbb{N}, \mathbb{C})$. -/
lemma finiteBasisSpan_dense : Dense (finiteBasisSpan : Set (ℓ²(ℕ, ℂ))) := by
  let e : HilbertBasis ℕ ℂ (ℓ²(ℕ, ℂ)) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (ℓ²(ℕ, ℂ)))
  have he : ⇑e = fun n : ℕ => lp.single 2 n (1 : ℂ) := funext fun n => e.repr_symm_single n ▸ rfl
  have h := e.dense_span
  rw [he] at h
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 h

/-- `matrixDiagonalOp E` has dense domain in $\ell^2(\mathbb{N}, \mathbb{C})$. -/
lemma matrixDiagonalOp_hasDenseDomain (E : ℕ → ℝ) : (matrixDiagonalOp E).HasDenseDomain := by
  refine finiteBasisSpan_dense.mono ?_
  change (finiteBasisSpan : Set (ℓ²(ℕ, ℂ))) ⊆ (matrixDiagonalDomain E : Set (ℓ²(ℕ, ℂ)))
  exact Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact single_mem_matrixDiagonalDomain E n)

/-- `matrixDiagonalOp E` is symmetric for any real eigenvalue sequence `E : ℕ → ℝ`. -/
lemma matrixDiagonalOp_isSymmetric (E : ℕ → ℝ) : (matrixDiagonalOp E).IsSymmetric := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  simp only [matrixDiagonalOp_apply, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

private lemma matrixDiagonalOp_shift_surjective (E : ℕ → ℝ) (s : ℝ) (hs : s ^ 2 = 1) :
    (matrixDiagonalOp E + ((s : ℂ) * I) • (1 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ))).toFun.range = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro y
  have hre (n : ℕ) : |E n| ≤ ‖(E n : ℂ) + (s : ℂ) * I‖ := by
    simpa using Complex.abs_re_le_norm ((E n : ℂ) + (s : ℂ) * I)
  have hden_pos (n : ℕ) : 1 ≤ ‖(E n : ℂ) + (s : ℂ) * I‖ := by
    have h : |s| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg s) two_ne_zero).1 (by rwa [sq_abs])
    simpa [h] using Complex.abs_im_le_norm ((E n : ℂ) + (s : ℂ) * I)
  have hden_ne (n : ℕ) : (E n : ℂ) + (s : ℂ) * I ≠ 0 :=
    norm_pos_iff.1 (zero_lt_one.trans_le (hden_pos n))
  let c : ℓ²(ℕ, ℂ) := ⟨fun n => y n / ((E n : ℂ) + (s : ℂ) * I), y.2.mono' fun n => by
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (hden_pos n)⟩
  have hc_dom : c ∈ matrixDiagonalDomain E := y.2.mono' fun n => by
    change ‖(E n : ℂ) * (y n / ((E n : ℂ) + (s : ℂ) * I))‖ ≤ ‖y n‖
    rw [mul_div_left_comm, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ (hre n) (norm_nonneg _))
  refine ⟨⟨c, ⟨hc_dom, trivial⟩⟩, ?_⟩
  ext n
  have happ : (matrixDiagonalOp E + ((s : ℂ) * I) • (1 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ))).toFun
      ⟨c, ⟨hc_dom, trivial⟩⟩ =
      matrixDiagonalOp E ⟨c, hc_dom⟩ + ((s : ℂ) * I) • c :=
    rfl
  rw [happ]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    matrixDiagonalOp_apply]
  change (E n : ℂ) * (y n / ((E n : ℂ) + (s : ℂ) * I)) +
      ((s : ℂ) * I) * (y n / ((E n : ℂ) + (s : ℂ) * I)) = y n
  rw [← add_mul, mul_div_cancel₀ _ (hden_ne n)]

/-- **Self-adjointness of unbounded diagonal matrix operators on $\ell^2(\mathbb{N}, \mathbb{C})$.**
For any real eigenvalue sequence $E : \mathbb{N} \to \mathbb{R}$, the operator
`matrixDiagonalOp E` on its maximal domain $\{c \in \ell^2 \mid (E_n c_n) \in \ell^2\}$ is
self-adjoint. -/
lemma matrixDiagonalOp_isSelfAdjoint (E : ℕ → ℝ) : IsSelfAdjoint (matrixDiagonalOp E) := by
  refine (matrixDiagonalOp_isSymmetric E).isSelfAdjoint_of_range_eq_top
    (matrixDiagonalOp_hasDenseDomain E) ?_ ?_
  · have h1 := matrixDiagonalOp_shift_surjective E 1 (by norm_num)
    have heq : matrixDiagonalOp E + I • (1 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)) =
        matrixDiagonalOp E + (((1 : ℝ) : ℂ) * I) • (1 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)) := by
      simp
    rw [heq]
    exact h1
  · have h2 := matrixDiagonalOp_shift_surjective E (-1) (by norm_num)
    have heq : matrixDiagonalOp E - I • (1 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)) =
        matrixDiagonalOp E + (((-1 : ℝ) : ℂ) * I) • (1 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)) := by
      apply LinearPMap.ext
      · change (matrixDiagonalOp E).domain ⊓ (I • (1 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ))).domain =
          (matrixDiagonalOp E).domain ⊓
            ((((-1 : ℝ) : ℂ) * I) • (1 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ))).domain
        rfl
      · intro x hx hg
        change matrixDiagonalOp E ⟨x, hx.1⟩ - I • x =
          matrixDiagonalOp E ⟨x, hx.1⟩ + (((-1 : ℝ) : ℂ) * I) • x
        simp [sub_eq_add_neg]
    rw [heq]
    exact h2

/-- Restriction of `matrixDiagonalOp E` to the dense finite-support core `finiteBasisSpan`. -/
def matrixDiagonalOpFin (E : ℕ → ℝ) : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) :=
  (matrixDiagonalOp E).domRestrict finiteBasisSpan

lemma matrixDiagonalOpFin_le (E : ℕ → ℝ) :
    matrixDiagonalOpFin E ≤ matrixDiagonalOp E :=
  LinearPMap.domRestrict_le

lemma matrixDiagonalOpFin_domain (E : ℕ → ℝ) :
    (matrixDiagonalOpFin E).domain = finiteBasisSpan := by
  change finiteBasisSpan ⊓ matrixDiagonalDomain E = finiteBasisSpan
  rw [inf_eq_left]
  exact Submodule.span_le.mpr (by rintro _ ⟨n, rfl⟩; exact single_mem_matrixDiagonalDomain E n)

lemma matrixDiagonalOpFin_hasDenseDomain (E : ℕ → ℝ) :
    (matrixDiagonalOpFin E).HasDenseDomain := by
  rw [LinearPMap.hasDenseDomain_def, matrixDiagonalOpFin_domain]
  exact finiteBasisSpan_dense

/-- The adjoint of `matrixDiagonalOpFin E` equals `matrixDiagonalOp E`. -/
lemma matrixDiagonalOpFin_adjoint (E : ℕ → ℝ) :
    (matrixDiagonalOpFin E).adjoint = matrixDiagonalOp E := by
  apply le_antisymm
  · refine LinearPMap.le_of_eqLocus_ge ?_
    intro y hy
    let w : ℓ²(ℕ, ℂ) := (matrixDiagonalOpFin E).adjoint ⟨y, hy⟩
    have hw_coord : ∀ n : ℕ, w n = (E n : ℂ) * y n := fun n => by
      have hen : lp.single 2 n (1 : ℂ) ∈ (matrixDiagonalOpFin E).domain := by
        rw [matrixDiagonalOpFin_domain]
        exact Submodule.subset_span ⟨n, rfl⟩
      have hfa := LinearPMap.adjoint_isFormalAdjoint (matrixDiagonalOpFin_hasDenseDomain E)
        ⟨y, hy⟩ ⟨lp.single 2 n (1 : ℂ), hen⟩
      have heval : matrixDiagonalOpFin E ⟨lp.single 2 n (1 : ℂ), hen⟩ =
          (E n : ℂ) • lp.single 2 n (1 : ℂ) := by
        have hle := (matrixDiagonalOpFin_le E).2
          (x := ⟨lp.single 2 n (1 : ℂ), hen⟩)
          (y := ⟨lp.single 2 n (1 : ℂ), single_mem_matrixDiagonalDomain E n⟩) rfl
        rw [hle, matrixDiagonalOp_single]
      have h1 : w n = ⟪lp.single 2 n (1 : ℂ), w⟫_ℂ := by
        rw [lp.inner_single_left, RCLike.inner_apply']; simp
      have h2 : ⟪lp.single 2 n (1 : ℂ), w⟫_ℂ =
          starRingEnd ℂ ⟪w, lp.single 2 n (1 : ℂ)⟫_ℂ := (inner_conj_symm _ _).symm
      rw [h1, h2]
      change starRingEnd ℂ ⟪(matrixDiagonalOpFin E).adjoint ⟨y, hy⟩, lp.single 2 n (1 : ℂ)⟫_ℂ = _
      rw [hfa, heval, inner_smul_right, map_mul, Complex.conj_ofReal, inner_conj_symm,
        lp.inner_single_left, RCLike.inner_apply']
      simp
    have hy_dom : y ∈ (matrixDiagonalOp E).domain := by
      change Memℓp (fun n : ℕ => (E n : ℂ) * y n) 2
      have : (fun n : ℕ => (E n : ℂ) * y n) = ⇑w := funext fun n => (hw_coord n).symm
      rw [this]
      exact w.2
    refine ⟨hy, hy_dom, ?_⟩
    ext n
    change w n = (E n : ℂ) * y n
    exact hw_coord n
  · have h := LinearPMap.adjoint_antitone (Or.inl (matrixDiagonalOpFin_hasDenseDomain E))
      (matrixDiagonalOpFin_le E)
    rwa [LinearPMap.isSelfAdjoint_def.mp (matrixDiagonalOp_isSelfAdjoint E)] at h

/-- **The finite-support span is a core for `matrixDiagonalOp E`:**
the closure of `matrixDiagonalOpFin E` equals `matrixDiagonalOp E`. -/
lemma matrixDiagonalOpFin_closure (E : ℕ → ℝ) :
    (matrixDiagonalOpFin E).closure = matrixDiagonalOp E := by
  have hsym : (matrixDiagonalOpFin E).IsSymmetric :=
    (matrixDiagonalOp_isSymmetric E).of_le (matrixDiagonalOpFin_le E)
  have hunb : (matrixDiagonalOpFin E).IsUnbounded :=
    hsym.isUnbounded_iff_hasDenseDomain.mpr (matrixDiagonalOpFin_hasDenseDomain E)
  rw [← hunb.adjoint_adjoint_eq_closure, matrixDiagonalOpFin_adjoint,
    LinearPMap.isSelfAdjoint_def.mp (matrixDiagonalOp_isSelfAdjoint E)]

/-- **Essential self-adjointness of `matrixDiagonalOpFin E`.** -/
lemma matrixDiagonalOpFin_isEssentiallySelfAdjoint (E : ℕ → ℝ) :
    (matrixDiagonalOpFin E).IsEssentiallySelfAdjoint := by
  rw [LinearPMap.isEssentiallySelfAdjoint_def, matrixDiagonalOpFin_closure]
  exact matrixDiagonalOp_isSelfAdjoint E

/-- In 1D, the domain of Physlib's harmonic oscillator Hamiltonian `Q.hamiltonian` equals the
Schwartz submodule `SchwartzSubmodule 1`. -/
lemma hamiltonian_domain_eq_schwartzSubmodule (Q : HarmonicOscillator 1) :
    Q.hamiltonian.domain = SchwartzSubmodule 1 := by
  refine le_antisymm ?_ Q.schwartzSubmodule_le_hamiltonian_domain
  rw [HarmonicOscillator.hamiltonain_eq, LinearPMap.add_domain]
  calc Q.kineticOperator.domain ⊓ Q.potentialOperator.domain
      ≤ Q.kineticOperator.domain := inf_le_left
    _ = SchwartzSubmodule 1 := by
        rw [HarmonicOscillator.kineticOperator, LinearPMap.smul_domain,
          momentumSqOperator_domain_eq]

/-- `Q.hamiltonian` is symmetric on `SpaceDHilbertSpace 1`. -/
lemma hamiltonian_isSymmetric (Q : HarmonicOscillator 1) : Q.hamiltonian.IsSymmetric := by
  intro ψ φ
  have hψ : (ψ : Q.HS) ∈ SchwartzSubmodule 1 :=
    hamiltonian_domain_eq_schwartzSubmodule Q ▸ ψ.2
  have hφ : (φ : Q.HS) ∈ SchwartzSubmodule 1 :=
    hamiltonian_domain_eq_schwartzSubmodule Q ▸ φ.2
  obtain ⟨f, hf⟩ := (schwartzEquiv volume).surjective ⟨(ψ : Q.HS), hψ⟩
  obtain ⟨g, hg⟩ := (schwartzEquiv volume).surjective ⟨(φ : Q.HS), hφ⟩
  have hψ_eq : (ψ : Q.HS) = (schwartzEquiv volume f : Q.HS) :=
    (congrArg Subtype.val hf).symm
  have hφ_eq : (φ : Q.HS) = (schwartzEquiv volume g : Q.HS) :=
    (congrArg Subtype.val hg).symm
  have hψ_sub : ψ = ⟨schwartzEquiv volume f, hψ_eq ▸ ψ.2⟩ := Subtype.ext hψ_eq
  have hφ_sub : φ = ⟨schwartzEquiv volume g, hφ_eq ▸ φ.2⟩ := Subtype.ext hφ_eq
  rw [hψ_sub, hφ_sub]
  exact Q.hamiltonian_inner_schwartz f g (hψ_eq ▸ ψ.2) (hφ_eq ▸ φ.2)

/-- `Q.hamiltonian` has dense domain in `SpaceDHilbertSpace 1`. -/
lemma hamiltonian_hasDenseDomain (Q : HarmonicOscillator 1) : Q.hamiltonian.HasDenseDomain := by
  rw [LinearPMap.hasDenseDomain_def, hamiltonian_domain_eq_schwartzSubmodule]
  exact SchwartzSubmodule.dense 1 volume

/-- Conjugating `Q.hamiltonian` by `waveToMatrixEquiv Q` extends the finite-basis diagonal
matrix Hamiltonian `matrixDiagonalOpFin (fun n => Q.eigenEnergy (fun _ => n))`. -/
lemma matrixDiagonalOpFin_le_unitaryConj_hamiltonian (Q : HarmonicOscillator 1) :
    matrixDiagonalOpFin (fun n => Q.eigenEnergy (fun _ => n)) ≤
      LinearIsometryEquiv.unitaryConj (waveToMatrixEquiv Q) Q.hamiltonian := by
  refine LinearPMap.le_of_eqLocus_ge ?_
  rw [matrixDiagonalOpFin_domain]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, rfl⟩
  have h1 : lp.single 2 n (1 : ℂ) ∈
      (matrixDiagonalOpFin (fun n => Q.eigenEnergy (fun _ => n))).domain :=
    matrixDiagonalOpFin_domain _ ▸ Submodule.subset_span ⟨n, rfl⟩
  have h2 : (waveToMatrixEquiv Q).symm (lp.single 2 n (1 : ℂ)) ∈ Q.hamiltonian.domain := by
    rw [waveToMatrixEquiv_symm_single]
    exact Q.eigenstate_mem_hamiltonian_domain (fun _ => n)
  refine ⟨h1, h2, ((matrixDiagonalOpFin_le _).2 (x := ⟨_, h1⟩)
    (y := ⟨_, single_mem_matrixDiagonalDomain _ n⟩) rfl).trans ?_⟩
  rw [matrixDiagonalOp_single, LinearIsometryEquiv.unitaryConj_map_apply]
  simp only [waveToMatrixEquiv_symm_single, Q.hamiltonian_eigenstate, map_smul,
    waveToMatrixEquiv_eigenstate]

/-- **Unitary equivalence of the wave and matrix harmonic oscillator Hamiltonians.** For any 1D
quantum harmonic oscillator `Q : HarmonicOscillator 1`, conjugating the closure of the wave
Hamiltonian `Q.hamiltonian` on $L^2(\mathbb{R})$ by `waveToMatrixEquiv Q` yields identically the
self-adjoint diagonal matrix Hamiltonian `matrixDiagonalOp (fun n => Q.eigenEnergy (fun _ => n))`
on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem unitaryConj_hamiltonian_closure_eq_matrixDiagonalOp (Q : HarmonicOscillator 1) :
    LinearIsometryEquiv.unitaryConj (waveToMatrixEquiv Q) Q.hamiltonian.closure =
      matrixDiagonalOp (fun n => Q.eigenEnergy (fun _ => n)) := by
  let E : ℕ → ℝ := fun n => Q.eigenEnergy (fun _ => n)
  let H₀ := LinearIsometryEquiv.unitaryConj (waveToMatrixEquiv Q) Q.hamiltonian
  have hQ_unb : Q.hamiltonian.IsUnbounded :=
    (hamiltonian_isSymmetric Q).isUnbounded_iff_hasDenseDomain.mpr (hamiltonian_hasDenseDomain Q)
  rw [← unitaryConj_closure (waveToMatrixEquiv Q) hQ_unb]
  have hH₀_sym : H₀.IsSymmetric := (hamiltonian_isSymmetric Q).unitaryConj _
  have hH₀_dense : H₀.HasDenseDomain := (hamiltonian_hasDenseDomain Q).unitaryConj _
  have hH₀_clos : H₀.IsClosable := hH₀_sym.isClosable hH₀_dense
  have hfin_le : matrixDiagonalOpFin E ≤ H₀ := matrixDiagonalOpFin_le_unitaryConj_hamiltonian Q
  have h1 : matrixDiagonalOp E ≤ H₀.closure := by
    rw [← matrixDiagonalOpFin_closure E]
    exact hH₀_clos.closure_mono hfin_le
  have h2 : H₀.closure ≤ matrixDiagonalOp E := by
    calc H₀.closure ≤ H₀.adjoint := hH₀_sym.closure_le_adjoint hH₀_dense
      _ ≤ (matrixDiagonalOpFin E).adjoint :=
          LinearPMap.adjoint_antitone (Or.inl (matrixDiagonalOpFin_hasDenseDomain E)) hfin_le
      _ = matrixDiagonalOp E := matrixDiagonalOpFin_adjoint E
  exact le_antisymm h2 h1

/-- **Essential self-adjointness of the 1D harmonic oscillator wave Hamiltonian.** For any
`Q : HarmonicOscillator 1`, the wave Hamiltonian `Q.hamiltonian` on the Schwartz submodule of
`SpaceDHilbertSpace 1` is essentially self-adjoint (its closure is self-adjoint and is its unique
self-adjoint extension). -/
theorem hamiltonian_isEssentiallySelfAdjoint (Q : HarmonicOscillator 1) :
    Q.hamiltonian.IsEssentiallySelfAdjoint := by
  rw [LinearPMap.isEssentiallySelfAdjoint_def]
  have h := isSelfAdjoint_unitaryConj (waveToMatrixEquiv Q).symm
    (matrixDiagonalOp_isSelfAdjoint (fun n => Q.eigenEnergy (fun _ => n)))
  rw [← unitaryConj_hamiltonian_closure_eq_matrixDiagonalOp Q, unitaryConj_symm_unitaryConj] at h
  exact h

private lemma mem_hamiltonian_closure_domain_iff (Q : HarmonicOscillator 1) (φ : Q.HS) :
    φ ∈ Q.hamiltonian.closure.domain ↔
      waveToMatrixEquiv Q φ ∈ matrixDiagonalDomain (fun n => Q.eigenEnergy (fun _ => n)) := by
  change _ ↔ _ ∈ (matrixDiagonalOp _).domain
  rw [← unitaryConj_hamiltonian_closure_eq_matrixDiagonalOp,
    LinearIsometryEquiv.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_apply_apply]

private lemma waveToMatrixEquiv_hamiltonian_closure (Q : HarmonicOscillator 1)
    (φ : Q.hamiltonian.closure.domain) :
    waveToMatrixEquiv Q (Q.hamiltonian.closure φ) =
      matrixDiagonalOp (fun n => Q.eigenEnergy (fun _ => n)) ⟨waveToMatrixEquiv Q (φ : Q.HS),
        (mem_hamiltonian_closure_domain_iff Q φ).1 φ.2⟩ :=
  (LinearIsometryEquiv.unitaryConj_map_apply' (waveToMatrixEquiv Q) φ).symm.trans
    ((unitaryConj_hamiltonian_closure_eq_matrixDiagonalOp Q).le.2 rfl)

/-- **Exact point spectrum of the self-adjoint 1D harmonic oscillator Hamiltonian:** a complex
number $\mu$ is an eigenvalue of `Q.hamiltonian.closure` if and only if
$\mu = E_n = \hbar\omega(n + \tfrac{1}{2})$ for some $n \in \mathbb{N}$. -/
theorem hamiltonian_closure_eigenvalue_iff (Q : HarmonicOscillator 1) (μ : ℂ) :
    (∃ ψ : Q.hamiltonian.closure.domain, (ψ : Q.HS) ≠ 0 ∧
        Q.hamiltonian.closure ψ = μ • (ψ : Q.HS)) ↔
      μ ∈ Set.range (fun n : ℕ => (Q.eigenEnergy (fun _ => n) : ℂ)) := by
  constructor
  · rintro ⟨ψ, hψ0, hψeq⟩
    have hc := waveToMatrixEquiv_hamiltonian_closure Q ψ
    rw [hψeq, map_smul] at hc
    obtain ⟨n, hn⟩ : ∃ n : ℕ, waveToMatrixEquiv Q (ψ : Q.HS) n ≠ 0 := by
      by_contra! h
      have h0 : waveToMatrixEquiv Q (ψ : Q.HS) = 0 := lp.ext (funext h)
      exact hψ0 (by simpa using h0)
    have hcoord := congrFun (congrArg (fun z : ℓ²(ℕ, ℂ) => (z : ℕ → ℂ)) hc) n
    simp only [matrixDiagonalOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hcoord
    exact ⟨n, mul_right_cancel₀ hn hcoord.symm⟩
  · rintro ⟨n, rfl⟩
    have hle := LinearPMap.le_closure Q.hamiltonian
    have hdom : (Q.eigenstate (fun _ => n) : Q.HS) ∈ Q.hamiltonian.closure.domain :=
      hle.1 (Q.eigenstate_mem_hamiltonian_domain (fun _ => n))
    refine ⟨⟨Q.eigenstate (fun _ => n), hdom⟩, ?_, ?_⟩
    · intro h0
      have h1 := Q.eigenstates_orthonormal (fun _ => n) (fun _ => n)
      rw [h0, inner_zero_left] at h1
      simp [KroneckerDelta.kroneckerDelta] at h1
    · have heq := hle.2
        (x := ⟨Q.eigenstate (fun _ => n), Q.eigenstate_mem_hamiltonian_domain (fun _ => n)⟩)
        (y := ⟨Q.eigenstate (fun _ => n), hdom⟩) rfl
      rw [← heq, Q.hamiltonian_eigenstate]

/-!

## E. Dynamical equivalence and Heisenberg's matrix equations of motion

-/

private lemma norm_exp_energy_phase (E t : ℝ) :
    ‖Complex.exp (-I * (E : ℂ) * (t : ℂ) / (ℏ : ℂ))‖ = 1 := by
  have h : -I * (E : ℂ) * (t : ℂ) / (ℏ : ℂ) = (((-(E * t / ℏ) : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- **Matrix-mechanics unitary time-evolution operator** on $\ell^2(\mathbb{N}, \mathbb{C})$ for
a 1D harmonic oscillator `Q`: $(U_{\mathrm{mat}}(t) c)_n = e^{-i E_n t / \hbar} c_n$. -/
def matrixTimeEvolution (Q : HarmonicOscillator 1) (t : ℝ) : ℓ²(ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ) where
  toFun c :=
    ⟨fun n => Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ)) * c n, by
      refine c.2.mono' fun n => ?_
      have h1 : ‖Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ))‖ = 1 := by
        have h : -I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ) =
            (((-(Q.eigenEnergy (fun _ => n) * t / ℏ) : ℝ) : ℂ) * I) := by push_cast; ring
        rw [h, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, h1, one_mul]
      exact le_rfl⟩
  invFun c :=
    ⟨fun n =>
        Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * ((-t : ℝ) : ℂ) / (ℏ : ℂ)) * c n, by
      refine c.2.mono' fun n => ?_
      have h1 :
          ‖Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * ((-t : ℝ) : ℂ) / (ℏ : ℂ))‖ = 1 := by
        have h : -I * (Q.eigenEnergy (fun _ => n) : ℂ) * ((-t : ℝ) : ℂ) / (ℏ : ℂ) =
            (((-(Q.eigenEnergy (fun _ => n) * (-t) / ℏ) : ℝ) : ℂ) * I) := by push_cast; ring
        rw [h, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, h1, one_mul]
      exact le_rfl⟩
  map_add' c d := by
    ext n
    simp only [lp.coe_mk, lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' a c := by
    ext n
    simp only [lp.coe_mk, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv c := by
    ext n
    change Complex.exp _ * (Complex.exp _ * c n) = c n
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : -I * (Q.eigenEnergy (fun _ => n) : ℂ) * ((-t : ℝ) : ℂ) / (ℏ : ℂ) +
        -I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  right_inv c := by
    ext n
    change Complex.exp _ * (Complex.exp _ * c n) = c n
    rw [← mul_assoc, ← Complex.exp_add]
    have h0 : -I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ) +
        -I * (Q.eigenEnergy (fun _ => n) : ℂ) * ((-t : ℝ) : ℂ) / (ℏ : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero, one_mul]
  norm_map' c := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    refine tsum_congr fun n => ?_
    have h1 : ‖Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ))‖ = 1 := by
      have h : -I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ) =
          (((-(Q.eigenEnergy (fun _ => n) * t / ℏ) : ℝ) : ℂ) * I) := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    change ‖Complex.exp _ * c n‖ ^ (2 : ℝ≥0∞).toReal = ‖c n‖ ^ (2 : ℝ≥0∞).toReal
    rw [norm_mul, h1, one_mul]

@[simp]
lemma matrixTimeEvolution_apply (Q : HarmonicOscillator 1) (t : ℝ) (c : ℓ²(ℕ, ℂ)) (n : ℕ) :
    matrixTimeEvolution Q t c n =
      Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ)) * c n :=
  rfl

lemma matrixTimeEvolution_symm (Q : HarmonicOscillator 1) (t : ℝ) :
    (matrixTimeEvolution Q t).symm = matrixTimeEvolution Q (-t) := by
  ext c n
  rfl

lemma matrixTimeEvolution_zero (Q : HarmonicOscillator 1) (c : ℓ²(ℕ, ℂ)) :
    matrixTimeEvolution Q 0 c = c := by
  ext n
  simp [matrixTimeEvolution_apply]

lemma matrixTimeEvolution_add (Q : HarmonicOscillator 1) (s t : ℝ) (c : ℓ²(ℕ, ℂ)) :
    matrixTimeEvolution Q (s + t) c = matrixTimeEvolution Q s (matrixTimeEvolution Q t c) := by
  ext n
  simp only [matrixTimeEvolution_apply]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Strong continuity of `matrixTimeEvolution Q`: $t \mapsto U_{\mathrm{mat}}(t) c$ is continuous
from $\mathbb{R}$ to $\ell^2(\mathbb{N}, \mathbb{C})$ for every
$c \in \ell^2(\mathbb{N}, \mathbb{C})$. -/
lemma continuous_matrixTimeEvolution (Q : HarmonicOscillator 1) (c : ℓ²(ℕ, ℂ)) :
    Continuous (fun t : ℝ => matrixTimeEvolution Q t c) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum_c : Summable (fun n : ℕ => ‖c n‖ ^ 2) := by
    simpa [h2] using c.2.summable hp
  have hsum_bound : Summable (fun n : ℕ => 4 * ‖c n‖ ^ 2) := hsum_c.mul_left 4
  have h_tsum_tendsto :
      Tendsto (fun t : ℝ =>
        ∑' n : ℕ, ‖(Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ)) -
          Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t₀ : ℂ) / (ℏ : ℂ))) * c n‖ ^ 2)
        (𝓝 t₀) (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum_bound (fun n => ?_) ?_
    · have hcont : Continuous (fun t : ℝ =>
          ‖(Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ)) -
            Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t₀ : ℂ) / (ℏ : ℂ))) * c n‖ ^ 2) :=
        by fun_prop
      simpa using (hcont.continuousAt (x := t₀)).tendsto
    · filter_upwards with t n
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have hle : ‖Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ)) -
          Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t₀ : ℂ) / (ℏ : ℂ))‖ ≤ 2 := by
        calc _ ≤ ‖Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ))‖ +
                ‖Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t₀ : ℂ) / (ℏ : ℂ))‖ :=
              norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_exp_energy_phase, norm_exp_energy_phase]
          _ = 2 := by norm_num
      have hsq : ‖Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ)) -
          Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t₀ : ℂ) / (ℏ : ℂ))‖ ^ 2 ≤ 4 := by
        nlinarith [norm_nonneg (Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) /
          (ℏ : ℂ)) - Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t₀ : ℂ) / (ℏ : ℂ)))]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  simp only [tsum_zero] at h_tsum_tendsto
  have hball := Metric.tendsto_nhds.mp h_tsum_tendsto (ε ^ 2) (sq_pos_of_pos hε)
  filter_upwards [hball] with t ht
  rw [dist_zero_right, Real.norm_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)] at ht
  have hnorm_sq : ‖matrixTimeEvolution Q t c - matrixTimeEvolution Q t₀ c‖ ^ 2 =
      ∑' n : ℕ, ‖(Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ)) -
        Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t₀ : ℂ) / (ℏ : ℂ))) * c n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp (matrixTimeEvolution Q t c - matrixTimeEvolution Q t₀ c)
    simp only [h2, Real.rpow_two] at h
    rw [h]
    refine tsum_congr fun n => ?_
    simp only [lp.coeFn_sub, Pi.sub_apply, matrixTimeEvolution_apply]
    rw [← sub_mul]
  rw [_root_.dist_eq_norm]
  nlinarith [norm_nonneg (matrixTimeEvolution Q t c - matrixTimeEvolution Q t₀ c)]

/-- **Wave-mechanics unitary time-evolution operator** on `SpaceDHilbertSpace 1` for a 1D
harmonic oscillator `Q`, transported from `matrixTimeEvolution Q t` via `waveToMatrixEquiv Q`. -/
def waveTimeEvolution (Q : HarmonicOscillator 1) (t : ℝ) : Q.HS ≃ₗᵢ[ℂ] Q.HS :=
  (waveToMatrixEquiv Q).trans ((matrixTimeEvolution Q t).trans (waveToMatrixEquiv Q).symm)

/-- **Intertwining of wave and matrix time evolution:**
$U_Q \circ U_{\mathrm{wave}}(t) = U_{\mathrm{mat}}(t) \circ U_Q$ for all $t \in \mathbb{R}$. -/
lemma waveToMatrixEquiv_waveTimeEvolution (Q : HarmonicOscillator 1) (t : ℝ) (ψ : Q.HS) :
    waveToMatrixEquiv Q (waveTimeEvolution Q t ψ) =
      matrixTimeEvolution Q t (waveToMatrixEquiv Q ψ) := by
  simp [waveTimeEvolution]

lemma waveTimeEvolution_symm (Q : HarmonicOscillator 1) (t : ℝ) :
    (waveTimeEvolution Q t).symm = waveTimeEvolution Q (-t) := by
  refine LinearIsometryEquiv.ext fun ψ => ?_
  apply (waveToMatrixEquiv Q).injective
  simp [waveTimeEvolution, matrixTimeEvolution_symm]

lemma waveTimeEvolution_zero (Q : HarmonicOscillator 1) (ψ : Q.HS) :
    waveTimeEvolution Q 0 ψ = ψ := by
  apply (waveToMatrixEquiv Q).injective
  rw [waveToMatrixEquiv_waveTimeEvolution, matrixTimeEvolution_zero]

lemma waveTimeEvolution_add (Q : HarmonicOscillator 1) (s t : ℝ) (ψ : Q.HS) :
    waveTimeEvolution Q (s + t) ψ = waveTimeEvolution Q s (waveTimeEvolution Q t ψ) := by
  apply (waveToMatrixEquiv Q).injective
  rw [waveToMatrixEquiv_waveTimeEvolution, waveToMatrixEquiv_waveTimeEvolution,
    waveToMatrixEquiv_waveTimeEvolution, matrixTimeEvolution_add]

/-- Strong continuity of `waveTimeEvolution Q`: $t \mapsto U_{\mathrm{wave}}(t)\psi$ is continuous
from $\mathbb{R}$ to `Q.HS` for every $\psi \in L^2(\mathrm{Space}\,1, \mathbb{C})$. -/
lemma continuous_waveTimeEvolution (Q : HarmonicOscillator 1) (ψ : Q.HS) :
    Continuous (fun t : ℝ => waveTimeEvolution Q t ψ) :=
  (waveToMatrixEquiv Q).symm.continuous.comp
    (continuous_matrixTimeEvolution Q (waveToMatrixEquiv Q ψ))

/-- Action of wave-mechanics time evolution on the `n`-th energy eigenstate:
$U_{\mathrm{wave}}(t)\psi_n = e^{-i E_n t / \hbar}\psi_n$. -/
lemma waveTimeEvolution_eigenstate (Q : HarmonicOscillator 1) (t : ℝ) (n : ℕ) :
    waveTimeEvolution Q t (Q.eigenstate (fun _ => n) : Q.HS) =
      Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ)) •
        (Q.eigenstate (fun _ => n) : Q.HS) := by
  apply (waveToMatrixEquiv Q).injective
  rw [waveToMatrixEquiv_waveTimeEvolution, map_smul, waveToMatrixEquiv_eigenstate]
  ext k
  simp only [matrixTimeEvolution_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  by_cases h : k = n
  · subst h; simp
  · simp [h]

/-- The `n`-th harmonic oscillator Schwartz eigenfunction evolved to time $t$:
$\psi_n(t) = e^{-i E_n t / \hbar}\psi_n \in \mathcal{S}(\mathrm{Space}\,1, \mathbb{C})$. -/
def waveTimeEvolutionEigenfunction (Q : HarmonicOscillator 1) (t : ℝ) (n : ℕ) : 𝓢(Space 1, ℂ) :=
  Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ)) •
    Q.eigenfunction (fun _ => n)

/-- Embedding `waveTimeEvolutionEigenfunction Q t n` into `Q.HS` equals the unitary time
evolution `waveTimeEvolution Q t (Q.eigenstate (fun _ => n))`. -/
lemma schwartzEquiv_waveTimeEvolutionEigenfunction (Q : HarmonicOscillator 1) (t : ℝ) (n : ℕ) :
    (schwartzEquiv volume (waveTimeEvolutionEigenfunction Q t n) : Q.HS) =
      waveTimeEvolution Q t (Q.eigenstate (fun _ => n) : Q.HS) := by
  rw [waveTimeEvolutionEigenfunction, map_smul, Submodule.coe_smul,
    ← HarmonicOscillator.eigenstate_eq, waveTimeEvolution_eigenstate]

/-- `matrixTimeEvolution Q t` preserves the maximal domain of the diagonal matrix Hamiltonian. -/
lemma matrixTimeEvolution_mem_matrixDiagonalDomain (Q : HarmonicOscillator 1) (t : ℝ)
    {c : ℓ²(ℕ, ℂ)} (hc : c ∈ matrixDiagonalDomain (fun n => Q.eigenEnergy (fun _ => n))) :
    matrixTimeEvolution Q t c ∈ matrixDiagonalDomain (fun n => Q.eigenEnergy (fun _ => n)) := by
  refine hc.mono' fun n => ?_
  rw [matrixTimeEvolution_apply, norm_mul, norm_mul, norm_exp_energy_phase, one_mul, ← norm_mul]

/-- `waveTimeEvolution Q t` preserves the domain of the self-adjoint closure
`Q.hamiltonian.closure`. -/
lemma waveTimeEvolution_mem_hamiltonian_closure_domain (Q : HarmonicOscillator 1) (t : ℝ)
    {ψ : Q.HS} (hψ : ψ ∈ Q.hamiltonian.closure.domain) :
    waveTimeEvolution Q t ψ ∈ Q.hamiltonian.closure.domain := by
  rw [mem_hamiltonian_closure_domain_iff] at hψ ⊢
  rw [waveToMatrixEquiv_waveTimeEvolution]
  exact matrixTimeEvolution_mem_matrixDiagonalDomain Q t hψ

private lemma norm_phase_diff_quot_le_qm (α h : ℝ) (hh : h ≠ 0) :
    ‖(Complex.exp (I * ((α * h : ℝ) : ℂ)) - 1) / (h : ℂ) - I * (α : ℂ)‖ ≤ 2 * |α| := by
  have h1 : ‖(Complex.exp (I * ((α * h : ℝ) : ℂ)) - 1) / (h : ℂ)‖ ≤ |α| := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < |h| := abs_pos.mpr hh
    rw [div_le_iff₀ hpos]
    calc ‖Complex.exp (I * ((α * h : ℝ) : ℂ)) - 1‖ ≤ |α * h| :=
          Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = |α| * |h| := abs_mul α h
  have h2 : ‖I * (α : ℂ)‖ = |α| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖(Complex.exp (I * ((α * h : ℝ) : ℂ)) - 1) / (h : ℂ) - I * (α : ℂ)‖
      ≤ ‖(Complex.exp (I * ((α * h : ℝ) : ℂ)) - 1) / (h : ℂ)‖ + ‖I * (α : ℂ)‖ := norm_sub_le _ _
    _ ≤ |α| + |α| := by rw [h2]; linarith
    _ = 2 * |α| := by ring

/-- **Time-dependent Schrödinger equation in matrix mechanics:** for every
$c \in D(H_{\mathrm{mat}})$,
$$
\frac{d}{dt}\bigl(U_{\mathrm{mat}}(t) c\bigr) =
  -\frac{i}{\hbar}\, H_{\mathrm{mat}}\bigl(U_{\mathrm{mat}}(t) c\bigr).
$$ -/
lemma hasDerivAt_matrixTimeEvolution (Q : HarmonicOscillator 1)
    {c : ℓ²(ℕ, ℂ)} (hc : c ∈ matrixDiagonalDomain (fun n => Q.eigenEnergy (fun _ => n))) (t : ℝ) :
    HasDerivAt (fun s : ℝ => matrixTimeEvolution Q s c)
      ((-I / (ℏ : ℂ)) •
        matrixDiagonalOp (fun n => Q.eigenEnergy (fun _ => n))
          ⟨matrixTimeEvolution Q t c, matrixTimeEvolution_mem_matrixDiagonalDomain Q t hc⟩) t := by
  let E : ℕ → ℝ := fun n => Q.eigenEnergy (fun _ => n)
  let derivVec : ℓ²(ℕ, ℂ) := (-I / (ℏ : ℂ)) •
    matrixDiagonalOp E ⟨matrixTimeEvolution Q t c,
      matrixTimeEvolution_mem_matrixDiagonalDomain Q t hc⟩
  have hℏ : (ℏ : ℝ) ≠ 0 := ℏ_ne_zero
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum_E : Summable (fun n : ℕ => ‖(E n : ℂ) * c n‖ ^ 2) := by
    simpa [h2] using hc.summable hp
  have hsum_bound : Summable (fun n : ℕ => (4 / (ℏ : ℝ) ^ 2) * ‖(E n : ℂ) * c n‖ ^ 2) :=
    hsum_E.mul_left (4 / (ℏ : ℝ) ^ 2)
  have h_term_eq : ∀ s : ℝ, s ≠ t →
      ‖slope (fun s => matrixTimeEvolution Q s c) t s - derivVec‖ ^ 2 =
        ∑' n : ℕ, ‖((Complex.exp (-I * (E n : ℂ) * ((s - t : ℝ) : ℂ) / (ℏ : ℂ)) - 1) /
          ((s - t : ℝ) : ℂ) - I * ((-E n / (ℏ : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (-I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ)) * c n)‖ ^ 2 := by
    intro s hst
    have hst' : s - t ≠ 0 := sub_ne_zero.mpr hst
    have h := lp.norm_rpow_eq_tsum hp
      (slope (fun s => matrixTimeEvolution Q s c) t s - derivVec)
    simp only [h2, Real.rpow_two] at h
    rw [h]
    refine tsum_congr fun n => ?_
    congr 2
    simp only [slope_def_module, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      derivVec, matrixDiagonalOp_apply, matrixTimeEvolution_apply, E]
    have hsmul : ∀ (r : ℝ) (z : ℂ), r • z = (r : ℂ) * z := fun _ _ => Complex.real_smul
    rw [hsmul, Complex.ofReal_inv, smul_eq_mul]
    have hadd : Complex.exp (-I * (E n : ℂ) * (s : ℂ) / (ℏ : ℂ)) =
        Complex.exp (-I * (E n : ℂ) * ((s - t : ℝ) : ℂ) / (ℏ : ℂ)) *
          Complex.exp (-I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hadd]
    dsimp only [E]
    have hstC : ((s - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hst'
    have hℏC : (ℏ : ℂ) ≠ 0 := ℏ_ofReal_ne_zero
    push_cast
    field_simp [hstC, hℏC]
  have h_tsum_tendsto :
      Tendsto (fun s : ℝ =>
        ∑' n : ℕ, ‖((Complex.exp (-I * (E n : ℂ) * ((s - t : ℝ) : ℂ) / (ℏ : ℂ)) - 1) /
          ((s - t : ℝ) : ℂ) - I * ((-E n / (ℏ : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (-I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ)) * c n)‖ ^ 2)
        (𝓝[≠] t) (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum_bound (fun n => ?_) ?_
    · have hderiv_phase :
          HasDerivAt (fun u : ℝ => Complex.exp (I * ((-E n / (ℏ : ℝ) : ℝ) : ℂ) * (u : ℂ)))
            (I * ((-E n / (ℏ : ℝ) : ℝ) : ℂ) * 1) 0 := by
        have hlin : HasDerivAt (fun u : ℝ => I * ((-E n / (ℏ : ℝ) : ℝ) : ℂ) * (u : ℂ))
            (I * ((-E n / (ℏ : ℝ) : ℝ) : ℂ) * 1) 0 :=
          ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (I * ((-E n / (ℏ : ℝ) : ℝ) : ℂ))
        simpa [mul_comm] using hlin.cexp
      rw [mul_one] at hderiv_phase
      have hslope0 := hasDerivAt_iff_tendsto_slope.mp hderiv_phase
      have hsub_tendsto : Tendsto (fun s : ℝ => s - t) (𝓝[≠] t) (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        have h1 : Tendsto (fun s : ℝ => s - t) (𝓝[≠] t) (𝓝 (t - t)) :=
          ((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds
        rw [sub_self] at h1
        refine ⟨h1, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_ne_zero.mpr hs
      have hcomp := hslope0.comp hsub_tendsto
      have hcomp' : Tendsto
          (fun s : ℝ => (Complex.exp (-I * (E n : ℂ) * ((s - t : ℝ) : ℂ) / (ℏ : ℂ)) - 1) /
            ((s - t : ℝ) : ℂ) - I * ((-E n / (ℏ : ℝ) : ℝ) : ℂ))
          (𝓝[≠] t) (𝓝 0) := by
        rw [tendsto_sub_nhds_zero_iff]
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        simp only [Function.comp_apply, slope_def_module, sub_zero, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
        congr 2
        push_cast
        ring
      have hmul := (hcomp'.mul_const
        (Complex.exp (-I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ)) * c n)).norm.pow 2
      simpa using hmul
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro n
      have hst' : s - t ≠ 0 := sub_ne_zero.mpr hs
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
      have hph : Complex.exp (-I * (E n : ℂ) * ((s - t : ℝ) : ℂ) / (ℏ : ℂ)) =
          Complex.exp (I * ((((-E n / (ℏ : ℝ)) * (s - t) : ℝ) : ℂ))) := by
        congr 1; push_cast; ring
      rw [hph]
      have hq := norm_phase_diff_quot_le_qm (-E n / (ℏ : ℝ)) (s - t) hst'
      have hq2 : ‖(Complex.exp (I * (((-E n / (ℏ : ℝ)) * (s - t) : ℝ) : ℂ)) - 1) /
          ((s - t : ℝ) : ℂ) - I * ((-E n / (ℏ : ℝ) : ℝ) : ℂ)‖ ≤ 2 * |E n| / |(ℏ : ℝ)| := by
        have h1 : 2 * |-E n / (ℏ : ℝ)| = 2 * |E n| / |(ℏ : ℝ)| := by
          rw [abs_div, abs_neg, mul_div_assoc]
        linarith
      have hq_sq : ‖(Complex.exp (I * (((-E n / (ℏ : ℝ)) * (s - t) : ℝ) : ℂ)) - 1) /
          ((s - t : ℝ) : ℂ) - I * ((-E n / (ℏ : ℝ) : ℝ) : ℂ)‖ ^ 2 ≤
          (4 / (ℏ : ℝ) ^ 2) * |E n| ^ 2 := by
        have h2' : ‖(Complex.exp (I * (((-E n / (ℏ : ℝ)) * (s - t) : ℝ) : ℂ)) - 1) /
            ((s - t : ℝ) : ℂ) - I * ((-E n / (ℏ : ℝ) : ℝ) : ℂ)‖ ^ 2 ≤
            (2 * |E n| / |(ℏ : ℝ)|) ^ 2 := by
          nlinarith [norm_nonneg ((Complex.exp (I * (((-E n / (ℏ : ℝ)) * (s - t) : ℝ) : ℂ)) - 1) /
            ((s - t : ℝ) : ℂ) - I * ((-E n / (ℏ : ℝ) : ℝ) : ℂ)),
            div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (E n)))
              (abs_nonneg (ℏ : ℝ))]
        calc _ ≤ (2 * |E n| / |(ℏ : ℝ)|) ^ 2 := h2'
          _ = (4 / (ℏ : ℝ) ^ 2) * |E n| ^ 2 := by
              rw [div_pow, mul_pow, sq_abs (ℏ : ℝ)]
              ring
      have hphase_c : ‖Complex.exp (-I * (E n : ℂ) * (t : ℂ) / (ℏ : ℂ)) * c n‖ ^ 2 = ‖c n‖ ^ 2 := by
        rw [norm_mul, norm_exp_energy_phase, one_mul]
      rw [hphase_c]
      calc _ ≤ (4 / (ℏ : ℝ) ^ 2) * |E n| ^ 2 * ‖c n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hq_sq (sq_nonneg _)
        _ = (4 / (ℏ : ℝ) ^ 2) * ‖(E n : ℂ) * c n‖ ^ 2 := by
            rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  simp only [tsum_zero] at h_tsum_tendsto
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hball := Metric.tendsto_nhds.mp h_tsum_tendsto (ε ^ 2) (sq_pos_of_pos hε)
  filter_upwards [self_mem_nhdsWithin, hball] with s hs hts
  rw [dist_zero_right, Real.norm_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)] at hts
  rw [← h_term_eq s hs] at hts
  rw [_root_.dist_eq_norm]
  nlinarith [norm_nonneg (slope (fun s => matrixTimeEvolution Q s c) t s - derivVec)]

/-- **Time-dependent Schrödinger equation in wave mechanics for the self-adjoint oscillator
Hamiltonian `Q.hamiltonian.closure`:** for every $\psi \in D(\overline{\hat{H}})$ and every
$t \in \mathbb{R}$,
$$
\frac{d}{dt}\bigl(U_{\mathrm{wave}}(t)\psi\bigr) =
  -\frac{i}{\hbar}\,\overline{\hat{H}}\bigl(U_{\mathrm{wave}}(t)\psi\bigr).
$$ -/
theorem hasDerivAt_waveTimeEvolution (Q : HarmonicOscillator 1)
    {ψ : Q.HS} (hψ : ψ ∈ Q.hamiltonian.closure.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ => waveTimeEvolution Q s ψ)
      ((-I / (ℏ : ℂ)) •
        Q.hamiltonian.closure
          ⟨waveTimeEvolution Q t ψ,
            waveTimeEvolution_mem_hamiltonian_closure_domain Q t hψ⟩) t := by
  let U := waveToMatrixEquiv Q
  have hc_dom := (mem_hamiltonian_closure_domain_iff Q ψ).1 hψ
  let L : ℓ²(ℕ, ℂ) →L[ℝ] Q.HS :=
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  refine (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_matrixTimeEvolution Q hc_dom t)).congr_deriv
    (U.injective ((U.apply_symm_apply _).trans ?_))
  rw [map_smul, waveToMatrixEquiv_hamiltonian_closure]
  simp only [waveToMatrixEquiv_waveTimeEvolution]

/-- **Heisenberg-picture time-dependent position matrix:**
$Q_H(t)_{m,n} = e^{i(E_m - E_n)t/\hbar} Q_{m,n}$. -/
def positionMatrixHeisenberg (Q : HarmonicOscillator 1) (t : ℝ) (m n : ℕ) : ℂ :=
  Complex.exp (I * ((Q.eigenEnergy (fun _ => m) - Q.eigenEnergy (fun _ => n) : ℝ) : ℂ) *
    (t : ℂ) / (ℏ : ℂ)) * positionMatrix Q m n

/-- **Heisenberg-picture time-dependent momentum matrix:**
$P_H(t)_{m,n} = e^{i(E_m - E_n)t/\hbar} P_{m,n}$. -/
def momentumMatrixHeisenberg (Q : HarmonicOscillator 1) (t : ℝ) (m n : ℕ) : ℂ :=
  Complex.exp (I * ((Q.eigenEnergy (fun _ => m) - Q.eigenEnergy (fun _ => n) : ℝ) : ℂ) *
    (t : ℂ) / (ℏ : ℂ)) * momentumMatrix Q m n

/-- **Wave-to-Heisenberg bridge for the evolved position operator:** the matrix element of the
wave position operator $\hat{x}$ between time-evolved oscillator eigenstates
$\langle U_{\mathrm{wave}}(t)\psi_m, \hat{x}(U_{\mathrm{wave}}(t)\psi_n)\rangle$ equals
`positionMatrixHeisenberg Q t m n`. -/
theorem positionMatrixHeisenberg_eq_wave_inner (Q : HarmonicOscillator 1) (t : ℝ) (m n : ℕ) :
    ⟪waveTimeEvolution Q t (Q.eigenstate (fun _ => m) : Q.HS),
        (schwartzEquiv volume (𝐱 0 (waveTimeEvolutionEigenfunction Q t n)) : Q.HS)⟫_ℂ =
      positionMatrixHeisenberg Q t m n := by
  rw [waveTimeEvolution_eigenstate, waveTimeEvolutionEigenfunction, map_smul, map_smul,
    Submodule.coe_smul, inner_smul_left, inner_smul_right, inner_eigenstate_position,
    positionMatrixHeisenberg, ← mul_assoc]
  congr 1
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

/-- **Wave-to-Heisenberg bridge for the evolved momentum operator:** the matrix element of the
wave momentum operator $\hat{p} = -i\hbar\frac{d}{dx}$ between time-evolved oscillator eigenstates
$\langle U_{\mathrm{wave}}(t)\psi_m, \hat{p}(U_{\mathrm{wave}}(t)\psi_n)\rangle$ equals
`momentumMatrixHeisenberg Q t m n`. -/
theorem momentumMatrixHeisenberg_eq_wave_inner (Q : HarmonicOscillator 1) (t : ℝ) (m n : ℕ) :
    ⟪waveTimeEvolution Q t (Q.eigenstate (fun _ => m) : Q.HS),
        𝓟 0 (schwartzEquiv volume (waveTimeEvolutionEigenfunction Q t n))⟫_ℂ =
      momentumMatrixHeisenberg Q t m n := by
  have hp_smul :
      (𝓟 0 (schwartzEquiv volume (waveTimeEvolutionEigenfunction Q t n)) : Q.HS) =
        Complex.exp (-I * (Q.eigenEnergy (fun _ => n) : ℂ) * (t : ℂ) / (ℏ : ℂ)) •
          𝓟 0 (Q.eigenstate (fun _ => n)) := by
    rw [momentumOperator_apply, momentumOperator_apply, LinearEquiv.symm_apply_apply,
      HarmonicOscillator.eigenstate_eq, LinearEquiv.symm_apply_apply,
      waveTimeEvolutionEigenfunction, map_smul, map_smul, Submodule.coe_smul]
  rw [waveTimeEvolution_eigenstate, hp_smul, inner_smul_left, inner_smul_right,
    inner_eigenstate_momentum, momentumMatrixHeisenberg, ← mul_assoc]
  congr 1
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private lemma eigenEnergy_diff_div_hbar (Q : HarmonicOscillator 1) (m n : ℕ) :
    ((Q.eigenEnergy (fun _ => m) - Q.eigenEnergy (fun _ => n) : ℝ) : ℂ) / (ℏ : ℂ) =
      ((Q.ω 0 : ℝ) : ℂ) * ((m : ℂ) - (n : ℂ)) := by
  simp only [HarmonicOscillator.eigenEnergy_eq, Fin.sum_univ_one]
  have hℏ0 : (ℏ : ℂ) ≠ 0 := ℏ_ofReal_ne_zero
  push_cast
  field_simp [hℏ0]
  ring

private lemma hasDerivAt_heisenberg_phase (Q : HarmonicOscillator 1) (m n : ℕ) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ =>
        Complex.exp (I * ((Q.eigenEnergy (fun _ => m) - Q.eigenEnergy (fun _ => n) : ℝ) : ℂ) *
          (s : ℂ) / (ℏ : ℂ)) * c)
      (Complex.exp (I * ((Q.eigenEnergy (fun _ => m) - Q.eigenEnergy (fun _ => n) : ℝ) : ℂ) *
        (t : ℂ) / (ℏ : ℂ)) * (I * (((Q.ω 0 : ℝ) : ℂ) * ((m : ℂ) - (n : ℂ))) * c)) t := by
  refine ((((hasDerivAt_id t).ofReal_comp.const_mul _).div_const _).cexp.mul_const c).congr_deriv ?_
  rw [← eigenEnergy_diff_div_hbar]
  simp only [id_eq, Complex.ofReal_one]
  ring

private lemma sub_mul_loweringMatrix (m n : ℕ) :
    ((m : ℂ) - n) * loweringMatrix m n = -loweringMatrix m n := by
  unfold loweringMatrix
  split_ifs with h
  · subst h
    push_cast
    ring
  · simp

private lemma sub_mul_raisingMatrix (m n : ℕ) :
    ((m : ℂ) - n) * raisingMatrix m n = raisingMatrix m n := by
  unfold raisingMatrix
  split_ifs with h
  · subst h
    push_cast
    ring
  · simp

/-- **Heisenberg's first matrix equation of motion for the harmonic oscillator:**
$$
\frac{d}{dt} Q_H(t)_{m,n} = \frac{1}{m_{\mathrm{mass}}} P_H(t)_{m,n}
$$
for every $m, n \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem hasDerivAt_positionMatrixHeisenberg (Q : HarmonicOscillator 1) (m n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => positionMatrixHeisenberg Q s m n)
      (((Q.m : ℝ) : ℂ)⁻¹ * momentumMatrixHeisenberg Q t m n) t := by
  refine (hasDerivAt_heisenberg_phase Q m n _ t).congr_deriv ?_
  rw [momentumMatrixHeisenberg, mul_left_comm (_⁻¹), positionMatrix, momentumMatrix]
  refine congrArg _ ?_
  have hm0 : ((Q.m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Q.m_ne_zero
  have hξ0 := Q.ξ_ofReal_ne_zero 0
  have hs := sqrt_two_ofReal_ne_zero
  have hc : ((Q.m : ℝ) : ℂ)⁻¹ * (I * (ℏ : ℂ) / ((Real.sqrt 2 : ℂ) * ((Q.ξ 0 : ℝ) : ℂ))) =
      I * ((Q.ω 0 : ℝ) : ℂ) * (((Q.ξ 0 : ℝ) : ℂ) / (Real.sqrt 2 : ℂ)) := by
    rw [← Q.ξ_sq_mul_ofReal 0]
    field_simp
  linear_combination (I * ((Q.ω 0 : ℝ) : ℂ) * (((Q.ξ 0 : ℝ) : ℂ) / (Real.sqrt 2 : ℂ))) *
    (sub_mul_loweringMatrix m n + sub_mul_raisingMatrix m n) -
      (raisingMatrix m n - loweringMatrix m n) * hc

/-- **Heisenberg's second matrix equation of motion for the harmonic oscillator:**
$$
\frac{d}{dt} P_H(t)_{m,n} = -m_{\mathrm{mass}} \omega^2 Q_H(t)_{m,n}
$$
for every $m, n \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem hasDerivAt_momentumMatrixHeisenberg (Q : HarmonicOscillator 1) (m n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => momentumMatrixHeisenberg Q s m n)
      (-((Q.m * (Q.ω 0) ^ 2 : ℝ) : ℂ) * positionMatrixHeisenberg Q t m n) t := by
  refine (hasDerivAt_heisenberg_phase Q m n _ t).congr_deriv ?_
  rw [positionMatrixHeisenberg, mul_left_comm (-_), positionMatrix, momentumMatrix]
  refine congrArg _ ?_
  have hξ0 := Q.ξ_ofReal_ne_zero 0
  have hs := sqrt_two_ofReal_ne_zero
  have hc : I * ((Q.ω 0 : ℝ) : ℂ) * (I * (ℏ : ℂ) / ((Real.sqrt 2 : ℂ) * ((Q.ξ 0 : ℝ) : ℂ))) =
      -((Q.m * (Q.ω 0) ^ 2 : ℝ) : ℂ) * (((Q.ξ 0 : ℝ) : ℂ) / (Real.sqrt 2 : ℂ)) := by
    push_cast
    rw [← Q.ξ_sq_mul_ofReal 0]
    field_simp
    rw [I_sq]
  linear_combination (I * ((Q.ω 0 : ℝ) : ℂ) * (I * (ℏ : ℂ) / ((Real.sqrt 2 : ℂ) *
    ((Q.ξ 0 : ℝ) : ℂ)))) * (sub_mul_raisingMatrix m n - sub_mul_loweringMatrix m n) +
      (raisingMatrix m n + loweringMatrix m n) * hc

/-- **Time invariance of the Heisenberg-picture matrix canonical commutation relation:**
$$
\sum_{k=0}^\infty \bigl(Q_H(t)_{m,k} P_H(t)_{k,n} - P_H(t)_{m,k} Q_H(t)_{k,n}\bigr)
  = i\hbar\,\delta_{m,n}
$$
for all $t \in \mathbb{R}$ and $m, n \in \mathbb{N}$. -/
theorem matrix_canonical_commutation_relation_heisenberg (Q : HarmonicOscillator 1)
    (t : ℝ) (m n : ℕ) :
    (∑' k : ℕ, (positionMatrixHeisenberg Q t m k * momentumMatrixHeisenberg Q t k n -
        momentumMatrixHeisenberg Q t m k * positionMatrixHeisenberg Q t k n)) =
      if m = n then I * (ℏ : ℂ) else 0 := by
  have hphase : ∀ k : ℕ,
      Complex.exp (I * ((Q.eigenEnergy (fun _ => m) - Q.eigenEnergy (fun _ => k) : ℝ) : ℂ) *
          (t : ℂ) / (ℏ : ℂ)) *
        Complex.exp (I * ((Q.eigenEnergy (fun _ => k) - Q.eigenEnergy (fun _ => n) : ℝ) : ℂ) *
          (t : ℂ) / (ℏ : ℂ)) =
      Complex.exp (I * ((Q.eigenEnergy (fun _ => m) - Q.eigenEnergy (fun _ => n) : ℝ) : ℂ) *
          (t : ℂ) / (ℏ : ℂ)) := fun k => by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    _ = ∑' k : ℕ,
        Complex.exp (I * ((Q.eigenEnergy (fun _ => m) - Q.eigenEnergy (fun _ => n) : ℝ) : ℂ) *
          (t : ℂ) / (ℏ : ℂ)) *
        (positionMatrix Q m k * momentumMatrix Q k n -
          momentumMatrix Q m k * positionMatrix Q k n) := tsum_congr fun k => by
      rw [← hphase k]
      unfold positionMatrixHeisenberg momentumMatrixHeisenberg
      ring
    _ = _ := by
      rw [tsum_mul_left, matrix_canonical_commutation_relation]
      split_ifs with h <;> simp [h]

end WaveMatrixEquivalence
end QuantumMechanics

end
