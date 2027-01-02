/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy

import Domains.Biology.CancerGenomics.MultiphaseTumourEnergy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Energy identity of the multiphase Cahn–Hilliard–Darcy tumour model

For a smooth solution of the multiphase Cahn–Hilliard–Darcy model of Garcke, Lam, Nürnberg and
Sitka (`Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy.IsSmoothSolution`) on an open
time set and a bounded open domain $\Omega$, the free energy satisfies the energy identity of
the source's Theorem 2.1, with its boundary integrals written as the volume integral of the
divergence of the energy flux.

The proof reduces to the energy balance for fourth-order mobility tensors in
`Domains.Biology.CancerGenomics.MultiphaseTumourEnergy`, which assumes that the volume fractions
are nonnegative. A smooth solution may have negative components, but near a given time they are
bounded on $\Omega$ by some $b \ge 0$. With $r = 1 / (1 + L b)$, the volume fractions
$\varphi'_i = r(\varphi_i + b)$ are nonnegative and sum to one, and they solve the model whose
energies, mobilities and sources are pulled back along $\varphi' \mapsto \varphi' / r - b$. This
change of variables preserves the free energy, the dissipation, the powers and the energy flux.

## Source

H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, *A multiphase Cahn–Hilliard–Darcy model for tumour
growth with necrosis*, Math. Models Methods Appl. Sci. 28 (2018) 525–577, arXiv:1701.06656.
Equation, theorem and section numbers follow arXiv:1701.06656v1.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyWanted

open MeasureTheory Filter Topology
open Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
open MetaMathlibExt WantedExt.Biology.MultiphaseTumourEnergyWanted
open scoped ContDiff

variable {L M d : ℕ}

/-! ### The affine change of volume fractions -/

/-- The map `u ↦ u / r - b`, inverse to `u ↦ r (u + b)` for `r ≠ 0`. -/
private noncomputable def unscale (r b : ℝ) (u : Fin L → ℝ) : Fin L → ℝ :=
  fun i => r⁻¹ * u i - b

private lemma contDiff_unscale (r b : ℝ) : ContDiff ℝ ∞ (unscale (L := L) r b) := by
  unfold unscale
  fun_prop

private lemma contDiff_unscale_prod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r b : ℝ) : ContDiff ℝ ∞ fun z : (Fin L → ℝ) × F => (unscale r b z.1, z.2) :=
  ((contDiff_unscale r b).comp contDiff_fst).prodMk contDiff_snd

/-- The model data with energies, mobilities and sources pulled back along `unscale r b`. -/
private noncomputable def scaledModel (P : Model L M d) (r b : ℝ) : Model L M d where
  K := P.K
  A := P.A
  B := P.B
  Ψ u := P.Ψ (unscale r b u)
  a u G := P.a (unscale r b u) (r⁻¹ • G)
  N u s := P.N (unscale r b u) s
  C u s := P.C (unscale r b u) s
  D u s := P.D (unscale r b u) s
  U u s i := r * (P.U (unscale r b u) s i + b * ∑ j, P.U (unscale r b u) s j)
  S u s := P.S (unscale r b u) s
  K_pos := P.K_pos
  A_pos := P.A_pos
  B_pos := P.B_pos
  contDiff_Ψ := P.contDiff_Ψ.comp (contDiff_unscale r b)
  contDiff_a := P.contDiff_a.comp
    (((contDiff_unscale r b).comp contDiff_fst).prodMk (contDiff_snd.const_smul r⁻¹))
  contDiff_N := P.contDiff_N.comp (contDiff_unscale_prod r b)
  contDiff_C i j := (P.contDiff_C i j).comp (contDiff_unscale_prod r b)
  contDiff_D m l := (P.contDiff_D m l).comp (contDiff_unscale_prod r b)

/-- The matrix mobilities of `scaledModel` as tensors diagonal in the space directions, with the
phase mobility multiplied by `r ^ 2`. -/
private noncomputable def scaledMobilities (P : Model L M d) (r b : ℝ) :
    TensorMobilities L M d where
  C u s i k j n := if n = k then r ^ 2 * P.C (unscale r b u) s i j else 0
  D u s m k l n := if n = k then P.D (unscale r b u) s m l else 0
  contDiff_C i k j n := by
    split_ifs
    · exact contDiff_const.mul ((P.contDiff_C i j).comp (contDiff_unscale_prod r b))
    · exact contDiff_const
  contDiff_D m k l n := by
    split_ifs
    · exact (P.contDiff_D m l).comp (contDiff_unscale_prod r b)
    · exact contDiff_const

/-- The fields with volume fractions `r (φ + b)` and chemical potentials `μ / r`. -/
private noncomputable def scaledState (X : State L M d) (r b : ℝ) : State L M d where
  v := X.v
  p := X.p
  φ t x i := r * (X.φ t x i + b)
  μ t x i := r⁻¹ * X.μ t x i
  σ := X.σ

private lemma unscale_scaledState (X : State L M d) {r : ℝ} (hr : r ≠ 0) (b t : ℝ)
    (x : Fin d → ℝ) : unscale r b ((scaledState X r b).φ t x) = X.φ t x := by
  funext i
  simp [unscale, scaledState, hr]

/-! ### Derivatives of the changed fields -/

private lemma partialDeriv_unscale (f : (Fin L → ℝ) → ℝ) {r : ℝ} (hr : r ≠ 0) (b : ℝ)
    (u : Fin L → ℝ) (i : Fin L) :
    partialDeriv (fun w => f (unscale r b w)) i (fun j => r * (u j + b)) =
      r⁻¹ * partialDeriv f i u := by
  have h : (fun s : ℝ => f (unscale r b ((fun j => r * (u j + b)) + s • Pi.single i (1 : ℝ)))) =
      fun s => (fun q : ℝ => f (u + q • Pi.single i (1 : ℝ))) (r⁻¹ * s) := by
    funext s
    congr 1
    funext j
    simp only [unscale, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  simp only [partialDeriv]
  rw [h]
  refine (deriv_comp_mul_left r⁻¹
    (fun q : ℝ => f (u + q • (Pi.single i (1 : ℝ) : Fin L → ℝ))) 0).trans ?_
  simp

private lemma partialDeriv_affine (f : (Fin d → ℝ) → ℝ) (c b : ℝ) (k : Fin d) (x : Fin d → ℝ) :
    partialDeriv (fun y => c * (f y + b)) k x = c * partialDeriv f k x := by
  simp [partialDeriv]

private lemma partialDeriv_smul (f : (Fin d → ℝ) → ℝ) (c : ℝ) (k : Fin d) (x : Fin d → ℝ) :
    partialDeriv (fun y => c * f y) k x = c * partialDeriv f k x := by
  simpa using partialDeriv_affine f c 0 k x

private lemma spatialDiv_smul (f : (Fin d → ℝ) → Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    spatialDiv (fun y k => c * f y k) x = c * spatialDiv f x := by
  simp only [spatialDiv, partialDeriv_smul, Finset.mul_sum]

private lemma tangentProj_smul (c : ℝ) (f : Fin L → ℝ) (i : Fin L) :
    tangentProj (fun j => c * f j) i = c * tangentProj f i := by
  simp only [tangentProj, ← Finset.mul_sum]
  ring

private lemma sum_projChemPot (X : State L M d) (t : ℝ) (x : Fin d → ℝ) :
    ∑ i, projChemPot X t x i = 0 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · exact sum_tangentProj hL.ne' _

private lemma spatialGrad_scaledState (X : State L M d) (r b t : ℝ) (x : Fin d → ℝ) :
    spatialGrad ((scaledState X r b).φ t) x = r • spatialGrad (X.φ t) x := by
  funext i k
  exact partialDeriv_affine (fun y => X.φ t y i) r b k x

private lemma projChemPot_scaledState (X : State L M d) (r b t : ℝ) (x : Fin d → ℝ) (i : Fin L) :
    projChemPot (scaledState X r b) t x i = r⁻¹ * projChemPot X t x i :=
  tangentProj_smul r⁻¹ (X.μ t x) i

private lemma spatialGrad_projChemPot_scaledState (X : State L M d) (r b t : ℝ)
    (x : Fin d → ℝ) (i : Fin L) (k : Fin d) :
    spatialGrad (projChemPot (scaledState X r b) t) x i k =
      r⁻¹ * spatialGrad (projChemPot X t) x i k := by
  simp only [spatialGrad, projChemPot_scaledState, partialDeriv_smul]

private lemma timeDeriv_scaledState (X : State L M d) (r b t : ℝ) (x : Fin d → ℝ) (i : Fin L) :
    timeDeriv (scaledState X r b).φ t x i = r * timeDeriv X.φ t x i := by
  simp [timeDeriv, scaledState]

private lemma speciesPot_scaled (P : Model L M d) (X : State L M d) {r : ℝ} (hr : r ≠ 0)
    (b : ℝ) : speciesPot (scaledModel P r b) (scaledState X r b) = speciesPot P X := by
  funext t x m
  change partialDeriv (P.N (unscale r b ((scaledState X r b).φ t x))) m (X.σ t x) = _
  rw [unscale_scaledState X hr]
  rfl

private lemma chemPhase_scaled (P : Model L M d) (X : State L M d) {r : ℝ} (hr : r ≠ 0)
    (b t : ℝ) (x : Fin d → ℝ) (i : Fin L) :
    chemPhase (scaledModel P r b).N ((scaledState X r b).φ t x) (X.σ t x) i =
      r⁻¹ * chemPhase P.N (X.φ t x) (X.σ t x) i :=
  partialDeriv_unscale (fun u => P.N u (X.σ t x)) hr b (X.φ t x) i

private lemma gradEnergyPhase_scaled (P : Model L M d) (X : State L M d) {r : ℝ} (hr : r ≠ 0)
    (b t : ℝ) (x : Fin d → ℝ) (i : Fin L) :
    gradEnergyPhase (scaledModel P r b).a ((scaledState X r b).φ t x)
        (spatialGrad ((scaledState X r b).φ t) x) i =
      r⁻¹ * gradEnergyPhase P.a (X.φ t x) (spatialGrad (X.φ t) x) i := by
  rw [spatialGrad_scaledState]
  have h := partialDeriv_unscale
    (fun u => P.a u (r⁻¹ • r • spatialGrad (X.φ t) x)) hr b (X.φ t x) i
  rw [inv_smul_smul₀ hr] at h
  simpa only [gradEnergyPhase, scaledModel, scaledState, inv_smul_smul₀ hr] using h

private lemma gradEnergyGrad_scaled (P : Model L M d) (X : State L M d) {r : ℝ} (hr : r ≠ 0)
    (b t : ℝ) (x : Fin d → ℝ) (i : Fin L) (k : Fin d) :
    gradEnergyGrad (scaledModel P r b).a ((scaledState X r b).φ t x)
        (spatialGrad ((scaledState X r b).φ t) x) i k =
      r⁻¹ * gradEnergyGrad P.a (X.φ t x) (spatialGrad (X.φ t) x) i k := by
  rw [spatialGrad_scaledState]
  simp only [gradEnergyGrad, scaledModel, unscale_scaledState X hr, smul_add,
    inv_smul_smul₀ hr, smul_smul]
  rw [deriv_comp_mul_left r⁻¹ (fun q : ℝ => P.a (X.φ t x) (spatialGrad (X.φ t) x +
    q • (Pi.single i (Pi.single k (1 : ℝ) : Fin d → ℝ) : Fin L → Fin d → ℝ))) 0]
  simp

/-! ### The changed fluxes, powers and free energy -/

private lemma tensorPhaseFlux_scaled (P : Model L M d) (X : State L M d) {r : ℝ} (hr : r ≠ 0)
    (b t : ℝ) (x : Fin d → ℝ) (i : Fin L) (k : Fin d) :
    tensorPhaseFlux (scaledMobilities P r b) (scaledState X r b) t x i k =
      r * phaseFlux P X t x i k := by
  simp only [tensorPhaseFlux, phaseFlux, scaledMobilities, unscale_scaledState X hr,
    spatialGrad_projChemPot_scaledState, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change r ^ 2 * P.C (X.φ t x) (X.σ t x) i j * _ = _
  field_simp

private lemma tensorSpeciesFlux_scaled (P : Model L M d) (X : State L M d) {r : ℝ} (hr : r ≠ 0)
    (b t : ℝ) (x : Fin d → ℝ) (m : Fin M) (k : Fin d) :
    tensorSpeciesFlux (scaledModel P r b) (scaledMobilities P r b) (scaledState X r b) t x m k =
      speciesFlux P X t x m k := by
  simp only [tensorSpeciesFlux, speciesFlux, scaledMobilities, unscale_scaledState X hr,
    speciesPot_scaled P X hr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private lemma tensorDissipation_scaled (P : Model L M d) (X : State L M d) {r : ℝ} (hr : r ≠ 0)
    (b t : ℝ) (x : Fin d → ℝ) :
    tensorDissipation (scaledModel P r b) (scaledMobilities P r b) (scaledState X r b) t x =
      dissipation P X t x := by
  have h (c e : ℝ) : r * c * (r⁻¹ * e) = c * e := by field_simp
  simp only [tensorDissipation, dissipation, tensorPhaseFlux_scaled P X hr,
    tensorSpeciesFlux_scaled P X hr, spatialGrad_projChemPot_scaledState,
    speciesPot_scaled P X hr, h]
  rfl

private lemma tensorEnergyFlux_scaled (P : Model L M d) (X : State L M d) {r : ℝ} (hr : r ≠ 0)
    (b t : ℝ) :
    tensorEnergyFlux (scaledModel P r b) (scaledMobilities P r b) (scaledState X r b) t =
      energyFlux P X t := by
  have h (c e : ℝ) : r * c * (r⁻¹ * e) = c * e := by field_simp
  have h' (c e : ℝ) : r⁻¹ * c * (r * e) = c * e := by field_simp
  funext x k
  simp only [tensorEnergyFlux, energyFlux, tensorPhaseFlux_scaled P X hr,
    tensorSpeciesFlux_scaled P X hr, projChemPot_scaledState, speciesPot_scaled P X hr,
    gradEnergyGrad_scaled P X hr, tangentProj_smul, timeDeriv_scaledState, h, h']
  simp only [scaledModel, unscale_scaledState X hr]
  rfl

private lemma freeEnergy_scaled (P : Model L M d) (X : State L M d) {r : ℝ} (hr : r ≠ 0)
    (b : ℝ) (Ω : Set (Fin d → ℝ)) :
    freeEnergy (scaledModel P r b) (scaledState X r b) Ω = freeEnergy P X Ω := by
  funext t
  simp only [freeEnergy, energyDensity, spatialGrad_scaledState, scaledModel,
    unscale_scaledState X hr, inv_smul_smul₀ hr]
  rfl

private lemma source_scaled (P : Model L M d) (X : State L M d) {r : ℝ} (hr : r ≠ 0)
    (b t : ℝ) (x : Fin d → ℝ) (i : Fin L) :
    (scaledModel P r b).U ((scaledState X r b).φ t x) ((scaledState X r b).σ t x) i =
      r * (P.U (X.φ t x) (X.σ t x) i + b * ∑ j, P.U (X.φ t x) (X.σ t x) j) := by
  simp only [scaledModel, unscale_scaledState X hr]
  rfl

private lemma sum_source_scaled (P : Model L M d) (X : State L M d) {r b : ℝ}
    (hr : r ≠ 0) (hrb : r * (1 + L * b) = 1) (t : ℝ) (x : Fin d → ℝ) :
    ∑ i, (scaledModel P r b).U ((scaledState X r b).φ t x) ((scaledState X r b).σ t x) i =
      ∑ i, P.U (X.φ t x) (X.σ t x) i := by
  simp only [source_scaled P X hr, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination (∑ i, P.U (X.φ t x) (X.σ t x) i) * hrb

private lemma sourcePower_scaled (P : Model L M d) (X : State L M d) {r : ℝ} (hr : r ≠ 0)
    (b t : ℝ) (x : Fin d → ℝ) :
    sourcePower (scaledModel P r b) (scaledState X r b) t x = sourcePower P X t x := by
  have h (c e s : ℝ) : r * (c + b * s) * (r⁻¹ * e) = c * e + b * s * e := by field_simp
  simp only [sourcePower, source_scaled P X hr, projChemPot_scaledState, speciesPot_scaled P X hr,
    h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_projChemPot, mul_zero, add_zero]
  simp only [scaledModel, unscale_scaledState X hr]
  rfl

private lemma volumeChangePower_scaled (P : Model L M d) (X : State L M d) {r b : ℝ}
    (hr : r ≠ 0) (hrb : r * (1 + L * b) = 1) (t : ℝ) (x : Fin d → ℝ) :
    volumeChangePower (scaledModel P r b) (scaledState X r b) t x =
      volumeChangePower P X t x := by
  have h : ∑ i, (scaledState X r b).φ t x i * projChemPot (scaledState X r b) t x i =
      ∑ i, X.φ t x i * projChemPot X t x i := by
    have h' (c e : ℝ) : r * (c + b) * (r⁻¹ * e) = c * e + b * e := by field_simp
    simp only [projChemPot_scaledState]
    simp only [scaledState, h', Finset.sum_add_distrib, ← Finset.mul_sum, sum_projChemPot,
      mul_zero, add_zero]
  simp only [volumeChangePower, sum_source_scaled P X hr hrb, h, speciesPot_scaled P X hr]
  simp only [scaledModel, unscale_scaledState X hr]
  rfl

/-! ### The changed fields solve the changed model -/

private lemma spatialDiv_convection_scaled {P : Model L M d} {X : State L M d} {I : Set ℝ}
    {Ω : Set (Fin d → ℝ)} (hX : IsSmoothSolution P X I Ω) (r b t : ℝ) (x : Fin d → ℝ)
    (i : Fin L) :
    spatialDiv (fun y k => (scaledState X r b).φ t y i * X.v t y k) x =
      r * (spatialDiv (fun y k => X.φ t y i * X.v t y k) x + b * spatialDiv (X.v t) x) := by
  have hline (k : Fin d) : ContDiff ℝ ∞ fun s : ℝ => (t, x + s • Pi.single k (1 : ℝ)) := by
    fun_prop
  simp only [spatialDiv, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hφ : DifferentiableAt ℝ (fun s : ℝ => X.φ t (x + s • Pi.single k (1 : ℝ)) i) 0 :=
    ((hX.contDiff_φ i).comp (hline k)).differentiable (by simp) 0
  have hv : DifferentiableAt ℝ (fun s : ℝ => X.v t (x + s • Pi.single k (1 : ℝ)) k) 0 :=
    ((hX.contDiff_v k).comp (hline k)).differentiable (by simp) 0
  have h := (((hφ.hasDerivAt.mul hv.hasDerivAt).add (hv.hasDerivAt.const_mul b)).const_mul r).deriv
  have h' := (hφ.hasDerivAt.mul hv.hasDerivAt).deriv
  simp only [partialDeriv]
  refine Eq.trans (congrArg (fun f : ℝ → ℝ => deriv f 0) ?_) (h.trans ?_)
  · funext s
    simp only [scaledState, Pi.add_apply, Pi.mul_apply]
    ring
  · rw [← h']
    rfl

private lemma isTensorSmoothSolution_scaled {P : Model L M d} {X : State L M d} {I J : Set ℝ}
    {Ω : Set (Fin d → ℝ)} (hX : IsSmoothSolution P X I Ω) (hJ : J ⊆ I) {r b : ℝ} (hr : r ≠ 0)
    (hrb : r * (1 + L * b) = 1) :
    IsTensorSmoothSolution (scaledModel P r b) (scaledMobilities P r b) (scaledState X r b)
      J Ω where
  contDiff_v := hX.contDiff_v
  contDiff_p := hX.contDiff_p
  contDiff_φ i := contDiff_const.mul ((hX.contDiff_φ i).add contDiff_const)
  contDiff_μ i := contDiff_const.mul (hX.contDiff_μ i)
  contDiff_σ := hX.contDiff_σ
  sum_φ t ht x hx := by
    have h := hX.sum_φ t (hJ ht) x hx
    simp only [scaledState, ← Finset.mul_sum, Finset.sum_add_distrib, h, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hrb
  div_v t ht x hx := by
    rw [sum_source_scaled P X hr hrb]
    exact hX.div_v t (hJ ht) x hx
  darcy t ht x hx k := by
    have h (c e f : ℝ) : r * c * (r⁻¹ * e - r⁻¹ * f) = c * (e - f) := by field_simp
    refine (hX.darcy t (hJ ht) x hx k).trans ?_
    change _ = -P.K * partialDeriv (X.p t) k x + P.K * ∑ i,
      spatialGrad ((scaledState X r b).φ t) x i k * (r⁻¹ * X.μ t x i -
        chemPhase (scaledModel P r b).N ((scaledState X r b).φ t x) (X.σ t x) i)
    simp only [spatialGrad_scaledState, chemPhase_scaled P X hr, Pi.smul_apply, smul_eq_mul, h]
  phase_eq t ht x hx i := by
    have h := hX.phase_eq t (hJ ht) x hx i
    have hv := hX.div_v t (hJ ht) x hx
    have hc := spatialDiv_convection_scaled hX r b t x i
    change _ + spatialDiv (fun y k => (scaledState X r b).φ t y i * X.v t y k) x = _
    simp only [hc, timeDeriv_scaledState, tensorPhaseFlux_scaled P X hr, spatialDiv_smul,
      source_scaled P X hr, ← hv]
    linear_combination r * h
  chemPot_eq t ht x hx i := by
    have h := hX.chemPot_eq t (hJ ht) x hx i
    have hΨ : partialDeriv (scaledModel P r b).Ψ i ((scaledState X r b).φ t x) =
        r⁻¹ * partialDeriv P.Ψ i (X.φ t x) := partialDeriv_unscale P.Ψ hr b (X.φ t x) i
    have hN := chemPhase_scaled P X hr b t x i
    change r⁻¹ * X.μ t x i = P.B * _ - P.B * _ + P.A * _ +
      chemPhase (scaledModel P r b).N ((scaledState X r b).φ t x) (X.σ t x) i
    simp only [gradEnergyPhase_scaled P X hr, gradEnergyGrad_scaled P X hr, spatialDiv_smul,
      hΨ, hN]
    linear_combination r⁻¹ * h
  species_eq t ht x hx m := by
    have h := hX.species_eq t (hJ ht) x hx m
    simp only [tensorSpeciesFlux_scaled P X hr]
    simp only [scaledModel, unscale_scaledState X hr]
    exact h

/-- Near a given time the volume fractions of a smooth solution are bounded below on a bounded
set. -/
private lemma exists_neg_le_volumeFraction {P : Model L M d} {X : State L M d} {I : Set ℝ}
    {Ω : Set (Fin d → ℝ)} (hX : IsSmoothSolution P X I Ω) (hΩb : Bornology.IsBounded Ω) (t : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ s ∈ Metric.ball t 1, ∀ x ∈ Ω, ∀ i, -b ≤ X.φ s x i := by
  have hc : Continuous fun q : ℝ × (Fin d → ℝ) => X.φ q.1 q.2 :=
    continuous_pi fun i => (hX.contDiff_φ i).continuous
  obtain ⟨c, hcb⟩ := ((isCompact_closedBall t (1 : ℝ)).prod
    hΩb.isCompact_closure).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|c|, abs_nonneg c, fun s hs x hx i => ?_⟩
  have h := hcb (s, x) ⟨Metric.ball_subset_closedBall hs, subset_closure hx⟩
  exact (abs_le.mp (((norm_le_pi_norm (X.φ s x) i).trans h).trans (le_abs_self c))).1

/-- **Energy identity of the multiphase Cahn–Hilliard–Darcy model.** Let $I \subseteq \mathbb R$
be open, let $\Omega \subseteq \mathbb R^d$ be open and bounded, let $P$ be model data (`Model`:
$K, A, B > 0$ and smooth $\Psi$, $a$, $N$, $C$, $D$), and let the fields
$X = (v, p, \varphi, \mu, \sigma)$ be a smooth solution on $I \times \Omega$
(`IsSmoothSolution`: every field is smooth on $\mathbb R \times \mathbb R^d$, and
$\sum_i \varphi_i = 1$ and the five equations of the model hold at every
$(t, x) \in I \times \Omega$). Then at every $t \in I$ the free energy
$\mathcal E(t)=\int_\Omega A\,\Psi(\varphi) + B\,a(\varphi, \nabla\varphi) + N(\varphi, \sigma)\,dx$
has the derivative

$$\frac{d\mathcal E}{dt} = \int_\Omega \Big( -C\nabla(\mathbb P\mu) : \nabla(\mathbb P\mu) -
D\nabla N_{,\sigma} : \nabla N_{,\sigma} - \frac{|v|^2}{K} +
S \cdot N_{,\sigma} + U \cdot \mathbb P\mu -
(\mathbf 1 \cdot U)\big(\varphi \cdot \mathbb P\mu + \sigma \cdot N_{,\sigma} - N - p\big) +
\operatorname{div} F \Big)\,dx,$$

where $F$ is the energy flux `energyFlux`,

$$F = (C\nabla(\mathbb P\mu))^\top \mathbb P\mu +
B (\mathbb P a_{,\nabla\varphi})^\top \partial_t\varphi +
(D\nabla N_{,\sigma})^\top N_{,\sigma} - (N + p)\,v;$$

the term
$\int_\Omega \operatorname{div} F\,dx$ takes the place of the source's boundary integrals.

Source: H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, Math. Models Methods Appl. Sci. 28 (2018),
arXiv:1701.06656v1, Theorem 2.1, with the source terms as in its proof, Eqs. (2.36)–(2.40). -/
public theorem hasDerivAt_freeEnergy {L M d : ℕ} (P : Model L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hX : IsSmoothSolution P X I Ω) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (freeEnergy P X Ω)
      (∫ x in Ω, (-dissipation P X t x + sourcePower P X t x - volumeChangePower P X t x +
        spatialDiv (energyFlux P X t) x)) t := by
  obtain ⟨b, hb, hφ⟩ := exists_neg_le_volumeFraction hX hΩb t
  have hpos : 0 < 1 + (L : ℝ) * b := by positivity
  have hr : 0 < (1 + (L : ℝ) * b)⁻¹ := inv_pos.mpr hpos
  have hrb : (1 + (L : ℝ) * b)⁻¹ * (1 + L * b) = 1 := inv_mul_cancel₀ hpos.ne'
  generalize (1 + (L : ℝ) * b)⁻¹ = r at hr hrb
  have h := (hasDerivAt_freeEnergy_and_antitoneOn (scaledModel P r b) (scaledMobilities P r b)
    (scaledState X r b) (hI.inter Metric.isOpen_ball) hΩ hΩb
    (isTensorSmoothSolution_scaled hX Set.inter_subset_left hr.ne' hrb)
    (fun s hs x hx i => mul_nonneg hr.le (by linarith [hφ s hs.2 x hx i]))).1 t
    ⟨ht, Metric.mem_ball_self one_pos⟩
  simpa only [freeEnergy_scaled P X hr.ne', tensorDissipation_scaled P X hr.ne',
    sourcePower_scaled P X hr.ne', volumeChangePower_scaled P X hr.ne' hrb,
    tensorEnergyFlux_scaled P X hr.ne'] using h

end WantedExt.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyWanted
