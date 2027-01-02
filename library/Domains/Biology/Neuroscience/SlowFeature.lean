/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-!
**Slow features of a stationary trajectory.** Write $q_g=pK\nabla g$ for the probability-weighted
velocity flux. The operator is $Dg=-\operatorname{div}(q_g)/p$ and the slowness is the diagonal
of the form $B(f,g)=\int_V p\nabla f^\top K\nabla g$. The coordinate directions may be taken
as the standard vectors in any dimension, or as the single direction $1$ on the real line.
The boundary calculation is proved on rectangular boxes; other domains enter through the
zero-flux Green identity. Given a complete eigenbasis, the smooth differential core has a unique
self-adjoint closure on the square-summability domain of the spectral series.

Source: The ATLAS roadmap, *Delta-optimal functions as eigenfunctions of the slowness operator*,
attributes the model to [Franzius, Sprekeler and Wiskott, *Slowness and sparseness lead to place,
head-direction, and spatial-view cells* (Methods, Optimization problem 2,
Theorems 1–5)][franzius2007slowness] (not read; unverified). The variational bounds are
derived here.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.SlowFeature

open MeasureTheory Matrix Filter Set
open scoped NNReal ENNReal BigOperators RealInnerProductSpace

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]

/-- **Coordinate derivatives.** Given directions $u_i$, the components of $\nabla f(x)$ are
$df_x(u_i)$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2)][franzius2007slowness]
(not read; unverified); coordinate formulation derived here. -/
noncomputable def grad (u : ι → X) (f : X → ℝ) (x : X) (i : ι) : ℝ :=
  fderiv ℝ f x (u i)

/-- **Weighted flux.** Its $i$-th component is $q_{g,i}=p\sum_j K_{ij}\partial_j g$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2)][franzius2007slowness]
(not read; unverified); weighted flux derived here. -/
noncomputable def flux (u : ι → X) (p : X → ℝ≥0) (K : X → Matrix ι ι ℝ) (g : X → ℝ)
    (x : X) (i : ι) : ℝ := p x * ((K x) *ᵥ grad u g x) i

/-- **Coordinate divergence.** For a vector field $q$, this is $\sum_i\partial_i q_i$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2)][franzius2007slowness]
(not read; unverified); coordinate divergence derived here. -/
noncomputable def div (u : ι → X) (q : X → ι → ℝ) (x : X) : ℝ :=
  ∑ i, grad u (fun y ↦ q y i) x i

/-- **Slowness operator.** Where the density is positive,
$Dg=-\operatorname{div}(pK\nabla g)/p$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2)][franzius2007slowness]
(not read; unverified); differential operator derived here. -/
noncomputable def operator (u : ι → X) (p : X → ℝ≥0) (K : X → Matrix ι ι ℝ) (g : X → ℝ)
    (x : X) : ℝ := -div u (flux u p K g) x / p x

/-- **Local energy.** The polarized slowness density, including the marginal density, is
$b(f,g)=p\nabla f^{\mathsf T}K\nabla g$. Its integral $B(g,g)$ is the slowness $\Delta(g)$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2)][franzius2007slowness]
(not read; unverified); polarized energy derived here. -/
noncomputable def energyDensity (u : ι → X) (p : X → ℝ≥0) (K : X → Matrix ι ι ℝ)
    (f g : X → ℝ) (x : X) : ℝ := p x * (grad u f x ⬝ᵥ ((K x) *ᵥ grad u g x))

attribute [inherit_doc grad] grad.eq_1
attribute [inherit_doc flux] flux.eq_1
attribute [inherit_doc div] div.eq_1
attribute [inherit_doc operator] operator.eq_1
attribute [inherit_doc energyDensity] energyDensity.eq_1

variable {u : ι → X} {f g : X → ℝ} {p : X → ℝ≥0} {K : X → Matrix ι ι ℝ}

private theorem product_rule {x : X} (hf : DifferentiableAt ℝ f x)
    (hq : ∀ i, DifferentiableAt ℝ (fun y ↦ flux u p K g y i) x) :
    div u (fun y i ↦ f y * flux u p K g y i) x =
      f x * div u (flux u p K g) x + energyDensity u p K f g x := by
  simp only [div, energyDensity, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold grad
  rw [fderiv_fun_mul hf (hq i)]
  simp only [add_apply, smul_apply, smul_eq_mul, add_right_inj]
  unfold flux grad
  ring

variable [MeasurableSpace X] {ν : Measure X}

/-- **Weighted Green identity.** Let $q=pK\nabla g$ and let $ds$ denote volume restricted to
$V$. Suppose $p>0$ almost everywhere, $f$ and the coordinates of $q$ are differentiable there,
$f\operatorname{div}q$ and $b(f,g)$ are integrable, and $\int_V\operatorname{div}(fq)=0$.
Then $\int_V fDg\,p\,ds=\int_V b(f,g)\,ds$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Theorems 1–5)][franzius2007slowness]
(not read; unverified); derived here by the product rule. -/
theorem green_identity (hp : Measurable p) (hpos : ∀ᵐ x ∂ν, 0 < p x)
    (hf : ∀ᵐ x ∂ν, DifferentiableAt ℝ f x)
    (hq : ∀ᵐ x ∂ν, ∀ i, DifferentiableAt ℝ (fun y ↦ flux u p K g y i) x)
    (hi : Integrable (fun x ↦ f x * div u (flux u p K g) x) ν)
    (he : Integrable (energyDensity u p K f g) ν)
    (hz : ∫ x, div u (fun y i ↦ f y * flux u p K g y i) x ∂ν = 0) :
    (∫ x, f x * operator u p K g x ∂ν.withDensity (fun x ↦ p x)) =
      ∫ x, energyDensity u p K f g x ∂ν := by
  have prodEq := integral_congr_ae (hf.and hq |>.mono fun x hx ↦ product_rule hx.1 hx.2)
  rw [integral_add hi he, hz] at prodEq
  rw [integral_withDensity_eq_integral_smul hp]
  calc
    _ = ∫ x, -(f x * div u (flux u p K g) x) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hpos] with x hx
      change (p x : ℝ) * (f x * (-_ / (p x : ℝ))) = _
      field_simp [NNReal.coe_ne_zero.mpr hx.ne']
    _ = _ := by rw [integral_neg]; linarith

section Box

variable {n : ℕ}
local notation "State" => Fin (n + 1) → ℝ
local notation "axis" => (fun i : Fin (n + 1) ↦ Pi.single i (1 : ℝ))

/-- **No boundary contribution on a box.** Let $a\le b$ and let the coordinate fields $q_i$ be
continuous on $[a,b]$, differentiable in its open interior and have integrable divergence.
If $q_i$ vanishes on both faces perpendicular to coordinate $i$, then
$\int_{[a,b]}\sum_i\partial_i q_i=0$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2)][franzius2007slowness]
(not read; unverified); rectangular boundary calculation derived here. -/
theorem box_integral_div_eq_zero {a b : State} (hab : a ≤ b) (q : State → Fin (n + 1) → ℝ)
    (hc : ∀ i, ContinuousOn (fun x ↦ q x i) (Icc a b))
    (hd : ∀ x ∈ Set.pi univ (fun i ↦ Ioo (a i) (b i)), ∀ i,
      DifferentiableAt ℝ (fun y ↦ q y i) x)
    (hi : IntegrableOn (div axis q) (Icc a b))
    (hface : ∀ i y, y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
      q (i.insertNth (b i) y) i = 0 ∧ q (i.insertNth (a i) y) i = 0) :
    ∫ x in Icc a b, div axis q x = 0 := by
  have hbox := integral_divergence_of_hasFDerivAt_off_countable' a b hab (fun i x ↦ q x i)
    (fun i ↦ fderiv ℝ (fun y ↦ q y i)) ∅ countable_empty hc
    (fun x hx i ↦ (hd x hx.1 i).hasFDerivAt) hi
  refine hbox.trans (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [setIntegral_eq_zero_of_forall_eq_zero (fun y hy ↦ (hface i y hy).1),
    setIntegral_eq_zero_of_forall_eq_zero (fun y hy ↦ (hface i y hy).2), sub_zero]

/-- **Green identity with reflecting faces.** On a box $V=[a,b]$, let $p>0$ be measurable,
$f$ and the coordinates of $q=pK\nabla g$ differentiable on the box, and both
$f\operatorname{div}q$ and $b(f,g)$ integrable. If $(K\nabla g)_i=0$ on the two faces normal
to direction $i$, then $\int_V fDg\,p\,ds=\int_V p\nabla f^\top K\nabla g\,ds$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2)][franzius2007slowness]
(not read; unverified); box specialization derived here. -/
theorem box_green_identity {a b : State} (hab : a ≤ b) {p : State → ℝ≥0}
    {K : State → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f g : State → ℝ}
    (hp : Measurable p) (hpos : ∀ x ∈ Icc a b, 0 < p x)
    (hf : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hq : ∀ x ∈ Icc a b, ∀ i, DifferentiableAt ℝ (fun y ↦ flux axis p K g y i) x)
    (hi : IntegrableOn (fun x ↦ f x * div axis (flux axis p K g) x) (Icc a b))
    (he : IntegrableOn (energyDensity axis p K f g) (Icc a b))
    (hface : ∀ i y, y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
      ∀ c ∈ ({a i, b i} : Set ℝ),
        (K (i.insertNth c y) *ᵥ grad axis g (i.insertNth c y)) i = 0) :
    (∫ x, f x * operator axis p K g x ∂(volume.restrict (Icc a b)).withDensity (fun x ↦ p x)) =
      ∫ x in Icc a b, energyDensity axis p K f g x := by
  have hmem := ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))
  apply green_identity hp (hmem.mono hpos) (hmem.mono hf) (hmem.mono hq) hi he
  apply box_integral_div_eq_zero hab
  · intro i x hx
    exact ((hf x hx).mul (hq x hx i)).continuousAt.continuousWithinAt
  · intro x hx i
    have hclosed : x ∈ Icc a b :=
      ⟨fun j ↦ (hx j (mem_univ _)).1.le, fun j ↦ (hx j (mem_univ _)).2.le⟩
    exact (hf x hclosed).mul (hq x hclosed i)
  · exact (hi.add he).congr (hmem.mono fun x hx ↦ (product_rule (hf x hx) (hq x hx)).symm)
  · intro i y hy
    simp [flux, hface i y hy (b i) (by simp), hface i y hy (a i) (by simp)]

end Box

/-- **Green formula for a class of observables.** For every pair of admissible functions the
formula is $\langle f,Dg\rangle=B(f,g)$, where $B(f,g)=\int p\nabla f^\top K\nabla g\,ds$.
This packages the integration-by-parts step separately from the spectral argument.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2)][franzius2007slowness]
(not read; unverified); zero-flux formulation derived here. -/
def GreenOn (A : Set (X → ℝ)) (ν : Measure X) (u : ι → X) (p : X → ℝ≥0)
    (K : X → Matrix ι ι ℝ) : Prop :=
  ∀ f ∈ A, ∀ g ∈ A, (∫ x, f x * operator u p K g x ∂ν.withDensity (fun x ↦ p x)) =
    ∫ x, energyDensity u p K f g x ∂ν

variable {A : Set (X → ℝ)}

/-- **Green formula on a reflecting box.** For a class of functions differentiable on $V=[a,b]$
with differentiable flux components, suppose $f\operatorname{div}q_g$ and $b(f,g)$ are integrable
for every pair. When $p>0$ is measurable and $(K\nabla g)_i$ vanishes on the two $i$-faces,
the entire class satisfies $\langle f,Dg\rangle=B(f,g)$ without a boundary-integral hypothesis.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2)][franzius2007slowness]
(not read; unverified); rectangular Green formula derived here. -/
theorem box_greenOn {n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    {A : Set ((Fin (n + 1) → ℝ) → ℝ)} {p : (Fin (n + 1) → ℝ) → ℝ≥0}
    {K : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hp : Measurable p) (hpos : ∀ x ∈ Icc a b, 0 < p x)
    (hf : ∀ f ∈ A, ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (hq : ∀ g ∈ A, ∀ x ∈ Icc a b, ∀ i,
      DifferentiableAt ℝ (fun y ↦ flux (fun j ↦ Pi.single j 1) p K g y i) x)
    (hi : ∀ f ∈ A, ∀ g ∈ A, IntegrableOn (fun x ↦ f x *
      div (fun j ↦ Pi.single j 1) (flux (fun j ↦ Pi.single j 1) p K g) x) (Icc a b))
    (he : ∀ f ∈ A, ∀ g ∈ A, IntegrableOn (energyDensity (fun j ↦ Pi.single j 1) p K f g) (Icc a b))
    (hface : ∀ g ∈ A, ∀ i y, y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
      ∀ c ∈ ({a i, b i} : Set ℝ), (K (i.insertNth c y) *ᵥ
        grad (fun j ↦ Pi.single j 1) g (i.insertNth c y)) i = 0) :
    GreenOn A (volume.restrict (Icc a b)) (fun j ↦ Pi.single j 1) p K :=
  fun f hfa g hga ↦ box_green_identity hab hp hpos (hf f hfa) (hq g hga)
    (hi f hfa g hga) (he f hfa g hga) (hface g hga)

private theorem energy_comm (hK : ∀ᵐ x ∂ν, (K x).PosSemidef) :
    (∫ x, energyDensity u p K f g x ∂ν) = ∫ x, energyDensity u p K g f x ∂ν := by
  apply integral_congr_ae
  filter_upwards [hK] with x hx
  unfold energyDensity
  congr 1
  simpa using hx.isHermitian.star_dotProduct_mulVec_comm (grad u f x) (grad u g x)

/-- **Symmetry and positivity.** Under the Green formula and $K\succeq0$ almost everywhere,
$\langle f,Dg\rangle=B(f,g)=\langle Df,g\rangle$ for admissible $f,g$, and
$\langle f,Df\rangle=B(f,f)\ge0$. This is symmetry on the stated domain, not a claim about
the domain of the Hilbert-space adjoint.

Source: [Franzius, Sprekeler and Wiskott (Methods, Theorems 1–5)][franzius2007slowness]
(not read; unverified). -/
theorem symmetry_nonneg (hG : GreenOn A ν u p K) (hK : ∀ᵐ x ∂ν, (K x).PosSemidef)
    (hf : f ∈ A) (hg : g ∈ A) :
    ((∫ x, f x * operator u p K g x ∂ν.withDensity (fun x ↦ p x)) =
      ∫ x, energyDensity u p K f g x ∂ν) ∧
    ((∫ x, energyDensity u p K f g x ∂ν) =
      ∫ x, operator u p K f x * g x ∂ν.withDensity (fun x ↦ p x)) ∧
    ((∫ x, f x * operator u p K f x ∂ν.withDensity (fun x ↦ p x)) =
      ∫ x, energyDensity u p K f f x ∂ν) ∧ 0 ≤ ∫ x, energyDensity u p K f f x ∂ν := by
  refine ⟨hG f hf g hg, ?_, hG f hf f hf, ?_⟩
  · rw [energy_comm hK, ← hG g hg f hf]
    exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  · apply integral_nonneg_of_ae
    filter_upwards [hK] with x hx
    exact mul_nonneg (p x).coe_nonneg (by simpa using hx.dotProduct_mulVec_nonneg (grad u f x))

section Moments

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {v w : Lp ℝ 2 μ} {a b : S → ℝ}

private theorem inner_integral (hv : ⇑v =ᵐ[μ] a) (hw : ⇑w =ᵐ[μ] b) :
    inner ℝ v w = ∫ x, a x * b x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv, hw] with x hx hy
  simp [hx, hy, mul_comm]

omit [Fintype ι] in
/-- **Conditional second moments are positive semidefinite.** Under a velocity law $\mu$ with
square-integrable coordinates $v_i$, the matrix $K_{ij}=\int v_i v_j\,d\mu$ is a real Gram
matrix, hence symmetric positive semidefinite. Use the conditional law at each position for
$\mu(dv)=p(v\mid s)\,dv$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2)][franzius2007slowness]
(not read; unverified). -/
theorem secondMoment_posSemidef {v : ι → S → ℝ} (hv : ∀ i, MemLp (v i) 2 μ) :
    (Matrix.of fun i j ↦ ∫ x, v i x * v j x ∂μ).PosSemidef := by
  have hmat : (Matrix.of fun i j ↦ ∫ x, v i x * v j x ∂μ) =
      Matrix.gram ℝ (fun i ↦ (hv i).toLp (v i)) := by
    ext i j
    exact (inner_integral (hv i).coeFn_toLp (hv j).coeFn_toLp).symm
  rw [hmat]
  exact Matrix.posSemidef_gram _ _

end Moments

omit [MeasurableSpace X] in
/-- **The constant mode.** Every constant $c$ has $D(c)=0$, since $\nabla c=0$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2)][franzius2007slowness]
(not read; unverified); constant-mode calculation derived here. -/
theorem operator_const (u : ι → X) (p : X → ℝ≥0) (K : X → Matrix ι ι ℝ) (c : ℝ) :
    operator u p K (fun _ ↦ c) = 0 := by
  have hc (y : X) : grad u (fun _ ↦ c) y = 0 := by ext; simp [grad]
  funext x
  simp [operator, div, flux, hc, grad]

local notation "weighted" ν:arg p:arg => Measure.withDensity ν (fun x ↦ (p x : ℝ≥0∞))

/-- **Slowness of a normalized eigenfunction.** With $\mu=p\,ds$, the Green identity,
$Df=\lambda f$ almost everywhere and $\int f^2\,d\mu=1$ imply $\Delta(f)=\lambda$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Theorems 1–5)][franzius2007slowness]
(not read; unverified). -/
theorem eigen_slowness (hG : GreenOn A ν u p K) {rate : ℝ} (hf : f ∈ A)
    (heig : operator u p K f =ᵐ[weighted ν p] fun x ↦ rate * f x)
    (hnorm : (∫ x, f x ^ 2 ∂weighted ν p) = 1) :
    (∫ x, energyDensity u p K f f x ∂ν) = rate := by
  rw [← hG f hf f hf]
  calc
    _ = ∫ x, rate * f x ^ 2 ∂weighted ν p := by
      apply integral_congr_ae
      filter_upwards [heig] with x hx
      rw [hx]
      ring
    _ = _ := by rw [integral_const_mul, hnorm, mul_one]

/-- **Feature constraints.** If $e_k$ represent a Hilbert basis for $L^2(\mu)$ and $e_0=1$
almost everywhere, then $\int e_i e_j\,d\mu=\delta_{ij}$ and, for $j\ne0$,
$\int e_j\,d\mu=0$ and $\int e_j^2\,d\mu=1$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2)][franzius2007slowness]
(not read; unverified). -/
theorem feature_constraints {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {e : ℕ → S → ℝ} (hr : ∀ k, ⇑(b k) =ᵐ[μ] e k)
    (hzero : e 0 =ᵐ[μ] fun _ ↦ 1) :
    (∀ i j, (∫ x, e i x * e j x ∂μ) = if i = j then 1 else 0) ∧
      ∀ j, j ≠ 0 → (∫ x, e j x ∂μ) = 0 ∧ (∫ x, e j x ^ 2 ∂μ) = 1 := by
  have hgram (i j : ℕ) := (inner_integral (hr i) (hr j)).symm.trans
    ((orthonormal_iff_ite.mp b.orthonormal) i j)
  refine ⟨hgram, fun j hj ↦ ⟨?_, ?_⟩⟩
  · have hmean : (∫ x, e j x * e 0 x ∂μ) = ∫ x, e j x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hzero] with x hx using by simp [hx]
    simpa [hj, hmean] using hgram j 0
  · simpa [pow_two] using hgram j j

private theorem square_coefficients {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis ℕ ℝ E) (v : E) : HasSum (fun k ↦ (inner ℝ v (b k)) ^ 2) (‖v‖ ^ 2) := by
  rw [← real_inner_self_eq_norm_sq]
  exact (b.hasSum_inner_mul_inner v v).congr_fun fun k ↦ by rw [real_inner_comm (b k) v, pow_two]

private theorem weight_bound {J : ℕ} {w r : ℕ → ℝ} {cost c : ℝ}
    (hmass : HasSum w (J : ℝ)) (hcost : HasSum (fun k ↦ r k * w k) cost)
    (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∀ k, w k ≤ 1)
    (hlo : ∀ k < J, r k ≤ c) (hhi : ∀ k, c ≤ r (k + J)) :
    ∑ k ∈ Finset.range J, r k ≤ cost := by
  have hdiff := hcost.sub (hmass.mul_left c)
  have htail := (hasSum_nat_add_iff' J).mpr hdiff
  have htailSum : HasSum (fun k ↦ (r (k + J) - c) * w (k + J)) _ :=
    htail.congr_fun fun k ↦ (sub_mul _ _ _)
  have hgap : cost - ∑ k ∈ Finset.range J, r k =
      ∑ k ∈ Finset.range J, (c - r k) * (1 - w k) + ∑' k, (r (k + J) - c) * w (k + J) := by
    have hterm (k : ℕ) : (c - r k) * (1 - w k) = (c - r k) + (r k * w k - c * w k) := by ring
    simp_rw [hterm, Finset.sum_add_distrib, htailSum.tsum_eq]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  apply sub_nonneg.mp
  rw [hgap]
  exact add_nonneg (Finset.sum_nonneg fun k hk ↦ mul_nonneg
    (sub_nonneg.mpr (hlo k (Finset.mem_range.mp hk))) (sub_nonneg.mpr (hw₁ k)))
    (tsum_nonneg fun k ↦ mul_nonneg (sub_nonneg.mpr (hhi k)) (hw₀ _))

section Spectrum

variable (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (weighted ν p))) {e : ℕ → X → ℝ} {rate : ℕ → ℝ}
    (hG : GreenOn A ν u p K) (hK : ∀ᵐ x ∂ν, (K x).PosSemidef)
    (hr : ∀ k, ⇑(b k) =ᵐ[weighted ν p] e k) (hA : ∀ k, e k ∈ A)
    (hD : ∀ k, operator u p K (e k) =ᵐ[weighted ν p] fun x ↦ rate k * e k x)

include hG hK hr hA hD

private theorem core_coefficient (hg : g ∈ A) {v w : Lp ℝ 2 (weighted ν p)}
    (hv : ⇑v =ᵐ[weighted ν p] g) (hw : ⇑w =ᵐ[weighted ν p] operator u p K g) (k : ℕ) :
    inner ℝ (b k) w = rate k * inner ℝ v (b k) := by
  rw [inner_integral (hr k) hw, inner_integral hv (hr k)]
  obtain ⟨hleft, hright, _⟩ := symmetry_nonneg hG hK (hA k) hg
  rw [hleft, hright, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hD k] with x hx
  rw [hx]
  ring

/-- **Spectral expansion of slowness.** For an admissible $g$ with $g,Dg\in L^2(\mu)$, a
complete orthonormal basis of admissible eigenfunctions gives the convergent sum
$\Delta(g)=\sum_{k\ge0}\lambda_k\langle g,e_k\rangle^2$. There is no finite-support condition.

Source: [Franzius, Sprekeler and Wiskott (Methods, Theorems 1–5)][franzius2007slowness]
(not read; unverified); derived here from the Green formula and Parseval's identity. -/
theorem spectral_slowness (hg : g ∈ A) (hg₂ : MemLp g 2 (weighted ν p))
    (hd₂ : MemLp (operator u p K g) 2 (weighted ν p)) :
    HasSum (fun k ↦ rate k * (inner ℝ (hg₂.toLp g) (b k)) ^ 2)
      (∫ x, energyDensity u p K g g x ∂ν) := by
  have hcoeff := core_coefficient b hG hK hr hA hD hg hg₂.coeFn_toLp hd₂.coeFn_toLp
  have hpair := b.hasSum_inner_mul_inner (hg₂.toLp g) (hd₂.toLp _)
  rw [inner_integral hg₂.coeFn_toLp hd₂.coeFn_toLp, hG g hg g hg] at hpair
  exact hpair.congr_fun fun k ↦ by rw [hcoeff]; ring

/-- **Sequential slow feature bound.** Suppose the eigenvalues are nondecreasing. Every
admissible unit vector $g$ in the operator domain orthogonal to the first $j$ eigenfunctions
satisfies $\lambda_j\le\Delta(g)$. This also works at repeated eigenvalues and for $j=0$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2)][franzius2007slowness]
(not read; unverified). -/
theorem sequential_bound (hmono : Monotone rate) (j : ℕ) (hg : g ∈ A)
    (hg₂ : MemLp g 2 (weighted ν p)) (hd₂ : MemLp (operator u p K g) 2 (weighted ν p))
    (hn : ‖hg₂.toLp g‖ = 1) (ho : ∀ k < j, inner ℝ (hg₂.toLp g) (b k) = 0) :
    rate j ≤ ∫ x, energyDensity u p K g g x ∂ν := by
  have hmass := (square_coefficients b (hg₂.toLp g)).mul_left (rate j)
  rw [hn, one_pow, mul_one] at hmass
  apply hasSum_le _ hmass (spectral_slowness b hG hK hr hA hD hg hg₂ hd₂)
  intro k
  by_cases hk : k < j
  · simp [ho k hk]
  · exact mul_le_mul_of_nonneg_right (hmono (le_of_not_gt hk)) (sq_nonneg _)

/-- **Joint slow feature bound.** For nondecreasing eigenvalues and any $J$ admissible orthonormal
functions $g_i$ orthogonal to $e_0$, with $Dg_i\in L^2$, one has
$\sum_{k=1}^J\lambda_k\le\sum_i\Delta(g_i)$. When $e_0=1$ and $\lambda_0=0<\lambda_1$,
these are precisely the first $J$ nonzero eigenvalues and orthogonality to $e_0$ is zero mean.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2)][franzius2007slowness]
(not read; unverified); simultaneous bound derived here. -/
theorem joint_bound (hmono : Monotone rate) {J : ℕ} (g : Fin J → X → ℝ) (hg : ∀ i, g i ∈ A)
    (hg₂ : ∀ i, MemLp (g i) 2 (weighted ν p))
    (hd₂ : ∀ i, MemLp (operator u p K (g i)) 2 (weighted ν p))
    (hon : Orthonormal ℝ (fun i ↦ (hg₂ i).toLp (g i)))
    (ho : ∀ i, inner ℝ ((hg₂ i).toLp (g i)) (b 0) = 0) :
    ∑ k ∈ Finset.range J, rate (k + 1) ≤ ∑ i, ∫ x, energyDensity u p K (g i) (g i) x ∂ν := by
  set w : ℕ → ℝ := fun k ↦ ∑ i, (inner ℝ ((hg₂ i).toLp (g i)) (b (k + 1))) ^ 2
  have hmass : HasSum w (J : ℝ) := by
    have hs (i : Fin J) := (hasSum_nat_add_iff' 1).mpr (square_coefficients b ((hg₂ i).toLp _))
    simpa [w, hon.norm_eq_one, ho] using hasSum_sum (s := Finset.univ) (fun i _ ↦ hs i)
  have hcost (i : Fin J) := (hasSum_nat_add_iff' 1).mpr
    (spectral_slowness b hG hK hr hA hD (hg i) (hg₂ i) (hd₂ i))
  have htotal : HasSum (fun k ↦ rate (k + 1) * w k)
      (∑ i, ∫ x, energyDensity u p K (g i) (g i) x ∂ν) := by
    simpa [w, Finset.mul_sum, ho] using hasSum_sum (s := Finset.univ) (fun i _ ↦ hcost i)
  apply weight_bound (c := rate J) hmass htotal (fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · intro k
    simpa [w, Real.norm_eq_abs, sq_abs, b.orthonormal.norm_eq_one] using
      hon.sum_inner_products_le (s := Finset.univ) (b (k + 1))
  · intro k hk
    exact hmono (Nat.succ_le_of_lt hk)
  · intro k
    exact hmono (by omega)

/-- **Optimal slow features.** Let $e_0=1$ in a complete orthonormal eigenbasis for the
reflecting Green formula, with positive semidefinite $K$ and eigenvalues in increasing
(nonstrict) order. Suppose only constants in the admissible class have zero image. Then
$\lambda_0=0$, all later eigenvalues are positive, and $\Delta(e_k)=\lambda_k$. The nonconstant
modes have zero mean and the full Gram matrix is the identity. Among all admissible unit vectors
orthogonal to the first $j$ modes the minimum is $\lambda_j$; among all orthonormal zero-mean
$J$-tuples the minimum sum is $\sum_{k=1}^J\lambda_k$. Competitors and their images are in
weighted $L^2$; there is no restriction to spans of finitely many modes.

Source: [Franzius, Sprekeler and Wiskott (Methods, Optimization problem 2,
Theorems 1–5)][franzius2007slowness] (not read; unverified); the joint minimum is derived here. -/
theorem optimal_features (hzero : e 0 = fun _ ↦ 1) (hmono : Monotone rate)
    (hker : ∀ f ∈ A, operator u p K f =ᵐ[weighted ν p] (fun _ ↦ 0) →
      ∃ c : ℝ, f =ᵐ[weighted ν p] fun _ ↦ c) :
    rate 0 = 0 ∧ (∀ j, 0 < rate (j + 1)) ∧
    (∀ i j, (∫ x, e i x * e j x ∂weighted ν p) = if i = j then 1 else 0) ∧
    (∀ j, (∫ x, e (j + 1) x ∂weighted ν p) = 0) ∧
    (∀ k, (∫ x, energyDensity u p K (e k) (e k) x ∂ν) = rate k) ∧
    (∀ j g, g ∈ A → MemLp g 2 (weighted ν p) → MemLp (operator u p K g) 2 (weighted ν p) →
      (∫ x, g x ^ 2 ∂weighted ν p) = 1 → (∀ k < j, (∫ x, g x * e k x ∂weighted ν p) = 0) →
      rate j ≤ ∫ x, energyDensity u p K g g x ∂ν) ∧
    (∀ J (f : Fin J → X → ℝ), (∀ i, f i ∈ A) → (∀ i, MemLp (f i) 2 (weighted ν p)) →
      (∀ i, MemLp (operator u p K (f i)) 2 (weighted ν p)) →
      (∀ i j, (∫ x, f i x * f j x ∂weighted ν p) = if i = j then 1 else 0) →
      (∀ i, (∫ x, f i x ∂weighted ν p) = 0) →
      ∑ k ∈ Finset.range J, rate (k + 1) ≤ ∑ i, ∫ x, energyDensity u p K (f i) (f i) x ∂ν) ∧
    (∀ J, (∑ k ∈ Finset.range J, ∫ x, energyDensity u p K (e (k + 1)) (e (k + 1)) x ∂ν) =
      ∑ k ∈ Finset.range J, rate (k + 1)) ∧ IsProbabilityMeasure (weighted ν p) := by
  obtain ⟨hgram, hcon⟩ := feature_constraints b hr hzero.eventuallyEq
  have hnorm (k : ℕ) : (∫ x, e k x ^ 2 ∂weighted ν p) = 1 := by simpa [pow_two] using hgram k k
  have he (k : ℕ) := eigen_slowness hG (hA k) (hD k) (hnorm k)
  refine ⟨?_, ?_, hgram, fun j ↦ (hcon _ j.succ_ne_zero).1, he, ?_, ?_,
    fun J ↦ Finset.sum_congr rfl (fun k _ ↦ he (k + 1)), ?_⟩
  · rw [← he, ← hG _ (hA 0) _ (hA 0), hzero, operator_const]
    simp
  · intro j
    have hnn := (symmetry_nonneg hG hK (hA (j + 1)) (hA (j + 1))).2.2.2
    rw [he] at hnn
    apply lt_of_le_of_ne hnn
    intro hz
    obtain ⟨c, hc⟩ := hker _ (hA (j + 1)) (by simpa [← hz] using hD (j + 1))
    have hsq : (∫ x, e (j + 1) x ^ 2 ∂weighted ν p) =
        ∫ x, c * e (j + 1) x ∂weighted ν p :=
      integral_congr_ae (hc.mono fun x hx ↦ by simp [hx, pow_two])
    rw [hnorm, integral_const_mul, (hcon _ j.succ_ne_zero).1, mul_zero] at hsq
    exact one_ne_zero hsq
  · intro j g hg hg₂ hd₂ hn ho
    apply sequential_bound b hG hK hr hA hD hmono j hg hg₂ hd₂
    · have hsq := inner_integral hg₂.coeFn_toLp hg₂.coeFn_toLp
      rw [real_inner_self_eq_norm_sq] at hsq
      simp_rw [← pow_two, hn] at hsq
      nlinarith [norm_nonneg (hg₂.toLp g)]
    · intro k hk
      rw [inner_integral hg₂.coeFn_toLp (hr k), ho k hk]
  · intro J f hf hf₂ hd₂ horth hmean
    apply joint_bound b hG hK hr hA hD hmono f hf hf₂ hd₂
    · exact orthonormal_iff_ite.mpr fun i j ↦
        (inner_integral (hf₂ i).coeFn_toLp (hf₂ j).coeFn_toLp).trans (horth i j)
    · intro i
      simpa [inner_integral (hf₂ i).coeFn_toLp (hr 0), hzero] using hmean i
  · apply isProbabilityMeasure_iff_real.mpr
    simpa [hzero] using hgram 0 0

end Spectrum

section SpectralOperator

open scoped LinearPMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis ℕ ℝ E) (r : ℕ → ℝ)

/-- **Spectral graph in Fourier coordinates.** A pair $(x,y)$ lies in the graph precisely when
$\langle e_k,y\rangle=\lambda_k\langle e_k,x\rangle$ for every $k$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Theorems 1–5)][franzius2007slowness]
(not read; unverified); graph characterization derived here. -/
def spectralGraph : Submodule ℝ (E × E) where
  carrier := {z | ∀ k, inner ℝ (b k) z.2 = r k * inner ℝ (b k) z.1}
  zero_mem' := by simp
  add_mem' {x y} hx hy k := by
    change inner ℝ _ (x.2 + y.2) = r k * inner ℝ _ (x.1 + y.1)
    rw [inner_add_right, inner_add_right, hx k, hy k, mul_add]
  smul_mem' a x hx k := by
    change inner ℝ _ (a • x.2) = r k * inner ℝ _ (a • x.1)
    rw [real_inner_smul_right, real_inner_smul_right, hx k, mul_left_comm]

private theorem graph_of_subspace {M : Submodule ℝ (E × E)} (hM : M ≤ spectralGraph b r) :
    M.toLinearPMap.graph = M := by
  apply M.toLinearPMap_graph_eq
  intro z hz hx
  apply b.repr.injective
  ext k
  rw [b.repr_apply_apply, b.repr_apply_apply, hM hz k, hx, inner_zero_right, mul_zero]

/-- **Maximal spectral slowness operator.** In the complete real orthonormal basis $e_k$, the
operator $S$ has graph $\{(x,y):\langle e_k,y\rangle=\lambda_k\langle e_k,x\rangle\ \forall k\}$.
Thus it acts on its natural square-summability domain, without a bound on $\lambda_k$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Theorems 1–5)][franzius2007slowness]
(not read; unverified); maximal Hilbert-space realization derived here. -/
noncomputable def spectralOperator : E →ₗ.[ℝ] E := (spectralGraph b r).toLinearPMap

private theorem spectral_graph : (spectralOperator b r).graph = spectralGraph b r :=
  graph_of_subspace b r le_rfl

private theorem eigen_pair (k : ℕ) : (b k, r k • b k) ∈ spectralGraph b r := by
  intro j
  change inner ℝ (b j) (r k • b k) = r j * inner ℝ (b j) (b k)
  rw [real_inner_smul_right]
  by_cases hj : j = k
  · rw [hj]
  · simp [b.orthonormal.inner_eq_zero hj]

/-- **Square-summability domain and action.** A vector $x$ belongs to the maximal domain exactly
when $\sum_k \lambda_k^2|\langle e_k,x\rangle|^2<\infty$. On it the series
$\sum_k\lambda_k\langle e_k,x\rangle e_k$ converges in norm to $Sx$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Theorems 1–5)][franzius2007slowness]
(not read; unverified); domain and convergence derived here. -/
theorem spectral_domain_action :
    (∀ x, x ∈ (spectralOperator b r).domain ↔
      Summable (fun k ↦ r k ^ 2 * inner ℝ (b k) x ^ 2)) ∧
    ∀ x : (spectralOperator b r).domain,
      HasSum (fun k ↦ (r k * inner ℝ (b k) (x : E)) • b k) (spectralOperator b r x) := by
  constructor
  · intro x
    rw [LinearPMap.mem_domain_iff, spectral_graph]
    constructor
    · rintro ⟨y, hy⟩
      refine (square_coefficients b y).summable.congr fun k ↦ ?_
      rw [real_inner_comm (b k) y, hy k, mul_pow]
    · intro hs
      have hm : Memℓp (fun k ↦ r k * inner ℝ (b k) x) 2 := by
        apply memℓp_gen
        simpa [Real.norm_eq_abs, sq_abs, mul_pow] using hs
      refine ⟨b.repr.symm ⟨_, hm⟩, fun k ↦ ?_⟩
      change inner ℝ (b k) (b.repr.symm _) = _
      rw [← b.repr_apply_apply, b.repr.apply_symm_apply]
      rfl
  · intro x
    have hg := (spectralOperator b r).mem_graph x
    rw [spectral_graph] at hg
    exact (b.hasSum_repr _).congr_fun fun k ↦ by rw [b.repr_apply_apply, hg k]

private theorem coordinate_symmetry {x y h w : E}
    (hxy : (x, y) ∈ spectralGraph b r) (hhw : (h, w) ∈ spectralGraph b r) :
    inner ℝ y h = inner ℝ x w := by
  rw [← b.tsum_inner_mul_inner y h, ← b.tsum_inner_mul_inner x w]
  apply tsum_congr
  intro k
  rw [real_inner_comm (b k) y, real_inner_comm (b k) x, hxy k, hhw k]
  ring

private theorem relation_adjoint {M : Submodule ℝ (E × E)} (hM : M ≤ spectralGraph b r)
    (hmodes : ∀ k, (b k, r k • b k) ∈ M) : M.adjoint = spectralGraph b r := by
  ext z
  rw [Submodule.mem_adjoint_iff]
  constructor
  · intro hz k
    have he := sub_eq_zero.mp (hz _ _ (hmodes k))
    simpa only [real_inner_smul_left] using he.symm
  · intro hz x y hxy
    exact sub_eq_zero.mpr (coordinate_symmetry b r (hM hxy) hz)

private theorem dense_of_modes {T : E →ₗ.[ℝ] E} (hmodes : ∀ k, (b k, r k • b k) ∈ T.graph) :
    Dense (T.domain : Set E) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply top_unique
  rw [← b.dense_span]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  exact LinearPMap.mem_domain_of_mem_graph (hmodes k)

variable [CompleteSpace E]

private theorem adjoint_of_modes {T : E →ₗ.[ℝ] E} (hT : T.graph ≤ spectralGraph b r)
    (hmodes : ∀ k, (b k, r k • b k) ∈ T.graph) : T.adjoint = spectralOperator b r := by
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (dense_of_modes b r hmodes), spectral_graph]
  exact relation_adjoint b r hT hmodes

/-- **Self-adjoint spectral realization.** For any real eigenvalues, even if unbounded,
$S^*=S$ as partially defined operators, including equality of their domains. In particular
$S$ has closed graph. This assertion requires a complete eigenbasis, not just a Green identity.

Source: [Franzius, Sprekeler and Wiskott (Methods, Theorems 1–5)][franzius2007slowness]
(not read; unverified); Hilbert-space adjoint and closedness derived here. -/
theorem spectral_selfAdjoint : IsSelfAdjoint (spectralOperator b r) ∧
    (spectralOperator b r).IsClosed := by
  have hsa : IsSelfAdjoint (spectralOperator b r) := adjoint_of_modes b r
    (spectral_graph b r).le (fun k ↦ spectral_graph b r ▸ eigen_pair b r k)
  exact ⟨hsa, hsa.isClosed⟩

/-- **Adjoint pairs.** The equality $\langle Sg,h\rangle=\langle g,w\rangle$ holds for every
$g\in\operatorname{dom}S$ if and only if $h\in\operatorname{dom}S$ and $w=Sh$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Theorems 1–5)][franzius2007slowness]
(not read; unverified); full-domain characterization derived here. -/
theorem spectral_adjoint_iff {b : HilbertBasis ℕ ℝ E} {r : ℕ → ℝ} {h w : E} :
    (∀ g : (spectralOperator b r).domain, inner ℝ (spectralOperator b r g) h = inner ℝ (g : E) w) ↔
      ∃ hh : h ∈ (spectralOperator b r).domain, w = spectralOperator b r ⟨h, hh⟩ := by
  have hsa := (spectral_selfAdjoint b r).1
  constructor
  · intro hp
    have hg : (h, w) ∈ (spectralOperator b r).graph.adjoint := by
      apply (Submodule.mem_adjoint_iff _ _).mpr
      intro x y hxy
      obtain ⟨g, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).mp hxy
      exact sub_eq_zero.mpr (hp g)
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hsa.dense_domain,
      LinearPMap.isSelfAdjoint_def.mp hsa] at hg
    exact ⟨LinearPMap.mem_domain_of_mem_graph hg, (LinearPMap.image_iff _).mpr hg⟩
  · rintro ⟨hh, rfl⟩ g
    have hg := (spectralOperator b r).mem_graph g
    have hh' := (spectralOperator b r).mem_graph ⟨h, hh⟩
    rw [spectral_graph] at hg hh'
    exact coordinate_symmetry b r hg hh'

omit [CompleteSpace E] in
private theorem closure_contains_modes {T : E →ₗ.[ℝ] E}
    (hmodes : ∀ k, (b k, r k • b k) ∈ T.graph) :
    spectralGraph b r ≤ T.graph.topologicalClosure := by
  rintro ⟨x, y⟩ hxy
  apply mem_closure_of_tendsto ((b.hasSum_repr x).prodMk (b.hasSum_repr y))
  apply Eventually.of_forall
  intro s
  apply T.graph.sum_mem
  intro k _
  have hcoef : b.repr y k = r k * b.repr x k := by
    simpa only [b.repr_apply_apply] using hxy k
  rw [hcoef, mul_comm, ← smul_smul]
  exact T.graph.smul_mem (b.repr x k) (hmodes k)

private theorem core_of_modes {T : E →ₗ.[ℝ] E} (hT : T.graph ≤ spectralGraph b r)
    (hmodes : ∀ k, (b k, r k • b k) ∈ T.graph) :
    T.closure = spectralOperator b r ∧ T.adjoint = spectralOperator b r ∧
      ∀ U : E →ₗ.[ℝ] E, T ≤ U → IsSelfAdjoint U → U = spectralOperator b r := by
  have hle : T ≤ spectralOperator b r := LinearPMap.le_of_le_graph ((spectral_graph b r) ▸ hT)
  have hclosed := (spectral_selfAdjoint b r).2
  have hc := hclosed.isClosable.leIsClosable hle
  have lower := closure_contains_modes b r hmodes
  refine ⟨LinearPMap.eq_of_eq_graph ?_, adjoint_of_modes b r hT hmodes, ?_⟩
  · rw [← hc.graph_closure_eq_closure_graph]
    exact le_antisymm (T.graph.topologicalClosure_minimal (LinearPMap.le_graph_of_le hle) hclosed)
      ((spectral_graph b r) ▸ lower)
  · intro U hU hu
    have hin := LinearPMap.le_graph_of_le hU
    apply LinearPMap.eq_of_eq_graph
    rw [spectral_graph]
    apply le_antisymm _ (lower.trans (T.graph.topologicalClosure_minimal hin hu.isClosed))
    rw [← relation_adjoint b r hT hmodes]
    have hua : U.graph = U.graph.adjoint := by
      rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hu.dense_domain,
        LinearPMap.isSelfAdjoint_def.mp hu]
    intro z hz
    have hadj := (Submodule.mem_adjoint_iff U.graph z).mp (hua ▸ hz)
    exact (Submodule.mem_adjoint_iff _ _).mpr fun x y hxy ↦ hadj x y (hin hxy)

omit [CompleteSpace E] in
/-- **Nonnegative spectral extension.** If $\lambda_k\ge0$, then every $x$ in the maximal domain
satisfies $\langle x,Sx\rangle=\sum_k\lambda_k\langle e_k,x\rangle^2\ge0$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Theorems 1–5)][franzius2007slowness]
(not read; unverified); positivity on the maximal domain derived here. -/
theorem spectral_nonneg (hr : ∀ k, 0 ≤ r k) (x : (spectralOperator b r).domain) :
    HasSum (fun k ↦ r k * inner ℝ (b k) (x : E) ^ 2) (inner ℝ (x : E) (spectralOperator b r x)) ∧
      0 ≤ inner ℝ (x : E) (spectralOperator b r x) := by
  have hg := (spectralOperator b r).mem_graph x
  rw [spectral_graph] at hg
  have hs : HasSum (fun k ↦ r k * inner ℝ (b k) (x : E) ^ 2) _ :=
    (b.hasSum_inner_mul_inner (x : E) (spectralOperator b r x)).congr_fun fun k ↦ by
      rw [hg k, real_inner_comm (b k) (x : E)]
      ring
  exact ⟨hs, hs.nonneg fun k ↦ mul_nonneg (hr k) (sq_nonneg _)⟩

end SpectralOperator

section Core

open scoped LinearPMap

local notation "Ltwo" ν:arg p:arg => Lp ℝ 2 (weighted ν p)

/-- **Differential core on weighted square-integrable functions.** Take the linear span of the
pairs $([g],[Dg])$ for admissible $g$ with $g,Dg\in L^2(p\,ds)$ and turn that graph into a
partially defined linear operator. For a linear smooth domain the span adds no graph pairs.
The extension theorem below proves that the graph is single-valued under its spectral hypotheses.

Source: [Franzius, Sprekeler and Wiskott (Methods, Theorems 1–5)][franzius2007slowness]
(not read; unverified); operator on equivalence classes derived here. -/
noncomputable def differentialCore (A : Set (X → ℝ)) (ν : Measure X) (u : ι → X)
    (p : X → ℝ≥0) (K : X → Matrix ι ι ℝ) : Ltwo ν p →ₗ.[ℝ] Ltwo ν p :=
  (Submodule.span ℝ {z : Ltwo ν p × Ltwo ν p | ∃ g ∈ A,
    ⇑z.1 =ᵐ[weighted ν p] g ∧ ⇑z.2 =ᵐ[weighted ν p] operator u p K g}).toLinearPMap

variable (b : HilbertBasis ℕ ℝ (Ltwo ν p)) {e : ℕ → X → ℝ} {rate : ℕ → ℝ}
    (hG : GreenOn A ν u p K) (hK : ∀ᵐ x ∂ν, (K x).PosSemidef)
    (hr : ∀ k, ⇑(b k) =ᵐ[weighted ν p] e k) (hA : ∀ k, e k ∈ A)
    (hD : ∀ k, operator u p K (e k) =ᵐ[weighted ν p] fun x ↦ rate k * e k x)

include hG hK hr hA hD

private theorem core_spectral_pair {v w : Ltwo ν p} (hg : g ∈ A) (hv : ⇑v =ᵐ[weighted ν p] g)
    (hw : ⇑w =ᵐ[weighted ν p] operator u p K g) : (v, w) ∈ spectralGraph b rate :=
  fun k ↦ (core_coefficient b hG hK hr hA hD hg hv hw k).trans
    (congrArg (rate k * ·) (real_inner_comm (b k) v))

omit hG hK hA in
private theorem eigen_image_rep (k : ℕ) :
    ⇑(rate k • b k) =ᵐ[weighted ν p] operator u p K (e k) := by
  filter_upwards [Lp.coeFn_smul (rate k) (b k), hr k, hD k] with x hs hv he
  simpa [Pi.smul_apply, hv, he] using hs

/-- **Adjoint tested on smooth representatives.** Testing $\langle Dg,h\rangle=\langle g,w\rangle$
on the actual admissible functions with $g,Dg\in L^2$, without taking a closure or testing
arbitrary spectral series, characterizes exactly $h\in\operatorname{dom}S$ and $Sh=w$.

Source: [Franzius, Sprekeler and Wiskott (Methods, Theorems 1–5)][franzius2007slowness]
(not read; unverified); adjoint on the differential domain derived here. -/
theorem differential_adjoint_iff {h w : Ltwo ν p} :
    (∀ g ∈ A, ∀ v y : Ltwo ν p, ⇑v =ᵐ[weighted ν p] g → ⇑y =ᵐ[weighted ν p] operator u p K g →
      inner ℝ y h = inner ℝ v w) ↔ ∃ hh : h ∈ (spectralOperator b rate).domain,
        w = spectralOperator b rate ⟨h, hh⟩ := by
  constructor
  · intro hp
    have hg : (h, w) ∈ (spectralOperator b rate).graph := by
      rw [spectral_graph]
      intro k
      have he := hp (e k) (hA k) (b k) (rate k • b k) (hr k) (eigen_image_rep b hr hD k)
      simpa only [real_inner_smul_left] using he.symm
    exact ⟨LinearPMap.mem_domain_of_mem_graph hg, (LinearPMap.image_iff _).mpr hg⟩
  · rintro ⟨hh, rfl⟩ g hg v y hv hy
    have hw := (spectralOperator b rate).mem_graph ⟨h, hh⟩
    rw [spectral_graph] at hw
    exact coordinate_symmetry b rate (core_spectral_pair b hG hK hr hA hD hg hv hy) hw

/-- **Essential self-adjointness of the slowness operator.** Suppose the Green identity holds on
an admissible class with $K\succeq0$, and the class contains representatives of a complete
orthonormal eigenbasis. Write $T$ for the differential core and $S$ for the maximal spectral
operator. Every admissible pair $g,Dg\in L^2$ has $[g]\in\operatorname{dom}S$ and $S[g]=[Dg]$.
Furthermore $\overline T=T^*=S$: finite eigenfunction sums approximate every spectral-domain
vector together with its image. The only self-adjoint extension of $T$ is $S$. For general
domains the Green identity is a hypothesis; on rectangular boxes it follows from the pointwise
zero-flux face conditions and the divergence theorem.

Source: [Franzius, Sprekeler and Wiskott (Methods, Theorems 1–5)][franzius2007slowness]
(not read; unverified); essential self-adjointness and uniqueness derived here. -/
theorem differential_essentiallySelfAdjoint :
    (∀ g ∈ A, ∀ (hg : MemLp g 2 (weighted ν p)) (hd : MemLp (operator u p K g) 2 (weighted ν p)),
      ∃ hx : hg.toLp g ∈ (spectralOperator b rate).domain,
        spectralOperator b rate ⟨hg.toLp g, hx⟩ = hd.toLp (operator u p K g)) ∧
    (differentialCore A ν u p K).closure = spectralOperator b rate ∧
    (differentialCore A ν u p K).adjoint = spectralOperator b rate ∧
    ∀ U : Ltwo ν p →ₗ.[ℝ] Ltwo ν p, differentialCore A ν u p K ≤ U → IsSelfAdjoint U →
      U = spectralOperator b rate := by
  set pairs := {z : Ltwo ν p × Ltwo ν p | ∃ g ∈ A,
    ⇑z.1 =ᵐ[weighted ν p] g ∧ ⇑z.2 =ᵐ[weighted ν p] operator u p K g}
  have hspan : Submodule.span ℝ pairs ≤ spectralGraph b rate := by
    apply Submodule.span_le.mpr
    rintro ⟨v, w⟩ ⟨g, hg, hv, hw⟩
    exact core_spectral_pair b hG hK hr hA hD hg hv hw
  have hgraph : (differentialCore A ν u p K).graph = Submodule.span ℝ pairs :=
    graph_of_subspace b rate hspan
  constructor
  · intro g hg hg₂ hd₂
    have hpair : (hg₂.toLp g, hd₂.toLp _) ∈ pairs :=
      ⟨g, hg, hg₂.coeFn_toLp, hd₂.coeFn_toLp⟩
    have hs : (hg₂.toLp g, hd₂.toLp _) ∈ (spectralOperator b rate).graph :=
      spectral_graph b rate ▸ hspan (Submodule.subset_span hpair)
    exact ⟨LinearPMap.mem_domain_of_mem_graph hs, ((LinearPMap.image_iff _).mpr hs).symm⟩
  · apply core_of_modes b rate (hgraph ▸ hspan)
    intro k
    rw [hgraph]
    apply Submodule.subset_span
    exact ⟨e k, hA k, hr k, eigen_image_rep b hr hD k⟩

end Core

end Domains.Biology.Neuroscience.SlowFeature
