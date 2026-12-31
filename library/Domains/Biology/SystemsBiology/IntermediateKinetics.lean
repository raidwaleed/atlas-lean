/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.ComplexDetailedBalance
public import MathlibExt.LinearAlgebra.Matrix.KronReduction
public import MathlibExt.LinearAlgebra.Matrix.PowApplyPos
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# **Elimination of intermediate species at steady state**

Rate matrices are indexed by destination, then source; a missing reaction has rate zero.
Write $K,B,D,H$ for core-to-core, core-to-intermediate, intermediate-to-core and internal
intermediate rates. With $d_j=\sum_i H_{ij}+\sum_y D_{yj}$ and $M=\mathrm{diag}(d)-H$,
the intermediate equation is $\dot u=Bc^y-Mu$. A route from each intermediate to the core
makes $M$ invertible, so $u=M^{-1}Bc^y$ and the effective core rates are $K+DM^{-1}B$.
No time-scale assumption is used.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–4)][feliu2013simplifying] (not read; unverified).
Here every intermediate must have a core exit.
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology.IntermediateKinetics

open Finset Matrix Relation
open Domains.Biology.Dynamics.ComplexDetailedBalance (monomial)

variable {C I S : Type*}

/-- **Internal route.** A route $j\leadsto i$ uses zero or more intermediate edges
$h_{ba}>0$ from $a$ to $b$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 2)][feliu2013simplifying] (not read; unverified). -/
def Route (H : Matrix I I ℝ) (j i : I) : Prop :=
  ReflTransGen (fun a b => 0 < H b a) j i

/-- **Input complex.** A core complex $y$ feeds $i$ if some $B_{jy}>0$ is followed by
an internal route $j\leadsto i$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 2)][feliu2013simplifying] (not read; unverified). -/
def Feeds (B : Matrix I C ℝ) (H : Matrix I I ℝ) (y : C) (i : I) : Prop :=
  ∃ j, 0 < B j y ∧ Route H j i

/-- **Exit hypothesis.** Every intermediate $i$ has an internal route $i\leadsto j$
ending at a reaction to the core, $D_{yj}>0$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Sections 2–3)][feliu2013simplifying] (not read; unverified).
The exit hypothesis is explicit here. -/
def Exits (D : Matrix C I ℝ) (H : Matrix I I ℝ) : Prop :=
  ∀ i, ∃ j, Route H i j ∧ ∃ y, 0 < D y j

/-- **Loss matrix.** The negative of the intermediate compartment matrix is
$M=\operatorname{diag}(\sum_i H_{ij}+\sum_y D_{yj})-H$. Diagonal self-reactions cancel.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 3)][feliu2013simplifying] (not read; unverified). -/
noncomputable def loss [Fintype I] [Fintype C] [DecidableEq I]
    (D : Matrix C I ℝ) (H : Matrix I I ℝ) : Matrix I I ℝ :=
  diagonal (fun j => (∑ i, H i j) + ∑ y, D y j) - H

/-- **Intermediate coefficients.** The matrix of coefficients of the input complex monomials
is $\mu=M^{-1}B$ where $M=-A$ is the loss matrix.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 2)][feliu2013simplifying] (not read; unverified). -/
noncomputable def mu [Fintype I] [Fintype C] [DecidableEq I]
    (B : Matrix I C ℝ) (D : Matrix C I ℝ) (H : Matrix I I ℝ) : Matrix I C ℝ :=
  (loss D H)⁻¹ * B

/-- **Effective rates.** With direct rate matrix $K$ the rates after elimination are
$\tau_{zy}=K_{zy}+\sum_j D_{zj}\mu_{jy}$. Diagonal entries cause no net change.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 3)][feliu2013simplifying] (not read; unverified). -/
noncomputable def effective [Fintype I] [Fintype C] [DecidableEq I]
    (K : Matrix C C ℝ) (B : Matrix I C ℝ) (D : Matrix C I ℝ) (H : Matrix I I ℝ) : Matrix C C ℝ :=
  K + D * mu B D H

variable [Fintype C] [Fintype I] [DecidableEq I]

private theorem loss_col (D : Matrix C I ℝ) (H : Matrix I I ℝ) (j : I) :
    ∑ i, loss D H i j = ∑ y, D y j := by
  simp [loss, diagonal_apply, Finset.sum_sub_distrib]

/-- **Invertible compartment matrix with nonnegative inverse loss.** For nonnegative rates
and a route from every intermediate to the core, $M=-A$ is invertible and
$M^{-1}_{ij}\ge 0$ for all $i,j$, including the case of no intermediates.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 2)][feliu2013simplifying] (not read; unverified). -/
theorem loss_inverse {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j) (he : Exits D H) :
    IsUnit (loss D H) ∧ ∀ i j, 0 ≤ (loss D H)⁻¹ i j := by
  have hz : (loss D H).IsZMatrix := fun i j hij => by simp [loss, hij, hh]
  have hm : (loss D H).IsNonsingularMMatrix := by
    apply hz.isNonsingularMMatrix_of_reach
    · intro j
      rw [loss_col]
      exact sum_nonneg fun y _ => hd y j
    · intro i
      obtain ⟨j, hp, y, hy⟩ := he i
      refine ⟨j, ?_, ?_⟩
      · clear hy
        induction hp with
        | refl => exact .refl
        | @tail a b _ hab ih =>
          by_cases h : b = a
          · subst b
            exact ih
          · exact ih.tail (by simpa [loss, h] using hab)
      · rw [loss_col]
        exact sum_pos' (fun y _ => hd y j) ⟨y, mem_univ _, hy⟩
  exact ⟨hm.isUnit, hm.inv_nonneg⟩

private theorem loss_mul_mu {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hu : IsUnit (loss D H)) : loss D H * mu B D H = B := by
  rw [mu, ← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), Matrix.one_mul]

/-- **Cofactor formula for the elimination coefficients.** Each entry is the rational
function $\mu_{iy}=(\operatorname{adj}(M)B)_{iy}/\det M$ of the rates alone. The
numerator and denominator are polynomials and the exit hypothesis excludes a zero denominator.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 2)][feliu2013simplifying] (not read; unverified).
The displayed formula follows from Cramer's rule. -/
theorem mu_cofactor {D : Matrix C I ℝ} {H : Matrix I I ℝ} (B : Matrix I C ℝ)
    (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j) (he : Exits D H) :
    (loss D H).det ≠ 0 ∧ ∀ i y,
      mu B D H i y = ((loss D H).adjugate * B) i y / (loss D H).det := by
  refine ⟨isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (loss_inverse hd hh he).1), ?_⟩
  intro i y
  rw [mu, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    div_eq_inv_mul]

/-- **Nonnegative elimination coefficients.** Under the exit hypothesis, nonnegative rates
imply $\mu_{iy}=\sum_j(M^{-1})_{ij} B_{jy}\ge0$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 2)][feliu2013simplifying] (not read; unverified). -/
theorem mu_nonneg {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hb : ∀ i y, 0 ≤ B i y) (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j)
    (he : Exits D H) (i : I) (y : C) : 0 ≤ mu B D H i y :=
  sum_nonneg fun j _ => mul_nonneg ((loss_inverse hd hh he).2 i j) (hb j y)

private theorem loss_mulVec_at (D : Matrix C I ℝ) (H : Matrix I I ℝ) (v : I → ℝ) (i : I) :
    (loss D H *ᵥ v) i = ((∑ j, H j i) + ∑ y, D y i) * v i - (H *ᵥ v) i := by
  simp [loss, Matrix.sub_mulVec, Matrix.mulVec_diagonal]

private theorem mu_balance {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hu : IsUnit (loss D H)) (i : I) (y : C) :
    ((∑ j, H j i) + ∑ z, D z i) * mu B D H i y =
      (H *ᵥ (fun j => mu B D H j y)) i + B i y := by
  have hv : (loss D H *ᵥ (fun j => mu B D H j y)) i = B i y :=
    congrArg (fun K : Matrix I C ℝ => K i y) (loss_mul_mu hu)
  rw [loss_mulVec_at] at hv
  linarith only [hv]

/-- **Unique stationary intermediate concentrations.** For every vector of core monomials
$m_y=c^y$, the intermediate equations $Bm-Mu=0$ hold exactly when $u=\mu m$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 2)][feliu2013simplifying] (not read; unverified). -/
theorem intermediate_steady_iff {D : Matrix C I ℝ} {H : Matrix I I ℝ} {B : Matrix I C ℝ}
    (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j) (he : Exits D H) {m : C → ℝ} {u : I → ℝ} :
    B *ᵥ m - loss D H *ᵥ u = 0 ↔ u = mu B D H *ᵥ m := by
  have hu := (loss_inverse hd hh he).1
  have hbalance : loss D H *ᵥ (mu B D H *ᵥ m) = B *ᵥ m := by
    rw [Matrix.mulVec_mulVec, loss_mul_mu hu]
  rw [sub_eq_zero, ← hbalance]
  exact ⟨fun h => (Matrix.mulVec_injective_iff_isUnit.mpr hu h).symm, fun h => congrArg _ h.symm⟩

private theorem mu_of_feeds {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hb : ∀ i y, 0 ≤ B i y) (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j)
    (he : Exits D H) {i : I} {y : C} (hf : Feeds B H y i) : 0 < mu B D H i y := by
  have hv := mu_nonneg hb hd hh he
  have hu := (loss_inverse hd hh he).1
  have step (j : I) (h : 0 < (H *ᵥ (fun k => mu B D H k y)) j + B j y) :
      0 < mu B D H j y := by
    apply (hv j y).lt_of_ne
    intro heq
    rw [← mu_balance hu, ← heq, mul_zero] at h
    exact lt_irrefl _ h
  obtain ⟨j, hj, hp⟩ := hf
  induction hp with
  | refl =>
    apply step
    exact add_pos_of_nonneg_of_pos (sum_nonneg fun k _ => mul_nonneg (hh _ _) (hv k y)) hj
  | @tail a b _ hab ih =>
    apply step
    apply add_pos_of_pos_of_nonneg _ (hb b y)
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hh b k) (hv k y))
      ⟨a, mem_univ _, mul_pos hab ih⟩

private noncomputable def cutColumn (B : Matrix I C ℝ) (D : Matrix C I ℝ) (H : Matrix I I ℝ)
    (y : C) (i : I) : ℝ := by
  classical
  exact if Feeds B H y i then 0 else mu B D H i y

private theorem cut_loss_nonpos {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hb : ∀ i y, 0 ≤ B i y) (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j)
    (he : Exits D H) (y : C) (i : I) : (loss D H *ᵥ cutColumn B D H y) i ≤ 0 := by
  classical
  rw [loss_mulVec_at]
  by_cases hi : Feeds B H y i
  · have hnn (j : I) : 0 ≤ cutColumn B D H y j := by
      unfold cutColumn
      split_ifs <;> first | exact le_rfl | exact mu_nonneg hb hd hh he j y
    simp only [cutColumn, ite_eq_left hi, mul_zero, zero_sub, neg_nonpos]
    exact sum_nonneg fun j _ => mul_nonneg (hh i j) (hnn j)
  · have hin : B i y = 0 := le_antisymm (le_of_not_gt fun h => hi ⟨i, h, .refl⟩) (hb i y)
    have hinflow : (H *ᵥ cutColumn B D H y) i = (H *ᵥ (fun j => mu B D H j y)) i := by
      apply sum_congr rfl
      intro j _
      by_cases hj : Feeds B H y j
      · obtain ⟨k, hk, hp⟩ := hj
        have hzero : H i j = 0 := le_antisymm (le_of_not_gt fun h => hi ⟨k, hk, hp.tail h⟩) (hh i j)
        simp [hzero]
      · simp [cutColumn, hj]
    rw [hinflow]
    simp only [cutColumn, ite_eq_right hi]
    rw [mu_balance (loss_inverse hd hh he).1, hin, add_zero, sub_self]

/-- **Exact coefficient support.** For nonnegative rates and a core exit from every
intermediate, $\mu_{iy}>0$ holds precisely when $y$ feeds $i$ along intermediate edges.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 2)][feliu2013simplifying] (not read; unverified). -/
theorem mu_pos_iff {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hb : ∀ i y, 0 ≤ B i y) (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j)
    (he : Exits D H) {i : I} {y : C} : 0 < mu B D H i y ↔ Feeds B H y i := by
  classical
  refine ⟨?_, mu_of_feeds hb hd hh he⟩
  intro hpos
  by_contra hn
  obtain ⟨hu, hv⟩ := loss_inverse hd hh he
  have hcut : ((loss D H)⁻¹ *ᵥ (loss D H *ᵥ cutColumn B D H y)) i ≤ 0 :=
    sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hv _ _) (cut_loss_nonpos hb hd hh he y j)
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu), one_mulVec] at hcut
  exact hpos.not_ge (by simpa [cutColumn, hn] using hcut)

omit [Fintype C] in
/-- **Power criterion for input paths.** A complex $y$ feeds $i$ exactly when a direct input
at some $j$ is followed by a positive entry $(H^n)_{ij}$ for some $n\ge0$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 2)][feliu2013simplifying] (not read; unverified).
The power criterion is derived here. -/
theorem feeds_iff_power {H : Matrix I I ℝ} (hh : ∀ i j, 0 ≤ H i j) {B : Matrix I C ℝ}
    {i : I} {y : C} : Feeds B H y i ↔ ∃ j, 0 < B j y ∧ ∃ n : ℕ, 0 < (H ^ n) i j := by
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  have h := Matrix.exists_pow_apply_pos_iff_reflTransGen (M := Hᵀ) (fun a b => hh b a) j i
  simpa [Route, ← Matrix.transpose_pow] using h.symm

/-- **Composition-weighted flux.** For complex counts $Y_{ys}$, a complex flux vector $v$
changes species $s$ at rate $\sum_y Y_{ys}v_y$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 2)][feliu2013simplifying] (not read; unverified). -/
noncomputable def speciesFlux (Y : C → S → ℕ) (v : C → ℝ) (s : S) : ℝ :=
  ∑ y, (Y y s : ℝ) * v y

/-- **Core complex flux.** At monomial vector $m$, the net flux into $y$ under rates $K$ is
$\sum_z K_{yz}m_z-(\sum_z K_{zy})m_y$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 2)][feliu2013simplifying] (not read; unverified). -/
noncomputable def drift (K : Matrix C C ℝ) (m : C → ℝ) (y : C) : ℝ :=
  (K *ᵥ m) y - (∑ z, K z y) * m y

/-- **Core-species equation before elimination.** In the extension, the flux into core complex
$y$ receives the additional term $(Du)_y-(\sum_i B_{iy})m_y$, with $m_y=c^y$.
The species velocity is the sum of these net fluxes weighted by the complex compositions.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 2)][feliu2013simplifying] (not read; unverified). -/
noncomputable def extensionCoreField [Fintype S] (Y : C → S → ℕ) (K : Matrix C C ℝ)
    (B : Matrix I C ℝ) (D : Matrix C I ℝ) (c : S → ℝ) (u : I → ℝ) : S → ℝ :=
  speciesFlux Y fun y => drift K (monomial c ∘ Y) y + (D *ᵥ u) y - (∑ i, B i y) * monomial c (Y y)

private theorem sum_exit_mu {B : Matrix I C ℝ} {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hu : IsUnit (loss D H)) (y : C) : ∑ z, (D * mu B D H) z y = ∑ i, B i y := by
  calc ∑ z, (D * mu B D H) z y = ∑ j, (∑ z, D z j) * mu B D H j y := by
         simp only [Matrix.mul_apply, Finset.sum_mul]
         exact Finset.sum_comm
       _ = ∑ i, (loss D H * mu B D H) i y := by
         simp only [← loss_col D H, Matrix.mul_apply, Finset.sum_mul]
         exact Finset.sum_comm
       _ = _ := by rw [loss_mul_mu hu]

/-- **Exact reduced mass-action field.** Substituting $u=\mu m(c)$ into the extension
core-species equations gives exactly the core vector field at effective rates $K+D\mu$.
This identity holds at every core concentration, not merely at a core steady state.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 3)][feliu2013simplifying] (not read; unverified). -/
theorem reduced_field [Fintype S] (Y : C → S → ℕ) (K : Matrix C C ℝ) (B : Matrix I C ℝ)
    {D : Matrix C I ℝ} {H : Matrix I I ℝ} (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j)
    (he : Exits D H) (c : S → ℝ) :
    extensionCoreField Y K B D c (mu B D H *ᵥ (monomial c ∘ Y)) =
      speciesFlux Y (drift (effective K B D H) (monomial c ∘ Y)) := by
  unfold extensionCoreField
  congr 1
  funext y
  simp only [Function.comp_apply, drift, effective, Matrix.add_mulVec, Pi.add_apply,
    Matrix.add_apply, Finset.sum_add_distrib, add_mul, sum_exit_mu (loss_inverse hd hh he).1,
    Matrix.mulVec_mulVec]
  ring

/-- **Steady-state correspondence.** An extension state $(c,u)$ is stationary exactly when $c$
is stationary for the effective mass-action field and $u=\mu m(c)$. Thus projection to $c$
and the graph map $c\mapsto(c,\mu m(c))$ are inverses on the two steady-state sets.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 3)][feliu2013simplifying] (not read; unverified). -/
theorem steady_iff [Fintype S] {Y : C → S → ℕ} {K : Matrix C C ℝ} {B : Matrix I C ℝ}
    {D : Matrix C I ℝ} {H : Matrix I I ℝ} (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j)
    (he : Exits D H) {c : S → ℝ} {u : I → ℝ} :
    (extensionCoreField Y K B D c u = 0 ∧ B *ᵥ (monomial c ∘ Y) - loss D H *ᵥ u = 0) ↔
      speciesFlux Y (drift (effective K B D H) (monomial c ∘ Y)) = 0 ∧
        u = mu B D H *ᵥ (monomial c ∘ Y) := by
  rw [intermediate_steady_iff (B := B) hd hh he]
  constructor
  · rintro ⟨hc, rfl⟩
    exact ⟨(reduced_field Y K B hd hh he c) ▸ hc, rfl⟩
  · rintro ⟨hc, rfl⟩
    exact ⟨(reduced_field Y K B hd hh he c).symm ▸ hc, rfl⟩

private theorem loss_rescale (D : Matrix C I ℝ) (H : Matrix I I ℝ) (r : ℝ) :
    loss (r • D) (r • H) = r • loss D H := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [loss, ← Finset.mul_sum, mul_add, mul_sub]
  · simp [loss, hij]

/-- **Uniform scaling of outgoing intermediate reactions.** For $r>0$, multiply every rate
with intermediate source by $r$. Then $M_r=rM$, $\mu_r=r^{-1}\mu$, and $\tau_r=\tau$.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 5)][feliu2013simplifying] (not read; unverified). -/
theorem rescale (K : Matrix C C ℝ) (B : Matrix I C ℝ) {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j) (he : Exits D H) {r : ℝ} (hr : 0 < r) :
    loss (r • D) (r • H) = r • loss D H ∧ mu B (r • D) (r • H) = r⁻¹ • mu B D H ∧
      effective K B (r • D) (r • H) = effective K B D H := by
  have hdet := (isUnit_iff_isUnit_det _).mp (loss_inverse hd hh he).1
  have hinv : (r • loss D H)⁻¹ = r⁻¹ • (loss D H)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    simp [smul_smul, hr.ne', nonsing_inv_mul _ hdet]
  have hmu : mu B (r • D) (r • H) = r⁻¹ • mu B D H := by
    simp only [mu, loss_rescale, hinv, Matrix.smul_mul]
  refine ⟨loss_rescale D H r, hmu, ?_⟩
  simp [effective, hmu, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr.ne']

/-- **Vanishing intermediate coefficients.** As the intermediate outflow multiplier tends to
infinity, $\mu_r\to0$ entrywise while the effective core rates remain fixed.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Section 5)][feliu2013simplifying] (not read; unverified). -/
theorem tendsto_mu_rescale (B : Matrix I C ℝ) {D : Matrix C I ℝ} {H : Matrix I I ℝ}
    (hd : ∀ y i, 0 ≤ D y i) (hh : ∀ i j, 0 ≤ H i j) (he : Exits D H) :
    Filter.Tendsto (fun r : ℝ => mu B (r • D) (r • H)) Filter.atTop (nhds 0) := by
  have hlim : Filter.Tendsto (fun r : ℝ => r⁻¹ • mu B D H) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun r : ℝ => r⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
    simpa using hinv.smul (tendsto_const_nhds (x := mu B D H))
  apply hlim.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  exact (rescale 0 B hd hh he hr).2.1.symm

/-- **Evaluation at extension rates.** Substitute the input, output and internal rate
entries into their respective indeterminates by $X^B_{iy}\mapsto B_{iy}$,
$X^D_{yi}\mapsto D_{yi}$ and $X^H_{ij}\mapsto H_{ij}$.

Source: derived here for [E. Feliu and C. Wiuf, *Simplifying biochemical models with
intermediate species* (Theorem 2)][feliu2013simplifying] (not read; unverified). -/
noncomputable def rateEval (B : Matrix I C ℝ) (D : Matrix C I ℝ) (H : Matrix I I ℝ) :
    MvPolynomial ((I × C) ⊕ (C × I) ⊕ (I × I)) ℤ →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ)
    (Sum.elim (Function.uncurry B) (Sum.elim (Function.uncurry D) (Function.uncurry H)))

private noncomputable def symbolicLoss (C I : Type*) [Fintype C] [Fintype I] [DecidableEq I] :
    Matrix I I (MvPolynomial ((I × C) ⊕ (C × I) ⊕ (I × I)) ℤ) :=
  diagonal (fun j => (∑ i : I, MvPolynomial.X (.inr (.inr (i, j)))) +
    ∑ y : C, MvPolynomial.X (.inr (.inl (y, j)))) - Matrix.of fun i j =>
      MvPolynomial.X (.inr (.inr (i, j)))

/-- **Rational dependence on rates.** For each $i,y$ there exist two fixed integer
polynomials $P,Q$ in the extension rates alone such that $Q(B,D,H)\ne0$ and
$\mu_{iy}=P(B,D,H)/Q(B,D,H)$ at every nonnegative rate assignment satisfying the exit
hypothesis. In particular the polynomials are chosen before the rates or concentrations.

Source: [E. Feliu and C. Wiuf, *Simplifying biochemical models with intermediate species*
(Theorem 2)][feliu2013simplifying] (not read; unverified). -/
theorem mu_rational (i : I) (y : C) :
    ∃ P Q : MvPolynomial ((I × C) ⊕ (C × I) ⊕ (I × I)) ℤ,
      ∀ (B : Matrix I C ℝ) (D : Matrix C I ℝ) (H : Matrix I I ℝ), (∀ z j, 0 ≤ D z j) →
        (∀ j k, 0 ≤ H j k) → Exits D H → rateEval B D H Q ≠ 0 ∧
          mu B D H i y = rateEval B D H P / rateEval B D H Q := by
  refine ⟨∑ j, (symbolicLoss C I).adjugate i j * MvPolynomial.X (.inl (j, y)),
    (symbolicLoss C I).det, ?_⟩
  intro B D H hd hh he
  have hx (v : (I × C) ⊕ (C × I) ⊕ (I × I)) : rateEval B D H (MvPolynomial.X v) =
      Sum.elim (Function.uncurry B) (Sum.elim (Function.uncurry D) (Function.uncurry H)) v :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hM : (rateEval B D H).mapMatrix (symbolicLoss C I) = loss D H := by
    ext j k
    by_cases h : j = k <;>
      simp [RingHom.mapMatrix_apply, symbolicLoss, loss, h, hx, Function.uncurry]
  have hdet := (rateEval B D H).map_det (symbolicLoss C I)
  have hadj := (rateEval B D H).map_adjugate (symbolicLoss C I)
  rw [hM] at hdet hadj
  rw [hdet]
  obtain ⟨hn, heq⟩ := mu_cofactor B hd hh he
  refine ⟨hn, (heq i y).trans ?_⟩
  congr 1
  rw [Matrix.mul_apply, map_sum]
  apply sum_congr rfl
  intro j _
  have hij := congrArg (fun A : Matrix I I ℝ => A i j) hadj
  change rateEval B D H ((symbolicLoss C I).adjugate i j) = (loss D H).adjugate i j at hij
  rw [map_mul, hij, hx]
  rfl

-- These exported simplification equations share the defining formulas and sources above.
attribute [inherit_doc Route] Route.eq_1
attribute [inherit_doc loss] loss.eq_1
attribute [inherit_doc speciesFlux] speciesFlux.eq_1
attribute [inherit_doc drift] drift.eq_1
attribute [inherit_doc effective] effective.eq_1
attribute [inherit_doc mu] mu.eq_1

end Domains.Biology.SystemsBiology.IntermediateKinetics
