/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.Hessian
public import MathlibExt.Analysis.Convex.MirrorDescent
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic

/-!
# Regularizers, relative diameter and local norms

Online convex optimization plays decisions in a nonempty bounded closed convex set
$K \subseteq \mathbb{R}^d$, the coordinate space with the dot product $u \cdot v$ and the Euclidean
norm $\|v\|_2 = \sqrt{v \cdot v}$. A regularizer $R : \mathbb{R}^d \to \mathbb{R}$ is twice
differentiable at every point of $K$, with ambient derivatives taken pointwise, and its Hessian
$\nabla^2 R(z)$ satisfies $\alpha \|v\|_2^2 \le v \cdot \nabla^2 R(z) v \le \beta \|v\|_2^2$ for all
$z \in K$, $v \in \mathbb{R}^d$ and constants $0 < \alpha \le \beta$. For two points of $K$ the
Bregman divergence $B_R(x \Vert y) = R(x) - R(y) - \nabla R(y) \cdot (x - y)$ equals half the
Hessian quadratic form of $x - y$ at a point of the segment from $x$ to $y$. At such a point the
Hessian $H$ is positive definite, and it defines the local norm $\|v\| = \sqrt{v \cdot H v}$ and its
dual $\|g\|^* = \sqrt{g \cdot H^{-1} g}$. The diameter of $K$ relative to $R$ is the number
$D_R \ge 0$ with $D_R^2 = \max_{x, y \in K} (R(x) - R(y))$.

* `IsRegularizer`: twice differentiable at every point of $K$, with
  $\alpha \|v\|_2^2 \le v \cdot \nabla^2 R(z) v \le \beta \|v\|_2^2$ on $K$ and
  $0 < \alpha \le \beta$.
* `dotProduct_hessianMatrix_mulVec`: at a point of twice differentiability the Hessian quadratic
  form is the second Fréchet derivative.
* `IsTaylorPoint`, `exists_isTaylorPoint`, `isTaylorPoint_self_iff`: for $x, y$ in a convex $K$
  some point $z$ of the segment satisfies
  $2 B_R(x \Vert y) = (x - y) \cdot \nabla^2 R(z) (x - y)$; for $x = y$ the segment is $\{x\}$.
* `mul_dotProduct_le_two_mul_bregman`, `eq_of_add_le_two_mul_midpoint`:
  $2 B_R(x \Vert y) \ge \alpha \|x - y\|_2^2$ on $K$, and $R(a) + R(b) \le 2 R((a + b)/2)$
  forces $a = b$.
* `relativeDiameter`, `relativeDiameter_nonneg`, `sq_relativeDiameter_isGreatest`: the relative
  diameter $D_R \ge 0$, and $D_R^2$ is the largest value of $R(x) - R(y)$ on $K \times K$.
* `posDef_hessianMatrix`, `localNorm`, `dualLocalNorm`: the Hessian at a point of $K$ is positive
  definite, and the local norm and its dual.

**Reading.** A regularizer is strongly convex and smooth on $K$ in Hessian form, and the
Bregman divergence between two points of $K$ is measured exactly by a local norm.

## Implementation notes

Points are functions `Fin d → ℝ`, and Euclidean quantities appear only through dot products.
Twice differentiability at $z$ means differentiability at every point near $z$ together with
differentiability of the derivative at $z$; it is weaker than continuous second derivatives.
The Hessian is the coordinatewise matrix `MetaMathlibExt.hessianMatrix`, and the Bregman
divergence $B_R(x \Vert y)$ is `bregman R (fderiv ℝ R) y x` (base point first).

## References

* E. Hazan, *Introduction to Online Convex Optimization*, second edition, §2.1 and §5.1.
-/

@[expose] public section

open Filter Topology Matrix Set
open MathlibExt.Analysis.Convex.MirrorDescent
open MetaMathlibExt

namespace Cslib.MachineLearning.LocalNormRegularizer

variable {d : ℕ}

/-- **A regularizer on $K \subseteq \mathbb{R}^d$ with constants $\alpha, \beta$ is a function
$R : \mathbb{R}^d \to \mathbb{R}$ that is differentiable at every point near each point of $K$,
whose derivative is differentiable at each point of $K$, and whose Hessian satisfies
$\alpha \|v\|_2^2 \le v \cdot \nabla^2 R(z) v \le \beta \|v\|_2^2$ for all $z \in K$ and
$v \in \mathbb{R}^d$, with $0 < \alpha \le \beta$.** Here $\|v\|_2^2 = v \cdot v$ and
$\nabla^2 R(z)$ is the matrix of second partial derivatives at $z$; the first two conditions say
that $R$ is twice differentiable at every point of $K$, with derivatives taken in the ambient
space.

Source: in substance, E. Hazan, *Introduction to Online Convex Optimization*, second
edition, §2.1 and §5.1. -/
structure IsRegularizer (K : Set (Fin d → ℝ)) (R : (Fin d → ℝ) → ℝ) (α β : ℝ) : Prop where
  eventually_differentiableAt : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ R w
  differentiableAt_fderiv : ∀ z ∈ K, DifferentiableAt ℝ (fderiv ℝ R) z
  pos : 0 < α
  le : α ≤ β
  lower : ∀ z ∈ K, ∀ v, α * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix R z *ᵥ v)
  upper : ∀ z ∈ K, ∀ v, v ⬝ᵥ (hessianMatrix R z *ᵥ v) ≤ β * (v ⬝ᵥ v)

/-- **If $R : \mathbb{R}^d \to \mathbb{R}$ is differentiable at every point near $z$ and its
derivative is differentiable at $z$, then $v \cdot \nabla^2 R(z) v = D^2 R(z)(v)(v)$ for every
$v \in \mathbb{R}^d$.** Here $\nabla^2 R(z)$ is the matrix of second partial derivatives at $z$
and $D^2 R(z)$ is the second Fréchet derivative.

Source: derived here. -/
theorem dotProduct_hessianMatrix_mulVec {R : (Fin d → ℝ) → ℝ} {z : Fin d → ℝ}
    (h1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ R w) (h2 : DifferentiableAt ℝ (fderiv ℝ R) z)
    (v : Fin d → ℝ) :
    v ⬝ᵥ (hessianMatrix R z *ᵥ v) = fderiv ℝ (fderiv ℝ R) z v v := by
  rw [hessian_clm_apply_self_eq_sum]
  simp only [dotProduct, mulVec, Finset.mul_sum,
    hessianMatrix_eq_fderiv_fderiv_of_differentiableAt h1 h2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **A Taylor point of $R : \mathbb{R}^d \to \mathbb{R}$ for the pair $(x, y)$ is a point $z$ of
the segment from $x$ to $y$ with $2 B_R(x \Vert y) = (x - y) \cdot \nabla^2 R(z) (x - y)$.**
Here $B_R(x \Vert y) = R(x) - R(y) - \nabla R(y) \cdot (x - y)$ is the Bregman divergence with
base point $y$, with $\nabla R(y) \cdot w = DR(y)(w)$, and $\nabla^2 R(z)$ is the matrix of second
partial derivatives at $z$.

Source: in substance, E. Hazan, *Introduction to Online Convex Optimization*, second
edition, §5.1. -/
def IsTaylorPoint (R : (Fin d → ℝ) → ℝ) (x y z : Fin d → ℝ) : Prop :=
  z ∈ segment ℝ x y ∧ 2 * bregman R (fderiv ℝ R) y x = (x - y) ⬝ᵥ (hessianMatrix R z *ᵥ (x - y))

/-- **For every $R : \mathbb{R}^d \to \mathbb{R}$ and $x \in \mathbb{R}^d$, the only Taylor point
of $R$ for the pair $(x, x)$ is $x$.** The segment from $x$ to $x$ is $\{x\}$, and both sides of
the Taylor equation vanish there.

Source: derived here. -/
theorem isTaylorPoint_self_iff {R : (Fin d → ℝ) → ℝ} {x z : Fin d → ℝ} :
    IsTaylorPoint R x x z ↔ z = x := by
  simp [IsTaylorPoint, bregman, segment_same]

/-- **For a regularizer $R$ on a convex set $K \subseteq \mathbb{R}^d$ with constants
$\alpha, \beta$ and for $x, y \in K$, some point $z$ of the segment from $x$ to $y$ satisfies
$2 B_R(x \Vert y) = (x - y) \cdot \nabla^2 R(z) (x - y)$.** Here
$B_R(x \Vert y) = R(x) - R(y) - \nabla R(y) \cdot (x - y)$ and $\nabla^2 R(z)$ is the matrix of
second partial derivatives at $z$; the segment lies in $K$.

Source: in substance, E. Hazan, *Introduction to Online Convex Optimization*, second
edition, §5.1. -/
theorem exists_isTaylorPoint {K : Set (Fin d → ℝ)} {R : (Fin d → ℝ) → ℝ} {α β : ℝ}
    (hR : IsRegularizer K R α β) (hK : Convex ℝ K) {x y : Fin d → ℝ} (hx : x ∈ K)
    (hy : y ∈ K) : ∃ z, IsTaylorPoint R x y z := by
  set v := x - y with hv
  have hp : ∀ s ∈ Icc (0 : ℝ) 1, y + s • v ∈ segment ℝ x y := by
    intro s hs
    refine ⟨s, 1 - s, hs.1, by linarith [hs.2], by ring, ?_⟩
    rw [hv]; module
  have hpK : ∀ s ∈ Icc (0 : ℝ) 1, y + s • v ∈ K := fun s hs => hK.segment_subset hx hy (hp s hs)
  have hd1 : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ R (y + s • v) := fun s hs =>
    (hR.eventually_differentiableAt _ (hpK s hs)).self_of_nhds
  have hd2 : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fderiv ℝ R) (y + s • v) := fun s hs =>
    hR.differentiableAt_fderiv _ (hpK s hs)
  set φ : ℝ → ℝ := fun s => R (y + s • v) with hφ
  set φ' : ℝ → ℝ := fun s => fderiv ℝ R (y + s • v) v with hφ'
  set φ'' : ℝ → ℝ := fun s => fderiv ℝ (fderiv ℝ R) (y + s • v) v v with hφ''
  have hφd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s hs =>
    hessian_hasDerivAt_line (hd1 s hs)
  have hφ'd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' s) s := fun s hs =>
    hessian_hasDerivAt_fderiv_line (hd2 s hs)
  set F : ℝ → ℝ := fun s => φ s + φ' s * (1 - s) with hF
  set G : ℝ → ℝ := fun s => (1 - s) ^ 2 with hG
  have hFc : ContinuousOn F (Icc 0 1) := fun s hs =>
    ((hφd s hs).continuousAt.add ((hφ'd s hs).continuousAt.mul
      (continuousAt_const.sub continuousAt_id))).continuousWithinAt
  have hFd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F (φ'' s * (1 - s)) s := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    have := (hφd s hs').fun_add ((hφ'd s hs').fun_mul
      ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)))
    convert this using 1
    ring
  have hGc : ContinuousOn G (Icc 0 1) := by fun_prop
  have hGd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt G (-(2 * (1 - s))) s := by
    intro s _
    have := ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).fun_pow 2
    convert this using 1
    ring
  obtain ⟨c, hc, hcE⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F (fun s => φ'' s * (1 - s))
    zero_lt_one hFc hFd G (fun s => -(2 * (1 - s))) hGc hGd
  refine ⟨y + c • v, hp c (Ioo_subset_Icc_self hc), ?_⟩
  have hc1 : (1 : ℝ) - c ≠ 0 := by linarith [hc.2]
  have hF1 : F 1 = R x := by simp [hF, hφ, hv]
  have hF0 : F 0 = R y + fderiv ℝ R y (x - y) := by simp [hF, hφ, hφ', hv]
  have hG1 : G 1 = 0 := by simp [hG]
  have hG0 : G 0 = 1 := by simp [hG]
  rw [hF1, hF0, hG1, hG0] at hcE
  have key : φ'' c = 2 * (R x - (R y + fderiv ℝ R y (x - y))) := by
    apply mul_right_cancel₀ hc1
    linear_combination -hcE
  rw [dotProduct_hessianMatrix_mulVec (hR.eventually_differentiableAt _ (hpK c
    (Ioo_subset_Icc_self hc))) (hd2 c (Ioo_subset_Icc_self hc))]
  change 2 * bregman R (fderiv ℝ R) y x = φ'' c
  rw [key, bregman]
  ring

/-- **For a regularizer $R$ on a convex set $K \subseteq \mathbb{R}^d$ with constants
$\alpha, \beta$ and for $x, y \in K$, $\alpha \|x - y\|_2^2 \le 2 B_R(x \Vert y)$.** Here
$B_R(x \Vert y) = R(x) - R(y) - \nabla R(y) \cdot (x - y)$ and $\|w\|_2^2 = w \cdot w$.

Source: derived here. -/
theorem mul_dotProduct_le_two_mul_bregman {K : Set (Fin d → ℝ)} {R : (Fin d → ℝ) → ℝ}
    {α β : ℝ} (hR : IsRegularizer K R α β) (hK : Convex ℝ K) {x y : Fin d → ℝ} (hx : x ∈ K)
    (hy : y ∈ K) : α * ((x - y) ⬝ᵥ (x - y)) ≤ 2 * bregman R (fderiv ℝ R) y x := by
  obtain ⟨z, hz, hzE⟩ := exists_isTaylorPoint hR hK hx hy
  rw [hzE]
  exact hR.lower z (hK.segment_subset hx hy hz) _

/-- **For a regularizer $R$ on a convex set $K \subseteq \mathbb{R}^d$ with constants
$\alpha, \beta$ and for $a, b \in K$, if $R(a) + R(b) \le 2 R((a + b)/2)$ then $a = b$.**

Source: derived here. -/
theorem eq_of_add_le_two_mul_midpoint {K : Set (Fin d → ℝ)} {R : (Fin d → ℝ) → ℝ} {α β : ℝ}
    (hR : IsRegularizer K R α β) (hK : Convex ℝ K) {a b : Fin d → ℝ} (ha : a ∈ K) (hb : b ∈ K)
    (h : R a + R b ≤ 2 * R ((1 / 2 : ℝ) • (a + b))) : a = b := by
  set m : Fin d → ℝ := (1 / 2 : ℝ) • (a + b) with hm
  have hmK : m ∈ K := by
    have := hK ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert this using 1
    rw [hm, smul_add]
  have h1 := mul_dotProduct_le_two_mul_bregman hR hK ha hmK
  have h2 := mul_dotProduct_le_two_mul_bregman hR hK hb hmK
  have hsum : bregman R (fderiv ℝ R) m a + bregman R (fderiv ℝ R) m b = R a + R b - 2 * R m := by
    have hz : (a - m) + (b - m) = 0 := by rw [hm]; module
    have : fderiv ℝ R m (a - m) + fderiv ℝ R m (b - m) = 0 := by
      rw [← map_add, hz, map_zero]
    simp only [bregman]
    linarith
  have hA : 0 ≤ (a - m) ⬝ᵥ (a - m) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hB : 0 ≤ (b - m) ⬝ᵥ (b - m) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hα := hR.pos
  have hA0 : (a - m) ⬝ᵥ (a - m) = 0 := by nlinarith
  have hB0 : (b - m) ⬝ᵥ (b - m) = 0 := by nlinarith
  rw [dotProduct_self_eq_zero, sub_eq_zero] at hA0 hB0
  rw [hA0, hB0]

/-- **The diameter of $K \subseteq \mathbb{R}^d$ relative to $R : \mathbb{R}^d \to \mathbb{R}$ is
$D_R = \sqrt{\sup_{x, y \in K} (R(x) - R(y))}$.** The supremum is taken in the real numbers, where
a set that is empty or not bounded above has supremum $0$; for a regularizer on a nonempty bounded
closed set it is the largest value of $R(x) - R(y)$ on $K \times K$.

Source: in substance, E. Hazan, *Introduction to Online Convex Optimization*, second
edition, §5.1. -/
noncomputable def relativeDiameter (K : Set (Fin d → ℝ)) (R : (Fin d → ℝ) → ℝ) : ℝ :=
  √(⨆ x : K, ⨆ y : K, (R x - R y))

/-- **For every $K \subseteq \mathbb{R}^d$ and $R : \mathbb{R}^d \to \mathbb{R}$, the relative
diameter $D_R$ of $K$ is at least $0$.**

Source: derived here. -/
theorem relativeDiameter_nonneg (K : Set (Fin d → ℝ)) (R : (Fin d → ℝ) → ℝ) :
    0 ≤ relativeDiameter K R :=
  Real.sqrt_nonneg _

/-- **For a regularizer $R$ on a nonempty bounded closed set $K \subseteq \mathbb{R}^d$ with
constants $\alpha, \beta$, the square $D_R^2$ of the relative diameter is the largest value of
$R(x) - R(y)$ over $x, y \in K$.**

Source: in substance, E. Hazan, *Introduction to Online Convex Optimization*, second
edition, §5.1. -/
theorem sq_relativeDiameter_isGreatest {K : Set (Fin d → ℝ)} {R : (Fin d → ℝ) → ℝ} {α β : ℝ}
    (hR : IsRegularizer K R α β) (hne : K.Nonempty) (hb : Bornology.IsBounded K)
    (hc : IsClosed K) :
    IsGreatest {r | ∃ x ∈ K, ∃ y ∈ K, r = R x - R y} (relativeDiameter K R ^ 2) := by
  have hcpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hc hb
  have hRc : ContinuousOn R K := fun z hz =>
    (hR.eventually_differentiableAt z hz).self_of_nhds.continuousAt.continuousWithinAt
  have hpc : ContinuousOn (fun p : (Fin d → ℝ) × (Fin d → ℝ) => R p.1 - R p.2) (K ×ˢ K) :=
    (hRc.comp continuousOn_fst fun p (hp : p ∈ K ×ˢ K) => hp.1).sub
      (hRc.comp continuousOn_snd fun p (hp : p ∈ K ×ˢ K) => hp.2)
  obtain ⟨⟨a, b⟩, ⟨ha, hb'⟩, hmax⟩ :=
    (hcpt.prod hcpt).exists_isMaxOn (hne.prod hne) hpc
  have hle : ∀ x ∈ K, ∀ y ∈ K, R x - R y ≤ R a - R b := fun x hx y hy =>
    hmax (show (x, y) ∈ K ×ˢ K from ⟨hx, hy⟩)
  have hne' : Nonempty K := hne.to_subtype
  have hbdd : ∀ x : K, BddAbove (Set.range fun y : K => R x - R y) := fun x =>
    ⟨R a - R b, by rintro _ ⟨y, rfl⟩; exact hle x x.2 y y.2⟩
  have hsup : (⨆ x : K, ⨆ y : K, (R x - R y)) = R a - R b := by
    apply le_antisymm
    · exact ciSup_le fun x => ciSup_le fun y => hle x x.2 y y.2
    · refine le_trans ?_ (le_ciSup ⟨R a - R b, ?_⟩ ⟨a, ha⟩)
      · exact le_ciSup (hbdd ⟨a, ha⟩) ⟨b, hb'⟩
      · rintro _ ⟨x, rfl⟩
        exact ciSup_le fun y => hle x x.2 y y.2
  have h0 : 0 ≤ R a - R b := le_trans (by simp) (hle a ha a ha)
  refine ⟨⟨a, ha, b, hb', ?_⟩, ?_⟩
  · rw [relativeDiameter, hsup, Real.sq_sqrt h0]
  · rintro r ⟨x, hx, y, hy, rfl⟩
    rw [relativeDiameter, hsup, Real.sq_sqrt h0]
    exact hle x hx y hy

/-- **For a regularizer $R$ on $K \subseteq \mathbb{R}^d$ with constants $\alpha, \beta$ and for
$z \in K$, the Hessian $\nabla^2 R(z)$ is a positive definite matrix.** It is symmetric, and
$v \cdot \nabla^2 R(z) v > 0$ for every $v \ne 0$.

Source: derived here. -/
theorem posDef_hessianMatrix {K : Set (Fin d → ℝ)} {R : (Fin d → ℝ) → ℝ} {α β : ℝ}
    (hR : IsRegularizer K R α β) {z : Fin d → ℝ} (hz : z ∈ K) :
    Matrix.PosDef (hessianMatrix R z) := by
  have h1 := hR.eventually_differentiableAt z hz
  have h2 := hR.differentiableAt_fderiv z hz
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j
    simp only [conjTranspose_apply, star_trivial,
      hessianMatrix_eq_fderiv_fderiv_of_differentiableAt h1 h2]
    exact second_derivative_symmetric_of_eventually
      (h1.mono fun w hw => hw.hasFDerivAt) h2.hasFDerivAt _ _
  · rw [star_trivial]
    have hvv : 0 < v ⬝ᵥ v :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
        fun h => hv (dotProduct_self_eq_zero.1 h.symm)
    exact lt_of_lt_of_le (mul_pos hR.pos hvv) (hR.lower z hz v)

/-- **The local norm of $v \in \mathbb{R}^d$ at a real $d \times d$ matrix $H$ is
$\|v\|_H = \sqrt{v \cdot H v}$, the square root of a negative number being read as $0$.** With
$H = \nabla^2 R(z_t)$ at a Taylor point $z_t$ of two consecutive decisions it is the local norm
of round $t$.

Source: in substance, E. Hazan, *Introduction to Online Convex Optimization*, second
edition, §5.1. -/
noncomputable def localNorm (H : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  √(v ⬝ᵥ (H *ᵥ v))

/-- **The dual local norm of $g \in \mathbb{R}^d$ at a real $d \times d$ matrix $H$ is
$\|g\|_H^* = \sqrt{g \cdot H^{-1} g}$, where $H^{-1}$ is the inverse matrix, read as $0$ when $H$
is not invertible, and the square root of a negative number is read as $0$.** With
$H = \nabla^2 R(z_t)$ at a Taylor point $z_t$ of two consecutive decisions it is the dual local
norm of round $t$.

Source: in substance, E. Hazan, *Introduction to Online Convex Optimization*, second
edition, §5.1. -/
noncomputable def dualLocalNorm (H : Matrix (Fin d) (Fin d) ℝ) (g : Fin d → ℝ) : ℝ :=
  √(g ⬝ᵥ (H⁻¹ *ᵥ g))

end Cslib.MachineLearning.LocalNormRegularizer
