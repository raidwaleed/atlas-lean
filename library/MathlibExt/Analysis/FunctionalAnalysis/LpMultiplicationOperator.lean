/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplication operators on `L²`

For a σ-finite measure `μ` on `α` and an essentially bounded function
`φ : α → ℂ`, the multiplication operator `M_φ : L²(μ) →L[ℂ] L²(μ)` sends
`f` to `φ * f`. It is the `L²` counterpart of the multiplication operator on
`C(X, 𝕜)` (whose spectrum is the range of the multiplier) and of the diagonal
operator on `ℓ²` (whose spectrum is the closure of the range of the diagonal):
here the spectrum is the *essential range* of `φ`, and the operator norm is the
essential supremum norm of `φ`. A value `z` is an eigenvalue exactly when the
level set `{x | φ x = z}` has positive measure.

Classical reference: Rudin, *Functional Analysis*, 2nd edition,
Chapter 11 (multiplication operators / commutative Banach algebras), and
Chapter 12 (the `L²` case).

## Main declarations

* `essentialRange` : the essential range of a function with respect to a measure.
* `lpMulCLM` : the multiplication operator `M_φ` on `L²(μ)`.
* `lpMulCLM_apply` : its action, almost everywhere.
* `norm_lpMulCLM` : `‖M_φ‖ = (eLpNorm φ ∞ μ).toReal`.
* `spectrum_lpMulCLM` : `spectrum ℂ (M_φ) = essentialRange φ μ`.
* `hasEigenvalue_lpMulCLM_iff` : `z` is an eigenvalue of `M_φ` iff
  `0 < μ {x | φ x = z}`.
* `essentialRange_const`, `essentialRange_count_eq_range` : computations of the
  essential range for constant functions and for counting measure on a finite type.
-/

@[expose] public section

namespace MathlibExt.Analysis.FunctionalAnalysis.LpMultiplicationOperator

open Set Filter MeasureTheory Topology
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

/-- **Essential range.** Let $\mu$ be a measure on a measurable space $\alpha$ and let
$\varphi : \alpha \to \mathbb{C}$. The essential range of $\varphi$ with respect to $\mu$ is the
set of $z \in \mathbb{C}$ such that $\mu(\{x \in \alpha : |\varphi(x) - z| < \varepsilon\}) > 0$
for every $\varepsilon > 0$. -/
def essentialRange (φ : α → ℂ) (μ : Measure α) : Set ℂ :=
  {z | ∀ ε > 0, 0 < μ (φ ⁻¹' Metric.ball z ε)}

omit [SigmaFinite μ] in
theorem mem_essentialRange {φ : α → ℂ} {z : ℂ} :
    z ∈ essentialRange φ μ ↔ ∀ ε > 0, 0 < μ (φ ⁻¹' Metric.ball z ε) :=
  Iff.rfl

omit [SigmaFinite μ] in
/-- **The essential range is invariant under almost-everywhere equality.** Let $\mu$ be a
measure on a measurable space $\alpha$ and let $\varphi, \psi : \alpha \to \mathbb{C}$. If
$\varphi = \psi$ $\mu$-almost everywhere, then $\varphi$ and $\psi$ have the same essential range
with respect to $\mu$. -/
theorem essentialRange_congr_ae {φ ψ : α → ℂ} (h : φ =ᵐ[μ] ψ) :
    essentialRange φ μ = essentialRange ψ μ := by
  ext z
  refine forall₂_congr fun ε _ => ?_
  rw [measure_congr (t := ψ ⁻¹' Metric.ball z ε)
    (eventuallyEqSet_iff.2 (h.mono fun x hx => by simp [hx]))]

omit [SigmaFinite μ] in
/-- **Points outside the essential range.** Let $\mu$ be a measure on a measurable space $\alpha$,
let $\varphi : \alpha \to \mathbb{C}$ and let $z \in \mathbb{C}$. Then $z$ is not in the essential
range of $\varphi$ with respect to $\mu$ if and only if there is $\varepsilon > 0$ such that the
preimage under $\varphi$ of the open ball
$B(z, \varepsilon) = \{w \in \mathbb{C} : |w - z| < \varepsilon\}$ has $\mu$-measure zero. -/
theorem not_mem_essentialRange_iff {φ : α → ℂ} {z : ℂ} :
    z ∉ essentialRange φ μ ↔ ∃ ε > 0, μ (φ ⁻¹' Metric.ball z ε) = 0 := by
  simp [essentialRange]

omit [SigmaFinite μ] in
/-- **Essential range of a constant function.** Let $\mu$ be a measure on a measurable space
$\alpha$ with $\mu(\alpha) \neq 0$, and let $c \in \mathbb{C}$. Then the essential range of the
constant function $x \mapsto c$ with respect to $\mu$ is $\{c\}$. -/
theorem essentialRange_const {c : ℂ} (hμ : μ univ ≠ 0) :
    essentialRange (fun _ => c) μ = {c} := by
  refine Subset.antisymm (fun z hz => ?_) ?_
  · by_contra hne
    simpa [Set.preimage_const, dist_comm] using hz (dist z c) (dist_pos.2 hne)
  · rintro _ rfl ε hε
    simpa [Set.preimage_const, hε, pos_iff_ne_zero] using hμ

/-- **Essential range for counting measure on a finite type.** Let $\alpha$ be a finite type
with a measurable structure in which singletons are measurable, and let
$\varphi : \alpha \to \mathbb{C}$. Then the essential range of $\varphi$ with respect to counting
measure on $\alpha$ is the range $\varphi(\alpha)$. -/
theorem essentialRange_count_eq_range [Finite α] [MeasurableSingletonClass α]
    (φ : α → ℂ) :
    essentialRange φ (Measure.count : Measure α) = Set.range φ := by
  refine Subset.antisymm (fun z hz => ?_) ?_
  · rw [← (Set.finite_range φ).isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero (hz ε hε).ne'
    exact ⟨φ x, ⟨x, rfl⟩, by rw [dist_comm]; exact hx⟩
  · rintro _ ⟨x, rfl⟩ ε hε
    calc 0 < (Measure.count : Measure α) {x} := by
          rw [Measure.count_singleton]; exact one_pos
      _ ≤ (Measure.count : Measure α) (φ ⁻¹' Metric.ball (φ x) ε) :=
          measure_mono (Set.singleton_subset_iff.2 (Metric.mem_ball_self hε))

omit [SigmaFinite μ] in
omit [SigmaFinite μ] in
/-- **An essentially bounded multiple of an $L^2$ function is in $L^2$.** Let $\mu$ be a measure
on a measurable space $\alpha$, let $\varphi \colon \alpha \to \mathbb{C}$ be an essentially
bounded, almost everywhere strongly measurable function, and let $f \in L^2(\mu)$. Then the
pointwise product $x \mapsto \varphi(x) f(x)$, formed with a representative of $f$, belongs
to $\mathcal{L}^2(\mu)$: it is almost everywhere strongly measurable and square integrable. -/
theorem memLp_mul_of_memLp_top {φ : α → ℂ} (hφ : MemLp φ ∞ μ)
    (f : Lp ℂ 2 μ) : MemLp (fun x => φ x * f x) 2 μ :=
  hφ.fun_mul (Lp.memLp f)

/-- **Multiplication operator on $L^2$.** Let $\mu$ be a measure on a measurable space $\alpha$
and let $\varphi \colon \alpha \to \mathbb{C}$ be an essentially bounded, almost everywhere
strongly measurable function. The multiplication operator $M_\varphi$ is the continuous
$\mathbb{C}$-linear operator on $L^2(\mu)$ that sends $f$ to the class of the pointwise product
$x \mapsto \varphi(x) f(x)$. -/
noncomputable def lpMulCLM (φ : α → ℂ) (hφ : MemLp φ ∞ μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_of_memLp_top hφ f).toLp (fun x => φ x * f x)
      map_add' := by
        intro f g
        apply Lp.ext
        calc ⇑((memLp_mul_of_memLp_top hφ (f + g)).toLp (fun x => φ x * (f + g) x))
            =ᵐ[μ] fun x => φ x * (f + g) x := MemLp.coeFn_toLp _
          _ =ᵐ[μ] fun x => φ x * (f x + g x) := by
              filter_upwards [Lp.coeFn_add f g] with x hx
              rw [hx, Pi.add_apply]
          _ =ᵐ[μ] fun x => φ x * f x + φ x * g x :=
            Filter.Eventually.of_forall fun x => mul_add _ _ _
          _ =ᵐ[μ] ⇑((memLp_mul_of_memLp_top hφ f).toLp (fun x => φ x * f x) +
              (memLp_mul_of_memLp_top hφ g).toLp (fun x => φ x * g x)) :=
              (Lp.coeFn_add _ _).trans
                ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)) |>.symm
      map_smul' := by
        intro c f
        apply Lp.ext
        calc ⇑((memLp_mul_of_memLp_top hφ (c • f)).toLp (fun x => φ x * (c • f) x))
            =ᵐ[μ] fun x => φ x * (c • f) x := MemLp.coeFn_toLp _
          _ =ᵐ[μ] fun x => φ x * (c * f x) := by
              filter_upwards [Lp.coeFn_smul c f] with x hx
              rw [hx, Pi.smul_apply, smul_eq_mul]
          _ =ᵐ[μ] fun x => c * (φ x * f x) :=
            Filter.Eventually.of_forall fun x => by ring
          _ =ᵐ[μ] ⇑(c • (memLp_mul_of_memLp_top hφ f).toLp (fun x => φ x * f x)) :=
              (Lp.coeFn_smul c _).trans (by
                filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_memLp_top hφ f)] with x hx
                simp only [Pi.smul_apply, smul_eq_mul, hx]) |>.symm }
    (eLpNorm φ ∞ μ).toReal
    (by
      intro f
      show ‖(memLp_mul_of_memLp_top hφ f).toLp (fun x => φ x * f x)‖ ≤
        (eLpNorm φ ∞ μ).toReal * ‖f‖
      have hle : eLpNorm (fun x => φ x * f x) 2 μ ≤
          eLpNorm φ ∞ μ * eLpNorm (f : α → ℂ) 2 μ :=
        eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (f := (f : α → ℂ)) 2 hφ.aestronglyMeasurable
      rw [Lp.norm_toLp]
      calc (eLpNorm (fun x => φ x * f x) 2 μ).toReal
          ≤ (eLpNorm φ ∞ μ * eLpNorm (f : α → ℂ) 2 μ).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top hφ.eLpNorm_ne_top (Lp.eLpNorm_ne_top f)) hle
        _ = (eLpNorm φ ∞ μ).toReal * ‖f‖ := by
            rw [ENNReal.toReal_mul, Lp.norm_def])

omit [SigmaFinite μ] in
@[simp]
theorem lpMulCLM_apply {φ : α → ℂ} (hφ : MemLp φ ∞ μ) (f : Lp ℂ 2 μ) :
    ⇑(lpMulCLM φ hφ f) =ᵐ[μ] fun x => φ x * f x := by
  rw [lpMulCLM, LinearMap.mkContinuous_apply]
  exact MemLp.coeFn_toLp (memLp_mul_of_memLp_top hφ f)

omit [SigmaFinite μ] in
/-- **Multiplication operators with almost everywhere equal multipliers coincide.** Let $\mu$ be
a measure on a measurable space $\alpha$ and let $\varphi, \psi \colon \alpha \to \mathbb{C}$ be
essentially bounded, almost everywhere strongly measurable functions. If $\varphi = \psi$
$\mu$-almost everywhere, then the multiplication operators $M_\varphi$ and $M_\psi$ on
$L^2(\mu)$ are equal. -/
theorem lpMulCLM_congr_ae {φ ψ : α → ℂ} (h : φ =ᵐ[μ] ψ) (hφ : MemLp φ ∞ μ)
    (hψ : MemLp ψ ∞ μ) : lpMulCLM φ hφ = lpMulCLM ψ hψ := by
  ext f
  exact (lpMulCLM_apply hφ f).trans (by
    filter_upwards [h, lpMulCLM_apply hψ f] with x hx hx2
    rw [hx, hx2])

omit [SigmaFinite μ] in
/-- **Multiplication by a constant function on $L^2$.** Let $\mu$ be a measure on a measurable
space $\alpha$ and let $c \in \mathbb{C}$. The multiplication operator on $L^2(\mu)$ by the
constant function $x \mapsto c$ sends every $f \in L^2(\mu)$ to the scalar multiple $c f$. -/
theorem lpMulCLM_const_apply (c : ℂ) (f : Lp ℂ 2 μ) :
    lpMulCLM (fun _ => c) (memLp_top_const c) f = c • f := by
  apply Lp.ext
  filter_upwards [lpMulCLM_apply (memLp_top_const c) f, Lp.coeFn_smul c f] with x hx1 hx2
  rw [hx1, hx2, Pi.smul_apply, smul_eq_mul]

omit [SigmaFinite μ] in
/-- **Multiplication by one is the identity.** Let $\mu$ be a measure on a measurable space
$\alpha$. The multiplication operator on $L^2(\mu)$ by the constant function $1$ is the
identity operator. -/
theorem lpMulCLM_one : lpMulCLM (fun _ : α => (1 : ℂ)) (memLp_top_const (1 : ℂ))
    = (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  ext f
  rw [lpMulCLM_const_apply]
  simp

omit [SigmaFinite μ] in
/-- **Product of multiplication operators.** Let $\mu$ be a measure on a measurable space
$\alpha$ and, for an essentially bounded, almost everywhere strongly measurable function
$\chi \colon \alpha \to \mathbb{C}$, let $M_\chi$ be the multiplication operator
$f \mapsto \chi f$ on $L^2(\mu)$. Let $\varphi, \psi \colon \alpha \to \mathbb{C}$ be essentially
bounded, almost everywhere strongly measurable functions such that the pointwise product
$\varphi\psi \colon x \mapsto \varphi(x)\psi(x)$ is also essentially bounded and almost
everywhere strongly measurable. Then $M_{\varphi\psi} = M_\varphi M_\psi$, where the right side
is the composition of operators. -/
theorem lpMulCLM_mul {φ ψ : α → ℂ} (hφ : MemLp φ ∞ μ) (hψ : MemLp ψ ∞ μ)
    (hφψ : MemLp (fun x => φ x * ψ x) ∞ μ) :
    lpMulCLM (fun x => φ x * ψ x) hφψ = lpMulCLM φ hφ * lpMulCLM ψ hψ := by
  ext f
  show ⇑((lpMulCLM (fun x => φ x * ψ x) hφψ) f) =ᵐ[μ]
    ⇑(lpMulCLM φ hφ (lpMulCLM ψ hψ f))
  filter_upwards [lpMulCLM_apply hφψ f, lpMulCLM_apply hψ f,
    lpMulCLM_apply hφ (lpMulCLM ψ hψ f)] with x hx1 hx2 hx3
  rw [hx1, hx3, hx2, mul_assoc]

omit [SigmaFinite μ] in
/-- **Shifting a multiplication operator by a scalar.** Let $\mu$ be a measure on a measurable
space $\alpha$, let $\varphi : \alpha \to \mathbb{C}$ be in $L^\infty(\mu)$, let
$z \in \mathbb{C}$, and suppose the function $x \mapsto z - \varphi(x)$ is also in
$L^\infty(\mu)$. For $\psi \in L^\infty(\mu)$ write $M_\psi$ for the multiplication operator
$f \mapsto \psi f$ on $L^2(\mu)$. Then $z I - M_\varphi = M_{z - \varphi}$, where $I$ is the
identity operator on $L^2(\mu)$. -/
theorem algebraMap_sub_lpMulCLM {φ : α → ℂ} (hφ : MemLp φ ∞ μ) (z : ℂ)
    (h : MemLp (fun x => z - φ x) ∞ μ) :
    algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z - lpMulCLM φ hφ =
      lpMulCLM (fun x => z - φ x) h := by
  ext f
  have hAlg : (algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z) f = z • f := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp
  filter_upwards [Lp.coeFn_sub ((algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z) f)
    (lpMulCLM φ hφ f), Lp.coeFn_smul z f, lpMulCLM_apply hφ f, lpMulCLM_apply h f]
    with x hx1 hx2 hx3 hx4
  show ⇑((algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) z) f - lpMulCLM φ hφ f) x = _
  rw [hx1, hAlg, Pi.sub_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, hx4, sub_mul]

omit [SigmaFinite μ] in
/-- **Measurable representatives of essentially bounded functions.** Let $\mu$ be a measure on a
measurable space $\alpha$ and let $\varphi : \alpha \to \mathbb{C}$ be in $L^\infty(\mu)$, that
is, $\mu$-almost everywhere strongly measurable and essentially bounded. Then there is a measurable
$\psi : \alpha \to \mathbb{C}$ such that $\varphi = \psi$ $\mu$-almost everywhere and $\psi$ is in
$L^\infty(\mu)$.

In particular $\varphi$ and $\psi$ define the same multiplication operator on $L^2(\mu)$. -/
theorem exists_measurable_memLp {φ : α → ℂ} (hφ : MemLp φ ∞ μ) :
    ∃ ψ : α → ℂ, Measurable ψ ∧ φ =ᵐ[μ] ψ ∧ MemLp ψ ∞ μ := by
  obtain ⟨ψ, hψ, hψae⟩ := hφ.aestronglyMeasurable
  exact ⟨ψ, hψ.measurable, hψae, MemLp.ae_eq hψae hφ⟩

omit [SigmaFinite μ] in
/-- **Pointwise bound by the essential supremum norm.** Let $\mu$ be a measure on a measurable
space $\alpha$ and let $\varphi : \alpha \to \mathbb{C}$ be in $L^\infty(\mu)$, that is,
$\mu$-almost everywhere strongly measurable and essentially bounded. Then
$|\varphi(x)| \le \|\varphi\|_{L^\infty(\mu)}$ for $\mu$-almost every $x \in \alpha$. -/
theorem ae_norm_le_eLpNorm_top {φ : α → ℂ} (hφ : MemLp φ ∞ μ) :
    ∀ᵐ x ∂μ, ‖φ x‖ ≤ (eLpNorm φ ∞ μ).toReal := by
  have h := ae_le_eLpNormEssSup (f := φ) (μ := μ)
  rw [← eLpNorm_exponent_top hφ.aestronglyMeasurable] at h
  filter_upwards [h] with x hx
  simpa using ENNReal.toReal_mono hφ.eLpNorm_ne_top hx

omit [SigmaFinite μ] in
/-- **Almost everywhere bound for a multiplication operator.** Let $\mu$ be a measure on a
measurable space $\alpha$, let $\varphi \colon \alpha \to \mathbb{C}$ be an essentially
bounded, almost everywhere strongly measurable function, and let $M_\varphi$ be the
multiplication operator on $L^2(\mu)$. If $C$ is a real number with $|\varphi(x)| \le C$ for
$\mu$-almost every $x$, then $\|M_\varphi f\| \le C \|f\|$ for every $f \in L^2(\mu)$. -/
theorem norm_lpMulCLM_apply_le_of_ae_bound {φ : α → ℂ} (hφ : MemLp φ ∞ μ) {C : ℝ}
    (f : Lp ℂ 2 μ) (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) :
    ‖lpMulCLM φ hφ f‖ ≤ C * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [lpMulCLM_apply hφ f, hC] with x hx hCx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right hCx (norm_nonneg _)

omit [SigmaFinite μ] in
/-- **Bound for a multiplication operator on the support of a vector.** Let $\mu$ be a measure
on a measurable space $\alpha$, let $\varphi \colon \alpha \to \mathbb{C}$ be an essentially
bounded, almost everywhere strongly measurable function, and let $M_\varphi$ be the
multiplication operator on $L^2(\mu)$. If $C$ is a real number and $f \in L^2(\mu)$ is such
that, for $\mu$-almost every $x$, either $|\varphi(x)| \le C$ or $f(x) = 0$, then
$\|M_\varphi f\| \le C \|f\|$. -/
theorem norm_lpMulCLM_apply_le_of_ae_support {φ : α → ℂ} (hφ : MemLp φ ∞ μ) {C : ℝ}
    (f : Lp ℂ 2 μ) (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C ∨ f x = 0) :
    ‖lpMulCLM φ hφ f‖ ≤ C * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [lpMulCLM_apply hφ f, hC] with x hx hCx
  rw [hx, norm_mul]
  rcases hCx with hle | h0
  · exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  · rw [h0, norm_zero, mul_zero, mul_zero]

omit [SigmaFinite μ] in
/-- **Lower bound for the norm of a multiplication operator.** Let $\mu$ be a measure on a
measurable space $\alpha$, let $\varphi \colon \alpha \to \mathbb{C}$ be an essentially
bounded, almost everywhere strongly measurable function, and let $M_\varphi$ be the
multiplication operator $f \mapsto \varphi f$ on $L^2(\mu)$. If $C \ge 0$ is a real number and
$f \in L^2(\mu)$ satisfies $\|f\| = 1$ and $C\,|f(x)| \le |\varphi(x)|\,|f(x)|$ for
$\mu$-almost every $x$, then $C \le \|M_\varphi\|$. -/
theorem le_norm_lpMulCLM_of_ae_le {φ : α → ℂ} (hφ : MemLp φ ∞ μ) {C : ℝ}
    (hC0 : 0 ≤ C) {f : Lp ℂ 2 μ} (hf : ‖f‖ = 1)
    (h : ∀ᵐ x ∂μ, C * ‖f x‖ ≤ ‖φ x‖ * ‖f x‖) : C ≤ ‖lpMulCLM φ hφ‖ := by
  have h1 : ‖(C : ℂ) • f‖ ≤ 1 * ‖lpMulCLM φ hφ f‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_smul (C : ℂ) f, lpMulCLM_apply hφ f, h] with x hx1 hx2 hx3
    rwa [hx1, hx2, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, one_mul,
      Complex.norm_of_nonneg hC0]
  have h2 := (lpMulCLM φ hφ).le_opNorm f
  rw [norm_smul, Complex.norm_of_nonneg hC0, one_mul, hf, mul_one] at h1
  rw [hf, mul_one] at h2
  exact h1.trans h2

omit [SigmaFinite μ] in
/-- **Norm bound for multiplication operators on L².** Let $\mu$ be a measure on a measurable
space $\alpha$ and let $\varphi : \alpha \to \mathbb{C}$ be in $L^\infty(\mu)$, with essential
supremum norm $\|\varphi\|_\infty$. Then the multiplication operator $M_\varphi$ on the complex
space $L^2(\mu)$ has operator norm $\|M_\varphi\| \le \|\varphi\|_\infty$. -/
theorem norm_lpMulCLM_le {φ : α → ℂ} (hφ : MemLp φ ∞ μ) :
    ‖lpMulCLM φ hφ‖ ≤ (eLpNorm φ ∞ μ).toReal :=
  ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f =>
    norm_lpMulCLM_apply_le_of_ae_bound hφ f (ae_norm_le_eLpNorm_top hφ)

omit [SigmaFinite μ] in
/-- **Normalized indicator of a set of finite positive measure.** Let $\mu$ be a measure on a
measurable space $\alpha$ and let $t \subseteq \alpha$ be a measurable set with
$0 < \mu(t) < \infty$. Then there is $u \in L^2(\mu)$ (complex valued) with $\|u\| = 1$ such that
$u(x) = \mu(t)^{-1/2}$ for $\mu$-almost every $x \in t$ and $u(x) = 0$ for $\mu$-almost every
$x \notin t$. -/
theorem exists_unit_vector {t : Set α} (ht : MeasurableSet t) (hμt : μ t ≠ ∞)
    (hpos : 0 < μ t) :
    ∃ u : Lp ℂ 2 μ, ‖u‖ = 1 ∧
      (∀ᵐ x ∂μ, x ∈ t → u x = (RCLike.ofReal ((μ t).toReal ^ (-1 / 2 : ℝ)) : ℂ)) ∧
      (∀ᵐ x ∂μ, x ∉ t → u x = 0) := by
  have hsmul := Lp.coeFn_smul ((RCLike.ofReal ((μ t).toReal ^ (-1 / 2 : ℝ)) : ℂ))
    (indicatorConstLp 2 ht hμt (1 : ℂ))
  refine ⟨(RCLike.ofReal ((μ t).toReal ^ (-1 / 2 : ℝ)) : ℂ) • indicatorConstLp 2 ht hμt (1 : ℂ),
    ?_, ?_, ?_⟩
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      norm_indicatorConstLp (by simp) (by simp), norm_one, one_mul, measureReal_def,
      ← Real.rpow_add (ENNReal.toReal_pos hpos.ne' hμt)]
    norm_num
  · filter_upwards [hsmul, indicatorConstLp_coeFn_mem (p := 2) (hs := ht) (hμs := hμt)
      (c := (1 : ℂ))] with x hx hmem hxt
    rw [hx, Pi.smul_apply, hmem hxt, smul_eq_mul, mul_one]
  · filter_upwards [hsmul, indicatorConstLp_coeFn_notMem (p := 2) (hs := ht) (hμs := hμt)
      (c := (1 : ℂ))] with x hx hmem hxt
    rw [hx, Pi.smul_apply, hmem hxt, smul_zero]

/-- For a `σ`-finite measure `μ`, every measurable set `s` with `0 < μ s` admits a unit vector of
`L²(μ)` that vanishes almost everywhere outside `s`. -/
private theorem exists_unit_vector_subset {s : Set α} (hs : MeasurableSet s) (hpos : 0 < μ s) :
    ∃ u : Lp ℂ 2 μ, ‖u‖ = 1 ∧ ∀ᵐ x ∂μ, x ∈ s ∨ u x = 0 := by
  obtain ⟨t, ht, hts, hpos_t, htop⟩ := Measure.exists_subset_measure_lt_top hs hpos
  obtain ⟨u, hu, -, hu0⟩ := exists_unit_vector ht htop.ne hpos_t
  exact ⟨u, hu, hu0.mono fun x hx => (em (x ∈ t)).imp (@hts x) hx⟩

/-- **Norm of an L² multiplication operator with measurable multiplier.** Let $\mu$ be a
$\sigma$-finite measure on a measurable space $\alpha$ and let $\varphi : \alpha \to \mathbb{C}$
be a measurable function in $L^\infty(\mu)$, with essential supremum norm $\|\varphi\|_\infty$.
Then the multiplication operator $M_\varphi$ on the complex space $L^2(\mu)$ has operator norm
$\|M_\varphi\| = \|\varphi\|_\infty$. -/
theorem norm_lpMulCLM_of_measurable {φ : α → ℂ} (hφ : MemLp φ ∞ μ)
    (hφm : Measurable φ) : ‖lpMulCLM φ hφ‖ = (eLpNorm φ ∞ μ).toReal := by
  refine le_antisymm (norm_lpMulCLM_le hφ) (le_of_forall_lt_imp_le_of_dense fun C hC => ?_)
  rcases lt_or_ge C 0 with hC0 | hC0
  · exact hC0.le.trans (norm_nonneg _)
  have hpos : 0 < μ {x | C < ‖φ x‖} := by
    refine pos_iff_ne_zero.2 fun h0 => hC.not_ge ?_
    rw [eLpNorm_exponent_top hφ.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hC0 (eLpNormEssSup_le_of_ae_bound
      (by simpa [ae_iff] using h0))
  obtain ⟨u, hu, hu0⟩ := exists_unit_vector_subset (measurableSet_lt measurable_const hφm.norm) hpos
  refine le_norm_lpMulCLM_of_ae_le hφ hC0 hu (hu0.mono fun x hx => ?_)
  rcases hx with hx | hx
  · exact mul_le_mul_of_nonneg_right (le_of_lt hx) (norm_nonneg _)
  · simp [hx]

/-- **Norm of a multiplication operator on L².** Let $\mu$ be a $\sigma$-finite measure on a
measurable space $\alpha$ and let $\varphi : \alpha \to \mathbb{C}$ be in $L^\infty(\mu)$, with
essential supremum norm $\|\varphi\|_\infty$. Then the multiplication operator $M_\varphi$ on the
complex space $L^2(\mu)$ has operator norm $\|M_\varphi\| = \|\varphi\|_\infty$. -/
theorem norm_lpMulCLM {φ : α → ℂ} (hφ : MemLp φ ∞ μ) :
    ‖lpMulCLM φ hφ‖ = (eLpNorm φ ∞ μ).toReal := by
  obtain ⟨ψ, hψmeas, hψae, hψ⟩ := exists_measurable_memLp hφ
  rw [lpMulCLM_congr_ae hψae hφ hψ, eLpNorm_congr_ae hψae]
  exact norm_lpMulCLM_of_measurable hψ hψmeas

/-- **Spectrum of an L² multiplication operator with measurable multiplier.** Let $\mu$ be a
$\sigma$-finite measure on a measurable space $\alpha$ and let $\varphi : \alpha \to \mathbb{C}$
be a measurable function in $L^\infty(\mu)$. Then the spectrum of the multiplication operator
$M_\varphi$, as an element of the complex algebra of bounded operators on $L^2(\mu)$, equals the
essential range of $\varphi$ with respect to $\mu$. -/
theorem spectrum_lpMulCLM_of_measurable {φ : α → ℂ} (hφ : MemLp φ ∞ μ)
    (hφm : Measurable φ) : spectrum ℂ (lpMulCLM φ hφ) = essentialRange φ μ := by
  ext z
  have hzφ : MemLp (fun x => z - φ x) ∞ μ := (memLp_top_const z).sub hφ
  rw [spectrum.mem_iff, algebraMap_sub_lpMulCLM hφ z hzφ]
  refine ⟨fun hz => ?_, fun hze hUnit => ?_⟩
  · by_contra hze
    obtain ⟨ε, hε, hε0⟩ := not_mem_essentialRange_iff.1 hze
    have hle : ∀ᵐ x ∂μ, ε ≤ ‖z - φ x‖ := by
      simpa [ae_iff, Set.preimage, dist_eq_norm, norm_sub_rev] using hε0
    have hne : ∀ᵐ x ∂μ, z - φ x ≠ 0 := hle.mono fun x hx => norm_pos_iff.1 (hε.trans_le hx)
    have hψ : MemLp (fun x => (z - φ x)⁻¹) ∞ μ := memLp_top_of_bound
      (measurable_const.sub hφm).inv.aestronglyMeasurable ε⁻¹
      (hle.mono fun x hx => by rw [norm_inv]; gcongr)
    have h1 : (fun x => (z - φ x) * (z - φ x)⁻¹) =ᵐ[μ] fun _ => 1 :=
      hne.mono fun x hx => mul_inv_cancel₀ hx
    have h2 : (fun x => (z - φ x)⁻¹ * (z - φ x)) =ᵐ[μ] fun _ => 1 :=
      hne.mono fun x hx => inv_mul_cancel₀ hx
    have h1' := (memLp_top_const (μ := μ) (1 : ℂ)).ae_eq h1.symm
    have h2' := (memLp_top_const (μ := μ) (1 : ℂ)).ae_eq h2.symm
    exact hz ⟨⟨lpMulCLM _ hzφ, lpMulCLM _ hψ,
      by rw [← lpMulCLM_mul hzφ hψ h1', lpMulCLM_congr_ae h1 h1' (memLp_top_const 1), lpMulCLM_one],
      by rw [← lpMulCLM_mul hψ hzφ h2', lpMulCLM_congr_ae h2 h2' (memLp_top_const 1),
        lpMulCLM_one]⟩, rfl⟩
  · obtain ⟨S, hS⟩ := hUnit.exists_left_inv
    -- unit vectors supported on preimages of small balls contradict the bounded left inverse `S`
    have hbound (ε : ℝ) (hε : 0 < ε) : 1 ≤ ‖S‖ * ε := by
      obtain ⟨u, hu, hu0⟩ := exists_unit_vector_subset (hφm measurableSet_ball) (hze ε hε)
      have hMu := norm_lpMulCLM_apply_le_of_ae_support hzφ u (C := ε) (hu0.mono fun x hx =>
        hx.imp_left fun hx => by
          rw [← dist_eq_norm, dist_comm]
          exact le_of_lt hx)
      rw [hu, mul_one] at hMu
      have hSu : S (lpMulCLM _ hzφ u) = u := DFunLike.congr_fun hS u
      calc 1 = ‖S (lpMulCLM _ hzφ u)‖ := by rw [hSu, hu]
        _ ≤ ‖S‖ * ‖lpMulCLM _ hzφ u‖ := S.le_opNorm _
        _ ≤ ‖S‖ * ε := by gcongr
    have h := hbound (‖S‖ + 1)⁻¹ (by positivity)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h
    linarith

/-- **Spectrum of a multiplication operator on L².** Let $\mu$ be a $\sigma$-finite measure on a
measurable space $\alpha$ and let $\varphi : \alpha \to \mathbb{C}$ be in $L^\infty(\mu)$. Then the
spectrum of the multiplication operator $M_\varphi$, as an element of the complex algebra of
bounded operators on $L^2(\mu)$, equals the essential range of $\varphi$ with respect to $\mu$. -/
theorem spectrum_lpMulCLM {φ : α → ℂ} (hφ : MemLp φ ∞ μ) :
    spectrum ℂ (lpMulCLM φ hφ) = essentialRange φ μ := by
  obtain ⟨ψ, hψmeas, hψae, hψ⟩ := exists_measurable_memLp hφ
  rw [lpMulCLM_congr_ae hψae hφ hψ, essentialRange_congr_ae hψae]
  exact spectrum_lpMulCLM_of_measurable hψ hψmeas

/-- **Eigenvalues of a multiplication operator on $L^2$, measurable multiplier.** Let $\mu$ be a
$\sigma$-finite measure on a measurable space $\alpha$, let $\varphi : \alpha \to \mathbb{C}$ be
measurable and in $L^\infty(\mu)$, and let $M_\varphi$ be the multiplication operator
$f \mapsto \varphi f$ on $L^2(\mu)$. Then $z \in \mathbb{C}$ is an eigenvalue of $M_\varphi$ if and
only if $\mu(\{x \in \alpha : \varphi(x) = z\}) > 0$. -/
theorem hasEigenvalue_lpMulCLM_iff_of_measurable {φ : α → ℂ} (hφ : MemLp φ ∞ μ)
    (hφm : Measurable φ) (z : ℂ) :
    Module.End.HasEigenvalue (lpMulCLM φ hφ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) z ↔
      0 < μ {x | φ x = z} := by
  constructor
  · intro hz
    obtain ⟨v, hv_mem, hv0⟩ := hz.exists_hasEigenvector
    refine pos_iff_ne_zero.2 fun h0 => hv0 ((Lp.eq_zero_iff_ae_eq_zero).2 ?_)
    have hveq : lpMulCLM φ hφ v = z • v := Module.End.mem_eigenspace_iff.1 hv_mem
    have hne : ∀ᵐ x ∂μ, φ x ≠ z := by simpa [ae_iff] using h0
    have h1 := lpMulCLM_apply hφ v
    rw [hveq] at h1
    filter_upwards [h1, Lp.coeFn_smul z v, hne] with x h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul] at h2
    exact (mul_eq_mul_right_iff.1 h2).resolve_left h3
  · intro hpos
    obtain ⟨u, hu, hu0⟩ := exists_unit_vector_subset (hφm (measurableSet_singleton z)) hpos
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := u)
      ⟨Module.End.mem_eigenspace_iff.2 (Lp.ext ?_), fun h => by simp [h] at hu⟩
    filter_upwards [lpMulCLM_apply hφ u, Lp.coeFn_smul z u, hu0] with x h1 h2 h3
    refine h1.trans (Eq.trans ?_ h2.symm)
    rcases h3 with h3 | h3
    · rw [show φ x = z from h3, Pi.smul_apply, smul_eq_mul]
    · simp [h3]

/-- **Eigenvalues of a multiplication operator on $L^2$.** Let $\mu$ be a $\sigma$-finite measure
on a measurable space $\alpha$, let $\varphi : \alpha \to \mathbb{C}$ be in $L^\infty(\mu)$, and let
$M_\varphi$ be the multiplication operator $f \mapsto \varphi f$ on $L^2(\mu)$. Then
$z \in \mathbb{C}$ is an eigenvalue of $M_\varphi$ if and only if
$\mu(\{x \in \alpha : \varphi(x) = z\}) > 0$. -/
theorem hasEigenvalue_lpMulCLM_iff {φ : α → ℂ} (hφ : MemLp φ ∞ μ) (z : ℂ) :
    Module.End.HasEigenvalue (lpMulCLM φ hφ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ) z ↔
      0 < μ {x | φ x = z} := by
  obtain ⟨ψ, hψmeas, hψae, hψ⟩ := exists_measurable_memLp hφ
  rw [lpMulCLM_congr_ae hψae hφ hψ, hasEigenvalue_lpMulCLM_iff_of_measurable hψ hψmeas,
    measure_congr (s := {x | φ x = z}) (t := {x | ψ x = z})
      (eventuallyEqSet_iff.2 (hψae.mono fun x hx => by simp [hx]))]

end MathlibExt.Analysis.FunctionalAnalysis.LpMultiplicationOperator
