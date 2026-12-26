/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
AMR-022-2035: if `Γ` is a continuum receding to infinity, then
`limsup_{z → ∞ on Γ} log |f z| / log M(|z|) ≥ -A` for an absolute
constant `A`. Is `A = 1`?

Here `f` is entire (ambient context from Hayman) and `M(r)` is the
maximum modulus on the circle of radius `r`.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import MathlibExt.Analysis.Complex.Wiman
import MathlibExt.Analysis.ContinuumLimsupConstant.Propagation

@[expose] public section

namespace MathlibExt.Analysis.ContinuumLimsupConstantWanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-2035`), CC BY 4.0. -/
open Filter

/-- **Entire functions.** A function $f : \mathbb{C} \to \mathbb{C}$ is entire when it is complex
differentiable at every point of $\mathbb{C}$.

Source: the problem record gives $f$ entire only as ambient context from Hayman; it is taken here
as an explicit hypothesis. -/
def Entire (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f Set.univ

/- Maximum modulus `M(r)` is MathlibExt's `Complex.wimanMaximumModulus`,
the supremum of `‖f‖` on the sphere of radius `|r|`. -/
/-- **Continua receding to infinity.** A set $\Gamma \subseteq \mathbb{C}$ is a continuum receding
to infinity when it is closed, connected and unbounded.

Here a continuum is read as a closed connected set and receding to infinity as unbounded;
compactness is not required, since an unbounded set is never compact. -/
def RecedesToInf (Γ : Set ℂ) : Prop :=
  IsClosed Γ ∧ IsConnected Γ ∧ ¬Bornology.IsBounded Γ

/-- **Ratio of $\log |f|$ to the logarithm of the maximum modulus.** For a function
$f : \mathbb{C} \to \mathbb{C}$ and a point $z \in \mathbb{C}$, this is the extended real number
equal to $-\infty$ if $f(z) = 0$, and otherwise to the real number
$\log |f(z)| / \log M(f, |z|)$, where $M(f, r)$ is the Wiman maximum modulus of $f$, $\log 0$ is
taken to be $0$, and division by $0$ gives $0$. -/
noncomputable def Ratio (f : ℂ → ℂ) (z : ℂ) : EReal :=
  if f z = 0 then (⊥ : EReal)
  else ((Real.log ‖f z‖ / Real.log (Complex.wimanMaximumModulus f ‖z‖) : ℝ) : EReal)

/-- **Lower bound $-1$ for the log-modulus ratio along continua.** Write $M(f, r)$ for the Wiman
maximum modulus of a function $f : \mathbb{C} \to \mathbb{C}$ at radius $r$. This is the statement
that for every entire, transcendental function $f$ and every continuum $\Gamma$ receding to
infinity (a closed, connected, unbounded subset of $\mathbb{C}$), the limit superior, as
$|z| \to \infty$ with $z \in \Gamma$, of the extended real ratio $\log |f(z)| / \log M(f, |z|)$
is at least $-1$. Here the ratio is taken to be $-\infty$ where $f(z) = 0$, and $0$ where
$f(z) \ne 0$ and $\log M(f, |z|) = 0$.

Transcendence is the standing hypothesis of Hayman's problem; without it the zero function would
be a counterexample, its ratio being constantly $-\infty$.

Source: problem record AMR-022-2035. -/
noncomputable def conjecture : Prop :=
  ∀ f : ℂ → ℂ, Entire f → Complex.IsTranscendental f →
    ∀ Γ : Set ℂ, RecedesToInf Γ →
    (-1 : EReal) ≤ Filter.limsup (Ratio f) (Filter.cocompact ℂ ⊓ 𝓟 Γ)

private lemma eventual_bound {f g : ℂ → ℂ} {Γ : Set ℂ} {y : ℝ}
    (hf : Differentiable ℂ f) (ht : Complex.IsTranscendental f) (hg : Differentiable ℂ g)
    (hgt : Complex.IsTranscendental g) (hy : y < -1)
    (hle : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖g z‖ ≤ ‖f z‖ ∧
      Complex.wimanMaximumModulus g ‖z‖ ≤ Complex.wimanMaximumModulus f ‖z‖)
    (h : ∀ᶠ z in cocompact ℂ, z ∈ Γ → Ratio f z < y) :
    ∀ᶠ z in cocompact ℂ, z ∈ Γ → ‖g z‖ < Real.exp (y * Band.height g (Real.log ‖z‖)) := by
  have hn : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
  filter_upwards [h, hn.eventually_ge_atTop 1,
    ((Band.modulus_tendsto hf ht).comp hn).eventually (eventually_gt_atTop 1),
    ((Band.modulus_tendsto hg hgt).comp hn).eventually (eventually_gt_atTop 0)]
    with z hz hnorm hM hm
  intro hΓ
  obtain ⟨hgz, hgf⟩ := hle z hnorm
  refine hgz.trans_lt ?_
  by_cases hzero : f z = 0
  · rw [hzero, norm_zero]
    exact Real.exp_pos _
  simp only [Function.comp_apply] at hM hm
  have hr := hz hΓ
  rw [Ratio, ite_eq_right hzero, EReal.coe_lt_coe_iff, div_lt_iff₀ (Real.log_pos hM)] at hr
  rw [Band.height, HadamardConvexityEqualityWanted.logMaxModulus,
    Real.exp_log (zero_lt_one.trans_le hnorm),
    ← Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hzero)]
  exact hr.trans_le (mul_le_mul_of_nonpos_left (Real.log_le_log hm hgf) (by linarith))

/--
**Hayman–Kjellberg theorem on continua receding to infinity.** Write $M(f, r)$ for the Wiman
maximum modulus of a function $f : \mathbb{C} \to \mathbb{C}$ at radius $r$. For every entire,
transcendental function $f$ and every closed, connected, unbounded set
$\Gamma \subseteq \mathbb{C}$, the limit superior, as $|z| \to \infty$ with $z \in \Gamma$, of the
extended real ratio $\log |f(z)| / \log M(f, |z|)$ is at least $-1$. Here the ratio is taken to
be $-\infty$ where $f(z) = 0$, and $0$ where $f(z) \ne 0$ and $\log M(f, |z|) = 0$.

Hayman and Kjellberg (Studies in Pure Mathematics, Birkhauser 1983) proved that for entire $f$ and
every $K > 1$ all components of $\{z : \log |f(z)| + K \log M(f, |z|) < 0\}$ are bounded, so the
absolute constant in Hayman–Lingham Problem 2.35 is $A = 1$.

Source: A. Eremenko and J. K. Langley, Meromorphic functions of one complex
variable. A survey, arXiv:0801.0692 (2008), https://arxiv.org/abs/0801.0692; Walter K. Hayman
and Eleanor F. Lingham, Research Problems in Function Theory (New Edition), arXiv:1809.07200v2
(2018), https://arxiv.org/abs/1809.07200. Moved from
`OpenConjectures/Analysis/ContinuumLimsupConstant`.
-/
public theorem conjecture_holds : conjecture := by
  intro f hf ht Γ hΓ
  by_contra! h
  obtain ⟨y, hy, hy'⟩ := EReal.exists_between_coe_real h
  have hy₁ : y < -1 := EReal.coe_lt_coe_iff.mp (by simpa using hy')
  have hd := differentiableOn_univ.mp hf
  obtain ⟨g, hg, hgt, h0, hle⟩ := Band.remove_zero hd ht
  have hev := eventual_bound hd ht hg hgt hy₁ hle
    (eventually_inf_principal.mp (eventually_lt_of_limsup_lt hy))
  obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hev (0 : ℂ)
  obtain ⟨p, hp⟩ := hΓ.2.1.nonempty
  obtain ⟨Q, hQ⟩ := (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (max R ‖p‖))).exists
  obtain ⟨hQ₁, hQ₂⟩ := max_lt_iff.mp hQ
  apply Band.no_low hg hgt h0 (by linarith : 1 < -y) hΓ.2.1.isPreconnected hΓ.2.2
    (Q := Q) ⟨p, hp, hQ₂⟩
  intro z hz hn
  have hmem : z ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := by
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    exact hQ₁.trans_le hn
  rw [neg_neg]
  exact hR hmem hz

end MathlibExt.Analysis.ContinuumLimsupConstantWanted
