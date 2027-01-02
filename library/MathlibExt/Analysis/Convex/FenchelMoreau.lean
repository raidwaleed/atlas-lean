/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Constructions

@[expose] public section

namespace MathlibExt.Analysis.Convex.FenchelMoreau

/-!
# Fenchel conjugates and the Fenchel–Moreau theorem

This module defines the Fenchel conjugate and biconjugate of a function `f : E → EReal` on a
real vector space with a topology. It proves the Fenchel–Moreau theorem: on a locally convex
real topological vector space, not necessarily Hausdorff, `f` equals its biconjugate if it is
lower semicontinuous, never `⊥`, not identically `⊤`, and has a convex epigraph
`{(x, r) : E × ℝ | f x ≤ r}`.

Lower semicontinuity makes the epigraph closed, so a continuous linear functional on `E × ℝ`
strictly separates it from any point `(x₀, a)` with `a < f x₀`. If its coefficient on the `ℝ`
coordinate is nonzero, scaling it gives an affine function below the epigraph that is at least
`a` at `x₀`. If that coefficient is zero, a large enough nonnegative multiple of the functional
is added to an affine function below the epigraph, obtained by separating a point below a finite
value of `f`.

References: Werner Fenchel, *Convex Cones, Sets, and Functions: From Notes
by D. W. Blackett of Lectures at Princeton University, 1951*, Princeton
University Department of Mathematics, 1953, Open Library OL1430688W; and
Jean-Jacques Moreau, "Fonctions convexes duales et points proximaux,"
C. R. Acad. Sci. Paris 255 (1962), 2897–2899, zbMATH 0118.10502.
-/

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E]

/-- **Fenchel conjugate.** Let $E$ be a real vector space with a topology and let
$f : E \to [-\infty, \infty]$. The Fenchel conjugate of $f$ at a continuous linear functional
$L : E \to \mathbb{R}$ is the extended real number $f^*(L) = \sup_{y \in E} \big(L(y) - f(y)\big)$.
-/
noncomputable def fenchelConj (f : E → EReal) (L : E →L[ℝ] ℝ) : EReal :=
  ⨆ y : E, (((L y : ℝ)) : EReal) - f y

/-- **Fenchel biconjugate.** Let $E$ be a real vector space with a topology and let
$f : E \to [-\infty, \infty]$. The biconjugate of $f$ at $x \in E$ is the extended real number
$f^{**}(x) = \sup_L \big(L(x) - f^*(L)\big)$, where $L$ ranges over the continuous linear
functionals $E \to \mathbb{R}$ and $f^*$ is the Fenchel conjugate of $f$. -/
noncomputable def fenchelBiconj (f : E → EReal) (x : E) : EReal :=
  ⨆ L : E →L[ℝ] ℝ, (((L x : ℝ)) : EReal) - fenchelConj f L

omit [AddCommGroup E] [Module ℝ E] [T2Space E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] in
/-- **Lower semicontinuous functions have closed epigraphs.** Let $E$ be a topological space and
let $f : E \to [-\infty, \infty]$ be lower semicontinuous. Then the set
$\{(x, r) \in E \times \mathbb{R} : f(x) \le r\}$ is closed in $E \times \mathbb{R}$. -/
theorem isClosed_epi_real (f : E → EReal) (hf_lsc : LowerSemicontinuous f) :
    IsClosed {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  hf_lsc.isClosed_epigraph.preimage
    (continuous_fst.prodMk (EReal.continuous_coe_iff.mpr continuous_snd))

omit [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] in
/-- **The biconjugate lies below the function.** Let $E$ be a real vector space with a topology
and let $f : E \to [-\infty, \infty]$ never take the value $-\infty$. Then $f^{**}(x) \le f(x)$
for every $x \in E$, where $f^{**}$ is the Fenchel biconjugate of $f$.

This is the easy direction of the Fenchel–Moreau theorem. -/
theorem biconj_le (f : E → EReal) (hf_not_bot : ∀ x, f x ≠ ⊥) (x : E) :
    fenchelBiconj f x ≤ f x := by
  refine iSup_le fun L => ?_
  by_cases hfx : f x = ⊤
  · exact hfx ▸ le_top
  · refine EReal.sub_le_of_le_add ?_
    rw [add_comm]
    exact (EReal.sub_le_iff_le_add (Or.inl (hf_not_bot x)) (Or.inl hfx)).1
      (le_iSup (fun y => ((L y : ℝ) : EReal) - f y) x)

omit [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] in
/-- Let `f` never be `⊥`. If the affine function `y ↦ L y - b` is at most `s` at every epigraph
point `(y, s)`, then it is at most the biconjugate of `f` at every `x`. -/
private lemma le_biconj {f : E → EReal} (hf_not_bot : ∀ x, f x ≠ ⊥) {L : E →L[ℝ] ℝ} {b : ℝ}
    (h : ∀ (y : E) (s : ℝ), f y ≤ s → L y - s ≤ b) (x : E) :
    ((L x - b : ℝ) : EReal) ≤ fenchelBiconj f x := by
  rw [EReal.coe_sub]
  refine le_iSup_of_le L (EReal.sub_le_sub le_rfl (iSup_le fun y => ?_))
  by_cases hy : f y = ⊤
  · simp [hy]
  · rw [← EReal.coe_toReal hy (hf_not_bot y)]
    exact_mod_cast h y _ (EReal.coe_toReal hy (hf_not_bot y)).ge

omit [T2Space E] in
/-- Let `f` be a lower semicontinuous function with convex epigraph on a locally convex real
topological vector space, with `f x₁ ≤ μ₁` for a real `μ₁`, and let `a < f x₀` with `a` real.
Then there are a continuous linear functional `L` on `E` and reals `c ≤ 0` and `u` such that
`(y, s) ↦ L y + s * c` is less than `u` on the epigraph and greater than `u` at `(x₀, a)`. -/
private lemma separate_epi {f : E → EReal}
    (hf_convex : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) {x₁ : E} {μ₁ : ℝ} (hx₁ : f x₁ ≤ μ₁)
    {x₀ : E} {a : ℝ} (ha : (a : EReal) < f x₀) :
    ∃ (L : E →L[ℝ] ℝ) (c u : ℝ), c ≤ 0
      ∧ (∀ (y : E) (s : ℝ), f y ≤ (s : EReal) → L y + s * c < u)
      ∧ u < L x₀ + a * c := by
  obtain ⟨φ, u, hφ, hpt⟩ := geometric_hahn_banach_closed_point
    hf_convex (isClosed_epi_real f hf_lsc) (x := (x₀, a)) (not_le.2 ha)
  have hd (y : E) (s : ℝ) : φ (y, s) = φ.comp (.inl ℝ E ℝ) y + s * φ (0, 1) := by
    rw [← smul_eq_mul, ← map_smul]
    simp [← map_add]
  have hsep (y : E) (s : ℝ) (hs : f y ≤ s) := hd y s ▸ hφ (y, s) hs
  refine ⟨_, _, u, not_lt.1 fun hc => ?_, hsep, hd x₀ a ▸ hpt⟩
  have h := hsep x₁ (max μ₁ ((u - φ.comp (.inl ℝ E ℝ) x₁) / φ (0, 1)))
    (hx₁.trans (EReal.coe_le_coe_iff.2 (le_max_left _ _)))
  have := (div_le_iff₀ hc).1 (le_max_right μ₁ ((u - φ.comp (.inl ℝ E ℝ) x₁) / φ (0, 1)))
  linarith

omit [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E] in
/-- Suppose that `c < 0`, that `L y + s * c < u` at every epigraph point `(y, s)`, and that
`u < L x₀ + a * c`. Then some affine function `y ↦ M y - b`, with `M` a continuous linear
functional, is at most `s` at every epigraph point `(y, s)` and at least `a` at `x₀`. -/
private lemma exists_affine_of_sep {f : E → EReal} {x₀ : E} {a c u : ℝ} {L : E →L[ℝ] ℝ}
    (hc : c < 0) (hsep : ∀ (y : E) (s : ℝ), f y ≤ (s : EReal) → L y + s * c < u)
    (hpt : u < L x₀ + a * c) :
    ∃ (M : E →L[ℝ] ℝ) (b : ℝ), (∀ (y : E) (s : ℝ), f y ≤ s → M y - s ≤ b) ∧ a ≤ M x₀ - b := by
  refine ⟨(-c)⁻¹ • L, (-c)⁻¹ * u, fun y s hs => ?_, ?_⟩ <;>
    simp only [smul_apply, smul_eq_mul, ← mul_sub]
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', ← mul_sub, inv_mul_le_iff₀ (neg_pos.2 hc)]
    linarith [hsep y s hs]
  · rw [le_inv_mul_iff₀ (neg_pos.2 hc)]
    linarith

omit [T2Space E] in
/-- Let `f` be a lower semicontinuous function with convex epigraph on a locally convex real
topological vector space, never `⊥` and not identically `⊤`. Then every real `a < f x₀` is at
most the biconjugate of `f` at `x₀`. If the coefficient `c` in `separate_epi` is zero, a large
enough nonnegative multiple of `L` is added to an affine function below the epigraph. -/
private lemma coe_le_fenchelBiconj {f : E → EReal}
    (hf_convex : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f)
    (hf_not_top : ∃ x, f x ≠ ⊤)
    (hf_not_bot : ∀ x, f x ≠ ⊥)
    {x₀ : E} {a : ℝ} (ha : (a : EReal) < f x₀) : (a : EReal) ≤ fenchelBiconj f x₀ := by
  obtain ⟨x₁, hx₁⟩ := hf_not_top
  have hμ := EReal.coe_toReal hx₁ (hf_not_bot x₁)
  set μ₁ := (f x₁).toReal
  obtain ⟨L, c, u, hc, hsep, hpt⟩ := separate_epi hf_convex hf_lsc hμ.ge ha
  rcases hc.lt_or_eq with hc | rfl
  · obtain ⟨M, b, hM, hb⟩ := exists_affine_of_sep hc hsep hpt
    exact (EReal.coe_le_coe_iff.2 hb).trans (le_biconj hf_not_bot hM x₀)
  · have ha₁ : ((μ₁ - 1 : ℝ) : EReal) < f x₁ := by
      rw [← hμ]
      exact_mod_cast sub_one_lt μ₁
    obtain ⟨L₁, c₁, u₁, -, hsep₁, hpt₁⟩ := separate_epi hf_convex hf_lsc hμ.ge ha₁
    obtain ⟨M, b, hM, -⟩ := exists_affine_of_sep (by linarith [hsep₁ x₁ μ₁ hμ.ge]) hsep₁ hpt₁
    simp only [mul_zero, add_zero] at hsep hpt
    set t := max 0 ((a - M x₀ + b) / (L x₀ - u))
    have ht := (div_le_iff₀ (sub_pos.2 hpt)).1 (le_max_right 0 ((a - M x₀ + b) / (L x₀ - u)))
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) (le_biconj hf_not_bot
      (L := t • L + M) (b := t * u + b) (fun y s hs => ?_) x₀)
    · simp only [add_apply, smul_apply, smul_eq_mul]
      linarith
    · simp only [add_apply, smul_apply, smul_eq_mul]
      linarith [hM y s hs, mul_le_mul_of_nonneg_left (hsep y s hs).le (le_max_left 0 _ : 0 ≤ t)]

omit [T2Space E] in
/-- **Fenchel–Moreau theorem.** Let $E$ be a locally convex real topological vector space, not
necessarily Hausdorff. Let $f : E \to [-\infty, \infty]$ be lower semicontinuous, never equal to
$-\infty$, not identically $+\infty$, and convex in the sense that the set
$\{(x, r) \in E \times \mathbb{R} : f(x) \le r\}$ is convex. Then for every $x \in E$,
$f(x) = \sup_L \big(L(x) - \sup_{y \in E} (L(y) - f(y))\big)$, where $L$ ranges over the
continuous linear functionals $E \to \mathbb{R}$; that is, $f$ equals its Fenchel biconjugate.

Source: Werner Fenchel, *Convex Cones, Sets, and Functions: From Notes
by D. W. Blackett of Lectures at Princeton University, 1951*, Princeton
University Department of Mathematics, 1953, Open Library OL1430688W; and
Jean-Jacques Moreau, "Fonctions convexes duales et points proximaux,"
C. R. Acad. Sci. Paris 255 (1962), 2897–2899, zbMATH 0118.10502. -/
theorem fenchel_moreau
    {f : E → EReal}
    (hf_convex : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f)
    (hf_not_top : ∃ x, f x ≠ ⊤)
    (hf_not_bot : ∀ x, f x ≠ ⊥) :
    ∀ x : E,
      f x = ⨆ (L : E →L[ℝ] ℝ),
        (((L x : ℝ) : EReal) - (⨆ y : E, ((L y : ℝ) : EReal) - f y)) :=
  fun x => le_antisymm (EReal.ge_of_forall_gt_iff_ge.mp fun _ ha =>
    coe_le_fenchelBiconj hf_convex hf_lsc hf_not_top hf_not_bot ha) (biconj_le f hf_not_bot x)

end MathlibExt.Analysis.Convex.FenchelMoreau
