/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Physics.ProbabilityCurrentContinuity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fin.VecNotation

import all MathlibExt.Physics.ProbabilityCurrentContinuity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gauge covariance of the Schrödinger equation

This module proves Feynman's (Vol. III, Ch. 21) gauge covariance of the time-dependent
Schrödinger equation for a charged particle of mass $m > 0$ and charge $q \in \mathbb{R}$ in
electromagnetic potentials $(\varphi, A)$ on $I \times U \subseteq \mathbb{R} \times \mathbb{R}^d$.

Under the local $U(1)$ gauge transformation with gauge function
$\chi : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$,
$$
g = e^{i q \chi / \hbar}, \qquad
A' = A + \nabla \chi, \qquad
\varphi' = \varphi - \partial_t \chi, \qquad
\psi' = g \psi,
$$
we establish:

1. Covariance of the kinetic momentum: $D' \psi' = g\, D \psi$, where $D = -i\hbar \nabla - q A$.
2. Equivalence of the Schrödinger equations: $\psi$ solves
   $i\hbar \partial_t \psi = (2m)^{-1} D \cdot D \psi + q \varphi \psi$ on $I \times U$ if and only
   if $\psi'$ solves the corresponding equation with $(A', \varphi')$.
3. Invariance of the probability density $|\psi|^2$ and probability current
   $m^{-1} \operatorname{Re}(\bar{\psi}\, D \psi)$.
4. Preservation of the stated regularity of $(\varphi', A')$.
5. Invariance of the magnetic field $\nabla \times A$ when $d = 3$ (via Clairaut/Schwarz symmetry
   of continuous mixed second spatial partials).
6. Invariance of the electric field $-\nabla \varphi - \partial_t A$ in every dimension when
   $\chi \in C^2(I \times U)$.

## References

* R. P. Feynman, R. B. Leighton, and M. Sands, *The Feynman Lectures on Physics*, Vol. III,
  New Millennium Edition, California Institute of Technology, §§21-1–21-3.
-/

namespace WantedExt.Physics

open ProbabilityCurrentContinuity Set

section Helpers

private lemma hasDerivAt_shift_lineDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin d → ℝ) → E} {x u : Fin d → ℝ} {v : E} {s₀ : ℝ}
    (h : HasLineDerivAt ℝ f v (x + s₀ • u) u) :
    HasDerivAt (fun s : ℝ => f (x + s • u)) v s₀ := by
  have h0 : HasDerivAt (fun t : ℝ => f (x + s₀ • u + t • u)) v 0 := h
  have hs : HasDerivAt (fun s : ℝ => s - s₀) 1 s₀ := (hasDerivAt_id s₀).sub_const s₀
  have hcomp : HasDerivAt ((fun t : ℝ => f (x + s₀ • u + t • u)) ∘ fun s : ℝ => s - s₀)
      ((1 : ℝ) • v) s₀ :=
    HasDerivAt.scomp s₀ (by simpa [sub_self] using h0) hs
  rw [one_smul] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  dsimp only [Function.comp_apply]
  congr 1
  rw [add_assoc, ← add_smul, add_sub_cancel]

private lemma spatialPartial_comm_of_continuousOn {d : ℕ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {I : Set ℝ} (hI : IsOpen I)
    {χ : ℝ × (Fin d → ℝ) → ℝ}
    (hχSpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => χ (p.1, x)) (spatialPartial χ j p) p.2 (Pi.single j 1))
    (hχSpaceSpace : ∀ j k p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => spatialPartial χ k (p.1, x))
        (spatialPartial (spatialPartial χ k) j p) p.2 (Pi.single j 1))
    (hχSpaceSpaceCont : ∀ j k,
      ContinuousOn (spatialPartial (spatialPartial χ k) j) (I ×ˢ U))
    {p : ℝ × (Fin d → ℝ)} (hp : p ∈ I ×ˢ U) (j k : Fin d) :
    spatialPartial (spatialPartial χ k) j p = spatialPartial (spatialPartial χ j) k p := by
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hU p.2 hp.2
  have hmem : ∀ a b : ℝ, |a| < δ / 2 → |b| < δ / 2 →
      p.2 + a • Pi.single j (1 : ℝ) + b • Pi.single k (1 : ℝ) ∈ U := by
    intro a b ha hb
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : p.2 + a • Pi.single j (1 : ℝ) + b • Pi.single k (1 : ℝ) - p.2 =
        a • Pi.single j (1 : ℝ) + b • Pi.single k (1 : ℝ) := by abel
    rw [hsub]
    calc ‖a • (Pi.single j (1 : ℝ) : Fin d → ℝ) + b • (Pi.single k (1 : ℝ) : Fin d → ℝ)‖
        ≤ ‖a • (Pi.single j (1 : ℝ) : Fin d → ℝ)‖ +
          ‖b • (Pi.single k (1 : ℝ) : Fin d → ℝ)‖ := norm_add_le _ _
      _ = |a| * ‖(Pi.single j (1 : ℝ) : Fin d → ℝ)‖ +
          |b| * ‖(Pi.single k (1 : ℝ) : Fin d → ℝ)‖ := by
          simp [norm_smul, Real.norm_eq_abs]
      _ ≤ |a| * 1 + |b| * 1 := by
          have hj : ‖(Pi.single j (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by simp [Pi.norm_single]
          have hk : ‖(Pi.single k (1 : ℝ) : Fin d → ℝ)‖ ≤ 1 := by simp [Pi.norm_single]
          have ha0 : 0 ≤ |a| := abs_nonneg a
          have hb0 : 0 ≤ |b| := abs_nonneg b
          nlinarith
      _ < δ := by linarith
  have hmem_jk : ∀ a b : ℝ, |a| < δ / 2 → |b| < δ / 2 →
      (p.1, p.2 + a • Pi.single j (1 : ℝ) + b • Pi.single k (1 : ℝ)) ∈ I ×ˢ U :=
    fun a b ha hb => ⟨hp.1, hmem a b ha hb⟩
  have hcomm_add : ∀ a b : ℝ,
      p.2 + a • Pi.single j (1 : ℝ) + b • Pi.single k (1 : ℝ) =
        p.2 + b • Pi.single k (1 : ℝ) + a • Pi.single j (1 : ℝ) := fun a b => by abel
  -- For any `0 < h < δ / 2`, double MVT gives points in `(0, h)^2` where the mixed partials agree.
  have hstep : ∀ h : ℝ, 0 < h → h < δ / 2 →
      ∃ ξ₁ η₁ ξ₂ η₂ : ℝ,
        ξ₁ ∈ Ioo 0 h ∧ η₁ ∈ Ioo 0 h ∧ ξ₂ ∈ Ioo 0 h ∧ η₂ ∈ Ioo 0 h ∧
        spatialPartial (spatialPartial χ j) k
          (p.1, p.2 + ξ₁ • Pi.single j 1 + η₁ • Pi.single k 1) =
        spatialPartial (spatialPartial χ k) j
          (p.1, p.2 + ξ₂ • Pi.single j 1 + η₂ • Pi.single k 1) := by
    intro h hh hhδ
    have habs : ∀ s ∈ Icc 0 h, |s| < δ / 2 := fun s hs => by
      rw [abs_of_nonneg hs.1]; linarith [hs.2]
    have habs0 : |(0 : ℝ)| < δ / 2 := by simp; linarith
    have habsh : |h| < δ / 2 := by rw [abs_of_pos hh]; exact hhδ
    -- Path 1: differentiate in `j` first, then in `k`.
    let φ₁ : ℝ → ℝ := fun s =>
      χ (p.1, p.2 + s • Pi.single j 1 + h • Pi.single k 1) -
      χ (p.1, p.2 + s • Pi.single j 1)
    have hφ₁_deriv : ∀ s ∈ Icc 0 h,
        HasDerivAt φ₁
          (spatialPartial χ j (p.1, p.2 + s • Pi.single j 1 + h • Pi.single k 1) -
            spatialPartial χ j (p.1, p.2 + s • Pi.single j 1)) s := by
      intro s hs
      have h1 : HasDerivAt (fun t => χ (p.1, p.2 + h • Pi.single k 1 + t • Pi.single j 1))
          (spatialPartial χ j (p.1, p.2 + h • Pi.single k 1 + s • Pi.single j 1)) s :=
        hasDerivAt_shift_lineDeriv
          (hχSpace j (p.1, p.2 + h • Pi.single k 1 + s • Pi.single j 1)
            (by rw [← hcomm_add s h]; exact hmem_jk s h (habs s hs) habsh))
      have h1' : HasDerivAt (fun t => χ (p.1, p.2 + t • Pi.single j 1 + h • Pi.single k 1))
          (spatialPartial χ j (p.1, p.2 + s • Pi.single j 1 + h • Pi.single k 1)) s := by
        simpa only [hcomm_add] using h1
      have h2 : HasDerivAt (fun t => χ (p.1, p.2 + t • Pi.single j 1))
          (spatialPartial χ j (p.1, p.2 + s • Pi.single j 1)) s :=
        hasDerivAt_shift_lineDeriv
          (hχSpace j (p.1, p.2 + s • Pi.single j 1) (by
            have hm := hmem_jk s 0 (habs s hs) habs0
            simpa using hm))
      exact h1'.fun_sub h2
    obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope φ₁
      (fun s => spatialPartial χ j (p.1, p.2 + s • Pi.single j 1 + h • Pi.single k 1) -
        spatialPartial χ j (p.1, p.2 + s • Pi.single j 1)) hh
      (fun s hs => (hφ₁_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => hφ₁_deriv s (Ioo_subset_Icc_self hs))
    let ψ₁ : ℝ → ℝ := fun r =>
      spatialPartial χ j (p.1, p.2 + ξ₁ • Pi.single j 1 + r • Pi.single k 1)
    have hψ₁_deriv : ∀ r ∈ Icc 0 h,
        HasDerivAt ψ₁
          (spatialPartial (spatialPartial χ j) k
            (p.1, p.2 + ξ₁ • Pi.single j 1 + r • Pi.single k 1)) r := by
      intro r hr
      exact hasDerivAt_shift_lineDeriv
        (hχSpaceSpace k j _ (hmem_jk ξ₁ r (habs ξ₁ (Ioo_subset_Icc_self hξ₁)) (habs r hr)))
    obtain ⟨η₁, hη₁, hslope₁'⟩ := exists_hasDerivAt_eq_slope ψ₁
      (fun r => spatialPartial (spatialPartial χ j) k
        (p.1, p.2 + ξ₁ • Pi.single j 1 + r • Pi.single k 1)) hh
      (fun r hr => (hψ₁_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr => hψ₁_deriv r (Ioo_subset_Icc_self hr))
    -- Path 2: differentiate in `k` first, then in `j`.
    let φ₂ : ℝ → ℝ := fun r =>
      χ (p.1, p.2 + h • Pi.single j 1 + r • Pi.single k 1) -
      χ (p.1, p.2 + r • Pi.single k 1)
    have hφ₂_deriv : ∀ r ∈ Icc 0 h,
        HasDerivAt φ₂
          (spatialPartial χ k (p.1, p.2 + h • Pi.single j 1 + r • Pi.single k 1) -
            spatialPartial χ k (p.1, p.2 + r • Pi.single k 1)) r := by
      intro r hr
      have h1 : HasDerivAt (fun t => χ (p.1, p.2 + h • Pi.single j 1 + t • Pi.single k 1))
          (spatialPartial χ k (p.1, p.2 + h • Pi.single j 1 + r • Pi.single k 1)) r :=
        hasDerivAt_shift_lineDeriv (hχSpace k _ (hmem_jk h r habsh (habs r hr)))
      have h2 : HasDerivAt (fun t => χ (p.1, p.2 + t • Pi.single k 1))
          (spatialPartial χ k (p.1, p.2 + r • Pi.single k 1)) r :=
        hasDerivAt_shift_lineDeriv
          (hχSpace k (p.1, p.2 + r • Pi.single k 1) (by
            have hm := hmem_jk 0 r habs0 (habs r hr)
            simpa using hm))
      exact h1.fun_sub h2
    obtain ⟨η₂, hη₂, hslope₂⟩ := exists_hasDerivAt_eq_slope φ₂
      (fun r => spatialPartial χ k (p.1, p.2 + h • Pi.single j 1 + r • Pi.single k 1) -
        spatialPartial χ k (p.1, p.2 + r • Pi.single k 1)) hh
      (fun r hr => (hφ₂_deriv r hr).continuousAt.continuousWithinAt)
      (fun r hr => hφ₂_deriv r (Ioo_subset_Icc_self hr))
    let ψ₂ : ℝ → ℝ := fun s =>
      spatialPartial χ k (p.1, p.2 + s • Pi.single j 1 + η₂ • Pi.single k 1)
    have hψ₂_deriv : ∀ s ∈ Icc 0 h,
        HasDerivAt ψ₂
          (spatialPartial (spatialPartial χ k) j
            (p.1, p.2 + s • Pi.single j 1 + η₂ • Pi.single k 1)) s := by
      intro s hs
      have h1 : HasDerivAt
          (fun t => spatialPartial χ k (p.1, p.2 + η₂ • Pi.single k 1 + t • Pi.single j 1))
          (spatialPartial (spatialPartial χ k) j
            (p.1, p.2 + η₂ • Pi.single k 1 + s • Pi.single j 1)) s :=
        hasDerivAt_shift_lineDeriv
          (hχSpaceSpace j k (p.1, p.2 + η₂ • Pi.single k 1 + s • Pi.single j 1) (by
            rw [← hcomm_add s η₂]
            exact hmem_jk s η₂ (habs s hs) (habs η₂ (Ioo_subset_Icc_self hη₂))))
      simpa only [ψ₂, hcomm_add] using h1
    obtain ⟨ξ₂, hξ₂, hslope₂'⟩ := exists_hasDerivAt_eq_slope ψ₂
      (fun s => spatialPartial (spatialPartial χ k) j
        (p.1, p.2 + s • Pi.single j 1 + η₂ • Pi.single k 1)) hh
      (fun s hs => (hψ₂_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => hψ₂_deriv s (Ioo_subset_Icc_self hs))
    refine ⟨ξ₁, η₁, ξ₂, η₂, hξ₁, hη₁, hξ₂, hη₂, ?_⟩
    have hdiff : φ₁ h - φ₁ 0 = φ₂ h - φ₂ 0 := by
      simp only [φ₁, φ₂, zero_smul, add_zero]
      ring
    have hψ₁_val : ψ₁ h - ψ₁ 0 = (φ₁ h - φ₁ 0) / h := by
      simp only [ψ₁, zero_smul, add_zero]
      simpa [sub_zero] using hslope₁
    have hψ₂_val : ψ₂ h - ψ₂ 0 = (φ₂ h - φ₂ 0) / h := by
      simp only [ψ₂, zero_smul, add_zero]
      simpa [sub_zero] using hslope₂
    rw [hslope₁', hslope₂', sub_zero, hψ₁_val, hψ₂_val, hdiff]
  -- Pass to the limit along `h n = δ / (4 * (n + 1))`.
  have hseq : ∀ n : ℕ, ∃ q : ℝ × ℝ × ℝ × ℝ,
      q.1 ∈ Ioo 0 (δ / (4 * ((n : ℝ) + 1))) ∧
      q.2.1 ∈ Ioo 0 (δ / (4 * ((n : ℝ) + 1))) ∧
      q.2.2.1 ∈ Ioo 0 (δ / (4 * ((n : ℝ) + 1))) ∧
      q.2.2.2 ∈ Ioo 0 (δ / (4 * ((n : ℝ) + 1))) ∧
      spatialPartial (spatialPartial χ j) k
        (p.1, p.2 + q.1 • Pi.single j 1 + q.2.1 • Pi.single k 1) =
      spatialPartial (spatialPartial χ k) j
        (p.1, p.2 + q.2.2.1 • Pi.single j 1 + q.2.2.2 • Pi.single k 1) := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hh_pos : 0 < δ / (4 * ((n : ℝ) + 1)) := by positivity
    have hh_lt : δ / (4 * ((n : ℝ) + 1)) < δ / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    obtain ⟨ξ₁, η₁, ξ₂, η₂, h1, h2, h3, h4, heq⟩ := hstep _ hh_pos hh_lt
    exact ⟨(ξ₁, η₁, ξ₂, η₂), h1, h2, h3, h4, heq⟩
  choose seq h1 h2 h3 h4 heq using hseq
  have hbound_zero :
      Filter.Tendsto (fun n : ℕ => δ / (4 * ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have h1' : Filter.Tendsto (fun n : ℕ => (δ / 4) * ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := δ / 4)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    refine h1'.congr fun n => ?_
    field_simp
  have htendsto_zero : ∀ f : ℕ → ℝ, (∀ n : ℕ, f n ∈ Ioo 0 (δ / (4 * ((n : ℝ) + 1)))) →
      Filter.Tendsto f Filter.atTop (nhds 0) := fun f hf =>
    squeeze_zero (fun n => (hf n).1.le) (fun n => (hf n).2.le) hbound_zero
  have htendsto_pt : ∀ (a b : ℕ → ℝ),
      Filter.Tendsto a Filter.atTop (nhds 0) → Filter.Tendsto b Filter.atTop (nhds 0) →
      Filter.Tendsto (fun n => (p.1, p.2 + a n • Pi.single j (1 : ℝ) + b n • Pi.single k (1 : ℝ)))
        Filter.atTop (nhds p) := by
    intro a b ha hb
    have h2' : Filter.Tendsto
        (fun n => p.2 + a n • Pi.single j (1 : ℝ) + b n • Pi.single k (1 : ℝ))
        Filter.atTop (nhds p.2) := by
      simpa using ((tendsto_const_nhds (x := p.2)).add (ha.smul_const (Pi.single j (1 : ℝ)))).add
        (hb.smul_const (Pi.single k (1 : ℝ)))
    exact tendsto_const_nhds.prodMk_nhds h2'
  have hpt1 := htendsto_pt (fun n => (seq n).1) (fun n => (seq n).2.1)
    (htendsto_zero _ h1) (htendsto_zero _ h2)
  have hpt2 := htendsto_pt (fun n => (seq n).2.2.1) (fun n => (seq n).2.2.2)
    (htendsto_zero _ h3) (htendsto_zero _ h4)
  have hcont_jk : ContinuousAt (spatialPartial (spatialPartial χ j) k) p :=
    (hχSpaceSpaceCont k j).continuousAt ((hI.prod hU).mem_nhds hp)
  have hcont_kj : ContinuousAt (spatialPartial (spatialPartial χ k) j) p :=
    (hχSpaceSpaceCont j k).continuousAt ((hI.prod hU).mem_nhds hp)
  have hlim1 := hcont_jk.tendsto.comp hpt1
  have hlim2 := hcont_kj.tendsto.comp hpt2
  exact (tendsto_nhds_unique hlim1 (hlim2.congr fun n => (heq n).symm)).symm

private lemma spatialPartial_timePartial_comm_of_contDiffOn {d : ℕ}
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) {I : Set ℝ} (hI : IsOpen I)
    {χ : ℝ × (Fin d → ℝ) → ℝ} (hχC2 : ContDiffOn ℝ 2 χ (I ×ˢ U))
    {p : ℝ × (Fin d → ℝ)} (hp : p ∈ I ×ˢ U) (j : Fin d) :
    spatialPartial (timePartial χ) j p = timePartial (spatialPartial χ j) p := by
  have hOpen : IsOpen (I ×ˢ U) := hI.prod hU
  have hχ_at : ContDiffAt ℝ 2 χ p := hχC2.contDiffAt (hOpen.mem_nhds hp)
  have hsymm := hχ_at.isSymmSndFDerivAt (by norm_num)
  have htime_eq : ∀ q ∈ I ×ˢ U,
      timePartial χ q = fderiv ℝ χ q ((1 : ℝ), (0 : Fin d → ℝ)) := by
    intro q hq
    have hdiff : DifferentiableAt ℝ χ q :=
      (hχC2.contDiffAt (hOpen.mem_nhds hq)).differentiableAt (by norm_num)
    have hpath : HasDerivAt (fun t : ℝ => (t, q.2)) ((1 : ℝ), (0 : Fin d → ℝ)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    unfold timePartial
    exact (hdiff.hasFDerivAt.comp_hasDerivAt q.1 hpath).deriv
  have hspace_eq : ∀ q ∈ I ×ˢ U,
      spatialPartial χ j q = fderiv ℝ χ q ((0 : ℝ), Pi.single j (1 : ℝ)) := by
    intro q hq
    have hdiff : DifferentiableAt ℝ χ q :=
      (hχC2.contDiffAt (hOpen.mem_nhds hq)).differentiableAt (by norm_num)
    have hpath : HasDerivAt (fun s : ℝ => (q.1, q.2 + s • Pi.single j (1 : ℝ)))
        ((0 : ℝ), Pi.single j (1 : ℝ)) 0 := by
      have h2 : HasDerivAt (fun s : ℝ => q.2 + s • Pi.single j (1 : ℝ))
          (Pi.single j (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add q.2
      exact (hasDerivAt_const (0 : ℝ) q.1).prodMk h2
    have hdiff0 : HasFDerivAt χ (fderiv ℝ χ q) (q.1, q.2 + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
      simpa using hdiff.hasFDerivAt
    unfold spatialPartial lineDeriv
    exact (hdiff0.comp_hasDerivAt 0 hpath).deriv
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ χ) p :=
    (hχ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- `spatialPartial (timePartial χ) j p = fderiv ℝ (fderiv ℝ χ) p (0, e_j) (1, 0)`
  have hlhs : spatialPartial (timePartial χ) j p =
      fderiv ℝ (fderiv ℝ χ) p ((0 : ℝ), Pi.single j (1 : ℝ)) ((1 : ℝ), (0 : Fin d → ℝ)) := by
    have hpath : HasDerivAt (fun s : ℝ => (p.1, p.2 + s • Pi.single j (1 : ℝ)))
        ((0 : ℝ), Pi.single j (1 : ℝ)) 0 := by
      have h2 : HasDerivAt (fun s : ℝ => p.2 + s • Pi.single j (1 : ℝ))
          (Pi.single j (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add p.2
      exact (hasDerivAt_const (0 : ℝ) p.1).prodMk h2
    have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ χ (p.1, p.2 + s • Pi.single j (1 : ℝ))
        ((1 : ℝ), (0 : Fin d → ℝ)))
        (fderiv ℝ (fderiv ℝ χ) p ((0 : ℝ), Pi.single j (1 : ℝ)) ((1 : ℝ), (0 : Fin d → ℝ))) 0 := by
      have hfderiv_diff0 : HasFDerivAt (fderiv ℝ χ) (fderiv ℝ (fderiv ℝ χ) p)
          (p.1, p.2 + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
        simpa using hfderiv_diff.hasFDerivAt
      have hfd := hfderiv_diff0.comp_hasDerivAt 0 hpath
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).hasFDerivAt.comp_hasDerivAt
        0 hfd
    have hev : (fun s : ℝ => timePartial χ (p.1, p.2 + s • Pi.single j (1 : ℝ))) =ᶠ[nhds 0]
        (fun s : ℝ => fderiv ℝ χ (p.1, p.2 + s • Pi.single j (1 : ℝ))
          ((1 : ℝ), (0 : Fin d → ℝ))) := by
      have hcont : ContinuousAt (fun s : ℝ => (p.1, p.2 + s • Pi.single j (1 : ℝ))) 0 :=
        hpath.continuousAt
      have hmem0 : (fun s : ℝ => (p.1, p.2 + s • Pi.single j (1 : ℝ))) 0 ∈ I ×ˢ U := by
        simpa using hp
      exact (hcont.eventually (hOpen.mem_nhds hmem0)).mono fun s hs => htime_eq _ hs
    exact (h1.congr_of_eventuallyEq hev).deriv
  -- `timePartial (spatialPartial χ j) p = fderiv ℝ (fderiv ℝ χ) p (1, 0) (0, e_j)`
  have hrhs : timePartial (spatialPartial χ j) p =
      fderiv ℝ (fderiv ℝ χ) p ((1 : ℝ), (0 : Fin d → ℝ)) ((0 : ℝ), Pi.single j (1 : ℝ)) := by
    have hpath : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : Fin d → ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ χ (t, p.2) ((0 : ℝ), Pi.single j (1 : ℝ)))
        (fderiv ℝ (fderiv ℝ χ) p ((1 : ℝ), (0 : Fin d → ℝ)) ((0 : ℝ), Pi.single j (1 : ℝ)))
        p.1 := by
      have hfd := hfderiv_diff.hasFDerivAt.comp_hasDerivAt p.1 hpath
      let app := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (Pi.single j (1 : ℝ) : Fin d → ℝ))
      exact app.hasFDerivAt.comp_hasDerivAt p.1 hfd
    have hev : (fun t : ℝ => spatialPartial χ j (t, p.2)) =ᶠ[nhds p.1]
        (fun t : ℝ => fderiv ℝ χ (t, p.2) ((0 : ℝ), Pi.single j (1 : ℝ))) := by
      have hcont : ContinuousAt (fun t : ℝ => (t, p.2)) p.1 := hpath.continuousAt
      exact (hcont.eventually (hOpen.mem_nhds hp)).mono fun t ht => hspace_eq _ ht
    exact (h1.congr_of_eventuallyEq hev).deriv
  rw [hlhs, hrhs]
  exact hsymm ((0 : ℝ), Pi.single j (1 : ℝ)) ((1 : ℝ), (0 : Fin d → ℝ))

private lemma hasDerivAt_phase {f : ℝ → ℝ} {v t : ℝ} (ℏ q : ℝ) (hf : HasDerivAt f v t) :
    HasDerivAt (fun s => Complex.exp (Complex.I * ((q * f s / ℏ : ℝ) : ℂ)))
      (Complex.I * ((q * v / ℏ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((q * f t / ℏ : ℝ) : ℂ))) t := by
  have h1 : HasDerivAt (fun s => ((q * f s / ℏ : ℝ) : ℂ)) ((q * v / ℏ : ℝ) : ℂ) t :=
    ((hf.const_mul q).div_const ℏ).ofReal_comp
  have h2 : HasDerivAt (fun s => Complex.I * ((q * f s / ℏ : ℝ) : ℂ))
      (Complex.I * ((q * v / ℏ : ℝ) : ℂ)) t :=
    h1.const_mul Complex.I
  simpa [mul_comm] using h2.cexp

private lemma normSq_phase (θ : ℝ) : Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
  rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]

private lemma conj_mul_phase (θ : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
  rw [mul_comm, Complex.mul_conj, normSq_phase, Complex.ofReal_one]

end Helpers

set_option linter.unusedVariables false in
/-- **Gauge covariance of the Schrödinger equation.**
Let `d : ℕ`, `I` be an open time interval, `U ⊆ ℝᵈ` open, `m, ℏ > 0`, and `q ∈ ℝ`. The real
potentials `φ, A` are continuous with continuous first spatial partials of `A`. The fields
`ψ : ℝ × ℝᵈ → ℂ` and `χ : ℝ × ℝᵈ → ℝ` have continuous first time, first spatial and
second spatial partials on `I × U`; existence of these derivatives is required explicitly.
All derivatives are at fixed time or fixed position, using ambient extensions of the fields.
For `g = exp (i q χ / ℏ)`, `A' = A + ∇χ`, `φ' = φ - ∂ₜχ`, `ψ' = g ψ`, `D = -iℏ∇ - qA` and
`D' = -iℏ∇ - qA'`, on `I × U`: the kinetic momentum is covariant, `D'ψ' = g Dψ`; `ψ` solves
the Schrödinger equation `iℏ ∂ₜψ = (2m)⁻¹ D·Dψ + qφψ`, with
`D·Dψ = -ℏ²Δψ + iℏq ∇·(Aψ) + iℏq A·∇ψ + q²|A|²ψ`, if and only if `ψ'` solves it with `A'`
and `φ'`; and the density `|ψ|²` and the current `m⁻¹ Re(ψ̄ Dψ)` are unchanged. The
transformed potentials retain the stated regularity. When
`d = 3`, they have the same magnetic field `∇ × A`, with three-dimensional coordinate
indices transported to `Fin d`. If `φ` also has continuous first spatial partials, `A` has
a continuous time derivative, and `χ` is jointly `C²` on `I × U`, the electric field
`-∇φ - ∂ₜA` is unchanged in every dimension.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, online edition, California Institute of Technology,
Sections 21-1 to 21-3, https://www.feynmanlectures.caltech.edu/III_21.html, for the
Schrödinger equation of a charged particle in the potentials `φ, A` (Eq. (21.3)), the
probability density and current (Eqs. (21.7), (21.12)) and the two kinds of momentum,
`-iℏ∇` and `-iℏ∇ - qA` (Eqs. (21.13)–(21.15)). The source does not state the gauge
transformation or the conclusions above. -/
public theorem gauge_covariance_schrodinger {d : ℕ}
    (U : Set (Fin d → ℝ)) (hU : IsOpen U) (I : Set ℝ) (hI : IsOpen I)
    (hInterval : I.OrdConnected) (m ℏ q : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (φ : ℝ × (Fin d → ℝ) → ℝ) (A : ℝ × (Fin d → ℝ) → Fin d → ℝ)
    (ψ : ℝ × (Fin d → ℝ) → ℂ) (χ : ℝ × (Fin d → ℝ) → ℝ)
    (hφ : ContinuousOn φ (I ×ˢ U)) (hA : ContinuousOn A (I ×ˢ U))
    (hASpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => A (p.1, x)) (spatialPartial A j p) p.2 (Pi.single j 1))
    (hASpaceCont : ∀ j, ContinuousOn (spatialPartial A j) (I ×ˢ U))
    (hψTime : ∀ p ∈ I ×ˢ U,
      HasDerivAt (fun t => ψ (t, p.2)) (timePartial ψ p) p.1)
    (hψTimeCont : ContinuousOn (timePartial ψ) (I ×ˢ U))
    (hψSpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => ψ (p.1, x)) (spatialPartial ψ j p) p.2 (Pi.single j 1))
    (hψSpaceCont : ∀ j, ContinuousOn (spatialPartial ψ j) (I ×ˢ U))
    (hψSpaceSpace : ∀ j k p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => spatialPartial ψ k (p.1, x))
        (spatialPartial (spatialPartial ψ k) j p) p.2 (Pi.single j 1))
    (hψSpaceSpaceCont : ∀ j k,
      ContinuousOn (spatialPartial (spatialPartial ψ k) j) (I ×ˢ U))
    (hχTime : ∀ p ∈ I ×ˢ U,
      HasDerivAt (fun t => χ (t, p.2)) (timePartial χ p) p.1)
    (hχTimeCont : ContinuousOn (timePartial χ) (I ×ˢ U))
    (hχSpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => χ (p.1, x)) (spatialPartial χ j p) p.2 (Pi.single j 1))
    (hχSpaceCont : ∀ j, ContinuousOn (spatialPartial χ j) (I ×ˢ U))
    (hχSpaceSpace : ∀ j k p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => spatialPartial χ k (p.1, x))
        (spatialPartial (spatialPartial χ k) j p) p.2 (Pi.single j 1))
    (hχSpaceSpaceCont : ∀ j k,
      ContinuousOn (spatialPartial (spatialPartial χ k) j) (I ×ˢ U)) :
    let g : ℝ × (Fin d → ℝ) → ℂ :=
      fun p => Complex.exp (Complex.I * ((q * χ p / ℏ : ℝ) : ℂ))
    let A' : ℝ × (Fin d → ℝ) → Fin d → ℝ :=
      fun p j => A p j + spatialPartial χ j p
    let φ' : ℝ × (Fin d → ℝ) → ℝ := fun p => φ p - timePartial χ p
    let ψ' : ℝ × (Fin d → ℝ) → ℂ := fun p => g p * ψ p
    let curl : (d = 3) → (ℝ × (Fin d → ℝ) → Fin d → ℝ) →
        ℝ × (Fin d → ℝ) → Fin 3 → ℝ :=
      fun hd V p =>
        let e : Fin 3 → Fin d := Fin.cast hd.symm
        ![spatialPartial (fun r => V r (e 2)) (e 1) p -
            spatialPartial (fun r => V r (e 1)) (e 2) p,
          spatialPartial (fun r => V r (e 0)) (e 2) p -
            spatialPartial (fun r => V r (e 2)) (e 0) p,
          spatialPartial (fun r => V r (e 1)) (e 0) p -
            spatialPartial (fun r => V r (e 0)) (e 1) p]
    (∀ p ∈ I ×ˢ U, ∀ j,
      -Complex.I * (ℏ : ℂ) * spatialPartial ψ' j p - ((q * A' p j : ℝ) : ℂ) * ψ' p =
        g p * (-Complex.I * (ℏ : ℂ) * spatialPartial ψ j p -
          ((q * A p j : ℝ) : ℂ) * ψ p)) ∧
    ((∀ p ∈ I ×ˢ U,
      Complex.I * (ℏ : ℂ) * timePartial ψ p =
        kineticOperator ℏ q A ψ p / ((2 * m : ℝ) : ℂ) + ((q * φ p : ℝ) : ℂ) * ψ p) ↔
      (∀ p ∈ I ×ˢ U,
        Complex.I * (ℏ : ℂ) * timePartial ψ' p =
          kineticOperator ℏ q A' ψ' p / ((2 * m : ℝ) : ℂ) +
            ((q * φ' p : ℝ) : ℂ) * ψ' p)) ∧
    (∀ p ∈ I ×ˢ U,
      density ψ' p = density ψ p ∧ ∀ j, current m ℏ q A' ψ' p j = current m ℏ q A ψ p j) ∧
    (ContinuousOn φ' (I ×ˢ U) ∧ ContinuousOn A' (I ×ˢ U) ∧
      (∀ j p, p ∈ I ×ˢ U → HasLineDerivAt ℝ (fun x => A' (p.1, x))
        (spatialPartial A' j p) p.2 (Pi.single j 1)) ∧
      (∀ j, ContinuousOn (spatialPartial A' j) (I ×ˢ U))) ∧
    (∀ hd : d = 3, ∀ p ∈ I ×ˢ U, curl hd A' p = curl hd A p) ∧
    (∀ (hφSpace : ∀ j p, p ∈ I ×ˢ U →
        HasLineDerivAt ℝ (fun x => φ (p.1, x)) (spatialPartial φ j p) p.2 (Pi.single j 1))
      (hφSpaceCont : ∀ j, ContinuousOn (spatialPartial φ j) (I ×ˢ U))
      (hATime : ∀ p ∈ I ×ˢ U,
        HasDerivAt (fun t => A (t, p.2)) (timePartial A p) p.1)
      (hATimeCont : ContinuousOn (timePartial A) (I ×ˢ U))
      (hχC2 : ContDiffOn ℝ 2 χ (I ×ˢ U)),
      ∀ p ∈ I ×ˢ U, ∀ j,
        -spatialPartial φ' j p - (timePartial A' p) j =
          -spatialPartial φ j p - (timePartial A p) j) := by
  have _ := hInterval
  have _ := hm
  have _ := hψTimeCont
  have _ := hψSpaceCont
  have _ := hψSpaceSpaceCont
  intro g A' φ' ψ' curl
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
  -- Time and spatial derivatives of `g` and `ψ'`.
  have hgTime : ∀ p ∈ I ×ˢ U,
      HasDerivAt (fun t => g (t, p.2))
        (Complex.I * ((q * timePartial χ p / ℏ : ℝ) : ℂ) * g p) p.1 :=
    fun p hp => hasDerivAt_phase ℏ q (hχTime p hp)
  have hgSpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => g (p.1, x))
        (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ) * g p) p.2 (Pi.single j 1) :=
    fun j p hp => by
      simpa [HasLineDerivAt, g, zero_smul, add_zero] using hasDerivAt_phase ℏ q (hχSpace j p hp)
  have hψ'Time : ∀ p ∈ I ×ˢ U,
      HasDerivAt (fun t => ψ' (t, p.2))
        (Complex.I * ((q * timePartial χ p / ℏ : ℝ) : ℂ) * g p * ψ p +
          g p * timePartial ψ p) p.1 :=
    fun p hp => (hgTime p hp).fun_mul (hψTime p hp)
  have hψ'Time_eq : ∀ p ∈ I ×ˢ U,
      timePartial ψ' p =
        Complex.I * ((q * timePartial χ p / ℏ : ℝ) : ℂ) * g p * ψ p +
          g p * timePartial ψ p :=
    fun p hp => (hψ'Time p hp).deriv
  have hψ'Space : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => ψ' (p.1, x))
        (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ) * g p * ψ p +
          g p * spatialPartial ψ j p) p.2 (Pi.single j 1) :=
    fun j p hp => by
      simpa [HasLineDerivAt, ψ', zero_smul, add_zero] using
        (hgSpace j p hp).fun_mul (hψSpace j p hp)
  have hψ'Space_eq : ∀ j p, p ∈ I ×ˢ U →
      spatialPartial ψ' j p =
        Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ) * g p * ψ p +
          g p * spatialPartial ψ j p :=
    fun j p hp => (hψ'Space j p hp).deriv
  -- Part 1: kinetic momentum covariance `D'ψ' = g Dψ`.
  have hPart1 : ∀ p ∈ I ×ˢ U, ∀ j,
      -Complex.I * (ℏ : ℂ) * spatialPartial ψ' j p - ((q * A' p j : ℝ) : ℂ) * ψ' p =
        g p * (-Complex.I * (ℏ : ℂ) * spatialPartial ψ j p -
          ((q * A p j : ℝ) : ℂ) * ψ p) := by
    intro p hp j
    rw [hψ'Space_eq j p hp]
    simp only [A', ψ', Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div]
    field_simp [hℏC]
    ring_nf
    rw [Complex.I_sq]
    ring
  -- Second spatial partial of `ψ'` and spatial partial of `A'_j ψ'` for Part 2.
  have hψ'Space2 : ∀ j p, p ∈ I ×ˢ U →
      spatialPartial (spatialPartial ψ' j) j p =
        g p * (-(Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ)) *
            (-(Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ))) * ψ p +
          Complex.I * ((q * spatialPartial (spatialPartial χ j) j p / ℏ : ℝ) : ℂ) * ψ p +
          2 * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ)) * spatialPartial ψ j p +
          spatialPartial (spatialPartial ψ j) j p) := by
    intro j p hp
    have hpath_cont : ContinuousAt (fun s : ℝ => (p.1, p.2 + s • Pi.single j (1 : ℝ))) 0 := by
      fun_prop
    have hev : (fun s : ℝ => spatialPartial ψ' j (p.1, p.2 + s • Pi.single j (1 : ℝ))) =ᶠ[nhds 0]
        (fun s : ℝ =>
          Complex.I * ((q * spatialPartial χ j (p.1, p.2 + s • Pi.single j 1) / ℏ : ℝ) : ℂ) *
            g (p.1, p.2 + s • Pi.single j 1) * ψ (p.1, p.2 + s • Pi.single j 1) +
          g (p.1, p.2 + s • Pi.single j 1) *
            spatialPartial ψ j (p.1, p.2 + s • Pi.single j 1)) := by
      have hmem0 : (p.1, p.2 + (0 : ℝ) • Pi.single j (1 : ℝ)) ∈ I ×ˢ U := by simpa using hp
      exact (hpath_cont.eventually ((hI.prod hU).mem_nhds hmem0)).mono fun s hs =>
        hψ'Space_eq j _ hs
    have hχj_deriv : HasDerivAt
        (fun s : ℝ => Complex.I *
          ((q * spatialPartial χ j (p.1, p.2 + s • Pi.single j 1) / ℏ : ℝ) : ℂ))
        (Complex.I * ((q * spatialPartial (spatialPartial χ j) j p / ℏ : ℝ) : ℂ)) 0 :=
      ((((hχSpaceSpace j j p hp).const_mul q).div_const ℏ).ofReal_comp).const_mul Complex.I
    have ht1 := (hχj_deriv.fun_mul (hgSpace j p hp)).fun_mul (hψSpace j p hp)
    have ht2 := (hgSpace j p hp).fun_mul (hψSpaceSpace j j p hp)
    have hsum := ht1.fun_add ht2
    rw [spatialPartial, lineDeriv, (hsum.congr_of_eventuallyEq hev).deriv]
    simp only [zero_smul, add_zero]
    ring
  have hA'j_deriv : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => A' (p.1, x) j)
        (spatialPartial A j p j + spatialPartial (spatialPartial χ j) j p)
        p.2 (Pi.single j 1) := by
    intro j p hp
    have hAj : HasLineDerivAt ℝ (fun x => A (p.1, x) j) (spatialPartial A j p j)
        p.2 (Pi.single j 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt.comp_hasDerivAt
        0 (hASpace j p hp)
    exact hAj.add (hχSpaceSpace j j p hp)
  have hA'ψ'_eq : ∀ j p, p ∈ I ×ˢ U →
      spatialPartial (fun r => (A' r j : ℂ) * ψ' r) j p =
        ((spatialPartial A j p j + spatialPartial (spatialPartial χ j) j p : ℝ) : ℂ) *
          (g p * ψ p) +
        (A' p j : ℂ) * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ) * g p * ψ p +
          g p * spatialPartial ψ j p) := by
    intro j p hp
    have hd : HasDerivAt (fun s : ℝ => (A' (p.1, p.2 + s • Pi.single j 1) j : ℂ) *
        ψ' (p.1, p.2 + s • Pi.single j 1))
        (((spatialPartial A j p j + spatialPartial (spatialPartial χ j) j p : ℝ) : ℂ) * ψ' p +
          (A' p j : ℂ) * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ) * g p * ψ p +
            g p * spatialPartial ψ j p)) 0 := by
      simpa [zero_smul, add_zero] using (hA'j_deriv j p hp).ofReal_comp.fun_mul (hψ'Space j p hp)
    exact hd.deriv
  have hAψ_eq : ∀ j p, p ∈ I ×ˢ U →
      spatialPartial (fun r => (A r j : ℂ) * ψ r) j p =
        (spatialPartial A j p j : ℂ) * ψ p + (A p j : ℂ) * spatialPartial ψ j p := by
    intro j p hp
    have hAj : HasLineDerivAt ℝ (fun x => A (p.1, x) j) (spatialPartial A j p j)
        p.2 (Pi.single j 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt.comp_hasDerivAt
        0 (hASpace j p hp)
    have hd : HasDerivAt (fun s : ℝ => (A (p.1, p.2 + s • Pi.single j 1) j : ℂ) *
        ψ (p.1, p.2 + s • Pi.single j 1))
        ((spatialPartial A j p j : ℂ) * ψ p + (A p j : ℂ) * spatialPartial ψ j p) 0 := by
      simpa [zero_smul, add_zero] using hAj.ofReal_comp.fun_mul (hψSpace j p hp)
    exact hd.deriv
  -- Kinetic operator covariance: `kineticOperator ℏ q A' ψ' p = g p * kineticOperator ℏ q A ψ p`.
  have hkin : ∀ p ∈ I ×ˢ U,
      kineticOperator ℏ q A' ψ' p = g p * kineticOperator ℏ q A ψ p := by
    intro p hp
    simp only [kineticOperator]
    have hsum1 : ∑ j : Fin d, spatialPartial (spatialPartial ψ' j) j p =
        g p * ∑ j : Fin d,
          (-(Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ)) *
              (-(Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ))) * ψ p +
            Complex.I * ((q * spatialPartial (spatialPartial χ j) j p / ℏ : ℝ) : ℂ) * ψ p +
            2 * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ)) * spatialPartial ψ j p +
            spatialPartial (spatialPartial ψ j) j p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hψ'Space2 j p hp
    have hsum2 : ∑ j : Fin d, spatialPartial (fun r => (A' r j : ℂ) * ψ' r) j p =
        g p * ∑ j : Fin d,
          (((spatialPartial A j p j + spatialPartial (spatialPartial χ j) j p : ℝ) : ℂ) * ψ p +
            (A' p j : ℂ) * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ) * ψ p +
              spatialPartial ψ j p)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hA'ψ'_eq j p hp]
      ring
    have hsum3 : ∑ j : Fin d, (A' p j : ℂ) * spatialPartial ψ' j p =
        g p * ∑ j : Fin d,
          (A' p j : ℂ) * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ) * ψ p +
            spatialPartial ψ j p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hψ'Space_eq j p hp]
      ring
    have hsum2_orig : ∑ j : Fin d, spatialPartial (fun r => (A r j : ℂ) * ψ r) j p =
        ∑ j : Fin d, ((spatialPartial A j p j : ℂ) * ψ p + (A p j : ℂ) * spatialPartial ψ j p) :=
      Finset.sum_congr rfl fun j _ => hAψ_eq j p hp
    rw [hsum1, hsum2, hsum3, hsum2_orig]
    simp only [ψ', Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
    have hdiff_zero :
        ∑ j : Fin d,
          (-((ℏ : ℂ) ^ 2) *
              (-(Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ)) *
                  (-(Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ))) * ψ p +
                Complex.I * ((q * spatialPartial (spatialPartial χ j) j p / ℏ : ℝ) : ℂ) * ψ p +
                2 * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ)) *
                  spatialPartial ψ j p +
                spatialPartial (spatialPartial ψ j) j p) +
            Complex.I * ((ℏ : ℂ) * (q : ℂ)) *
              (((spatialPartial A j p j + spatialPartial (spatialPartial χ j) j p : ℝ) : ℂ) * ψ p +
                (A' p j : ℂ) * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ) * ψ p +
                  spatialPartial ψ j p)) +
            Complex.I * ((ℏ : ℂ) * (q : ℂ)) *
              ((A' p j : ℂ) * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ) * ψ p +
                spatialPartial ψ j p)) +
            (q : ℂ) ^ 2 * (A' p j : ℂ) ^ 2 * ψ p) =
        ∑ j : Fin d,
          (-((ℏ : ℂ) ^ 2) * spatialPartial (spatialPartial ψ j) j p +
            Complex.I * ((ℏ : ℂ) * (q : ℂ)) *
              ((spatialPartial A j p j : ℂ) * ψ p + (A p j : ℂ) * spatialPartial ψ j p) +
            Complex.I * ((ℏ : ℂ) * (q : ℂ)) * ((A p j : ℂ) * spatialPartial ψ j p) +
            (q : ℂ) ^ 2 * (A p j : ℂ) ^ 2 * ψ p) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [A', Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
      field_simp [hℏC]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hcombine1 :
        -((ℏ : ℂ) ^ 2) * (∑ j : Fin d,
            (-(Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ)) *
                (-(Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ))) * ψ p +
              Complex.I * ((q * spatialPartial (spatialPartial χ j) j p / ℏ : ℝ) : ℂ) * ψ p +
              2 * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ)) *
                spatialPartial ψ j p +
              spatialPartial (spatialPartial ψ j) j p)) +
          Complex.I * ((ℏ : ℂ) * (q : ℂ)) * (∑ j : Fin d,
            (((spatialPartial A j p j + spatialPartial (spatialPartial χ j) j p : ℝ) : ℂ) * ψ p +
              (A' p j : ℂ) * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ) * ψ p +
                spatialPartial ψ j p))) +
          Complex.I * ((ℏ : ℂ) * (q : ℂ)) * (∑ j : Fin d,
            (A' p j : ℂ) * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ) * ψ p +
              spatialPartial ψ j p)) +
          (q : ℂ) ^ 2 * (∑ j : Fin d, (A' p j : ℂ) ^ 2) * ψ p =
        ∑ j : Fin d,
          (-((ℏ : ℂ) ^ 2) *
              (-(Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ)) *
                  (-(Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ))) * ψ p +
                Complex.I * ((q * spatialPartial (spatialPartial χ j) j p / ℏ : ℝ) : ℂ) * ψ p +
                2 * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ)) *
                  spatialPartial ψ j p +
                spatialPartial (spatialPartial ψ j) j p) +
            Complex.I * ((ℏ : ℂ) * (q : ℂ)) *
              (((spatialPartial A j p j + spatialPartial (spatialPartial χ j) j p : ℝ) : ℂ) * ψ p +
                (A' p j : ℂ) * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ) * ψ p +
                  spatialPartial ψ j p)) +
            Complex.I * ((ℏ : ℂ) * (q : ℂ)) *
              ((A' p j : ℂ) * (Complex.I * ((q * spatialPartial χ j p / ℏ : ℝ) : ℂ) * ψ p +
                spatialPartial ψ j p)) +
            (q : ℂ) ^ 2 * (A' p j : ℂ) ^ 2 * ψ p) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    have hcombine2 :
        ∑ j : Fin d,
          (-((ℏ : ℂ) ^ 2) * spatialPartial (spatialPartial ψ j) j p +
            Complex.I * ((ℏ : ℂ) * (q : ℂ)) *
              ((spatialPartial A j p j : ℂ) * ψ p + (A p j : ℂ) * spatialPartial ψ j p) +
            Complex.I * ((ℏ : ℂ) * (q : ℂ)) * ((A p j : ℂ) * spatialPartial ψ j p) +
            (q : ℂ) ^ 2 * (A p j : ℂ) ^ 2 * ψ p) =
        -((ℏ : ℂ) ^ 2) * (∑ j : Fin d, spatialPartial (spatialPartial ψ j) j p) +
          Complex.I * ((ℏ : ℂ) * (q : ℂ)) *
            (∑ j : Fin d, ((spatialPartial A j p j : ℂ) * ψ p +
              (A p j : ℂ) * spatialPartial ψ j p)) +
          Complex.I * ((ℏ : ℂ) * (q : ℂ)) *
            (∑ j : Fin d, (A p j : ℂ) * spatialPartial ψ j p) +
          (q : ℂ) ^ 2 * (∑ j : Fin d, (A p j : ℂ) ^ 2) * ψ p := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [← hcombine2, ← hdiff_zero, ← hcombine1]
    ring
  -- Part 2: equivalence of the Schrödinger equations.
  have hPart2 :
      (∀ p ∈ I ×ˢ U,
        Complex.I * (ℏ : ℂ) * timePartial ψ p =
          kineticOperator ℏ q A ψ p / ((2 * m : ℝ) : ℂ) + ((q * φ p : ℝ) : ℂ) * ψ p) ↔
      (∀ p ∈ I ×ˢ U,
        Complex.I * (ℏ : ℂ) * timePartial ψ' p =
          kineticOperator ℏ q A' ψ' p / ((2 * m : ℝ) : ℂ) +
            ((q * φ' p : ℝ) : ℂ) * ψ' p) := by
    have hpt : ∀ p ∈ I ×ˢ U,
        (Complex.I * (ℏ : ℂ) * timePartial ψ' p -
          (kineticOperator ℏ q A' ψ' p / ((2 * m : ℝ) : ℂ) + ((q * φ' p : ℝ) : ℂ) * ψ' p)) =
        g p * (Complex.I * (ℏ : ℂ) * timePartial ψ p -
          (kineticOperator ℏ q A ψ p / ((2 * m : ℝ) : ℂ) + ((q * φ p : ℝ) : ℂ) * ψ p)) := by
      intro p hp
      rw [hψ'Time_eq p hp, hkin p hp]
      simp only [φ', ψ', Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div]
      field_simp [hℏC]
      ring_nf
      rw [Complex.I_sq]
      ring
    constructor <;> intro hS p hp
    · have h0 := hpt p hp
      rw [hS p hp, sub_self, mul_zero] at h0
      exact sub_eq_zero.mp h0
    · have h0 := hpt p hp
      rw [hS p hp, sub_self] at h0
      have hg_ne : g p ≠ 0 := Complex.exp_ne_zero _
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left hg_ne)
  -- Part 3: invariance of probability density and current.
  have hPart3 : ∀ p ∈ I ×ˢ U,
      density ψ' p = density ψ p ∧ ∀ j, current m ℏ q A' ψ' p j = current m ℏ q A ψ p j := by
    intro p hp
    constructor
    · simp only [density, ψ', map_mul, g, normSq_phase, one_mul]
    · intro j
      simp only [current]
      rw [hPart1 p hp j]
      simp only [ψ', map_mul]
      have hcg : starRingEnd ℂ (g p) * g p = 1 := conj_mul_phase (q * χ p / ℏ)
      have hprod : starRingEnd ℂ (g p) * starRingEnd ℂ (ψ p) *
          (g p * (-Complex.I * (ℏ : ℂ) * spatialPartial ψ j p -
            ((q * A p j : ℝ) : ℂ) * ψ p)) =
          starRingEnd ℂ (ψ p) * (-Complex.I * (ℏ : ℂ) * spatialPartial ψ j p -
            ((q * A p j : ℝ) : ℂ) * ψ p) := by
        calc starRingEnd ℂ (g p) * starRingEnd ℂ (ψ p) *
              (g p * (-Complex.I * (ℏ : ℂ) * spatialPartial ψ j p -
                ((q * A p j : ℝ) : ℂ) * ψ p))
            = (starRingEnd ℂ (g p) * g p) *
              (starRingEnd ℂ (ψ p) * (-Complex.I * (ℏ : ℂ) * spatialPartial ψ j p -
                ((q * A p j : ℝ) : ℂ) * ψ p)) := by ring
          _ = starRingEnd ℂ (ψ p) * (-Complex.I * (ℏ : ℂ) * spatialPartial ψ j p -
                ((q * A p j : ℝ) : ℂ) * ψ p) := by rw [hcg, one_mul]
      rw [hprod]
  -- Part 4: regularity of transformed potentials `φ'` and `A'`.
  have hA'Space_val : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => A' (p.1, x))
        (spatialPartial A j p + fun k => spatialPartial (spatialPartial χ k) j p)
        p.2 (Pi.single j 1) := by
    intro j p hp
    have hgrad : HasLineDerivAt ℝ (fun x => fun k => spatialPartial χ k (p.1, x))
        (fun k => spatialPartial (spatialPartial χ k) j p) p.2 (Pi.single j 1) := by
      have hfun : (fun s : ℝ => fun k : Fin d =>
          spatialPartial χ k (p.1, p.2 + s • Pi.single j 1)) =
          fun s : ℝ => ∑ k : Fin d,
            spatialPartial χ k (p.1, p.2 + s • Pi.single j 1) •
              (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
        ext s k
        simp [Finset.sum_apply, Pi.single_apply]
      have hval : (fun k : Fin d => spatialPartial (spatialPartial χ k) j p) =
          ∑ k : Fin d, spatialPartial (spatialPartial χ k) j p •
            (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [HasLineDerivAt, hfun, hval]
      exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (hχSpaceSpace j k p hp).smul_const (Pi.single k (1 : ℝ) : Fin d → ℝ)
    exact (hASpace j p hp).add hgrad
  have hA'Space_eq : ∀ j p, p ∈ I ×ˢ U →
      spatialPartial A' j p =
        spatialPartial A j p + fun k => spatialPartial (spatialPartial χ k) j p :=
    fun j p hp => (hA'Space_val j p hp).deriv
  have hPart4 : ContinuousOn φ' (I ×ˢ U) ∧ ContinuousOn A' (I ×ˢ U) ∧
      (∀ j p, p ∈ I ×ˢ U → HasLineDerivAt ℝ (fun x => A' (p.1, x))
        (spatialPartial A' j p) p.2 (Pi.single j 1)) ∧
      (∀ j, ContinuousOn (spatialPartial A' j) (I ×ˢ U)) := by
    refine ⟨hφ.sub hχTimeCont, hA.add (continuousOn_pi.mpr hχSpaceCont), ?_, ?_⟩
    · intro j p hp
      rw [hA'Space_eq j p hp]
      exact hA'Space_val j p hp
    · intro j
      refine ((hASpaceCont j).add (continuousOn_pi.mpr fun k => hχSpaceSpaceCont j k)).congr
        fun p hp => hA'Space_eq j p hp
  -- Part 5: magnetic field invariance when `d = 3`.
  have hPart5 : ∀ hd : d = 3, ∀ p ∈ I ×ˢ U, curl hd A' p = curl hd A p := by
    intro hd p hp
    have hcomp_deriv : ∀ j k : Fin d,
        spatialPartial (fun r => A' r k) j p =
          spatialPartial (fun r => A r k) j p + spatialPartial (spatialPartial χ k) j p := by
      intro j k
      have hAk : HasLineDerivAt ℝ (fun x => A (p.1, x) k) (spatialPartial A j p k)
          p.2 (Pi.single j 1) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).hasFDerivAt.comp_hasDerivAt
          0 (hASpace j p hp)
      have hA'k : HasLineDerivAt ℝ (fun x => A' (p.1, x) k)
          (spatialPartial A j p k + spatialPartial (spatialPartial χ k) j p)
          p.2 (Pi.single j 1) :=
        hAk.add (hχSpaceSpace j k p hp)
      rw [spatialPartial, lineDeriv, hA'k.deriv]
      congr 1
      exact hAk.deriv.symm
    ext i
    let e : Fin 3 → Fin d := Fin.cast hd.symm
    fin_cases i
    · dsimp only [curl]
      simp only [hcomp_deriv]
      have hcomm := spatialPartial_comm_of_continuousOn hU hI hχSpace hχSpaceSpace
        hχSpaceSpaceCont hp (e 1) (e 2)
      change _ = _
      dsimp [e] at hcomm ⊢
      linarith
    · dsimp only [curl]
      simp only [hcomp_deriv]
      have hcomm := spatialPartial_comm_of_continuousOn hU hI hχSpace hχSpaceSpace
        hχSpaceSpaceCont hp (e 2) (e 0)
      change _ = _
      dsimp [e] at hcomm ⊢
      linarith
    · dsimp only [curl]
      simp only [hcomp_deriv]
      have hcomm := spatialPartial_comm_of_continuousOn hU hI hχSpace hχSpaceSpace
        hχSpaceSpaceCont hp (e 0) (e 1)
      change _ = _
      dsimp [e] at hcomm ⊢
      linarith
  -- Part 6: electric field invariance when `χ` is jointly `C²`.
  have hPart6 :
      ∀ (hφSpace : ∀ j p, p ∈ I ×ˢ U →
          HasLineDerivAt ℝ (fun x => φ (p.1, x)) (spatialPartial φ j p) p.2 (Pi.single j 1))
        (_hφSpaceCont : ∀ j, ContinuousOn (spatialPartial φ j) (I ×ˢ U))
        (hATime : ∀ p ∈ I ×ˢ U,
          HasDerivAt (fun t => A (t, p.2)) (timePartial A p) p.1)
        (_hATimeCont : ContinuousOn (timePartial A) (I ×ˢ U))
        (hχC2 : ContDiffOn ℝ 2 χ (I ×ˢ U)),
        ∀ p ∈ I ×ˢ U, ∀ j,
          -spatialPartial φ' j p - (timePartial A' p) j =
            -spatialPartial φ j p - (timePartial A p) j := by
    intro hφSpace _ hATime _ hχC2 p hp j
    have hOpen : IsOpen (I ×ˢ U) := hI.prod hU
    have hχ_at : ContDiffAt ℝ 2 χ p := hχC2.contDiffAt (hOpen.mem_nhds hp)
    have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ χ) p :=
      (hχ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have htime_eq : ∀ q ∈ I ×ˢ U,
        timePartial χ q = fderiv ℝ χ q ((1 : ℝ), (0 : Fin d → ℝ)) := by
      intro q hq
      have hdiff : DifferentiableAt ℝ χ q :=
        (hχC2.contDiffAt (hOpen.mem_nhds hq)).differentiableAt (by norm_num)
      have hpath : HasDerivAt (fun t : ℝ => (t, q.2)) ((1 : ℝ), (0 : Fin d → ℝ)) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      unfold timePartial
      exact (hdiff.hasFDerivAt.comp_hasDerivAt q.1 hpath).deriv
    have hspace_eq : ∀ q ∈ I ×ˢ U, ∀ k : Fin d,
        spatialPartial χ k q = fderiv ℝ χ q ((0 : ℝ), Pi.single k (1 : ℝ)) := by
      intro q hq k
      have hdiff : DifferentiableAt ℝ χ q :=
        (hχC2.contDiffAt (hOpen.mem_nhds hq)).differentiableAt (by norm_num)
      have hpath : HasDerivAt (fun s : ℝ => (q.1, q.2 + s • Pi.single k (1 : ℝ)))
          ((0 : ℝ), Pi.single k (1 : ℝ)) 0 := by
        have h2 : HasDerivAt (fun s : ℝ => q.2 + s • Pi.single k (1 : ℝ))
            (Pi.single k (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add q.2
        exact (hasDerivAt_const (0 : ℝ) q.1).prodMk h2
      have hdiff0 : HasFDerivAt χ (fderiv ℝ χ q) (q.1, q.2 + (0 : ℝ) • Pi.single k (1 : ℝ)) := by
        simpa using hdiff.hasFDerivAt
      unfold spatialPartial lineDeriv
      exact (hdiff0.comp_hasDerivAt 0 hpath).deriv
    -- `spatialPartial φ' j p = spatialPartial φ j p - spatialPartial (timePartial χ) j p`
    have hχt_space : HasLineDerivAt ℝ (fun x => timePartial χ (p.1, x))
        (spatialPartial (timePartial χ) j p) p.2 (Pi.single j 1) := by
      have hpath : HasDerivAt (fun s : ℝ => (p.1, p.2 + s • Pi.single j (1 : ℝ)))
          ((0 : ℝ), Pi.single j (1 : ℝ)) 0 := by
        have h2 : HasDerivAt (fun s : ℝ => p.2 + s • Pi.single j (1 : ℝ))
            (Pi.single j (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add p.2
        exact (hasDerivAt_const (0 : ℝ) p.1).prodMk h2
      have hfderiv_diff0 : HasFDerivAt (fderiv ℝ χ) (fderiv ℝ (fderiv ℝ χ) p)
          (p.1, p.2 + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
        simpa using hfderiv_diff.hasFDerivAt
      have h1 : HasDerivAt (fun s : ℝ => fderiv ℝ χ (p.1, p.2 + s • Pi.single j (1 : ℝ))
          ((1 : ℝ), (0 : Fin d → ℝ)))
          (fderiv ℝ (fderiv ℝ χ) p ((0 : ℝ), Pi.single j (1 : ℝ)) ((1 : ℝ), (0 : Fin d → ℝ))) 0 :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Fin d → ℝ))).hasFDerivAt.comp_hasDerivAt 0
          (hfderiv_diff0.comp_hasDerivAt 0 hpath)
      have hev : (fun s : ℝ => timePartial χ (p.1, p.2 + s • Pi.single j (1 : ℝ))) =ᶠ[nhds 0]
          (fun s : ℝ => fderiv ℝ χ (p.1, p.2 + s • Pi.single j (1 : ℝ))
            ((1 : ℝ), (0 : Fin d → ℝ))) := by
        have hmem0 : (p.1, p.2 + (0 : ℝ) • Pi.single j (1 : ℝ)) ∈ I ×ˢ U := by simpa using hp
        exact (hpath.continuousAt.eventually (hOpen.mem_nhds hmem0)).mono fun s hs => htime_eq _ hs
      have h2 := h1.congr_of_eventuallyEq hev
      rw [spatialPartial, lineDeriv, h2.deriv]
      exact h2
    have hφ'_space : spatialPartial φ' j p =
        spatialPartial φ j p - spatialPartial (timePartial χ) j p :=
      ((hφSpace j p hp).sub hχt_space).deriv
    -- `(timePartial A' p) j = (timePartial A p) j + timePartial (spatialPartial χ j) p`
    have hχs_time : ∀ k : Fin d, HasDerivAt (fun t => spatialPartial χ k (t, p.2))
        (timePartial (spatialPartial χ k) p) p.1 := by
      intro k
      have hpath : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : Fin d → ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ χ (t, p.2) ((0 : ℝ), Pi.single k (1 : ℝ)))
          (fderiv ℝ (fderiv ℝ χ) p ((1 : ℝ), (0 : Fin d → ℝ)) ((0 : ℝ), Pi.single k (1 : ℝ)))
          p.1 := by
        have hfd := hfderiv_diff.hasFDerivAt.comp_hasDerivAt p.1 hpath
        let app := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (Pi.single k (1 : ℝ) : Fin d → ℝ))
        exact app.hasFDerivAt.comp_hasDerivAt p.1 hfd
      have hev : (fun t : ℝ => spatialPartial χ k (t, p.2)) =ᶠ[nhds p.1]
          (fun t : ℝ => fderiv ℝ χ (t, p.2) ((0 : ℝ), Pi.single k (1 : ℝ))) :=
        (hpath.continuousAt.eventually (hOpen.mem_nhds hp)).mono fun t ht => hspace_eq _ ht k
      have h2 := h1.congr_of_eventuallyEq hev
      rw [timePartial, h2.deriv]
      exact h2
    have hA'_time : HasDerivAt (fun t => A' (t, p.2))
        (timePartial A p + fun k => timePartial (spatialPartial χ k) p) p.1 := by
      have hgrad_t : HasDerivAt (fun t => fun k => spatialPartial χ k (t, p.2))
          (fun k => timePartial (spatialPartial χ k) p) p.1 := by
        have hfun : (fun t : ℝ => fun k : Fin d => spatialPartial χ k (t, p.2)) =
            fun t : ℝ => ∑ k : Fin d,
              spatialPartial χ k (t, p.2) • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
          ext t k
          simp [Finset.sum_apply, Pi.single_apply]
        have hval : (fun k : Fin d => timePartial (spatialPartial χ k) p) =
            ∑ k : Fin d, timePartial (spatialPartial χ k) p •
              (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
          ext k
          simp [Finset.sum_apply, Pi.single_apply]
        rw [hfun, hval]
        exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
          (hχs_time k).smul_const (Pi.single k (1 : ℝ) : Fin d → ℝ)
      exact (hATime p hp).add hgrad_t
    have hA'_time_j : (timePartial A' p) j =
        (timePartial A p) j + timePartial (spatialPartial χ j) p := by
      have heq : timePartial A' p = timePartial A p + fun k => timePartial (spatialPartial χ k) p :=
        hA'_time.deriv
      rw [heq]
      rfl
    have hcomm := spatialPartial_timePartial_comm_of_contDiffOn hU hI hχC2 hp j
    rw [hφ'_space, hA'_time_j, hcomm]
    ring
  exact ⟨hPart1, hPart2, hPart3, hPart4, hPart5, hPart6⟩

end WantedExt.Physics
