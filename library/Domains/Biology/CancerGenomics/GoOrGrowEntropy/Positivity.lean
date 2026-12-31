/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Classical
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Positivity of the classical regularizations

A field whose time derivative is at least `∇·(a ∇u) + b·∇u - K u` stays above a positive multiple
of `exp (-K t)`, by the upper comparison applied to `-exp (K t) u`. Up to the first time at which
one of the three densities could vanish, each of them satisfies such an inequality, so there is
no such time.
-/

open MeasureTheory Real Filter Set Topology
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

@[expose] public section

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

variable {n : ℕ} (M : EntropyModel n) {u : E n → ℝ → ℝ} {K : ℝ}

private lemma scaled {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c) (hu : IsC21 M.Ω u) :
    IsC21 M.Ω (fun x s => c s * u x s) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := hu
  have hc' : ContinuousOn (fun z : E n × ℝ => c z.2) (closure M.Ω ×ˢ Ici 0) :=
    (hc.continuous.comp continuous_snd).continuousOn
  have hd : ContinuousOn (fun z : E n × ℝ => deriv c z.2) (closure M.Ω ×ˢ Ici 0) :=
    ((hc.continuous_deriv le_rfl).comp continuous_snd).continuousOn
  have hU := M.domain.uniqueDiffOn_closure
  refine ⟨hc'.mul h₀, fun t ht => contDiffOn_const.mul (h₁ t ht), ?_, ?_, ?_, ?_⟩
  · refine (hc'.smul h₂).congr fun z hz => ?_
    exact fderivWithin_const_mul (hU z.1 hz.1)
      ((h₁ z.2 hz.2).differentiableOn two_ne_zero z.1 hz.1) (c z.2)
  · refine (hc'.smul h₃).congr fun z hz => ?_
    exact iteratedFDerivWithin_const_smul_apply (a := c z.2) (h₁ z.2 hz.2 z.1 hz.1) hU hz.1
  · exact fun x hx => (hc.differentiable one_ne_zero).differentiableOn.mul (h₄ x hx)
  · refine ((hd.mul h₀).add (hc'.mul h₅)).congr fun z hz => ?_
    have h := (hc.differentiable one_ne_zero z.2).hasDerivAt.hasDerivWithinAt (s := Ici 0) |>.mul
      (h₄ z.1 hz.1 z.2 hz.2).hasDerivWithinAt
    exact h.derivWithin (uniqueDiffOn_Ici 0 z.2 hz.2)

/-- Let a scalar field of class `IsC21` be positive on the closure at time `0`, with zero normal
derivative on the boundary at every time in `(0, T)`. At each such time let `a` be a nonnegative
`C¹` diffusivity and `b` a `C¹` field with zero normal component on the boundary and divergence at
least `-K`. If the time derivative of the field `u` is at least `∇·(a ∇u) + b·∇u - K u` in the
domain at the times in `(0, T)`, then `u` is positive on the closure at all times in `[0, T]`. -/
theorem neumann_pos {T : ℝ} {a : ℝ → E n → ℝ} {b : ℝ → Fin n → E n → ℝ} (hu : IsC21 M.Ω u)
    (ha : ∀ s ∈ Ioo 0 T, ContDiffOn ℝ 1 (a s) (closure M.Ω) ∧ ∀ x ∈ M.Ω, 0 ≤ a s x)
    (hb : ∀ s ∈ Ioo 0 T, (∀ i, ContDiffOn ℝ 1 (b s i) (closure M.Ω)) ∧
      (∀ x ∈ frontier M.Ω, M.normalField (b s) x = 0) ∧ ∀ x ∈ M.Ω, -K ≤ M.divField (b s) x)
    (hi : ∀ x ∈ closure M.Ω, 0 < u x 0)
    (hz : ∀ x ∈ frontier M.Ω, ∀ s ∈ Ioo 0 T, normalDeriv M.Ω M.ρ (fun y => u y s) x = 0)
    (he : ∀ x ∈ M.Ω, ∀ s ∈ Ioo 0 T,
      M.divField (fun i y => a s y * M.dx (fun y' => u y' s) i y) x +
        ∑ i, b s i x * M.dx (fun y => u y s) i x - K * u x s ≤ deriv (u x) s) :
    ∀ x ∈ closure M.Ω, ∀ t ∈ Icc 0 T, 0 < u x t := by
  have hc₀ : ContinuousOn (fun x => u x 0) (closure M.Ω) :=
    hu.1.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx => ⟨hx, le_rfl⟩
  obtain ⟨x₀, hx₀, hmin⟩ := M.domain.2.2.2.1.isCompact_closure.exists_isMinOn
    M.domain.2.2.2.2.nonempty.closure hc₀
  let c := fun s : ℝ => -rexp (K * s)
  have hc : ContDiff ℝ 1 c := (contDiff_exp.comp (contDiff_const.mul contDiff_id)).neg
  have hs₁ (s : ℝ) (hs : s ∈ Ioo 0 T) : ContDiffOn ℝ 1 (fun y => u y s) (closure M.Ω) :=
    (hu.2.1 s hs.1.le).of_le (by norm_num)
  intro x hx t ht
  have h := M.neumann_upper_of_drift (u := fun x s => c s * u x s) (A := -u x₀ 0) (a := a) (b := b)
    (K := K) (T := T) (M.scaled hc hu) ha hb ?_ ?_ ?_ ht x hx
  · have h₀ := hi x₀ hx₀
    have h₁ : 0 < rexp (K * t) * u x t := by
      simp only [c, neg_mul] at h
      linarith only [h, h₀]
    exact pos_of_mul_pos_right h₁ (exp_pos _).le
  · intro y hy
    simp only [c, mul_zero, exp_zero, neg_mul, one_mul, neg_le_neg_iff]
    exact hmin (subset_closure hy)
  · intro y hy s hs
    have hy' := frontier_subset_closure hy
    have hd := fderivWithin_const_mul (M.domain.uniqueDiffOn_closure y hy')
      ((hs₁ s hs).differentiableOn one_ne_zero y hy') (c s)
    unfold normalDeriv
    rw [hd]
    exact mul_eq_zero_of_right _ (hz y hy s hs)
  · intro y hy s hs _
    have hy' := subset_closure hy
    have hut : HasDerivAt (u y) (deriv (u y) s) s :=
      ((hu.2.2.2.2.1 y hy').hasDerivAt (Ici_mem_nhds hs.1)).differentiableAt.hasDerivAt
    have hct : HasDerivAt c (-(rexp (K * s) * K)) s := by
      have h := (((hasDerivAt_id' s).const_mul K).exp).neg
      rwa [mul_one] at h
    have h₁ : M.divField (fun i y => a s y * M.dx (fun y' => c s * u y' s) i y) y =
        c s * M.divField (fun i y => a s y * M.dx (fun y' => u y' s) i y) y := by
      unfold divField
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h (z) (hz : z ∈ closure M.Ω) : a s z * M.dx (fun y => c s * u y s) i z =
          c s * (a s z * M.dx (fun y => u y s) i z) := by
        rw [M.dx_const_mul (hs₁ s hs) (c s) i hz, mul_left_comm]
      rw [← M.dx_const_mul ((ha s hs).1.mul (M.dx_smooth (hu.2.1 s hs.1.le) i)) (c s) i hy']
      exact congrArg (fun L : E n →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
        (fderivWithin_congr h (h y hy'))
    have h₂ : (∑ i, b s i y * M.dx (fun y => c s * u y s) i y) =
        c s * ∑ i, b s i y * M.dx (fun y => u y s) i y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [M.dx_const_mul (hs₁ s hs) (c s) i hy', mul_left_comm]
    have h₃ : deriv (fun r => c r * u y r) s = -(rexp (K * s) * K) * u y s + c s * deriv (u y) s :=
      (hct.mul hut).deriv
    rw [h₃, h₁, h₂]
    simp only [c]
    linarith only [mul_le_mul_of_nonneg_left (he y hy s hs) (exp_pos (K * s)).le]

section Regularized

variable {P : Parameters} {D : ℝ → ℝ → ℝ → ℝ} {θ ε : ℝ} {m₀ p₀ v₀ : E n → ℝ}
  {m p v : E n → ℝ → ℝ}

private lemma dx_joint (hu : IsC21 M.Ω u) (i : Fin n) :
    ContinuousOn (fun z : E n × ℝ => M.dx (fun y => u y z.2) i z.1) (closure M.Ω ×ˢ Ici 0) :=
  hu.2.2.1.clm_apply continuousOn_const

private lemma dxx_joint (hu : IsC21 M.Ω u) (i : Fin n) :
    ContinuousOn (fun z : E n × ℝ => M.dx (M.dx (fun y => u y z.2) i) i z.1)
      (closure M.Ω ×ˢ Ici 0) := by
  have hU := M.domain.uniqueDiffOn_closure
  let e : E n := EuclideanSpace.single i 1
  have h : ContinuousOn (fun z : E n × ℝ =>
      iteratedFDerivWithin ℝ 2 (fun y => u y z.2) (closure M.Ω) z.1 ![e, e])
      (closure M.Ω ×ˢ Ici 0) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E n) ℝ ![e, e]).continuous.comp_continuousOn
      hu.2.2.2.1
  refine h.congr fun z hz => ?_
  have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ (fun y => u y z.2) (closure M.Ω))
      (closure M.Ω) z.1 :=
    ((hu.2.1 z.2 hz.2).fderivWithin hU (by norm_num :
      (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero z.1 hz.1
  change _ = iteratedFDerivWithin ℝ 2 (fun y => u y z.2) (closure M.Ω) z.1 ![e, e]
  rw [iteratedFDerivWithin_two_apply _ hU hz.1]
  unfold dx
  rw [fderivWithin_clm_apply (hU z.1 hz.1) hd (differentiableWithinAt_const _)]
  simp [e]

private noncomputable def drift (P : Parameters) (p v : E n → ℝ) (i : Fin n) (x : E n) : ℝ :=
  P.c₂ * M.dx p i x - P.c₁ * v x / (1 + v x) * M.dx v i x

private lemma drift_smooth {p v : E n → ℝ} (hp : ContDiffOn ℝ 2 p (closure M.Ω))
    (hv : ContDiffOn ℝ 2 v (closure M.Ω)) (h : ∀ x ∈ closure M.Ω, 0 < v x) (i : Fin n) :
    ContDiffOn ℝ 1 (M.drift P p v i) (closure M.Ω) := by
  have v₁ := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  exact (contDiffOn_const.mul (M.dx_smooth hp i)).sub
    (((contDiffOn_const.mul v₁).div (contDiffOn_const.add v₁) fun x hx =>
      (add_pos one_pos (h x hx)).ne').mul (M.dx_smooth hv i))

private lemma drift_normal {p v : E n → ℝ} {x : E n} (hp : normalDeriv M.Ω M.ρ p x = 0)
    (hv : normalDeriv M.Ω M.ρ v x = 0) : M.normalField (M.drift P p v) x = 0 := by
  calc
    M.normalField (M.drift P p v) x = P.c₂ * M.normalField (M.dx p) x -
        P.c₁ * v x / (1 + v x) * M.normalField (M.dx v) x := by
      simp only [normalField, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [drift]; ring
    _ = 0 := by rw [M.normal_gradient, M.normal_gradient, hp, hv, mul_zero, mul_zero, sub_zero]

private lemma drift_div {p v : E n → ℝ} (hp : ContDiffOn ℝ 2 p (closure M.Ω))
    (hv : ContDiffOn ℝ 2 v (closure M.Ω)) {x : E n} (hx : x ∈ closure M.Ω) (h : 0 < v x) :
    M.divField (M.drift P p v) x = ∑ i, (P.c₂ * M.dx (M.dx p i) i x -
      (P.c₁ / (1 + v x) ^ 2 * M.dx v i x ^ 2 + P.c₁ * v x / (1 + v x) * M.dx (M.dx v i) i x)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hU := M.domain.uniqueDiffOn_closure x hx
  have h₁ := ((hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero x
    hx).hasFDerivWithinAt
  have h₂ := ((M.dx_smooth hp i).differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  have h₃ := ((M.dx_smooth hv i).differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  have hne : 1 + v x ≠ 0 := (add_pos one_pos h).ne'
  have hq : HasDerivAt (fun s : ℝ => P.c₁ * s / (1 + s)) (P.c₁ / (1 + v x) ^ 2) (v x) := by
    convert (((hasDerivAt_id' (v x)).const_mul P.c₁).div
      ((hasDerivAt_id' (v x)).const_add 1) hne) using 1
    ring
  have heq := ((h₂.const_mul P.c₂).sub
    ((hq.comp_hasFDerivWithinAt x h₁).mul h₃)).fderivWithin hU
  have hd := congrArg (fun L : E n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) heq
  change M.dx (M.drift P p v i) i x = P.c₂ * M.dx (M.dx p i) i x -
    (P.c₁ * v x / (1 + v x) * M.dx (M.dx v i) i x +
      M.dx v i x * (P.c₁ / (1 + v x) ^ 2 * M.dx v i x)) at hd
  rw [hd]
  ring

private lemma migration (hD : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ => D q.1 q.2.1 q.2.2)
      (Ici 0 ×ˢ (Ici 0 ×ˢ Ici 0))) {m p v : E n → ℝ} (hm : ContDiffOn ℝ 2 m (closure M.Ω))
    (hp : ContDiffOn ℝ 2 p (closure M.Ω)) (hv : ContDiffOn ℝ 2 v (closure M.Ω))
    (h : ∀ x ∈ closure M.Ω, 0 < m x ∧ 0 < p x ∧ 0 < v x) :
    ContDiffOn ℝ 1 (fun x => D (m x) (p x) (v x)) (closure M.Ω) ∧ ∀ x ∈ M.Ω,
      (∑ i, partialDeriv i (fun y => D (m y) (p y) (v y) * partialDeriv i m y -
        P.c₁ * v y / (1 + v y) * m y * partialDeriv i v y + P.c₂ * m y * partialDeriv i p y) x) =
      M.divField (fun i y => D (m y) (p y) (v y) * M.dx m i y) x +
        (∑ i, M.drift P p v i x * M.dx m i x) + m x * M.divField (M.drift P p v) x := by
  have m₁ := hm.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have p₁ := hp.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have v₁ := hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have ha : ContDiffOn ℝ 1 (fun x => D (m x) (p x) (v x)) (closure M.Ω) :=
    hD.comp (m₁.prodMk (p₁.prodMk v₁)) fun x hx =>
      ⟨(h x hx).1.le, (h x hx).2.1.le, (h x hx).2.2.le⟩
  refine ⟨ha, fun x hx => ?_⟩
  rw [← M.div_interior (fun i y => D (m y) (p y) (v y) * M.dx m i y + m y * M.drift P p v i y) _
    (fun i y hy => ?_) hx]
  · unfold divField
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hx' := subset_closure hx
    have h₁ := ((ha.mul (M.dx_smooth hm i)).differentiableOn one_ne_zero x hx').hasFDerivWithinAt
    have h₂ := (m₁.differentiableOn one_ne_zero x hx').hasFDerivWithinAt
    have h₃ := ((M.drift_smooth (P := P) hp hv (fun x hx => (h x hx).2.2) i).differentiableOn
      one_ne_zero x hx').hasFDerivWithinAt
    have heq := (h₁.add (h₂.mul h₃)).fderivWithin (M.domain.uniqueDiffOn_closure x hx')
    have hd := congrArg (fun L : E n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) heq
    change M.dx (fun y => D (m y) (p y) (v y) * M.dx m i y + m y * M.drift P p v i y) i x =
      M.dx (fun y => D (m y) (p y) (v y) * M.dx m i y) i x +
        (m x * M.dx (M.drift P p v i) i x + M.drift P p v i x * M.dx m i x) at hd
    rw [hd]
    ring
  · dsimp only [drift]
    rw [M.dx_interior _ _ hy, M.dx_interior _ _ hy, M.dx_interior _ _ hy]
    ring

private lemma step (hD : DiffusivityAssumption D) (hθ : 1 ≤ θ) (hε : 0 ≤ ε)
    (hs : IsClassicalSolutionReg M.Ω M.ρ P D θ ε m₀ p₀ v₀ m p v)
    (hi : ∀ x ∈ closure M.Ω, 0 < m₀ x ∧ 0 < p₀ x ∧ 0 < v₀ x) {T : ℝ} (hT : 0 < T)
    (hpos : ∀ x ∈ closure M.Ω, ∀ s ∈ Ico 0 T, 0 < m x s ∧ 0 < p x s ∧ 0 < v x s) :
    ∀ x ∈ closure M.Ω, 0 < m x T ∧ 0 < p x T ∧ 0 < v x T := by
  obtain ⟨hm, hp, hv, he, hz, hin⟩ := hs
  have hS : closure M.Ω ×ˢ Icc 0 T ⊆ closure M.Ω ×ˢ Ici 0 :=
    prod_mono subset_rfl Icc_subset_Ici_self
  have hcpt : IsCompact (closure M.Ω ×ˢ Icc 0 T) :=
    M.domain.2.2.2.1.isCompact_closure.prod isCompact_Icc
  have hpos' : ∀ z ∈ closure M.Ω ×ˢ Icc 0 T, 0 ≤ m z.1 z.2 ∧ 0 ≤ p z.1 z.2 ∧ 0 ≤ v z.1 z.2 := by
    have hcl (f : E n → ℝ → ℝ) (hf : IsC21 M.Ω f)
        (h : ∀ x ∈ closure M.Ω, ∀ s ∈ Ico 0 T, 0 < f x s) :
        ∀ x ∈ closure M.Ω, ∀ s ∈ Icc 0 T, 0 ≤ f x s := by
      intro x hx s hs
      have hc : ContinuousOn (f x) (Icc 0 T) :=
        (hf.2.2.2.2.1 x hx).continuousOn.mono Icc_subset_Ici_self
      have hcl : IsClosed (Icc 0 T ∩ f x ⁻¹' Ici 0) := hc.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
      rw [← closure_Ico hT.ne] at hs
      exact (hcl.closure_subset_iff.mpr
        (fun r hr => ⟨Ico_subset_Icc_self hr, (h x hx r hr).le⟩) hs).2
    exact fun z hz => ⟨hcl m hm (fun x hx s hs => (hpos x hx s hs).1) z.1 hz.1 z.2 hz.2,
      hcl p hp (fun x hx s hs => (hpos x hx s hs).2.1) z.1 hz.1 z.2 hz.2,
      hcl v hv (fun x hx s hs => (hpos x hx s hs).2.2) z.1 hz.1 z.2 hz.2⟩
  have bound (f : E n × ℝ → ℝ) (hf : ContinuousOn f (closure M.Ω ×ˢ Icc 0 T)) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ closure M.Ω, ∀ s ∈ Icc 0 T, |f (x, s)| ≤ B := by
    obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn hf
    exact ⟨max B 0, le_max_right _ _, fun x hx s hs => (hB (x, s) ⟨hx, hs⟩).trans (le_max_left _ _)⟩
  have m₁ := hm.1.mono hS
  have p₁ := hp.1.mono hS
  have v₁ := hv.1.mono hS
  have hmem (s : ℝ) (hs : s ∈ Ioo 0 T) : ∀ x ∈ closure M.Ω, 0 < m x s ∧ 0 < p x s ∧ 0 < v x s :=
    fun x hx => hpos x hx s ⟨hs.1.le, hs.2⟩
  have hT' : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hzero : ∀ K : ℝ, 0 ≤ K → ∀ s ∈ Ioo 0 T,
      (∀ i, ContDiffOn ℝ 1 ((fun (_ : ℝ) (_ : Fin n) (_ : E n) => (0 : ℝ)) s i) (closure M.Ω)) ∧
      (∀ x ∈ frontier M.Ω, M.normalField ((fun (_ : ℝ) (_ : Fin n) (_ : E n) => (0 : ℝ)) s) x = 0) ∧
      ∀ x ∈ M.Ω, -K ≤ M.divField ((fun (_ : ℝ) (_ : Fin n) (_ : E n) => (0 : ℝ)) s) x :=
    fun K hK s _ => ⟨fun _ => contDiffOn_const, fun x _ => by simp [normalField],
      fun x _ => by simpa [divField, dx] using hK⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨B, hB₀, hB⟩ := bound (fun z => ∑ i, (P.c₂ * M.dx (M.dx (fun y => p y z.2) i) i z.1 -
        (P.c₁ / (1 + v z.1 z.2) ^ 2 * M.dx (fun y => v y z.2) i z.1 ^ 2 +
          P.c₁ * v z.1 z.2 / (1 + v z.1 z.2) * M.dx (M.dx (fun y => v y z.2) i) i z.1))) (by
      have hne : ∀ z ∈ closure M.Ω ×ˢ Icc 0 T, 1 + v z.1 z.2 ≠ 0 := fun z hz =>
        (add_pos_of_pos_of_nonneg one_pos (hpos' z hz).2.2).ne'
      refine continuousOn_finsetSum _ fun i _ => ?_
      exact (continuousOn_const.mul ((M.dxx_joint hp i).mono hS)).sub
        (((continuousOn_const.div ((continuousOn_const.add v₁).pow 2) fun z hz =>
          pow_ne_zero 2 (hne z hz)).mul (((M.dx_joint hv i).mono hS).pow 2)).add
        (((continuousOn_const.mul v₁).div (continuousOn_const.add v₁) hne).mul
          ((M.dxx_joint hv i).mono hS))))
    obtain ⟨R, hR₀, hR⟩ := bound (fun z => m z.1 z.2 ^ (θ - 1))
      (m₁.rpow_const fun _ _ => Or.inr (sub_nonneg.mpr hθ))
    refine M.neumann_pos (K := B + P.γ + ε * R) (T := T)
      (a := fun s y => D (m y s) (p y s) (v y s))
      (b := fun s => M.drift P (fun y => p y s) (fun y => v y s)) hm ?_ ?_
      (fun y hy => (hin y hy).1 ▸ (hi y hy).1) (fun y hy s hs => (hz y hy s hs.1).1) ?_ x hx T hT'
    · intro s hs
      refine ⟨(M.migration (P := P) (hD.1.of_le (by norm_num)) (hm.2.1 s hs.1.le) (hp.2.1 s hs.1.le)
        (hv.2.1 s hs.1.le) (hmem s hs)).1, fun y hy => ?_⟩
      obtain ⟨h₁, h₂, h₃⟩ := hmem s hs y (subset_closure hy)
      obtain ⟨_, C₁, C₂, _, hC, h⟩ := hD.2 (p y s) (v y s) h₂ h₃
      exact hC.le.trans (h _ _ _ h₁.le ⟨h₂.le, le_rfl⟩ ⟨h₃.le, le_rfl⟩).1
    · intro s hs
      refine ⟨M.drift_smooth (hp.2.1 s hs.1.le) (hv.2.1 s hs.1.le) fun y hy => (hmem s hs y hy).2.2,
        fun y hy => M.drift_normal (hz y hy s hs.1).2.1 (hz y hy s hs.1).2.2, fun y hy => ?_⟩
      have hy' := subset_closure hy
      rw [M.drift_div (hp.2.1 s hs.1.le) (hv.2.1 s hs.1.le) hy' (hmem s hs y hy').2.2]
      have h := (abs_le.mp (hB y hy' s (Ioo_subset_Icc_self hs))).1
      linarith only [h, P.γ_pos, mul_nonneg hε hR₀]
    · intro y hy s hs
      have hy' := subset_closure hy
      obtain ⟨h₁, h₂, h₃⟩ := hmem s hs y hy'
      have hb := (abs_le.mp (hB y hy' s (Ioo_subset_Icc_self hs))).1
      rw [← M.drift_div (hp.2.1 s hs.1.le) (hv.2.1 s hs.1.le) hy' h₃] at hb
      have hr := (abs_le.mp (hR y hy' s (Ioo_subset_Icc_self hs))).2
      have hpow : m y s ^ θ = m y s ^ (θ - 1) * m y s := by
        rw [← rpow_add_one h₁.ne', sub_add_cancel]
      rw [(he y hy s hs.1).1, (M.migration (P := P) (hD.1.of_le (by norm_num)) (hm.2.1 s hs.1.le)
        (hp.2.1 s hs.1.le) (hv.2.1 s hs.1.le) (hmem s hs)).2 y hy, hpow]
      linarith only [mul_le_mul_of_nonneg_left hb h₁.le, mul_pos P.lam_pos h₂,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr h₁.le) hε]
  · obtain ⟨B, hB₀, hB⟩ := bound (fun z => P.lam + P.μ * (m z.1 z.2 + p z.1 z.2 +
      P.η₁ * v z.1 z.2)) (continuousOn_const.add (continuousOn_const.mul
        ((m₁.add p₁).add (continuousOn_const.mul v₁))))
    refine M.neumann_pos (K := B) (T := T) (a := fun _ _ => ε) (b := fun _ _ _ => 0) hp
      (fun _ _ => ⟨contDiffOn_const, fun _ _ => hε⟩) (hzero B hB₀)
      (fun y hy => (hin y hy).2.1 ▸ (hi y hy).2.1) (fun y hy s hs => (hz y hy s hs.1).2.1) ?_
      x hx T hT'
    intro y hy s hs
    obtain ⟨h₁, h₂, h₃⟩ := hmem s hs y (subset_closure hy)
    have hb := (abs_le.mp (hB y (subset_closure hy) s (Ioo_subset_Icc_self hs))).2
    rw [(he y hy s hs.1).2.1, M.laplacian (hp.2.1 s hs.1.le) ε hy]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    linarith only [mul_le_mul_of_nonneg_right hb h₂.le, mul_pos P.γ_pos h₁, mul_pos P.μ_pos h₂]
  · obtain ⟨B, hB₀, hB⟩ := bound (fun z => P.α * m z.1 z.2 + P.β * p z.1 z.2 + P.μv * v z.1 z.2)
      (((continuousOn_const.mul m₁).add (continuousOn_const.mul p₁)).add
        (continuousOn_const.mul v₁))
    refine M.neumann_pos (K := B) (T := T) (a := fun _ _ => ε) (b := fun _ _ _ => 0) hv
      (fun _ _ => ⟨contDiffOn_const, fun _ _ => hε⟩) (hzero B hB₀)
      (fun y hy => (hin y hy).2.2 ▸ (hi y hy).2.2) (fun y hy s hs => (hz y hy s hs.1).2.2) ?_
      x hx T hT'
    intro y hy s hs
    obtain ⟨h₁, h₂, h₃⟩ := hmem s hs y (subset_closure hy)
    have hb := (abs_le.mp (hB y (subset_closure hy) s (Ioo_subset_Icc_self hs))).2
    rw [(he y hy s hs.1).2.2, M.laplacian (hv.2.1 s hs.1.le) ε hy]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    linarith only [mul_le_mul_of_nonneg_right hb h₃.le, mul_pos P.μv_pos h₃]

/-- On the domain of an entropy model, a classical solution of the regularized problem with any
parameters and any diffusivity satisfying `DiffusivityAssumption`, exponent `θ ≥ 1` and `ε ≥ 0`
stays positive on the closure at all times `t ≥ 0` if its initial data are positive there. -/
theorem classical_pos (hD : DiffusivityAssumption D) (hθ : 1 ≤ θ) (hε : 0 ≤ ε)
    (hs : IsClassicalSolutionReg M.Ω M.ρ P D θ ε m₀ p₀ v₀ m p v)
    (hi : ∀ x ∈ closure M.Ω, 0 < m₀ x ∧ 0 < p₀ x ∧ 0 < v₀ x) :
    ∀ x ∈ closure M.Ω, ∀ t : ℝ, 0 ≤ t → 0 < m x t ∧ 0 < p x t ∧ 0 < v x t := by
  let g := fun z : E n × ℝ => min (m z.1 z.2) (min (p z.1 z.2) (v z.1 z.2))
  have hg : ContinuousOn g (closure M.Ω ×ˢ Ici 0) := hs.1.1.inf (hs.2.1.1.inf hs.2.2.1.1)
  have hiff (z : E n × ℝ) : 0 < g z ↔ 0 < m z.1 z.2 ∧ 0 < p z.1 z.2 ∧ 0 < v z.1 z.2 := by
    simp only [g, lt_min_iff]
  intro x hx t ht
  by_contra hneg
  let S := closure M.Ω ×ˢ Icc 0 t
  have hS : IsCompact S := M.domain.2.2.2.1.isCompact_closure.prod isCompact_Icc
  have hZ : IsCompact (S ∩ g ⁻¹' Iic 0) :=
    hS.of_isClosed_subset ((hg.mono
      (prod_mono subset_rfl Icc_subset_Ici_self)).preimage_isClosed_of_isClosed hS.isClosed
        isClosed_Iic) inter_subset_left
  obtain ⟨z, hz, hmin⟩ := hZ.exists_isMinOn
    ⟨(x, t), ⟨hx, ht, le_rfl⟩, not_lt.mp fun h => hneg ((hiff _).mp h)⟩ continuous_snd.continuousOn
  have hz₀ : 0 < z.2 := by
    refine lt_of_le_of_ne hz.1.2.1 fun h => not_lt.mpr hz.2 ((hiff z).mpr ?_)
    obtain ⟨h₁, h₂, h₃⟩ := hs.2.2.2.2.2 z.1 hz.1.1
    rw [← h, h₁, h₂, h₃]
    exact hi z.1 hz.1.1
  refine not_lt.mpr hz.2
    ((hiff z).mpr (M.step hD hθ hε hs hi hz₀ (fun y hy s hs' => ?_) z.1 hz.1.1))
  refine (hiff (y, s)).mp (not_le.mp fun h => ?_)
  exact not_le.mpr hs'.2 (hmin ⟨⟨hy, hs'.1, hs'.2.le.trans hz.1.2.2⟩, h⟩)

end Regularized

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel
