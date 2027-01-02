/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Tactic

/-!
# An exponential moment bound for the first trials of a sequential process

At step $t$, a Markov kernel $\kappa_t(h)$ draws a new point $x$ after history $h$. The trial
rule $c_t(h,x)$ and the outcome $g_t(h,x)$ may both use this point. For fixed real
$\theta,\lambda,v$, let $F_t(h,x)$ equal $e^{\lambda(g_t(h,x)-\theta)-\lambda^2v/2}$ on a trial
and $1$ otherwise. Suppose $\int F_t(h,x)\,\kappa_t(h,dx)\le 1$ for every $t,h$. What bound does
this give for the exponential weight when counting stops after $K$ trials?

**Setting.** The points live in measurable spaces $X_0, X_1, \dots$; $\kappa_t$ is a Markov kernel
from the histories $(x_0, \dots, x_t)$ to $X_{t+1}$, and $\mu_0$ a probability measure on $X_0$. The
trial rules $c_t$ are Boolean and the outcomes $g_t$ real, both measurable on pairs of a history and
a new point. Whether a step is a trial may depend on everything before it and on the new point.

* `trialStats`, `trialStats_zero`, `trialStats_succ`, `trialStats_fst_le`,
  `measurable_trialStats`: after $t$ steps, $n$ is the trial count capped at $K\ge 0$ and $S$
  sums the first $n$ selected outcomes. The statistics are measurable for measurable rules and
  outcomes.
* `weight`, `factor`, `weight_succ`, `measurable_weight`, `measurable_factor`: the weight
  $e^{\lambda(S-n\theta)-n\lambda^2v/2}$ is multiplied by $F_t(h,x)$ while $n<K$ and by $1$
  thereafter. The weight and factor are measurable under the same measurability assumptions.
* `lintegral_weight_le`: for a probability start law, Markov kernels, measurable rules and
  outcomes and the stated one-step moment bound at every history, the weight has mean at most
  $1$ at every time.

**Reading.** At time $0$ the history consists of $x_0$ and no step has occurred. The count and
sum are $(0,0)$ and the weight is $1$ (tests).

## References

* K. Azuma, "Weighted sums of certain dependent random variables", *Tohoku Mathematical Journal* 19
  (1967), 357–367.
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory.FirstTrials

open MeasureTheory Finset Preorder
open scoped ENNReal

variable {X : ℕ → Type*}
  (c : (t : ℕ) → (Π i : Iic t, X i) → X (t + 1) → Bool)
  (g : (t : ℕ) → (Π i : Iic t, X i) → X (t + 1) → ℝ) (K : ℕ)

/-- **For a nonnegative integer $K$ and a history $(x_0,\ldots,x_t)$, the statistics $(n,S)$
count the first $K$ trials among steps $s<t$ and sum their outcomes. A step is a trial if
$c_s((x_0,\ldots,x_s),x_{s+1})$ holds. The count $n$ is the smaller of $K$ and the number of
trials so far, and $S$ sums the corresponding first $n$ values of
$g_s((x_0,\ldots,x_s),x_{s+1})$.**

Source: derived here. -/
def trialStats : (t : ℕ) → (Π i : Iic t, X i) → ℕ × ℝ
  | 0, _ => (0, 0)
  | t + 1, h =>
    if c t (frestrictLe₂ (Nat.le_succ t) h) (h ⟨t + 1, mem_Iic.2 le_rfl⟩) = true ∧
        (trialStats t (frestrictLe₂ (Nat.le_succ t) h)).1 < K then
      ((trialStats t (frestrictLe₂ (Nat.le_succ t) h)).1 + 1,
        (trialStats t (frestrictLe₂ (Nat.le_succ t) h)).2 +
          g t (frestrictLe₂ (Nat.le_succ t) h) (h ⟨t + 1, mem_Iic.2 le_rfl⟩))
    else trialStats t (frestrictLe₂ (Nat.le_succ t) h)

/-- **For any trial rules and outcomes and any nonnegative integer $K$, the statistics of the
initial history $(x_0)$ at time $0$ are $(0,0)$.**

Source: derived here. -/
theorem trialStats_zero (h : Π i : Iic 0, X i) : trialStats c g K 0 h = (0, 0) := by
  rw [trialStats]

/-- **For trial rules, outcomes, $K$ and a history up to time $t + 1$, the statistics are those up
to time $t$, with one more trial and its outcome added when the step $t$ is a trial and fewer than
$K$ trials have been counted.**

Source: derived here. -/
theorem trialStats_succ (t : ℕ) (h : Π i : Iic (t + 1), X i) :
    trialStats c g K (t + 1) h =
      if c t (frestrictLe₂ (Nat.le_succ t) h) (h ⟨t + 1, mem_Iic.2 le_rfl⟩) = true ∧
          (trialStats c g K t (frestrictLe₂ (Nat.le_succ t) h)).1 < K then
        ((trialStats c g K t (frestrictLe₂ (Nat.le_succ t) h)).1 + 1,
          (trialStats c g K t (frestrictLe₂ (Nat.le_succ t) h)).2 +
            g t (frestrictLe₂ (Nat.le_succ t) h) (h ⟨t + 1, mem_Iic.2 le_rfl⟩))
      else trialStats c g K t (frestrictLe₂ (Nat.le_succ t) h) := by
  rw [trialStats]

/-- **For trial rules, outcomes, $K$ and every history, at most $K$ trials are counted.**

Source: derived here. -/
theorem trialStats_fst_le (t : ℕ) (h : Π i : Iic t, X i) : (trialStats c g K t h).1 ≤ K := by
  induction t with
  | zero => simp [trialStats_zero]
  | succ t ih =>
    rw [trialStats_succ]
    split_ifs with hc
    · exact hc.2
    · exact ih _

variable {c g}

/-- **For measurable spaces $X_0, X_1, \dots$, measurable trial rules and outcomes, $K$ and every
time $t$, the statistics of the first $K$ trials are a measurable function of the history up to
$t$.**

Source: derived here. -/
theorem measurable_trialStats [∀ n, MeasurableSpace (X n)]
    (hc : ∀ t, Measurable fun p : (Π i : Iic t, X i) × X (t + 1) => c t p.1 p.2)
    (hg : ∀ t, Measurable fun p : (Π i : Iic t, X i) × X (t + 1) => g t p.1 p.2) :
    ∀ t, Measurable (trialStats c g K t) := by
  intro t
  induction t with
  | zero =>
    have e : trialStats c g K 0 = fun _ => (0, 0) := funext (trialStats_zero c g K)
    rw [e]
    exact measurable_const
  | succ t ih =>
    have hp : Measurable fun h : Π i : Iic (t + 1), X i =>
        (frestrictLe₂ (π := X) (Nat.le_succ t) h, h ⟨t + 1, mem_Iic.2 le_rfl⟩) :=
      (measurable_frestrictLe₂ _).prodMk (measurable_pi_apply _)
    have hcm := (hc t).comp hp
    have hgm := (hg t).comp hp
    have hs := ih.comp (measurable_frestrictLe₂ (X := X) (Nat.le_succ t))
    have e : trialStats c g K (t + 1) = fun h =>
        if c t (frestrictLe₂ (Nat.le_succ t) h) (h ⟨t + 1, mem_Iic.2 le_rfl⟩) = true ∧
            (trialStats c g K t (frestrictLe₂ (Nat.le_succ t) h)).1 < K then
          ((trialStats c g K t (frestrictLe₂ (Nat.le_succ t) h)).1 + 1,
            (trialStats c g K t (frestrictLe₂ (Nat.le_succ t) h)).2 +
              g t (frestrictLe₂ (Nat.le_succ t) h) (h ⟨t + 1, mem_Iic.2 le_rfl⟩))
        else trialStats c g K t (frestrictLe₂ (Nat.le_succ t) h) :=
      funext (trialStats_succ c g K t)
    rw [e]
    refine Measurable.ite ?_ ?_ hs
    · exact (hcm (measurableSet_singleton true)).inter
        (measurableSet_lt (measurable_fst.comp hs) measurable_const)
    · exact ((measurable_fst.comp hs).add_const 1).prodMk
        ((measurable_snd.comp hs).add hgm)

/-- **The exponential weight of the trials: for trial rules, outcomes, $K$, reals $\theta$,
$\lambda$, $v$ and a history with statistics $(n, S)$, the number
$e^{\lambda (S - n \theta) - n \lambda^2 v/2}$.**

Source: derived here. -/
def weight (θ l v : ℝ) (t : ℕ) (h : Π i : Iic t, X i) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (l * ((trialStats c g K t h).2 - (trialStats c g K t h).1 * θ) -
    (trialStats c g K t h).1 * (l ^ 2 * v / 2)))

/-- **The factor of a step: for trial rules, outcomes, $K$, reals $\theta$, $\lambda$, $v$, a
history $h$ up to time $t$ and a new point $x$, the number
$e^{\lambda (g_t(h, x) - \theta) - \lambda^2 v/2}$ when the step is a trial and fewer than $K$
trials have been counted, and $1$ otherwise.**

Source: derived here. -/
def factor (θ l v : ℝ) (t : ℕ) (h : Π i : Iic t, X i) (x : X (t + 1)) : ℝ≥0∞ :=
  if c t h x = true ∧ (trialStats c g K t h).1 < K then
    ENNReal.ofReal (Real.exp (l * (g t h x - θ) - l ^ 2 * v / 2))
  else 1

/-- **For trial rules, outcomes, $K$, reals $\theta$, $\lambda$, $v$ and a history up to time
$t + 1$, its weight is the weight of the history up to $t$ times the factor of the step $t$.**

Source: derived here. -/
theorem weight_succ (θ l v : ℝ) (t : ℕ) (h : Π i : Iic (t + 1), X i) :
    weight (c := c) (g := g) K θ l v (t + 1) h =
      weight (c := c) (g := g) K θ l v t (frestrictLe₂ (Nat.le_succ t) h) *
        factor (c := c) (g := g) K θ l v t (frestrictLe₂ (Nat.le_succ t) h)
          (h ⟨t + 1, mem_Iic.2 le_rfl⟩) := by
  simp only [weight, factor]
  rw [trialStats_succ]
  split_ifs with hc
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · rw [mul_one]

variable [∀ n, MeasurableSpace (X n)]

/-- **For measurable trial rules and outcomes, $K$, reals $\theta$, $\lambda$, $v$ and a time $t$,
the weight is a measurable function of the history up to $t$.**

Source: derived here. -/
theorem measurable_weight
    (hc : ∀ t, Measurable fun p : (Π i : Iic t, X i) × X (t + 1) => c t p.1 p.2)
    (hg : ∀ t, Measurable fun p : (Π i : Iic t, X i) × X (t + 1) => g t p.1 p.2)
    (θ l v : ℝ) (t : ℕ) : Measurable (weight (c := c) (g := g) K θ l v t) := by
  have hs := measurable_trialStats K hc hg t
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
  have hn : Measurable fun h => ((trialStats c g K t h).1 : ℝ) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_fst.comp hs)
  exact (measurable_const.mul ((measurable_snd.comp hs).sub (hn.mul_const θ))).sub
    (hn.mul_const _)

/-- **For measurable trial rules and outcomes, $K$, reals $\theta$, $\lambda$, $v$ and a time $t$,
the factor of the step $t$ is a measurable function of the history and the new point.**

Source: derived here. -/
theorem measurable_factor
    (hc : ∀ t, Measurable fun p : (Π i : Iic t, X i) × X (t + 1) => c t p.1 p.2)
    (hg : ∀ t, Measurable fun p : (Π i : Iic t, X i) × X (t + 1) => g t p.1 p.2)
    (θ l v : ℝ) (t : ℕ) :
    Measurable fun p : (Π i : Iic t, X i) × X (t + 1) =>
      factor (c := c) (g := g) K θ l v t p.1 p.2 := by
  have hs : Measurable fun p : (Π i : Iic t, X i) × X (t + 1) => trialStats c g K t p.1 :=
    (measurable_trialStats K hc hg t).comp measurable_fst
  refine Measurable.ite ?_ ?_ measurable_const
  · exact ((hc t) (measurableSet_singleton true)).inter
      (measurableSet_lt (measurable_fst.comp hs) measurable_const)
  · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul ((hg t).sub_const θ)).sub_const _))

variable {κ : (t : ℕ) → Kernel (Π i : Iic t, X i) (X (t + 1))} [∀ t, IsMarkovKernel (κ t)]
  {μ₀ : Measure (X 0)} [IsProbabilityMeasure μ₀]

/-- **For a process with probability start law $\mu_0$ and Markov kernels $\kappa_t$, let the
measurable trial rule $c_t(h,x)$ and real outcome $g_t(h,x)$ depend on history $h$ and the new
point $x$. For fixed real $\theta,\lambda,v$, let $F_t(h,x)$ be
$e^{\lambda(g_t(h,x)-\theta)-\lambda^2v/2}$ on trials and $1$ otherwise. If
$\int F_t(h,x)\,\kappa_t(h,dx)\le1$ at every time and history, then for every nonnegative
integer $K$ and time $t$ the weight $e^{\lambda(S-n\theta)-n\lambda^2v/2}$ has mean at most $1$,
where $n$ counts trials among steps $s<t$ up to $K$ and $S$ sums the first $n$ trial outcomes.**

Source: derived here; in substance the supermartingale argument of K. Azuma, "Weighted sums of
certain dependent random variables", *Tohoku Mathematical Journal* 19 (1967), 357–367. -/
theorem lintegral_weight_le
    (hc : ∀ t, Measurable fun p : (Π i : Iic t, X i) × X (t + 1) => c t p.1 p.2)
    (hg : ∀ t, Measurable fun p : (Π i : Iic t, X i) × X (t + 1) => g t p.1 p.2)
    (θ l v : ℝ)
    (hmgf : ∀ t h, ∫⁻ x, (if c t h x = true then
      ENNReal.ofReal (Real.exp (l * (g t h x - θ) - l ^ 2 * v / 2)) else 1) ∂κ t h ≤ 1)
    (t : ℕ) :
    ∫⁻ ω, weight (c := c) (g := g) K θ l v t (frestrictLe t ω) ∂Kernel.trajMeasure μ₀ κ ≤ 1 := by
  induction t with
  | zero =>
    have e : ∀ ω : Π n, X n, weight (c := c) (g := g) K θ l v 0 (frestrictLe 0 ω) = 1 := by
      intro ω
      simp [weight, trialStats_zero]
    simp only [e, lintegral_const, measure_univ, mul_one, le_refl]
  | succ t ih =>
    set P := Kernel.trajMeasure μ₀ κ
    have e : ∀ ω : Π n, X n, weight (c := c) (g := g) K θ l v (t + 1) (frestrictLe (t + 1) ω) =
        weight (c := c) (g := g) K θ l v t (frestrictLe t ω) *
          factor (c := c) (g := g) K θ l v t (frestrictLe t ω) (ω (t + 1)) := by
      intro ω
      rw [weight_succ]
      have h1 : frestrictLe₂ (Nat.le_succ t) (frestrictLe (t + 1) ω) = frestrictLe t ω :=
        congrFun (frestrictLe₂_comp_frestrictLe (Nat.le_succ t)) ω
      rw [h1]
      rfl
    simp only [e]
    have hW := measurable_weight K hc hg θ l v t
    have hF := measurable_factor K hc hg θ l v t
    have hmap : Measurable fun ω : Π n, X n => (frestrictLe t ω, ω (t + 1)) :=
      (measurable_frestrictLe t).prodMk (measurable_pi_apply _)
    have hbound : ∀ h, ∫⁻ x, factor (c := c) (g := g) K θ l v t h x ∂κ t h ≤ 1 := by
      intro h
      by_cases hK : (trialStats c g K t h).1 < K
      · have e2 : (fun x => factor (c := c) (g := g) K θ l v t h x) = fun x =>
            if c t h x = true then
              ENNReal.ofReal (Real.exp (l * (g t h x - θ) - l ^ 2 * v / 2)) else 1 := by
          funext x
          by_cases hcx : c t h x = true
          · simp [factor, hcx, hK]
          · simp [factor, hcx]
        rw [e2]
        exact hmgf t h
      · have e2 : (fun x => factor (c := c) (g := g) K θ l v t h x) = fun _ => 1 := by
          funext x
          simp [factor, hK]
        rw [e2, lintegral_const, measure_univ, mul_one]
    calc ∫⁻ ω, weight (c := c) (g := g) K θ l v t (frestrictLe t ω) *
          factor (c := c) (g := g) K θ l v t (frestrictLe t ω) (ω (t + 1)) ∂P
        = ∫⁻ p, weight (c := c) (g := g) K θ l v t p.1 *
            factor (c := c) (g := g) K θ l v t p.1 p.2
            ∂(P.map fun ω => (frestrictLe t ω, ω (t + 1))) :=
          (lintegral_map ((hW.comp measurable_fst).mul hF) hmap).symm
      _ = ∫⁻ p, weight (c := c) (g := g) K θ l v t p.1 *
            factor (c := c) (g := g) K θ l v t p.1 p.2 ∂(P.map (frestrictLe t) ⊗ₘ κ t) := by
          rw [Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
      _ = ∫⁻ h, ∫⁻ x, weight (c := c) (g := g) K θ l v t h *
            factor (c := c) (g := g) K θ l v t h x ∂κ t h ∂P.map (frestrictLe t) :=
          Measure.lintegral_compProd ((hW.comp measurable_fst).mul hF)
      _ = ∫⁻ h, weight (c := c) (g := g) K θ l v t h *
            ∫⁻ x, factor (c := c) (g := g) K θ l v t h x ∂κ t h ∂P.map (frestrictLe t) := by
          congr 1
          funext h
          exact lintegral_const_mul _ (hF.comp measurable_prodMk_left)
      _ ≤ ∫⁻ h, weight (c := c) (g := g) K θ l v t h ∂P.map (frestrictLe t) :=
          lintegral_mono fun h => mul_le_of_le_one_right' (hbound h)
      _ = ∫⁻ ω, weight (c := c) (g := g) K θ l v t (frestrictLe t ω) ∂P :=
          lintegral_map hW (measurable_frestrictLe t)
      _ ≤ 1 := ih

end ProbabilityTheory.FirstTrials
