/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.RiskBridge
public import CSLibExt.MachineLearning.PACLearning.UniformConvergence
import CSLibExt.MachineLearning.PACLearning.UniformConvergenceERM

/-!
# Structural risk minimization over a countable union of classes

Let $\mathcal H_0, \mathcal H_1, \dots$ be classes of binary classifiers on a measurable space $X$
with measurable misclassification sets, with the 0-1 loss, and let $N_n(\varepsilon, \delta)$ be a
uniform convergence bound for $\mathcal H_n$: for $\varepsilon, \delta \in (0, 1)$, a sample of
$m \ge N_n(\varepsilon, \delta)$ independent draws from any law is
$\varepsilon$-representative for $\mathcal H_n$ with probability at least $1 - \delta$. Fix a
sample size $m \ge 1$, a confidence $\delta \in (0, 1)$ and weights $w_n \in (0, 1]$ with
$\sum_n w_n \le 1$, and let $\varepsilon_n$ be the least element of
$\{\varepsilon \in (0, 1) \mid N_n(\varepsilon, w_n\delta) \le m\} \cup \{1\}$, when it exists.

* With probability at least $1 - \delta$, for every $n$ and every $h \in \mathcal H_n$,
  $|L_D(h) - L_S(h)| \le \varepsilon_n$, and these samples form a measurable set, the intersection
  over $n$ of the sets of $\varepsilon_n$-representative samples for $\mathcal H_n$
  (`measureReal_forall_isRepresentative_ge`). Only $\varepsilon_n = 1$ or
  $N_n(\varepsilon_n, w_n\delta) \le m$ is used here.
* On each such sample, let $n(g)$ be the least index with $g \in \mathcal H_{n(g)}$. Every
  minimizer $\hat g$ of $L_S(g) + \varepsilon_{n(g)}$ over the union satisfies
  $L_D(\hat g) \le L_D(h) + \varepsilon$ for every $\varepsilon \in (0, 1)$ and every $h$ in the
  union with $m \ge N_{n(h)}(\varepsilon/2, w_{n(h)}\delta)$, however the minimizer is chosen
  (`risk_le_add_of_isLeast_penalized`).

Here $L_D$ is the risk under the law $D$ and $L_S$ the empirical risk on the sample $S$. The
accuracy usually defined is the least $\varepsilon \in (0, 1)$ with
$N_n(\varepsilon, w_n\delta) \le m$; when it exists it is below $1$, so it equals
$\varepsilon_n$. The value $1$ is added because for fixed $m$ that set is empty for the classes
that need more than $m$ examples, and the bound $|L_D(h) - L_S(h)| \le 1$ holds for every 0-1
loss. With $N_n$ the least uniform convergence bound and the weights $w_n = 6/(\pi^2 (n+1)^2)$,
whose sum is $1$, these are the bounds of structural risk minimization. The rule depends on
$\delta$, so the guarantee is for the rule with this confidence; it does not make one such rule a
learner for every confidence.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014).
-/

@[expose] public section

open MeasureTheory Real
open CSLibExt.MachineLearning.GeneralizationBounds (empiricalRisk risk)

namespace Cslib.MachineLearning.PACLearning

variable {X : Type*} [MeasurableSpace X]

-- The empirical and the population 0-1 risks of a classifier with a measurable misclassification
-- set differ by at most one.
private theorem abs_empiricalRisk_sub_risk_le_one {h : X → Bool}
    (hh : MeasurableSet {p : X × Bool | h p.1 ≠ p.2}) (D : Measure (X × Bool))
    [IsProbabilityMeasure D] {m : ℕ} [NeZero m] (S : Fin m → X × Bool) :
    |empiricalRisk zeroOneLoss S h - risk zeroOneLoss D h| ≤ 1 := by
  have h01 : ∀ z, zeroOneLoss h z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦ by
    unfold zeroOneLoss
    by_cases hz : z ∈ {p : X × Bool | h p.1 ≠ p.2}
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz]
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have he0 : 0 ≤ empiricalRisk zeroOneLoss S h :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ (h01 (S j)).1)
  have he1 : empiricalRisk zeroOneLoss S h ≤ 1 := by
    rw [empiricalRisk, one_div, inv_mul_le_iff₀ hmR, mul_one]
    calc ∑ j, zeroOneLoss h (S j) ≤ ∑ _j : Fin m, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ (h01 (S j)).2
      _ = m := by simp
  have hr0 : 0 ≤ risk zeroOneLoss D h := integral_nonneg fun z ↦ (h01 z).1
  have hr1 : risk zeroOneLoss D h ≤ 1 := by
    rw [risk_zeroOneLoss_eq_toReal_error D h hh]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one]; exact prob_le_one)
  rw [abs_le]
  constructor <;> linarith

/-- **The classes of a countable union are representative together: let
$\mathcal H_0, \mathcal H_1, \dots$ be classes of binary classifiers on $X$ with measurable
misclassification sets, $N_n$ a uniform convergence bound for the 0-1 loss on $\mathcal H_n$, $D$
a probability law on $X \times \{0, 1\}$, $m \ge 1$, $\delta \in (0, 1)$, $w_n \in (0, 1]$
summable weights with $\sum_n w_n \le 1$, and $\varepsilon_n$ accuracies with
$\varepsilon_n = 1$, or $\varepsilon_n \in (0, 1)$ and $N_n(\varepsilon_n, w_n\delta) \le m$.
Then the samples $S$ of $m$ independent draws from $D$ with $|L_D(h) - L_S(h)| \le \varepsilon_n$
for every $n$ and every $h \in \mathcal H_n$ form a measurable set of probability at least
$1 - \delta$.** Here $L_D$ is the risk and $L_S$ the empirical risk.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem measureReal_forall_isRepresentative_ge (Hs : ℕ → ConceptClass X Bool)
    (hmeas : ∀ n, ∀ h ∈ Hs n, MeasurableSet {p : X × Bool | h p.1 ≠ p.2})
    (N : ℕ → ℝ → ℝ → ℕ)
    (hN : ∀ n, IsUniformConvergenceBound (fun h : Hs n ↦ zeroOneLoss (h : X → Bool)) (N n))
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] (m : ℕ) [NeZero m] {δ : ℝ}
    (hδ : δ ∈ Set.Ioo 0 1) {w : ℕ → ℝ} (hw : ∀ n, w n ∈ Set.Ioc 0 1) (hws : Summable w)
    (hw1 : ∑' n, w n ≤ 1) {ε : ℕ → ℝ}
    (hε : ∀ n, ε n = 1 ∨ (ε n ∈ Set.Ioo 0 1 ∧ N n (ε n) (w n * δ) ≤ m)) :
    MeasurableSet {S : Fin m → X × Bool | ∀ n,
        IsRepresentative (fun h : Hs n ↦ zeroOneLoss (h : X → Bool)) D S (ε n)} ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real {S | ∀ n,
        IsRepresentative (fun h : Hs n ↦ zeroOneLoss (h : X → Bool)) D S (ε n)} := by
  set Pm := Measure.pi fun _ : Fin m ↦ D with hPm
  set G : ℕ → Set (Fin m → X × Bool) := fun n ↦
    {S | IsRepresentative (fun h : Hs n ↦ zeroOneLoss (h : X → Bool)) D S (ε n)} with hG
  have hwδ : ∀ n, w n * δ ∈ Set.Ioo 0 1 := fun n ↦
    ⟨mul_pos (hw n).1 hδ.1, by nlinarith [(hw n).1, (hw n).2, hδ.1, hδ.2]⟩
  -- Each class is representative at its level, outside an event of measure at most `w n * δ`.
  have hclass : ∀ n, MeasurableSet (G n) ∧ Pm (G n)ᶜ ≤ ENNReal.ofReal (w n * δ) := fun n ↦ by
    rcases hε n with h1 | ⟨hεn, hNn⟩
    · have huniv : G n = Set.univ := Set.eq_univ_of_forall fun S ↦ fun h ↦
        ⟨(integrable_const (1 : ℝ)).indicator (hmeas n h h.2), by
          rw [h1]; exact abs_empiricalRisk_sub_risk_le_one (hmeas n h h.2) D S⟩
      rw [huniv, Set.compl_univ, measure_empty]
      exact ⟨MeasurableSet.univ, bot_le⟩
    · exact ⟨(hN n (ε n) (w n * δ) hεn (hwδ n) D m hNn).1,
        measure_nonRepresentative_le_of_isUniformConvergenceBound _ (N n) hεn (hwδ n) D (hN n)
          hNn⟩
  have hmeasI : MeasurableSet (⋂ n, G n) := MeasurableSet.iInter fun n ↦ (hclass n).1
  have hset : {S : Fin m → X × Bool | ∀ n,
      IsRepresentative (fun h : Hs n ↦ zeroOneLoss (h : X → Bool)) D S (ε n)} = ⋂ n, G n := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, hG]
  rw [hset]
  refine ⟨hmeasI, ?_⟩
  -- The weighted union bound.
  have hcompl : Pm (⋂ n, G n)ᶜ ≤ ENNReal.ofReal δ := by
    rw [Set.compl_iInter]
    calc Pm (⋃ n, (G n)ᶜ) ≤ ∑' n, Pm (G n)ᶜ := measure_iUnion_le _
      _ ≤ ∑' n, ENNReal.ofReal (w n * δ) := tsum_le_tsum fun n ↦ (hclass n).2
      _ = ENNReal.ofReal (∑' n, w n * δ) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (hwδ n).1.le) (hws.mul_right δ)).symm
      _ ≤ ENNReal.ofReal δ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_right]
          nlinarith [hδ.1]
  have hreal : Pm.real (⋂ n, G n)ᶜ ≤ δ := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hδ.1.le hcompl
  rw [probReal_compl_eq_one_sub hmeasI] at hreal
  linarith

/-- **Structural risk minimization: let $\mathcal H_0, \mathcal H_1, \dots$ be classes of binary
classifiers on $X$, $N_n : \mathbb{R}^2 \to \mathbb{N}$ functions, $D$ a probability law on
$X \times \{0, 1\}$, $m \ge 1$, $\delta, w_n \in \mathbb{R}$, $\varepsilon_n$ the least element
of $\{\varepsilon \in (0, 1) \mid N_n(\varepsilon, w_n\delta) \le m\} \cup \{1\}$, and $n(g)$
the least index with $g \in \mathcal H_{n(g)}$, for $g$ in the union. Let $S$ be a sample of size
$m$ with $|L_D(h) - L_S(h)| \le \varepsilon_n$ for every $n$ and every $h \in \mathcal H_n$, and
$\hat g$ a minimizer of $L_S(g) + \varepsilon_{n(g)}$ over the union. Then
$L_D(\hat g) \le L_D(h) + \varepsilon$ for every $\varepsilon \in (0, 1)$ and every $h$ in the
union with $N_{n(h)}(\varepsilon/2, w_{n(h)}\delta) \le m$.** Here $L_D$ is the risk and $L_S$ the
empirical risk of the 0-1 loss.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014). -/
theorem risk_le_add_of_isLeast_penalized (Hs : ℕ → ConceptClass X Bool) (N : ℕ → ℝ → ℝ → ℕ)
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] (m : ℕ) [NeZero m] (δ : ℝ) (w : ℕ → ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, IsLeast ({e | e ∈ Set.Ioo 0 1 ∧ N n e (w n * δ) ≤ m} ∪ {1}) (ε n))
    {ι : (X → Bool) → ℕ} (hι : ∀ g ∈ ⋃ n, Hs n, IsLeast {n | g ∈ Hs n} (ι g))
    {S : Fin m → X × Bool}
    (hS : ∀ n, IsRepresentative (fun h : Hs n ↦ zeroOneLoss (h : X → Bool)) D S (ε n))
    {g : X → Bool} (hg : g ∈ ⋃ n, Hs n)
    (hmin : ∀ f ∈ ⋃ n, Hs n, empiricalRisk zeroOneLoss S g + ε (ι g) ≤
      empiricalRisk zeroOneLoss S f + ε (ι f))
    {e : ℝ} (he : e ∈ Set.Ioo 0 1) {h : X → Bool} (hh : h ∈ ⋃ n, Hs n)
    (hm : N (ι h) (e / 2) (w (ι h) * δ) ≤ m) :
    risk zeroOneLoss D g ≤ risk zeroOneLoss D h + e := by
  -- Every member of the union is representative in the class of its index.
  have hrep : ∀ f ∈ ⋃ n, Hs n,
      |empiricalRisk zeroOneLoss S f - risk zeroOneLoss D f| ≤ ε (ι f) := fun f hf ↦
    (hS (ι f) ⟨f, (hι f hf).1⟩).2
  have hg' := abs_le.1 (hrep g hg)
  have hh' := abs_le.1 (hrep h hh)
  have hle : ε (ι h) ≤ e / 2 :=
    (hε (ι h)).2 (Or.inl ⟨⟨by linarith [he.1], by linarith [he.2]⟩, hm⟩)
  have := hmin h hh
  linarith [hg'.1, hh'.2]

end Cslib.MachineLearning.PACLearning
