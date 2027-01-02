/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineClassification
public import CSLibExt.MachineLearning.PACLearning.Occam
import Mathlib.Data.Fin.Tuple.Take

/-!
# Expected errors of the hypotheses of an online learner on independent examples

Let $A$ be a deterministic online learner for binary classification on a measurable space $X$: it
predicts the label of the current instance from the earlier examples. Assume that its prediction
is jointly measurable in the sample and the instance at every sample size. Let $D$ be a
probability law on $X \times \{0, 1\}$, $S = (z_0, \dots, z_{m-1})$ a sample of $m$ independent
draws from $D$, and $h_t$ the hypothesis of $A$ after the first $t$ examples, $0 \le t \le m$.

* The expected number of mistakes of $A$ on $n$ independent draws is the sum over $t < n$ of the
  expected error of its hypothesis after $t$ draws (`lintegral_mistakes_eq`): that hypothesis
  depends only on the first $t$ examples, so its error is the probability that $A$ errs on the
  fresh example $z_t$.
* If $A$ makes at most $M$ mistakes on every sequence realized by a class $C$ and $D$ is realized
  by $C$, then $\sum_{t \le m} \mathbb{E}[\mathrm{err}_D(h_t)] \le M$, so the hypothesis of a
  uniformly random prefix has expected error at most $M/(m + 1)$
  (`sum_lintegral_error_take_le`).
* The prefix hypotheses and their errors are measurable (`measurable_take`, `measurable_error`).

## References

* N. Littlestone, From on-line to batch learning, *Proceedings of the Second Annual Workshop on
  Computational Learning Theory* (1989).
* N. Cesa-Bianchi, A. Conconi and C. Gentile, On the generalization ability of on-line learning
  algorithms, *IEEE Transactions on Information Theory* 50 (2004).
-/

@[expose] public section

open MeasureTheory
open Cslib.MachineLearning.PACLearning
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.OnlineClassification

variable {X : Type*} [MeasurableSpace X]

/-! ### Prefix hypotheses and their errors -/

omit [MeasurableSpace X] in
-- The examples of a sample of size `n + 1` are those of its first `n` coordinates, then the last.
private theorem ofFn_eq_init_append {n : ℕ} (S : Fin (n + 1) → X × Bool) :
    List.ofFn S = List.ofFn (Fin.init S) ++ [S (Fin.last n)] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

/-- **Prefix hypotheses are jointly measurable: let $A$ be a deterministic online learner whose
prediction is jointly measurable in the sample and the instance at every sample size, and
$t \le n$. Then the prediction of $A$ from the first $t$ examples of a sample of size $n$ is jointly
measurable in the sample and the instance.**

Source: derived here. -/
theorem measurable_take {A : List (X × Bool) → X → Bool}
    (hA : ∀ n, Measurable fun p : (Fin n → X × Bool) × X ↦ A (List.ofFn p.1) p.2)
    {n t : ℕ} (ht : t ≤ n) :
    Measurable fun p : (Fin n → X × Bool) × X ↦ A ((List.ofFn p.1).take t) p.2 := by
  have : (fun p : (Fin n → X × Bool) × X ↦ A ((List.ofFn p.1).take t) p.2) =
      (fun p : (Fin t → X × Bool) × X ↦ A (List.ofFn p.1) p.2) ∘
        fun p ↦ (Fin.take t ht p.1, p.2) := by
    funext p
    simp only [Function.comp_apply, Fin.ofFn_take_eq_take_ofFn]
  rw [this]
  refine (hA t).comp (Measurable.prodMk ?_ measurable_snd)
  exact measurable_pi_iff.2 fun j ↦ (measurable_pi_apply _).comp measurable_fst

/-- **Error of a measurable family of classifiers: for classifiers $h_\omega$ on $X$ jointly
measurable in the parameter $\omega$ and the instance, and a finite measure $D$ on
$X \times \{0, 1\}$, the error $D\{(x, y) \mid h_\omega(x) \ne y\}$ is measurable in $\omega$.**

Source: derived here. -/
theorem measurable_error {Ω : Type*} [MeasurableSpace Ω] {h : Ω → X → Bool}
    (hh : Measurable fun p : Ω × X ↦ h p.1 p.2) (D : Measure (X × Bool)) [IsFiniteMeasure D] :
    Measurable fun ω ↦ error D (h ω) := by
  have hset : MeasurableSet {q : Ω × (X × Bool) | h q.1 q.2.1 ≠ q.2.2} := by
    refine (measurableSet_eq_fun ?_ (measurable_snd.snd)).compl
    exact hh.comp (measurable_fst.prodMk measurable_snd.fst)
  exact measurable_measure_prodMk_left hset

-- Splitting the last coordinate of a sample of size `n + 1`.
private theorem lintegral_pi_succ (D : Measure (X × Bool)) [IsProbabilityMeasure D] {n : ℕ}
    {g : (Fin n → X × Bool) → X × Bool → ℝ≥0∞} (hg : Measurable fun q : _ × _ ↦ g q.1 q.2) :
    ∫⁻ S, g (Fin.init S) (S (Fin.last n)) ∂(Measure.pi fun _ : Fin (n + 1) ↦ D) =
      ∫⁻ u, ∫⁻ z, g u z ∂D ∂(Measure.pi fun _ : Fin n ↦ D) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ D) (Fin.last n)
  have hG : Measurable fun q : (X × Bool) × (Fin n → X × Bool) ↦ g q.2 q.1 :=
    hg.comp (measurable_snd.prodMk measurable_fst)
  rw [← lintegral_prod_symm' _ hG, ← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  congr 1 with S
  change g (Fin.init S) (S (Fin.last n)) = g (Fin.removeNth (Fin.last n) S) (S (Fin.last n))
  rw [Fin.removeNth_last]

-- The first `n` coordinates of a sample of size `n + 1` have the law of a sample of size `n`.
private theorem lintegral_pi_init (D : Measure (X × Bool)) [IsProbabilityMeasure D] {n : ℕ}
    {f : (Fin n → X × Bool) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ S, f (Fin.init S) ∂(Measure.pi fun _ : Fin (n + 1) ↦ D) =
      ∫⁻ u, f u ∂(Measure.pi fun _ : Fin n ↦ D) := by
  have := lintegral_pi_succ D (g := fun u _ ↦ f u) (hf.comp measurable_fst)
  simpa [lintegral_const, measure_univ] using this

-- The number of mistakes on a sample is measurable.
private theorem measurable_mistakes {A : List (X × Bool) → X → Bool}
    (hA : ∀ n, Measurable fun p : (Fin n → X × Bool) × X ↦ A (List.ofFn p.1) p.2) (n : ℕ) :
    Measurable fun S : Fin n → X × Bool ↦ mistakes A (List.ofFn S) := by
  induction n with
  | zero => exact Subsingleton.measurable
  | succ n ih =>
    have heq : (fun S : Fin (n + 1) → X × Bool ↦ mistakes A (List.ofFn S)) = fun S ↦
        mistakes A (List.ofFn (Fin.init S)) +
          if A (List.ofFn (Fin.init S)) (S (Fin.last n)).1 = (S (Fin.last n)).2 then 0 else 1 := by
      funext S
      rw [ofFn_eq_init_append, mistakes_append_singleton]
    rw [heq]
    have hinit : Measurable fun S : Fin (n + 1) → X × Bool ↦ Fin.init S :=
      measurable_pi_iff.2 fun j ↦ measurable_pi_apply _
    refine (ih.comp hinit).add (Measurable.ite ?_ measurable_const measurable_const)
    exact measurableSet_eq_fun ((hA n).comp (hinit.prodMk ((measurable_pi_apply _).fst)))
      ((measurable_pi_apply _).snd)

/-- **Expected mistakes of an online learner on independent examples: for a deterministic online
learner $A$ whose prediction is jointly measurable in the sample and the instance at every sample
size, a probability law $D$ on $X \times \{0, 1\}$ and $n \in \mathbb{N}$, the expected number of
mistakes of $A$ on $n$ independent draws from $D$ is the sum over $t < n$ of the expected error of
the hypothesis of $A$ after $t$ independent draws from $D$.**

Source: in substance, N. Littlestone, From on-line to batch learning, *Proceedings of the Second
Annual Workshop on Computational Learning Theory* (1989). -/
theorem lintegral_mistakes_eq {A : List (X × Bool) → X → Bool}
    (hA : ∀ n, Measurable fun p : (Fin n → X × Bool) × X ↦ A (List.ofFn p.1) p.2)
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] (n : ℕ) :
    ∫⁻ S, (mistakes A (List.ofFn S) : ℝ≥0∞) ∂(Measure.pi fun _ : Fin n ↦ D) =
      ∑ t ∈ Finset.range n,
        ∫⁻ u, error D (A (List.ofFn u)) ∂(Measure.pi fun _ : Fin t ↦ D) := by
  induction n with
  | zero => simp [List.ofFn_zero]
  | succ n ih =>
    have hset : ∀ u : Fin n → X × Bool, MeasurableSet {p : X × Bool | A (List.ofFn u) p.1 ≠ p.2} :=
      fun u ↦ (measurableSet_eq_fun (((hA n).comp (measurable_const.prodMk measurable_id)).comp
        measurable_fst) measurable_snd).compl
    have hm : Measurable fun u : Fin n → X × Bool ↦ (mistakes A (List.ofFn u) : ℝ≥0∞) :=
      (measurable_of_countable _).comp (measurable_mistakes hA n)
    have hind : Measurable fun q : (Fin n → X × Bool) × (X × Bool) ↦
        {p : X × Bool | A (List.ofFn q.1) p.1 ≠ p.2}.indicator (1 : X × Bool → ℝ≥0∞) q.2 := by
      have heq : (fun q : (Fin n → X × Bool) × (X × Bool) ↦
          {p : X × Bool | A (List.ofFn q.1) p.1 ≠ p.2}.indicator (1 : X × Bool → ℝ≥0∞) q.2) =
          {q : (Fin n → X × Bool) × (X × Bool) | A (List.ofFn q.1) q.2.1 ≠ q.2.2}.indicator 1 := by
        funext q
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
      rw [heq]
      exact measurable_one.indicator (measurableSet_eq_fun
        ((hA n).comp (measurable_fst.prodMk measurable_snd.fst)) measurable_snd.snd).compl
    have hsplit := lintegral_pi_succ D (g := fun u z ↦ (mistakes A (List.ofFn u) : ℝ≥0∞) +
      {p : X × Bool | A (List.ofFn u) p.1 ≠ p.2}.indicator 1 z) ((hm.comp measurable_fst).add hind)
    have hlhs : (fun S : Fin (n + 1) → X × Bool ↦ (mistakes A (List.ofFn S) : ℝ≥0∞)) = fun S ↦
        (mistakes A (List.ofFn (Fin.init S)) : ℝ≥0∞) +
          {p : X × Bool | A (List.ofFn (Fin.init S)) p.1 ≠ p.2}.indicator 1 (S (Fin.last n)) := by
      funext S
      rw [ofFn_eq_init_append, mistakes_append_singleton]
      by_cases h : A (List.ofFn (Fin.init S)) (S (Fin.last n)).1 = (S (Fin.last n)).2
      · simp [h]
      · simp [h]
    have hin : ∀ u : Fin n → X × Bool, ∫⁻ z, ((mistakes A (List.ofFn u) : ℝ≥0∞) +
        {p : X × Bool | A (List.ofFn u) p.1 ≠ p.2}.indicator 1 z) ∂D =
        (mistakes A (List.ofFn u) : ℝ≥0∞) + error D (A (List.ofFn u)) := fun u ↦ by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_indicator_one (hset u)]
      rfl
    rw [hlhs, hsplit, Finset.sum_range_succ, ← ih]
    simp_rw [hin]
    rw [lintegral_add_left hm]

-- The hypothesis on the first `t` examples of a sample of size `m ≥ t` has the law of the
-- hypothesis on a sample of size `t`.
private theorem lintegral_error_take {A : List (X × Bool) → X → Bool}
    (hA : ∀ n, Measurable fun p : (Fin n → X × Bool) × X ↦ A (List.ofFn p.1) p.2)
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] {m t : ℕ} (ht : t ≤ m) :
    ∫⁻ S, error D (A ((List.ofFn S).take t)) ∂(Measure.pi fun _ : Fin m ↦ D) =
      ∫⁻ u, error D (A (List.ofFn u)) ∂(Measure.pi fun _ : Fin t ↦ D) := by
  induction m with
  | zero =>
    obtain rfl : t = 0 := by omega
    simp [List.ofFn_zero]
  | succ m ih =>
    rcases Nat.lt_or_ge t (m + 1) with hlt | hge
    · have heq : (fun S : Fin (m + 1) → X × Bool ↦ error D (A ((List.ofFn S).take t))) =
          fun S ↦ error D (A ((List.ofFn (Fin.init S)).take t)) := by
        funext S
        rw [ofFn_eq_init_append, List.take_append_of_le_length (by simp; omega)]
      rw [heq, lintegral_pi_init D (f := fun u ↦ error D (A ((List.ofFn u).take t)))
        (measurable_error (h := fun u x ↦ A ((List.ofFn u).take t) x)
          (measurable_take hA (by omega)) D), ih (by omega)]
    · obtain rfl : t = m + 1 := by omega
      congr 1 with S
      rw [List.take_of_length_le (by simp)]

/-- **Prefix hypotheses of a learner with a mistake bound: let $A$ be a deterministic online
learner whose prediction is jointly measurable in the sample and the instance at every sample size
and which makes at most $M$ mistakes on every sequence realized by a class $C$, and let $D$ be a
probability law on $X \times \{0, 1\}$ realized by $C$. On $m$ independent draws from $D$, the
hypotheses $h_t$ of $A$ after the first $t$ examples, $0 \le t \le m$, satisfy
$\sum_{t \le m} \mathbb{E}[\mathrm{err}_D(h_t)] \le M$, and their average expected error is at
most $M/(m + 1)$.**

Source: in substance, N. Littlestone, From on-line to batch learning, *Proceedings of the Second
Annual Workshop on Computational Learning Theory* (1989); N. Cesa-Bianchi, A. Conconi and
C. Gentile, On the generalization ability of on-line learning algorithms, *IEEE Transactions on
Information Theory* 50 (2004). -/
theorem sum_lintegral_error_take_le {A : List (X × Bool) → X → Bool}
    (hA : ∀ n, Measurable fun p : (Fin n → X × Bool) × X ↦ A (List.ofFn p.1) p.2)
    {C : ConceptClass X Bool} {M : ℕ}
    (hM : ∀ S : List (X × Bool), Realizable C (fun t : Fin S.length ↦ S[t]) → mistakes A S ≤ M)
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] (hD : D ∈ realizableFamily C) (m : ℕ) :
    ∑ t ∈ Finset.range (m + 1),
      ∫⁻ S, error D (A ((List.ofFn S).take t)) ∂(Measure.pi fun _ : Fin m ↦ D) ≤ M ∧
    (∑ t ∈ Finset.range (m + 1),
      ∫⁻ S, error D (A ((List.ofFn S).take t)) ∂(Measure.pi fun _ : Fin m ↦ D)) / (m + 1) ≤
      M / (m + 1) := by
  suffices h : ∑ t ∈ Finset.range (m + 1),
      ∫⁻ S, error D (A ((List.ofFn S).take t)) ∂(Measure.pi fun _ : Fin m ↦ D) ≤ M from
    ⟨h, ENNReal.div_le_div_right h _⟩
  obtain ⟨c, hc, hc0⟩ := hD
  -- Almost every sample is labelled by the target, so the learner makes at most `M` mistakes.
  have hlab : ∀ᵐ S ∂(Measure.pi fun _ : Fin (m + 1) ↦ D), ∀ j, c (S j).1 = (S j).2 :=
    ae_all_iff.2 fun j ↦ by
      have h0 : (Measure.pi fun _ : Fin (m + 1) ↦ D)
          (Function.eval j ⁻¹' {p : X × Bool | c p.1 ≠ p.2}) = 0 :=
        Measure.pi_eval_preimage_null _ hc0
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with S hS
      simpa using hS
  have hae : ∀ᵐ S ∂(Measure.pi fun _ : Fin (m + 1) ↦ D),
      (mistakes A (List.ofFn S) : ℝ≥0∞) ≤ M := by
    filter_upwards [hlab] with S hS
    have hreal : Realizable C (fun t : Fin (List.ofFn S).length ↦ (List.ofFn S)[t]) :=
      ⟨c, hc, fun t ↦ by simp only [Fin.getElem_fin, List.getElem_ofFn]; exact (hS _).symm⟩
    exact_mod_cast hM _ hreal
  calc ∑ t ∈ Finset.range (m + 1),
        ∫⁻ S, error D (A ((List.ofFn S).take t)) ∂(Measure.pi fun _ : Fin m ↦ D)
      = ∑ t ∈ Finset.range (m + 1),
          ∫⁻ u, error D (A (List.ofFn u)) ∂(Measure.pi fun _ : Fin t ↦ D) :=
        Finset.sum_congr rfl fun t ht ↦
          lintegral_error_take hA D (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
    _ = ∫⁻ S, (mistakes A (List.ofFn S) : ℝ≥0∞) ∂(Measure.pi fun _ : Fin (m + 1) ↦ D) :=
        (lintegral_mistakes_eq hA D (m + 1)).symm
    _ ≤ ∫⁻ _, (M : ℝ≥0∞) ∂(Measure.pi fun _ : Fin (m + 1) ↦ D) := lintegral_mono_ae hae
    _ = M := by simp

end Cslib.MachineLearning.OnlineClassification
