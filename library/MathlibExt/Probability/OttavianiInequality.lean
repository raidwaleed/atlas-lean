/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Moments.Variance
import MathlibExt.Probability.ClassicalLimitTheorems

/-!
# The largest partial sum against the last one

A running score is a sum of independent increments, for instance the difference of two systems over
the questions of a test. How much larger than its final value can its largest intermediate value be?
And when a series of independent terms settles in probability, does it settle for almost every
outcome?

The increments $X_0, X_1, \dots$ are independent random variables on a probability space
$(\Omega, P)$, real or with values in a separable normed abelian group $E$ with its Borel sets; no
symmetry, no moment and no common law are assumed unless said. The partial sums are
$S_k = X_0 + \dots + X_{k-1}$, so that $S_0 = 0$, and $S_n - S_k$ is the sum of the increments after
the first $k$.

* `max_norm_partial_sum_le`: for independent variables in a separable normed abelian group, if every
  later sum $S_n - S_k$, $1 \le k \le n$, has norm at least $s$ with probability at most $a$, then
  $(1 - a) P(\max_{1 \le k \le n} \|S_k\| \ge s + t) \le P(\|S_n\| > t)$, and with norm above $s$ in
  the condition the same holds with $P(\|S_n\| \ge t)$.
* `max_partial_sum_le`: the one-sided form for independent real variables: if
  $P(S_n - S_k \le -s) \le a$ for $1 \le k \le n$, then
  $(1 - a) P(\max_{1 \le k \le n} S_k \ge s + t) \le P(S_n > t)$, and with $<$ in the condition the
  same holds with $P(S_n \ge t)$.
* `max_partial_sum_le_of_variance`: for independent real variables with mean $0$, finite second
  moments and $\sum_{i < n} \mathbb{E}[X_i^2] \le v$, $P(\max_{1 \le k \le n} |S_k| \ge \sqrt{2v} +
  t) \le 2P(|S_n| \ge t)$ for every real $t$.
* `ae_tendsto_of_tendstoInMeasure`: for independent variables in a separable normed abelian group,
  partial sums that converge in probability converge almost surely, to the same limit.

**Reading.** For independent real increments, suppose that at every $1 \le k \le n$ the later change
$S_n - S_k$ exceeds $s$ in absolute value with probability at most $1/2$. Then the probability that
the running score $S_k$ reaches $s + t$ in absolute value at some $1 \le k \le n$ is at most twice
the probability that the final score $S_n$ reaches $t$ in absolute value; the price $s$ is a size
that every later change exceeds with probability at most $1/2$. The bound says something only for $a
< 1$. For example, if $X_0 = 1$, $X_1 = -1$ and $n = 2$, the largest partial sum is $1$ and the last
one is $0$. For $s < 1$ every admissible $a$ is at least $1$ under the strict condition; at $s = 1$
the strict condition allows $a = 0$, whereas the weak condition still requires $a \ge 1$. For
independent real increments with mean $0$, finite second moments and $\sum_{i < n} \mathbb{E}[X_i^2]
\le v$, one can take $s = \sqrt{2v}$ and $a = 1/2$, which gives $P(\max_k |S_k| \ge \sqrt{2v} + t)
\le 2P(|S_n| \ge t)$. For independent increments in a separable normed abelian group, a series
$\sum_i X_i$ whose partial sums converge in probability converges almost surely, to the same limit.

**Not claimed:** dependent increments, maxima over infinitely many partial sums in the first three
theorems, and rates of convergence.

## References

* R. M. Dudley, *Real Analysis and Probability*, Cambridge University Press, 2002 (not read;
  unverified): Ottaviani's inequality and Lévy's equivalence theorem for independent sums.
* P. Lévy, *Théorie de l'addition des variables aléatoires*, Gauthier-Villars, 1937 (not read;
  unverified): Lévy's maximal inequalities and his equivalence theorem for independent sums.
* K. Itô and M. Nisio, *On the convergence of sums of independent Banach space valued random
  variables*, Osaka Journal of Mathematics 5 (1968), 35–48 (not read; unverified): the same
  implication for separable Banach spaces.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace MathlibExt.Probability.OttavianiInequality

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

-- For the independent measurable increments on the probability space above, let `U` and `B`
-- be measurable subsets of `E`. Suppose for each `1 ≤ k ≤ n` that `S_k ∈ U` and `S_n - S_k ∉ B`
-- imply `T`, and that `P(S_n - S_k ∈ B) ≤ a`. Split the event of hitting `U` by the first such `k`.
private theorem first_passage {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (n : ℕ) {U B : Set E} (hU : MeasurableSet U) (hB : MeasurableSet B)
    {T : Set Ω} {a : ℝ}
    (hsub : ∀ k ∈ Icc 1 n, ∀ ω, ∑ i ∈ range k, X i ω ∈ U →
      ∑ i ∈ range n, X i ω - ∑ i ∈ range k, X i ω ∉ B → ω ∈ T)
    (hbad : ∀ k ∈ Icc 1 n, P.real {ω | ∑ i ∈ range n, X i ω - ∑ i ∈ range k, X i ω ∈ B} ≤ a) :
    (1 - a) * P.real {ω | ∃ k ∈ Icc 1 n, ∑ i ∈ range k, X i ω ∈ U} ≤ P.real T := by
  let S (k : ℕ) (ω : Ω) := ∑ i ∈ range k, X i ω
  let L (k : Icc 1 n) := S k ⁻¹' U
  let D := disjointed L
  let F (k : Icc 1 n) := {ω | S n ω - S k ω ∈ B}
  -- The first hit `D k` depends only on the first `k` variables, the bad increment `F k`
  -- only on the remaining ones.
  let m (i : ℕ) := MeasurableSpace.comap (X i) inferInstance
  have hle : ∀ i, m i ≤ (inferInstance : MeasurableSpace Ω) := fun i => (hX i).comap_le
  have hmeas_sum (s : Set ℕ) (t : Finset ℕ) (ht : ∀ i ∈ t, i ∈ s) :
      Measurable[⨆ i ∈ s, m i] fun ω => ∑ i ∈ t, X i ω :=
    Finset.measurable_sum _ fun i hi => (comap_measurable (X i)).mono
      (le_iSup₂ (f := fun i (_ : i ∈ s) => m i) i (ht i hi)) le_rfl
  have hD (k : Icc 1 n) : MeasurableSet[⨆ i ∈ Set.Iio k.val, m i] (D k) := by
    have hL (j : Icc 1 n) (hj : j ≤ k) : MeasurableSet[⨆ i ∈ Set.Iio k.val, m i] (L j) :=
      hmeas_sum _ (range j.val) (fun i hi => (mem_range.1 hi).trans_le hj) hU
    simp only [D, disjointed_eq_inter_compl]
    exact (hL k le_rfl).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
      (hL j hj.le).compl)
  have hF (k : Icc 1 n) : MeasurableSet[⨆ i ∈ Set.Ici k.val, m i] (F k) := by
    have h : F k = (fun ω => ∑ i ∈ Ico k.val n, X i ω) ⁻¹' B := by
      ext ω
      simp [F, S, Finset.sum_Ico_eq_sub _ (mem_Icc.1 k.property).2]
    rw [h]
    exact hmeas_sum _ _ (fun i hi => (mem_Ico.1 hi).1) hB
  have hamb {s : Set ℕ} {A : Set Ω} (hA : MeasurableSet[⨆ i ∈ s, m i] A) : MeasurableSet A :=
    (iSup₂_le fun i _ => hle i : (⨆ i ∈ s, m i) ≤ _) _ hA
  have hstep (k : Icc 1 n) : (1 - a) * P.real (D k) ≤ P.real (D k ∩ (F k)ᶜ) := by
    have hI := indep_iSup_of_disjoint hle hind.iIndep
      (S := Set.Iio k.val) (T := Set.Ici k.val) (Set.Iio_disjoint_Ici le_rfl)
    have hgood : 1 - a ≤ P.real (F k)ᶜ := by
      rw [probReal_compl_eq_one_sub (hamb (hF k))]
      exact sub_le_sub_left (hbad k k.property) 1
    rw [measureReal_def, measureReal_def, (Indep_iff _ _ _).1 hI _ _ (hD k) (hF k).compl,
      ENNReal.toReal_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hgood ENNReal.toReal_nonneg
  have hunion : {ω | ∃ k ∈ Icc 1 n, S k ω ∈ U} = ⋃ k, D k := by
    unfold D
    rw [iUnion_disjointed]
    ext ω
    simp [L, Set.mem_iUnion]
  rw [hunion, measureReal_iUnion_fintype (disjoint_disjointed L) (fun k => hamb (hD k)), mul_sum]
  calc ∑ k, (1 - a) * P.real (D k) ≤ ∑ k, P.real (D k ∩ (F k)ᶜ) := sum_le_sum fun k _ => hstep k
    _ = P.real (⋃ k, D k ∩ (F k)ᶜ) := by
        symm
        exact measureReal_iUnion_fintype (fun i j hij =>
          (disjoint_disjointed L hij).mono Set.inter_subset_left Set.inter_subset_left)
          fun k => (hamb (hD k)).inter (hamb (hF k)).compl
    _ ≤ P.real T := measureReal_mono (Set.iUnion_subset fun k ω h =>
        hsub k k.property ω (disjointed_subset L k h.1) h.2)

/-- **For independent random variables with values in a separable normed abelian group, a natural
number $n$ and real numbers $s$, $t$ and $a$: if for every $1 \le k \le n$ the later sum $S_n - S_k$
has norm at least $s$ with probability at most $a$, then
$(1 - a)\,P(\max_{1 \le k \le n} \|S_k\| \ge s + t) \le P(\|S_n\| > t)$; if instead it has norm
above $s$ with probability at most $a$, then
$(1 - a)\,P(\max_{1 \le k \le n} \|S_k\| \ge s + t) \le P(\|S_n\| \ge t)$.** Let $X_0, X_1, \dots$
be independent random variables on a probability space $(\Omega, P)$ with values in a separable
normed abelian group $E$, for instance $\mathbb{R}$ or $\mathbb{R}^d$ with a norm, with its Borel
sets, and let $S_k = X_0 + \dots + X_{k-1}$ be the sum of the first $k$ of them, so that $S_0 = 0$.
Let $n$ be a natural number and $s$, $t$, $a$ real numbers, and let $M$ be the event that
$\|S_k\| \ge s + t$ for some $1 \le k \le n$. Then:

1. if $P(\|S_n - S_k\| \ge s) \le a$ for every $1 \le k \le n$, then
   $(1 - a) P(M) \le P(\|S_n\| > t)$;
2. if $P(\|S_n - S_k\| > s) \le a$ for every $1 \le k \le n$, then
   $(1 - a) P(M) \le P(\|S_n\| \ge t)$.

For $n = 0$ the event $M$ is empty and both conditions are vacuous. For $n \ge 1$ the condition at
$k = n$ forces $a \ge 1$ when $s \le 0$ in item 1 or $s < 0$ in item 2; then the left side is at
most $0$. For $t < 0$ the events $\|S_n\| > t$ and $\|S_n\| \ge t$ are the whole space.

Source: the bound is Ottaviani's inequality, for which an account is in R. M. Dudley, *Real Analysis
and Probability*, Cambridge University Press, 2002 (not read; unverified). Derived here: the two
forms of the condition for every real $s$, $t$ and $a$, with their proofs. -/
theorem max_norm_partial_sum_le {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (n : ℕ) (s t a : ℝ) :
    ((∀ k ∈ Icc 1 n,
        P.real {ω | s ≤ ‖∑ i ∈ range n, X i ω - ∑ i ∈ range k, X i ω‖} ≤ a) →
      (1 - a) * P.real {ω | ∃ k ∈ Icc 1 n, s + t ≤ ‖∑ i ∈ range k, X i ω‖} ≤
        P.real {ω | t < ‖∑ i ∈ range n, X i ω‖}) ∧
    ((∀ k ∈ Icc 1 n,
        P.real {ω | s < ‖∑ i ∈ range n, X i ω - ∑ i ∈ range k, X i ω‖} ≤ a) →
      (1 - a) * P.real {ω | ∃ k ∈ Icc 1 n, s + t ≤ ‖∑ i ∈ range k, X i ω‖} ≤
        P.real {ω | t ≤ ‖∑ i ∈ range n, X i ω‖}) := by
  have hmU : MeasurableSet {x : E | s + t ≤ ‖x‖} := measurableSet_le measurable_const
    measurable_norm
  refine ⟨fun ha => first_passage hX hind n hmU (B := {x : E | s ≤ ‖x‖})
      (measurableSet_le measurable_const measurable_norm) (fun k _ ω hU hB => ?_) ha,
    fun ha => first_passage hX hind n hmU (B := {x : E | s < ‖x‖})
      (measurableSet_lt measurable_const measurable_norm) (fun k _ ω hU hB => ?_) ha⟩
  all_goals
    simp only [Set.mem_ofPred_eq] at hU hB ⊢
    have := norm_sub_norm_le (∑ i ∈ range k, X i ω) (∑ i ∈ range n, X i ω)
    rw [norm_sub_rev] at this
    linarith

/-- **For independent real random variables, a natural number $n$ and real numbers $s$, $t$ and $a$:
if for every $1 \le k \le n$ the later sum $S_n - S_k$ is at most $-s$ with probability at most $a$,
then $(1 - a)\,P(\max_{1 \le k \le n} S_k \ge s + t) \le P(S_n > t)$; if instead it is below $-s$
with probability at most $a$, then
$(1 - a)\,P(\max_{1 \le k \le n} S_k \ge s + t) \le P(S_n \ge t)$.** Let $X_0, X_1, \dots$ be
independent real random variables on a probability space $(\Omega, P)$ and let
$S_k = X_0 + \dots + X_{k-1}$ be the sum of the first $k$ of them, so that $S_0 = 0$. Let $n$ be a
natural number and $s$, $t$, $a$ real numbers, and let $M$ be the event that $S_k \ge s + t$ for
some $1 \le k \le n$. Then:

1. if $P(S_n - S_k \le -s) \le a$ for every $1 \le k \le n$, then $(1 - a) P(M) \le P(S_n > t)$;
2. if $P(S_n - S_k < -s) \le a$ for every $1 \le k \le n$, then $(1 - a) P(M) \le P(S_n \ge t)$.

For $n = 0$ the event $M$ is empty and both conditions are vacuous.

Source: derived here. For symmetric real increments and $t > 0$, item 2 with $s = 0$ and $a = 1/2$
gives Lévy's one-sided maximal inequality over $1 \le k \le n$, because then every later sum is
symmetric and is negative with probability at most $1/2$ (not formalized); Lévy's inequalities are
in P. Lévy, *Théorie de l'addition des variables aléatoires*, Gauthier-Villars, 1937 (not read;
unverified). -/
theorem max_partial_sum_le {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (n : ℕ) (s t a : ℝ) :
    ((∀ k ∈ Icc 1 n,
        P.real {ω | ∑ i ∈ range n, X i ω - ∑ i ∈ range k, X i ω ≤ -s} ≤ a) →
      (1 - a) * P.real {ω | ∃ k ∈ Icc 1 n, s + t ≤ ∑ i ∈ range k, X i ω} ≤
        P.real {ω | t < ∑ i ∈ range n, X i ω}) ∧
    ((∀ k ∈ Icc 1 n,
        P.real {ω | ∑ i ∈ range n, X i ω - ∑ i ∈ range k, X i ω < -s} ≤ a) →
      (1 - a) * P.real {ω | ∃ k ∈ Icc 1 n, s + t ≤ ∑ i ∈ range k, X i ω} ≤
        P.real {ω | t ≤ ∑ i ∈ range n, X i ω}) := by
  have hmU : MeasurableSet {x : ℝ | s + t ≤ x} := measurableSet_le measurable_const measurable_id
  refine ⟨fun ha => first_passage hX hind n hmU (B := {x : ℝ | x ≤ -s})
      (measurableSet_le measurable_id measurable_const) (fun k _ ω hU hB => ?_) ha,
    fun ha => first_passage hX hind n hmU (B := {x : ℝ | x < -s})
      (measurableSet_lt measurable_id measurable_const) (fun k _ ω hU hB => ?_) ha⟩
  all_goals
    simp only [Set.mem_ofPred_eq] at hU hB ⊢
    linarith

/-- **For independent real random variables with mean $0$ and finite second moments, a natural
number $n$, a real number $v$ with $\sum_{i < n} \mathbb{E}[X_i^2] \le v$ and every real number $t$,
$P(\max_{1 \le k \le n} |S_k| \ge \sqrt{2v} + t) \le 2 P(|S_n| \ge t)$.** Let $X_0, X_1, \dots$ be
independent real random variables on a probability space $(\Omega, P)$ and let
$S_k = X_0 + \dots + X_{k-1}$ be the sum of the first $k$ of them, so that $S_0 = 0$. Assume that
$\mathbb{E}[X_i^2] < \infty$ and $\mathbb{E}[X_i] = 0$ for every $i$. Let $n$ be a natural number
and $v$ a real number with $\sum_{i < n} \mathbb{E}[X_i^2] \le v$, so that $v \ge 0$. Then for every
real number $t$,

$$P\Bigl(|S_k| \ge \sqrt{2v} + t \text{ for some } 1 \le k \le n\Bigr) \le 2\, P(|S_n| \ge t).$$

The right side is at least $1$ unless $P(|S_n| \ge t) < 1/2$.

Source: derived here. -/
theorem max_partial_sum_le_of_variance {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hL2 : ∀ i, MemLp (X i) 2 P) (hind : iIndepFun X P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (n : ℕ) {v : ℝ} (hv : ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P ≤ v) (t : ℝ) :
    P.real {ω | ∃ k ∈ Icc 1 n, √(2 * v) + t ≤ |∑ i ∈ range k, X i ω|} ≤
      2 * P.real {ω | t ≤ |∑ i ∈ range n, X i ω|} := by
  have hv0 : 0 ≤ v := (sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _).trans hv
  -- the variance of `S_n - S_k` is at most `v`
  have hY : ∀ k ∈ Icc 1 n, P.real {ω | √(2 * v) <
      ‖∑ i ∈ range n, X i ω - ∑ i ∈ range k, X i ω‖} ≤ 1 / 2 := fun k hk => by
    have hkn := (mem_Icc.1 hk).2
    set Y : Ω → ℝ := ∑ i ∈ Ico k n, X i with hY_def
    have hYeq : ∀ ω, ∑ i ∈ range n, X i ω - ∑ i ∈ range k, X i ω = Y ω := fun ω => by
      simp [hY_def, Finset.sum_Ico_eq_sub _ hkn]
    simp only [hYeq, Real.norm_eq_abs]
    have hYL2 : MemLp Y 2 P := memLp_finsetSum' (Ico k n) fun i _ => hL2 i
    have hYmean : ∫ ω, Y ω ∂P = 0 := by
      simp [hY_def, integral_finsetSum _ fun i _ => (hL2 i).integrable one_le_two, hmean]
    have hvar : Var[Y; P] ≤ v := by
      rw [hY_def, IndepFun.variance_sum (fun i _ => hL2 i) fun i _ j _ hij => hind.indepFun hij]
      calc ∑ i ∈ Ico k n, Var[X i; P] = ∑ i ∈ Ico k n, ∫ ω, X i ω ^ 2 ∂P :=
            sum_congr rfl fun i _ => variance_of_integral_eq_zero (hX i).aemeasurable (hmean i)
        _ ≤ ∑ i ∈ range n, ∫ ω, X i ω ^ 2 ∂P :=
            sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (mem_Ico.1 hi).2)
              fun i _ _ => integral_nonneg fun ω => sq_nonneg _
        _ ≤ v := hv
    rcases hv0.eq_or_lt with rfl | hvpos
    · -- `v = 0`: the increment is `0` almost surely
      have h0 := ae_eq_integral_of_variance_eq_zero hYL2 (hvar.antisymm (variance_nonneg _ _))
      have hzero : P {ω | 0 < |Y ω|} = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 (h0.mono fun ω hω => ?_)
        simp [hω, hYmean]
      rw [mul_zero, Real.sqrt_zero, measureReal_def, hzero]
      norm_num
    · have hcheb := CDIS.chebyshev_abs_sub hYL2 (by positivity : 0 < √(2 * v))
      simp only [hYmean, sub_zero] at hcheb
      refine hcheb.trans ?_
      rw [Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
      linarith
  have h1 := (max_norm_partial_sum_le hX hind n (√(2 * v)) t (1 / 2)).2 hY
  simp only [Real.norm_eq_abs] at h1
  linarith

-- Convergence in probability makes a sequence Cauchy in probability.
omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] in
private theorem cauchy_in_probability {f : ℕ → Ω → E} {g : Ω → E}
    (h : TendstoInMeasure P f atTop g) {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, P {ω | c ≤ ‖f n ω - f m ω‖} ≤ ENNReal.ofReal η := by
  have h1 := ENNReal.tendsto_nhds_zero.1 (h (ENNReal.ofReal (c / 2))
    (ENNReal.ofReal_pos.2 (half_pos hc))) (ENNReal.ofReal (η / 2))
    (ENNReal.ofReal_pos.2 (half_pos hη))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine ⟨N, fun m hm n hn => ?_⟩
  have hsub : {ω | c ≤ ‖f n ω - f m ω‖} ⊆
      {ω | ENNReal.ofReal (c / 2) ≤ edist (f n ω) (g ω)} ∪
        {ω | ENNReal.ofReal (c / 2) ≤ edist (f m ω) (g ω)} := by
    intro ω hω
    by_contra hne
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hne
    obtain ⟨h1, h2⟩ := hne
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (half_pos hc)] at h1 h2
    have htri := dist_triangle_right (f n ω) (f m ω) (g ω)
    rw [dist_eq_norm] at htri
    simp only [Set.mem_ofPred_eq] at hω
    linarith
  calc P {ω | c ≤ ‖f n ω - f m ω‖}
      ≤ P ({ω | ENNReal.ofReal (c / 2) ≤ edist (f n ω) (g ω)} ∪
        {ω | ENNReal.ofReal (c / 2) ≤ edist (f m ω) (g ω)}) := measure_mono hsub
    _ ≤ P {ω | ENNReal.ofReal (c / 2) ≤ edist (f n ω) (g ω)} +
        P {ω | ENNReal.ofReal (c / 2) ≤ edist (f m ω) (g ω)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add (hN n hn) (hN m hm)
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

-- If every later sum `S_n - S_k`, `m ≤ k ≤ n`, is at least `ε` in norm with probability at
-- most `δ ≤ 1/2`, then some `S_k - S_m`, `m < k ≤ n`, is at least `2ε` with probability at most
-- `2δ`.
private theorem max_increment_le {X : ℕ → Ω → E} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) {ε δ : ℝ} (hδ : δ ≤ 1 / 2) {m n : ℕ} (hmn : m ≤ n)
    (hP : ∀ k, m ≤ k → k ≤ n →
      P.real {ω | ε ≤ ‖∑ i ∈ range n, X i ω - ∑ i ∈ range k, X i ω‖} ≤ δ) :
    P.real {ω | ∃ k, m < k ∧ k ≤ n ∧
      2 * ε ≤ ‖∑ i ∈ range k, X i ω - ∑ i ∈ range m, X i ω‖} ≤ 2 * δ := by
  set Y : ℕ → Ω → E := fun i => X (m + i) with hY_def
  have hY : ∀ i, Measurable (Y i) := fun i => hX _
  have hindY : iIndepFun Y P := hind.precomp (add_right_injective m)
  have hsumY : ∀ j ω, ∑ i ∈ range j, Y i ω =
      ∑ i ∈ range (m + j), X i ω - ∑ i ∈ range m, X i ω := fun j ω =>
    (Finset.sum_range_add_sub_sum_range (fun i => X i ω) m j).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hyp : ∀ k ∈ Icc 1 d,
      P.real {ω | ε ≤ ‖∑ i ∈ range d, Y i ω - ∑ i ∈ range k, Y i ω‖} ≤ δ := fun k hk => by
    have hk' := mem_Icc.1 hk
    have := hP (m + k) (by omega) (by omega)
    simp only [hsumY, sub_sub_sub_cancel_right]
    exact this
  have h1 := (max_norm_partial_sum_le hY hindY d ε ε δ).1 hyp
  have hE : {ω | ∃ k ∈ Icc 1 d, ε + ε ≤ ‖∑ i ∈ range k, Y i ω‖} =
      {ω | ∃ k, m < k ∧ k ≤ m + d ∧
        2 * ε ≤ ‖∑ i ∈ range k, X i ω - ∑ i ∈ range m, X i ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hsumY, mem_Icc]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, h⟩
      exact ⟨m + k, by omega, by omega, by linarith⟩
    · rintro ⟨k, hk1, hk2, h⟩
      refine ⟨k - m, ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.add_sub_cancel' hk1.le]
      linarith
  have hT : P.real {ω | ε < ‖∑ i ∈ range d, Y i ω‖} ≤ δ := by
    simp only [hsumY]
    refine (measureReal_mono (μ := P) fun ω hω => ?_).trans (hP m le_rfl (by omega))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.le
  rw [hE] at h1
  have hpos := measureReal_nonneg (μ := P) (s := {ω | ∃ k, m < k ∧ k ≤ m + d ∧
    2 * ε ≤ ‖∑ i ∈ range k, X i ω - ∑ i ∈ range m, X i ω‖})
  nlinarith

/-- **For independent random variables with values in a separable normed abelian group, if the
partial sums $S_n$ converge in probability to a function $S$, they converge to $S$ almost surely.**
Let $X_0, X_1, \dots$ be independent random variables on a probability space $(\Omega, P)$ with
values in a separable normed abelian group $E$, for instance $\mathbb{R}$ or $\mathbb{R}^d$ with a
norm, with its Borel sets, and let $S_k = X_0 + \dots + X_{k-1}$ be the sum of the first $k$ of
them, so that $S_0 = 0$. Let $S$ be a function from $\Omega$ to $E$, not assumed measurable, such
that for every $\varepsilon > 0$ the probability that $\|S_n - S\| \ge \varepsilon$, an outer
probability if the set is not measurable, tends to $0$ as $n \to \infty$. Then for almost every
$\omega$, $S_n(\omega) \to S(\omega)$ as $n \to \infty$.

Source: in the real-valued case this is the implication from convergence in probability to almost
sure convergence in Lévy's equivalence theorem for independent sums: P. Lévy, *Théorie de l'addition
des variables aléatoires*, Gauthier-Villars, 1937 (not read; unverified); an account is in R. M.
Dudley, *Real Analysis and Probability*, Cambridge University Press, 2002 (not read; unverified).
For separable Banach spaces it is the theorem of K. Itô and M. Nisio, *On the convergence of sums of
independent Banach space valued random variables*, Osaka Journal of Mathematics 5 (1968), 35–48 (not
read; unverified). Derived here: values in a separable normed abelian group and a limit not assumed
measurable, with their proof. -/
theorem ae_tendsto_of_tendstoInMeasure {X : ℕ → Ω → E}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) {S : Ω → E}
    (h : TendstoInMeasure P (fun n ω => ∑ i ∈ range n, X i ω) atTop S) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ∑ i ∈ range n, X i ω) atTop (𝓝 (S ω)) := by
  classical
  set T : ℕ → Ω → E := fun n ω => ∑ i ∈ range n, X i ω with hT_def
  -- for `ε > 0`, the sums leave a ball of radius `2ε` after every time only on a null set
  have hbad : ∀ ε : ℝ, 0 < ε →
      P {ω | ∀ m, ∃ k, m < k ∧ 2 * ε ≤ ‖T k ω - T m ω‖} = 0 := by
    intro ε hε
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun r hr _ => ?_) bot_le
    rw [zero_add]
    set η : ℝ := min (1 / 2) ((r : ℝ) / 2) with hη_def
    have hη : 0 < η := lt_min (by norm_num) (by positivity)
    obtain ⟨N, hN⟩ := cauchy_in_probability h hε hη
    have hB : ∀ n, P.real {ω | ∃ k, N < k ∧ k ≤ n ∧ 2 * ε ≤ ‖T k ω - T N ω‖} ≤ 2 * η :=
      fun n => by
        rcases le_or_gt N n with hNn | hNn
        · exact max_increment_le hX hind (min_le_left _ _) hNn fun k hk hkn =>
            ENNReal.toReal_le_of_le_ofReal hη.le (hN k hk n (hk.trans hkn))
        · have hempty : {ω | ∃ k, N < k ∧ k ≤ n ∧ 2 * ε ≤ ‖T k ω - T N ω‖} = ∅ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨k, h1, h2, -⟩
            omega
          rw [hempty, measureReal_empty]
          positivity
    have hmono : Monotone fun n => {ω | ∃ k, N < k ∧ k ≤ n ∧ 2 * ε ≤ ‖T k ω - T N ω‖} :=
      fun a b hab ω ⟨k, h1, h2, h3⟩ => ⟨k, h1, h2.trans hab, h3⟩
    calc P {ω | ∀ m, ∃ k, m < k ∧ 2 * ε ≤ ‖T k ω - T m ω‖}
        ≤ P (⋃ n, {ω | ∃ k, N < k ∧ k ≤ n ∧ 2 * ε ≤ ‖T k ω - T N ω‖}) :=
          measure_mono fun ω hω => by
            obtain ⟨k, hk1, hk2⟩ := hω N
            exact Set.mem_iUnion.2 ⟨k, k, hk1, le_rfl, hk2⟩
      _ = ⨆ n, P {ω | ∃ k, N < k ∧ k ≤ n ∧ 2 * ε ≤ ‖T k ω - T N ω‖} := hmono.measure_iUnion
      _ ≤ ENNReal.ofReal (2 * η) := iSup_le fun n =>
          (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (hB n)
      _ ≤ r := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right (1 / 2 : ℝ) ((r : ℝ) / 2)])
  -- almost surely the sums are a Cauchy sequence
  have hae : ∀ᵐ ω ∂P, ∀ j : ℕ,
      ¬ ∀ m, ∃ k, m < k ∧ 2 * (1 / ((j : ℝ) + 1)) ≤ ‖T k ω - T m ω‖ := by
    rw [ae_all_iff]
    intro j
    exact measure_eq_zero_iff_ae_notMem.1 (hbad _ (by positivity))
  have hcauchy : ∀ᵐ ω ∂P, CauchySeq fun n => T n ω := by
    filter_upwards [hae] with ω hω
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
    have hj' := hω j
    push Not at hj'
    obtain ⟨m, hm⟩ := hj'
    refine ⟨m, fun n hn => ?_⟩
    rcases hn.eq_or_lt with rfl | hlt
    · simpa using hε
    · rw [dist_eq_norm]
      have := hm n hlt
      linarith
  -- a subsequence converges to `S` almost surely, and so does the Cauchy sequence
  obtain ⟨ns, hns, hns_ae⟩ := h.exists_seq_tendsto_ae
  filter_upwards [hcauchy, hns_ae] with ω h1 h2
  exact tendsto_nhds_of_cauchySeq_of_subseq h1 hns.tendsto_atTop h2

end MathlibExt.Probability.OttavianiInequality
