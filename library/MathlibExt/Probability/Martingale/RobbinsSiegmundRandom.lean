/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Martingale.RobbinsSiegmund
public import MathlibExt.MeasureTheory.Function.ConditionalExpectation.LebesguePullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-!
# The Robbins–Siegmund theorem with random coefficients

Let $V_n, \beta_n, \xi_n, \zeta_n$ be nonnegative random variables adapted to a filtration
$(\mathcal F_n)$, with
$$
\mathbb E[V_{n+1} \mid \mathcal F_n] + \zeta_n \le (1 + \beta_n) V_n + \xi_n
$$
almost surely, the conditional expectation taken in $[0, \infty]$, and with $\sum_n \beta_n$ and
$\sum_n \xi_n$ finite almost surely. Then almost surely $V_n$ converges and
$\sum_n \zeta_n < \infty$.

* `ae_exists_tendsto_and_summable_of_condLExp_le`: the statement above.

`MeasureTheory.ae_exists_tendsto_and_summable_of_condExp_le` proves the theorem for integrable
$V_n$ and deterministic summable coefficients, which may be negative; the proof here uses it with
the coefficients $0$.

## Proof

Dividing by $P_n = \prod_{k < n} (1 + \beta_k)$, which is $\mathcal F_{n-1}$-measurable, reduces to
$\beta = 0$. For a level $K$, the process $V_n + K - \sum_{k < n} \xi_k$ stopped when the sums of
$\xi$ first exceed $K$ is nonnegative, and on the event $V_0 \le j$ it is integrable and satisfies
the deterministic theorem with $a = b = 0$. Every sample point with $\sum_n \xi_n < \infty$ lies
in one of these events with the stopping never applied, and $P_n$ converges when
$\sum_n \beta_n < \infty$.

## References

* H. Robbins and D. Siegmund, *A convergence theorem for non negative almost supermartingales and
  some applications*, Optimizing Methods in Statistics, Academic Press, 1971, Theorem 1.
-/

@[expose] public section

open Filter Topology Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

-- the stopped and localized process of the proof without the factor `1 + β`
private noncomputable def stopped (V ξ : ℕ → Ω → ℝ) (K : ℝ) : ℕ → Ω → ℝ
  | 0 => fun ω ↦ V 0 ω + K
  | n + 1 => fun ω ↦ if ∑ k ∈ Finset.range (n + 1), ξ k ω ≤ K then
      V (n + 1) ω + K - ∑ k ∈ Finset.range (n + 1), ξ k ω else stopped V ξ K n ω

-- before the sums exceed `K` the stopped process is the shifted process
private theorem stopped_eq {V ξ : ℕ → Ω → ℝ} {K : ℝ} (n : ℕ) (ω : Ω)
    (h : ∑ k ∈ Finset.range n, ξ k ω ≤ K) :
    stopped V ξ K n ω = V n ω + K - ∑ k ∈ Finset.range n, ξ k ω := by
  cases n with
  | zero => simp [stopped]
  | succ n => simp [stopped, h]

-- the stopped process is nonnegative
private theorem stopped_nonneg {V ξ : ℕ → Ω → ℝ} {K : ℝ} (hV0 : ∀ n ω, 0 ≤ V n ω) (hK : 0 ≤ K)
    (n : ℕ) (ω : Ω) : 0 ≤ stopped V ξ K n ω := by
  induction n with
  | zero => simp only [stopped]; linarith [hV0 0 ω]
  | succ n ih =>
    simp only [stopped]
    split_ifs with h
    · linarith [hV0 (n + 1) ω]
    · exact ih

-- the stopped process is adapted
private theorem measurable_stopped {V ξ : ℕ → Ω → ℝ} {K : ℝ} (hV : ∀ n, Measurable[ℱ n] (V n))
    (hξ : ∀ n, Measurable[ℱ n] (ξ n)) (n : ℕ) : Measurable[ℱ n] (stopped V ξ K n) := by
  have hS : ∀ n, Measurable[ℱ n] fun ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω := fun n ↦
    Finset.measurable_sum _ fun k hk ↦ (hξ k).mono (ℱ.mono (by
      simp only [Finset.mem_range] at hk; omega)) le_rfl
  induction n with
  | zero => exact (hV 0).add_const _
  | succ n ih =>
    simp only [stopped]
    have hSn := (hS n).mono (ℱ.mono (Nat.le_succ n)) le_rfl
    exact Measurable.ite (measurableSet_le hSn measurable_const)
      (((hV (n + 1)).add_const _).sub hSn) (ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl)

-- one step of the stopped process: a supermartingale inequality with the decrease `ζ` while the
-- sums of `ξ` stay below `K`
private theorem condLExp_stopped_le [IsFiniteMeasure μ] {V ξ ζ : ℕ → Ω → ℝ} {K : ℝ}
    (hV : ∀ n, Measurable[ℱ n] (V n)) (hξ : ∀ n, Measurable[ℱ n] (ξ n))
    (hV0 : ∀ n ω, 0 ≤ V n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω)
    (h : ∀ n, ∀ᵐ ω ∂μ, μ⁻[fun ω ↦ ENNReal.ofReal (V (n + 1) ω) | ℱ n] ω +
      ENNReal.ofReal (ζ n ω) ≤ ENNReal.ofReal (V n ω + ξ n ω)) (n : ℕ) :
    ∀ᵐ ω ∂μ, μ⁻[fun ω ↦ ENNReal.ofReal (stopped V ξ K (n + 1) ω) | ℱ n] ω +
      ENNReal.ofReal ({ω | ∑ k ∈ Finset.range (n + 1), ξ k ω ≤ K}.indicator (ζ n) ω) ≤
      ENNReal.ofReal (stopped V ξ K n ω) := by
  set S1 : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω with hS1
  have hS1m : Measurable[ℱ n] S1 := Finset.measurable_sum _ fun k hk ↦ (hξ k).mono (ℱ.mono (by
    simp only [Finset.mem_range] at hk; omega)) le_rfl
  set G : Set Ω := {ω | S1 ω ≤ K} with hG
  have hGm : MeasurableSet[ℱ n] G := measurableSet_le hS1m measurable_const
  have hle := ℱ.le n
  -- the three parts of the next value
  set f1 : Ω → ℝ≥0∞ := G.indicator fun ω ↦ ENNReal.ofReal (V (n + 1) ω)
  set f2 : Ω → ℝ≥0∞ := G.indicator fun ω ↦ ENNReal.ofReal (K - S1 ω)
  set f3 : Ω → ℝ≥0∞ := Gᶜ.indicator fun ω ↦ ENNReal.ofReal (stopped V ξ K n ω)
  have hsplit : (fun ω ↦ ENNReal.ofReal (stopped V ξ K (n + 1) ω)) = f1 + f2 + f3 := by
    funext ω
    simp only [Pi.add_apply, f1, f2, f3]
    by_cases hω : ω ∈ G
    · have hω' : S1 ω ≤ K := hω
      rw [indicator_of_mem hω, indicator_of_mem hω,
        indicator_of_notMem (Set.notMem_compl_iff.2 hω), add_zero,
        ← ENNReal.ofReal_add (hV0 _ _) (by linarith)]
      simp only [stopped, hS1] at hω' ⊢
      simp only [hω', ↓reduceIte]
      congr 1
      ring
    · have hω' : ¬ S1 ω ≤ K := hω
      rw [indicator_of_notMem hω, indicator_of_notMem hω, indicator_of_mem hω, zero_add, zero_add]
      simp only [stopped, hS1] at hω' ⊢
      simp only [hω', ↓reduceIte]
  have hVm : Measurable[m0] fun ω ↦ ENNReal.ofReal (V (n + 1) ω) :=
    ENNReal.measurable_ofReal.comp ((hV (n + 1)).mono (ℱ.le _) le_rfl)
  have h2m : Measurable[ℱ n] f2 :=
    (ENNReal.measurable_ofReal.comp (measurable_const.sub hS1m)).indicator hGm
  have h3m : Measurable[ℱ n] f3 :=
    (ENNReal.measurable_ofReal.comp (measurable_stopped hV hξ n)).indicator hGm.compl
  have h1m : Measurable[m0] f1 := hVm.indicator (hle _ hGm)
  have hc1 := condLExp_indicator (μ := μ) hGm hVm.aemeasurable
  have hA := condLExp_add_left (P := μ) (mΩ := ℱ n) f3 (X := f1 + f2)
    (h1m.add (h2m.mono hle le_rfl)).aemeasurable
  have hB := condLExp_add_left (P := μ) (mΩ := ℱ n) f2 (X := f1) h1m.aemeasurable
  have h2 : μ⁻[f2 | ℱ n] = f2 := condLExp_eq_self hle μ h2m
  have h3 : μ⁻[f3 | ℱ n] = f3 := condLExp_eq_self hle μ h3m
  rw [hsplit]
  filter_upwards [hA, hB, hc1, h n] with ω hAω hBω hc1ω hn
  rw [hAω, Pi.add_apply, hBω, Pi.add_apply, h2, h3, hc1ω]
  by_cases hω : ω ∈ G
  · have hω' : S1 ω ≤ K := hω
    simp only [f2, f3, indicator_of_mem hω, indicator_of_notMem (Set.notMem_compl_iff.2 hω),
      add_zero]
    have hS0 : ∑ k ∈ Finset.range n, ξ k ω ≤ K := by
      have : ∑ k ∈ Finset.range n, ξ k ω ≤ S1 ω := by
        simp only [hS1, Finset.sum_range_succ]
        linarith [hξ0 n ω]
      linarith
    rw [stopped_eq n ω hS0]
    calc μ⁻[fun ω ↦ ENNReal.ofReal (V (n + 1) ω) | ℱ n] ω + ENNReal.ofReal (K - S1 ω) +
          ENNReal.ofReal (ζ n ω)
        = (μ⁻[fun ω ↦ ENNReal.ofReal (V (n + 1) ω) | ℱ n] ω + ENNReal.ofReal (ζ n ω)) +
          ENNReal.ofReal (K - S1 ω) := by ring
      _ ≤ ENNReal.ofReal (V n ω + ξ n ω) + ENNReal.ofReal (K - S1 ω) := by gcongr
      _ = ENNReal.ofReal (V n ω + K - ∑ k ∈ Finset.range n, ξ k ω) := by
          rw [← ENNReal.ofReal_add (by linarith [hV0 n ω, hξ0 n ω]) (by linarith)]
          congr 1
          simp only [hS1, Finset.sum_range_succ]
          ring
  · simp only [f2, f3, indicator_of_notMem hω, indicator_of_mem (show ω ∈ Gᶜ from hω),
      ENNReal.ofReal_zero, zero_add, add_zero, le_refl]

-- the theorem without the factor `1 + β`
private theorem ae_tendsto_of_condLExp_le_add [IsProbabilityMeasure μ] {V ξ ζ : ℕ → Ω → ℝ}
    (hV : ∀ n, Measurable[ℱ n] (V n)) (hξ : ∀ n, Measurable[ℱ n] (ξ n))
    (hζ : ∀ n, Measurable[ℱ n] (ζ n)) (hV0 : ∀ n ω, 0 ≤ V n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω)
    (hζ0 : ∀ n ω, 0 ≤ ζ n ω)
    (h : ∀ n, ∀ᵐ ω ∂μ, μ⁻[fun ω ↦ ENNReal.ofReal (V (n + 1) ω) | ℱ n] ω +
      ENNReal.ofReal (ζ n ω) ≤ ENNReal.ofReal (V n ω + ξ n ω))
    (hξs : ∀ᵐ ω ∂μ, Summable fun n ↦ ξ n ω) :
    ∀ᵐ ω ∂μ, (∃ L, Tendsto (fun n ↦ V n ω) atTop (𝓝 L)) ∧ Summable fun n ↦ ζ n ω := by
  -- for every level `K` and every bound `j` on the start, the localized stopped process
  have hloc : ∀ K j : ℕ, ∀ᵐ ω ∂μ,
      (∃ L, Tendsto (fun n ↦ {ω | V 0 ω ≤ j}.indicator (stopped V ξ K n) ω) atTop (𝓝 L)) ∧
      Summable fun n ↦ {ω | V 0 ω ≤ j}.indicator
        ({ω | ∑ k ∈ Finset.range (n + 1), ξ k ω ≤ K}.indicator (ζ n)) ω := by
    intro K j
    set A : Set Ω := {ω | V 0 ω ≤ j} with hA
    have hAm : ∀ n, MeasurableSet[ℱ n] A := fun n ↦
      measurableSet_le ((hV 0).mono (ℱ.mono (Nat.zero_le n)) le_rfl) measurable_const
    set Z : ℕ → Ω → ℝ := fun n ↦ A.indicator (stopped V ξ K n) with hZ
    set c : ℕ → Ω → ℝ := fun n ↦ A.indicator
      ({ω | ∑ k ∈ Finset.range (n + 1), ξ k ω ≤ K}.indicator (ζ n)) with hc
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hZm : ∀ n, Measurable[ℱ n] (Z n) := fun n ↦
      (measurable_stopped hV hξ n).indicator (hAm n)
    have hZ0 : ∀ n ω, 0 ≤ Z n ω := fun n ω ↦
      indicator_nonneg (fun ω _ ↦ stopped_nonneg hV0 hK n ω) ω
    have hcm : ∀ n, Measurable[ℱ n] (c n) := fun n ↦ by
      have hS : Measurable[ℱ n] fun ω ↦ ∑ k ∈ Finset.range (n + 1), ξ k ω :=
        Finset.measurable_sum _ fun k hk ↦ (hξ k).mono (ℱ.mono (by
          simp only [Finset.mem_range] at hk; omega)) le_rfl
      exact ((hζ n).indicator (measurableSet_le hS measurable_const)).indicator (hAm n)
    have hc0 : ∀ n ω, 0 ≤ c n ω := fun n ω ↦
      indicator_nonneg (fun ω _ ↦ indicator_nonneg (fun ω _ ↦ hζ0 n ω) ω) ω
    have hofReal : ∀ (f : Ω → ℝ), (fun ω ↦ ENNReal.ofReal (A.indicator f ω)) =
        A.indicator fun ω ↦ ENNReal.ofReal (f ω) := fun f ↦ by
      funext ω
      by_cases hω : ω ∈ A <;> simp [hω]
    -- the supermartingale inequality in the Lebesgue form
    have hstep : ∀ n, ∀ᵐ ω ∂μ, μ⁻[fun ω ↦ ENNReal.ofReal (Z (n + 1) ω) | ℱ n] ω +
        ENNReal.ofReal (c n ω) ≤ ENNReal.ofReal (Z n ω) := by
      intro n
      have hm : Measurable[m0] fun ω ↦ ENNReal.ofReal (stopped V ξ K (n + 1) ω) :=
        ENNReal.measurable_ofReal.comp ((measurable_stopped hV hξ (n + 1)).mono (ℱ.le _) le_rfl)
      filter_upwards [condLExp_indicator (μ := μ) (hAm n) hm.aemeasurable,
        condLExp_stopped_le (μ := μ) (K := K) (ζ := ζ) hV hξ hV0 hξ0 h n] with ω h1 h2
      simp only [hZ, hc]
      rw [hofReal, h1]
      by_cases hω : ω ∈ A
      · simpa [hω] using h2
      · simp [hω]
    -- the localized process is integrable
    have hlint : ∀ n, ∫⁻ ω, ENNReal.ofReal (Z n ω) ∂μ ≤ ENNReal.ofReal (j + K) := by
      intro n
      induction n with
      | zero =>
        calc ∫⁻ ω, ENNReal.ofReal (Z 0 ω) ∂μ ≤ ∫⁻ _, ENNReal.ofReal (j + K) ∂μ := by
              refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
              simp only [hZ, stopped]
              by_cases hω : ω ∈ A
              · rw [indicator_of_mem hω]
                have : V 0 ω ≤ j := hω
                linarith
              · rw [indicator_of_notMem hω]
                positivity
          _ = ENNReal.ofReal (j + K) := by simp
      | succ n ih =>
        calc ∫⁻ ω, ENNReal.ofReal (Z (n + 1) ω) ∂μ
            = ∫⁻ ω, μ⁻[fun ω ↦ ENNReal.ofReal (Z (n + 1) ω) | ℱ n] ω ∂μ :=
              (lintegral_condLExp (hm := ℱ.le n) μ _).symm
          _ ≤ ∫⁻ ω, ENNReal.ofReal (Z n ω) ∂μ :=
              lintegral_mono_ae ((hstep n).mono fun ω hω ↦ le_trans le_self_add hω)
          _ ≤ ENNReal.ofReal (j + K) := ih
    have hZi : ∀ n, Integrable (Z n) μ := fun n ↦ by
      refine ⟨((hZm n).mono (ℱ.le n) le_rfl).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hZ0 n))]
      exact (hlint n).trans_lt ENNReal.ofReal_lt_top
    -- the supermartingale inequality in the Bochner form
    have hstepB : ∀ n, μ[Z (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + 0) * Z n ω + 0 - c n ω := by
      intro n
      filter_upwards [hstep n, condLExp_ofReal (ℱ n) (hZi (n + 1))
        (Eventually.of_forall (hZ0 (n + 1))),
        condExp_nonneg (m := ℱ n) (Eventually.of_forall (hZ0 (n + 1)))] with ω h1 h2 h3
      rw [h2, ← ENNReal.ofReal_add h3 (hc0 n ω),
        ENNReal.ofReal_le_ofReal_iff (hZ0 n ω)] at h1
      simp only [Pi.zero_apply] at h3
      linarith
    have := ae_exists_tendsto_and_summable_of_condExp_le (μ := μ) (ℱ := ℱ) (V := Z) (c := c)
      (a := fun _ ↦ 0) (b := fun _ ↦ 0) (fun n ↦ (hZm n).stronglyMeasurable)
      (fun n ↦ (hcm n).stronglyMeasurable) hZi (fun n ↦ Eventually.of_forall (hZ0 n))
      (fun n ↦ Eventually.of_forall (hc0 n)) summable_zero summable_zero hstepB
    exact this
  have hall : ∀ᵐ ω ∂μ, ∀ K j : ℕ,
      (∃ L, Tendsto (fun n ↦ {ω | V 0 ω ≤ j}.indicator (stopped V ξ K n) ω) atTop (𝓝 L)) ∧
      Summable fun n ↦ {ω | V 0 ω ≤ j}.indicator
        ({ω | ∑ k ∈ Finset.range (n + 1), ξ k ω ≤ K}.indicator (ζ n)) ω := by
    rw [ae_all_iff]
    intro K
    rw [ae_all_iff]
    exact hloc K
  filter_upwards [hall, hξs] with ω hω hs
  obtain ⟨K, hK⟩ := exists_nat_ge (∑' k, ξ k ω)
  obtain ⟨j, hj⟩ := exists_nat_ge (V 0 ω)
  obtain ⟨⟨L, hL⟩, hcs⟩ := hω K j
  have hA : ω ∈ {ω | V 0 ω ≤ j} := hj
  have hS : ∀ n, ∑ k ∈ Finset.range n, ξ k ω ≤ K := fun n ↦
    (hs.sum_le_tsum _ fun k _ ↦ hξ0 k ω).trans hK
  have hZeq : ∀ n, {ω | V 0 ω ≤ j}.indicator (stopped V ξ K n) ω =
      V n ω + K - ∑ k ∈ Finset.range n, ξ k ω := fun n ↦ by
    rw [indicator_of_mem hA, stopped_eq n ω (hS n)]
  have hceq : ∀ n, {ω | V 0 ω ≤ j}.indicator
      ({ω | ∑ k ∈ Finset.range (n + 1), ξ k ω ≤ K}.indicator (ζ n)) ω = ζ n ω := fun n ↦ by
    rw [indicator_of_mem hA, indicator_of_mem (show ω ∈ {ω | ∑ k ∈ Finset.range (n + 1),
      ξ k ω ≤ K} from hS (n + 1))]
  refine ⟨⟨L - K + ∑' k, ξ k ω, ?_⟩, ?_⟩
  · refine ((hL.sub_const (K : ℝ)).add hs.hasSum.tendsto_sum_nat).congr fun n ↦ ?_
    rw [hZeq n]
    ring
  · exact hcs.congr hceq

/-- **Robbins–Siegmund theorem with random coefficients. Let $(\mathcal F_n)_{n \ge 0}$ be a
filtration on a probability space, and let $V_n$, $\beta_n$, $\xi_n$ and $\zeta_n$ be nonnegative
real random variables, each $\mathcal F_n$-measurable. Suppose that for every $n$, almost surely,
$\mathbb E[V_{n+1} \mid \mathcal F_n] + \zeta_n \le (1 + \beta_n) V_n + \xi_n$, the conditional
expectation of the nonnegative $V_{n+1}$ being taken in $[0, \infty]$, and that almost surely
$\sum_n \beta_n < \infty$ and $\sum_n \xi_n < \infty$. Then almost surely $V_n$ converges to a
finite limit and $\sum_n \zeta_n < \infty$.**

Source: H. Robbins and D. Siegmund, *A convergence theorem for non negative almost supermartingales
and some applications*, Optimizing Methods in Statistics, Academic Press, 1971, Theorem 1, in
substance. -/
theorem ae_exists_tendsto_and_summable_of_condLExp_le [IsProbabilityMeasure μ]
    {V β ξ ζ : ℕ → Ω → ℝ} (hV : ∀ n, Measurable[ℱ n] (V n)) (hβ : ∀ n, Measurable[ℱ n] (β n))
    (hξ : ∀ n, Measurable[ℱ n] (ξ n)) (hζ : ∀ n, Measurable[ℱ n] (ζ n))
    (hV0 : ∀ n ω, 0 ≤ V n ω) (hβ0 : ∀ n ω, 0 ≤ β n ω) (hξ0 : ∀ n ω, 0 ≤ ξ n ω)
    (hζ0 : ∀ n ω, 0 ≤ ζ n ω)
    (h : ∀ n, ∀ᵐ ω ∂μ, μ⁻[fun ω ↦ ENNReal.ofReal (V (n + 1) ω) | ℱ n] ω +
      ENNReal.ofReal (ζ n ω) ≤ ENNReal.ofReal ((1 + β n ω) * V n ω + ξ n ω))
    (hβs : ∀ᵐ ω ∂μ, Summable fun n ↦ β n ω) (hξs : ∀ᵐ ω ∂μ, Summable fun n ↦ ξ n ω) :
    ∀ᵐ ω ∂μ, (∃ L, Tendsto (fun n ↦ V n ω) atTop (𝓝 L)) ∧ Summable fun n ↦ ζ n ω := by
  -- the products of the factors `1 + β`
  set P : ℕ → Ω → ℝ := fun n ω ↦ ∏ k ∈ Finset.range n, (1 + β k ω) with hP
  have hPsucc : ∀ n ω, P (n + 1) ω = P n ω * (1 + β n ω) := fun n ω ↦ by
    simp only [hP, Finset.prod_range_succ]
  have hP1 : ∀ n ω, 1 ≤ P n ω := by
    intro n ω
    induction n with
    | zero => simp [hP]
    | succ n ih =>
      rw [hPsucc]
      nlinarith [hβ0 n ω]
  have hP0 : ∀ n ω, 0 < P n ω := fun n ω ↦ lt_of_lt_of_le one_pos (hP1 n ω)
  have hPm : ∀ n m, n ≤ m + 1 → Measurable[ℱ m] (P n) := fun n m hnm ↦
    Finset.measurable_prod _ fun k hk ↦ (measurable_const.add (hβ k)).mono (ℱ.mono (by
      simp only [Finset.mem_range] at hk; omega)) le_rfl
  -- the normalized processes
  set V' : ℕ → Ω → ℝ := fun n ω ↦ V n ω / P n ω with hV'
  set ξ' : ℕ → Ω → ℝ := fun n ω ↦ ξ n ω / P (n + 1) ω with hξ'
  set ζ' : ℕ → Ω → ℝ := fun n ω ↦ ζ n ω / P (n + 1) ω with hζ'
  have hV'm : ∀ n, Measurable[ℱ n] (V' n) := fun n ↦ (hV n).div (hPm n n (by omega))
  have hξ'm : ∀ n, Measurable[ℱ n] (ξ' n) := fun n ↦ (hξ n).div (hPm (n + 1) n le_rfl)
  have hζ'm : ∀ n, Measurable[ℱ n] (ζ' n) := fun n ↦ (hζ n).div (hPm (n + 1) n le_rfl)
  have hV'0 : ∀ n ω, 0 ≤ V' n ω := fun n ω ↦ div_nonneg (hV0 n ω) (hP0 n ω).le
  have hξ'0 : ∀ n ω, 0 ≤ ξ' n ω := fun n ω ↦ div_nonneg (hξ0 n ω) (hP0 _ ω).le
  have hζ'0 : ∀ n ω, 0 ≤ ζ' n ω := fun n ω ↦ div_nonneg (hζ0 n ω) (hP0 _ ω).le
  -- the inequality for the normalized processes
  have h' : ∀ n, ∀ᵐ ω ∂μ, μ⁻[fun ω ↦ ENNReal.ofReal (V' (n + 1) ω) | ℱ n] ω +
      ENNReal.ofReal (ζ' n ω) ≤ ENNReal.ofReal (V' n ω + ξ' n ω) := by
    intro n
    set g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (1 / P (n + 1) ω) with hg
    have hgm : Measurable[ℱ n] g :=
      ENNReal.measurable_ofReal.comp (measurable_const.div (hPm (n + 1) n le_rfl))
    have hVm : Measurable[m0] fun ω ↦ ENNReal.ofReal (V (n + 1) ω) :=
      ENNReal.measurable_ofReal.comp ((hV (n + 1)).mono (ℱ.le _) le_rfl)
    have hfun : (fun ω ↦ ENNReal.ofReal (V' (n + 1) ω)) =
        g * fun ω ↦ ENNReal.ofReal (V (n + 1) ω) := by
      funext ω
      simp only [hV', hg, Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one (hP0 _ ω).le)]
      congr 1
      ring
    filter_upwards [condLExp_mul_of_measurable_left (μ := μ) hgm hVm.aemeasurable, h n]
      with ω h1 h2
    rw [hfun, h1, Pi.mul_apply]
    have hζe : ENNReal.ofReal (ζ' n ω) = g ω * ENNReal.ofReal (ζ n ω) := by
      simp only [hζ', hg]
      rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one (hP0 _ ω).le)]
      congr 1
      ring
    have hre : ENNReal.ofReal (V' n ω + ξ' n ω) =
        g ω * ENNReal.ofReal ((1 + β n ω) * V n ω + ξ n ω) := by
      simp only [hV', hξ', hg]
      rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one (hP0 _ ω).le), hPsucc]
      congr 1
      have := hP0 n ω
      have := hβ0 n ω
      field_simp
    rw [hζe, hre, ← mul_add]
    gcongr
  have hξ's : ∀ᵐ ω ∂μ, Summable fun n ↦ ξ' n ω := hξs.mono fun ω hs ↦
    hs.of_nonneg_of_le (fun n ↦ hξ'0 n ω) fun n ↦
      div_le_self (hξ0 n ω) (hP1 _ ω)
  have hmain := ae_tendsto_of_condLExp_le_add hV'm hξ'm hζ'm hV'0 hξ'0 hζ'0 h' hξ's
  filter_upwards [hmain, hβs] with ω ⟨⟨L, hL⟩, hζs⟩ hb
  -- the products converge, and are bounded by the exponential of the sum of `β`
  have hbound : ∀ n, P n ω ≤ Real.exp (∑' k, β k ω) := by
    intro n
    calc P n ω ≤ ∏ k ∈ Finset.range n, Real.exp (β k ω) :=
          Finset.prod_le_prod₀ (fun k _ ↦ by linarith [hβ0 k ω]) fun k _ ↦ by
            rw [add_comm]
            exact Real.add_one_le_exp _
      _ = Real.exp (∑ k ∈ Finset.range n, β k ω) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' k, β k ω) :=
          Real.exp_le_exp.2 (hb.sum_le_tsum _ fun k _ ↦ hβ0 k ω)
  have hmono : Monotone fun n ↦ P n ω := monotone_nat_of_le_succ fun n ↦ by
    simp only [hPsucc]
    nlinarith [hβ0 n ω, hP1 n ω]
  have hPlim := tendsto_atTop_ciSup hmono ⟨_, by rintro _ ⟨n, rfl⟩; exact hbound n⟩
  refine ⟨⟨(⨆ n, P n ω) * L, (hPlim.mul hL).congr fun n ↦ ?_⟩, ?_⟩
  · simp only [hV']
    field_simp [(hP0 n ω).ne']
  · refine (hζs.mul_left (Real.exp (∑' k, β k ω))).of_nonneg_of_le (fun n ↦ hζ0 n ω)
      fun n ↦ ?_
    calc ζ n ω = P (n + 1) ω * ζ' n ω := by
          simp only [hζ']
          field_simp [(hP0 (n + 1) ω).ne']
      _ ≤ Real.exp (∑' k, β k ω) * ζ' n ω :=
          mul_le_mul_of_nonneg_right (hbound _) (hζ'0 n ω)

end MeasureTheory
