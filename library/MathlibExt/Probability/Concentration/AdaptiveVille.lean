/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.AdaptiveSupermartingale
public import MathlibExt.Probability.ProbabilityMassFunction.ExpectationBind
public import MathlibExt.Probability.Martingale.Freedman

/-!
# A maximal inequality and an exponential supermartingale along an adaptive discrete process

Let $K$ be a step kernel on a set $\alpha$ with horizon $n$, and let $M_k$ be functions on the
histories of length $k$ with values in $[0, \infty]$ such that at every history $h$ of length
$k < n$ of positive probability, the mean of $M_{k+1}(h, x)$ over $x$ drawn from $K_k(h)$ is at
most $M_k(h)$. Then for every $c \in [0, \infty]$ (`mul_toOuterMeasure_exists_le_le`)

$$
c \cdot \Pr\big[\exists k \le n : M_k(h_{<k}) \ge c\big] \le M_0,
$$

where $h_{<k}$ is the history of the first $k$ coordinates of a history $h$ of length $n$ drawn
from the adaptive process. The proof stops the process at the first index where it reaches $c$.

For a supermartingale $X$ whose increments are at most $b > 0$ and have conditional second moments
at most $V_k$, the process $\exp(t(X_k - X_0) - g_b(t) W_k)$, with
$g_b(t) = (e^{tb} - 1 - tb)/b^2$ and $W_k = \sum_{j<k} V_j$, satisfies the hypothesis for every
$t \ge 0$ (`Freedman.exp_jump_le`). So the probability
$\Pr[\exists k \le n : X_k \ge X_0 + \varepsilon,\ W_k \le v]$ is at most
$\exp(-t\varepsilon + g_b(t) v)$ (`toOuterMeasure_exists_ge_le_tilt`).

## References

* J. Ville, *Étude critique de la notion de collectif*, Gauthier-Villars (1939).
* D. A. Freedman, *On tail probabilities for martingales*, The Annals of Probability 3 (1975).
-/

public section

open Real Finset MeasureTheory.Freedman
open scoped ENNReal

namespace ProbabilityTheory.AdaptiveCount

variable {α : Type*} {n : ℕ}

-- Some index `k ≤ m` has `c ≤ M k` at the history of the first `k` coordinates.
private def Reached (M : (k : ℕ) → (Fin k → α) → ℝ≥0∞) (c : ℝ≥0∞) (m : ℕ) (h : Fin m → α) :
    Prop :=
  ∃ k, ∃ hk : k ≤ m, c ≤ M k (fun j ↦ h (Fin.castLE hk j))

-- The process stopped at the first index where it reaches `c`.
private noncomputable def stopped (M : (k : ℕ) → (Fin k → α) → ℝ≥0∞) (c : ℝ≥0∞) :
    (m : ℕ) → (Fin m → α) → ℝ≥0∞
  | 0, h => M 0 h
  | m + 1, h => {h' : Fin (m + 1) → α | Reached M c m (Fin.init h')}.indicator
      (fun h' ↦ stopped M c m (Fin.init h')) h +
    {h' : Fin (m + 1) → α | Reached M c m (Fin.init h')}ᶜ.indicator (M (m + 1)) h

-- Reaching `c` by index `m + 1` without reaching it by `m` means reaching it at `m + 1`.
private theorem reached_succ_iff (M : (k : ℕ) → (Fin k → α) → ℝ≥0∞) (c : ℝ≥0∞) (m : ℕ)
    (h : Fin (m + 1) → α) :
    Reached M c (m + 1) h ↔ Reached M c m (Fin.init h) ∨ c ≤ M (m + 1) h := by
  constructor
  · rintro ⟨k, hk, hc⟩
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · exact Or.inl ⟨k, by omega, hc⟩
    · obtain rfl : k = m + 1 := le_antisymm hk hge
      exact Or.inr hc
  · rintro (⟨k, hk, hc⟩ | hc)
    · exact ⟨k, by omega, hc⟩
    · exact ⟨m + 1, le_rfl, hc⟩

-- The stopped process equals the process until it reaches `c`.
private theorem stopped_of_not_reached (M : (k : ℕ) → (Fin k → α) → ℝ≥0∞) (c : ℝ≥0∞) :
    ∀ (m : ℕ) (h : Fin m → α), ¬ Reached M c m h → stopped M c m h = M m h
  | 0, h, _ => rfl
  | m + 1, h, hr => by
    have hr' : ¬ Reached M c m (Fin.init h) := fun hh ↦
      hr ((reached_succ_iff M c m h).2 (Or.inl hh))
    simp only [stopped]
    rw [Set.indicator_of_notMem hr', Set.indicator_of_mem (show h ∈ {h' : Fin (m + 1) → α |
      Reached M c m (Fin.init h')}ᶜ from hr'), zero_add]

-- Once `c` is reached, the stopped process is at least `c`.
private theorem le_stopped_of_reached (M : (k : ℕ) → (Fin k → α) → ℝ≥0∞) (c : ℝ≥0∞) :
    ∀ (m : ℕ) (h : Fin m → α), Reached M c m h → c ≤ stopped M c m h
  | 0, h, ⟨k, hk, hc⟩ => by
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    simp only [stopped]
    convert hc using 2
  | m + 1, h, hr => by
    simp only [stopped]
    by_cases hm : Reached M c m (Fin.init h)
    · rw [Set.indicator_of_mem (show h ∈ {h' : Fin (m + 1) → α | Reached M c m (Fin.init h')}
        from hm), Set.indicator_of_notMem (show h ∉ {h' : Fin (m + 1) → α |
          Reached M c m (Fin.init h')}ᶜ from fun h' ↦ h' hm), add_zero]
      exact le_stopped_of_reached M c m _ hm
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_mem (show h ∈ {h' : Fin (m + 1) → α |
        Reached M c m (Fin.init h')}ᶜ from hm), zero_add]
      exact ((reached_succ_iff M c m h).1 hr).resolve_left hm

-- The mean of the stopped process at index `m` is at most `M 0`.
private theorem expectENN_stopped_le (K : (t : Fin n) → (Fin t → α) → PMF α)
    (M : (k : ℕ) → (Fin k → α) → ℝ≥0∞)
    (hM : ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
      (K ⟨k, hk⟩ h).expectENN (fun x ↦ M (k + 1) (Fin.snoc h x)) ≤ M k h)
    (c : ℝ≥0∞) : ∀ (m : ℕ) (hm : m ≤ n),
      (historyLaw K m hm).expectENN (stopped M c m) ≤ M 0 Fin.elim0
  | 0, _ => by
    rw [historyLaw, PMF.expectENN_pure]
    rfl
  | m + 1, hm => by
    rw [historyLaw, PMF.expectENN_bind]
    refine le_trans (PMF.expectENN_mono fun h hh ↦ ?_) (expectENN_stopped_le K M hM c m (by omega))
    rw [PMF.expectENN_map]
    by_cases hr : Reached M c m h
    · have hconst : ∀ x, stopped M c (m + 1) (Fin.snoc h x) = stopped M c m h := fun x ↦ by
        simp only [stopped]
        rw [Set.indicator_of_mem (show Fin.snoc h x ∈ {h' : Fin (m + 1) → α |
          Reached M c m (Fin.init h')} by simpa [Fin.init_snoc] using hr),
          Set.indicator_of_notMem (show Fin.snoc h x ∉ {h' : Fin (m + 1) → α |
            Reached M c m (Fin.init h')}ᶜ by simpa [Fin.init_snoc] using hr), add_zero,
          Fin.init_snoc]
      simp only [Function.comp_def, hconst, PMF.expectENN_const, le_rfl]
    · have hval : ∀ x, stopped M c (m + 1) (Fin.snoc h x) = M (m + 1) (Fin.snoc h x) :=
        fun x ↦ by
          simp only [stopped]
          rw [Set.indicator_of_notMem (show Fin.snoc h x ∉ {h' : Fin (m + 1) → α |
            Reached M c m (Fin.init h')} by simpa [Fin.init_snoc] using hr),
            Set.indicator_of_mem (show Fin.snoc h x ∈ {h' : Fin (m + 1) → α |
              Reached M c m (Fin.init h')}ᶜ by simpa [Fin.init_snoc] using hr), zero_add]
      simp only [Function.comp_def, hval]
      rw [stopped_of_not_reached M c m h hr]
      exact hM m (by omega) h hh

/-- **Maximal inequality along an adaptive discrete process: for a step kernel $K$ on a set $\alpha$
with horizon $n$, which gives a discrete law $K_k(h)$ on $\alpha$ for each $k < n$ and each history
$h$ of length $k$, functions $M_k$ on the histories of length $k$ with values in $[0, \infty]$ such
that $\mathbb{E}_{x \sim K_k(h)}[M_{k+1}(h, x)] \le M_k(h)$ at every history $h$ of length $k < n$
of positive probability, and $c \in [0, \infty]$,
$c \cdot \Pr[\exists k \le n : M_k(h_{<k}) \ge c] \le M_0$.** Here the probability is over the
histories $h$ of length $n$, each new coordinate drawn from $K$ given the earlier ones, $h_{<k}$ is
the history of the first $k$ coordinates of $h$, and the means are taken in $[0, \infty]$.

Source: in substance, J. Ville, *Étude critique de la notion de collectif*, Gauthier-Villars
(1939). -/
theorem mul_toOuterMeasure_exists_le_le (K : (t : Fin n) → (Fin t → α) → PMF α)
    (M : (k : ℕ) → (Fin k → α) → ℝ≥0∞)
    (hM : ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
      (K ⟨k, hk⟩ h).expectENN (fun x ↦ M (k + 1) (Fin.snoc h x)) ≤ M k h)
    (c : ℝ≥0∞) :
    c * (historyLaw K n le_rfl).toOuterMeasure
        {h | ∃ k, ∃ hk : k ≤ n, c ≤ M k (fun j ↦ h (Fin.castLE hk j))} ≤ M 0 Fin.elim0 := by
  refine le_trans ?_ (expectENN_stopped_le K M hM c n le_rfl)
  rw [PMF.toOuterMeasure_apply]
  unfold PMF.expectENN
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun h ↦ ?_
  by_cases hr : Reached M c n h
  · rw [Set.indicator_of_mem (show h ∈ {h : Fin n → α | ∃ k, ∃ hk : k ≤ n,
      c ≤ M k (fun j ↦ h (Fin.castLE hk j))} from hr), mul_comm]
    gcongr
    exact le_stopped_of_reached M c n h hr
  · rw [Set.indicator_of_notMem (show h ∉ {h : Fin n → α | ∃ k, ∃ hk : k ≤ n,
      c ≤ M k (fun j ↦ h (Fin.castLE hk j))} from hr), mul_zero]
    simp

/-! ### The exponential supermartingale -/

-- One step of the exponential supermartingale has mean at most one.
private theorem expectENN_exp_step_le (K : (t : Fin n) → (Fin t → α) → PMF α)
    {X : (k : ℕ) → (Fin k → α) → ℝ} (hX : IsSupermartingale K X) {b : ℝ} (hb : 0 < b)
    (V : (k : ℕ) → (Fin k → α) → ℝ)
    (hcap : ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
      ∀ x, K ⟨k, hk⟩ h x ≠ 0 → X (k + 1) (Fin.snoc h x) - X k h ≤ b)
    (hvar : ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
      Summable (fun x ↦ (K ⟨k, hk⟩ h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2) ∧
        ∑' x, (K ⟨k, hk⟩ h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2 ≤ V k h)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) (hk : k < n) (h : Fin k → α)
    (hh : historyLaw K k hk.le h ≠ 0) :
    (K ⟨k, hk⟩ h).expectENN (fun x ↦ ENNReal.ofReal
      (exp (t * (X (k + 1) (Fin.snoc h x) - X k h) - coefficient b t * V k h))) ≤ 1 := by
  set p := K ⟨k, hk⟩ h with hp
  set g := coefficient b t with hg
  set D : α → ℝ := fun x ↦ X (k + 1) (Fin.snoc h x) - X k h with hD
  have hg0 : 0 ≤ g := div_nonneg (by linarith [add_one_le_exp (t * b)]) (sq_nonneg _)
  obtain ⟨hsumX, hle⟩ := hX k hk h hh
  obtain ⟨hsumD2, hD2⟩ := hvar k hk h hh
  have hsum1 : Summable fun x ↦ (p x).toReal :=
    ENNReal.summable_toReal (p.tsum_coe ▸ ENNReal.one_ne_top)
  have htsum1 : ∑' x, (p x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]
  have hsumD : Summable fun x ↦ (p x).toReal * D x :=
    (hsumX.sub (hsum1.mul_right (X k h))).congr fun x ↦ by simp only [hD]; ring
  have hsumD2' : Summable fun x ↦ (p x).toReal * D x ^ 2 := hsumD2
  have hD2' : ∑' x, (p x).toReal * D x ^ 2 ≤ V k h := hD2
  have hmeanD : ∑' x, (p x).toReal * D x ≤ 0 := by
    have hHas := (hsumX.hasSum.sub (hsum1.hasSum.mul_right (X k h)))
    rw [htsum1, one_mul] at hHas
    have : ∑' x, (p x).toReal * D x = ∑' x, (p x).toReal * X (k + 1) (Fin.snoc h x) - X k h := by
      refine (HasSum.tsum_eq ?_)
      convert hHas using 1
      funext x
      simp only [hD]
      ring
    linarith
  set F : α → ℝ := fun x ↦ (1 + t * D x + g * D x ^ 2) * exp (-(g * V k h)) with hF
  have hpoint : ∀ x, p x ≠ 0 → exp (t * D x - g * V k h) ≤ F x := fun x hx ↦ by
    rw [sub_eq_add_neg, exp_add]
    exact mul_le_mul_of_nonneg_right (exp_jump_le hb ht (hcap k hk h hh x hx)) (exp_pos _).le
  have hFnn : ∀ x, 0 ≤ (p x).toReal * F x := fun x ↦ by
    by_cases hx : p x = 0
    · simp [hx]
    · exact mul_nonneg ENNReal.toReal_nonneg ((exp_pos _).le.trans (hpoint x hx))
  have hsumF : Summable fun x ↦ (p x).toReal * F x :=
    (((hsum1.add (hsumD.mul_left t)).add (hsumD2'.mul_left g)).mul_right
      (exp (-(g * V k h)))).congr fun x ↦ by simp only [hF, hD]; ring
  have htsumF : ∑' x, (p x).toReal * F x =
      (1 + t * ∑' x, (p x).toReal * D x + g * ∑' x, (p x).toReal * D x ^ 2) *
        exp (-(g * V k h)) := by
    have hHas := ((hsum1.hasSum.add (hsumD.hasSum.mul_left t)).add
      (hsumD2'.hasSum.mul_left g)).mul_right (exp (-(g * V k h)))
    rw [htsum1] at hHas
    refine HasSum.tsum_eq ?_
    convert hHas using 1
    funext x
    simp only [hF]
    ring
  calc p.expectENN (fun x ↦ ENNReal.ofReal (exp (t * D x - g * V k h)))
      ≤ p.expectENN (fun x ↦ ENNReal.ofReal (F x)) :=
        PMF.expectENN_mono fun x hx ↦ ENNReal.ofReal_le_ofReal (hpoint x hx)
    _ = ENNReal.ofReal (∑' x, (p x).toReal * F x) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hFnn hsumF]
        refine tsum_congr fun x ↦ ?_
        by_cases hx : p x = 0
        · simp [hx]
        · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top x)]
    _ ≤ 1 := by
        rw [ENNReal.ofReal_le_one, htsumF]
        calc (1 + t * ∑' x, (p x).toReal * D x + g * ∑' x, (p x).toReal * D x ^ 2) *
              exp (-(g * V k h))
            ≤ (1 + g * V k h) * exp (-(g * V k h)) := by
              refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
              have h1 := mul_nonpos_of_nonneg_of_nonpos ht hmeanD
              have h2 := mul_le_mul_of_nonneg_left hD2' hg0
              linarith
          _ ≤ exp (g * V k h) * exp (-(g * V k h)) :=
              mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (g * V k h)]) (exp_pos _).le
          _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

/-- **For a step kernel $K$ on a set $\alpha$ with horizon $n$, which gives a discrete law $K_k(h)$
on $\alpha$ for each $k < n$ and each history $h$ of length $k$, a supermartingale $X$ along $K$,
real functions $V_k$ on the histories of length $k$, and $b > 0$ such that at every history $h$ of
length $k < n$ of positive probability the increments $D(x) = X_{k+1}(h, x) - X_k(h)$ satisfy
$D(x) \le b$ on the support of $K_k(h)$ and $\sum_x K_k(h)(x) D(x)^2 \le V_k(h)$, the series
converging, and for reals $v$, $\varepsilon$ and a tilt $t \ge 0$,
$\Pr[\exists k \le n : X_k \ge X_0 + \varepsilon,\ W_k \le v]$ is at most
$\exp(-t\varepsilon + g_b(t) v)$, with $W_k = \sum_{j < k} V_j$ and
$g_b(t) = (e^{tb} - 1 - tb)/b^2$.** Here $X_k$ and $W_k$ are taken at the history of the first $k$
coordinates of a history of length $n$, each new coordinate drawn from $K$ given the earlier ones,
and $V_j$ at the history of its first $j$ coordinates.

Source: in substance, D. A. Freedman, *On tail probabilities for martingales*, The Annals of
Probability 3 (1975). -/
theorem toOuterMeasure_exists_ge_le_tilt (K : (t : Fin n) → (Fin t → α) → PMF α)
    {X : (k : ℕ) → (Fin k → α) → ℝ} (hX : IsSupermartingale K X) {b : ℝ} (hb : 0 < b)
    (V : (k : ℕ) → (Fin k → α) → ℝ)
    (hcap : ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
      ∀ x, K ⟨k, hk⟩ h x ≠ 0 → X (k + 1) (Fin.snoc h x) - X k h ≤ b)
    (hvar : ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
      Summable (fun x ↦ (K ⟨k, hk⟩ h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2) ∧
        ∑' x, (K ⟨k, hk⟩ h x).toReal * (X (k + 1) (Fin.snoc h x) - X k h) ^ 2 ≤ V k h)
    (v ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (historyLaw K n le_rfl).toOuterMeasure {h | ∃ k, ∃ hk : k ≤ n,
        X 0 Fin.elim0 + ε ≤ X k (fun j ↦ h (Fin.castLE hk j)) ∧
          ∑ j : Fin k, V j (fun l ↦ h (Fin.castLE (j.2.le.trans hk) l)) ≤ v} ≤
      ENNReal.ofReal (exp (-t * ε + coefficient b t * v)) := by
  set g := coefficient b t with hg
  have hg0 : 0 ≤ g := div_nonneg (by linarith [add_one_le_exp (t * b)]) (sq_nonneg _)
  let M : (k : ℕ) → (Fin k → α) → ℝ≥0∞ := fun k h ↦ ENNReal.ofReal (exp (t * (X k h -
    X 0 Fin.elim0) - g * ∑ j : Fin k, V j (fun l ↦ h (Fin.castLE j.2.le l))))
  have hM : ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
      (K ⟨k, hk⟩ h).expectENN (fun x ↦ M (k + 1) (Fin.snoc h x)) ≤ M k h := fun k hk h hh ↦ by
    have hW : ∀ x, ∑ j : Fin (k + 1), V j (fun l ↦ (Fin.snoc h x : Fin (k + 1) → α)
        (Fin.castLE j.2.le l)) = ∑ j : Fin k, V j (fun l ↦ h (Fin.castLE j.2.le l)) + V k h :=
      fun x ↦ by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine sum_congr rfl fun j _ ↦ congrArg _ (funext fun l ↦ ?_)
          rw [show (Fin.castLE (Fin.castSucc j).2.le l : Fin (k + 1)) =
            Fin.castSucc (Fin.castLE j.2.le l) from Fin.ext rfl, Fin.snoc_castSucc]
        · exact congrArg _ (funext fun l ↦ by
            rw [show (Fin.castLE (Fin.last k).2.le l : Fin (k + 1)) = Fin.castSucc l from
              Fin.ext rfl, Fin.snoc_castSucc])
    have hsplit : ∀ x, M (k + 1) (Fin.snoc h x) = M k h * ENNReal.ofReal
        (exp (t * (X (k + 1) (Fin.snoc h x) - X k h) - g * V k h)) := fun x ↦ by
      simp only [M]
      rw [hW, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      congr 2
      ring
    rw [show (fun x ↦ M (k + 1) (Fin.snoc h x)) = fun x ↦ M k h * ENNReal.ofReal
        (exp (t * (X (k + 1) (Fin.snoc h x) - X k h) - g * V k h)) from funext hsplit]
    calc (K ⟨k, hk⟩ h).expectENN (fun x ↦ M k h * ENNReal.ofReal
          (exp (t * (X (k + 1) (Fin.snoc h x) - X k h) - g * V k h)))
        = M k h * (K ⟨k, hk⟩ h).expectENN (fun x ↦ ENNReal.ofReal
            (exp (t * (X (k + 1) (Fin.snoc h x) - X k h) - g * V k h))) := by
          unfold PMF.expectENN
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun x ↦ by ring
      _ ≤ M k h * 1 := by
          gcongr
          exact expectENN_exp_step_le K hX hb V hcap hvar ht k hk h hh
      _ = M k h := mul_one _
  set c := ENNReal.ofReal (exp (t * ε - g * v)) with hc
  have hville := mul_toOuterMeasure_exists_le_le K M hM c
  have hM0 : M 0 Fin.elim0 = 1 := by simp [M]
  have hsub : {h : Fin n → α | ∃ k, ∃ hk : k ≤ n,
      X 0 Fin.elim0 + ε ≤ X k (fun j ↦ h (Fin.castLE hk j)) ∧
        ∑ j : Fin k, V j (fun l ↦ h (Fin.castLE (j.2.le.trans hk) l)) ≤ v} ⊆
      {h | ∃ k, ∃ hk : k ≤ n, c ≤ M k (fun j ↦ h (Fin.castLE hk j))} := by
    rintro h ⟨k, hk, h1, h2⟩
    refine ⟨k, hk, ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)⟩
    have h1' := mul_le_mul_of_nonneg_left (show ε ≤ X k (fun j ↦ h (Fin.castLE hk j)) -
      X 0 Fin.elim0 by linarith) ht
    have h2' := mul_le_mul_of_nonneg_left h2 hg0
    change t * ε - g * v ≤ t * (X k (fun j ↦ h (Fin.castLE hk j)) - X 0 Fin.elim0) -
      g * ∑ j : Fin k, V j (fun l ↦ h (Fin.castLE (j.2.le.trans hk) l))
    linarith
  have hcpos : c ≠ 0 := by rw [hc]; exact (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (historyLaw K n le_rfl).toOuterMeasure _
      ≤ (historyLaw K n le_rfl).toOuterMeasure
          {h | ∃ k, ∃ hk : k ≤ n, c ≤ M k (fun j ↦ h (Fin.castLE hk j))} :=
        (historyLaw K n le_rfl).toOuterMeasure.mono hsub
    _ ≤ c⁻¹ := by
        rw [ENNReal.le_inv_iff_mul_le, mul_comm, ← hM0]
        exact hville
    _ = ENNReal.ofReal (exp (-t * ε + g * v)) := by
        rw [hc, ← ENNReal.ofReal_inv_of_pos (exp_pos _), ← exp_neg]
        congr 2
        ring

end ProbabilityTheory.AdaptiveCount
