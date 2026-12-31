/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import CSLibExt.Algorithms.Lean.MDP.OffPolicyQLambda
public import MathlibExt.Probability.MarkovChain.AbelResolvent

/-!
# The λ-return operator and its resolvent

For a Markov reward process with stochastic matrix $P$ on a finite set $S$, a transition reward
$g(i, j)$ with mean $\bar g_i = \sum_j P_{ij} g(i, j)$ and a discount $0 \le \gamma < 1$, the
$(m+1)$-step return of $J$ adds the first $m+1$ discounted mean rewards and
$\gamma^{m+1} P^{m+1} J$. For $0 \le \lambda < 1$ the λ-return mixes these returns:
$$T^{(\lambda)} J = (1 - \lambda) \sum_{m \ge 0} \lambda^m \Bigl(\sum_{k=0}^m \gamma^k P^k \bar g
+ \gamma^{m+1} P^{m+1} J\Bigr),$$
and $T^{(1)} J$ is the discounted value $J^* = \sum_{k \ge 0} \gamma^k P^k \bar g$. For
$0 \le \lambda \le 1$ the difference $T^{(\lambda)}J-J$ is the resolvent of $\gamma\lambda P$
applied to the temporal difference $\bar g + \gamma P J - J$.

* `Cslib.Algorithms.Lean.MarkovDecision.Simplex.lambdaReturnOperator`: the operator
  $T^{(\lambda)}$.
* `Cslib.Algorithms.Lean.MarkovDecision.Simplex.lambdaReturnOperator_spec`: convergence of the
  series, the resolvent formula, the fixed point $J^*$, the limit at $\lambda = 1$ and the value
  at $\lambda = 0$.

The discounted value is `mrpValue` of `CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess`, and the
invertibility of $I - c P$ for $|c| < 1$ comes from
`MathlibExt.Probability.MarkovChain.AbelResolvent`.
-/

@[expose] public section

open Finset Matrix Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **λ-return operator. For a finite set $S$, a stochastic matrix $P$ on $S$, a discount
$0 \le \gamma < 1$, a real $\lambda$, a transition reward $g : S \times S \to \mathbb R$ with mean
reward $\bar g_i = \sum_j P_{ij} g(i, j)$ and a value function $J : S \to \mathbb R$, the
λ-return is
$$T^{(\lambda)} J = (1 - \lambda) \sum_{m \ge 0} \lambda^m (\sum_{k=0}^m \gamma^k P^k \bar g
+ \gamma^{m+1} P^{m+1} J)$$
for $\lambda \ne 1$, and the discounted value $J^* = \sum_{k \ge 0} \gamma^k P^k \bar g$ for
$\lambda = 1$.** Here $P^0$ is the identity and $0^0 = 1$; the infinite sum is $0$ when the series
does not converge, which happens only outside $0 \le \lambda \le 1$.

Source: introduced here, as notation. -/
noncomputable def lambdaReturnOperator (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (lam : ℝ) (g : S → S → ℝ) (J : S → ℝ) : S → ℝ :=
  if lam = 1 then mrpValue P hP hγ0 hγ1 (fun i ↦ ∑ j, P i j * g i j)
  else (1 - lam) • ∑' m : ℕ, lam ^ m •
    ((∑ k ∈ range (m + 1), γ ^ k • (P ^ k *ᵥ fun i ↦ ∑ j, P i j * g i j)) +
      γ ^ (m + 1) • (P ^ (m + 1) *ᵥ J))

-- The powers of a stochastic matrix do not increase the sup norm.
private theorem norm_pow_mulVec_le {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) (k : ℕ)
    (v : S → ℝ) : ‖P ^ k *ᵥ v‖ ≤ ‖v‖ :=
  norm_mulVec_le_of_mem_rowStochastic (pow_mem hP k) v

-- The discounted value is the resolvent of `γ P` applied to the reward.
private theorem mrpValue_eq_inv_mulVec {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (c : S → ℝ) :
    mrpValue P hP hγ0 hγ1 c = (1 - γ • P)⁻¹ *ᵥ c := by
  have hdet : IsUnit (1 - γ • P).det := (isUnit_iff_isUnit_det _).1
    (isUnit_one_sub_smul_of_mem_rowStochastic hP (abs_lt.2 ⟨by linarith, hγ1⟩))
  have h : (1 - γ • P) *ᵥ mrpValue P hP hγ0 hγ1 c = c := by
    funext s
    rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mrpValue_eq hP hγ0 hγ1 c s]
    simp [mulVec, dotProduct]
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, h]

-- The Neumann series of `q P` applied to a vector, for `0 ≤ q < 1`: the partial sums converge to
-- the discounted value (`tendsto_mrpValue`), and the series converges absolutely.
private theorem hasSum_pow_mulVec {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (v : S → ℝ) :
    HasSum (fun k : ℕ ↦ q ^ k • (P ^ k *ᵥ v)) ((1 - q • P)⁻¹ *ᵥ v) ∧
      Summable fun k : ℕ ↦ ‖q ^ k • (P ^ k *ᵥ v)‖ := by
  have hnorm : Summable fun k : ℕ ↦ ‖q ^ k • (P ^ k *ᵥ v)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hq0]
      exact mul_le_mul_of_nonneg_left (norm_pow_mulVec_le hP k v) (pow_nonneg hq0 k))
      ((summable_geometric_of_lt_one hq0 hq1).mul_right ‖v‖)
  refine ⟨?_, hnorm⟩
  have hs := hnorm.of_norm.hasSum
  rwa [tendsto_nhds_unique hs.tendsto_sum_nat (tendsto_mrpValue hP hq0 hq1 v),
    mrpValue_eq_inv_mulVec] at hs

-- For `0 ≤ λ < 1`, the λ-return is `R ḡ + (1 - λ) γ R (P J)`, with `R` the resolvent of
-- `γ λ P`, and its series converges absolutely.
private theorem lambdaReturnOperator_eq_of_lt {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (c J : S → ℝ) :
    Summable (fun m : ℕ ↦ ‖lam ^ m • ((∑ k ∈ range (m + 1), γ ^ k • (P ^ k *ᵥ c)) +
      γ ^ (m + 1) • (P ^ (m + 1) *ᵥ J))‖) ∧
    (1 - lam) • ∑' m : ℕ, lam ^ m • ((∑ k ∈ range (m + 1), γ ^ k • (P ^ k *ᵥ c)) +
      γ ^ (m + 1) • (P ^ (m + 1) *ᵥ J)) =
      (1 - (γ * lam) • P)⁻¹ *ᵥ c + ((1 - lam) * γ) • ((1 - (γ * lam) • P)⁻¹ *ᵥ (P *ᵥ J)) := by
  have hq0 : 0 ≤ γ * lam := mul_nonneg hγ0 hl0
  have hq1 : γ * lam < 1 := by nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℕ → S → ℝ, u = fun m ↦ ∑ k ∈ range (m + 1), γ ^ k • (P ^ k *ᵥ c) :=
    ⟨_, rfl⟩
  have hu' : ∀ m, ∑ k ∈ range (m + 1), γ ^ k • (P ^ k *ᵥ c) = u m := fun m ↦ by rw [hu]
  simp only [hu']
  -- bounds on the partial sums
  have hgeom : ∀ m, ∑ k ∈ range (m + 1), γ ^ k ≤ (1 - γ)⁻¹ := fun m ↦ by
    rw [← tsum_geometric_of_lt_one hγ0 hγ1]
    exact (summable_geometric_of_lt_one hγ0 hγ1).sum_le_tsum _ fun k _ ↦ pow_nonneg hγ0 k
  have hub : ∀ m, ‖u m‖ ≤ (1 - γ)⁻¹ * ‖c‖ := fun m ↦ by
    rw [← hu' m]
    calc ‖∑ k ∈ range (m + 1), γ ^ k • (P ^ k *ᵥ c)‖
        ≤ ∑ k ∈ range (m + 1), ‖γ ^ k • (P ^ k *ᵥ c)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ range (m + 1), γ ^ k * ‖c‖ := sum_le_sum fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hγ0]
          exact mul_le_mul_of_nonneg_left (norm_pow_mulVec_le hP k c) (pow_nonneg hγ0 k)
      _ = (∑ k ∈ range (m + 1), γ ^ k) * ‖c‖ := by rw [sum_mul]
      _ ≤ (1 - γ)⁻¹ * ‖c‖ := mul_le_mul_of_nonneg_right (hgeom m) (norm_nonneg c)
  have hJb : ∀ m : ℕ, ‖γ ^ (m + 1) • (P ^ (m + 1) *ᵥ J)‖ ≤ ‖J‖ := fun m ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hγ0]
    calc γ ^ (m + 1) * ‖P ^ (m + 1) *ᵥ J‖ ≤ 1 * ‖J‖ :=
          mul_le_mul (pow_le_one₀ hγ0 hγ1.le) (norm_pow_mulVec_le hP _ J) (norm_nonneg _)
            zero_le_one
      _ = ‖J‖ := one_mul _
  have hlam : Summable fun m : ℕ ↦ lam ^ m := summable_geometric_of_lt_one hl0 hl1
  have hsumm : ∀ (w : ℕ → S → ℝ) (C : ℝ), (∀ m, ‖w m‖ ≤ C) →
      Summable fun m : ℕ ↦ ‖lam ^ m • w m‖ := fun w C hw ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hl0]
      exact mul_le_mul_of_nonneg_left (hw m) (pow_nonneg hl0 m)) (hlam.mul_right C)
  have hS1 := hsumm u _ hub
  have hS2 := hsumm (fun m ↦ γ ^ (m + 1) • (P ^ (m + 1) *ᵥ J)) _ hJb
  refine ⟨hsumm _ _ fun m ↦ (norm_add_le _ _).trans (add_le_add (hub m) (hJb m)), ?_⟩
  -- the bootstrap part: `∑ λ^m γ^(m+1) P^(m+1) J = γ R (P J)`
  have hB : HasSum (fun m : ℕ ↦ lam ^ m • (γ ^ (m + 1) • (P ^ (m + 1) *ᵥ J)))
      (γ • ((1 - (γ * lam) • P)⁻¹ *ᵥ (P *ᵥ J))) := by
    have h := ((hasSum_pow_mulVec hP hq0 hq1 (P *ᵥ J)).1).const_smul γ
    convert h using 1
    funext m
    rw [smul_smul, smul_smul, pow_succ, mul_pow, mulVec_mulVec, ← pow_succ]
    congr 1
    ring
  -- the reward part: `(1 - λ) ∑ λ^m u_m = ∑ (γ λ)^m P^m c = R c`
  obtain ⟨U, hU⟩ := hS1.of_norm
  have hA : HasSum (fun m : ℕ ↦ lam ^ m • (γ ^ m • (P ^ m *ᵥ c))) ((1 - lam) • U) := by
    have hshift := (hasSum_nat_add_iff' 1).2 hU
    have hscal := hU.const_smul lam
    have hdiff := hshift.sub hscal
    have e : ∀ m : ℕ, lam ^ (m + 1) • u (m + 1) - lam • lam ^ m • u m =
        lam ^ (m + 1) • (γ ^ (m + 1) • (P ^ (m + 1) *ᵥ c)) := fun m ↦ by
      rw [smul_smul, ← pow_succ', ← smul_sub, ← hu', ← hu', sum_range_succ _ (m + 1),
        add_sub_cancel_left]
    simp only [e] at hdiff
    rw [← hasSum_nat_add_iff' 1]
    convert hdiff using 1
    rw [hu]
    simp only [sum_range_one, zero_add, pow_zero, one_smul, one_mulVec]
    module
  have hR := (hasSum_pow_mulVec hP hq0 hq1 c).1
  have hA' : HasSum (fun m : ℕ ↦ lam ^ m • (γ ^ m • (P ^ m *ᵥ c)))
      ((1 - (γ * lam) • P)⁻¹ *ᵥ c) := by
    convert hR using 1
    funext m
    rw [smul_smul, mul_pow, mul_comm]
  simp only [smul_add]
  rw [hS1.of_norm.tsum_add hS2.of_norm, smul_add, hU.tsum_eq, hA.unique hA', hB.tsum_eq,
    smul_smul]

-- The λ-return without its definition by cases, for a reward vector `c` equal to the mean reward.
private theorem lambdaReturnOperator_eq {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (g : S → S → ℝ) {c : S → ℝ}
    (hc : ∀ i, c i = ∑ j, P i j * g i j) (lam : ℝ) (J : S → ℝ) :
    lambdaReturnOperator P hP hγ0 hγ1 lam g J =
      if lam = 1 then mrpValue P hP hγ0 hγ1 c
      else (1 - lam) • ∑' m : ℕ, lam ^ m • ((∑ k ∈ range (m + 1), γ ^ k • (P ^ k *ᵥ c)) +
        γ ^ (m + 1) • (P ^ (m + 1) *ᵥ J)) := by
  have hcg : (fun i ↦ ∑ j, P i j * g i j) = c := funext fun i ↦ (hc i).symm
  rw [lambdaReturnOperator, hcg]

-- The matrix `1 - γ λ P` is invertible for `0 ≤ λ ≤ 1`.
private theorem isUnit_one_sub_mul_smul {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    IsUnit (1 - (γ * lam) • P) :=
  isUnit_one_sub_smul_of_mem_rowStochastic hP (abs_lt.2 ⟨by nlinarith, by nlinarith⟩)

-- The resolvent formula for `0 ≤ λ ≤ 1`.
private theorem lambdaReturnOperator_sub {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (g : S → S → ℝ) {c : S → ℝ}
    (hc : ∀ i, c i = ∑ j, P i j * g i j) {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (J : S → ℝ) :
    lambdaReturnOperator P hP hγ0 hγ1 lam g J - J =
      (1 - (γ * lam) • P)⁻¹ *ᵥ (c + γ • (P *ᵥ J) - J) := by
  have hdet := (isUnit_iff_isUnit_det _).1 (isUnit_one_sub_mul_smul hP hγ0 hγ1 hl0 hl1)
  obtain ⟨R, hR⟩ : ∃ R, R = (1 - (γ * lam) • P)⁻¹ := ⟨_, rfl⟩
  rw [← hR]
  have hRJ : R *ᵥ J = J + (γ * lam) • (R *ᵥ (P *ᵥ J)) := by
    have h : R *ᵥ ((1 - (γ * lam) • P) *ᵥ J) = J := by
      rw [mulVec_mulVec, hR, nonsing_inv_mul _ hdet, one_mulVec]
    rw [sub_mulVec, one_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, sub_eq_iff_eq_add] at h
    exact h
  have hexp : R *ᵥ (c + γ • (P *ᵥ J) - J) = R *ᵥ c + γ • (R *ᵥ (P *ᵥ J)) - R *ᵥ J := by
    rw [mulVec_sub, mulVec_add, mulVec_smul]
  rw [hexp, hRJ, lambdaReturnOperator_eq hP hγ0 hγ1 g hc]
  rcases eq_or_lt_of_le hl1 with h1 | h1
  · simp only [h1, ↓reduceIte]
    rw [mrpValue_eq_inv_mulVec, hR, h1, mul_one]
    abel
  · simp only [h1.ne, ↓reduceIte]
    rw [(lambdaReturnOperator_eq_of_lt hP hγ0 hγ1 hl0 h1 c J).2, ← hR]
    module

-- The λ-return tends to the discounted value as `λ ↑ 1`.
private theorem tendsto_lambdaReturnOperator {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (g : S → S → ℝ) {c : S → ℝ}
    (hc : ∀ i, c i = ∑ j, P i j * g i j) (J : S → ℝ) :
    Tendsto (fun lam ↦ lambdaReturnOperator P hP hγ0 hγ1 lam g J) (𝓝[<] 1)
      (𝓝 (mrpValue P hP hγ0 hγ1 c)) := by
  have hdet1 := (isUnit_iff_isUnit_det _).1 (isUnit_one_sub_mul_smul hP hγ0 hγ1 zero_le_one le_rfl)
  have hf : ContinuousAt (fun lam : ℝ ↦ 1 - (γ * lam) • P) 1 :=
    (continuous_const.sub ((continuous_const.mul continuous_id).smul
      continuous_const)).continuousAt
  have hinv : ContinuousAt (fun lam : ℝ ↦ (1 - (γ * lam) • P)⁻¹) 1 :=
    ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv (1 - (γ * 1) • P)
      (NormedRing.inverse_continuousAt (Units.mk0 _ hdet1.ne_zero))) hf
  obtain ⟨w, hw⟩ : ∃ w, w = c + γ • (P *ᵥ J) - J := ⟨_, rfl⟩
  have hcont : ContinuousAt (fun lam : ℝ ↦ J + (1 - (γ * lam) • P)⁻¹ *ᵥ w) 1 :=
    continuousAt_const.add
      ((continuous_id.matrix_mulVec continuous_const).continuousAt.comp hinv)
  have hval : J + (1 - (γ * 1) • P)⁻¹ *ᵥ w = mrpValue P hP hγ0 hγ1 c := by
    rw [hw, ← lambdaReturnOperator_sub hP hγ0 hγ1 g hc zero_le_one le_rfl J, add_sub_cancel,
      lambdaReturnOperator_eq hP hγ0 hγ1 g hc]
    simp only [↓reduceIte]
  rw [← hval]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with lam hl
  rw [hw, ← lambdaReturnOperator_sub hP hγ0 hγ1 g hc hl.1.le hl.2.le J, add_sub_cancel]

/-- **The λ-return operator and its resolvent. Let $S$ be a finite set, $P$ a stochastic matrix on
$S$, $g : S \times S \to \mathbb R$ a transition reward with mean reward
$\bar g_i = \sum_j P_{ij} g(i, j)$, $0 \le \gamma < 1$ a discount, $I = P^0$ the identity,
$J^* = \sum_{k \ge 0} \gamma^k P^k \bar g$ the discounted value and $T^{(\lambda)}$ the
λ-return operator. Then:**
1. **the series of $J^*$ converges absolutely;**
2. **for $0 \le \lambda < 1$ and every $J : S \to \mathbb R$, the series of $T^{(\lambda)} J$
   converges absolutely;**
3. **for $0 \le \lambda \le 1$ the matrix $I - \gamma\lambda P$ is invertible, and
   $T^{(\lambda)} J - J = (I - \gamma\lambda P)^{-1}(\bar g + \gamma P J - J)$ for every $J$;**
4. **$T^{(\lambda)} J^* = J^*$ for $0 \le \lambda \le 1$;**
5. **$T^{(\lambda)} J \to J^*$ as $\lambda \uparrow 1$, for every $J$;**
6. **$T^{(0)} J = \bar g + \gamma P J$ for every $J$.**

Here $J^*$ is the discounted value of the Markov reward process, the unique solution of
$J^* = \bar g + \gamma P J^*$, and the vector $c$ of the statement is $\bar g$. The norm of the
series is the sup norm, and $0^0 = 1$.

Source: derived here. -/
theorem lambdaReturnOperator_spec {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (g : S → S → ℝ) {c : S → ℝ}
    (hc : ∀ i, c i = ∑ j, P i j * g i j) :
    (HasSum (fun k : ℕ ↦ γ ^ k • (P ^ k *ᵥ c)) (mrpValue P hP hγ0 hγ1 c) ∧
      Summable fun k : ℕ ↦ ‖γ ^ k • (P ^ k *ᵥ c)‖) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam < 1 → ∀ J : S → ℝ,
      Summable fun m : ℕ ↦ ‖lam ^ m • ((∑ k ∈ range (m + 1), γ ^ k • (P ^ k *ᵥ c)) +
        γ ^ (m + 1) • (P ^ (m + 1) *ᵥ J))‖) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → IsUnit (1 - (γ * lam) • P) ∧ ∀ J : S → ℝ,
      lambdaReturnOperator P hP hγ0 hγ1 lam g J - J =
        (1 - (γ * lam) • P)⁻¹ *ᵥ (c + γ • (P *ᵥ J) - J)) ∧
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      lambdaReturnOperator P hP hγ0 hγ1 lam g (mrpValue P hP hγ0 hγ1 c) =
        mrpValue P hP hγ0 hγ1 c) ∧
    (∀ J : S → ℝ, Tendsto (fun lam ↦ lambdaReturnOperator P hP hγ0 hγ1 lam g J) (𝓝[<] 1)
      (𝓝 (mrpValue P hP hγ0 hγ1 c))) ∧
    ∀ J : S → ℝ, lambdaReturnOperator P hP hγ0 hγ1 0 g J = c + γ • (P *ᵥ J) := by
  have hunit : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → IsUnit (1 - (γ * lam) • P) := fun lam hl0 hl1 ↦
    isUnit_one_sub_mul_smul hP hγ0 hγ1 hl0 hl1
  have hres : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ J : S → ℝ,
      lambdaReturnOperator P hP hγ0 hγ1 lam g J - J =
        (1 - (γ * lam) • P)⁻¹ *ᵥ (c + γ • (P *ᵥ J) - J) := fun lam hl0 hl1 J ↦
    lambdaReturnOperator_sub hP hγ0 hγ1 g hc hl0 hl1 J
  refine ⟨?_, fun lam hl0 hl1 J ↦ (lambdaReturnOperator_eq_of_lt hP hγ0 hγ1 hl0 hl1 c J).1,
    fun lam hl0 hl1 ↦ ⟨hunit lam hl0 hl1, hres lam hl0 hl1⟩, fun lam hl0 hl1 ↦ ?_, fun J ↦ ?_,
    fun J ↦ ?_⟩
  · have h := hasSum_pow_mulVec hP hγ0 hγ1 c
    rw [mrpValue_eq_inv_mulVec]
    exact h
  · have h := hres lam hl0 hl1 (mrpValue P hP hγ0 hγ1 c)
    have h0 : c + γ • (P *ᵥ mrpValue P hP hγ0 hγ1 c) - mrpValue P hP hγ0 hγ1 c = 0 := by
      funext s
      rw [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mrpValue_eq hP hγ0 hγ1 c s,
        Pi.zero_apply, mulVec, dotProduct]
      ring
    rw [h0, mulVec_zero, sub_eq_zero] at h
    exact h
  · exact tendsto_lambdaReturnOperator hP hγ0 hγ1 g hc J
  · have h := hres 0 le_rfl zero_le_one J
    rw [mul_zero, zero_smul, sub_zero, inv_one, one_mulVec, sub_eq_iff_eq_add] at h
    rw [h]
    abel

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
