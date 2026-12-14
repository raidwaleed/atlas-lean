/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Crooks entropy-production fluctuation theorem

This module proves the discrete-time Crooks fluctuation theorem (`fluctuation_theorem`,
$P_F(+\omega) = e^{\omega} P_R(-\omega)$) and the nonequilibrium work relation (`work_relation`,
$\omega_F[x] = \beta(W[x] - \Delta F)$ and $\langle e^{-\beta W} \rangle = e^{-\beta \Delta F}$)
for microscopically reversible Markov dynamics on a finite state space $\sigma$.

Sources: G. E. Crooks, "Entropy production fluctuation theorem and the nonequilibrium work
relation for free energy differences", Phys. Rev. E 60 (1999) 2721–2726, Eqs. (2), (3), (5), (6)
and (10) (arXiv:cond-mat/9901352).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.CrooksFluctuationTheoremWanted

open Finset

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}

/-- A path of `n` steps: the states `x_0, …, x_n`. -/
abbrev Path (σ : Type*) (n : ℕ) : Type _ := Fin (n + 1) → σ

/-- The time reversal `x̄(-t)` of a path: `(x̄_n, …, x̄_0)` for the involution `bar` of states. -/
def reversePath (bar : σ → σ) (x : Path σ n) : Path σ n :=
  fun j => bar (x (Fin.rev j))

/-- The path weight `∏_i M_i(x_i, x_{i+1})` of the path `x` under the matrices `M_0, …, M_{n-1}`
of a protocol, for arbitrary real entries. When every `M_i` is stochastic (nonnegative entries,
each row summing to `1`), it is the conditional probability of following `x` from `x_0`. -/
def condPathProb (M : Fin n → σ → σ → ℝ) (x : Path σ n) : ℝ :=
  ∏ i : Fin n, M i (x i.castSucc) (x i.succ)

/-- The path weight `ρ(x_0) ∏_i M_i(x_i, x_{i+1})` of the path `x` for the initial weights `ρ`
and the matrices `M`, for arbitrary real entries. When `ρ` is a probability vector and every `M_i`
is stochastic, it is the probability of `x` for the process with initial law `ρ` and transition
matrices `M`. -/
def pathProb (ρ : σ → ℝ) (M : Fin n → σ → σ → ℝ) (x : Path σ n) : ℝ :=
  ρ (x 0) * condPathProb M x

/-- The path functional `ω[x] = ln ρ(x_0) - ln ρ'(x̄_n) - β Q[x]` of a path of the process with
initial density `ρ` and heat functional `Q` (that of its own protocol), where `ρ'` is the initial
density of the other process; `ρ` and `ρ'` are arbitrary positive laws. Under microscopic
reversibility (`MicroReversible`), it agrees with the log-ratio `ln (P[x] / P'[x̄(-t)])` of the
probability of `x` under this process and that of its time reversal under the other on their
common positive support (the two probabilities vanish together), and extends it to the paths
where both vanish and the ratio is undefined: transitions need only be nonnegative, and with
identity transitions every path that changes state is such a path. It is Crooks's entropy
production (Eq. (6)) when `ρ'` is the time reversal of the final density of this process. -/
noncomputable def entropyProduction (bar : σ → σ) (ρ ρ' : σ → ℝ) (β : ℝ) (Q : Path σ n → ℝ)
    (x : Path σ n) : ℝ :=
  Real.log (ρ (x 0)) - Real.log (ρ' (bar (x (Fin.last n)))) - β * Q x

/-- The setting of Crooks (1999): `bar` is an involution of the states; the initial densities
`ρ_F` and `ρ_R` are positive probability vectors; the transition matrices `M` (forward
protocol) and `MR` (time-reversed protocol) are stochastic; the heats `QF` (forward protocol)
and `QR` (time-reversed protocol) satisfy `QR[x̄(-t)] = -QF[x]` for every path `x`; and the
dynamics are microscopically reversible:
`∏_i M_i(x_i, x_{i+1}) = e^{-β QF[x]} ∏_i MR_i(x̄_{n-i}, x̄_{n-i-1})` for every path `x`. -/
structure MicroReversible (bar : σ → σ) (β : ℝ) (ρF ρR : σ → ℝ) (M MR : Fin n → σ → σ → ℝ)
    (QF QR : Path σ n → ℝ) : Prop where
  bar_bar : ∀ s, bar (bar s) = s
  ρF_pos : ∀ s, 0 < ρF s
  ρR_pos : ∀ s, 0 < ρR s
  sum_ρF : ∑ s, ρF s = 1
  sum_ρR : ∑ s, ρR s = 1
  M_nonneg : ∀ i s s', 0 ≤ M i s s'
  MR_nonneg : ∀ i s s', 0 ≤ MR i s s'
  sum_M : ∀ i s, ∑ s', M i s s' = 1
  sum_MR : ∀ i s, ∑ s', MR i s s' = 1
  heat_reverse : ∀ x, QR (reversePath bar x) = -QF x
  micro_rev : ∀ x,
    condPathProb M x = Real.exp (-β * QF x) * condPathProb MR (reversePath bar x)

private lemma reversePath_reversePath {σ : Type*} {n : ℕ} {bar : σ → σ}
    (hbar : ∀ s, bar (bar s) = s) (x : Path σ n) :
    reversePath bar (reversePath bar x) = x := by
  funext j
  simp [reversePath, hbar]

private lemma reversePath_zero {σ : Type*} {n : ℕ} (bar : σ → σ) (x : Path σ n) :
    reversePath bar x 0 = bar (x (Fin.last n)) := by
  simp [reversePath]

private lemma reversePath_last {σ : Type*} {n : ℕ} (bar : σ → σ) (x : Path σ n) :
    reversePath bar x (Fin.last n) = bar (x 0) := by
  simp [reversePath]

private lemma entropyProduction_reverse {σ : Type*} [Fintype σ] {n : ℕ} {bar : σ → σ} {β : ℝ}
    {ρF ρR : σ → ℝ} {M MR : Fin n → σ → σ → ℝ} {QF QR : Path σ n → ℝ}
    (h : MicroReversible bar β ρF ρR M MR QF QR) (x : Path σ n) :
    entropyProduction bar ρR ρF β QR (reversePath bar x) =
      -entropyProduction bar ρF ρR β QF x := by
  simp only [entropyProduction, reversePath_zero, reversePath_last, h.bar_bar, h.heat_reverse]
  ring

private lemma pathProb_eq_exp_mul_reverse {σ : Type*} [Fintype σ] {n : ℕ} {bar : σ → σ} {β : ℝ}
    {ρF ρR : σ → ℝ} {M MR : Fin n → σ → σ → ℝ} {QF QR : Path σ n → ℝ}
    (h : MicroReversible bar β ρF ρR M MR QF QR) (x : Path σ n) :
    pathProb ρF M x =
      Real.exp (entropyProduction bar ρF ρR β QF x) *
        pathProb ρR MR (reversePath bar x) := by
  have hρF : 0 < ρF (x 0) := h.ρF_pos _
  have hρR : 0 < ρR (bar (x (Fin.last n))) := h.ρR_pos _
  simp only [pathProb, entropyProduction, reversePath_zero, h.micro_rev x]
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hρF, Real.exp_log hρR,
    show -β * QF x = -(β * QF x) by ring, Real.exp_neg]
  field_simp [hρR.ne', (Real.exp_pos (β * QF x)).ne']

private lemma sum_pathProb_eq_one {σ : Type*} [Fintype σ] {n : ℕ} {ρ : σ → ℝ}
    {M : Fin n → σ → σ → ℝ}
    (hρ : ∑ s, ρ s = 1) (hM : ∀ i s, ∑ s', M i s s' = 1) :
    ∑ x : Path σ n, pathProb ρ M x = 1 := by
  induction n with
  | zero =>
    simp only [pathProb, condPathProb, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact (Fintype.sum_equiv (Equiv.funUnique (Fin 1) σ) _ _ (fun _ => rfl)).trans hρ
  | succ k ih =>
    let snoc : Path σ k → σ → Path σ (k + 1) :=
      fun y s => Fin.snoc (α := fun _ : Fin (k + 2) => σ) y s
    have hsplit : ∑ x : Path σ (k + 1), pathProb ρ M x =
        ∑ p : σ × Path σ k, pathProb ρ M (snoc p.2 p.1) := by
      symm
      exact Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k + 2) => σ))
        (fun p => pathProb ρ M (snoc p.2 p.1)) (fun x => pathProb ρ M x) (fun _ => rfl)
    rw [hsplit, Fintype.sum_prod_type_right]
    have hterm : ∀ (y : Path σ k) (s : σ),
        pathProb ρ M (snoc y s) =
          pathProb ρ (fun i => M i.castSucc) y * M (Fin.last k) (y (Fin.last k)) s := by
      intro y s
      simp only [pathProb, condPathProb, Fin.prod_univ_castSucc]
      have h0 : snoc y s 0 = y 0 := by
        simp [snoc]
      have hprod : ∏ i : Fin k,
            M i.castSucc (snoc y s i.castSucc.castSucc) (snoc y s i.castSucc.succ) =
          ∏ i : Fin k, M i.castSucc (y i.castSucc) (y i.succ) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [snoc]
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      have hlast1 : snoc y s (Fin.last k).castSucc = y (Fin.last k) := by
        simp [snoc]
      have hlast2 : snoc y s (Fin.last k).succ = s := by
        simp [snoc]
      rw [h0, hprod, hlast1, hlast2]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hM, mul_one]
    exact ih (fun i => hM i.castSucc)

omit [DecidableEq σ] in
/-- **Crooks fluctuation theorem.** Assume the setting `MicroReversible` (`bar` an involution;
positive initial probability vectors `ρ_F`, `ρ_R`; stochastic matrices `M`, `MR`; forward and
reverse heats with `QR[x̄(-t)] = -QF[x]`; microscopic reversibility with `QF`). Then for every
real `ω`, the probabilities `P_F(ω) = ∑_{x : ω_F[x] = ω} P_F[x]` and
`P_R(-ω) = ∑_{y : ω_R[y] = -ω} P_R[y]` satisfy `P_F(+ω) = e^{ω} P_R(-ω)` (Crooks 1999, Eq. (2)),
where `ω_F[x] = ln ρ_F(x_0) - ln ρ_R(x̄_n) - β QF[x]` and
`ω_R[y] = ln ρ_R(y_0) - ln ρ_F(ȳ_n) - β QR[y]` are the path functionals of the forward and
reverse processes (`entropyProduction`), for arbitrary positive initial laws `ρ_F`, `ρ_R`. Each
agrees with the log-ratio of the probabilities of a path and of its time reversal on their common
positive support, and extends it to the paths where both probabilities vanish. They are Crooks's
entropy productions when `ρ_R` is the time reversal of the final density of the forward process
(and `ρ_F` that of the reverse process), as in the source.

Source: G. E. Crooks, "Entropy production fluctuation theorem and the nonequilibrium work
relation for free energy differences", Phys. Rev. E 60 (1999) 2721–2726, Eq. (2)
(arXiv:cond-mat/9901352). -/
theorem fluctuation_theorem (bar : σ → σ) (β : ℝ) (ρF ρR : σ → ℝ)
    (M MR : Fin n → σ → σ → ℝ) (QF QR : Path σ n → ℝ)
    (h : MicroReversible bar β ρF ρR M MR QF QR) (ω : ℝ) :
    ∑ x ∈ univ.filter (fun x => entropyProduction bar ρF ρR β QF x = ω), pathProb ρF M x =
      Real.exp ω *
        ∑ y ∈ univ.filter (fun y => entropyProduction bar ρR ρF β QR y = -ω), pathProb ρR MR y := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun x _ => reversePath bar x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [entropyProduction_reverse h x, hx]
  · intro x₁ _ x₂ _ hEq
    have := congrArg (reversePath bar) hEq
    simpa only [reversePath_reversePath h.bar_bar] using this
  · intro y hy
    refine ⟨reversePath bar y, ?_, reversePath_reversePath h.bar_bar y⟩
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    have hrev := entropyProduction_reverse h (reversePath bar y)
    rw [reversePath_reversePath h.bar_bar y] at hrev
    linarith
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    rw [pathProb_eq_exp_mul_reverse h x, hx]

omit [DecidableEq σ] in
/-- **Nonequilibrium work relation.** Assume the setting `MicroReversible` with `β > 0` and
canonical initial densities: `ρ_F(s) = e^{-β E_0(s)} / Z_0` and
`ρ_R(bar s) = e^{-β E_1(s)} / Z_1` for all `s`, with `Z_0 = ∑_s e^{-β E_0(s)}` and
`Z_1 = ∑_s e^{-β E_1(s)}`. Let the work be `W[x] = E_1(x_n) - E_0(x_0) - QF[x]` and
`ΔF = -β⁻¹ ln Z_1 + β⁻¹ ln Z_0`. Then the forward path functional
`ω_F[x] = ln ρ_F(x_0) - ln ρ_R(x̄_n) - β QF[x]` (`entropyProduction` with the forward heat `QF`,
which agrees with the forward path log-ratio where that is defined) is `β (W[x] - ΔF)` for every
path (Crooks 1999, Eq. (10)), and `∑_x P_F[x] e^{-β W[x]} = e^{-β ΔF}` (Eq. (3)). Canonical
initial densities do not make the final density of the forward process that of `E_1` (identity
transitions keep `ρ_F`), so `ω_F` is the entropy production of Eq. (6) only when the forward
process ends in the equilibrium of `E_1`, as in the source, where the system relaxes to it after
the driving; the work relation holds without this.

Source: G. E. Crooks, "Entropy production fluctuation theorem and the nonequilibrium work
relation for free energy differences", Phys. Rev. E 60 (1999) 2721–2726, Eqs. (10) and (3)
(arXiv:cond-mat/9901352). -/
theorem work_relation (bar : σ → σ) (β : ℝ) (hβ : 0 < β) (ρF ρR : σ → ℝ)
    (M MR : Fin n → σ → σ → ℝ) (QF QR : Path σ n → ℝ)
    (h : MicroReversible bar β ρF ρR M MR QF QR) (E₀ E₁ : σ → ℝ)
    (hρF : ∀ s, ρF s = Real.exp (-β * E₀ s) / ∑ s', Real.exp (-β * E₀ s'))
    (hρR : ∀ s, ρR (bar s) = Real.exp (-β * E₁ s) / ∑ s', Real.exp (-β * E₁ s')) :
    (∀ x : Path σ n, entropyProduction bar ρF ρR β QF x =
      β * ((E₁ (x (Fin.last n)) - E₀ (x 0) - QF x) -
        (-β⁻¹ * Real.log (∑ s', Real.exp (-β * E₁ s')) +
          β⁻¹ * Real.log (∑ s', Real.exp (-β * E₀ s'))))) ∧
      ∑ x : Path σ n, pathProb ρF M x * Real.exp (-β * (E₁ (x (Fin.last n)) - E₀ (x 0) - QF x)) =
        Real.exp (-β * (-β⁻¹ * Real.log (∑ s', Real.exp (-β * E₁ s')) +
          β⁻¹ * Real.log (∑ s', Real.exp (-β * E₀ s')))) := by
  have hne : Nonempty σ := by
    by_contra h_empty
    have : IsEmpty σ := not_nonempty_iff.mp h_empty
    have h0 : (∑ s : σ, ρF s) = 0 := by simp
    linarith [h.sum_ρF]
  have hZ₀ : 0 < ∑ s' : σ, Real.exp (-β * E₀ s') :=
    Finset.sum_pos (fun s' _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ₁ : 0 < ∑ s' : σ, Real.exp (-β * E₁ s') :=
    Finset.sum_pos (fun s' _ => Real.exp_pos _) Finset.univ_nonempty
  have hpart1 : ∀ x : Path σ n, entropyProduction bar ρF ρR β QF x =
      β * ((E₁ (x (Fin.last n)) - E₀ (x 0) - QF x) -
        (-β⁻¹ * Real.log (∑ s', Real.exp (-β * E₁ s')) +
          β⁻¹ * Real.log (∑ s', Real.exp (-β * E₀ s')))) := by
    intro x
    simp only [entropyProduction, hρF, hρR]
    rw [Real.log_div (Real.exp_pos _).ne' hZ₀.ne',
      Real.log_div (Real.exp_pos _).ne' hZ₁.ne',
      Real.log_exp, Real.log_exp]
    field_simp [hβ.ne']
    ring
  refine ⟨hpart1, ?_⟩
  set ΔF : ℝ :=
    -β⁻¹ * Real.log (∑ s', Real.exp (-β * E₁ s')) +
      β⁻¹ * Real.log (∑ s', Real.exp (-β * E₀ s'))
  have hterm : ∀ x : Path σ n,
      pathProb ρF M x * Real.exp (-β * (E₁ (x (Fin.last n)) - E₀ (x 0) - QF x)) =
        Real.exp (-β * ΔF) * pathProb ρR MR (reversePath bar x) := by
    intro x
    rw [pathProb_eq_exp_mul_reverse h x, hpart1 x]
    have hexp :
        Real.exp (β * ((E₁ (x (Fin.last n)) - E₀ (x 0) - QF x) - ΔF)) *
            Real.exp (-β * (E₁ (x (Fin.last n)) - E₀ (x 0) - QF x)) =
          Real.exp (-β * ΔF) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (β * ((E₁ (x (Fin.last n)) - E₀ (x 0) - QF x) - ΔF)) *
            pathProb ρR MR (reversePath bar x) *
            Real.exp (-β * (E₁ (x (Fin.last n)) - E₀ (x 0) - QF x))
          = (Real.exp (β * ((E₁ (x (Fin.last n)) - E₀ (x 0) - QF x) - ΔF)) *
              Real.exp (-β * (E₁ (x (Fin.last n)) - E₀ (x 0) - QF x))) *
              pathProb ρR MR (reversePath bar x) := by ring
      _ = Real.exp (-β * ΔF) * pathProb ρR MR (reversePath bar x) := by rw [hexp]
  simp_rw [hterm, ← Finset.mul_sum]
  let revEquiv : Path σ n ≃ Path σ n :=
    { toFun := reversePath bar
      invFun := reversePath bar
      left_inv := reversePath_reversePath h.bar_bar
      right_inv := reversePath_reversePath h.bar_bar }
  have hsum : ∑ x : Path σ n, pathProb ρR MR (reversePath bar x) =
      ∑ y : Path σ n, pathProb ρR MR y :=
    Fintype.sum_equiv revEquiv _ _ (fun _ => rfl)
  rw [hsum, sum_pathProb_eq_one h.sum_ρR h.sum_MR, mul_one]

end WantedExt.Biology.Biophysics.CrooksFluctuationTheoremWanted
