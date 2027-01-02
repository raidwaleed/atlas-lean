/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Risk.ArrowPratt
import Domains.Economics.TailExponent
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# The Aumann–Serrano riskiness of a gamble

A gamble on a finite probability space $\Omega$ has positive probabilities $p(\omega)$ that sum to
$1$ and amounts of money $g(\omega)$, with a possible loss, $g(\omega) < 0$ for some $\omega$, and a
positive mean $\sum_\omega p(\omega) g(\omega) > 0$ (`IsGamble`). Every value of $g$ then has
positive probability. How risky is such a gamble, as a property of the gamble alone?

The riskiness $R(g)$ (`riskiness`) is the unique positive number with
$\mathbb{E}[e^{-g/R(g)}] = \sum_\omega p(\omega) e^{-g(\omega)/R(g)} = 1$. For $a > 0$ the mean
$\mathbb{E}[e^{-a g}]$ is below $1$ exactly when $a < 1/R(g)$, equal to $1$ exactly when
$a = 1/R(g)$, and above $1$ exactly when $a > 1/R(g)$. Multiplying all amounts by $t > 0$
multiplies the riskiness by $t$.

For $\alpha > 0$ the utility $u_\alpha(x) = -e^{-\alpha x}$ (`caraUtility`) has the constant
coefficient of absolute risk aversion $\alpha$ (`absoluteRiskAversion_caraUtility`). An agent with
this utility accepts the gamble at the wealth $w$ when $\mathbb{E}[u_\alpha(w + g)] > u_\alpha(w)$.
It is indifferent, $\mathbb{E}[u_\alpha(w + g)] = u_\alpha(w)$, exactly when $\alpha = 1/R(g)$, at
every wealth: the riskiness is the reciprocal of the coefficient of the indifferent agent. With a
smaller positive coefficient the agent accepts the gamble, and with a larger one it rejects it.

* `IsGamble`, `riskiness`: gambles and their riskiness.
* `riskiness_spec`: the riskiness is the unique positive solution.
* `sum_exp_lt_one_iff`: the sign of $\mathbb{E}[e^{-a g}] - 1$ for $a > 0$.
* `riskiness_mul`: positive multiples.
* `riskiness_eq_inv_cara`: the agents with constant absolute risk aversion.

**Reading.** The gamble that wins $2$ or loses $1$ with probability $1/2$ each has riskiness
$1/\log \varphi \approx 2.08$, with $\varphi = (1 + \sqrt 5)/2$: with $x = e^{1/R}$ the equation
reads $x^{-2}/2 + x/2 = 1$, whose root above $1$ is $\varphi$. An agent with constant absolute risk
aversion $1/4$ accepts it, and one with coefficient $1$ rejects it.
-/

@[expose] public section

namespace MathlibExt.Economics.Risk.Riskiness

open Finset Real

variable {Ω : Type*} [Fintype Ω]

/-- **Gambles on a finite probability space.** Let $\Omega$ be a finite set,
$p : \Omega \to \mathbb{R}$ and $g : \Omega \to \mathbb{R}$. Then $(p, g)$ is a gamble if
$p(\omega) > 0$ for every $\omega$, $\sum_\omega p(\omega) = 1$, $g(\omega) < 0$ for some $\omega$
(a possible loss), and $\sum_\omega p(\omega) g(\omega) > 0$ (a positive mean). The amounts
$g(\omega)$ are the values of the gamble, each with positive probability.

Source: in substance, R. J. Aumann and R. Serrano, An economic index of riskiness, Journal of
Political Economy 116 (2008). -/
structure IsGamble (p g : Ω → ℝ) : Prop where
  pos : ∀ ω, 0 < p ω
  sum_eq_one : ∑ ω, p ω = 1
  exists_neg : ∃ ω, g ω < 0
  mean_pos : 0 < ∑ ω, p ω * g ω

open scoped Classical in
/-- **The riskiness of a gamble.** For $p, g : \Omega \to \mathbb{R}$ on a finite set $\Omega$, a
positive number $r$ with $\sum_\omega p(\omega) e^{-g(\omega)/r} = 1$ when there is one, and $0$
when there is none. For a gamble there is exactly one such number; otherwise, when several exist,
the value is one of them.

Source: in substance, R. J. Aumann and R. Serrano, An economic index of riskiness, Journal of
Political Economy 116 (2008). -/
noncomputable def riskiness (p g : Ω → ℝ) : ℝ :=
  if h : ∃ r : ℝ, 0 < r ∧ ∑ ω, p ω * exp (-(g ω / r)) = 1 then Classical.choose h else 0

-- The mean of `e^{-a g}`.
private noncomputable def mgf (p g : Ω → ℝ) (a : ℝ) : ℝ :=
  ∑ ω, p ω * exp (-(a * g ω))

-- Some small `a > 0` has `E[e^{-a g}] < 1`.
private theorem exists_mgf_lt_one {p g : Ω → ℝ} (hg : IsGamble p g) :
    ∃ a, 0 < a ∧ mgf p g a < 1 := by
  set m := ∑ ω, p ω * g ω with hm
  set M := ∑ ω, p ω * g ω ^ 2 with hM
  set B := 1 + ∑ ω, |g ω| with hB
  have hM0 : 0 ≤ M := sum_nonneg fun ω _ => mul_nonneg (hg.pos ω).le (sq_nonneg _)
  have hB0 : 0 < B := by
    have := sum_nonneg fun ω (_ : ω ∈ univ) => abs_nonneg (g ω)
    linarith
  have hgB : ∀ ω, |g ω| ≤ B := fun ω => by
    have := single_le_sum (f := fun ω => |g ω|) (fun ω _ => abs_nonneg _) (mem_univ ω)
    linarith
  set a := min (1 / B) (m / (M + 1)) with ha
  have ha0 : 0 < a := lt_min (by positivity) (div_pos hg.mean_pos (by linarith))
  refine ⟨a, ha0, ?_⟩
  have hbound : ∀ ω, exp (-(a * g ω)) ≤ 1 - a * g ω + a ^ 2 * g ω ^ 2 := by
    intro ω
    have hx : |-(a * g ω)| ≤ 1 := by
      rw [abs_neg, abs_mul, abs_of_pos ha0]
      calc a * |g ω| ≤ 1 / B * B := mul_le_mul (min_le_left _ _) (hgB ω) (abs_nonneg _)
            (by positivity)
        _ = 1 := by field_simp
    have h := abs_exp_sub_one_sub_id_le hx
    have h' := (abs_le.1 h).2
    nlinarith
  have hsum : mgf p g a ≤ 1 - a * m + a ^ 2 * M := by
    calc mgf p g a ≤ ∑ ω, p ω * (1 - a * g ω + a ^ 2 * g ω ^ 2) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hbound ω) (hg.pos ω).le
      _ = 1 - a * m + a ^ 2 * M := by
          simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_one, hg.sum_eq_one,
            hm, hM, mul_sum]
          congr 1
          · congr 1
            exact sum_congr rfl fun ω _ => by ring
          · exact sum_congr rfl fun ω _ => by ring
  have haM : a * M < m := by
    calc a * M ≤ m / (M + 1) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM0
      _ < m := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith [hg.mean_pos]
  nlinarith

-- The mean of `e^{-s δ g}` as the moment function of the values `e^{-δ g}`, indexed by `Fin n`.
private theorem mgf_mul_eq_momentFn (p g : Ω → ℝ) (δ s : ℝ) :
    mgf p g (s * δ) = MathlibExt.Economics.TailExponentWanted.momentFn (Fintype.card Ω)
      (fun i => exp (-(δ * g ((Fintype.equivFin Ω).symm i))))
      (fun i => p ((Fintype.equivFin Ω).symm i)) s := by
  unfold mgf MathlibExt.Economics.TailExponentWanted.momentFn
  rw [← (Fintype.equivFin Ω).symm.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.rpow_eq_pow, ← Real.exp_mul]
  congr 2
  ring

open MathlibExt.Economics.TailExponentWanted in
-- The mean of `e^{-a g}` crosses `1` at exactly one `a > 0`, from below, by the tail exponent
-- equation for the values `e^{-δ g}` with `E[e^{-δ g}] < 1`.
private theorem mgf_cross {p g : Ω → ℝ} (hg : IsGamble p g) :
    ∃ c, 0 < c ∧ mgf p g c = 1 ∧ (∀ a, 0 < a → a < c → mgf p g a < 1) ∧
      ∀ a, c < a → 1 < mgf p g a := by
  obtain ⟨δ, hδ0, hδ⟩ := exists_mgf_lt_one hg
  set e := Fintype.equivFin Ω
  set A : Fin (Fintype.card Ω) → ℝ := fun i => exp (-(δ * g (e.symm i)))
  set W : Fin (Fintype.card Ω) → ℝ := fun i => p (e.symm i)
  have hpos : ∀ i, 0 < A i := fun i => exp_pos _
  have hw : ∀ i, 0 ≤ W i := fun i => (hg.pos _).le
  have hsum : ∑ i, W i = 1 := by
    rw [← hg.sum_eq_one, ← e.symm.sum_comp]
  have hexp : ∑ i, W i * A i < 1 := by
    have h := mgf_mul_eq_momentFn p g δ 1
    rw [one_mul] at h
    simpa only [momentFn, Real.rpow_eq_pow, Real.rpow_one, h] using hδ
  have hgt : ∃ i, 0 < W i ∧ 1 < A i := by
    obtain ⟨ω₀, hω₀⟩ := hg.exists_neg
    refine ⟨e ω₀, ?_, ?_⟩
    · simpa [W] using hg.pos ω₀
    · simp only [A, Equiv.symm_apply_apply, Real.one_lt_exp_iff]
      nlinarith
  have hmom : ∀ s, mgf p g (s * δ) = momentFn (Fintype.card Ω) A W s :=
    fun s => mgf_mul_eq_momentFn p g δ s
  have hφ := momentFn_strictConvexOn A W hpos hw hgt
  have h0 := momentFn_zero A W hsum
  obtain ⟨⟨μ, ⟨hμ0, hμ⟩, -⟩, -⟩ := tailExponent_unique_positive_root A W hpos hw hsum hexp hgt
  have hrw : ∀ a, mgf p g a = momentFn (Fintype.card Ω) A W (a / δ) := fun a => by
    rw [← hmom, div_mul_cancel₀ _ hδ0.ne']
  refine ⟨μ * δ, mul_pos hμ0 hδ0, by rw [hmom, hμ], fun a ha0 hac => ?_, fun a hca => ?_⟩
  · rw [hrw]
    exact momentFn_lt_one_of_lt_of_le_one A W hφ h0 hμ0 hμ.le (div_pos ha0 hδ0)
      ((div_lt_iff₀ hδ0).2 hac)
  · rw [hrw]
    exact one_lt_momentFn_of_lt_of_root A W hφ h0 hμ0 hμ ((lt_div_iff₀ hδ0).2 hca)

-- The defining equation in terms of `a = 1 / r`.
private theorem sum_exp_div (p g : Ω → ℝ) (r : ℝ) :
    ∑ ω, p ω * exp (-(g ω / r)) = mgf p g r⁻¹ := by
  simp only [mgf, div_eq_inv_mul]

/-- **For a gamble on a finite probability space with a possible loss and a positive mean, the
riskiness $R(g)$ is the unique positive number with
$\sum_\omega p(\omega) e^{-g(\omega)/R(g)} = 1$.** Here the probabilities $p(\omega)$ are positive
and sum to $1$, some amount $g(\omega)$ is negative and the mean $\sum_\omega p(\omega) g(\omega)$
is positive. Then $R(g) > 0$, the equation holds at $R(g)$, and every $r > 0$ that solves it equals
$R(g)$.

Source: in substance, R. J. Aumann and R. Serrano, An economic index of riskiness, Journal of
Political Economy 116 (2008). -/
theorem riskiness_spec {p g : Ω → ℝ} (hg : IsGamble p g) :
    0 < riskiness p g ∧ ∑ ω, p ω * exp (-(g ω / riskiness p g)) = 1 ∧
      ∀ r, 0 < r → ∑ ω, p ω * exp (-(g ω / r)) = 1 → r = riskiness p g := by
  obtain ⟨c, hc0, hFc, hlt, hgt⟩ := mgf_cross hg
  have huniq : ∀ r, 0 < r → ∑ ω, p ω * exp (-(g ω / r)) = 1 → r = c⁻¹ := by
    intro r hr h
    rw [sum_exp_div] at h
    rcases lt_trichotomy r⁻¹ c with h1 | h1 | h1
    · exact absurd h (hlt _ (inv_pos.2 hr) h1).ne
    · rw [← h1, inv_inv]
    · exact absurd h (hgt _ h1).ne'
  have hex : ∃ r : ℝ, 0 < r ∧ ∑ ω, p ω * exp (-(g ω / r)) = 1 :=
    ⟨c⁻¹, inv_pos.2 hc0, by rw [sum_exp_div, inv_inv, hFc]⟩
  have hR : riskiness p g = c⁻¹ := by
    rw [riskiness, dite_eq_left hex]
    exact huniq _ (Classical.choose_spec hex).1 (Classical.choose_spec hex).2
  rw [hR]
  exact ⟨inv_pos.2 hc0, by rw [sum_exp_div, inv_inv, hFc], huniq⟩

/-- **For a gamble on a finite probability space with a possible loss and a positive mean, and for
$a > 0$, the mean $\sum_\omega p(\omega) e^{-a g(\omega)}$ is below $1$ exactly when $a < 1/R(g)$,
equal to $1$ exactly when $a = 1/R(g)$, and above $1$ exactly when $a > 1/R(g)$.** Here $R(g)$ is
the riskiness of the gamble.

Source: in substance, R. J. Aumann and R. Serrano, An economic index of riskiness, Journal of
Political Economy 116 (2008). -/
theorem sum_exp_lt_one_iff {p g : Ω → ℝ} (hg : IsGamble p g) {a : ℝ} (ha : 0 < a) :
    (∑ ω, p ω * exp (-(a * g ω)) < 1 ↔ a < (riskiness p g)⁻¹) ∧
      (∑ ω, p ω * exp (-(a * g ω)) = 1 ↔ a = (riskiness p g)⁻¹) ∧
      (1 < ∑ ω, p ω * exp (-(a * g ω)) ↔ (riskiness p g)⁻¹ < a) := by
  obtain ⟨hR0, hR, -⟩ := riskiness_spec hg
  obtain ⟨c, hc0, hFc, hlt, hgt⟩ := mgf_cross hg
  have hc : (riskiness p g)⁻¹ = c := by
    rw [sum_exp_div] at hR
    rcases lt_trichotomy (riskiness p g)⁻¹ c with h1 | h1 | h1
    · exact absurd hR (hlt _ (inv_pos.2 hR0) h1).ne
    · exact h1
    · exact absurd hR (hgt _ h1).ne'
  change (mgf p g a < 1 ↔ _) ∧ (mgf p g a = 1 ↔ _) ∧ (1 < mgf p g a ↔ _)
  rw [hc]
  rcases lt_trichotomy a c with h1 | h1 | h1
  · have := hlt a ha h1
    exact ⟨iff_of_true this h1, iff_of_false this.ne h1.ne,
      iff_of_false (by linarith) (by linarith)⟩
  · subst h1
    exact ⟨iff_of_false (by linarith) (lt_irrefl _), iff_of_true hFc rfl,
      iff_of_false (by linarith) (lt_irrefl _)⟩
  · have := hgt a h1
    exact ⟨iff_of_false (by linarith) (by linarith), iff_of_false this.ne' h1.ne',
      iff_of_true this h1⟩

/-- **For a gamble on a finite probability space with a possible loss and a positive mean, and for
$t > 0$, the amounts $t g(\omega)$ form a gamble with the riskiness $t R(g)$.** Here the
probabilities are the same, and $R(g)$ is the riskiness of $g$.

Source: in substance, R. J. Aumann and R. Serrano, An economic index of riskiness, Journal of
Political Economy 116 (2008). -/
theorem riskiness_mul {p g : Ω → ℝ} (hg : IsGamble p g) {t : ℝ} (ht : 0 < t) :
    IsGamble p (fun ω => t * g ω) ∧ riskiness p (fun ω => t * g ω) = t * riskiness p g := by
  have htg : IsGamble p (fun ω => t * g ω) := by
    obtain ⟨ω₀, hω₀⟩ := hg.exists_neg
    refine ⟨hg.pos, hg.sum_eq_one, ⟨ω₀, mul_neg_of_pos_of_neg ht hω₀⟩, ?_⟩
    have : ∑ ω, p ω * (t * g ω) = t * ∑ ω, p ω * g ω := by
      rw [mul_sum]
      exact sum_congr rfl fun ω _ => by ring
    rw [this]
    exact mul_pos ht hg.mean_pos
  refine ⟨htg, ?_⟩
  obtain ⟨hR0, hR, -⟩ := riskiness_spec hg
  refine ((riskiness_spec htg).2.2 _ (mul_pos ht hR0) ?_).symm
  rw [← hR]
  exact sum_congr rfl fun ω _ => by
    congr 2
    field_simp

/-- **For a gamble on a finite probability space with a possible loss and a positive mean, the
riskiness $R(g)$ is $1/\alpha$, where $\alpha > 0$ is the coefficient of absolute risk aversion of
the utility $u_\alpha(x) = -e^{-\alpha x}$ that is indifferent to the gamble; with a smaller
positive coefficient the agent accepts the gamble, with a larger one it rejects it, at every wealth
$w$.** Here an agent
with utility $u$ accepts the gamble at the wealth $w$ when
$\sum_\omega p(\omega) u(w + g(\omega)) > u(w)$, and is indifferent when the two are equal. Then:

1. the utility $u_{1/R(g)}$ has absolute risk aversion $1/R(g)$ at every wealth;
2. for $\alpha > 0$, the agent with utility $u_\alpha$ is indifferent at $w$ exactly when
   $\alpha = 1/R(g)$;
3. for $0 < \beta < 1/R(g)$, the agent with utility $u_\beta$ accepts the gamble at $w$;
4. for $\beta > 1/R(g)$, the agent with utility $u_\beta$ strictly prefers not to take it at $w$.

Source: in substance, R. J. Aumann and R. Serrano, An economic index of riskiness, Journal of
Political Economy 116 (2008). -/
theorem riskiness_eq_inv_cara {p g : Ω → ℝ} (hg : IsGamble p g) (w : ℝ) :
    (∀ x, absoluteRiskAversion (caraUtility (riskiness p g)⁻¹) x = (riskiness p g)⁻¹) ∧
    (∀ α, 0 < α → (∑ ω, p ω * caraUtility α (w + g ω) = caraUtility α w ↔
      α = (riskiness p g)⁻¹)) ∧
    (∀ β, 0 < β → β < (riskiness p g)⁻¹ → caraUtility β w < ∑ ω, p ω * caraUtility β (w + g ω)) ∧
    (∀ β, (riskiness p g)⁻¹ < β → ∑ ω, p ω * caraUtility β (w + g ω) < caraUtility β w) := by
  have hR0 := (riskiness_spec hg).1
  have hu : ∀ α, ∑ ω, p ω * caraUtility α (w + g ω) =
      caraUtility α w * ∑ ω, p ω * exp (-(α * g ω)) := by
    intro α
    rw [mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp only [caraUtility, mul_add, neg_add, exp_add]
    ring
  have hneg : ∀ α, caraUtility α w < 0 := fun α => by
    simp only [caraUtility]
    exact neg_neg_of_pos (exp_pos _)
  refine ⟨fun x => absoluteRiskAversion_caraUtility (inv_pos.2 hR0) x, fun α hα => ?_,
    fun β hβ hβR => ?_, fun β hβR => ?_⟩
  · rw [hu, ← (sum_exp_lt_one_iff hg hα).2.1]
    constructor
    · intro h
      have := hneg α
      have h' : caraUtility α w * (∑ ω, p ω * exp (-(α * g ω)) - 1) = 0 := by linarith
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' this.ne
      · linarith
    · intro h
      rw [h, mul_one]
  · rw [hu]
    have h1 := (sum_exp_lt_one_iff hg hβ).1.2 hβR
    have := hneg β
    nlinarith
  · have hβ : 0 < β := (inv_pos.2 hR0).trans hβR
    rw [hu]
    have h1 := (sum_exp_lt_one_iff hg hβ).2.2.2 hβR
    have := hneg β
    nlinarith

end MathlibExt.Economics.Risk.Riskiness
