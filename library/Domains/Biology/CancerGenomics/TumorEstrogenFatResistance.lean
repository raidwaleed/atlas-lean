/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TumorEstrogenFat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Analysis.ODE.CauchyPeano
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Well-posedness of the resistance-extended tumor–estrogen–fat model

Akman, Arendt, Geisler, Kristensen, Frigessi and Köhn-Luque extend the tumor–estrogen–fat model
of `Domains.Biology.CancerGenomics.TumorEstrogenFat` by splitting the tumor into
estrogen-sensitive cells `S` and resistant cells `R`, with estrogen `E` and fat `F`, under a
constant aromatase-inhibitor treatment that scales estrogen production by `p ∈ (0, 1]`:

`S' = k₁ E / (a₁ + E) · S (1 - m₁ (S + η R)) - c a₂ˡ / (a₂ˡ + Eˡ) · S - c a₃ˡ / (a₃ˡ + Eˡ) · S`,
`R' = k₃ R (1 - m₁ (S + η R)) + c a₃ˡ / (a₃ˡ + Eˡ) · S`,
`E' = p r F - μ E`,   `F' = k₂ F (1 - m₂ F) - α (S + R) F`,

with all fourteen parameters positive (`ResistanceParams`, which reuses the six parameters
`TumorEstrogenFat.Params` of the base model). A solution (`IsResistanceSolution`) uses the base
model's convention: derivatives within `[0, ∞)` at every `t ≥ 0`.

For nonnegative initial data there is a unique solution on `[0, ∞)`, and it is nonnegative and
bounded.

## Main definitions and results

* `ResistanceParams`: the fourteen positive parameters.
* `IsResistanceSolution`: solutions of the extended model on `[0, ∞)`.
* `isResistanceSolution_spec`: existence, uniqueness, nonnegativity and boundedness.

## Implementation notes

* `field P p θ` is the right-hand side on states `(S, R, E, F)`, with a function `θ` of `E` in the
  place of the power `Eˡ`. The bounds of `Solves.bounds` hold for every `θ` that is continuous and
  nonnegative on `[0, ∞)`; they come from the inequality `u' ≥ g u` (`nonneg_of_ge`).
* For `l < 1` the power `Eˡ` is not Lipschitz at `E = 0`. For uniqueness (`eq_of_solves`), two
  solutions on `[0, T]` satisfy `|E₁ˡ - E₂ˡ| ≤ (A + B t ^ (l - 1)) |E₁ - E₂|` on `(0, T)`: if
  `E₀ = 0 < F₀`, then `E(t) ≥ κ t` with `κ > 0`; if `E₀ > 0`, then `E` has a positive lower bound
  on `[0, T]`; if `E₀ = F₀ = 0`, then `E = 0`. The factor `A + B t ^ (l - 1)` is integrable.
* For existence (`exists_solution`), the maximal solution from a start with `E > 0` exists on
  `[0, ∞)`, as it stays in a compact set with `E > 0` on every bounded interval. If `E₀ = 0 < F₀`,
  the Cauchy–Peano theorem gives a solution on some `[0, δ]`, which is continued from `δ`. If
  `E₀ = F₀ = 0`, the equation with `θ = 0` is solved.
* The proof does not use the hypothesis `p ≤ 1`.

## References

* [T. Akman, L. M. Arendt, J. Geisler, V. N. Kristensen, A. Frigessi and A. Köhn-Luque,
  *Modeling of mouse experiments suggests that optimal anti-hormonal treatment for breast cancer
  is diet-dependent* (Section 3, the extended model (3.1) and Proposition 2)][akman2023diet]
  (not read; unverified), published as [*Modeling of Mouse Experiments Suggests that Optimal
  Anti-Hormonal Treatment for Breast Cancer is Diet-Dependent*][akman2024diet]
  (not read; unverified).
-/

@[expose] public section

open Set

namespace WantedExt.Biology.CancerGenomics.TumorEstrogenFatWanted

/-- **Parameters of the resistance-extended tumor–estrogen–fat model.** The six positive
parameters of the base model (`Domains.Biology.CancerGenomics.TumorEstrogenFat.Params`: maximal
growth rate `k₁` of sensitive cells, half-saturation estrogen level `a₁`, inverse carrying
capacity `m₁`, estrogen production rate `r` per unit fat, estrogen washout rate `μ` and fat
consumption rate `α`), together with eight more positive parameters: the fat growth rate `k₂`, the
growth rate `k₃` of resistant cells, the Hill thresholds `a₂` (death of sensitive cells at low
estrogen) and `a₃` (adaptation into resistant cells), the inverse carrying capacity `m₂` of fat,
the maximal death and adaptation rate `c`, the Hill coefficient `l` and the competition factor
`η` of resistant cells.

Source: [T. Akman et al., *Modeling of mouse experiments suggests that optimal anti-hormonal
treatment for breast cancer is diet-dependent* (Section 3, the extended model
(3.1))][akman2023diet];
all parameters are positive, as on the page that states the result. -/
structure ResistanceParams extends Domains.Biology.CancerGenomics.TumorEstrogenFat.Params where
  /-- The fat growth rate `k₂`. -/
  k₂ : ℝ
  /-- The growth rate `k₃` of resistant cells. -/
  k₃ : ℝ
  /-- The Hill threshold `a₂` for the death of sensitive cells at low estrogen. -/
  a₂ : ℝ
  /-- The Hill threshold `a₃` for the adaptation of sensitive cells into resistant cells. -/
  a₃ : ℝ
  /-- The inverse carrying capacity `m₂` of fat. -/
  m₂ : ℝ
  /-- The maximal death and adaptation rate `c`. -/
  c : ℝ
  /-- The Hill coefficient `l`. -/
  l : ℝ
  /-- The competition factor `η` of resistant cells. -/
  η : ℝ
  k₂_pos : 0 < k₂
  k₃_pos : 0 < k₃
  a₂_pos : 0 < a₂
  a₃_pos : 0 < a₃
  m₂_pos : 0 < m₂
  c_pos : 0 < c
  l_pos : 0 < l
  η_pos : 0 < η

/-- **Solutions of the resistance-extended tumor–estrogen–fat model.**
`IsResistanceSolution P p S R E F` says that the sensitive cells `S`, the resistant cells `R`,
the estrogen concentration `E` and the fat volume `F`, as functions of time `t`, solve the
extended model with parameters `P` and constant treatment factor `p` for `t ≥ 0`: at every
`t ≥ 0`,

`S' = k₁ E / (a₁ + E) · S (1 - m₁ (S + η R)) - c a₂ˡ / (a₂ˡ + Eˡ) · S - c a₃ˡ / (a₃ˡ + Eˡ) · S`,
`R' = k₃ R (1 - m₁ (S + η R)) + c a₃ˡ / (a₃ˡ + Eˡ) · S`,
`E' = p r F - μ E`,   `F' = k₂ F (1 - m₂ F) - α (S + R) F`,

the derivatives taken within `[0, ∞)`, so one-sided at `t = 0`, as in the base model's
`Domains.Biology.CancerGenomics.TumorEstrogenFat.IsSolution`. Values at times `t < 0` are not
constrained, the initial values are not part of the predicate, the powers `xˡ` are the real
powers `Real.rpow`, and the quotients are Lean's division, with `x / 0 = 0`.

Source: [T. Akman et al., *Modeling of mouse experiments suggests that optimal anti-hormonal
treatment for breast cancer is diet-dependent* (Section 3, the extended model
(3.1))][akman2023diet];
derivatives within `[0, ∞)` are the base model's convention for a solution on `[0, ∞)`. -/
structure IsResistanceSolution (P : ResistanceParams) (p : ℝ) (S R E F : ℝ → ℝ) : Prop where
  deriv_sensitive : ∀ t, 0 ≤ t → HasDerivWithinAt S
    (P.k₁ * E t / (P.a₁ + E t) * S t * (1 - P.m₁ * (S t + P.η * R t)) -
      P.c * P.a₂ ^ P.l / (P.a₂ ^ P.l + E t ^ P.l) * S t -
      P.c * P.a₃ ^ P.l / (P.a₃ ^ P.l + E t ^ P.l) * S t) (Ici 0) t
  deriv_resistant : ∀ t, 0 ≤ t → HasDerivWithinAt R
    (P.k₃ * R t * (1 - P.m₁ * (S t + P.η * R t)) +
      P.c * P.a₃ ^ P.l / (P.a₃ ^ P.l + E t ^ P.l) * S t) (Ici 0) t
  deriv_estrogen : ∀ t, 0 ≤ t → HasDerivWithinAt E (p * P.r * F t - P.μ * E t) (Ici 0) t
  deriv_fat : ∀ t, 0 ≤ t → HasDerivWithinAt F
    (P.k₂ * F t * (1 - P.m₂ * F t) - P.α * (S t + R t) * F t) (Ici 0) t

/-! ### A linear differential inequality -/

/-- If `g` is continuous on `[a, b]`, `u' ≥ g u` on `[a, b]` and `u(a) ≥ 0`, then `u ≥ 0` on
`[a, b]`. -/
private lemma nonneg_of_ge {u u' g : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t) (hg : ContinuousOn g (Icc a b))
    (h : ∀ t ∈ Icc a b, g t * u t ≤ u' t) (h0 : 0 ≤ u a) : ∀ t ∈ Icc a b, 0 ≤ u t := by
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  set k : ℝ → ℝ := IccExtend hab ((Icc a b).domRestrict g) with hk
  have hkc : Continuous k := (continuousOn_iff_continuous_domRestrict.1 hg).Icc_extend'
  have hkg : ∀ s ∈ Icc a b, k s = g s := fun s hs => IccExtend_of_mem hab _ hs
  have hG : ∀ s, HasDerivAt (fun x => ∫ r in a..x, k r) (k s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hkc.intervalIntegrable _ _)
      (hkc.stronglyMeasurableAtFilter _ _) hkc.continuousAt
  set v : ℝ → ℝ := fun x => u x * Real.exp (-∫ r in a..x, k r) with hv
  have hvd : ∀ s ∈ Icc a b, HasDerivWithinAt v
      (u' s * Real.exp (-∫ r in a..s, k r) + u s * (Real.exp (-∫ r in a..s, k r) * -k s))
      (Icc a b) s := fun s hs => (hu s hs).mul ((hG s).neg.exp.hasDerivWithinAt)
  have hmono : MonotoneOn v (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun s hs => (hvd s hs).continuousWithinAt)
      (fun s hs => (hvd s (interior_subset hs)).mono interior_subset) fun s hs => ?_
    have hs' := interior_subset hs
    have h1 := h s hs'
    rw [← hkg s hs'] at h1
    have h2 := Real.exp_pos (-∫ r in a..s, k r)
    nlinarith
  have h1 := hmono ⟨le_rfl, hab⟩ ht ht.1
  have h2 : 0 ≤ u t * Real.exp (-∫ r in a..t, k r) := le_trans (by
    simp only [hv, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]
    exact h0) h1
  exact nonneg_of_mul_nonneg_left h2 (Real.exp_pos _)

/-! ### The vector field and the bounds of its solutions -/

section Field

variable (P : ResistanceParams) (p : ℝ)

/-- The right-hand side of the model as a function of `z = (S, R, E, F, Y)`, where `Y` stands for
the power `Eˡ`. -/
private noncomputable def rate (z : Fin 5 → ℝ) : Fin 4 → ℝ :=
  ![P.k₁ * z 2 / (P.a₁ + z 2) * z 0 * (1 - P.m₁ * (z 0 + P.η * z 1)) -
      P.c * P.a₂ ^ P.l / (P.a₂ ^ P.l + z 4) * z 0 - P.c * P.a₃ ^ P.l / (P.a₃ ^ P.l + z 4) * z 0,
    P.k₃ * z 1 * (1 - P.m₁ * (z 0 + P.η * z 1)) + P.c * P.a₃ ^ P.l / (P.a₃ ^ P.l + z 4) * z 0,
    p * P.r * z 3 - P.μ * z 2,
    P.k₂ * z 3 * (1 - P.m₂ * z 3) - P.α * (z 0 + z 1) * z 3]

/-- The point `(S, R, E, F, θ(E))` for the state `y = (S, R, E, F)`. -/
private def lift (θ : ℝ → ℝ) (y : Fin 4 → ℝ) : Fin 5 → ℝ := ![y 0, y 1, y 2, y 3, θ (y 2)]

/-- The right-hand side of the model on states `y = (S, R, E, F)`, with a function `θ` of `E` in the
place of the power `Eˡ`. -/
private noncomputable def field (θ : ℝ → ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ := rate P p (lift θ y)

/-- On `[a, b]`, the curve `x` solves `x' = field θ x`. -/
private def Solves (θ : ℝ → ℝ) (x : ℝ → Fin 4 → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt x (field P p θ (x t)) (Icc a b) t

/-- Upper bounds of `(S, R, E, F)` along a solution that starts at `y`, for `y` with nonnegative
entries (`Solves.bounds`). -/
private noncomputable def corner (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![max (y 0) (1 / P.m₁), max (y 1) (max (1 / (P.m₁ * P.η)) (P.c / (P.k₃ * P.m₁))),
    max (y 2) (p * P.r * max (y 3) (1 / P.m₂) / P.μ), max (y 3) (1 / P.m₂)]

variable {P p}

/-- Let `p > 0`, and let `θ` be continuous and nonnegative on `[0, ∞)`. A solution `x` on `[a, b]`
with nonnegative entries of `x a` has nonnegative entries and is at most `corner P p (x a)` on
`[a, b]`, and `E(t) ≥ E(a) exp (-μ (t - a))` for every `t` in `[a, b]`. -/
private lemma Solves.bounds (hp : 0 < p) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Ici 0))
    (hθ₀ : ∀ e, 0 ≤ e → 0 ≤ θ e) {x : ℝ → Fin 4 → ℝ} {a b : ℝ} (hx : Solves P p θ x a b)
    (h0 : ∀ i, 0 ≤ x a i) : ∀ t ∈ Icc a b, (∀ i, 0 ≤ x t i) ∧ (∀ i, x t i ≤ corner P p (x a) i) ∧
      x a 2 * Real.exp (-P.μ * (t - a)) ≤ x t 2 := by
  have hk₁ := P.k₁_pos
  have ha₁ := P.a₁_pos
  have hm₁ := P.m₁_pos
  have hr := P.r_pos
  have hμ := P.μ_pos
  have hk₂ := P.k₂_pos
  have hk₃ := P.k₃_pos
  have hm₂ := P.m₂_pos
  have hc := P.c_pos
  have hη := P.η_pos
  have hα := P.α_pos
  have hA₂ : 0 < P.a₂ ^ P.l := Real.rpow_pos_of_pos P.a₂_pos _
  have hA₃ : 0 < P.a₃ ^ P.l := Real.rpow_pos_of_pos P.a₃_pos _
  have hd : ∀ i, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => x s i) (field P p θ (x t) i) (Icc a b) t := fun i t ht =>
    hasDerivWithinAt_pi.1 (hx t ht) i
  have hcx : ∀ i, ContinuousOn (fun s => x s i) (Icc a b) := fun i t ht =>
    (hd i t ht).continuousWithinAt
  have c0 := hcx 0
  have c1 := hcx 1
  have c2 := hcx 2
  have c3 := hcx 3
  have f0 : ∀ t, field P p θ (x t) 0 = P.k₁ * x t 2 / (P.a₁ + x t 2) * x t 0 *
      (1 - P.m₁ * (x t 0 + P.η * x t 1)) - P.c * P.a₂ ^ P.l / (P.a₂ ^ P.l + θ (x t 2)) * x t 0 -
      P.c * P.a₃ ^ P.l / (P.a₃ ^ P.l + θ (x t 2)) * x t 0 := fun t => rfl
  have f1 : ∀ t, field P p θ (x t) 1 = P.k₃ * x t 1 * (1 - P.m₁ * (x t 0 + P.η * x t 1)) +
      P.c * P.a₃ ^ P.l / (P.a₃ ^ P.l + θ (x t 2)) * x t 0 := fun t => rfl
  have f2 : ∀ t, field P p θ (x t) 2 = p * P.r * x t 3 - P.μ * x t 2 := fun t => rfl
  have f3 : ∀ t, field P p θ (x t) 3 = P.k₂ * x t 3 * (1 - P.m₂ * x t 3) -
      P.α * (x t 0 + x t 1) * x t 3 := fun t => rfl
  -- signs, in the order `F`, `E`, `S`, `R`
  have n3 : ∀ t ∈ Icc a b, 0 ≤ x t 3 := nonneg_of_ge (hd 3)
    (g := fun t => P.k₂ * (1 - P.m₂ * x t 3) - P.α * (x t 0 + x t 1)) (by fun_prop)
    (fun t _ => by rw [f3]; exact le_of_eq (by ring)) (h0 3)
  have n2 : ∀ t ∈ Icc a b, 0 ≤ x t 2 := nonneg_of_ge (hd 2) (g := fun _ => -P.μ) (by fun_prop)
    (fun t ht => by
      rw [f2]
      nlinarith [mul_nonneg (mul_pos hp hr).le (n3 t ht)]) (h0 2)
  have cθ : ContinuousOn (fun t => θ (x t 2)) (Icc a b) := hθ.comp c2 n2
  have hY : ∀ t ∈ Icc a b, 0 ≤ θ (x t 2) := fun t ht => hθ₀ _ (n2 t ht)
  have hq : ∀ A : ℝ, 0 < A → ∀ t ∈ Icc a b, A + θ (x t 2) ≠ 0 := fun A hA t ht =>
    (add_pos_of_pos_of_nonneg hA (hY t ht)).ne'
  have hq1 : ∀ t ∈ Icc a b, P.a₁ + x t 2 ≠ 0 := fun t ht =>
    (add_pos_of_pos_of_nonneg ha₁ (n2 t ht)).ne'
  have cg : ContinuousOn (fun t => P.k₁ * x t 2 / (P.a₁ + x t 2)) (Icc a b) :=
    (continuousOn_const.mul c2).div (continuousOn_const.add c2) hq1
  have ch : ∀ A : ℝ, 0 < A →
      ContinuousOn (fun t => P.c * A / (A + θ (x t 2))) (Icc a b) := fun A hA =>
    continuousOn_const.div (continuousOn_const.add cθ) (hq A hA)
  have hg0 : ∀ t ∈ Icc a b, 0 ≤ P.k₁ * x t 2 / (P.a₁ + x t 2) := fun t ht =>
    div_nonneg (mul_nonneg hk₁.le (n2 t ht)) (add_nonneg ha₁.le (n2 t ht))
  have hh0 : ∀ A : ℝ, 0 < A → ∀ t ∈ Icc a b, 0 ≤ P.c * A / (A + θ (x t 2)) := fun A hA t ht =>
    div_nonneg (mul_pos hc hA).le (add_nonneg hA.le (hY t ht))
  have hh1 : ∀ A : ℝ, 0 < A → ∀ t ∈ Icc a b, P.c * A / (A + θ (x t 2)) ≤ P.c := fun A hA t ht => by
    rw [div_le_iff₀ (add_pos_of_pos_of_nonneg hA (hY t ht))]
    nlinarith [mul_nonneg hc.le (hY t ht)]
  have n0 : ∀ t ∈ Icc a b, 0 ≤ x t 0 := nonneg_of_ge (hd 0)
    (g := fun t => P.k₁ * x t 2 / (P.a₁ + x t 2) * (1 - P.m₁ * (x t 0 + P.η * x t 1)) -
      P.c * P.a₂ ^ P.l / (P.a₂ ^ P.l + θ (x t 2)) - P.c * P.a₃ ^ P.l / (P.a₃ ^ P.l + θ (x t 2)))
    (((cg.mul (by fun_prop)).sub (ch _ hA₂)).sub (ch _ hA₃))
    (fun t _ => by rw [f0]; exact le_of_eq (by ring)) (h0 0)
  have n1 : ∀ t ∈ Icc a b, 0 ≤ x t 1 := nonneg_of_ge (hd 1)
    (g := fun t => P.k₃ * (1 - P.m₁ * (x t 0 + P.η * x t 1))) (by fun_prop)
    (fun t ht => by
      rw [f1]
      nlinarith [mul_nonneg (hh0 _ hA₃ t ht) (n0 t ht)]) (h0 1)
  -- upper bounds, in the order `F`, `E`, `S`, `R`
  have hup : ∀ (i : Fin 4) (M : ℝ) (g : ℝ → ℝ), ContinuousOn g (Icc a b) → x a i ≤ M →
      (∀ t ∈ Icc a b, field P p θ (x t) i ≤ g t * (M - x t i)) → ∀ t ∈ Icc a b, x t i ≤ M := by
    intro i M g hg h1 h2 t ht
    have := nonneg_of_ge (u := fun s => M - x s i) (u' := fun s => -field P p θ (x s) i)
      (g := fun s => -g s) (fun s hs => (hd i s hs).const_sub M) hg.neg
      (fun s hs => by linarith [h2 s hs]) (sub_nonneg.2 h1) t ht
    linarith
  have u3 : ∀ t ∈ Icc a b, x t 3 ≤ max (x a 3) (1 / P.m₂) := by
    refine hup 3 _ (fun t => P.k₂ * x t 3 * P.m₂) (by fun_prop) (le_max_left _ _) fun t ht => ?_
    have h1 : 1 ≤ P.m₂ * max (x a 3) (1 / P.m₂) := by
      have := mul_le_mul_of_nonneg_left (le_max_right (x a 3) (1 / P.m₂)) hm₂.le
      rwa [mul_one_div_cancel hm₂.ne'] at this
    rw [f3]
    have h2 := mul_nonneg hk₂.le (n3 t ht)
    have h3 := mul_nonneg (mul_nonneg hα.le (add_nonneg (n0 t ht) (n1 t ht))) (n3 t ht)
    nlinarith [mul_nonneg h2 (sub_nonneg.2 h1)]
  have u2 : ∀ t ∈ Icc a b, x t 2 ≤
      max (x a 2) (p * P.r * max (x a 3) (1 / P.m₂) / P.μ) := by
    refine hup 2 _ (fun _ => P.μ) (by fun_prop) (le_max_left _ _) fun t ht => ?_
    have h1 : p * P.r * max (x a 3) (1 / P.m₂) ≤
        P.μ * max (x a 2) (p * P.r * max (x a 3) (1 / P.m₂) / P.μ) := by
      have := mul_le_mul_of_nonneg_left
        (le_max_right (x a 2) (p * P.r * max (x a 3) (1 / P.m₂) / P.μ)) hμ.le
      rwa [mul_div_cancel₀ _ hμ.ne'] at this
    rw [f2]
    nlinarith [mul_le_mul_of_nonneg_left (u3 t ht) (mul_pos hp hr).le]
  have u0 : ∀ t ∈ Icc a b, x t 0 ≤ max (x a 0) (1 / P.m₁) := by
    refine hup 0 _ (fun t => P.k₁ * x t 2 / (P.a₁ + x t 2) * x t 0 * P.m₁)
      ((cg.mul c0).mul continuousOn_const) (le_max_left _ _) fun t ht => ?_
    have h1 : 1 ≤ P.m₁ * max (x a 0) (1 / P.m₁) := by
      have := mul_le_mul_of_nonneg_left (le_max_right (x a 0) (1 / P.m₁)) hm₁.le
      rwa [mul_one_div_cancel hm₁.ne'] at this
    rw [f0]
    have h2 := mul_nonneg (hg0 t ht) (n0 t ht)
    have h3 := mul_nonneg (hh0 _ hA₂ t ht) (n0 t ht)
    have h4 := mul_nonneg (hh0 _ hA₃ t ht) (n0 t ht)
    have h5 := mul_nonneg h2 (mul_nonneg hm₁.le (mul_nonneg hη.le (n1 t ht)))
    nlinarith [mul_nonneg h2 (sub_nonneg.2 h1)]
  have u1 : ∀ t ∈ Icc a b, x t 1 ≤
      max (x a 1) (max (1 / (P.m₁ * P.η)) (P.c / (P.k₃ * P.m₁))) := by
    set M := max (x a 1) (max (1 / (P.m₁ * P.η)) (P.c / (P.k₃ * P.m₁)))
    refine hup 1 M (fun t => P.k₃ * x t 1 * (P.m₁ * P.η) + x t 0 * (P.k₃ * P.m₁))
      (by fun_prop) (le_max_left _ _) fun t ht => ?_
    have h1 : 1 ≤ P.m₁ * P.η * M := by
      have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right (x a 1)
        (max (1 / (P.m₁ * P.η)) (P.c / (P.k₃ * P.m₁))))) (mul_pos hm₁ hη).le
      rwa [mul_one_div_cancel (mul_pos hm₁ hη).ne'] at this
    have h2 : P.c ≤ P.k₃ * P.m₁ * M := by
      have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right (x a 1)
        (max (1 / (P.m₁ * P.η)) (P.c / (P.k₃ * P.m₁))))) (mul_pos hk₃ hm₁).le
      rwa [mul_div_cancel₀ _ (mul_pos hk₃ hm₁).ne'] at this
    rw [f1]
    have h3 := mul_le_mul_of_nonneg_right ((hh1 _ hA₃ t ht).trans h2) (n0 t ht)
    have h4 := mul_nonneg (mul_nonneg hk₃.le (n1 t ht)) (sub_nonneg.2 h1)
    nlinarith
  -- the lower bound of `E`
  have l2 : ∀ t ∈ Icc a b, 0 ≤ x t 2 - x a 2 * Real.exp (-P.μ * (t - a)) := by
    refine nonneg_of_ge (u' := fun t => (p * P.r * x t 3 - P.μ * x t 2) -
        x a 2 * (Real.exp (-P.μ * (t - a)) * -P.μ)) (g := fun _ => -P.μ) (fun t ht => ?_)
      (by fun_prop) (fun t ht => ?_) (by simp)
    · have h1 : HasDerivAt (fun s => -P.μ * (s - a)) (-P.μ) t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul (-P.μ)
      exact (hd 2 t ht).sub ((h1.exp.const_mul _).hasDerivWithinAt)
    · nlinarith [mul_nonneg (mul_pos hp hr).le (n3 t ht)]
  intro t ht
  refine ⟨fun i => ?_, fun i => ?_, sub_nonneg.1 (l2 t ht)⟩
  · fin_cases i
    exacts [n0 t ht, n1 t ht, n2 t ht, n3 t ht]
  · fin_cases i
    exacts [u0 t ht, u1 t ht, u2 t ht, u3 t ht]

/-- For `θ` as in `Solves.bounds`: if `F` vanishes at the start, it vanishes. -/
private lemma Solves.fat_eq_zero (hp : 0 < p) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Ici 0))
    (hθ₀ : ∀ e, 0 ≤ e → 0 ≤ θ e) {x : ℝ → Fin 4 → ℝ} {a b : ℝ} (hx : Solves P p θ x a b)
    (h0 : ∀ i, 0 ≤ x a i) (h3 : x a 3 = 0) : ∀ t ∈ Icc a b, x t 3 = 0 := by
  have hd : ∀ i, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => x s i) (field P p θ (x t) i) (Icc a b) t := fun i t ht =>
    hasDerivWithinAt_pi.1 (hx t ht) i
  have hcx : ∀ i, ContinuousOn (fun s => x s i) (Icc a b) := fun i t ht =>
    (hd i t ht).continuousWithinAt
  have c0 := hcx 0
  have c1 := hcx 1
  have c3 := hcx 3
  intro t ht
  have h := nonneg_of_ge (u := fun s => -x s 3) (u' := fun s => -field P p θ (x s) 3)
    (g := fun t => P.k₂ * (1 - P.m₂ * x t 3) - P.α * (x t 0 + x t 1))
    (fun s hs => (hd 3 s hs).neg) (by fun_prop) (fun s _ => le_of_eq (by
      change _ = -(P.k₂ * x s 3 * (1 - P.m₂ * x s 3) - P.α * (x s 0 + x s 1) * x s 3)
      ring)) (by simp [h3]) t ht
  exact le_antisymm (by linarith) ((hx.bounds hp hθ hθ₀ h0 t ht).1 3)

/-- For `θ` as in `Solves.bounds`: if `E` and `F` vanish at the start, `E` vanishes. -/
private lemma Solves.estrogen_eq_zero (hp : 0 < p) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Ici 0))
    (hθ₀ : ∀ e, 0 ≤ e → 0 ≤ θ e) {x : ℝ → Fin 4 → ℝ} {a b : ℝ} (hx : Solves P p θ x a b)
    (h0 : ∀ i, 0 ≤ x a i) (h2 : x a 2 = 0) (h3 : x a 3 = 0) : ∀ t ∈ Icc a b, x t 2 = 0 := by
  intro t ht
  have h := nonneg_of_ge (u := fun s => -x s 2) (u' := fun s => -field P p θ (x s) 2)
    (g := fun _ => -P.μ) (fun s hs => (hasDerivWithinAt_pi.1 (hx s hs) 2).neg) (by fun_prop)
    (fun s hs => le_of_eq (by
      change _ = -(p * P.r * x s 3 - P.μ * x s 2)
      rw [hx.fat_eq_zero hp hθ hθ₀ h0 h3 s hs]
      ring)) (by simp [h2]) t ht
  exact le_antisymm (by linarith) ((hx.bounds hp hθ hθ₀ h0 t ht).1 2)

/-- For `θ` as in `Solves.bounds` and a start `y` with nonnegative entries and `F > 0`, there is a
`κ > 0` with `E(t) ≥ κ t` on `[0, T]` for every solution on `[0, T]` that starts at `y`. -/
private lemma exists_estrogen_lower (hp : 0 < p) {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Ici 0))
    (hθ₀ : ∀ e, 0 ≤ e → 0 ≤ θ e) {y : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ y i) (h3 : 0 < y 3) {T : ℝ}
    (hT : 0 ≤ T) : ∃ κ, 0 < κ ∧ ∀ x : ℝ → Fin 4 → ℝ, x 0 = y → Solves P p θ x 0 T →
      ∀ t ∈ Icc 0 T, κ * t ≤ x t 2 := by
  have hpr := mul_pos hp P.r_pos
  have hμ := P.μ_pos
  set Λ := P.k₂ * P.m₂ * corner P p y 3 + P.α * (corner P p y 0 + corner P p y 1) with hΛ
  have hμT : 0 < 1 + P.μ * T := by positivity
  set f := y 3 * Real.exp (-|Λ| * T) with hf
  have hf0 : 0 < f := mul_pos h3 (Real.exp_pos _)
  refine ⟨p * P.r * f / (1 + P.μ * T), by positivity, fun x hx0 hx => ?_⟩
  set κ := p * P.r * f / (1 + P.μ * T) with hκ
  have hκe : κ * (1 + P.μ * T) = p * P.r * f := div_mul_cancel₀ _ hμT.ne'
  have hκ0 : 0 < κ := by positivity
  have hb := hx.bounds hp hθ hθ₀ (by rw [hx0]; exact h0)
  rw [hx0] at hb
  have l3 : ∀ t ∈ Icc 0 T, 0 ≤ x t 3 - y 3 * Real.exp (-Λ * t) := by
    refine nonneg_of_ge (u' := fun t => field P p θ (x t) 3 -
        y 3 * (Real.exp (-Λ * t) * -Λ)) (g := fun _ => -Λ) (fun t ht => ?_)
      (by fun_prop) (fun t ht => ?_) (by simp [hx0])
    · have h1 : HasDerivAt (fun s => -Λ * s) (-Λ) t := by
        simpa using (hasDerivAt_id t).const_mul (-Λ)
      exact (hasDerivWithinAt_pi.1 (hx t ht) 3).sub ((h1.exp.const_mul _).hasDerivWithinAt)
    · change _ ≤ P.k₂ * x t 3 * (1 - P.m₂ * x t 3) - P.α * (x t 0 + x t 1) * x t 3 - _
      obtain ⟨n, u, -⟩ := hb t ht
      have e1 := mul_le_mul_of_nonneg_left (u 3) (mul_pos P.k₂_pos P.m₂_pos).le
      have e2 := mul_le_mul_of_nonneg_left (add_le_add (u 0) (u 1)) P.α_pos.le
      have e3 := mul_le_mul_of_nonneg_right (add_le_add e1 e2) (n 3)
      rw [← hΛ] at e3
      nlinarith [mul_nonneg P.k₂_pos.le (n 3)]
  have hf3 : ∀ t ∈ Icc 0 T, f ≤ x t 3 := fun t ht => by
    refine le_trans ?_ (sub_nonneg.1 (l3 t ht))
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h3.le
    have h1 := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg Λ)
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self Λ) ht.1
    linarith
  intro t ht
  refine sub_nonneg.1 (nonneg_of_ge (u := fun t => x t 2 - κ * t)
    (u' := fun t => (p * P.r * x t 3 - P.μ * x t 2) - κ) (g := fun _ => -P.μ) (fun s hs => ?_)
    (by fun_prop) (fun s hs => ?_) (by simp [hx0, h0 2]) t ht)
  · have h1 : HasDerivAt (fun s => κ * s) κ s := by simpa using (hasDerivAt_id s).const_mul κ
    exact (hasDerivWithinAt_pi.1 (hx s hs) 2).sub h1.hasDerivWithinAt
  · have h1 := mul_le_mul_of_nonneg_left (hf3 s hs) hpr.le
    have h2 := mul_le_mul_of_nonneg_left hs.2 (mul_pos hκ0 hμ).le
    nlinarith

/-! ### Uniqueness -/

/-- For `l > 0` and `x, y ∈ [m, M]` with `m > 0`:
`|xˡ - yˡ| ≤ l (m ^ (l - 1) + M ^ (l - 1)) |x - y|`. -/
private lemma abs_rpow_sub_le {l m M x y : ℝ} (hl : 0 < l) (hm : 0 < m) (hx : x ∈ Icc m M)
    (hy : y ∈ Icc m M) :
    |x ^ l - y ^ l| ≤ l * (m ^ (l - 1) + M ^ (l - 1)) * |x - y| := by
  have h := (convex_Icc m M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => s ^ l) (f' := fun s => l * s ^ (l - 1)) (C := l * (m ^ (l - 1) + M ^ (l - 1)))
    (fun s (hs : s ∈ Icc m M) =>
      (Real.hasDerivAt_rpow_const (.inl (hm.trans_le hs.1).ne')).hasDerivWithinAt)
    (fun s hs => ?_) hy hx
  · simpa only [Real.norm_eq_abs] using h
  · have hs0 : 0 < s := hm.trans_le hs.1
    have hM0 : 0 < M := hs0.trans_le hs.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hl.le
    rcases le_total (l - 1) 0 with h1 | h1
    · exact (Real.rpow_le_rpow_of_nonpos hm hs.1 h1).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow hs0.le hs.2 h1).trans (le_add_of_nonneg_left (by positivity))

/-- `rate` is continuously differentiable where its denominators are positive. -/
private lemma contDiffOn_rate : ContDiffOn ℝ 1 (rate P p) {z : Fin 5 → ℝ | 0 < P.a₁ + z 2 ∧
    0 < P.a₂ ^ P.l + z 4 ∧ 0 < P.a₃ ^ P.l + z 4} := by
  set U := {z : Fin 5 → ℝ | 0 < P.a₁ + z 2 ∧ 0 < P.a₂ ^ P.l + z 4 ∧ 0 < P.a₃ ^ P.l + z 4}
  have hg : ContDiffOn ℝ 1 (fun z : Fin 5 → ℝ => P.k₁ * z 2 / (P.a₁ + z 2)) U :=
    ContDiffOn.div (by fun_prop) (by fun_prop) fun z hz => hz.1.ne'
  have h2 : ContDiffOn ℝ 1 (fun z : Fin 5 → ℝ => P.c * P.a₂ ^ P.l / (P.a₂ ^ P.l + z 4)) U :=
    ContDiffOn.div (by fun_prop) (by fun_prop) fun z hz => hz.2.1.ne'
  have h3 : ContDiffOn ℝ 1 (fun z : Fin 5 → ℝ => P.c * P.a₃ ^ P.l / (P.a₃ ^ P.l + z 4)) U :=
    ContDiffOn.div (by fun_prop) (by fun_prop) fun z hz => hz.2.2.ne'
  have hc : ∀ i, ContDiffOn ℝ 1 (fun z : Fin 5 → ℝ => z i) U := fun i => by fun_prop
  refine contDiffOn_pi.2 fun i => ?_
  fin_cases i
  · exact (((hg.mul (hc 0)).mul (by fun_prop : ContDiffOn ℝ 1
      (fun z : Fin 5 → ℝ => 1 - P.m₁ * (z 0 + P.η * z 1)) U)).sub (h2.mul (hc 0))).sub
        (h3.mul (hc 0))
  · exact (by fun_prop : ContDiffOn ℝ 1
      (fun z : Fin 5 → ℝ => P.k₃ * z 1 * (1 - P.m₁ * (z 0 + P.η * z 1))) U).add (h3.mul (hc 0))
  · exact (by fun_prop : ContDiffOn ℝ 1 (fun z : Fin 5 → ℝ => p * P.r * z 3 - P.μ * z 2) U)
  · exact (by fun_prop : ContDiffOn ℝ 1 (fun z : Fin 5 → ℝ =>
      P.k₂ * z 3 * (1 - P.m₂ * z 3) - P.α * (z 0 + z 1) * z 3) U)

/-- Two solutions on `[0, T]` with the same nonnegative start `y` agree at `T`, if
`|E₁ˡ - E₂ˡ| ≤ (A + B t ^ (l - 1)) |E₁ - E₂|` on `(0, T)` for some `A, B ≥ 0`. -/
private lemma eq_of_rpow_bound (hp : 0 < p) {y : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ y i) {T A B : ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B) {x x' : ℝ → Fin 4 → ℝ} (hx0 : x 0 = y) (hx0' : x' 0 = y)
    (hx : Solves P p (fun e => e ^ P.l) x 0 T) (hx' : Solves P p (fun e => e ^ P.l) x' 0 T)
    (hE : ∀ t ∈ Ioo 0 T,
      |x t 2 ^ P.l - x' t 2 ^ P.l| ≤ (A + B * t ^ (P.l - 1)) * |x t 2 - x' t 2|) :
    x T = x' T := by
  have hl := P.l_pos
  have hθ : ContinuousOn (fun e : ℝ => e ^ P.l) (Ici 0) :=
    (Real.continuous_rpow_const hl.le).continuousOn
  have hθ₀ : ∀ e : ℝ, 0 ≤ e → 0 ≤ e ^ P.l := fun e he => Real.rpow_nonneg he _
  have hb := hx.bounds hp hθ hθ₀ (by rw [hx0]; exact h0)
  have hb' := hx'.bounds hp hθ hθ₀ (by rw [hx0']; exact h0)
  rw [hx0] at hb
  rw [hx0'] at hb'
  -- a Lipschitz constant of `rate` on a box
  set M : Fin 5 → ℝ := lift (fun e => e ^ P.l) (corner P p y)
  have hU : Icc 0 M ⊆ {z : Fin 5 → ℝ | 0 < P.a₁ + z 2 ∧ 0 < P.a₂ ^ P.l + z 4 ∧
      0 < P.a₃ ^ P.l + z 4} := fun z hz => by
    have h2 : 0 ≤ z 2 := hz.1 2
    have h4 : 0 ≤ z 4 := hz.1 4
    exact ⟨add_pos_of_pos_of_nonneg P.a₁_pos h2,
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos P.a₂_pos _) h4,
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos P.a₃_pos _) h4⟩
  obtain ⟨K, hK⟩ := ((contDiffOn_rate (P := P) (p := p)).mono hU).exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  have hmem : ∀ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) → (∀ i, w i ≤ corner P p y i) →
      lift (fun e => e ^ P.l) w ∈ Icc 0 M := fun w h1 h2 => by
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    exacts [h1 0, h1 1, h1 2, h1 3, hθ₀ _ (h1 2), h2 0, h2 1, h2 2, h2 3,
      Real.rpow_le_rpow (h1 2) (h2 2) hl.le]
  set u : ℝ → ℝ := fun t => ∑ i, (x t i - x' t i) ^ 2 with hu
  set u' : ℝ → ℝ := fun t => ∑ i, 2 * (x t i - x' t i) *
    (field P p (fun e => e ^ P.l) (x t) i - field P p (fun e => e ^ P.l) (x' t) i) with hu'
  have hud : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (u' t) (Icc 0 T) t := fun t ht => by
    refine HasDerivWithinAt.fun_sum fun i _ => ?_
    have h := ((hasDerivWithinAt_pi.1 (hx t ht) i).sub (hasDerivWithinAt_pi.1 (hx' t ht) i)).pow 2
    refine h.congr_deriv ?_
    simp
  have hu0 : ∀ t, 0 ≤ u t := fun t => Finset.sum_nonneg fun i _ => sq_nonneg _
  -- the differential inequality
  have hle : ∀ t ∈ Ioo 0 T, u' t ≤ 8 * K * (1 + (A + B * t ^ (P.l - 1))) * u t := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    set L := A + B * t ^ (P.l - 1)
    have hL : 0 ≤ L := add_nonneg hA (mul_nonneg hB (Real.rpow_nonneg ht.1.le _))
    set σ := ∑ i, |x t i - x' t i| with hσ
    have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hσi : ∀ i, |x t i - x' t i| ≤ σ := fun i =>
      Finset.single_le_sum (f := fun i => |x t i - x' t i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
    have hdist : dist (lift (fun e => e ^ P.l) (x t)) (lift (fun e => e ^ P.l) (x' t)) ≤
        (1 + L) * σ := by
      have h1 : σ ≤ (1 + L) * σ := by nlinarith
      refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
      rw [Real.dist_eq]
      fin_cases i
      · exact (hσi 0).trans h1
      · exact (hσi 1).trans h1
      · exact (hσi 2).trans h1
      · exact (hσi 3).trans h1
      · refine (hE t ht).trans ?_
        have := mul_le_mul_of_nonneg_left (hσi 2) hL
        linarith
    have hf : ∀ i, |field P p (fun e => e ^ P.l) (x t) i -
        field P p (fun e => e ^ P.l) (x' t) i| ≤ K * ((1 + L) * σ) := fun i => by
      have h1 := hK.dist_le_mul _ (hmem _ (hb t ht').1 (hb t ht').2.1) _
        (hmem _ (hb' t ht').1 (hb' t ht').2.1)
      exact ((dist_le_pi_dist _ _ i).trans h1).trans (mul_le_mul_of_nonneg_left hdist K.2)
    have h2 : u' t ≤ 2 * (K * ((1 + L) * σ)) * σ := by
      rw [hσ, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul_of_nonneg_left (hf i) (abs_nonneg (x t i - x' t i))
      linarith
    have h3 : σ ^ 2 ≤ 4 * u t := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |x t i - x' t i|)
      simpa only [sq_abs, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using this
    have h4 : 0 ≤ (K : ℝ) * (1 + L) := mul_nonneg K.2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  -- an integrating factor
  set Φ : ℝ → ℝ := fun t => 8 * K * ((1 + A) * t + B * (t ^ P.l / P.l)) with hΦ
  have hΦc : Continuous Φ := by
    have := Real.continuous_rpow_const hl.le
    fun_prop
  have hΦd : ∀ t, 0 < t → HasDerivAt Φ (8 * K * (1 + (A + B * t ^ (P.l - 1)))) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => s ^ P.l / P.l) (t ^ (P.l - 1)) t := by
      have := (Real.hasDerivAt_rpow_const (p := P.l) (.inl ht.ne')).div_const P.l
      rwa [mul_div_cancel_left₀ _ hl.ne'] at this
    have h2 := (((hasDerivAt_id t).const_mul (1 + A)).add (h1.const_mul B)).const_mul (8 * (K : ℝ))
    refine h2.congr_deriv ?_
    ring
  have hanti : AntitoneOn (fun t => u t * Real.exp (-Φ t)) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t => u' t * Real.exp (-Φ t) +
        u t * (Real.exp (-Φ t) * -(8 * K * (1 + (A + B * t ^ (P.l - 1))))))
      (fun t ht => (hud t ht).continuousWithinAt.mul
        (hΦc.neg.rexp).continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Icc] at ht ⊢
      exact ((hud t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self).mul
        ((hΦd t ht.1).neg.exp.hasDerivWithinAt)
    · rw [interior_Icc] at ht
      nlinarith [hle t ht, Real.exp_pos (-Φ t)]
  have h1 := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have h2 : u 0 = 0 := by simp [hu, hx0, hx0']
  simp only [h2, zero_mul] at h1
  have h3 : u T = 0 := le_antisymm (nonpos_of_mul_nonpos_left h1 (Real.exp_pos _)) (hu0 T)
  funext i
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x T i - x' T i)).1 h3 i
    (Finset.mem_univ i)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)

/-- Two solutions on `[0, T]` with the same nonnegative start agree at `T`. -/
private lemma eq_of_solves (hp : 0 < p) {y : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ y i) {T : ℝ} (hT : 0 ≤ T)
    {x x' : ℝ → Fin 4 → ℝ} (hx0 : x 0 = y) (hx0' : x' 0 = y)
    (hx : Solves P p (fun e => e ^ P.l) x 0 T) (hx' : Solves P p (fun e => e ^ P.l) x' 0 T) :
    x T = x' T := by
  have hl := P.l_pos
  have hθ : ContinuousOn (fun e : ℝ => e ^ P.l) (Ici 0) :=
    (Real.continuous_rpow_const hl.le).continuousOn
  have hθ₀ : ∀ e : ℝ, 0 ≤ e → 0 ≤ e ^ P.l := fun e he => Real.rpow_nonneg he _
  have h1 : ∀ i, 0 ≤ x 0 i := by rw [hx0]; exact h0
  have h1' : ∀ i, 0 ≤ x' 0 i := by rw [hx0']; exact h0
  have hb := hx.bounds hp hθ hθ₀ h1
  have hb' := hx'.bounds hp hθ hθ₀ h1'
  rw [hx0] at hb
  rw [hx0'] at hb'
  set M := corner P p y 2
  have hM : 0 ≤ M := ((hb 0 ⟨le_rfl, hT⟩).1 2).trans ((hb 0 ⟨le_rfl, hT⟩).2.1 2)
  rcases (h0 2).eq_or_lt with h2 | h2
  · rcases (h0 3).eq_or_lt with h3 | h3
    · -- `E = 0` for both solutions
      refine eq_of_rpow_bound hp h0 hT le_rfl le_rfl hx0 hx0' hx hx' fun t ht => ?_
      have ht' := Ioo_subset_Icc_self ht
      rw [hx.estrogen_eq_zero hp hθ hθ₀ h1 (by rw [hx0, ← h2]) (by rw [hx0, ← h3]) t ht',
        hx'.estrogen_eq_zero hp hθ hθ₀ h1' (by rw [hx0', ← h2]) (by rw [hx0', ← h3]) t ht']
      simp
    · -- `E ≥ κ t` for both solutions
      obtain ⟨κ, hκ, hlow⟩ := exists_estrogen_lower (P := P) hp hθ hθ₀ h0 h3 hT
      refine eq_of_rpow_bound hp h0 hT (A := P.l * M ^ (P.l - 1)) (B := P.l * κ ^ (P.l - 1))
        (by positivity) (by positivity) hx0 hx0' hx hx' fun t ht => ?_
      have ht' := Ioo_subset_Icc_self ht
      refine (abs_rpow_sub_le hl (mul_pos hκ ht.1) ⟨hlow x hx0 hx t ht', (hb t ht').2.1 2⟩
        ⟨hlow x' hx0' hx' t ht', (hb' t ht').2.1 2⟩).trans (le_of_eq ?_)
      rw [Real.mul_rpow hκ.le ht.1.le]
      ring
  · -- `E` is bounded below by a positive number
    set m := y 2 * Real.exp (-P.μ * T)
    have hm : 0 < m := mul_pos h2 (Real.exp_pos _)
    have hml : ∀ t ∈ Icc 0 T, m ≤ y 2 * Real.exp (-P.μ * (t - 0)) := fun t ht =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [P.μ_pos, ht.2])) h2.le
    refine eq_of_rpow_bound hp h0 hT (A := P.l * (m ^ (P.l - 1) + M ^ (P.l - 1))) (B := 0)
      (by positivity) le_rfl hx0 hx0' hx hx' fun t ht => ?_
    have ht' := Ioo_subset_Icc_self ht
    refine (abs_rpow_sub_le hl hm ⟨(hml t ht').trans (hb t ht').2.2, (hb t ht').2.1 2⟩
      ⟨(hml t ht').trans (hb' t ht').2.2, (hb' t ht').2.1 2⟩).trans (le_of_eq ?_)
    ring

/-! ### Existence -/

/-- The curve `x` solves `x' = field θ x` on `[a, ∞)`. -/
private def SolvesIci (P : ResistanceParams) (p : ℝ) (θ : ℝ → ℝ) (x : ℝ → Fin 4 → ℝ) (a : ℝ) :
    Prop :=
  ∀ t, a ≤ t → HasDerivWithinAt x (field P p θ (x t)) (Ici a) t

/-- Let `-a₁ ≤ lo ≤ 0`, let `θ` be `C¹` and nonnegative on `(lo, ∞)` and continuous and nonnegative
on `[0, ∞)`. For a start with nonnegative entries and `E > lo`, where `E > 0` or `lo < 0`, the
equation `x' = field θ x` has a solution on `[a, ∞)`. -/
private lemma exists_solvesIci (hp : 0 < p) {θ : ℝ → ℝ} {lo : ℝ} (hlo : -P.a₁ ≤ lo) (hlo0 : lo ≤ 0)
    (hθ : ContinuousOn θ (Ici 0)) (hθ₀ : ∀ e, 0 ≤ e → 0 ≤ θ e) (hθd : ContDiffOn ℝ 1 θ (Ioi lo))
    (hθ₁ : ∀ e, lo < e → 0 ≤ θ e) (a : ℝ) {y : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ y i)
    (h2 : 0 < y 2 ∨ lo < 0) : ∃ x : ℝ → Fin 4 → ℝ, x a = y ∧ SolvesIci P p θ x a := by
  have hstart : ∀ r, 0 < r → lo < y 2 * r := fun r hr => by
    rcases h2 with h | h
    · exact hlo0.trans_lt (mul_pos h hr)
    · exact h.trans_le (mul_nonneg (h0 2) hr.le)
  set V : Set (Fin 4 → ℝ) := {z | lo < z 2}
  have hV : IsOpen V := isOpen_lt continuous_const (continuous_apply 2)
  have hfd : ContDiffOn ℝ 1 (field P p θ) V := by
    refine (contDiffOn_rate (P := P) (p := p)).comp (t := _) (g := rate P p) (f := lift θ) ?_ ?_
    · refine contDiffOn_pi.2 fun i => ?_
      have hc : ∀ j, ContDiffOn ℝ 1 (fun z : Fin 4 → ℝ => z j) V := fun j => by fun_prop
      fin_cases i
      exacts [hc 0, hc 1, hc 2, hc 3, hθd.comp (hc 2) fun z hz => hz]
    · intro z hz
      have hz' : lo < z 2 := hz
      exact ⟨by change 0 < P.a₁ + z 2; linarith,
        add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos P.a₂_pos _) (hθ₁ _ hz'),
        add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos P.a₃_pos _) (hθ₁ _ hz')⟩
  obtain ⟨I, x, hxa, hIo, haI, hIc, hx, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
      (U := {q : ℝ × (Fin 4 → ℝ) | q.2 ∈ V}) (f := fun q => field P p θ q.2) (t₀ := a) (x₀ := y)
      (hV.preimage continuous_snd) (by
        have := hstart 1 one_pos
        rwa [mul_one] at this)
      (hfd.continuousOn.comp continuous_snd.continuousOn fun q hq => hq) (fun q hq => by
        obtain ⟨K, s, hs, hK⟩ :=
          ((hfd.contDiffAt (hV.mem_nhds hq)).exists_lipschitzOnWith)
        exact ⟨K, Prod.snd ⁻¹' s, continuous_snd.continuousAt hs, fun t z w hz hw =>
          hK.dist_le_mul z hz.1 w hw.1⟩)
  have hsol : ∀ b, b ∈ I → Solves P p θ x a b := fun b hb t ht =>
    ((hx t (hIc a haI b hb ht)).2).hasDerivWithinAt
  -- the solution exists on `[a, ∞)`
  have hall : ∀ b, a ≤ b → b ∈ I := by
    intro b hab
    by_contra hbI
    set K : Set (ℝ × (Fin 4 → ℝ)) :=
      Icc a b ×ˢ Icc (![0, 0, y 2 * Real.exp (-P.μ * (b - a)), 0]) (corner P p y) with hKdef
    obtain ⟨⟨c, hcI, hc⟩, -⟩ := hexit K (isCompact_Icc.prod isCompact_Icc) (by
      rintro ⟨t, z⟩ ⟨-, hz⟩
      exact (hstart _ (Real.exp_pos _)).trans_le (hz.1 2))
    have hmI : max a c ∈ I := by
      rcases max_choice a c with h | h <;> rw [h]
      exacts [haI, hcI]
    have hmb : max a c ≤ b := by
      by_contra h
      exact hbI (hIc a haI _ hmI ⟨hab, (not_le.1 h).le⟩)
    have hb := (hsol _ hmI).bounds hp hθ hθ₀ (by rw [hxa]; exact h0) (max a c)
      ⟨le_max_left _ _, le_rfl⟩
    rw [hxa] at hb
    refine hc _ hmI (le_max_right _ _) ⟨⟨le_max_left _ _, hmb⟩, fun i => ?_, hb.2.1⟩
    fin_cases i
    · exact hb.1 0
    · exact hb.1 1
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (h0 2)) hb.2.2
      nlinarith [P.μ_pos]
    · exact hb.1 3
  exact ⟨x, hxa, fun t ht => (hx t (hall t ht)).2.hasDerivWithinAt⟩

/-- Local existence for a start with `E = 0`: for nonnegative initial values there is a solution on
some `[0, δ]`. -/
private lemma exists_local (hp : 0 < p) {y : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ y i) (h2 : y 2 = 0) :
    ∃ δ > 0, ∃ x : ℝ → Fin 4 → ℝ, x 0 = y ∧ Solves P p (fun e => e ^ P.l) x 0 δ := by
  have hl := P.l_pos
  have ha₁ := P.a₁_pos
  have hA₂ : 0 < P.a₂ ^ P.l := Real.rpow_pos_of_pos P.a₂_pos _
  have hA₃ : 0 < P.a₃ ^ P.l := Real.rpow_pos_of_pos P.a₃_pos _
  -- a continuous extension of the field
  set θ : ℝ → ℝ := fun e => max e 0 ^ P.l with hθdef
  have hθc : Continuous θ :=
    (Real.continuous_rpow_const hl.le).comp (continuous_id.max continuous_const)
  have hθ₀ : ∀ e, 0 ≤ θ e := fun e => Real.rpow_nonneg (le_max_right _ _) _
  set cl : (Fin 4 → ℝ) → Fin 5 → ℝ := fun z =>
    ![z 0, z 1, max (z 2) (-(P.a₁ / 2)), z 3, θ (z 2)] with hcl
  have hclc : Continuous cl := by
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [continuous_apply 0, continuous_apply 1,
      (continuous_apply 2).max continuous_const, continuous_apply 3, hθc.comp (continuous_apply 2)]
  have hfc : Continuous fun q : ℝ × (Fin 4 → ℝ) => rate P p (cl q.2) := by
    have h1 : Continuous fun z => rate P p (cl z) :=
      (contDiffOn_rate (P := P) (p := p)).continuousOn.comp_continuous hclc fun z =>
        ⟨by
          change 0 < P.a₁ + max (z 2) (-(P.a₁ / 2))
          linarith [le_max_right (z 2) (-(P.a₁ / 2))],
          add_pos_of_pos_of_nonneg hA₂ (hθ₀ _), add_pos_of_pos_of_nonneg hA₃ (hθ₀ _)⟩
    exact h1.comp continuous_snd
  obtain ⟨ε, hε, x, hx0, hx⟩ :=
    MathlibExt.Analysis.ODE.CauchyPeanoWanted.cauchy_peano_exists _ hfc 0 y
  have hx2 : ContinuousAt (fun s => x s 2) 0 :=
    (hasDerivAt_pi.1 (hx 0 ⟨by linarith, by linarith⟩) 2).continuousAt
  obtain ⟨δ, hδ, hδx⟩ := Metric.eventually_nhds_iff.1
    (hx2.eventually_const_lt (u := -(P.a₁ / 2)) (by simp only [hx0, h2]; linarith))
  set τ := min (δ / 2) (ε / 2) with hτ
  have hτ0 : 0 < τ := lt_min (half_pos hδ) (half_pos hε)
  have hsol : Solves P p θ x 0 τ := fun t ht => by
    have h1 : t < ε := by linarith [ht.2, min_le_right (δ / 2) (ε / 2)]
    have h3 : -(P.a₁ / 2) < x t 2 := hδx (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2, min_le_left (δ / 2) (ε / 2)])
    have h4 : cl (x t) = lift θ (x t) := by
      simp only [hcl, lift, max_eq_left h3.le]
    have h5 := hx t ⟨by linarith [ht.1], by linarith⟩
    simp only [h4] at h5
    exact h5.hasDerivWithinAt
  have hb := hsol.bounds hp hθc.continuousOn (fun e _ => hθ₀ e) (by rw [hx0]; exact h0)
  refine ⟨τ, hτ0, x, hx0, fun t ht => ?_⟩
  have h1 : lift θ (x t) = lift (fun e => e ^ P.l) (x t) := by
    simp only [lift, hθdef, max_eq_left ((hb t ht).1 2)]
  have h3 := hsol t ht
  rw [field, h1] at h3
  exact h3

/-- For nonnegative initial values there is a solution on `[0, ∞)`. -/
private lemma exists_solution (hp : 0 < p) {y : Fin 4 → ℝ} (h0 : ∀ i, 0 ≤ y i) :
    ∃ x : ℝ → Fin 4 → ℝ, x 0 = y ∧ SolvesIci P p (fun e => e ^ P.l) x 0 := by
  have hl := P.l_pos
  have ha₁ := P.a₁_pos
  have hθ : ContinuousOn (fun e : ℝ => e ^ P.l) (Ici 0) :=
    (Real.continuous_rpow_const hl.le).continuousOn
  have hθ₀ : ∀ e : ℝ, 0 ≤ e → 0 ≤ e ^ P.l := fun e he => Real.rpow_nonneg he _
  have hθd : ContDiffOn ℝ 1 (fun e : ℝ => e ^ P.l) (Ioi 0) := fun e he =>
    (Real.contDiffAt_rpow_const (.inl (ne_of_gt he))).contDiffWithinAt
  rcases (h0 2).eq_or_lt with h2 | h2
  · rcases (h0 3).eq_or_lt with h3 | h3
    · -- `E` and `F` vanish
      obtain ⟨x, hx0, hx⟩ := exists_solvesIci (P := P) hp (θ := fun _ => 0) (lo := -P.a₁) le_rfl
        (neg_nonpos.2 ha₁.le) continuousOn_const (fun _ _ => le_rfl) contDiffOn_const
        (fun _ _ => le_rfl) 0 h0 (.inr (neg_neg_of_pos ha₁))
      refine ⟨x, hx0, fun t ht => ?_⟩
      have h4 : x t 2 = 0 := by
        have hs : Solves P p (fun _ => 0) x 0 t := fun s hs =>
          (hx s hs.1).mono Icc_subset_Ici_self
        exact hs.estrogen_eq_zero hp continuousOn_const (fun _ _ => le_rfl)
          (by rw [hx0]; exact h0) (by rw [hx0, ← h2]) (by rw [hx0, ← h3]) t ⟨ht, le_rfl⟩
      have h5 : lift (fun _ => 0) (x t) = lift (fun e => e ^ P.l) (x t) := by
        simp only [lift, h4, Real.zero_rpow hl.ne']
      have h6 := hx t ht
      rw [field, h5] at h6
      exact h6
    · -- a local solution, continued from a time at which `E > 0`
      obtain ⟨δ, hδ, x, hx0, hx⟩ := exists_local (P := P) hp h0 h2.symm
      have hb := hx.bounds hp hθ hθ₀ (by rw [hx0]; exact h0) δ ⟨hδ.le, le_rfl⟩
      obtain ⟨κ, hκ, hlow⟩ := exists_estrogen_lower (P := P) hp hθ hθ₀ h0 h3 hδ.le
      obtain ⟨z, hzδ, hz⟩ := exists_solvesIci (P := P) hp (θ := fun e => e ^ P.l) (lo := 0)
        (neg_nonpos.2 ha₁.le) le_rfl hθ hθ₀ hθd (fun e he => hθ₀ e he.le) δ hb.1
        (.inl ((mul_pos hκ hδ).trans_le (hlow x hx0 hx δ ⟨hδ.le, le_rfl⟩)))
      set w : ℝ → Fin 4 → ℝ := fun t => if t ≤ δ then x t else z t with hw
      have hw1 : ∀ t ≤ δ, w t = x t := fun t ht => ite_eq_left ht
      have hw2 : ∀ t, δ ≤ t → w t = z t := fun t ht => by
        rcases ht.eq_or_lt with h | h
        · rw [← h, hw1 δ le_rfl, hzδ]
        · exact ite_eq_right (not_le.2 h)
      refine ⟨w, by rw [hw1 0 hδ.le, hx0], fun t ht => ?_⟩
      have hl' : t ≤ δ → HasDerivWithinAt w (field P p (fun e => e ^ P.l) (w t)) (Icc 0 δ) t :=
        fun h => by
          rw [hw1 t h]
          exact (hx t ⟨ht, h⟩).congr (fun s hs => hw1 s hs.2) (hw1 t h)
      have hr' : δ ≤ t → HasDerivWithinAt w (field P p (fun e => e ^ P.l) (w t)) (Ici δ) t :=
        fun h => by
          rw [hw2 t h]
          exact (hz t h).congr (fun s hs => hw2 s hs) (hw2 t h)
      rcases lt_trichotomy t δ with h | h | h
      · refine (hl' h.le).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s hs
          hs' using ⟨hs, le_of_lt hs'⟩
      · have h4 := (hl' h.le).union (hr' h.ge)
        rwa [Icc_union_Ici_eq_Ici hδ.le] at h4
      · refine (hr' h.le).mono_of_mem_nhdsWithin ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with s hs using le_of_lt hs
  · exact exists_solvesIci hp (lo := 0) (neg_nonpos.2 ha₁.le) le_rfl hθ hθ₀ hθd
      (fun e he => hθ₀ e he.le) 0 h0 (.inl h2)

/-- The curve `(S, R, E, F)` of a solution of the model solves the packed equation. -/
private lemma solvesIci_iff {S R E F : ℝ → ℝ} : IsResistanceSolution P p S R E F ↔
    SolvesIci P p (fun e => e ^ P.l) (fun t => ![S t, R t, E t, F t]) 0 := by
  constructor
  · intro h t ht
    refine hasDerivWithinAt_pi.2 fun i => ?_
    fin_cases i
    exacts [h.deriv_sensitive t ht, h.deriv_resistant t ht, h.deriv_estrogen t ht, h.deriv_fat t ht]
  · intro h
    exact ⟨fun t ht => hasDerivWithinAt_pi.1 (h t ht) 0,
      fun t ht => hasDerivWithinAt_pi.1 (h t ht) 1,
      fun t ht => hasDerivWithinAt_pi.1 (h t ht) 2, fun t ht => hasDerivWithinAt_pi.1 (h t ht) 3⟩

end Field

/-- **Resistance-extended tumor–estrogen–fat model: well-posedness** (Akman et al.,
Proposition 2). Let `P` be parameters of the extended model (`k₁, k₂, k₃, a₁, a₂, a₃, m₁, m₂, c,
l, η, r, μ, α`, all positive), let the constant treatment factor satisfy `0 < p ≤ 1`, and let the
initial values `S₀, R₀, E₀, F₀` be non-negative. Then:

* the model has a solution `(S, R, E, F)` (`IsResistanceSolution P p S R E F`) with
  `(S, R, E, F)(0) = (S₀, R₀, E₀, F₀)`, and any two such solutions agree on `[0, ∞)`;
* every such solution satisfies `S(t) ≥ 0`, `R(t) ≥ 0`, `E(t) ≥ 0` and `F(t) ≥ 0` for all
  `t ≥ 0`, and is bounded on `[0, ∞)`: some constant `C` bounds `S(t)`, `R(t)`, `E(t)` and
  `F(t)` for all `t ≥ 0`.

Source: [T. Akman et al., *Modeling of mouse experiments suggests that optimal anti-hormonal
treatment for breast cancer is diet-dependent* (Section 3, Proposition 2)][akman2023diet]. -/
theorem isResistanceSolution_spec (P : ResistanceParams) {p : ℝ} (hp : 0 < p)
    (hp₁ : p ≤ 1) {S₀ R₀ E₀ F₀ : ℝ} (hS₀ : 0 ≤ S₀) (hR₀ : 0 ≤ R₀) (hE₀ : 0 ≤ E₀)
    (hF₀ : 0 ≤ F₀) :
    (∃ S R E F : ℝ → ℝ, IsResistanceSolution P p S R E F ∧
      S 0 = S₀ ∧ R 0 = R₀ ∧ E 0 = E₀ ∧ F 0 = F₀) ∧
    (∀ S R E F S' R' E' F' : ℝ → ℝ,
      IsResistanceSolution P p S R E F → S 0 = S₀ → R 0 = R₀ → E 0 = E₀ → F 0 = F₀ →
      IsResistanceSolution P p S' R' E' F' → S' 0 = S₀ → R' 0 = R₀ → E' 0 = E₀ → F' 0 = F₀ →
      EqOn S S' (Ici 0) ∧ EqOn R R' (Ici 0) ∧ EqOn E E' (Ici 0) ∧ EqOn F F' (Ici 0)) ∧
    ∀ S R E F : ℝ → ℝ,
      IsResistanceSolution P p S R E F → S 0 = S₀ → R 0 = R₀ → E 0 = E₀ → F 0 = F₀ →
      (∀ t, 0 ≤ t → 0 ≤ S t ∧ 0 ≤ R t ∧ 0 ≤ E t ∧ 0 ≤ F t) ∧
      ∃ C, ∀ t, 0 ≤ t → S t ≤ C ∧ R t ≤ C ∧ E t ≤ C ∧ F t ≤ C := by
  have _ := hp₁
  have hθ : ContinuousOn (fun e : ℝ => e ^ P.l) (Ici 0) :=
    (Real.continuous_rpow_const P.l_pos.le).continuousOn
  have hθ₀ : ∀ e : ℝ, 0 ≤ e → 0 ≤ e ^ P.l := fun e he => Real.rpow_nonneg he _
  have h0 : ∀ i, 0 ≤ ![S₀, R₀, E₀, F₀] i := fun i => by
    fin_cases i
    exacts [hS₀, hR₀, hE₀, hF₀]
  have hsol : ∀ S R E F : ℝ → ℝ, IsResistanceSolution P p S R E F → ∀ T,
      Solves P p (fun e => e ^ P.l) (fun t => ![S t, R t, E t, F t]) 0 T := fun S R E F h T t ht =>
    (solvesIci_iff.1 h t ht.1).mono Icc_subset_Ici_self
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx0, hx⟩ := exists_solution (P := P) hp h0
    have h1 : (fun t => ![x t 0, x t 1, x t 2, x t 3]) = x := by
      funext t i
      fin_cases i <;> rfl
    refine ⟨fun t => x t 0, fun t => x t 1, fun t => x t 2, fun t => x t 3,
      solvesIci_iff.2 (by rw [h1]; exact hx), congrFun hx0 0, congrFun hx0 1,
      congrFun hx0 2, congrFun hx0 3⟩
  · intro S R E F S' R' E' F' h hS hR hE hF h' hS' hR' hE' hF'
    have h1 : ∀ T, 0 ≤ T → ![S T, R T, E T, F T] = ![S' T, R' T, E' T, F' T] := fun T hT =>
      eq_of_solves hp h0 hT (by simp only [hS, hR, hE, hF]) (by simp only [hS', hR', hE', hF'])
        (hsol S R E F h T) (hsol S' R' E' F' h' T)
    exact ⟨fun T hT => congrFun (h1 T hT) 0, fun T hT => congrFun (h1 T hT) 1,
      fun T hT => congrFun (h1 T hT) 2, fun T hT => congrFun (h1 T hT) 3⟩
  · intro S R E F h hS hR hE hF
    have hb : ∀ t, 0 ≤ t → (∀ i, 0 ≤ ![S t, R t, E t, F t] i) ∧
        ∀ i, ![S t, R t, E t, F t] i ≤ corner P p ![S₀, R₀, E₀, F₀] i := fun t ht => by
      have h1 := (hsol S R E F h t).bounds hp hθ hθ₀ (by
        simp only [hS, hR, hE, hF]
        exact h0) t ⟨ht, le_rfl⟩
      simp only [hS, hR, hE, hF] at h1
      exact ⟨h1.1, h1.2.1⟩
    refine ⟨fun t ht => ⟨(hb t ht).1 0, (hb t ht).1 1, (hb t ht).1 2, (hb t ht).1 3⟩, ?_⟩
    set M := corner P p ![S₀, R₀, E₀, F₀]
    have hle : ∀ i, M i ≤ ∑ j, |M j| := fun i => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    exact ⟨∑ j, |M j|, fun t ht => ⟨((hb t ht).2 0).trans (hle 0), ((hb t ht).2 1).trans (hle 1),
      ((hb t ht).2 2).trans (hle 2), ((hb t ht).2 3).trans (hle 3)⟩⟩

end WantedExt.Biology.CancerGenomics.TumorEstrogenFatWanted
