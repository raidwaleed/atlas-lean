/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lerner's symmetry theorem

A small economy with an exportable and an importable good, fixed world prices, lump-sum revenue and
trade that is balanced at world prices. An import tariff and an export tax at the same rate `t > 0`
have the same equilibria.

## Main definitions

* `IsBorderTaxEquilibrium`: equilibrium at given world prices, domestic prices and revenue.
* `IsTariffEquilibrium`, `IsExportTaxEquilibrium`: the cases of an import tariff and of an export
  tax.

## Main result

* `lerner_symmetry`: equivalence of the two kinds of equilibrium at the same rate.

## Proof

By balanced trade the domestic prices and the revenue under the export tax are those under the
tariff, divided by `1 + t`. All conditions of an equilibrium other than balanced trade are
unchanged when domestic prices and revenue are multiplied by a positive number (`scale`).

## References

* A. P. Lerner, *The symmetry between import and export taxes*, Economica 3 (1936), 306–313 (not
  read; unverified).
* A. Costinot and I. Werning, *The Lerner symmetry theorem: generalizations and qualifications*,
  NBER Working Paper 23427 (2017), Section 2.2 (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Economics.LernerSymmetryWanted

-- Competitive equilibrium at world prices (px, pm), domestic prices (qx, qm) and lump-sum
-- revenue T: profit-maximizing production in Y, utility-maximizing consumption on the budget
-- set, and balanced trade at world prices.
def IsBorderTaxEquilibrium (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) (px pm qx qm T : ℝ)
    (y c : ℝ × ℝ) : Prop :=
  y ∈ Y ∧ (∀ y' ∈ Y, qx * y'.1 + qm * y'.2 ≤ qx * y.1 + qm * y.2) ∧
    0 ≤ c.1 ∧ 0 ≤ c.2 ∧ qx * c.1 + qm * c.2 ≤ qx * y.1 + qm * y.2 + T ∧
    (∀ c' : ℝ × ℝ, 0 ≤ c'.1 → 0 ≤ c'.2 → qx * c'.1 + qm * c'.2 ≤ qx * y.1 + qm * y.2 + T →
      U c' ≤ U c) ∧
    px * (y.1 - c.1) = pm * (c.2 - y.2)

-- Equilibrium under an ad valorem import tariff at rate t.
def IsTariffEquilibrium (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) (px pm t : ℝ)
    (y c : ℝ × ℝ) : Prop :=
  IsBorderTaxEquilibrium Y U px pm px ((1 + t) * pm) (t * pm * (c.2 - y.2)) y c

-- Equilibrium under an ad valorem export tax at rate t.
def IsExportTaxEquilibrium (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) (px pm t : ℝ)
    (y c : ℝ × ℝ) : Prop :=
  IsBorderTaxEquilibrium Y U px pm (px / (1 + t)) pm (t / (1 + t) * px * (y.1 - c.1)) y c

/-- Equilibria after the multiplication of domestic prices and revenue by a positive number. -/
private theorem scale {Y : Set (ℝ × ℝ)} {U : ℝ × ℝ → ℝ} {px pm qx qm T k : ℝ} (hk : 0 < k)
    {y c : ℝ × ℝ} (h : IsBorderTaxEquilibrium Y U px pm qx qm T y c) :
    IsBorderTaxEquilibrium Y U px pm (k * qx) (k * qm) (k * T) y c := by
  have e : ∀ z : ℝ × ℝ, k * qx * z.1 + k * qm * z.2 = k * (qx * z.1 + qm * z.2) := fun z => by ring
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, fun y' hy' => ?_, h3, h4, ?_, fun c' hc1 hc2 hc => h6 c' hc1 hc2 ?_, h7⟩
  · rw [e, e]
    exact mul_le_mul_of_nonneg_left (h2 y' hy') hk.le
  · rw [e, e, ← mul_add]
    exact mul_le_mul_of_nonneg_left h5 hk.le
  · rw [e, e, ← mul_add] at hc
    exact le_of_mul_le_mul_left hc hk

/-- **Lerner's symmetry theorem.**

Arnaud Costinot and Iván Werning, *The Lerner Symmetry Theorem: Generalizations and
Qualifications*, NBER Working Paper 23427, 2017, https://www.nber.org/papers/w23427 (Section 2.2 (A
General Lerner Symmetry Theorem); not read; unverified) states that an import tariff and an export
tax at the same rate lead to the same real allocation, crediting A. P. Lerner, *The Symmetry
between Import and Export Taxes*, Economica 3(11), 1936, https://doi.org/10.2307/2549223
(not read; unverified). The statement to prove here:

An economy produces and consumes an exportable good $x$ and an importable good $m$. Let
$Y \subseteq \mathbb{R}^2$ be its set of production plans, $U : \mathbb{R}^2 \to \mathbb{R}$
the utility of a representative consumer, $p^*_x, p^*_m$ given world prices and $t > 0$ a tax
rate. At domestic prices $(q_x, q_m)$ and lump-sum revenue $T$, a production plan
$y = (y_x, y_m)$ and a consumption bundle $c = (c_x, c_m)$ form a border-tax equilibrium when
$y \in Y$ maximizes $q_x y'_x + q_m y'_m$ over $y' \in Y$; $c \ge 0$ satisfies
$q_x c_x + q_m c_m \le q_x y_x + q_m y_m + T$ and maximizes $U$ over all bundles $c' \ge 0$
satisfying the same budget inequality; and trade is balanced at world prices,
$p^*_x (y_x - c_x) = p^*_m (c_m - y_m)$. They form an equilibrium under the import tariff at
rate $t$ when this holds with $(q_x, q_m) = (p^*_x, (1 + t) p^*_m)$ and
$T = t p^*_m (c_m - y_m)$, and an equilibrium under the export tax at rate $t$ when it holds
with $(q_x, q_m) = (p^*_x / (1 + t), p^*_m)$ and $T = \frac{t}{1 + t} p^*_x (y_x - c_x)$.
The export-tax domestic prices are thus the tariff domestic prices scaled by $1 / (1 + t)$.

Then $(y, c)$ is an equilibrium under the import tariff at rate $t$ if and only if it is an
equilibrium under the export tax at rate $t$.

Sources: Arnaud Costinot and Iván Werning, *The Lerner Symmetry Theorem: Generalizations and
Qualifications*, NBER Working Paper 23427, 2017, https://www.nber.org/papers/w23427, Section 2.2 (A
General Lerner Symmetry Theorem) (not read; unverified), crediting A. P. Lerner, *The Symmetry
between Import and Export Taxes*, Economica 3(11), 1936, https://doi.org/10.2307/2549223 (not read;
unverified). -/
theorem lerner_symmetry (Y : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ)
    (px pm t : ℝ) (ht : 0 < t) (y c : ℝ × ℝ) :
    IsTariffEquilibrium Y U px pm t y c ↔ IsExportTaxEquilibrium Y U px pm t y c := by
  have h1 : 0 < 1 + t := by positivity
  have h2 : px / (1 + t) = (1 + t)⁻¹ * px := by rw [div_eq_inv_mul]
  have h3 : pm = (1 + t)⁻¹ * ((1 + t) * pm) := by rw [inv_mul_cancel_left₀ h1.ne']
  constructor
  · intro h
    have h4 : px * (y.1 - c.1) = pm * (c.2 - y.2) := h.2.2.2.2.2.2
    have h5 : t / (1 + t) * px * (y.1 - c.1) = (1 + t)⁻¹ * (t * pm * (c.2 - y.2)) := by
      rw [mul_assoc, h4]
      ring
    unfold IsExportTaxEquilibrium
    rw [h5, h2]
    have h6 := scale (inv_pos.2 h1) h
    rwa [← h3] at h6
  · intro h
    have h4 : px * (y.1 - c.1) = pm * (c.2 - y.2) := h.2.2.2.2.2.2
    have h5 : t * pm * (c.2 - y.2) = (1 + t) * (t / (1 + t) * px * (y.1 - c.1)) := by
      rw [mul_assoc t pm, ← h4]
      field_simp
    have h6 := scale h1 h
    rw [mul_div_cancel₀ _ h1.ne', ← h5] at h6
    exact h6

end WantedExt.Economics.LernerSymmetryWanted
