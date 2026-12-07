/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.KamanoLandenPolyBernoulli
public import MathlibExt.NumberTheory.KamanoLandenPolyBernoulliGeneralizedMultiplePolylogSumFormula
public import MathlibExt.NumberTheory.KamanoLandenPolyBernoulliCSumFormula

/-!
# Kamano's Landen connection formula and multi-poly-Bernoulli-star duality

Proves both remaining theorems from Ken Kamano's INTEGERS 24 (2024), Article A77:
* `multiplePolylog_landen_connection` (Theorem 1 / Okuda–Ueno, Prop. 9): the classical Landen
  connection formula for multiple polylogarithms in `ℝ⟦X⟧`.
* `multiPolyBernoulliStar_duality` (Theorem 4 / Imatomi, Theorem 3.2): Hoffman duality for
  multi-poly-Bernoulli-star numbers.

Both are deduced from `generalizedMultiplePolylog_landen_connection_classical` in
`MathlibExt.NumberTheory.KamanoLandenPolyBernoulli`.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

/-- **Coefficient recursion for multiple polylogarithms.** For a finite list $\ell$ of natural
numbers and $m \in \mathbb{N}$, the real number $c_\ell(m)$ is defined by recursion on $\ell$:
for the empty list, $c_{()}(m)$ is $1$ if $m = 0$ and $0$ otherwise; for the list $(a, \ell')$
with first entry $a$ followed by the list $\ell'$,
$c_{(a, \ell')}(m) = \big(\sum_{m' < m} c_{\ell'}(m')\big) / m^a$.

The multiple polylogarithm $\mathrm{Li}_{(k_1, \dots, k_r)}(z)$ is defined as the power series
whose coefficient of $z^m$ is $c_{(k_r, \dots, k_1)}(m)$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 1,
definition of `Li_k(z)`. -/
public noncomputable def multiplePolylogCoeffRev : List ℕ → ℕ → ℝ
  | [], m => if m = 0 then 1 else 0
  | a :: rs, m => (∑ m' ∈ Finset.range m, multiplePolylogCoeffRev rs m') / (m : ℝ) ^ a

/-- **Multiple polylogarithm.** For a finite sequence $k = (k_1, \dots, k_r)$ of natural numbers
with $r \ge 1$, the multiple polylogarithm is the formal power series
$$\mathrm{Li}_k(z) = \sum_{0 < m_1 < \cdots < m_r} \frac{z^{m_r}}{m_1^{k_1} \cdots m_r^{k_r}}$$
in $\mathbb{R}[[z]]$; for the empty sequence it is the constant series $1$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 1. -/
public noncomputable def multiplePolylog (k : List ℕ) : ℝ⟦X⟧ :=
  mk (multiplePolylogCoeffRev k.reverse)

/-- **Depth-one multiple polylogarithm.** For every natural number $a$ and every integer
$m \ge 1$, the coefficient of $z^m$ in the multiple polylogarithm $\mathrm{Li}_{(a)}(z)$ is
$1/m^a$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 1. -/
public theorem coeff_multiplePolylog_singleton (a : ℕ) {m : ℕ} (hm : 0 < m) :
    coeff m (multiplePolylog [a]) = 1 / (m : ℝ) ^ a := by
  simp [multiplePolylog, multiplePolylogCoeffRev, Finset.sum_ite_eq', hm]

/-- **Coefficient recursion for the non-strict multiple polylogarithm.** For a finite list $\ell$
of natural numbers and $m \in \mathbb{N}$, the real number $c_\ell(m)$ is defined by recursion on
$\ell$: for the empty list, $c_\ell(m) = 1$ if $m = 0$ and $c_\ell(m) = 0$ otherwise; for a list
$\ell = (a, \ell')$ with first entry $a$ followed by the list $\ell'$,
$$c_{(a, \ell')}(m) = \frac{1}{m^a} \sum_{m' = 0}^{m} c_{\ell'}(m'),$$
where $0^0 = 1$ and $1/0 = 0$.

Applied to the reversed list $(k_r, \dots, k_1)$ of positive integers $k_1, \dots, k_r$ with
$r \ge 1$, it gives the coefficient of $z^m$ in
$\sum_{0 < m_1 \le \cdots \le m_r} z^{m_r} / (m_1^{k_1} \cdots m_r^{k_r})$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 1,
definition of `Li⋆_k(z)`. -/
public noncomputable def multiplePolylogStarCoeffRev : List ℕ → ℕ → ℝ
  | [], m => if m = 0 then 1 else 0
  | a :: rs, m =>
      (∑ m' ∈ Finset.range (m + 1), multiplePolylogStarCoeffRev rs m') / (m : ℝ) ^ a

/-- **Non-strict multiple polylogarithm.** For an index $k = (k_1, \dots, k_r)$ of positive
integers with $r \ge 1$, the non-strict multiple polylogarithm is the formal power series
$$\mathrm{Li}^\star_k(z) = \sum_{0<m_1\le\cdots\le m_r} \frac{z^{m_r}}{m_1^{k_1} \cdots m_r^{k_r}}$$
in $\mathbb{R}[[z]]$.

The definition accepts every finite list $k$ of natural numbers: for $r \ge 1$ the coefficient
of $z^m$ is the sum of $1/(m_1^{k_1} \cdots m_r^{k_r})$ over $0 \le m_1 \le \cdots \le m_r = m$,
where $0^0 = 1$ and $1/0 = 0$ (so for an index the terms with some $m_i = 0$ vanish), and the
empty list gives the constant series $1$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 1. -/
public noncomputable def multiplePolylogStar (k : List ℕ) : ℝ⟦X⟧ :=
  mk (multiplePolylogStarCoeffRev k.reverse)

/-- **Depth-one non-strict multiple polylogarithm.** For all natural numbers $a$ and $m$, the
coefficient of $z^m$ in the non-strict multiple polylogarithm $\mathrm{Li}^{\star}_{(a)}(z)$ is
$1/m^a$, with the conventions $0^0 = 1$ and $1/0 = 0$. In particular
$\mathrm{Li}^{\star}_{(a)}(z) = \sum_{m \ge 1} z^m / m^a$ for $a \ge 1$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 1. -/
public theorem coeff_multiplePolylogStar_singleton (a m : ℕ) :
    coeff m (multiplePolylogStar [a]) = 1 / (m : ℝ) ^ a := by
  simp [multiplePolylogStar, multiplePolylogStarCoeffRev, Finset.sum_ite_eq']

/-- **Hoffman dual on reversed lists.** The auxiliary map $R$ on finite lists
$l = (l_1, \dots, l_m)$ of natural numbers is defined recursively by: $R(()) = ()$; $R(l) = ()$
if $l_1 = 0$; $R((1)) = (1)$; if $l_1 = 1$ and $m \ge 2$, then $R(l)$ is $R((l_2, \dots, l_m))$
with its first entry increased by $1$ (unchanged if that list is empty); and if $l_1 \ge 2$, then
$R(l) = (1, r_1, \dots, r_p)$ where $(r_1, \dots, r_p) = R((l_1 - 1, l_2, \dots, l_m))$.

Reading an index from its last entry, these are the rules $(1)^\vee = (1)$,
$(k\rightarrow)^\vee = (k^\vee)\uparrow$ and $(k\uparrow)^\vee = (k^\vee)\rightarrow$ of Hoffman's
dual index, where $k\uparrow$ increases the last entry of $k$ by $1$ and $k\rightarrow$ appends an
entry $1$: the Hoffman dual of an index $k$ is the reverse of $R$ applied to the reverse of $k$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 2,
definition of Hoffman's dual index. -/
public def hoffmanDualRev : List ℕ → List ℕ
  | [] => []
  | 0 :: _ => []
  | [1] => [1]
  | 1 :: r :: rs => (hoffmanDualRev (r :: rs)).modifyHead (· + 1)
  | (n + 2) :: rs => 1 :: hoffmanDualRev ((n + 1) :: rs)
termination_by l => l.sum

/-- **Hoffman dual index.** For an index $k = (k_1, \dots, k_r)$ of positive integers write
$k\uparrow = (k_1, \dots, k_r + 1)$ and $k\rightarrow = (k_1, \dots, k_r, 1)$. The Hoffman dual
index $k^\vee$ is defined recursively by $(1)^\vee = (1)$, $(k\uparrow)^\vee = (k^\vee)\rightarrow$
and $(k\rightarrow)^\vee = (k^\vee)\uparrow$. On other finite lists of natural numbers, the empty
list is sent to the empty list and a list with an entry $0$ is sent to an unspecified junk value.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 2. -/
public def hoffmanDual (k : List ℕ) : List ℕ :=
  (hoffmanDualRev k.reverse).reverse

/-- **Small values of the Hoffman dual.** The Hoffman dual index satisfies $(1)^\vee = (1)$,
$(3)^\vee = (1, 1, 1)$ and $(1, 2)^\vee = (2, 1)$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Section 2. -/
public theorem hoffmanDual_small_values :
    hoffmanDual [1] = [1] ∧ hoffmanDual [3] = [1, 1, 1] ∧ hoffmanDual [1, 2] = [2, 1] := by
  simp [hoffmanDual, hoffmanDualRev]

/-! ### Private helpers for the classical Landen data -/

private abbrev classicalData' : LandenData :=
  ⟨2, 1, 0, ![1, 1], ![0, -1], ![0, 1], ![1, 0]⟩

private noncomputable def poleSeries : ℝ⟦X⟧ :=
  mk fun n => if n = 0 then 0 else (1 : ℝ)

private lemma landenFormSeries_g0 :
    landenFormSeries 1 (-1) 1 0 = poleSeries := by
  ext n
  cases n <;> simp [landenFormSeries, linearFractionalPoleSeries, poleSeries]

private lemma classicalData'_formSeries (w₁ w₂ : ℝ) :
    classicalData'.formSeries ![w₁, w₂] = C w₁ + C w₂ * poleSeries := by
  simp only [LandenData.formSeries, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : landenFormSeries 1 0 0 1 = 1 := landenFormSeries_identity
  have h2 : landenFormSeries 1 (-1) 1 0 = poleSeries := landenFormSeries_g0
  change C w₁ * landenFormSeries 1 0 0 1 + C w₂ * landenFormSeries 1 (-1) 1 0 = _
  rw [h1, h2, mul_one]

private lemma coeff_poleSeries_mul (f : ℝ⟦X⟧) (m : ℕ) :
    coeff m (poleSeries * f) = ∑ j ∈ Finset.range m, coeff j f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  cases m with
  | zero => simp [poleSeries]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, poleSeries, coeff_mk, ↓reduceIte, zero_mul, add_zero,
      Nat.succ_ne_zero, one_mul]
    refine Finset.sum_bij (fun i _ => m - i)
      (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h => by
        have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
      (fun j hj => ⟨m - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun i _ => by simp only [Nat.succ_sub_succ_eq_sub])

private lemma coeff_one_add_poleSeries_mul (f : ℝ⟦X⟧) (m : ℕ) :
    coeff m ((1 + poleSeries) * f) = ∑ j ∈ Finset.range (m + 1), coeff j f := by
  rw [add_mul, one_mul, map_add, coeff_poleSeries_mul, Finset.sum_range_succ, add_comm]

private lemma integralDivX_add (f g : ℝ⟦X⟧) :
    integralDivX (f + g) = integralDivX f + integralDivX g := by
  ext n; simp [integralDivX, add_div]

private lemma integralDivX_neg' (f : ℝ⟦X⟧) :
    integralDivX (-f) = -integralDivX f := by
  ext n; simp [integralDivX, neg_div]

private lemma integralDivX_smul (c : ℝ) (f : ℝ⟦X⟧) :
    integralDivX (c • f) = c • integralDivX f := by
  ext n; simp [integralDivX, mul_div_assoc]

/-! ### Part 1: Landen connection formula for `multiplePolylog` -/

private lemma integralDivX_multiplePolylogCoeffRev_up (a : ℕ) (rs : List ℕ) :
    integralDivX (mk (multiplePolylogCoeffRev ((a + 1) :: rs))) =
      mk (multiplePolylogCoeffRev ((a + 2) :: rs)) := by
  ext m
  simp only [integralDivX, coeff_mk, multiplePolylogCoeffRev]
  rw [div_div, ← pow_succ]

private lemma integralDivX_poleSeries_mul_multiplePolylogCoeffRev (r : ℕ) (rs : List ℕ) :
    integralDivX (poleSeries * mk (multiplePolylogCoeffRev (r :: rs))) =
      mk (multiplePolylogCoeffRev (1 :: r :: rs)) := by
  ext m
  simp only [integralDivX, coeff_mk, coeff_poleSeries_mul, multiplePolylogCoeffRev, pow_one]

private lemma polylogRev_eq_multiplePolylog (l : List ℕ) (hl : l ≠ []) (hpos : ∀ x ∈ l, 0 < x) :
    classicalData'.polylogRev ![1, 0] ![0, 1] l = mk (multiplePolylogCoeffRev l) := by
  induction l using LandenData.polylogRev.induct with
  | case1 => exact (hl rfl).elim
  | case2 tail =>
    exfalso; exact (Nat.lt_irrefl 0) (hpos 0 (List.mem_cons_self))
  | case3 =>
    rw [LandenData.polylogRev.eq_3]
    change integralDivX (landenFormSeries 1 (-1) 1 0) = mk (multiplePolylogCoeffRev [1])
    rw [landenFormSeries_g0]
    ext m
    cases m with
    | zero => simp [integralDivX, poleSeries, multiplePolylogCoeffRev]
    | succ m =>
      simp [integralDivX, poleSeries, multiplePolylogCoeffRev, Finset.sum_ite_eq']
  | case4 r rs ih =>
    have hr_pos : 0 < r := hpos r (List.mem_cons_of_mem _ List.mem_cons_self)
    have hpos' : ∀ x ∈ r :: rs, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    rw [LandenData.polylogRev.eq_4, ih (List.cons_ne_nil _ _) hpos', classicalData'_formSeries]
    simp only [map_zero, map_one, zero_add, one_mul]
    exact integralDivX_poleSeries_mul_multiplePolylogCoeffRev r rs
  | case5 a rs ih =>
    have hpos' : ∀ x ∈ (a + 1) :: rs, 0 < x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · omega
      · exact hpos x (List.mem_cons_of_mem _ htail)
    rw [LandenData.polylogRev.eq_5, ih (List.cons_ne_nil _ _) hpos', classicalData'_formSeries]
    simp only [map_one, map_zero, zero_mul, add_zero, one_mul]
    exact integralDivX_multiplePolylogCoeffRev_up a rs

/-- Recursive list of reversed block-lists of all compositions refining a given reversed
block-list of positive integers. -/
private def refinementsRev : List ℕ → List (List ℕ)
  | [] => [[]]
  | 0 :: _ => []
  | [1] => [[1]]
  | 1 :: r :: rs => (refinementsRev (r :: rs)).map (1 :: ·)
  | (a + 2) :: rs =>
      (refinementsRev ((a + 1) :: rs)).map (List.modifyHead (· + 1)) ++
      (refinementsRev ((a + 1) :: rs)).map (1 :: ·)
termination_by l => l.sum

private lemma refinementsRev_ne_nil_and_pos (l : List ℕ) (hl : l ≠ []) (hpos : ∀ x ∈ l, 0 < x) :
    ∀ l' ∈ refinementsRev l, l' ≠ [] ∧ ∀ x ∈ l', 0 < x := by
  induction l using refinementsRev.induct with
  | case1 => exact (hl rfl).elim
  | case2 tail => exact absurd (hpos 0 List.mem_cons_self) (Nat.lt_irrefl 0)
  | case3 =>
    intro l' hl'
    simp only [refinementsRev, List.mem_singleton] at hl'
    subst hl'
    exact ⟨List.cons_ne_nil _ _, fun x hx => by simp at hx; omega⟩
  | case4 r rs ih =>
    intro l' hl'
    simp only [refinementsRev, List.mem_map] at hl'
    obtain ⟨m, hm, rfl⟩ := hl'
    have hp' : ∀ x ∈ r :: rs, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ⟨_, hmp⟩ := ih (List.cons_ne_nil _ _) hp' m hm
    refine ⟨List.cons_ne_nil _ _, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | htail
    · omega
    · exact hmp x htail
  | case5 a rs ih =>
    intro l' hl'
    have hp' : ∀ x ∈ (a + 1) :: rs, 0 < x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · omega
      · exact hpos x (List.mem_cons_of_mem _ htail)
    simp only [refinementsRev, List.mem_append, List.mem_map] at hl'
    rcases hl' with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · obtain ⟨hm_ne, hmp⟩ := ih (List.cons_ne_nil _ _) hp' m hm
      cases m with
      | nil => exact (hm_ne rfl).elim
      | cons h t =>
        simp only [List.modifyHead_cons]
        refine ⟨List.cons_ne_nil _ _, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | htail
        · omega
        · exact hmp x (List.mem_cons_of_mem _ htail)
    · obtain ⟨_, hmp⟩ := ih (List.cons_ne_nil _ _) hp' m hm
      refine ⟨List.cons_ne_nil _ _, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | htail
      · omega
      · exact hmp x htail

private lemma polylogRev_landen_eq_sum_refinements (l : List ℕ) (hl : l ≠ [])
    (hpos : ∀ x ∈ l, 0 < x) :
    (-1 : ℝ) ^ (l.length - 1) • classicalData'.polylogRev ![1, 1] ![0, -1] l =
      ((refinementsRev l).map fun l' => mk (multiplePolylogCoeffRev l')).sum := by
  induction l using LandenData.polylogRev.induct with
  | case1 => exact (hl rfl).elim
  | case2 tail => exfalso; exact (Nat.lt_irrefl 0) (hpos 0 List.mem_cons_self)
  | case3 =>
    rw [LandenData.polylogRev.eq_3]
    simp only [List.length_singleton, Nat.sub_self, pow_zero, one_smul, refinementsRev,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [landenFormSeries_g0]
    ext m
    cases m with
    | zero => simp [integralDivX, poleSeries, multiplePolylogCoeffRev]
    | succ m => simp [integralDivX, poleSeries, multiplePolylogCoeffRev, Finset.sum_ite_eq']
  | case4 r rs ih =>
    have hpos' : ∀ x ∈ r :: rs, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have hih := ih (List.cons_ne_nil _ _) hpos'
    rw [LandenData.polylogRev.eq_4, classicalData'_formSeries]
    simp only [map_zero, map_neg, map_one, zero_add, neg_mul, one_mul, integralDivX_neg']
    have hlen : (1 :: r :: rs).length - 1 = (r :: rs).length - 1 + 1 := by simp
    rw [hlen, pow_succ, mul_neg_one, neg_smul, smul_neg, neg_neg, ← integralDivX_smul,
      ← mul_smul_comm, hih]
    have hmul_sum : ∀ (L : List (List ℕ)),
        (∀ l' ∈ L, l' ≠ [] ∧ ∀ x ∈ l', 0 < x) →
        integralDivX (poleSeries * (L.map fun l' => mk (multiplePolylogCoeffRev l')).sum) =
        ((L.map (1 :: ·)).map fun l' => mk (multiplePolylogCoeffRev l')).sum := by
      intro L hL
      induction L with
      | nil => ext n; simp [integralDivX]
      | cons hd tl ihL =>
        obtain ⟨hd_ne, _⟩ := hL hd List.mem_cons_self
        cases hd with
        | nil => exact (hd_ne rfl).elim
        | cons h t =>
          simp only [List.map_cons, List.sum_cons, mul_add, integralDivX_add]
          rw [integralDivX_poleSeries_mul_multiplePolylogCoeffRev h t,
            ihL fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')]
    simpa [refinementsRev] using hmul_sum (refinementsRev (r :: rs))
      (refinementsRev_ne_nil_and_pos (r :: rs) (List.cons_ne_nil _ _) hpos')
  | case5 a rs ih =>
    have hpos' : ∀ x ∈ (a + 1) :: rs, 0 < x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · omega
      · exact hpos x (List.mem_cons_of_mem _ htail)
    have hih := ih (List.cons_ne_nil _ _) hpos'
    have hlen : ((a + 2) :: rs).length - 1 = ((a + 1) :: rs).length - 1 := by simp
    rw [LandenData.polylogRev.eq_5, classicalData'_formSeries, hlen, ← integralDivX_smul]
    simp only [map_one, one_mul, add_mul]
    rw [smul_add, integralDivX_add, ← mul_smul_comm, hih]
    have hup_sum : ∀ (L : List (List ℕ)),
        (∀ l' ∈ L, l' ≠ [] ∧ ∀ x ∈ l', 0 < x) →
        integralDivX (L.map fun l' => mk (multiplePolylogCoeffRev l')).sum =
        ((L.map (List.modifyHead (· + 1))).map fun l' => mk (multiplePolylogCoeffRev l')).sum := by
      intro L hL
      induction L with
      | nil => ext n; simp [integralDivX]
      | cons hd tl ihL =>
        obtain ⟨hd_ne, hdp⟩ := hL hd List.mem_cons_self
        cases hd with
        | nil => exact (hd_ne rfl).elim
        | cons h t =>
          have hh : 0 < h := hdp h List.mem_cons_self
          obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
          simp only [List.map_cons, List.sum_cons, integralDivX_add, List.modifyHead_cons]
          rw [integralDivX_multiplePolylogCoeffRev_up h' t,
            ihL fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')]
    have hright_sum : ∀ (L : List (List ℕ)),
        (∀ l' ∈ L, l' ≠ [] ∧ ∀ x ∈ l', 0 < x) →
        integralDivX (poleSeries * (L.map fun l' => mk (multiplePolylogCoeffRev l')).sum) =
        ((L.map (1 :: ·)).map fun l' => mk (multiplePolylogCoeffRev l')).sum := by
      intro L hL
      induction L with
      | nil => ext n; simp [integralDivX]
      | cons hd tl ihL =>
        obtain ⟨hd_ne, _⟩ := hL hd List.mem_cons_self
        cases hd with
        | nil => exact (hd_ne rfl).elim
        | cons h t =>
          simp only [List.map_cons, List.sum_cons, mul_add, integralDivX_add]
          rw [integralDivX_poleSeries_mul_multiplePolylogCoeffRev h t,
            ihL fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')]
    have hvalid := refinementsRev_ne_nil_and_pos ((a + 1) :: rs) (List.cons_ne_nil _ _) hpos'
    rw [hup_sum _ hvalid, hright_sum _ hvalid]
    simp [refinementsRev, List.map_append, List.sum_append]

/-- Every list in `refinementsRev l` is distinct (no duplicates) and has the same sum as `l`. -/
private lemma refinementsRev_nodup (l : List ℕ) (hl : l ≠ []) (hpos : ∀ x ∈ l, 0 < x) :
    (refinementsRev l).Nodup := by
  induction l using refinementsRev.induct with
  | case1 => exact (hl rfl).elim
  | case2 tail => exact absurd (hpos 0 List.mem_cons_self) (Nat.lt_irrefl 0)
  | case3 => simp [refinementsRev]
  | case4 r rs ih =>
    have hpos' : ∀ x ∈ r :: rs, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    simp only [refinementsRev]
    exact (ih (List.cons_ne_nil _ _) hpos').map fun _ _ h => (List.cons.inj h).2
  | case5 a rs ih =>
    have hpos' : ∀ x ∈ (a + 1) :: rs, 0 < x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · omega
      · exact hpos x (List.mem_cons_of_mem _ htail)
    have hnd := ih (List.cons_ne_nil _ _) hpos'
    have hmem_pos := refinementsRev_ne_nil_and_pos ((a + 1) :: rs) (List.cons_ne_nil _ _) hpos'
    simp only [refinementsRev, List.nodup_append]
    refine ⟨?_, hnd.map fun _ _ h => (List.cons.inj h).2, ?_⟩
    · refine hnd.map_on fun x hx y hy hxy => ?_
      obtain ⟨hx_ne, _⟩ := hmem_pos x hx
      obtain ⟨hy_ne, _⟩ := hmem_pos y hy
      cases x with
      | nil => exact (hx_ne rfl).elim
      | cons xh xt =>
        cases y with
        | nil => exact (hy_ne rfl).elim
        | cons yh yt =>
          simp only [List.modifyHead_cons, List.cons.injEq] at hxy
          exact congrArg₂ List.cons (by omega) hxy.2
    · intro u hu v hv
      simp only [List.mem_map] at hu hv
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, _, rfl⟩ := hv
      obtain ⟨hx_ne, hxp⟩ := hmem_pos x hx
      cases x with
      | nil => exact (hx_ne rfl).elim
      | cons xh xt =>
        have : 0 < xh := hxp xh List.mem_cons_self
        simp only [List.modifyHead_cons, ne_eq, List.cons.injEq, not_and]
        intro h; omega

/-- Characterize membership in `refinementsRev l` via partial sums (boundaries):
`l' ∈ refinementsRev l` iff `l'` is a nonempty list of positive integers with `l'.sum = l.sum`
whose reversed composition has boundaries containing those of `l`. -/
private def partialSumsRev : List ℕ → Finset ℕ
  | [] => {0}
  | a :: rs => insert (a + rs.sum) (partialSumsRev rs)

private lemma mem_partialSumsRev_iff_mem_boundaries {n : ℕ} (k : Composition n) (i : Fin (n + 1)) :
    i ∈ k.boundaries ↔ (i : ℕ) ∈ partialSumsRev k.blocks.reverse := by
  have h1 : ∀ (L : List ℕ),
      (∀ m : ℕ, m ∈ partialSumsRev L ↔ ∃ j ≤ L.length, (L.reverse.take j).sum = m) := by
    intro L
    induction L with
    | nil =>
      intro m; simp [partialSumsRev, eq_comm]
    | cons a rs ih =>
      intro m
      simp only [partialSumsRev, Finset.mem_insert, List.length_cons, List.reverse_cons]
      constructor
      · rintro (rfl | hm)
        · refine ⟨rs.length + 1, le_rfl, ?_⟩
          rw [show rs.length + 1 = (rs.reverse ++ [a]).length by simp, List.take_length,
            List.sum_append, List.sum_reverse, List.sum_singleton, add_comm]
        · obtain ⟨j, hj, hsum⟩ := (ih m).mp hm
          refine ⟨j, by omega, ?_⟩
          rw [List.take_append_of_le_length (by simpa using hj), hsum]
      · rintro ⟨j, hj, hsum⟩
        by_cases hj_eq : j = rs.length + 1
        · left
          subst hj_eq
          rw [show rs.length + 1 = (rs.reverse ++ [a]).length by simp, List.take_length,
            List.sum_append, List.sum_reverse, List.sum_singleton] at hsum
          omega
        · right
          have hj_le : j ≤ rs.length := by omega
          rw [List.take_append_of_le_length (by simpa using hj_le)] at hsum
          exact (ih m).mpr ⟨j, hj_le, hsum⟩
  rw [h1 k.blocks.reverse, List.reverse_reverse, List.length_reverse]
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, Composition.boundary, OrderEmbedding.coe_ofStrictMono,
    Fin.ext_iff, Composition.sizeUpTo, Composition.length]
  constructor
  · rintro ⟨j, hsum⟩
    exact ⟨j.1, Nat.lt_succ_iff.mp j.2, hsum⟩
  · rintro ⟨j, hj, hsum⟩
    exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, hsum⟩

private lemma partialSumsRev_le_sum (L : List ℕ) (m : ℕ) (hm : m ∈ partialSumsRev L) :
    m ≤ L.sum := by
  induction L with
  | nil => simp [partialSumsRev] at hm; omega
  | cons a rs ih =>
    simp only [partialSumsRev, Finset.mem_insert, List.sum_cons] at hm ⊢
    rcases hm with rfl | hm'
    · omega
    · have := ih hm'; omega

private lemma sum_mem_partialSumsRev (L : List ℕ) : L.sum ∈ partialSumsRev L := by
  cases L with
  | nil => simp [partialSumsRev]
  | cons a rs => simp [partialSumsRev]

private lemma mem_refinementsRev_iff (l : List ℕ) (hl : l ≠ []) (hpos : ∀ x ∈ l, 0 < x)
    (l' : List ℕ) :
    l' ∈ refinementsRev l ↔
      l' ≠ [] ∧ (∀ x ∈ l', 0 < x) ∧ l'.sum = l.sum ∧
        partialSumsRev l ⊆ partialSumsRev l' := by
  induction l using refinementsRev.induct generalizing l' with
  | case1 => exact (hl rfl).elim
  | case2 tail => exact absurd (hpos 0 List.mem_cons_self) (Nat.lt_irrefl 0)
  | case3 =>
    simp only [refinementsRev, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨List.cons_ne_nil _ _, fun x hx => by simp at hx; omega, rfl, Finset.Subset.rfl⟩
    · rintro ⟨hne, hpos', hsum, _⟩
      cases l' with
      | nil => exact (hne rfl).elim
      | cons h t =>
        have hh : 0 < h := hpos' h List.mem_cons_self
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        have ht0 : t.sum = 0 := by omega
        have htnil : t = [] := by
          cases t with
          | nil => rfl
          | cons h2 t2 =>
            have : 0 < h2 := hpos' h2 (List.mem_cons_of_mem _ List.mem_cons_self)
            simp only [List.sum_cons] at ht0; omega
        subst htnil
        simp only [List.sum_nil, add_zero] at hsum
        rw [hsum]
  | case4 r rs ih =>
    have hpos_r : ∀ x ∈ r :: rs, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    simp only [refinementsRev, List.mem_map]
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨mne, mpos, msum, msub⟩ := (ih (List.cons_ne_nil _ _) hpos_r m).mp hm
      refine ⟨List.cons_ne_nil _ _, fun x hx => ?_, by simp [msum], ?_⟩
      · rcases List.mem_cons.mp hx with rfl | ht
        · omega
        · exact mpos x ht
      · intro x hx
        change x ∈ insert (1 + (r :: rs).sum) (partialSumsRev (r :: rs)) at hx
        change x ∈ insert (1 + m.sum) (partialSumsRev m)
        rw [Finset.mem_insert] at hx ⊢
        rcases hx with rfl | hx'
        · left; omega
        · right; exact msub hx'
    · rintro ⟨hne, hpos', hsum, hsub⟩
      cases l' with
      | nil => exact (hne rfl).elim
      | cons h t =>
        have hh : 0 < h := hpos' h List.mem_cons_self
        have hsum_mem : (r :: rs).sum ∈ partialSumsRev (h :: t) := by
          apply hsub
          change (r :: rs).sum ∈ insert (1 + (r :: rs).sum) (partialSumsRev (r :: rs))
          rw [Finset.mem_insert]
          right; exact sum_mem_partialSumsRev (r :: rs)
        simp only [partialSumsRev, Finset.mem_insert] at hsum_mem
        have hh_eq : h = 1 := by
          rcases hsum_mem with heq | hmem_t
          · simp only [List.sum_cons] at hsum heq; omega
          · have hle := partialSumsRev_le_sum t (r :: rs).sum hmem_t
            simp only [List.sum_cons] at hsum hle; omega
        subst hh_eq
        refine ⟨t, (ih (List.cons_ne_nil _ _) hpos_r t).mpr ?_, rfl⟩
        have ht_sum : t.sum = (r :: rs).sum := by simp only [List.sum_cons] at hsum ⊢; omega
        have ht_ne : t ≠ [] := by
          intro h0; subst h0
          have : 0 < r := hpos_r r List.mem_cons_self
          simp only [List.sum_nil, List.sum_cons] at ht_sum; omega
        refine ⟨ht_ne, fun x hx => hpos' x (List.mem_cons_of_mem _ hx), ht_sum, ?_⟩
        intro x hx
        have hx' : x ∈ partialSumsRev (1 :: t) := by
          apply hsub
          simp only [partialSumsRev]
          exact Finset.mem_insert_of_mem hx
        simp only [partialSumsRev, Finset.mem_insert] at hx'
        rcases hx' with rfl | hxt
        · have hle := partialSumsRev_le_sum (r :: rs) _ hx
          simp only [List.sum_cons] at hle ht_sum; omega
        · exact hxt
  | case5 a rs ih =>
    have hpos_a : ∀ x ∈ (a + 1) :: rs, 0 < x := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | ht
      · omega
      · exact hpos x (List.mem_cons_of_mem _ ht)
    simp only [refinementsRev, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
      · obtain ⟨mne, mpos, msum, msub⟩ := (ih (List.cons_ne_nil _ _) hpos_a m).mp hm
        cases m with
        | nil => exact (mne rfl).elim
        | cons h t =>
          simp only [List.modifyHead_cons]
          refine ⟨List.cons_ne_nil _ _, fun x hx => ?_, ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | ht
            · omega
            · exact mpos x (List.mem_cons_of_mem _ ht)
          · simp only [List.sum_cons] at msum ⊢; omega
          · intro x hx
            simp only [partialSumsRev, Finset.mem_insert] at hx ⊢
            rcases hx with rfl | hx'
            · left; simp only [List.sum_cons] at msum; omega
            · right
              have hx'' := msub (Finset.mem_insert_of_mem hx')
              simp only [partialSumsRev, Finset.mem_insert] at hx''
              rcases hx'' with rfl | hxt
              · have hle := partialSumsRev_le_sum rs _ hx'
                simp only [List.sum_cons] at msum; omega
              · exact hxt
      · obtain ⟨mne, mpos, msum, msub⟩ := (ih (List.cons_ne_nil _ _) hpos_a m).mp hm
        refine ⟨List.cons_ne_nil _ _, fun x hx => ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | ht
          · omega
          · exact mpos x ht
        · simp only [List.sum_cons] at msum ⊢; omega
        · intro x hx
          simp only [partialSumsRev, Finset.mem_insert] at hx ⊢
          rcases hx with rfl | hx'
          · left; simp only [List.sum_cons] at msum; omega
          · right; exact msub (Finset.mem_insert_of_mem hx')
    · rintro ⟨hne, hpos', hsum, hsub⟩
      cases l' with
      | nil => exact (hne rfl).elim
      | cons h t =>
        have hh : 0 < h := hpos' h List.mem_cons_self
        by_cases hh1 : h = 1
        · subst hh1
          right
          refine ⟨t, (ih (List.cons_ne_nil _ _) hpos_a t).mpr ?_, rfl⟩
          have ht_sum : t.sum = ((a + 1) :: rs).sum := by
            simp only [List.sum_cons] at hsum ⊢; omega
          have ht_ne : t ≠ [] := by
            intro h0; subst h0; simp only [List.sum_nil, List.sum_cons] at ht_sum; omega
          refine ⟨ht_ne, fun x hx => hpos' x (List.mem_cons_of_mem _ hx), ht_sum, ?_⟩
          intro x hx
          simp only [partialSumsRev, Finset.mem_insert] at hx
          rcases hx with rfl | hx_rs
          · simpa [ht_sum] using sum_mem_partialSumsRev t
          · have hx' := hsub (Finset.mem_insert_of_mem hx_rs)
            simp only [partialSumsRev, Finset.mem_insert] at hx'
            rcases hx' with rfl | hxt
            · have hle := partialSumsRev_le_sum rs _ hx_rs
              simp only [List.sum_cons] at ht_sum; omega
            · exact hxt
        · left
          obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
          have hh'_pos : 0 < h' := by omega
          refine ⟨h' :: t, (ih (List.cons_ne_nil _ _) hpos_a (h' :: t)).mpr ?_, by simp⟩
          have hmt_sum : (h' :: t).sum = ((a + 1) :: rs).sum := by
            simp only [List.sum_cons] at hsum ⊢; omega
          refine ⟨List.cons_ne_nil _ _, fun x hx => ?_, hmt_sum, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | ht
            · exact hh'_pos
            · exact hpos' x (List.mem_cons_of_mem _ ht)
          · intro x hx
            simp only [partialSumsRev, Finset.mem_insert] at hx ⊢
            rcases hx with rfl | hx_rs
            · left; simp only [List.sum_cons] at hmt_sum; omega
            · right
              have hx' := hsub (Finset.mem_insert_of_mem hx_rs)
              simp only [partialSumsRev, Finset.mem_insert] at hx'
              rcases hx' with rfl | hxt
              · have hle := partialSumsRev_le_sum rs _ hx_rs
                simp only [List.sum_cons] at hsum; omega
              · exact hxt

/-- **Landen connection formula** (Okuda–Ueno). Let $n \ge 0$ and let $k = (k_1, \dots, k_r)$ be
an index of weight $n$, that is, a finite sequence of positive integers with sum $n$. Then the
multiple polylogarithms satisfy the identity
$$\mathrm{Li}_k\left(\frac{z}{z - 1}\right) = (-1)^r \sum_{k'} \mathrm{Li}_{k'}(z)$$
in $\mathbb{R}[[z]]$, where $\mathrm{Li}_k(z) \in \mathbb{R}[[z]]$ is the multiple polylogarithm,
$\frac{z}{z - 1}$ stands for the series $-\sum_{m \ge 1} z^m$ substituted into $\mathrm{Li}_k$, and
the sum runs over all indices $k'$ of weight $n$ from which $k$ is obtained by adding up blocks of
consecutive entries; equivalently, every partial sum $k_1 + \cdots + k_j$ of $k$ is also a partial
sum of $k'$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Theorem 1
(quoting Okuda and Ueno, Prop. 9). -/
public theorem multiplePolylog_landen_connection {n : ℕ} (k : Composition n) :
    subst (-(X * mk fun _ => (1 : ℝ))) (multiplePolylog k.blocks) =
      (-1 : ℝ) ^ k.length •
        ∑ k' : Composition n with k.boundaries ⊆ k'.boundaries, multiplePolylog k'.blocks := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hblk : k.blocks = [] := by
      have := k.blocks_sum
      cases hb : k.blocks with
      | nil => rfl
      | cons h t =>
        have hpos : 0 < h := k.blocks_pos (hb ▸ List.mem_cons_self)
        rw [hb, List.sum_cons] at this; omega
    have hlen : k.length = 0 := by rw [Composition.length, hblk]; rfl
    have huniq : Finset.filter (fun k' : Composition 0 => k.boundaries ⊆ k'.boundaries)
        Finset.univ = {k} := by
      ext k'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have heq : k' = k := by
        apply Composition.ext
        have h1 := k'.blocks_sum
        cases hb : k'.blocks with
        | nil => rw [hblk]
        | cons h t =>
          have hpos : 0 < h := k'.blocks_pos (hb ▸ List.mem_cons_self)
          rw [hb, List.sum_cons] at h1; omega
      subst heq
      simp
    rw [huniq, Finset.sum_singleton, hlen, pow_zero, one_smul, hblk]
    have h1 : multiplePolylog [] = (1 : ℝ⟦X⟧) := by
      ext m; cases m <;> simp [multiplePolylog, multiplePolylogCoeffRev]
    rw [h1]
    have hsub0 : HasSubst (-(X * mk fun _ => (1 : ℝ))) := by
      apply HasSubst.of_constantCoeff_zero
      change PowerSeries.constantCoeff _ = 0
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp
    rw [← coe_substAlgHom hsub0, map_one]
  · have hne : k.blocks.reverse ≠ [] := by
      intro h0
      have hb0 : k.blocks = [] := List.reverse_eq_nil_iff.mp h0
      have := k.blocks_sum
      rw [hb0, List.sum_nil] at this; omega
    have hpos : ∀ x ∈ k.blocks.reverse, 0 < x := fun x hx =>
      k.blocks_pos (List.mem_reverse.mp hx)
    have hLHS : multiplePolylog k.blocks =
        generalizedMultiplePolylog classicalData' ![1, 0] ![0, 1] k.blocks := by
      unfold multiplePolylog generalizedMultiplePolylog
      exact (polylogRev_eq_multiplePolylog k.blocks.reverse hne hpos).symm
    rw [hLHS]
    have hclass := generalizedMultiplePolylog_landen_connection_classical 1 0 0 1 k
    have hv1 : (![1, 1 - 0] : Fin 2 → ℝ) = ![1, 1] := by ext i; fin_cases i <;> norm_num
    have hv2 : (![0, 0 - 1] : Fin 2 → ℝ) = ![0, -1] := by ext i; fin_cases i <;> norm_num
    rw [hv1, hv2] at hclass
    rw [hclass]
    unfold generalizedMultiplePolylog
    have hlen_pos : 1 ≤ k.blocks.reverse.length := by
      cases hb : k.blocks.reverse with
      | nil => exact (hne hb).elim
      | cons _ _ => simp
    have hsign : (-1 : ℝ) ^ k.length •
        ((-1 : ℝ) ^ (k.blocks.reverse.length - 1) •
          classicalData'.polylogRev ![1, 1] ![0, -1] k.blocks.reverse) =
        -classicalData'.polylogRev ![1, 1] ![0, -1] k.blocks.reverse := by
      rw [smul_smul, ← pow_add]
      have hexp : k.length + (k.blocks.reverse.length - 1) =
          2 * (k.length - 1) + 1 := by
        rw [List.length_reverse] at hlen_pos
        rw [List.length_reverse, Composition.length]; omega
      rw [hexp, pow_succ, pow_mul]
      norm_num
    rw [← hsign, polylogRev_landen_eq_sum_refinements k.blocks.reverse hne hpos]
    congr 1
    -- Convert list sum over `refinementsRev k.blocks.reverse` to Finset sum over compositions:
    have hnd := refinementsRev_nodup k.blocks.reverse hne hpos
    rw [← List.sum_toFinset _ hnd]
    symm
    refine Finset.sum_bij (fun k' _ => k'.blocks.reverse) ?_ ?_ ?_ ?_
    · intro k' hk'
      rw [Finset.mem_filter] at hk'
      rw [List.mem_toFinset, mem_refinementsRev_iff k.blocks.reverse hne hpos]
      have hk'_ne : k'.blocks.reverse ≠ [] := by
        intro h0
        have hb0 : k'.blocks = [] := List.reverse_eq_nil_iff.mp h0
        have := k'.blocks_sum
        rw [hb0, List.sum_nil] at this; omega
      refine ⟨hk'_ne, fun x hx => k'.blocks_pos (List.mem_reverse.mp hx),
        by simp [k'.blocks_sum, k.blocks_sum], ?_⟩
      intro m hm
      have hle : m ≤ n := by
        have := partialSumsRev_le_sum k.blocks.reverse m hm
        simpa [k.blocks_sum] using this
      have hi : (⟨m, Nat.lt_succ_of_le hle⟩ : Fin (n + 1)) ∈ k.boundaries :=
        (mem_partialSumsRev_iff_mem_boundaries k ⟨m, Nat.lt_succ_of_le hle⟩).mpr hm
      exact (mem_partialSumsRev_iff_mem_boundaries k' ⟨m, Nat.lt_succ_of_le hle⟩).mp (hk'.2 hi)
    · intro k₁ _ k₂ _ heq
      apply Composition.ext
      exact List.reverse_injective heq
    · intro l' hl'
      rw [List.mem_toFinset, mem_refinementsRev_iff k.blocks.reverse hne hpos] at hl'
      obtain ⟨_, hpos', hsum', hsub'⟩ := hl'
      let k' : Composition n :=
        { blocks := l'.reverse
          blocks_pos := fun hx => hpos' _ (List.mem_reverse.mp hx)
          blocks_sum := by simpa [k.blocks_sum] using hsum' }
      refine ⟨k', ?_, by simp [k']⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      have hm := (mem_partialSumsRev_iff_mem_boundaries k i).mp hi
      exact (mem_partialSumsRev_iff_mem_boundaries k' i).mpr (by simpa [k'] using hsub' hm)
    · intro k' _
      rfl

/-! ### Part 2: Hoffman duality for `multiplePolylogStar` and `multiPolyBernoulliStar_duality` -/

private lemma integralDivX_multiplePolylogStarCoeffRev_up (a : ℕ) (rs : List ℕ) :
    integralDivX (mk (multiplePolylogStarCoeffRev ((a + 1) :: rs))) =
      mk (multiplePolylogStarCoeffRev ((a + 2) :: rs)) := by
  ext m
  simp only [integralDivX, coeff_mk, multiplePolylogStarCoeffRev]
  rw [div_div, ← pow_succ]

private lemma integralDivX_one_add_poleSeries_mul_star (r : ℕ) (rs : List ℕ) :
    integralDivX ((1 + poleSeries) * mk (multiplePolylogStarCoeffRev (r :: rs))) =
      mk (multiplePolylogStarCoeffRev (1 :: r :: rs)) := by
  ext m
  simp only [integralDivX, coeff_mk, coeff_one_add_poleSeries_mul, multiplePolylogStarCoeffRev,
    pow_one]

private lemma polylogRev_eq_multiplePolylogStar (l : List ℕ) (hl : l ≠ [])
    (hpos : ∀ x ∈ l, 0 < x) :
    classicalData'.polylogRev ![1, 0] ![1, 1] l = mk (multiplePolylogStarCoeffRev l) := by
  induction l using LandenData.polylogRev.induct with
  | case1 => exact (hl rfl).elim
  | case2 tail => exact absurd (hpos 0 List.mem_cons_self) (Nat.lt_irrefl 0)
  | case3 =>
    rw [LandenData.polylogRev.eq_3]
    change integralDivX (landenFormSeries 1 (-1) 1 0) = mk (multiplePolylogStarCoeffRev [1])
    rw [landenFormSeries_g0]
    ext m
    cases m with
    | zero => simp [integralDivX, poleSeries, multiplePolylogStarCoeffRev]
    | succ m => simp [integralDivX, poleSeries, multiplePolylogStarCoeffRev, Finset.sum_ite_eq']
  | case4 r rs ih =>
    have hpos' : ∀ x ∈ r :: rs, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    rw [LandenData.polylogRev.eq_4, ih (List.cons_ne_nil _ _) hpos', classicalData'_formSeries]
    simp only [map_one, one_mul]
    exact integralDivX_one_add_poleSeries_mul_star r rs
  | case5 a rs ih =>
    have hpos' : ∀ x ∈ (a + 1) :: rs, 0 < x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · omega
      · exact hpos x (List.mem_cons_of_mem _ htail)
    rw [LandenData.polylogRev.eq_5, ih (List.cons_ne_nil _ _) hpos', classicalData'_formSeries]
    simp only [map_one, map_zero, zero_mul, add_zero, one_mul]
    exact integralDivX_multiplePolylogStarCoeffRev_up a rs

private lemma hoffmanDualRev_ne_nil_and_pos (l : List ℕ) (hl : l ≠ []) (hpos : ∀ x ∈ l, 0 < x) :
    hoffmanDualRev l ≠ [] ∧ ∀ x ∈ hoffmanDualRev l, 0 < x := by
  induction l using hoffmanDualRev.induct with
  | case1 => exact (hl rfl).elim
  | case2 tail => exact absurd (hpos 0 List.mem_cons_self) (Nat.lt_irrefl 0)
  | case3 =>
    simp only [hoffmanDualRev]
    exact ⟨List.cons_ne_nil _ _, fun x hx => by simp at hx; omega⟩
  | case4 r rs ih =>
    have hpos' : ∀ x ∈ r :: rs, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    obtain ⟨hne, hp⟩ := ih (List.cons_ne_nil _ _) hpos'
    simp only [hoffmanDualRev]
    cases hd : hoffmanDualRev (r :: rs) with
    | nil => exact (hne hd).elim
    | cons h t =>
      simp only [List.modifyHead_cons]
      refine ⟨List.cons_ne_nil _ _, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | ht
      · omega
      · exact hp x (hd ▸ List.mem_cons_of_mem _ ht)
  | case5 a rs ih =>
    have hpos' : ∀ x ∈ (a + 1) :: rs, 0 < x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · omega
      · exact hpos x (List.mem_cons_of_mem _ htail)
    obtain ⟨_, hp⟩ := ih (List.cons_ne_nil _ _) hpos'
    simp only [hoffmanDualRev]
    refine ⟨List.cons_ne_nil _ _, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | ht
    · omega
    · exact hp x ht

private lemma polylogRev_swap_eq_hoffmanDualRev (l : List ℕ) (hl : l ≠ [])
    (hpos : ∀ x ∈ l, 0 < x) :
    classicalData'.polylogRev ![1, 1] ![1, 0] l =
      classicalData'.polylogRev ![1, 0] ![1, 1] (hoffmanDualRev l) := by
  induction l using hoffmanDualRev.induct with
  | case1 => exact (hl rfl).elim
  | case2 tail => exact absurd (hpos 0 List.mem_cons_self) (Nat.lt_irrefl 0)
  | case3 =>
    rw [hoffmanDualRev, LandenData.polylogRev.eq_3, LandenData.polylogRev.eq_3]
  | case4 r rs ih =>
    have hpos' : ∀ x ∈ r :: rs, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    obtain ⟨hne, hp⟩ := hoffmanDualRev_ne_nil_and_pos (r :: rs) (List.cons_ne_nil _ _) hpos'
    rw [LandenData.polylogRev.eq_4, ih (List.cons_ne_nil _ _) hpos']
    simp only [hoffmanDualRev]
    cases hd : hoffmanDualRev (r :: rs) with
    | nil => exact (hne hd).elim
    | cons h t =>
      have hh : 0 < h := hp h (hd ▸ List.mem_cons_self)
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      simp only [List.modifyHead_cons, LandenData.polylogRev.eq_5]
  | case5 a rs ih =>
    have hpos' : ∀ x ∈ (a + 1) :: rs, 0 < x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · omega
      · exact hpos x (List.mem_cons_of_mem _ htail)
    obtain ⟨hne, _⟩ := hoffmanDualRev_ne_nil_and_pos ((a + 1) :: rs) (List.cons_ne_nil _ _) hpos'
    rw [LandenData.polylogRev.eq_5, ih (List.cons_ne_nil _ _) hpos']
    simp only [hoffmanDualRev]
    cases hd : hoffmanDualRev ((a + 1) :: rs) with
    | nil => exact (hne hd).elim
    | cons h t =>
      simp only [LandenData.polylogRev.eq_4]

private lemma multiplePolylogStar_landen_hoffman {m : ℕ} (hm : 0 < m) (k : Composition m) :
    subst (-(X * mk fun _ => (1 : ℝ))) (multiplePolylogStar k.blocks) =
      -multiplePolylogStar (hoffmanDual k.blocks) := by
  have hne : k.blocks.reverse ≠ [] := by
    intro h0
    have hb0 : k.blocks = [] := List.reverse_eq_nil_iff.mp h0
    have := k.blocks_sum
    rw [hb0, List.sum_nil] at this; omega
  have hpos : ∀ x ∈ k.blocks.reverse, 0 < x := fun x hx =>
    k.blocks_pos (List.mem_reverse.mp hx)
  have hLHS : multiplePolylogStar k.blocks =
      generalizedMultiplePolylog classicalData' ![1, 0] ![1, 1] k.blocks := by
    unfold multiplePolylogStar generalizedMultiplePolylog
    exact (polylogRev_eq_multiplePolylogStar k.blocks.reverse hne hpos).symm
  rw [hLHS]
  have hclass := generalizedMultiplePolylog_landen_connection_classical 1 0 1 1 k
  have hv1 : (![1, 1 - 0] : Fin 2 → ℝ) = ![1, 1] := by ext i; fin_cases i <;> norm_num
  have hv2 : (![1, 1 - 1] : Fin 2 → ℝ) = ![1, 0] := by ext i; fin_cases i <;> norm_num
  rw [hv1, hv2] at hclass
  rw [hclass]
  congr 1
  unfold generalizedMultiplePolylog multiplePolylogStar hoffmanDual
  rw [List.reverse_reverse, polylogRev_swap_eq_hoffmanDualRev k.blocks.reverse hne hpos]
  obtain ⟨hne', hpos'⟩ := hoffmanDualRev_ne_nil_and_pos k.blocks.reverse hne hpos
  exact polylogRev_eq_multiplePolylogStar (hoffmanDualRev k.blocks.reverse) hne' hpos'

private lemma exp_mul_rescale_neg_one_exp :
    exp ℝ * rescale (-1 : ℝ) (exp ℝ) = 1 := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_rescale, coeff_exp, map_inv₀, map_natCast, one_div]
  cases n with
  | zero => simp [Finset.range_one]
  | succ n =>
    simp only [coeff_one, Nat.succ_ne_zero, ↓reduceIte]
    have hbin : (0 : ℝ) = (1 + (-1 : ℝ)) ^ (n + 1) := by norm_num
    rw [add_pow] at hbin
    have hsum : ∑ k ∈ Finset.range (n + 1 + 1),
          ((k.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ (n + 1 - k) * ((n + 1 - k).factorial : ℝ)⁻¹)) =
        (((n + 1).factorial : ℝ)⁻¹) *
          ∑ k ∈ Finset.range (n + 1 + 1),
            (1 : ℝ) ^ k * (-1 : ℝ) ^ (n + 1 - k) * ((n + 1).choose k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hch : ((n + 1).choose k : ℝ) * (k.factorial : ℝ) * ((n + 1 - k).factorial : ℝ) =
          ((n + 1).factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hch_ne : ((n + 1).choose k : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hkn).ne'
      have hfk : (k.factorial : ℝ) ≠ 0 := by positivity
      have hfnk : ((n + 1 - k).factorial : ℝ) ≠ 0 := by positivity
      rw [← hch]
      field_simp [hfk, hfnk, hch_ne]
      ring
    rw [hsum, ← hbin, mul_zero]

/-- **Duality of multi-poly-Bernoulli-star numbers.** This duality is due to Imatomi. Let $k$
be an index (a composition of a natural number $m$), let $k^\vee$ be its Hoffman dual, and let
$\mathrm{Li}^\star_k$ be the non-strict multiple polylogarithm. Let $F, G \in \mathbb{R}[[t]]$
satisfy $(e^t - 1) F = \mathrm{Li}^\star_k(1 - e^{-t})$ and
$(1 - e^{-t}) G = \mathrm{Li}^\star_{k^\vee}(1 - e^{-t})$, and write
$F = \sum_{n \ge 0} C_{n,\star}^{(k)} t^n / n!$ and
$G = \sum_{n \ge 0} B_{n,\star}^{(k^\vee)} t^n / n!$. Then
$C_{n,\star}^{(k)} = (-1)^n B_{n,\star}^{(k^\vee)}$ for every $n \ge 0$.

Since $e^t - 1$ and $1 - e^{-t}$ are non-zero-divisors in $\mathbb{R}[[t]]$, these equations
determine $F$ and $G$.

Source: Ken Kamano, *A Generalization of the Landen Connection Formula and
Generalized Poly-Bernoulli Numbers*, INTEGERS 24 (2024), Article A77, Theorem 4
(quoting Imatomi, Theorem 3.2), with generating functions (13) and (14). -/
public theorem multiPolyBernoulliStar_duality {m : ℕ} (k : Composition m)
    (F G : ℝ⟦X⟧)
    (hF : (exp ℝ - 1) * F =
      subst (1 - rescale (-1 : ℝ) (exp ℝ)) (multiplePolylogStar k.blocks))
    (hG : (1 - rescale (-1 : ℝ) (exp ℝ)) * G =
      subst (1 - rescale (-1 : ℝ) (exp ℝ)) (multiplePolylogStar (hoffmanDual k.blocks)))
    (n : ℕ) :
    n.factorial * coeff n F = (-1 : ℝ) ^ n * (n.factorial * coeff n G) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- When `m = 0`, `k.blocks = []` and `hF` yields `0 = 1` at the constant term:
    have hblk : k.blocks = [] := by
      have := k.blocks_sum
      cases hb : k.blocks with
      | nil => rfl
      | cons h t =>
        have hpos : 0 < h := k.blocks_pos (hb ▸ List.mem_cons_self)
        rw [hb, List.sum_cons] at this; omega
    rw [hblk] at hF
    have h1 : multiplePolylogStar [] = (1 : ℝ⟦X⟧) := by
      ext j; cases j <;> simp [multiplePolylogStar, multiplePolylogStarCoeffRev]
    have hu_sub0 : HasSubst (1 - rescale (-1 : ℝ) (exp ℝ)) := by
      apply HasSubst.of_constantCoeff_zero
      change PowerSeries.constantCoeff _ = 0
      rw [← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_zero_one, coeff_rescale]
      simp
    rw [h1, ← coe_substAlgHom hu_sub0, map_one] at hF
    have h0 := congrArg (coeff 0) hF
    simp at h0
  · let u : ℝ⟦X⟧ := 1 - rescale (-1 : ℝ) (exp ℝ)
    let φ : ℝ⟦X⟧ := -(X * mk fun _ => (1 : ℝ))
    have hu0 : constantCoeff u = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_zero_one, coeff_rescale]
      simp
    have hφ0 : constantCoeff φ = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp [φ]
    have hu_sub : HasSubst u := HasSubst.of_constantCoeff_zero hu0
    have hφ_sub : HasSubst φ := HasSubst.of_constantCoeff_zero hφ0
    -- Key substitution identity: `subst u φ = 1 - exp ℝ`:
    have hsubst_u_φ : subst u φ = 1 - exp ℝ := by
      have hgeom : (1 - X) * (mk fun _ => (1 : ℝ)) = 1 := by
        ext j
        cases j with
        | zero => simp
        | succ j => simp [sub_mul, coeff_succ_X_mul]
      have hφ_eq : (1 - X) * φ = -X := by
        calc (1 - X) * φ = -(((1 - X) * (mk fun _ => (1 : ℝ))) * X) := by
              dsimp only [φ]; ring
          _ = -X := by rw [hgeom, one_mul]
      have h1 := congrArg (substAlgHom hu_sub) hφ_eq
      simp only [map_mul, map_sub, map_one, map_neg, coe_substAlgHom, subst_X hu_sub] at h1
      have h1mu : 1 - u = rescale (-1 : ℝ) (exp ℝ) := by dsimp only [u]; ring
      rw [h1mu] at h1
      have h2 := congrArg (fun s => exp ℝ * s) h1
      rw [← mul_assoc, exp_mul_rescale_neg_one_exp, one_mul] at h2
      rw [h2]
      calc exp ℝ * -u = exp ℝ * (rescale (-1 : ℝ) (exp ℝ) - 1) := by dsimp only [u]; ring
        _ = exp ℝ * rescale (-1 : ℝ) (exp ℝ) - exp ℝ := by ring
        _ = 1 - exp ℝ := by rw [exp_mul_rescale_neg_one_exp]
    -- Apply `rescale (-1)` to `hF`:
    have hres_F : -(u * rescale (-1 : ℝ) F) =
        subst (1 - exp ℝ) (multiplePolylogStar k.blocks) := by
      have h1 := congrArg (rescale (-1 : ℝ)) hF
      rw [map_mul, map_sub, map_one] at h1
      have hres_subst : rescale (-1 : ℝ) (subst u (multiplePolylogStar k.blocks)) =
          subst (1 - exp ℝ) (multiplePolylogStar k.blocks) := by
        have hcomp : rescale (-1 : ℝ) u = 1 - exp ℝ := by
          simp [u, rescale_rescale]
        rw [← hcomp, rescale_eq_subst, rescale_eq_subst,
          subst_comp_subst_apply hu_sub (HasSubst.smul_X' (-1 : ℝ))]
      rw [hres_subst] at h1
      have hleft : (rescale (-1 : ℝ) (exp ℝ) - 1) * rescale (-1 : ℝ) F =
          -(u * rescale (-1 : ℝ) F) := by dsimp only [u]; ring
      rwa [hleft] at h1
    -- Combine with `multiplePolylogStar_landen_hoffman` and `hG`:
    have hsubst_chain : subst (1 - exp ℝ) (multiplePolylogStar k.blocks) =
        -(u * G) := by
      rw [← hsubst_u_φ, ← subst_comp_subst_apply hφ_sub hu_sub,
        multiplePolylogStar_landen_hoffman hm k, ← coe_substAlgHom hu_sub, map_neg,
        coe_substAlgHom, hG]
    have heq_mul : u * rescale (-1 : ℝ) F = u * G := by
      have : -(u * rescale (-1 : ℝ) F) = -(u * G) := hres_F.trans hsubst_chain
      exact neg_inj.mp this
    have hu_ne : u ≠ 0 := by
      intro h0
      have h1 := congrArg (coeff 1) h0
      simp [u, coeff_rescale, coeff_exp] at h1
    have hFG : rescale (-1 : ℝ) F = G := mul_left_cancel₀ hu_ne heq_mul
    have hc := congrArg (coeff n) hFG
    rw [coeff_rescale] at hc
    rw [← hc]
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination -(n.factorial * coeff n F) * hsign

end

end MetaMathlibExt
