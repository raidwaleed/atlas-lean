/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.MvPolynomial.Multilinearize
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The multilinear equality polynomial

For a commutative ring $R$ and a finite type $\sigma$, the equality polynomial is

$$\widetilde{\mathrm{eq}}(x, y) = \prod_{i \in \sigma} \bigl(x_i y_i + (1 - x_i)(1 - y_i)\bigr)$$

in the variables $x_i$ (`X (Sum.inl i)`) and $y_i$ (`X (Sum.inr i)`), $i \in \sigma$. It has
degree at most one in each variable, and at points $x, y \in R^\sigma$ whose coordinates lie in
$\{0, 1\}$ it is $1$ if $x = y$ and $0$ otherwise. Read the Boolean values true and false as $1$
and $0$ in $R$ (`MvPolynomial.bit`). Over an integral domain, every function
$f : \{0, 1\}^\sigma \to R$ has exactly one extension $\tilde f$ of degree at most one in each
variable, its multilinear extension, and $\tilde f(r) = \sum_{b} \widetilde{\mathrm{eq}}(r, b) f(b)$
for every $r \in R^\sigma$, the sum running over $b \in \{0, 1\}^\sigma$.

## Main definitions

* `MvPolynomial.eqPolynomial R σ`: the equality polynomial.

## Main results

* `MvPolynomial.degreeOf_eqPolynomial_le_one`: it has degree at most one in each variable.
* `MvPolynomial.eval_eqPolynomial_eq_ite`: at points with coordinates in $\{0, 1\}$ it is $1$
  if $x = y$ and $0$ otherwise.
* `MvPolynomial.existsUnique_degreeOf_le_one_eval_eq`: over an integral domain, every function on
  $\{0, 1\}^\sigma$ has exactly one extension of degree at most one in each variable.
* `MvPolynomial.eval_eq_sum_eval_eqPolynomial_mul`: over an integral domain, that extension is
  $r \mapsto \sum_{b} \widetilde{\mathrm{eq}}(r, b) f(b)$.

## Implementation notes

The extension is the polynomial $\sum_b f(b)\, \widetilde{\mathrm{eq}}(x, b)$, which has degree
at most one in each variable and agrees with $f$ on $\{0, 1\}^\sigma$ by the indicator property;
uniqueness is `MvPolynomial.multilinear_eq_of_eval_on_cube`. The two results on extensions assume
an integral domain, as `MvPolynomial.multilinear_eq_of_eval_on_cube` does.

Thaler (Section 4.6.7.1, Equation (4.19), p. 69 of the manuscript cited below) defines the
polynomial over a finite field $\mathbb{F}$, for $k'_i$ pairs of variables, as
$\widetilde{\beta}_{k'_i}(a, b) = \prod_{j=1}^{k'_i} \bigl((1 - a_j)(1 - b_j) + a_j b_j\bigr)$;
`MvPolynomial.eqPolynomial` allows any commutative ring $R$ and any finite index type $\sigma$.

## References

* J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and
  Security 4 (2022) 117–660, numbering of the manuscript of 18 July 2023 on the author's homepage
  (the version read): Definition 3.4, Fact 3.5 and Lemma 3.6 (p. 29), and Section 4.6.7.1,
  Equation (4.19) (p. 69).
-/

@[expose] public section

namespace MvPolynomial

open scoped BigOperators

/-- **The multilinear equality polynomial.** For a commutative ring $R$ and a finite type
$\sigma$, the equality polynomial is
$$\widetilde{\mathrm{eq}}(x, y) = \prod_{i \in \sigma} \bigl(x_i y_i + (1 - x_i)(1 - y_i)\bigr),$$
a polynomial with coefficients in $R$ in the variables $x_i$ (`X (Sum.inl i)`) and $y_i$
(`X (Sum.inr i)`), $i \in \sigma$.

Source: J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and
Security 4 (2022) 117–660, numbering of the manuscript of 18 July 2023 on the author's homepage
(the version read): Section 4.6.7.1, Equation (4.19), p. 69. -/
noncomputable def eqPolynomial (R : Type*) [CommRing R] (σ : Type*) [Fintype σ] :
    MvPolynomial (σ ⊕ σ) R :=
  ∏ i : σ, (X (Sum.inl i) * X (Sum.inr i) + (1 - X (Sum.inl i)) * (1 - X (Sum.inr i)))

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]

-- The value of the equality polynomial at a point, factor by factor.
theorem eval_eqPolynomial (z : σ ⊕ σ → R) :
    eval z (eqPolynomial R σ) =
      ∏ i : σ, (z (Sum.inl i) * z (Sum.inr i) + (1 - z (Sum.inl i)) * (1 - z (Sum.inr i))) := by
  simp [eqPolynomial, map_prod]

omit [Fintype σ] in
private theorem degreeOf_X_le_ite [DecidableEq σ] (v j : σ) :
    (X j : MvPolynomial σ R).degreeOf v ≤ if v = j then 1 else 0 := by
  simpa [degreeOf_def, Multiset.count_singleton] using Multiset.le_iff_count.mp (degrees_X' j) v

omit [Fintype σ] in
private theorem degreeOf_one_sub_X_le_ite [DecidableEq σ] (v j : σ) :
    (1 - X j : MvPolynomial σ R).degreeOf v ≤ if v = j then 1 else 0 :=
  (degreeOf_sub_le v 1 (X j)).trans (max_le (by simp) (degreeOf_X_le_ite v j))

/-- **The equality polynomial is multilinear.** For a commutative ring $R$ and a finite type
$\sigma$, the equality polynomial
$\widetilde{\mathrm{eq}}(x, y) = \prod_{i \in \sigma} \bigl(x_i y_i + (1 - x_i)(1 - y_i)\bigr)$
has degree at most one in each of its variables $x_i$ and $y_i$, $i \in \sigma$.

Source: J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and
Security 4 (2022) 117–660, numbering of the manuscript of 18 July 2023 on the author's homepage
(the version read): Section 4.6.7.1, p. 69, which notes, over a finite field $\mathbb{F}$, that
$\widetilde{\beta}_{k'_i}$ is a multilinear polynomial: of degree at most one in each variable
(Definition 3.4, p. 29). -/
theorem degreeOf_eqPolynomial_le_one (v : σ ⊕ σ) : (eqPolynomial R σ).degreeOf v ≤ 1 := by
  classical
  refine (degreeOf_prod_le v _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (degreeOf_add_le v _ _).trans <| max_le
    ((degreeOf_mul_le v _ _).trans <| add_le_add (degreeOf_X_le_ite v _) (degreeOf_X_le_ite v _))
    ((degreeOf_mul_le v _ _).trans <| add_le_add (degreeOf_one_sub_X_le_ite v _)
      (degreeOf_one_sub_X_le_ite v _))).trans ?_
  rw [Finset.sum_add_distrib]
  rcases v with k | k <;> simp

/-- **The equality polynomial on Boolean points.** Let $R$ be a commutative ring and $\sigma$ a
finite type. For points $x, y \in R^\sigma$ whose coordinates all lie in $\{0, 1\}$, the equality
polynomial $\widetilde{\mathrm{eq}}(x, y)$ is $1$ if $x = y$ and $0$ otherwise.

Source: J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and
Security 4 (2022) 117–660, numbering of the manuscript of 18 July 2023 on the author's homepage
(the version read): Section 4.6.7.1, p. 69, which notes, over a finite field $\mathbb{F}$, that
$\widetilde{\beta}_{k'_i}$ is the multilinear extension of the function on
$\{0, 1\}^{k'_i} \times \{0, 1\}^{k'_i}$ that is $1$ if $a = b$ and $0$ otherwise. -/
theorem eval_eqPolynomial_eq_ite [DecidableEq R] {x y : σ → R} (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hy : ∀ i, y i = 0 ∨ y i = 1) :
    eval (Sum.elim x y) (eqPolynomial R σ) = if x = y then 1 else 0 := by
  rw [eval_eqPolynomial]
  simp only [Sum.elim_inl, Sum.elim_inr]
  split_ifs with hxy
  · subst hxy
    refine Finset.prod_eq_one fun i _ => ?_
    rcases hx i with h | h <;> simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases hx i with h | h <;> rcases hy i with h' | h' <;> simp_all

-- Appending a coordinate multiplies the value of the equality polynomial by one factor.
theorem eval_eqPolynomial_snoc {s : ℕ} (r : Fin (s + 1) → R) (b : Fin s → Bool) (c : Bool) :
    eval (Sum.elim r fun i => bit R (Fin.snoc (α := fun _ => Bool) b c i))
        (eqPolynomial R (Fin (s + 1))) =
      eval (Sum.elim (Fin.init r) fun i => bit R (b i)) (eqPolynomial R (Fin s)) *
        (if c then r (Fin.last s) else 1 - r (Fin.last s)) := by
  rw [eval_eqPolynomial, eval_eqPolynomial, Fin.prod_univ_castSucc]
  simp only [Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
  cases c <;> simp [bit]

/-- For a commutative ring $R$, a finite type $\sigma$ with decidable equality and a function
$f : \{0, 1\}^\sigma \to R$, there is a polynomial $Q$ of degree at most one in each variable that
agrees with $f$ on $\{0, 1\}^\sigma$ and satisfies
$Q(r) = \sum_b \widetilde{\mathrm{eq}}(r, b) f(b)$ for every $r \in R^\sigma$. -/
private theorem exists_multilinear_extension [DecidableEq σ] (f : (σ → Bool) → R) :
    ∃ Q : MvPolynomial σ R, (∀ v, Q.degreeOf v ≤ 1) ∧
      (∀ c, eval (fun i => bit R (c i)) Q = f c) ∧ ∀ r, eval r Q =
        ∑ b : σ → Bool, eval (Sum.elim r fun i => bit R (b i)) (eqPolynomial R σ) * f b := by
  have hQE (r : σ → R) : eval r (∑ b, C (f b) * ∏ i, if b i then X i else 1 - X i) =
      ∑ b : σ → Bool, eval (Sum.elim r fun i => bit R (b i)) (eqPolynomial R σ) * f b := by
    simp only [map_sum, map_mul, eval_C, map_prod, eval_eqPolynomial]
    refine Finset.sum_congr rfl fun b _ => (mul_comm _ _).trans ?_
    congr! 2 with i
    cases h : b i <;> simp [bit, h]
  refine ⟨_, fun v => ?_, fun c => ?_, hQE⟩
  · refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun b _ =>
      (degreeOf_C_mul_le _ v _).trans ((degreeOf_prod_le v _ _).trans ?_))
    refine (Finset.sum_le_sum (g := fun j => if v = j then 1 else 0) fun j _ => ?_).trans (by simp)
    cases b j
    · exact degreeOf_one_sub_X_le_ite v j
    · exact degreeOf_X_le_ite v j
  · have h (b : σ → Bool) (i : σ) : bit R (c i) * bit R (b i) +
        (1 - bit R (c i)) * (1 - bit R (b i)) = if c i = b i then 1 else 0 := by
      cases c i <;> cases b i <;> simp [bit]
    simp [hQE, eval_eqPolynomial, h, Finset.prod_ite_zero, ← funext_iff]

omit [Fintype σ] in
/-- **Existence and uniqueness of the multilinear extension.** Let $R$ be an integral domain and
$\sigma$ a finite type, and read the Boolean values true and false as $1$ and $0$ in $R$. For
every function $f : \{0, 1\}^\sigma \to R$ there is exactly one polynomial $\tilde f$ in the
variables $x_i$, $i \in \sigma$, with coefficients in $R$, that has degree at most one in each
variable and satisfies $\tilde f(b) = f(b)$ for every $b \in \{0, 1\}^\sigma$.

Source: J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and
Security 4 (2022) 117–660, numbering of the manuscript of 18 July 2023 on the author's homepage
(the version read): Fact 3.5, p. 29 (proved on pp. 29–30), which states this for a finite field
$\mathbb{F}$ and $\sigma = \{1, \dots, v\}$, and calls $\tilde f$ the multilinear extension of
$f$. -/
theorem existsUnique_degreeOf_le_one_eval_eq [IsDomain R] [Finite σ] (f : (σ → Bool) → R) :
    ∃! P : MvPolynomial σ R,
      (∀ i, P.degreeOf i ≤ 1) ∧ ∀ b, eval (fun i => bit R (b i)) P = f b := by
  have := Fintype.ofFinite σ
  classical
  obtain ⟨Q, hQ, hQf, -⟩ := exists_multilinear_extension f
  exact ⟨Q, ⟨hQ, hQf⟩, fun P ⟨hP, hf⟩ =>
    multilinear_eq_of_eval_on_cube P Q hP hQ fun x => by rw [hf, hQf]⟩

/-- **Multilinear extensions through the equality polynomial.** Let $R$ be an integral domain and
$\sigma$ a finite type, and read the Boolean values true and false as $1$ and $0$ in $R$. Let
$f : \{0, 1\}^\sigma \to R$, and let $\tilde f$ be a polynomial in the variables $x_i$,
$i \in \sigma$, with coefficients in $R$, of degree at most one in each variable, with
$\tilde f(b) = f(b)$ for every $b \in \{0, 1\}^\sigma$ (there is exactly one such polynomial, the
multilinear extension of $f$). Then for every $r \in R^\sigma$,
$$\tilde f(r) = \sum_{b \in \{0, 1\}^\sigma} \widetilde{\mathrm{eq}}(r, b)\, f(b).$$

Source: J. Thaler, *Proofs, Arguments, and Zero-Knowledge*, Foundations and Trends in Privacy and
Security 4 (2022) 117–660, numbering of the manuscript of 18 July 2023 on the author's homepage
(the version read): Lemma 3.6, p. 29, which states, for a finite field $\mathbb{F}$ and every
function $f : \{0, 1\}^v \to \mathbb{F}$, that
$\tilde f(x) = \sum_{w \in \{0, 1\}^v} f(w)\, \chi_w(x)$ with
$\chi_w(x) = \prod_{i=1}^{v} \bigl(x_i w_i + (1 - x_i)(1 - w_i)\bigr)$ is a multilinear polynomial
extending $f$, the multilinear extension of Fact 3.5. -/
theorem eval_eq_sum_eval_eqPolynomial_mul [IsDomain R] [DecidableEq σ] {f : (σ → Bool) → R}
    {P : MvPolynomial σ R} (hP : ∀ i, P.degreeOf i ≤ 1)
    (hf : ∀ b, eval (fun i => bit R (b i)) P = f b) (r : σ → R) :
    eval r P =
      ∑ b : σ → Bool, eval (Sum.elim r fun i => bit R (b i)) (eqPolynomial R σ) * f b := by
  obtain ⟨Q, hQ, hQf, hQE⟩ := exists_multilinear_extension f
  rw [multilinear_eq_of_eval_on_cube P Q hP hQ fun x => by rw [hf, hQf], hQE]

end MvPolynomial
