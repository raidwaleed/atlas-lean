/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bombieri's product inequality for binary forms -/

public noncomputable section
namespace MvPolynomial
open Finset ComplexConjugate
namespace BinaryBombieri
private abbrev E := Fin 2 →₀ ℕ
private abbrev P := MvPolynomial (Fin 2) ℂ
private abbrev fac (a : E) := ∏ i, (a i).factorial
private abbrev bin (a b : E) := ∏ i, (a i).choose (b i)
private abbrev fall (a b : E) := ∏ i, (a i).descFactorial (b i)
/-- The exponents of two variables with both entries at most `m`. -/
private def box (m : ℕ) : Finset E :=
  (Fintype.piFinset fun _ ↦ range (m + 1)).map Finsupp.equivFunOnFinite.symm.toEmbedding

private lemma bin_zero {a b : E} (h : ¬ b ≤ a) : bin a b = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (Nat.choose_eq_zero_of_lt (lt_of_not_ge hi))
private lemma fall_zero {a b : E} (h : ¬ b ≤ a) : fall a b = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (Nat.descFactorial_of_lt (lt_of_not_ge hi))
private lemma fac_add (a b : E) : fac (a + b) = fac b * fall (a + b) a := by
  rw [← prod_mul_distrib]; refine prod_congr rfl fun i _ ↦ ?_
  simpa using (Nat.factorial_mul_descFactorial (Nat.le_add_right (a i) (b i))).symm

private def extend {V : Type*} [AddCommMonoid V] [Module ℂ V] (f : E → V) : P →ₗ[ℂ] V :=
  (Finsupp.lift V ℂ E f).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
private lemma extend_mono {V : Type*} [AddCommMonoid V] [Module ℂ V] (f : E → V) (a : E) (c : ℂ) :
    extend f (monomial a c) = c • f a := by
  change (monomial a c : P).coeff.sum (fun b x ↦ x • f b) = _; simp
/-- The factorial-weighted inner product of coefficients, linear in the first polynomial and
conjugate-linear in the second. -/
private def ip : P →ₗ[ℂ] P →ₗ⋆[ℂ] ℂ :=
  extend fun a ↦ (fac a : ℂ) • (starLinearEquiv ℂ).toLinearMap.comp (lcoeff ℂ a)
private lemma ip_mono (a : E) (x : ℂ) (G : P) :
    ip (monomial a x) G = x * ((fac a : ℂ) * conj (G.coeff a)) :=
  congrArg (fun f : P →ₗ⋆[ℂ] ℂ ↦ f G) (extend_mono _ a x)
private lemma ip_eq (F G : P) :
    ip F G = ∑ a ∈ F.support, F.coeff a * ((fac a : ℂ) * conj (G.coeff a)) := by
  conv_lhs => rw [F.as_sum, map_sum, LinearMap.sum_apply]
  simp only [ip_mono]
private lemma ip_swap (F G : P) : ip F G = conj (ip G F) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial a x =>
    induction G using MvPolynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial b y =>
      by_cases h : a = b
      · subst h; simp [ip_mono]; ring
      · simp [ip_mono, coeff_monomial, h, Ne.symm h]
private abbrev sqN (G : P) := (ip G G).re
private lemma sqN_eq (G : P) : sqN G = ∑ a ∈ G.support, (fac a : ℝ) * ‖G.coeff a‖ ^ 2 := by
  simp only [sqN, ip_eq, Complex.re_sum]; apply sum_congr rfl; intro a _
  rw [mul_left_comm, Complex.mul_conj']; norm_cast
private lemma sqN_nonneg (F : P) : 0 ≤ sqN F := by
  rw [sqN_eq]; exact sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
private lemma sqN_smul (c : ℂ) (F : P) : sqN (c • F) = ‖c‖ ^ 2 * sqN F := by
  rw [sqN, map_smulₛₗ, map_smul, LinearMap.smul_apply, smul_smul, Complex.conj_mul',
    ← Complex.ofReal_pow, smul_eq_mul, Complex.re_ofReal_mul]

-- On monomials L_a is the ordinary mixed partial of order (a₀,a₁).
private def L (a : E) : P →ₗ[ℂ] P := extend (fun b ↦ monomial (b - a) (fall b a : ℂ))
private lemma L_mono (a b : E) (c : ℂ) : L a (monomial b c) = monomial (b - a) (c * fall b a) := by
  rw [L, extend_mono, smul_monomial, smul_eq_mul]
private lemma L_zero (F : P) : L 0 F = F := by
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq]
  | monomial a c => simp [L_mono, fall]
private abbrev up (a : E) (F : P) : P := monomial a 1 * F
private lemma adj (a : E) (F G : P) : ip (up a F) G = ip F (L a G) := by
  classical
  have coef (b : E) : (L a G).coeff b = (fall (a + b) a : ℂ) * G.coeff (a + b) := by
    induction G using MvPolynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq, mul_add]
    | monomial i c =>
      rw [L_mono, coeff_monomial, coeff_monomial]; by_cases le : a ≤ i
      · simp only [eq_tsub_iff_add_eq_of_le le, add_comm b a]
        split_ifs with h <;> simp [h, mul_comm]
      · have neq : i ≠ a + b := fun h ↦ le (h ▸ le_self_add)
        simp [fall_zero le, neq]
        grind
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [up, mul_add, map_add, LinearMap.add_apply] at hp hq ⊢; rw [hp, hq]
  | monomial b c =>
    rw [up, monomial_mul_monomial, one_mul, ip_mono, ip_mono, coef, fac_add,
      map_mul, map_natCast, Nat.cast_mul]; ring

-- Vandermonde's identity is the coefficient form of the one-variable Leibniz rule.
private lemma normal_nat (a b c m : ℕ) (ha : a ≤ m) :
    (b + c).descFactorial a = ∑ k ∈ range (m + 1),
      (k.factorial * a.choose k * b.choose k) * c.descFactorial (a - k) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.add_choose_eq,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine sum_subset_zero_on_sdiff (range_mono (by omega)) (fun k hk ↦ ?_) fun k hk ↦ ?_
  · simp [Nat.choose_eq_zero_of_lt (show a < k by simp at hk; omega)]
  · rw [Nat.descFactorial_eq_factorial_mul_choose,
      ← Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    ring

/-- Normal ordering: if every entry of `a` is at most `m`, then `L a` applied to a monomial
multiple of `G` is a sum over `box m` of monomial multiples of derivatives of `G`. -/
private lemma normal (a b : E) (m : ℕ) (ha : ∀ i, a i ≤ m) (G : P) :
    L a (up b G) = ∑ k ∈ box m,
      ((fac k * bin a k * bin b k : ℕ) : ℂ) • up (b - k) (L (a - k) G) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [up, mul_add, map_add, smul_add, sum_add_distrib] at hp hq ⊢; rw [hp, hq]
  | monomial c t =>
    have scalar : fall (b + c) a = ∑ k ∈ box m, (fac k * bin a k * bin b k) * fall c (a - k) := by
      simp [fall, box, normal_nat _ _ _ m (ha _), prod_univ_sum, prod_mul_distrib]
    simp only [up, monomial_mul_monomial, one_mul, L_mono, smul_monomial, smul_eq_mul]
    rw [scalar, Nat.cast_sum, mul_sum, map_sum]
    apply sum_congr rfl; intro k _; rw [Nat.cast_mul]
    by_cases hka : k ≤ a <;> by_cases hkb : k ≤ b <;> by_cases h : a - k ≤ c
    all_goals try {simp [bin_zero hka]}
    all_goals try {simp [bin_zero hkb]}
    all_goals try {simp [fall_zero h]}
    have eq : b + c - a = (b - k) + (c - (a - k)) := by
      ext i; have := hka i; have := hkb i; have := h i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply] at *; omega
    rw [eq]; congr 1; ring

/-- Every exponent `a` in the support of a homogeneous form `F` of degree `m` has total
degree `m`. -/
private lemma degree_eq {F : P} {m : ℕ} (hf : F.IsHomogeneous m) {a : E} (ha : a ∈ F.support) :
    a.degree = m := by
  rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.mp ha)

-- H_k is (∂^k F)*(D)G divided by k!, with * denoting coefficient conjugation.
private def H (F G : P) (k : E) := ∑ a ∈ F.support,
  ((bin a k : ℂ) * conj (F.coeff a)) • L (a - k) G

private lemma decomposition {F : P} {m : ℕ} (hf : F.IsHomogeneous m) (G : P) :
    sqN (F * G) = ∑ k ∈ box m, (fac k : ℝ) * sqN (H F G k) := by
  have expn : F * G = ∑ a ∈ F.support, F.coeff a • up a G := by
    conv_lhs => rw [F.as_sum, sum_mul]
    simp [up, ← smul_mul_assoc, smul_monomial]
  have id : ip (F * G) (F * G) = ∑ k ∈ box m, (fac k : ℂ) * ip (H F G k) (H F G k) := by
    simp only [expn, H, map_sum, map_smul, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, mul_sum]
    rw [sum_comm, ← sum_comm_cycle]
    refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b _ ↦ ?_
    rw [adj, normal a b m (fun i ↦ degree_eq hf ha ▸ Finsupp.le_degree i a), map_sum, mul_sum,
      mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [map_smulₛₗ, ip_swap, adj, ← ip_swap]
    simp only [map_mul, map_natCast, Complex.conj_conj, Nat.cast_mul, smul_eq_mul]; ring
  simpa [Complex.re_sum] using congrArg Complex.re id

private lemma top_contraction {F : P} {m : ℕ} (hf : F.IsHomogeneous m) (G : P) {k : E}
    (hk : k ∈ F.support) : H F G k = conj (F.coeff k) • G := by
  rw [H, sum_eq_single_of_mem k hk]; · simp [bin, L_zero]
  intro a ha ak; have notle : ¬ k ≤ a := fun le ↦ (Finsupp.degree_strictMono (le.lt_of_ne' ak)).ne
    ((degree_eq hf hk).trans (degree_eq hf ha).symm)
  simp [bin_zero notle]

private lemma fischer_bound {F : P} {m : ℕ} (hf : F.IsHomogeneous m) (G : P) :
    sqN F * sqN G ≤ sqN (F * G) := by
  rw [decomposition hf, sqN_eq F, sum_mul]
  calc
    _ = ∑ k ∈ F.support, (fac k : ℝ) * sqN (H F G k) := by
      apply sum_congr rfl; intro k hk
      rw [top_contraction hf G hk, sqN_smul, Complex.norm_conj, mul_assoc]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
      simpa [box, Nat.lt_succ_iff, ← degree_eq hf hk] using fun i ↦ Finsupp.le_degree i k)
      (fun k _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sqN_nonneg _))

end BinaryBombieri

/-- **Squared Bombieri norm of a complex binary form.** A coefficient of $X^jY^k$ contributes
its squared modulus divided by $\binom{j+k}{j}$. On a homogeneous form the degree $j+k$ is fixed.

Source: J. M. Aldaz, A. Bravo and H. Render, *The apolar inner product and a Bombieri-type
inequality for polynomials*, J. Inequal. Appl. (2025), Paper No. 90,
[DOI](https://doi.org/10.1186/s13660-025-03343-1), read in
[arXiv:2403.10584v1](https://arxiv.org/pdf/2403.10584v1), §2, p. 2, following (2): the squared
norm of a monomial of exponent $\alpha$ is $\alpha!/|\alpha|!$. -/
@[expose] def binaryBombieriNormSq (F : MvPolynomial (Fin 2) ℂ) : ℝ :=
  ∑ a ∈ F.support, ‖F.coeff a‖ ^ 2 / ((a 0 + a 1).choose (a 0) : ℝ)

open BinaryBombieri in
private lemma fischer_normalization {F : MvPolynomial (Fin 2) ℂ} {m : ℕ} (hf : F.IsHomogeneous m) :
    sqN F = m.factorial * binaryBombieriNormSq F := by
  rw [sqN_eq, binaryBombieriNormSq, mul_sum]; apply sum_congr rfl; intro a ha
  have hd := degree_eq hf ha
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
  rw [← hd, ← Nat.add_choose_mul_factorial_mul_factorial, Nat.choose_symm_add, fac,
    Fin.prod_univ_two]
  have := (Nat.choose_pos (Nat.le_add_left (a 1) (a 0))).ne'
  push_cast; field_simp

open BinaryBombieri in
/-- **Bombieri's product inequality for binary forms.** For homogeneous complex binary forms
$F,G$ of degrees $m,n$, the product of their squared Bombieri norms is at most
$\binom{m+n}{m}$ times the squared Bombieri norm of $FG$. The bound includes zero and constant
forms. The binomial coefficient cannot be reduced: the forms $X^m$ and $Y^n$ attain equality.

Source: J. M. Aldaz, A. Bravo and H. Render, *The apolar inner product and a Bombieri-type
inequality for polynomials*, J. Inequal. Appl. (2025), Paper No. 90,
[DOI](https://doi.org/10.1186/s13660-025-03343-1), read in
[arXiv:2403.10584v1](https://arxiv.org/pdf/2403.10584v1), §1, p. 1, immediately before (1),
for the classical homogeneous inequality in apolar norm (including Beauzamy–Bombieri–Enflo–
Montgomery [3] among the references), and §2, p. 2, for the Bombieri normalization. This is its
squared binary specialization. -/
theorem bombieri_binary_product {m n : ℕ} {F G : MvPolynomial (Fin 2) ℂ}
    (hf : F.IsHomogeneous m) (hg : G.IsHomogeneous n) :
    binaryBombieriNormSq F * binaryBombieriNormSq G ≤
      ((m + n).choose m : ℝ) * binaryBombieriNormSq (F * G) := by
  have h := fischer_bound hf G
  rw [fischer_normalization hf, fischer_normalization hg, fischer_normalization (hf.mul hg)] at h
  have fac : ((m + n).choose m : ℝ) * m.factorial * n.factorial = (m + n).factorial := by
    have e := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
    rw [Nat.add_sub_cancel_left] at e; exact_mod_cast e
  apply le_of_mul_le_mul_left (a := (m.factorial : ℝ) * n.factorial) _ (by positivity)
  rw [← fac] at h; linarith

/-- **Sharpness for disjoint pure powers.** For $X^m$ and $Y^n$ the two sides of the binary
Bombieri product inequality are equal, for every pair of degrees $m,n$.

Source: J. M. Aldaz, A. Bravo and H. Render, *The apolar inner product and a Bombieri-type
inequality for polynomials*, J. Inequal. Appl. (2025), Paper No. 90,
[DOI](https://doi.org/10.1186/s13660-025-03343-1), read in
[arXiv:2403.10584v1](https://arxiv.org/pdf/2403.10584v1), §4, Theorem 8, p. 6, for equality
when the factors use disjoint variables (Reznick [14] as attributed, not read). This is the case
$P=X^m$, $Q=Y^n$ with $T$ the identity, in the Bombieri normalization. -/
theorem bombieri_binary_product_pure_powers (m n : ℕ) :
    let F := (X 0 : MvPolynomial (Fin 2) ℂ) ^ m; let G := (X 1 : MvPolynomial (Fin 2) ℂ) ^ n
    binaryBombieriNormSq F * binaryBombieriNormSq G =
      ((m + n).choose m : ℝ) * binaryBombieriNormSq (F * G) := by
  have mono (s : Fin 2 →₀ ℕ) : binaryBombieriNormSq (monomial s (1 : ℂ)) =
      1 / ((s 0 + s 1).choose (s 0) : ℝ) := by simp [binaryBombieriNormSq, support_monomial]
  dsimp only
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, mono, mono, mono]
  simp [Nat.choose_pos (Nat.le_add_right m n) |>.ne']

end MvPolynomial
