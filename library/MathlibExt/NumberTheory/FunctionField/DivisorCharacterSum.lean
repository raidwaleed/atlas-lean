/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.ResidueSpectrum
public import MathlibExt.NumberTheory.BFreeDirichletConvolutionFqTBFreeDivisorSumOneIsBigO

/-!
# Character sums of the divisor function on monic polynomials

Group products of monic polynomials by their value. This identifies the summatory
character twist with a partial sum of coefficients of a power of the generating polynomial.
-/

open Polynomial Finset

namespace MetaMathlibExt

open FiniteFieldLine PolynomialCharacter

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma agree_pow (p q : ℂ[X]) (N : ℕ) (he : ∀ j ≤ N, p.coeff j = q.coeff j)
    (h : ℕ) : ∀ j ≤ N, (p ^ h).coeff j = (q ^ h).coeff j := by
  induction h with
  | zero => simp
  | succ h ih =>
    intro j hj
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine sum_congr rfl fun ⟨a, b⟩ hab => ?_
    have : a + b = j := mem_antidiagonal.mp hab
    exact congrArg₂ (· * ·) (ih a (by omega)) (he b (by omega))

omit [Fintype F] in
private lemma tuple_card (h N : ℕ) (A : Finset F[X])
    (ha : ∀ f, f ∈ A ↔ f.Monic ∧ f.natDegree ≤ N) {f : F[X]} (hf : f ∈ A) :
    #{v ∈ Fintype.piFinset (fun _ : Fin h => A) | ∏ i, v i = f} = monicDivisorCount h f := by
  let B := (Fintype.piFinset (fun _ : Fin h => A)).filter fun v => ∏ i, v i = f
  have he : (B : Set (Fin h → F[X])) =
      {v | (∀ i, (v i).Monic) ∧ ∏ i, v i = f} := by
    ext v
    simp only [B, mem_coe, mem_filter, Fintype.mem_piFinset, ha, Set.mem_ofPred_eq]
    refine ⟨fun hw => ⟨fun i => (hw.1 i).1, hw.2⟩, fun hw => ⟨fun i => ⟨hw.1 i, ?_⟩, hw.2⟩⟩
    obtain ⟨hm, hd⟩ := (ha f).mp hf
    exact (natDegree_le_of_dvd ((dvd_prod_of_mem v (mem_univ i)).trans (dvd_of_eq hw.2))
      hm.ne_zero).trans hd
  change B.card = Nat.card {v : Fin h → F[X] // (∀ i, (v i).Monic) ∧ ∏ i, v i = f}
  exact (Set.ncard_coe_finset B).symm.trans (congrArg Set.ncard he)

omit [Fintype F] [DecidableEq F] in
private lemma sum_tuples (w : F[X] →* ℂ) (h N : ℕ) (A : Finset F[X])
    (ha : ∀ f, f ∈ A ↔ f.Monic ∧ f.natDegree ≤ N) :
    ∑ f ∈ A, w f * (monicDivisorCount h f : ℂ) = ∑ j ∈ range (N + 1),
      ((∑ f ∈ A, C (w f) * X ^ f.natDegree) ^ h).coeff j := by
  classical
  let B := Fintype.piFinset (fun _ : Fin h => A)
  let P (v : Fin h → F[X]) := ∏ i, v i
  have hm (v) (hv : v ∈ B) : ∀ i, (v i).Monic :=
    fun i => ((ha _).mp (Fintype.mem_piFinset.mp hv i)).1
  have he (v) (hv : v ∈ B) : ∏ i, (C (w (v i)) * X ^ (v i).natDegree) =
      C (w (P v)) * X ^ (P v).natDegree := by
    unfold P
    rw [prod_mul_distrib, ← map_prod, ← map_prod, prod_pow_eq_pow_sum,
      natDegree_prod_of_monic _ _ (fun i _ => hm v hv i)]
  rw [Finset.sum_pow', show (Fintype.piFinset fun _ : Fin h => A) = B from rfl]
  simp only [finsetSum_coeff]
  rw [sum_comm]
  calc
    _ = ∑ f ∈ A, ∑ v ∈ B with P v = f, w (P v) := by
      refine sum_congr rfl fun f hf => ?_
      rw [← tuple_card h N A ha hf, mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun v hv => congrArg w (mem_filter.mp hv).2.symm
    _ = ∑ v ∈ B, if P v ∈ A then w (P v) else 0 := by
      simp only [sum_filter]
      rw [sum_comm]
      simp
    _ = _ := by
      refine sum_congr rfl fun v hv => ?_
      have hmon : (P v).Monic := monic_prod_of_monic _ _ fun i _ => hm v hv i
      simp only [he v hv, coeff_C_mul_X_pow, sum_ite_eq', mem_range, ha, hmon, true_and,
        Nat.lt_succ_iff]

/-- For a multiplicative weight on polynomials over a finite field whose sums in each
monic degree are the coefficients of `L`, the sum through degree `N` weighted also by
the ordered `h`-fold divisor count is the sum through degree `N` of the coefficients of `L^h`. -/
public theorem monicDivisorCount_sum_eq_coeff_sum (w : F[X] →* ℂ) (L : ℂ[X])
    (hL : ∀ j, L.coeff j = sliceSum w j) (h N : ℕ) :
    ∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f.natDegree ≤ N}, w f * (monicDivisorCount h f : ℂ) =
      ∑ j ∈ range (N + 1), (L ^ h).coeff j := by
  classical
  let A := (finite_monics (F := F) N).toFinset
  have ha (f : F[X]) : f ∈ A ↔ f.Monic ∧ f.natDegree ≤ N := Set.Finite.mem_toFinset _
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_monics N), sum_tuples w h N A ha]
  have he (j : ℕ) (hj : j ≤ N) : (∑ f ∈ A, C (w f) * X ^ f.natDegree).coeff j = L.coeff j := by
    have hf : A.filter (fun f => j = f.natDegree) = fixedDegreeMonic F j := by
      ext f
      rw [mem_filter, ha, mem_fixedDegreeMonic]
      grind
    rw [hL, sliceSum, ← hf, sum_filter, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
  exact sum_congr rfl fun j hj => agree_pow _ _ N he h j (mem_range_succ_iff.mp hj)

private lemma linear_factor_le (p : ℂ[X]) (z : ℂ) (N : ℕ) :
    (∑ i ∈ range (N + 1), ‖((1 - C z * X) * p).coeff i‖) ≤
      (1 + ‖z‖) * ∑ i ∈ range (N + 1), ‖p.coeff i‖ := by
  rw [sub_mul, one_mul, mul_assoc, add_mul, one_mul, mul_sum]
  refine (sum_le_sum (g := fun i => ‖p.coeff i‖ + ‖(C z * (X * p)).coeff i‖)
    fun i _ => by rw [coeff_sub]; exact norm_sub_le _ _).trans ?_
  rw [sum_add_distrib]
  apply add_le_add_right
  rw [sum_range_succ', coeff_C_mul, coeff_X_mul_zero, mul_zero, norm_zero, add_zero]
  simp only [coeff_C_mul, coeff_X_mul, norm_mul]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N)) fun i _ _ => by positivity

private lemma factors_le (p : ℂ[X]) (s : Multiset ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ z ∈ s, ‖z‖ ≤ r) (N : ℕ) :
    (∑ i ∈ range (N + 1), ‖((s.map fun z => 1 - C z * X).prod * p).coeff i‖) ≤
      (1 + r) ^ s.card * ∑ i ∈ range (N + 1), ‖p.coeff i‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_assoc, Multiset.card_cons, pow_succ', mul_assoc]
    exact (linear_factor_le _ z N).trans
      (mul_le_mul (add_le_add_right (hs z (by simp)) _)
        (ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))) (by positivity) (by positivity))

private lemma power_sum_le (s : Multiset ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ z ∈ s, ‖z‖ ≤ r) (h N : ℕ) :
    ‖∑ i ∈ range (N + 1), (((s.map fun z => 1 - C z * X).prod) ^ h).coeff i‖ ≤
      (1 + r) ^ (h * s.card) := by
  refine (norm_sum_le _ _).trans ?_
  induction h with
  | zero => simp [coeff_one, apply_ite norm]
  | succ h ih =>
    rw [pow_succ', Nat.succ_mul, pow_add, mul_comm (_ ^ (h * s.card))]
    exact (factors_le _ s r hr hs N).trans (mul_le_mul_of_nonneg_left ih (by positivity))

/-- **Character sums of the $h$-divisor function over monic polynomials.** Let $F$ be a finite
field with $q$ elements, let $m \in F[T]$ be monic, and let $\chi$ be a non-principal Dirichlet
character modulo $m$: a multiplicative character of $F[T]/(m)$, vanishing off the units, other
than the principal one, evaluated at $f \in F[T]$ through the class of $f$ modulo $m$. Let
$h \ge 1$ be a natural number and let $d_h$ be the $h$-divisor function, so that $d_h(f)$ is the
number of $h$-tuples of monic polynomials with product $f$. Then for every natural number $N$,

$$\left| \sum_{f \text{ monic},\ \deg f \le N} \chi(f) \, d_h(f) \right| \le
(\sqrt{q} + 1)^{h (\deg m - 1)}.$$

Source: Habib Jaber and Matilde Lalín, *Dirichlet Convolutions and Divisor Problems over B-Free
Polynomials over Function Fields*, INTEGERS 26 (2026), Article A80, Proposition 5
(`integers-2026-A80-prop-5`); `χ^{(h)}` as in eq. (8). -/
public theorem norm_sum_mulChar_divisorCount_le {F : Type*} [Field F] [Fintype F]
    {m : F[X]} (hm : m.Monic) (χ : MulChar (F[X] ⧸ Ideal.span {m}) ℂ) (hχ : χ ≠ 1) {h : ℕ}
    (hh : 1 ≤ h) (N : ℕ) :
    ‖∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f.natDegree ≤ N},
        χ (Ideal.Quotient.mk (Ideal.span {m}) f) * (monicDivisorCount h f : ℂ)‖ ≤
      (Real.sqrt (Fintype.card F) + 1) ^ (h * (m.natDegree - 1)) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
  obtain ⟨s, hs, hb, hc, _⟩ := character_spectrum hm χ hχ
  change ‖∑ᶠ f ∈ {f : F[X] | f.Monic ∧ f.natDegree ≤ N},
    residueWeight χ f * (monicDivisorCount (k + 1) f : ℂ)‖ ≤ _
  rw [monicDivisorCount_sum_eq_coeff_sum _ _ hc, add_comm (Real.sqrt _)]
  exact (power_sum_le s _ (Real.sqrt_nonneg _) hb _ _).trans
    (pow_le_pow_right₀ (by simp) (Nat.mul_le_mul_left _ hs))

end MetaMathlibExt
