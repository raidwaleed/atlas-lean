/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.LinearCombination

/-!
# Symmetries of simple Shamsuddin derivations

Let `K` be a commutative ring and let `a i` and `b i` be polynomials in `K[X]`. The Shamsuddin
derivation with these coefficients is the `K`-linear derivation `d` of the polynomial ring in the
variables `X` and `Y i` with `d X = 1` and `d (Y i) = a i * Y i + b i`. The polynomial ring is
`MvPolynomial (Option σ) K` here: `X` is the variable `none` and `Y i` is the variable `some i`.

If `K` is a field of characteristic zero, there are finitely many `Y i`, at least one, and `d` is
simple, then every automorphism of the `K`-algebra that commutes with `d` is the identity.

## Main definitions

* `Derivation.IsSimple`: the only ideals that a simple derivation maps into themselves are the
  zero ideal and the whole ring.
* `MvPolynomial.shamsuddinDerivation`: the Shamsuddin derivation with given coefficients.

## Main results

* `MvPolynomial.shamsuddinDerivation_isotropy_tfae`: the coordinate equations for the automorphisms
  that commute with a Shamsuddin derivation.
* `MvPolynomial.derivative_ne_and_natDegree_pos_of_isSimple_shamsuddinDerivation`: a block of equal
  coefficients of a simple Shamsuddin derivation admits no polynomial solution.
* `MvPolynomial.map_X_of_isSimple_shamsuddinDerivation`: an automorphism that commutes with a simple
  Shamsuddin derivation fixes `X` and preserves the blocks of equal coefficients.
* `MvPolynomial.eq_refl_of_isSimple_shamsuddinDerivation`: such an automorphism is the identity.

## References

* [L. N. Bertoncello and D. Levcovitz, *On the isotropy group of a simple
  derivation*][bertoncello2020isotropy]
-/

@[expose] public section

open Polynomial (derivative)
open scoped Polynomial

/-- **Simple derivation.** A derivation `d` of a commutative semiring `A` with values in `A` is
simple if the only ideals `I` of `A` with `d f ∈ I` for every `f ∈ I` are the zero ideal and `A`
itself. The condition concerns all ideals, not just principal ideals.

Source: [L. N. Bertoncello and D. Levcovitz, *On the isotropy group of a simple derivation*
(definitions, pp. 1–2 of arXiv:1608.04027v1)][bertoncello2020isotropy] (not read; unverified). -/
def Derivation.IsSimple {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (d : Derivation R A A) : Prop :=
  ∀ I : Ideal A, (∀ f ∈ I, d f ∈ I) → I = ⊥ ∨ I = ⊤

namespace MvPolynomial

variable {K σ : Type*}

/-- **Shamsuddin derivation.** Let `a i` and `b i` be polynomials in one variable over a commutative
semiring `K`, for `i` in a type `σ`. The Shamsuddin derivation with these coefficients is the
`K`-linear derivation `d` of the polynomial ring over `K` in the variables `X` and `Y i`, `i : σ`,
that is determined by `d X = 1` and `d (Y i) = a i (X) * Y i + b i (X)`. The `a i` need not be
pairwise distinct. In Lean, the ring is `MvPolynomial (Option σ) K`, with `X = X none` and
`Y i = X (some i)`, and `Polynomial.aeval (X none) (a i)` is the polynomial `a i` in the variable
`X`.

Source: [L. N. Bertoncello and D. Levcovitz, *On the isotropy group of a simple derivation*
(definitions, pp. 1–2 of arXiv:1608.04027v1)][bertoncello2020isotropy] (not read; unverified). -/
noncomputable def shamsuddinDerivation [CommSemiring K] (a b : σ → K[X]) :
    Derivation K (MvPolynomial (Option σ) K) (MvPolynomial (Option σ) K) :=
  mkDerivation K fun
    | none => 1
    | some i => Polynomial.aeval (X none) (a i) * X (some i) + Polynomial.aeval (X none) (b i)

section values
variable [CommSemiring K] (a b : σ → K[X])

private theorem sham_none : shamsuddinDerivation a b (X none) = 1 := by
  rw [shamsuddinDerivation, mkDerivation_X]

private theorem sham_some (i : σ) : shamsuddinDerivation a b (X (some i)) =
    Polynomial.aeval (X none) (a i) * X (some i) + Polynomial.aeval (X none) (b i) := by
  rw [shamsuddinDerivation, mkDerivation_X]

private theorem sham_aeval (u : K[X]) : shamsuddinDerivation a b (Polynomial.aeval (X none) u) =
    Polynomial.aeval (X none) (derivative u) := by
  rw [Derivation.map_aeval, sham_none, smul_eq_mul, mul_one]

end values

/-- **Coordinate equations for the isotropy group of a Shamsuddin derivation.** Let `d` be the
Shamsuddin derivation with coefficients `a i` and `b i` over a commutative ring `K`, and let `ρ` be
an automorphism of the `K`-algebra of polynomials in `X` and the `Y i`. The following conditions
are equivalent.

1. `ρ ∘ d ∘ ρ⁻¹ = d`, that is, `ρ` lies in the isotropy group of `d`, its stabilizer for the action
   of the automorphisms on the derivations by conjugation.
2. `ρ ∘ d = d ∘ ρ`.
3. `d (ρ X) = 1`, and `d (ρ (Y i)) = a i (ρ X) * ρ (Y i) + b i (ρ X)` for every `i`. -/
theorem shamsuddinDerivation_isotropy_tfae [CommRing K] (a b : σ → K[X])
    (ρ : MvPolynomial (Option σ) K ≃ₐ[K] MvPolynomial (Option σ) K) :
    List.TFAE [∀ f, ρ (shamsuddinDerivation a b (ρ.symm f)) = shamsuddinDerivation a b f,
      ∀ f, ρ (shamsuddinDerivation a b f) = shamsuddinDerivation a b (ρ f),
      shamsuddinDerivation a b (ρ (X none)) = 1 ∧
        ∀ i, shamsuddinDerivation a b (ρ (X (some i))) =
          Polynomial.aeval (ρ (X none)) (a i) * ρ (X (some i)) +
            Polynomial.aeval (ρ (X none)) (b i)] := by
  have hC (f : K[X]) : ρ (Polynomial.aeval (X none) f) = Polynomial.aeval (ρ (X none)) f :=
    (Polynomial.aeval_algHom_apply ρ (X none) f).symm
  tfae_have 1 → 2 := fun h f => by simpa using h (ρ f)
  tfae_have 2 → 1 := fun h f => by rw [h, ρ.apply_symm_apply]
  tfae_have 2 → 3 := fun h => ⟨by rw [← h, sham_none, map_one], fun i => by
    rw [← h, sham_some, map_add, map_mul, hC, hC]⟩
  tfae_have 3 → 2 := by
    rintro ⟨h1, h2⟩ f
    -- the conjugate `ρ⁻¹ d ρ` is a derivation with the same values on the variables
    let D : Derivation K (MvPolynomial (Option σ) K) (MvPolynomial (Option σ) K) :=
      Derivation.mk' (ρ.symm.toLinearMap ∘ₗ
        (shamsuddinDerivation a b : MvPolynomial (Option σ) K →ₗ[K] _) ∘ₗ ρ.toLinearMap)
        fun p q => by simp
    have hD (p) : D p = ρ.symm (shamsuddinDerivation a b (ρ p)) := rfl
    have h : D = shamsuddinDerivation a b := by
      refine derivation_ext fun o => ?_
      cases o with
      | none => rw [hD, h1, map_one, sham_none]
      | some i =>
        rw [hD, h2, map_add, map_mul, ← hC, ← hC, ρ.symm_apply_apply, ρ.symm_apply_apply,
          ρ.symm_apply_apply, sham_some]
    have h3 : ρ.symm (shamsuddinDerivation a b (ρ f)) = shamsuddinDerivation a b f := by
      rw [← hD, h]
    rw [← h3, ρ.apply_symm_apply]
  tfae_finish

section field
variable [Field K] {a b : σ → K[X]}

/-- For a simple derivation, `d F = G F` forces `F` to be constant. -/
private theorem eq_C_of_apply_eq_mul {d : Derivation K (MvPolynomial (Option σ) K)
    (MvPolynomial (Option σ) K)} (hd : d.IsSimple) {F G : MvPolynomial (Option σ) K}
    (h : d F = G * F) : ∃ k : K, F = C k := by
  have hst : ∀ f ∈ Ideal.span {F}, d f ∈ Ideal.span {F} := by
    intro f hf
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    rw [Derivation.leibniz, h, smul_eq_mul, smul_eq_mul]
    exact Ideal.mem_span_singleton'.2 ⟨c * G + d c, by ring⟩
  rcases hd _ hst with h1 | h1
  · exact ⟨0, by rw [Ideal.span_singleton_eq_bot.1 h1, map_zero]⟩
  · obtain ⟨k, -, hk⟩ := isUnit_iff_eq_C_of_isReduced.1 (Ideal.span_singleton_eq_top.1 h1)
    exact ⟨k, hk⟩

private theorem pderiv_aeval (j : σ) (u : K[X]) :
    pderiv (some j) (Polynomial.aeval (X none) u : MvPolynomial (Option σ) K) = 0 := by
  rw [Derivation.map_aeval, pderiv_X_of_ne (Option.some_ne_none j).symm, smul_zero]

/-- Moving `∂/∂Y_j` past the derivation. -/
private theorem pderiv_sham (j : σ) (F : MvPolynomial (Option σ) K) :
    pderiv (some j) (shamsuddinDerivation a b F) =
      shamsuddinDerivation a b (pderiv (some j) F) +
        Polynomial.aeval (X none) (a j) * pderiv (some j) F := by
  classical
  have h : ⁅(pderiv (some j) : Derivation K (MvPolynomial (Option σ) K) _),
        shamsuddinDerivation a b⁆ =
      (Polynomial.aeval (X none) (a j) : MvPolynomial (Option σ) K) • pderiv (some j) := by
    refine derivation_ext fun o => ?_
    rw [Derivation.commutator_apply, smul_apply]
    cases o with
    | none =>
      rw [sham_none, pderiv_X_of_ne (Option.some_ne_none j).symm, map_zero, smul_zero, sub_zero]
      exact Derivation.map_one_eq_zero _
    | some i =>
      rw [sham_some, map_add, pderiv_aeval, add_zero, Derivation.leibniz, pderiv_aeval, smul_zero,
        add_zero, pderiv_X]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
  have h1 := congrArg (fun D => D F) h
  simp only [Derivation.commutator_apply, smul_apply, smul_eq_mul] at h1
  rw [← h1]; ring

/-- In characteristic zero, a polynomial whose derivatives in the `Y_j` vanish is a polynomial
in `X`. -/
private theorem exists_eq_aeval [CharZero K] {F : MvPolynomial (Option σ) K}
    (h : ∀ j, pderiv (some j) F = 0) : ∃ u : K[X], F = Polynomial.aeval (X none) u := by
  classical
  have hF : F ∈ supported K {none} := by
    rw [mem_supported]
    intro o ho
    cases o with
    | none => rfl
    | some j =>
      exfalso
      obtain ⟨m, hm, hj⟩ := (mem_vars_iff_mem_support (some j)).1 ho
      have hj' : m (some j) ≠ 0 := Finsupp.mem_support_iff.1 hj
      have h1 := congrArg (fun G : MvPolynomial (Option σ) K =>
        G.coeff (m - Finsupp.single (some j) 1)) (h j)
      simp only [coeff_pderiv] at h1
      rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj'))] at h1
      have h2 : (((m - Finsupp.single (some j) 1 : Option σ →₀ ℕ) (some j) : K) + 1) ≠ 0 := by
        have h3 := Nat.succ_ne_zero ((m - (Finsupp.single (some j) 1 : Option σ →₀ ℕ)) (some j))
        exact_mod_cast h3
      exact mem_support_iff.1 hm ((mul_eq_zero.1 h1).resolve_right h2)
  rw [supported_eq_adjoin_X, Set.image_singleton, Algebra.adjoin_singleton_eq_range_aeval] at hF
  obtain ⟨u, hu⟩ := hF
  exact ⟨u, hu.symm⟩

private theorem aeval_injective :
    Function.Injective (Polynomial.aeval (R := K) (X none : MvPolynomial (Option σ) K)) := by
  refine Function.LeftInverse.injective (g := aeval fun _ => (Polynomial.X : K[X])) fun u => ?_
  have h : (aeval fun _ : Option σ => (Polynomial.X : K[X])).comp
      (Polynomial.aeval (X none : MvPolynomial (Option σ) K)) = AlgHom.id K K[X] := by
    ext; simp
  exact congrArg (fun g => g u) h

/-- The derivation of a combination of the `Y_j` in one block of equal coefficients. -/
private theorem sham_sum [Fintype σ] {A : K[X]} {c : σ → K} (hA : ∀ j, c j ≠ 0 → a j = A) :
    shamsuddinDerivation a b (∑ j, C (c j) * X (some j)) =
      Polynomial.aeval (X none) A * (∑ j, C (c j) * X (some j)) +
        Polynomial.aeval (X none) (∑ j, Polynomial.C (c j) * b j) := by
  rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, sham_some, derivation_C, smul_zero, add_zero, smul_eq_mul, map_mul,
    Polynomial.aeval_C, algebraMap_eq]
  by_cases h0 : c j = 0
  · simp [h0]
  · rw [hA j h0]; ring

/-- The reason for the obstruction: a solution `u` would make `∑ c_j Y_j - u(X)` generate a stable
ideal. -/
private theorem derivative_ne [Fintype σ] (hd : (shamsuddinDerivation a b).IsSimple) (A : K[X])
    {c : σ → K} (hc : c ≠ 0) (hA : ∀ j, c j ≠ 0 → a j = A) (u : K[X]) :
    derivative u ≠ A * u + ∑ j, Polynomial.C (c j) * b j := by
  classical
  intro hu
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
  set F : MvPolynomial (Option σ) K :=
    ∑ i, C (c i) * X (some i) - Polynomial.aeval (X none) u with hF
  have hdF : shamsuddinDerivation a b F = Polynomial.aeval (X none) A * F := by
    rw [hF, map_sub, sham_sum hA, sham_aeval, hu, map_add, map_mul]
    ring
  obtain ⟨k, hk⟩ := eq_C_of_apply_eq_mul hd hdF
  have h2 : pderiv (some j) F = C (c j) := by
    rw [hF, map_sub, pderiv_aeval, sub_zero, map_sum, Finset.sum_eq_single j]
    · rw [Derivation.leibniz, pderiv_C, pderiv_X_self]; simp
    · intro i _ hij
      rw [Derivation.leibniz, pderiv_C, pderiv_X_of_ne (by simpa using hij)]; simp
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hk, pderiv_C] at h2
  exact hj (C_injective (Option σ) K (by rw [← h2, Pi.zero_apply, map_zero]))

/-- In characteristic zero, `u' = k u + B` has a polynomial solution for every constant `k`. -/
private theorem exists_derivative_eq [CharZero K] (k : K) (n : ℕ) :
    ∀ B : K[X], B.natDegree ≤ n → ∃ u : K[X], derivative u = Polynomial.C k * u + B := by
  rcases eq_or_ne k 0 with rfl | hk
  · intro B hB
    clear hB
    induction B using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨u, hu⟩ := hp
      obtain ⟨v, hv⟩ := hq
      exact ⟨u + v, by rw [map_add, hu, hv]; ring⟩
    | monomial m c =>
      refine ⟨Polynomial.monomial (m + 1) (c / (m + 1)), ?_⟩
      have : ((m : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [Polynomial.derivative_monomial, map_zero, zero_mul, zero_add, Nat.add_sub_cancel]
      congr 1
      push_cast
      exact div_mul_cancel₀ c this
  · have h1 : (Polynomial.C k * Polynomial.C k⁻¹ : K[X]) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hk, map_one]
    induction n with
    | zero =>
      intro B hB
      refine ⟨-(Polynomial.C k⁻¹ * B), ?_⟩
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hB), ← map_mul, ← map_neg,
        Polynomial.derivative_C, map_neg, map_mul]
      linear_combination Polynomial.C (B.coeff 0) * h1
    | succ n ih =>
      intro B hB
      obtain ⟨v, hv⟩ := ih (Polynomial.C k⁻¹ * derivative B)
        ((Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_derivative_le B).trans (by omega)))
      refine ⟨v - Polynomial.C k⁻¹ * B, ?_⟩
      rw [map_sub, hv, Polynomial.derivative_C_mul]
      linear_combination B * h1

/-- **A polynomial obstruction in each block of equal coefficients.** Let `K` be a field of
characteristic zero, and let the Shamsuddin derivation with coefficients `a i` and `b i`, for
finitely many `i`, be simple. For every `i` and every nonzero vector `c` over `K` whose entries
`c j` are zero whenever `a j ≠ a i`, no polynomial `u` in `K[X]` satisfies
`u' = a i * u + ∑ j, c j * b j`. Moreover, every `a i` is nonconstant. -/
theorem derivative_ne_and_natDegree_pos_of_isSimple_shamsuddinDerivation [Fintype σ] [CharZero K]
    (hd : (shamsuddinDerivation a b).IsSimple) (i : σ) :
    (∀ c : σ → K, c ≠ 0 → (∀ j, a j ≠ a i → c j = 0) → ∀ u : K[X],
        derivative u ≠ a i * u + ∑ j, Polynomial.C (c j) * b j) ∧ 0 < (a i).natDegree := by
  classical
  refine ⟨fun c hc hB u => derivative_ne hd (a i) hc (fun j hj => ?_) u, ?_⟩
  · by_contra h
    exact hj (hB j h)
  · by_contra h0
    have h := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
    obtain ⟨u, hu⟩ := exists_derivative_eq ((a i).coeff 0) _ (b i) le_rfl
    refine derivative_ne hd (a i) (c := Pi.single i 1) (by simp) (fun j hj => ?_) u ?_
    · rcases eq_or_ne j i with rfl | hji
      · rfl
      · simp [hji] at hj
    · rw [hu, ← h, Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp)]
      simp

/-- A polynomial over a field of characteristic zero with a nonzero period is constant. -/
private theorem natDegree_eq_zero_of_comp_eq [CharZero K] {f : K[X]} {t : K} (ht : t ≠ 0)
    (h : f.comp (Polynomial.X + Polynomial.C t) = f) : f.natDegree = 0 := by
  have h1 (n : ℕ) : f.eval (n * t) = f.eval 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := congrArg (Polynomial.eval ((n : K) * t)) h
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h2
      rw [← ih, ← h2]
      congr 1
      push_cast
      ring
  have h2 : f = Polynomial.C (f.eval 0) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono (s := Set.range fun n : ℕ => (n : K) * t) ?_
      (Set.infinite_range_of_injective fun m n hmn => ?_)
    · rintro _ ⟨n, rfl⟩
      simpa only [Set.mem_ofPred_eq, Polynomial.eval_C] using h1 n
    · exact_mod_cast mul_right_cancel₀ ht hmn
  rw [h2, Polynomial.natDegree_C]

/-- The shape of a commuting automorphism, before the translation of `X` is excluded. -/
private theorem exists_shape [Fintype σ] [CharZero K] (hd : (shamsuddinDerivation a b).IsSimple)
    {ρ : MvPolynomial (Option σ) K ≃ₐ[K] MvPolynomial (Option σ) K}
    (hρ : ∀ f, ρ (shamsuddinDerivation a b f) = shamsuddinDerivation a b (ρ f)) {t : K}
    (ht : ρ (X none) = X none + C t) (i : σ) : ∃ (u : K[X]) (c : σ → K), c ≠ 0 ∧
      (∀ j, c j ≠ 0 → a j = (a i).comp (Polynomial.X + Polynomial.C t)) ∧
      ρ (X (some i)) = Polynomial.aeval (X none) u + ∑ j, C (c j) * X (some j) := by
  classical
  have hC (f : K[X]) : ρ (Polynomial.aeval (X none) f) =
      Polynomial.aeval (X none) (f.comp (Polynomial.X + Polynomial.C t)) := by
    rw [← Polynomial.aeval_algHom_apply, ht, Polynomial.aeval_comp]
    simp [algebraMap_eq]
  have hdQ : shamsuddinDerivation a b (ρ (X (some i))) =
      Polynomial.aeval (X none) ((a i).comp (Polynomial.X + Polynomial.C t)) * ρ (X (some i)) +
        Polynomial.aeval (X none) ((b i).comp (Polynomial.X + Polynomial.C t)) := by
    rw [← hρ, sham_some, map_add, map_mul, hC, hC]
  -- every derivative in the `Y_j` is a constant
  have hpart (j : σ) : ∃ e : K, pderiv (some j) (ρ (X (some i))) = C e ∧
      (e ≠ 0 → a j = (a i).comp (Polynomial.X + Polynomial.C t)) := by
    have h1 : shamsuddinDerivation a b (pderiv (some j) (ρ (X (some i)))) =
        Polynomial.aeval (X none) ((a i).comp (Polynomial.X + Polynomial.C t) - a j) *
          pderiv (some j) (ρ (X (some i))) := by
      have h2 := pderiv_sham (a := a) (b := b) j (ρ (X (some i)))
      rw [hdQ, map_add, pderiv_aeval, add_zero, Derivation.leibniz, pderiv_aeval, smul_zero,
        add_zero, smul_eq_mul] at h2
      rw [map_sub, sub_mul]
      linear_combination -h2
    obtain ⟨e, he⟩ := eq_C_of_apply_eq_mul hd h1
    refine ⟨e, he, fun h0 => ?_⟩
    rw [he, derivation_C, eq_comm] at h1
    have h3 := (mul_eq_zero.1 h1).resolve_right fun h' => h0 (C_eq_zero.1 h')
    exact (sub_eq_zero.1 (aeval_injective (by rw [h3, map_zero]))).symm
  choose c hc1 hc2 using hpart
  obtain ⟨u, hu⟩ := exists_eq_aeval (F := ρ (X (some i)) - ∑ j, C (c j) * X (some j)) fun j => by
    rw [map_sub, hc1, map_sum, Finset.sum_eq_single j]
    · rw [Derivation.leibniz, pderiv_C, pderiv_X_self]; simp
    · intro k _ hkj
      rw [Derivation.leibniz, pderiv_C, pderiv_X_of_ne (by simpa using hkj)]; simp
    · intro h; exact absurd (Finset.mem_univ j) h
  refine ⟨u, c, ?_, hc2, by rw [← hu]; ring⟩
  -- otherwise `Y_i` would be a polynomial in `X`
  rintro rfl
  have h1 : ρ (X (some i)) = Polynomial.aeval (X none) u := by rw [← hu]; simp
  have h2 : (X (some i) : MvPolynomial (Option σ) K) =
      Polynomial.aeval (X none) (u.comp (Polynomial.X - Polynomial.C t)) := by
    apply ρ.injective
    rw [h1, hC, Polynomial.comp_assoc]
    simp
  have h3 := congrArg (pderiv (some i)) h2
  rw [pderiv_X_self, pderiv_aeval] at h3
  exact one_ne_zero h3

/-- **A symmetry fixes the base variable and preserves the blocks of equal coefficients.** Let `K`
be a field of characteristic zero, and let the Shamsuddin derivation `d` with coefficients `a i` and
`b i`, for finitely many `i` and at least one, be simple. Let `ρ` be an automorphism of the
`K`-algebra of polynomials in `X` and the `Y i` that commutes with `d`. Then `ρ X = X`, and for
every `i` there are a polynomial `u` in `K[X]` and constants `c j`, not all zero and with `c j = 0`
whenever `a j ≠ a i`, such that `ρ (Y i) = u (X) + ∑ j, c j * Y j`. -/
theorem map_X_of_isSimple_shamsuddinDerivation [Fintype σ] [Nonempty σ] [CharZero K]
    (hd : (shamsuddinDerivation a b).IsSimple)
    {ρ : MvPolynomial (Option σ) K ≃ₐ[K] MvPolynomial (Option σ) K}
    (hρ : ∀ f, ρ (shamsuddinDerivation a b f) = shamsuddinDerivation a b (ρ f)) :
    ρ (X none) = X none ∧ ∀ i, ∃ (u : K[X]) (c : σ → K), c ≠ 0 ∧ (∀ j, a j ≠ a i → c j = 0) ∧
      ρ (X (some i)) = Polynomial.aeval (X none) u + ∑ j, C (c j) * X (some j) := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : K, ρ (X none) = X none + C t := by
    have h1 : shamsuddinDerivation a b (ρ (X none) - X none) = 0 * (ρ (X none) - X none) := by
      rw [map_sub, ← hρ, sham_none, map_one, sub_self, zero_mul]
    obtain ⟨t, ht⟩ := eq_C_of_apply_eq_mul hd h1
    exact ⟨t, by rw [← ht]; ring⟩
  have hshape := exists_shape hd hρ ht
  -- translation by `t` maps the finite set of the `a_i` into itself, so `t = 0`
  have ht0 : t = 0 := by
    by_contra hne
    have hτ (i : σ) : ∃ j, a j = (a i).comp (Polynomial.X + Polynomial.C t) := by
      obtain ⟨u, c, hc, h2, -⟩ := hshape i
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
      exact ⟨j, h2 j hj⟩
    choose τ hτ using hτ
    obtain ⟨i⟩ : Nonempty σ := inferInstance
    have horb (n : ℕ) : a (τ^[n] i) = (a i).comp (Polynomial.X + Polynomial.C (n * t)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', hτ, ih, Polynomial.comp_assoc]
        congr 1
        rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_assoc, ← map_add]
        congr 2
        push_cast
        ring
    obtain ⟨m, n, hmn, h⟩ : ∃ m n : ℕ, m < n ∧ τ^[m] i = τ^[n] i := by
      obtain ⟨m, n, hne', h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => τ^[n] i
      rcases lt_or_gt_of_ne hne' with h1 | h1
      · exact ⟨m, n, h1, h⟩
      · exact ⟨n, m, h1, h.symm⟩
    have h1 := (horb m).symm.trans ((congrArg a h).trans (horb n))
    have h2 : (a i).comp (Polynomial.X + Polynomial.C (((n : K) - m) * t)) = a i := by
      have h3 := congrArg (fun q : K[X] => q.comp (Polynomial.X - Polynomial.C ((m : K) * t))) h1
      simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        sub_add_cancel, Polynomial.comp_X] at h3
      rw [show (Polynomial.X + Polynomial.C (((n : K) - m) * t) : K[X]) =
        Polynomial.X - Polynomial.C ((m : K) * t) + Polynomial.C ((n : K) * t) by
          rw [sub_mul, map_sub]; ring]
      exact h3.symm
    have h4 : ((n : K) - m) * t ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast hmn.ne')) hne
    exact (derivative_ne_and_natDegree_pos_of_isSimple_shamsuddinDerivation hd i).2.ne'
      (natDegree_eq_zero_of_comp_eq h4 h2)
  subst ht0
  refine ⟨by rw [ht, map_zero, add_zero], fun i => ?_⟩
  obtain ⟨u, c, h1, h2, h3⟩ := hshape i
  refine ⟨u, c, h1, fun j hj => ?_, h3⟩
  by_contra h0
  exact hj (by rw [h2 j h0]; simp)

/-- **A simple Shamsuddin derivation has trivial stabilizer.** Let `K` be a field of characteristic
zero, and let the Shamsuddin derivation `d` with coefficients `a i` and `b i`, for finitely many `i`
and at least one, be simple. Then every automorphism of the `K`-algebra of polynomials in `X` and
the `Y i` that commutes with `d` is the identity.

Source: [L. N. Bertoncello and D. Levcovitz, *On the isotropy group of a simple derivation*
(Theorem 3.2, p. 4 of arXiv:1608.04027v1)][bertoncello2020isotropy] (not read; unverified). -/
theorem eq_refl_of_isSimple_shamsuddinDerivation [Finite σ] [Nonempty σ] [CharZero K]
    (hd : (shamsuddinDerivation a b).IsSimple)
    {ρ : MvPolynomial (Option σ) K ≃ₐ[K] MvPolynomial (Option σ) K}
    (hρ : ∀ f, ρ (shamsuddinDerivation a b f) = shamsuddinDerivation a b (ρ f)) :
    ρ = AlgEquiv.refl := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨hX, hY⟩ := map_X_of_isSimple_shamsuddinDerivation hd hρ
  have hC (f : K[X]) : ρ (Polynomial.aeval (X none) f) = Polynomial.aeval (X none) f := by
    rw [← Polynomial.aeval_algHom_apply, hX]
  have hYi (i : σ) : ρ (X (some i)) = X (some i) := by
    obtain ⟨u, c, -, hB, hi⟩ := hY i
    have hcoef (j : σ) (h : c j ≠ 0) : a j = a i := by
      by_contra h'
      exact h (hB j h')
    -- comparing `ρ (d Y_i)` with `d (ρ Y_i)`
    have h1 : derivative u = a i * u + ∑ j, Polynomial.C ((Pi.single i 1 - c : σ → K) j) * b j := by
      have h2 := hρ (X (some i))
      rw [sham_some, map_add, map_mul, hC, hC, hi, map_add, sham_aeval, sham_sum hcoef] at h2
      have h3 : derivative u = a i * u + b i - ∑ j, Polynomial.C (c j) * b j := by
        apply aeval_injective (σ := σ)
        rw [map_sub, map_add, map_mul]
        linear_combination -h2
      have h4 : ∑ j, Polynomial.C ((Pi.single i 1 : σ → K) j) * b j = b i := by
        rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp)]
        simp
      simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [h3, h4]
      ring
    have h2 : c = Pi.single i 1 := by
      by_contra h
      refine derivative_ne hd (a i) (c := Pi.single i 1 - c)
        (fun h' => h (sub_eq_zero.1 h').symm) (fun j hj => ?_) u h1
      rcases eq_or_ne j i with rfl | hji
      · rfl
      · exact hcoef j (by simpa [hji] using hj)
    subst h2
    have h3 : u = 0 := by
      by_contra hu
      have ha := (derivative_ne_and_natDegree_pos_of_isSimple_shamsuddinDerivation hd i).2
      have h4 : derivative u = a i * u := by simpa using h1
      have h5 := congrArg Polynomial.natDegree h4
      rw [Polynomial.natDegree_mul (Polynomial.ne_zero_of_natDegree_gt ha) hu] at h5
      have h6 := Polynomial.natDegree_derivative_le u
      omega
    rw [hi, h3, map_zero, zero_add, Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp)]
    simp
  refine AlgEquiv.ext fun f => ?_
  have h : (ρ : MvPolynomial (Option σ) K →ₐ[K] MvPolynomial (Option σ) K) = AlgHom.id K _ := by
    refine algHom_ext fun o => ?_
    cases o with
    | none => exact hX
    | some i => exact hYi i
  exact congrArg (fun g => g f) h
end field
end MvPolynomial
