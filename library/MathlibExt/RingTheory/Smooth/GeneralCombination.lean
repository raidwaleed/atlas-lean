/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Smooth.Basic
import MathlibExt.RingTheory.Smooth.GenericSmoothness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# Smooth quotients by a general linear combination

Let `A` be a smooth algebra over a field `k` of characteristic zero, and `f₁, …, fₙ` elements of `A`
which generate the unit ideal. Then the quotient of `A` by `∑ cᵢ fᵢ` is smooth over `k` for all `c`
in `kⁿ` outside of the zeros of a nonzero polynomial (`exists_forall_smooth_quotient_sum_smul`).
This is Bertini's theorem for the linear system which the `fᵢ` span on an affine scheme.

* The quotient of `A[T₁, …, Tₙ]` by `∑ Tᵢ fᵢ` is smooth over `A`. If `∑ aᵢ fᵢ = 1`, it is a retract
  of `A[T₁, …, Tₙ]`, by the map which sends `Tᵢ` to `Tᵢ - aᵢ ∑ Tⱼ fⱼ`.
* So it is smooth over `k`, and it becomes smooth over `k[T₁, …, Tₙ]` after inverting one nonzero
  polynomial, by generic smoothness (`exists_smooth_localizationAway_algebraMap`).
* The quotient of `A` by `∑ cᵢ fᵢ` is the fibre at `c`.

If `k` has characteristic `p > 0`, the statement fails: over an algebraically closed field, every
`c₁ + c₂ x^p` is the `p`-th power of a polynomial.
-/

@[expose] public section

open MvPolynomial

namespace MathlibExt.RingTheory

universe u

-- A retract of a formally smooth algebra is formally smooth.
private theorem formallySmooth_of_retract {R P B : Type*} [CommRing R] [CommRing P] [CommRing B]
    [Algebra R P] [Algebra R B] [Algebra.FormallySmooth R P] (π : P →ₐ[R] B) (σ : B →ₐ[R] P)
    (h : π.comp σ = AlgHom.id R B) : Algebra.FormallySmooth R B := by
  refine Algebra.FormallySmooth.of_split π ((Ideal.Quotient.mkₐ R _).comp σ) ?_
  ext b
  exact congrArg (fun φ : B →ₐ[R] B ↦ φ b) h

section Universal

variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] (f : ι → A)

-- The universal combination `∑ Tᵢ fᵢ`.
private noncomputable def univComb : MvPolynomial ι A := ∑ i, X i * C (f i)

-- If the `fᵢ` generate the unit ideal, `A[T] / (∑ Tᵢ fᵢ)` is smooth over `A`: it is a retract of
-- `A[T]`, by `Tᵢ ↦ Tᵢ - aᵢ ∑ Tⱼ fⱼ`, where `∑ aᵢ fᵢ = 1`.
private theorem smooth_quotient_univComb (hf : Ideal.span (Set.range f) = ⊤) :
    Algebra.Smooth A (MvPolynomial ι A ⧸ Ideal.span {univComb f}) := by
  obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun (x := (1 : A))).1 (hf ▸ Submodule.mem_top)
  let I := Ideal.span {univComb f}
  let σ₀ : MvPolynomial ι A →ₐ[A] MvPolynomial ι A := aeval fun i ↦ X i - C (a i) * univComb f
  have hσ₀ : σ₀ (univComb f) = 0 := by
    have h (i : ι) : σ₀ (X i * C (f i)) = X i * C (f i) - C (a i * f i) * univComb f := by
      rw [map_mul, aeval_X, aeval_C, algebraMap_eq, C_mul]; ring
    conv_lhs => rw [univComb]
    rw [map_sum, Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← map_sum, ha, C_1, one_mul]
    exact sub_self _
  let σ : MvPolynomial ι A ⧸ I →ₐ[A] MvPolynomial ι A :=
    Ideal.Quotient.liftₐ I σ₀ fun x hx ↦ by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      rw [map_mul, hσ₀, mul_zero]
  have : Algebra.FormallySmooth A (MvPolynomial ι A ⧸ I) := by
    refine formallySmooth_of_retract (Ideal.Quotient.mkₐ A I) σ ?_
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ ?_)
    change Ideal.Quotient.mk I (σ₀ (X i)) = Ideal.Quotient.mk I (X i)
    rw [aeval_X, map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton_self (univComb f)), mul_zero, sub_zero]
  have : Algebra.FinitePresentation A (MvPolynomial ι A ⧸ I) :=
    .quotient ⟨{univComb f}, by rw [Finset.coe_singleton]⟩
  exact ⟨inferInstance, inferInstance⟩
end Universal

section Fibre

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {ι : Type*} [Fintype ι]

-- The fibre at `c` of the universal zero scheme is smooth if the universal zero scheme is smooth
-- over the locus where a polynomial `s` with `s(c) ≠ 0` is invertible.
private theorem formallySmooth_quotient_of_eval_ne_zero (f : ι → A) (s : MvPolynomial ι k)
    [Algebra.FormallySmooth (MvPolynomial ι k) (Localization.Away
      (algebraMap (MvPolynomial ι k) (MvPolynomial ι A ⧸ Ideal.span {univComb f}) s))]
    (c : ι → k) (hc : eval c s ≠ 0) :
    Algebra.FormallySmooth k (A ⧸ Ideal.span {∑ i, c i • f i}) := by
  refine Algebra.FormallySmooth.of_comp_surjective fun E _ _ I hI g ↦ ?_
  let B := MvPolynomial ι A ⧸ Ideal.span {univComb f}
  let t := algebraMap (MvPolynomial ι k) B s
  let _ : Algebra (MvPolynomial ι k) E := ((algebraMap k E).comp (eval c)).toAlgebra
  have hS (p : MvPolynomial ι k) : algebraMap (MvPolynomial ι k) E p = algebraMap k E (eval c p) :=
    rfl
  let g₀ : A →ₐ[k] E ⧸ I := g.comp (Ideal.Quotient.mkₐ k _)
  -- `g` as a map from the universal zero scheme, with `Tᵢ ↦ cᵢ`
  let γ₀ : MvPolynomial ι A →+* E ⧸ I :=
    eval₂Hom g₀.toRingHom fun i ↦ algebraMap k (E ⧸ I) (c i)
  have hγ₀ : γ₀ (univComb f) = 0 := by
    have h : γ₀ (univComb f) = g₀ (∑ i, c i • f i) := by
      rw [univComb, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_smul, Algebra.smul_def]
      exact congrArg₂ (· * ·) (eval₂Hom_X' _ _ i) (eval₂Hom_C _ _ _)
    rw [h]
    exact (congrArg g (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))).trans
      (map_zero g)
  let γ : B →ₐ[MvPolynomial ι k] E ⧸ I :=
    { Ideal.Quotient.lift (Ideal.span {univComb f}) γ₀ fun x hx ↦ by
        obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
        rw [map_mul, hγ₀, mul_zero] with
      commutes' := fun p ↦ by
        have h : (γ₀.comp (MvPolynomial.map (algebraMap k A))) =
            (algebraMap E (E ⧸ I)).comp (algebraMap (MvPolynomial ι k) E) := by
          refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
          · refine (congrArg γ₀ (map_C _ a)).trans ((eval₂Hom_C _ _ _).trans ?_)
            refine (g₀.commutes a).trans (congrArg (algebraMap E (E ⧸ I)) ?_)
            exact ((hS (C a)).trans (congrArg _ (eval_C a))).symm
          · refine (congrArg γ₀ (map_X _ i)).trans ((eval₂Hom_X' _ _ i).trans ?_)
            exact congrArg (algebraMap E (E ⧸ I))
              ((hS (X i)).trans (congrArg _ (eval_X i))).symm
        exact congr($h p) }
  have hu : IsUnit (γ t) := by
    rw [AlgHom.commutes]
    exact ((IsUnit.mk0 _ hc).map (algebraMap k E)).map (Ideal.Quotient.mk I)
  let γ' : Localization.Away t →ₐ[MvPolynomial ι k] E ⧸ I :=
    IsLocalization.liftAlgHom (M := Submonoid.powers t) (f := γ) fun y ↦ by
      obtain ⟨n, hn⟩ := y.2
      rw [← hn, map_pow]
      exact hu.pow n
  -- lift it to `E`, and restrict the lift to `A`
  obtain ⟨δ, hδ⟩ := Algebra.FormallySmooth.comp_surjective (MvPolynomial ι k)
    (Localization.Away t) I hI γ'
  let j : A →+* Localization.Away t :=
    (algebraMap B (Localization.Away t)).comp ((Ideal.Quotient.mk _).comp C)
  let δ₀ : A →ₐ[k] E :=
    { δ.toRingHom.comp j with
      commutes' := fun a ↦ by
        have h : j (algebraMap k A a) =
            algebraMap (MvPolynomial ι k) (Localization.Away t) (C a) := by
          rw [IsScalarTower.algebraMap_apply (MvPolynomial ι k) B (Localization.Away t)]
          exact congrArg (fun p ↦ algebraMap B (Localization.Away t) (Ideal.Quotient.mk _ p))
            (map_C (algebraMap k A) a).symm
        refine (congrArg δ h).trans ((δ.commutes _).trans ?_)
        exact (hS (C a)).trans (congrArg _ (eval_C a)) }
  have hδ₀ : δ₀ (∑ i, c i • f i) = 0 := by
    have h : δ (algebraMap B (Localization.Away t) (Ideal.Quotient.mk _ (∑ i, X i * C (f i)))) =
        δ₀ (∑ i, c i • f i) := by
      rw [map_sum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_mul, map_mul, map_smul, Algebra.smul_def]
      refine congrArg₂ (· * ·) ?_ rfl
      have h₁ : algebraMap B (Localization.Away t) (Ideal.Quotient.mk _ (X i)) =
          algebraMap (MvPolynomial ι k) (Localization.Away t) (X i) := by
        rw [IsScalarTower.algebraMap_apply (MvPolynomial ι k) B (Localization.Away t)]
        exact congrArg (fun p ↦ algebraMap B (Localization.Away t) (Ideal.Quotient.mk _ p))
          (map_X (algebraMap k A) i).symm
      refine (congrArg δ h₁).trans ((δ.commutes _).trans ?_)
      exact (hS (X i)).trans (congrArg _ (eval_X i))
    have h₀ : Ideal.Quotient.mk (Ideal.span {univComb f}) (∑ i, X i * C (f i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [← h, h₀, map_zero, map_zero]
  refine ⟨Ideal.Quotient.liftₐ _ δ₀ fun x hx ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, hδ₀, mul_zero]
  · refine Ideal.Quotient.algHom_ext _ (AlgHom.ext fun a ↦ ?_)
    have h₁ : Ideal.Quotient.mk I (δ (j a)) = γ' (j a) := congr($hδ (j a))
    have h₂ : γ' (j a) = γ (Ideal.Quotient.mk _ (C a)) :=
      IsLocalization.lift_eq _ (Ideal.Quotient.mk _ (C a) : B)
    exact h₁.trans (h₂.trans (eval₂Hom_C _ _ a))

end Fibre

section Combination

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] {ι : Type*} [Fintype ι]

-- The coefficients `c` for which `∑ cᵢ fᵢ` lies in a proper ideal, which does not contain all the
-- `fᵢ`, are zeros of a nonzero linear polynomial.
private theorem exists_forall_notMem (f : ι → A) (q : Ideal A) {i₀ : ι} (hq : f i₀ ∉ q) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ ∀ c : ι → k, eval c P ≠ 0 → ∑ i, c i • f i ∉ q := by
  classical
  have h₀ : Ideal.Quotient.mkₐ k q (f i₀) ≠ 0 := fun h ↦ hq (Ideal.Quotient.eq_zero_iff_mem.1 h)
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k _).1 h₀)
  let P : MvPolynomial ι k := ∑ i, C (φ (Ideal.Quotient.mkₐ k q (f i))) * X i
  have hP (c : ι → k) : eval c P = φ (Ideal.Quotient.mkₐ k q (∑ i, c i • f i)) := by
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, eval_C, eval_X, map_smul, map_smul, smul_eq_mul, mul_comm]
  refine ⟨P, fun h ↦ hφ ?_, fun c hc hmem ↦ hc ?_⟩
  · have h₁ := hP (Pi.single i₀ 1)
    rw [h, map_zero, Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, zero_smul])
      (fun h ↦ (h (Finset.mem_univ _)).elim), Pi.single_eq_same, one_smul] at h₁
    exact h₁.symm
  · rw [hP]
    exact (congrArg φ (Ideal.Quotient.eq_zero_iff_mem.2 hmem)).trans (map_zero φ)

variable [CharZero k] [Algebra.Smooth k A]

/-- **Bertini's theorem for an algebra, in characteristic zero.** Let `A` be a smooth algebra over a
field `k` of characteristic zero, and `f₁, …, fₙ` elements of `A` which generate the unit ideal.
There is a nonzero polynomial `P` over `k` in `n` variables with the following property. For every
`c` in `kⁿ` with `P(c) ≠ 0`, the quotient of `A` by the element `∑ cᵢ fᵢ` is smooth over `k`, and
this element lies in no minimal prime ideal of `A`. -/
theorem exists_forall_smooth_quotient_sum_smul (f : ι → A) (hf : Ideal.span (Set.range f) = ⊤) :
    ∃ P : MvPolynomial ι k, P ≠ 0 ∧ ∀ c : ι → k, eval c P ≠ 0 →
      Algebra.Smooth k (A ⧸ Ideal.span {∑ i, c i • f i}) ∧
        ∀ q ∈ minimalPrimes A, ∑ i, c i • f i ∉ q := by
  classical
  let B := MvPolynomial ι A ⧸ Ideal.span {univComb f}
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have := smooth_quotient_univComb f hf
  have : Algebra.Smooth k B := .comp k A B
  have : Algebra.FiniteType (MvPolynomial ι k) B := .of_restrictScalars_finiteType k _ _
  obtain ⟨s, hs, hsm⟩ := exists_smooth_localizationAway_algebraMap (k := k)
    (S := MvPolynomial ι k) (B := B)
  have hmin (q : minimalPrimes A) : ∃ P : MvPolynomial ι k, P ≠ 0 ∧
      ∀ c : ι → k, eval c P ≠ 0 → ∑ i, c i • f i ∉ q.1 := by
    have hq : q.1.IsPrime := q.2.1.1
    obtain ⟨i₀, hi₀⟩ : ∃ i, f i ∉ q.1 := by
      by_contra! h
      exact hq.ne_top (top_le_iff.1 (hf ▸ Ideal.span_le.2 (Set.range_subset_iff.2 h)))
    exact exists_forall_notMem f q.1 hi₀
  choose Q hQ₀ hQ using hmin
  have : Finite (minimalPrimes A) := minimalPrimes.finite_of_isNoetherianRing A
  have : Fintype (minimalPrimes A) := Fintype.ofFinite _
  refine ⟨s * ∏ q, Q q, mul_ne_zero hs (Finset.prod_ne_zero_iff.2 fun q _ ↦ hQ₀ q), fun c hc ↦ ?_⟩
  rw [map_mul, map_prod] at hc
  refine ⟨?_, fun q hq ↦ hQ ⟨q, hq⟩ c fun h ↦ right_ne_zero_of_mul hc
    (Finset.prod_eq_zero (Finset.mem_univ ⟨q, hq⟩) h)⟩
  have := formallySmooth_quotient_of_eval_ne_zero f s c (left_ne_zero_of_mul hc)
  have : Algebra.FinitePresentation k (A ⧸ Ideal.span {∑ i, c i • f i}) :=
    .quotient ⟨{∑ i, c i • f i}, by rw [Finset.coe_singleton]⟩
  exact ⟨inferInstance, inferInstance⟩

end Combination

end MathlibExt.RingTheory
