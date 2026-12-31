/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PrimitivePolynomialDual.Even
public import MathlibExt.RingTheory.Derivation.IteratedLeibniz
public import Mathlib.RingTheory.PowerSeries.Derivative
import MathlibExt.Analysis.InnerProductSpace.ShiftFredholmIndex

/-!
# Hurwitz series

We use the full dual of the polynomial ring with primitive generator as the Hurwitz algebra.
The monomial basis identifies it with all sequences, not just those of finite support.
Throughout, open `PrimitivePolynomialDual` for the convolution ring structure on `Full R`.
-/

@[expose] public noncomputable section

open Polynomial PrimitivePolynomialDual

namespace HurwitzSeries

variable {R : Type*} [CommRing R]

/-- **The Hurwitz algebra on sequences.** Over a commutative ring `R`, the full polynomial
dual with convolution is the space of all sequences in `R`, by evaluation on powers of `X`.
Addition and scalar multiplication are coordinatewise. The product is the binomial product
by `PrimitivePolynomialDual.values_mul`. The unit is the reader at zero by
`PrimitivePolynomialDual.reader_zero`, so the image of `r : R` is `(r, 0, 0, …)`.

Source: S. Barbero, U. Cerruti and N. Murru, *Some combinatorial properties of the Hurwitz
series ring*, Ricerche di Matematica 67 (2018), 491–507, arXiv:1710.05665v1,
§1, Remark 1, pp. 1–2 (not read; unverified)

Source: [S. Zheng, *Interlacing, integrals of Hurwitz series and differential equations*
(§2, p. 3, equation (1))][zheng2022interlacingv1] (not read; unverified) -/
def coeff : Full R ≃ₗ[R] (ℕ → R) where
  toFun a n := a (X ^ n)
  invFun a := WithConv.toConv ((basisMonomials R).constr R a)
  left_inv a := by
    apply dual_ext
    intro n
    simpa only [coe_basisMonomials, monomial_one_right_eq_X_pow] using
      (basisMonomials R).constr_basis R (fun i : ℕ => a (X ^ i)) n
  right_inv a := by
    funext n
    simpa only [coe_basisMonomials, monomial_one_right_eq_X_pow] using
      (basisMonomials R).constr_basis R a n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The shift derivation.** For a commutative `k`-algebra `R` over a commutative ring,
the left shift of Hurwitz coefficients is `k`-linear and obeys the Leibniz rule.

Source: [S. Zheng, *Interlacing, integrals of Hurwitz series and differential equations*
(§2, p. 3, after equation (1))][zheng2022interlacingv1] (not read; unverified)

Source: W. F. Keigher and V. R. Srinivasan, *Linear Differential Equations and Hurwitz
Series*, Banach Center Publications 94 (2011), §1, p. 206 (not read; unverified) -/
def shift (k : Type*) [CommRing k] [Algebra k R] : Derivation k (Full R) (Full R) where
  toFun a := coeff.symm fun n => coeff a (n + 1)
  map_add' a b := by rw [← map_add]; rfl
  map_smul' r a := by
    apply coeff.injective
    funext n
    change coeff _ n = r • coeff (coeff.symm fun i => coeff a (i + 1)) n
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rfl
  map_one_eq_zero' := by
    apply coeff.injective
    funext n
    change coeff (coeff.symm fun i => coeff (1 : Full R) (i + 1)) n = 0
    rw [LinearEquiv.apply_symm_apply, ← reader_zero]
    exact (reader_power R 0 (n + 1)).trans (ite_eq_right n.succ_ne_zero)
  leibniz' a b := by
    let D := fun a : Full R => coeff.symm fun n => coeff a (n + 1)
    have hD (a : Full R) (n : ℕ) : D a (X ^ n) = a (X ^ (n + 1)) :=
      congrFun (coeff.apply_symm_apply fun i => coeff a (i + 1)) n
    apply dual_ext
    intro n
    change D (a * b) (X ^ n) = (a * D b) (X ^ n) + (b * D a) (X ^ n)
    rw [hD, conv_power, Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j => a (X ^ i) * b (X ^ j)) n, mul_comm b, conv_power, conv_power]
    simp only [hD]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [n.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hp).symm]

/-- **Scalars in the Hurwitz algebra.** For a commutative ring `R`, the
structure map of its Hurwitz algebra sends `r` to `(r, 0, 0, …)`.

Source: S. Barbero, U. Cerruti and N. Murru, *Some combinatorial properties of the Hurwitz
series ring*, Ricerche di Matematica 67 (2018), 491–507, arXiv:1710.05665v1,
§1, p. 2 (not read; unverified) -/
theorem coeff_algebraMap (r : R) (n : ℕ) :
    coeff (algebraMap R (Full R) r) n = if n = 0 then r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, ← reader_zero, map_smul, Pi.smul_apply]
  change r * reader R 0 (X ^ n) = _
  rw [reader_power, mul_ite, mul_one, mul_zero]

open MathlibExt.Analysis.InnerProductSpace in
/-- **Iterating the shift.** For a commutative `k`-algebra `R` over a commutative ring,
shifting a Hurwitz series `r` times moves its coefficient of index `n + r` to index `n`.
This transports `ShiftFredholmIndex.backwardFun_iterate_apply` to the full polynomial dual. -/
theorem coeff_iterate_shift (k : Type*) [CommRing k] [Algebra k R] (a : Full R) (r n : ℕ) :
    coeff ((shift k : Full R → Full R)^[r] a) n = coeff a (n + r) := by
  have h : Function.Semiconj coeff (shift k : Full R → Full R) LpShiftOperator.backwardFun :=
    fun b => coeff.apply_symm_apply (fun i => coeff b (i + 1))
  rw [h.iterate_right r a, ShiftFredholmIndex.backwardFun_iterate_apply]

private lemma coeff_mul_shift (a b : Full R) (r n : ℕ) :
    coeff (a * (shift R : Full R → Full R)^[r] b) n = ∑ j ∈ Finset.range (n + 1),
      (n.choose j : R) * coeff a j * coeff b (n - j + r) := by
  refine (conv_power R a ((shift R : Full R → Full R)^[r] b) n).trans ?_
  refine (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => n.choose i • (coeff a i * coeff ((shift R : Full R → Full R)^[r] b) j)) n).trans ?_
  simp only [coeff_iterate_shift, nsmul_eq_mul, mul_assoc]

/-- **Evaluation in degree zero.** Taking the first term of a Hurwitz series over a
commutative ring is a unital ring homomorphism. -/
def constantCoeff : Full R →+* R where
  toFun a := coeff a 0
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by simpa using coeff_algebraMap (1 : R) 0
  map_mul' a b := by
    change (a * b) (X ^ (0 : ℕ)) = a (X ^ (0 : ℕ)) * b (X ^ (0 : ℕ))
    rw [conv_power]
    simp

-- The inverse and the differential equation both determine each term from a strict prefix.
private lemma existsUnique_sequence {A : Type*} [Zero A] (F : ℕ → (ℕ → A) → A)
    (hF : ∀ (n : ℕ) (x y : ℕ → A), (∀ j < n, x j = y j) → F n x = F n y) :
    ∃! x : ℕ → A, ∀ n, x n = F n x := by
  let step (n : ℕ) (p : ∀ j, j < n → A) := F n fun j => if h : j < n then p j h else 0
  let x := WellFoundedLT.fix (motive := fun _ => A) step
  have hx (n) : x n = F n x := by
    unfold x
    rw [WellFoundedLT.fix_eq]
    exact hF n _ _ fun j hj => dite_eq_left hj
  refine ⟨x, hx, fun y hy => funext fun n => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih => rw [hy, hx, hF n y x ih]

/-- **Units of the Hurwitz algebra.** Over any commutative ring a Hurwitz series is a unit
if and only if its coefficient of index zero is a unit.

Source: S. Barbero, U. Cerruti and N. Murru, *Some combinatorial properties of the Hurwitz
series ring*, Ricerche di Matematica 67 (2018), 491–507, arXiv:1710.05665v1,
§1, Proposition 1 and its recurrence, p. 2
(not read; unverified) -/
theorem isUnit_iff (a : Full R) : IsUnit a ↔ IsUnit (coeff a 0) := by
  refine ⟨fun h => h.map constantCoeff, fun h => ?_⟩
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp h
  let F : ℕ → (ℕ → R) → R
    | 0, _ => u
    | n + 1, x => -(u * ∑ j ∈ Finset.range (n + 1),
        ((n + 1).choose (j + 1) : R) * coeff a (j + 1) * x (n - j))
  have hF (n) (x y : ℕ → R) (hxy : ∀ j < n, x j = y j) : F n x = F n y := by
    cases n with
    | zero => rfl
    | succ n =>
      simp only [F]
      refine congrArg (fun z => -(u * z)) (Finset.sum_congr rfl fun j _ => ?_)
      rw [hxy (n - j) (by omega)]
  obtain ⟨x, hx, _⟩ := existsUnique_sequence F hF
  refine isUnit_iff_exists_inv.mpr ⟨coeff.symm x, coeff.injective (funext fun n => ?_)⟩
  have hmul := coeff_mul_shift a (coeff.symm x) 0 n
  rw [Function.iterate_zero_apply] at hmul
  rw [hmul, LinearEquiv.apply_symm_apply, ← map_one (algebraMap R (Full R)), coeff_algebraMap]
  cases n with
  | zero => simpa [hx 0, F] using hu
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one,
      one_mul, Nat.sub_zero, hx (n + 1), F, mul_neg, ← mul_assoc (coeff a 0) u, hu,
      add_neg_cancel, Nat.succ_ne_zero, ite_false]

/-- **Coefficient recurrence for a monic differential equation.** Over a commutative ring,
a Hurwitz series `y` solves the homogeneous equation with highest shift `n` and lower
coefficients `h` exactly when each term from index `n` on satisfies the indicated recursion.

Source: W. F. Keigher and V. R. Srinivasan, *Linear Differential Equations and Hurwitz
Series*, Banach Center Publications 94 (2011), §2, proof of Proposition 2.2, pp. 207–208
(not read; unverified) -/
theorem monic_iff {n : ℕ} (h : Fin n → Full R) (y : Full R) :
    (shift R : Full R → Full R)^[n] y + ∑ i, h i * (shift R : Full R → Full R)^[i.val] y = 0 ↔
      ∀ m, coeff y (n + m) = -∑ i, ∑ j ∈ Finset.range (m + 1),
        (m.choose j : R) * coeff (h i) j * coeff y (m - j + i.val) := by
  rw [← coeff.injective.eq_iff, funext_iff]
  simp only [map_add, map_sum, map_zero, Pi.add_apply, Finset.sum_apply, Pi.zero_apply,
    coeff_iterate_shift, coeff_mul_shift, add_eq_zero_iff_eq_neg, Nat.add_comm n]

private theorem existsUnique_monic_aux {n : ℕ} (h : Fin n → Full R) (c : Fin n → R) :
    ∃! y : Full R, (∀ i, coeff y i.val = c i) ∧
      (shift R : Full R → Full R)^[n] y + ∑ i, h i * (shift R : Full R → Full R)^[i.val] y = 0 := by
  let next (m : ℕ) (x : ℕ → R) := -∑ i, ∑ j ∈ Finset.range (m + 1),
    (m.choose j : R) * coeff (h i) j * x (m - j + i.val)
  let F (k : ℕ) (x : ℕ → R) := if hk : k < n then c ⟨k, hk⟩ else next (k - n) x
  have hF (k) (x y : ℕ → R) (hxy : ∀ j < k, x j = y j) : F k x = F k y := by
    by_cases hk : k < n
    · simp [F, hk]
    simp only [F, hk, dite_false, next]
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hxy (k - n - j + i.val) (by omega)]
  refine (coeff.toEquiv.existsUnique_congr (q := fun x => ∀ k, x k = F k x) ?_).mpr
    (existsUnique_sequence F hF)
  intro y
  rw [monic_iff]
  change ((∀ i, coeff y i.val = c i) ∧ ∀ m, coeff y (n + m) = next m (coeff y)) ↔
    ∀ k, coeff y k = F k (coeff y)
  constructor
  · rintro ⟨hc, hy⟩ k
    by_cases hk : k < n
    · simpa [F, hk] using hc ⟨k, hk⟩
    simpa [F, hk, Nat.add_sub_of_le (le_of_not_gt hk)] using hy (k - n)
  · intro hy
    exact ⟨fun i => by simpa [F, i.isLt] using hy i.val,
      fun m => by simpa [F] using hy (n + m)⟩

/-- **Solving a monic equation in Hurwitz series.** Over a commutative ring, prescribing the
first `n` coefficients gives exactly one solution of the homogeneous monic differential
equation of positive order `n` with arbitrary lower Hurwitz coefficients `h`. The assumption
`_hn` records the stated range. The recursion also works at order zero, where `y = 0`.

Source: W. F. Keigher and V. R. Srinivasan, *Linear Differential Equations and Hurwitz
Series*, Banach Center Publications 94 (2011), §2, Proposition 2.2, pp. 207–208
(not read; unverified) -/
theorem existsUnique_monic {n : ℕ} (_hn : 1 ≤ n) (h : Fin n → Full R) (c : Fin n → R) :
    ∃! y : Full R, (∀ i, coeff y i.val = c i) ∧
      (shift R : Full R → Full R)^[n] y + ∑ i, h i * (shift R : Full R → Full R)^[i.val] y = 0 :=
  existsUnique_monic_aux h c

section Lift

variable {k S : Type*} [CommRing k] [Algebra k R] [CommRing S]

/-- **Hurwitz lift.** For a derivation `d` of a commutative ring `R` and a unital ring map
`f` to a commutative ring `S`, send `x` to the sequence of images under `f` of its successive
derivatives, beginning with `f x`. One may take `k = ℤ` for an ordinary ring derivation.

Source: G. Ng, *Taylor Morphisms*, Journal of Algebra 701 (2026), 219–255,
arXiv:2308.11731v3, Example 4.4, pp. 7–8, specialized
to one derivation (not read; unverified) -/
def lift (d : Derivation k R R) (f : R →+* S) : R →+* Full S where
  toFun x := coeff.symm fun n => f ((d : R → R)^[n] x)
  map_zero' := by simp [iterate_map_zero]; rfl
  map_add' x y := by
    rw [← map_add]
    exact congrArg coeff.symm (funext fun n => by simp [iterate_map_add])
  map_one' := by
    apply coeff.injective
    funext n
    rw [LinearEquiv.apply_symm_apply, ← map_one (algebraMap S (Full S)), coeff_algebraMap]
    cases n <;> simp [Function.iterate_succ_apply, iterate_map_zero]
  map_mul' x y := by
    let F := fun x => coeff.symm fun n => f ((d : R → R)^[n] x)
    have hF (x : R) (n : ℕ) : F x (X ^ n) = f ((d : R → R)^[n] x) :=
      congrFun (coeff.apply_symm_apply fun i => f ((d : R → R)^[i] x)) n
    apply dual_ext
    intro n
    change F (x * y) (X ^ n) = (F x * F y) (X ^ n)
    rw [hF, d.iterate_mul, conv_power]
    simp only [map_sum, map_nsmul, map_mul, hF]

/-- **Coefficients and shift of a Hurwitz lift.** For commutative rings `R` and `S`, a
derivation `d` on `R` over `k`, and a unital ring map `f : R → S`, the lift intertwines
`d` and the shift. Coefficient `n` at `x` is the image under `f` of the `n`th iterate
of `d` on `x`.

Source: W. F. Keigher and V. R. Srinivasan, *Linear Differential Equations and Hurwitz
Series*, Banach Center Publications 94 (2011), §1, Proposition 1.1, p. 206
(not read; unverified) -/
theorem lift_spec (d : Derivation k R R) (f : R →+* S) :
    (∀ x n, coeff (lift d f x) n = f ((d : R → R)^[n] x)) ∧
      Function.Semiconj (lift d f) d (shift S) := by
  have hc (x : R) (n : ℕ) : coeff (lift d f x) n = f ((d : R → R)^[n] x) :=
    congrFun (coeff.apply_symm_apply fun i => f ((d : R → R)^[i] x)) n
  refine ⟨hc, fun x => coeff.injective <| funext fun n => ?_⟩
  rw [hc, ← Function.iterate_one (shift S : Full S → Full S), coeff_iterate_shift, hc]
  rfl

/-- **Universal property of Hurwitz series.** For a derivation `d` of a commutative ring
`R` and any commutative ring `S`, taking coefficient zero gives a bijection from unital
ring maps `R → H(S)` intertwining `d` and the shift to all unital ring maps `R → S`.
Its inverse is `lift d`. The scalar ring `k` of `d` may be `ℤ`.

Source: W. F. Keigher and V. R. Srinivasan, *Linear Differential Equations and Hurwitz
Series*, Banach Center Publications 94 (2011), §1, Proposition 1.1, p. 206
(not read; unverified) -/
def liftEquiv (d : Derivation k R R) :
    {F : R →+* Full S // Function.Semiconj F d (shift S)} ≃ (R →+* S) where
  toFun F := constantCoeff.comp F.val
  invFun f := ⟨lift d f, (lift_spec d f).2⟩
  left_inv F := by
    apply Subtype.ext
    apply RingHom.ext
    intro x
    apply coeff.injective
    funext n
    rw [(lift_spec d _).1]
    change coeff (F.val ((d : R → R)^[n] x)) 0 = coeff (F.val x) n
    rw [F.property.iterate_right n x, coeff_iterate_shift, zero_add]
  right_inv f := RingHom.ext fun x => (lift_spec d f).1 x 0

/-- **Naturality of the Hurwitz lift.** For commutative rings, precomposing `f : R → S`
with a differential ring map `u : A → R` and postcomposing with a ring map `v : S → T`
acts on lifts by precomposition with `u` and application of `v` to every coefficient.
Here `lift (shift S) (v.comp constantCoeff)` is that coefficientwise map. -/
theorem lift_natural {A T k' : Type*} [CommRing A] [CommRing T] [CommRing k'] [Algebra k' A]
    (d : Derivation k R R) (δ : Derivation k' A A) (u : A →+* R) (hu : Function.Semiconj u δ d)
    (f : R →+* S) (v : S →+* T) :
    lift δ (v.comp (f.comp u)) =
      (lift (shift S) (v.comp constantCoeff)).comp ((lift d f).comp u) := by
  apply RingHom.ext
  intro x
  apply coeff.injective
  funext n
  have h := (lift_spec (k := S) (R := Full S) (shift S) (v.comp constantCoeff)).1
  rw [RingHom.comp_apply, RingHom.comp_apply, (lift_spec δ _).1, h, RingHom.comp_apply,
    RingHom.comp_apply, RingHom.comp_apply, hu.iterate_right n x]
  change _ = v (coeff _ 0)
  rw [coeff_iterate_shift, zero_add, (lift_spec d f).1]

end Lift

variable [Algebra ℚ R]

/-- **Factorial rescaling.** For a commutative `ℚ`-algebra `R`, dividing the `n`th Hurwitz
coefficient by `n!` gives a ring isomorphism to ordinary power series with the Cauchy
product. The inverse multiplies the `n`th coefficient by `n!`.

Source: W. F. Keigher and V. R. Srinivasan, *Linear Differential Equations and Hurwitz
Series*, Banach Center Publications 94 (2011), §1, p. 206 (not read; unverified) -/
def factorialEquiv : Full R ≃+* PowerSeries R :=
  let d : Derivation R (PowerSeries R) (PowerSeries R) := PowerSeries.derivative
  let f : PowerSeries R →+* R := PowerSeries.constantCoeff
  let L := lift d f
  have hL (p : PowerSeries R) (n : ℕ) :
      coeff (L p) n = (n.factorial : ℚ) • PowerSeries.coeff n p := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    exact ((lift_spec d f).1 p n).trans (PowerSeries.constantCoeff_iterate_derivative p n)
  have hn (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  let e : PowerSeries R ≃+* Full R :=
    { toFun := L
      map_mul' := map_mul L
      map_add' := map_add L
      invFun := fun a => PowerSeries.mk fun n => (n.factorial : ℚ)⁻¹ • coeff a n
      left_inv := fun p => by
        apply PowerSeries.ext
        intro n
        rw [PowerSeries.coeff_mk, hL, inv_smul_smul₀ (hn n)]
      right_inv := fun a => by
        apply coeff.injective
        funext n
        rw [hL, PowerSeries.coeff_mk, smul_inv_smul₀ (hn n)] }
  e.symm

/-- **Rescaling identifies the shift with differentiation.** Over a commutative `ℚ`-algebra,
`factorialEquiv` divides coefficients by the corresponding factorials and sends the shift
of a Hurwitz series to the formal derivative of its image.

Source: G. Ng, *Taylor Morphisms*, Journal of Algebra 701 (2026), 219–255,
arXiv:2308.11731v3, Example 4.4 and the following
remark, pp. 7–8, specialized to one variable (not read; unverified) -/
theorem factorialEquiv_spec (a : Full R) :
    (∀ n, PowerSeries.coeff n (factorialEquiv a) = (n.factorial : ℚ)⁻¹ • coeff a n) ∧
    factorialEquiv (shift R a) = PowerSeries.derivative (factorialEquiv a) := by
  refine ⟨fun n => PowerSeries.coeff_mk n (fun i => (i.factorial : ℚ)⁻¹ • coeff a i),
    factorialEquiv.symm.injective ?_⟩
  rw [RingEquiv.symm_apply_apply]
  have h : Function.Semiconj (factorialEquiv (R := R)).symm PowerSeries.derivative (shift R) :=
    (lift_spec (k := R) (R := PowerSeries R) (S := R)
      PowerSeries.derivative PowerSeries.constantCoeff).2
  rw [h (factorialEquiv a), RingEquiv.symm_apply_apply]

end HurwitzSeries
