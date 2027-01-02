/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.ResidueOrbit
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Formal limit of orbit products

Products based at `a + X` stabilize coefficientwise along a progression on which
their constant matrices are the identity. Splitting off a shorter block gives a
Frobenius equation for the limit.
-/

open Matrix PowerSeries

namespace MetaMathlibExt.PolynomialCharacter

variable {E ι : Type*} [Field E] [Fintype ι] [DecidableEq ι]

/-- Reduction of power series modulo `X ^ n`. -/
@[expose] public noncomputable def jetMap (E : Type*) [Field E] (n : ℕ) :
    PowerSeries E →+* PowerSeries E ⧸ Ideal.span {(X : PowerSeries E) ^ n} :=
  Ideal.Quotient.mk _

/-- Equality after reduction modulo `X ^ n` amounts to agreement of all coefficients
of degree less than `n`. -/
public lemma jetMap_eq {n : ℕ} {x y : PowerSeries E} :
    jetMap E n x = jetMap E n y ↔ ∀ k < n, coeff k x = coeff k y := by
  simp only [jetMap, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff,
    map_sub, sub_eq_zero]

private lemma matrix_jet_ext {N : ℕ → ℕ} (hN : ∀ n, n < N n)
    {Z W : Matrix ι ι (PowerSeries E)}
    (h : ∀ n, (jetMap E (N n)).mapMatrix Z = (jetMap E (N n)).mapMatrix W) : Z = W := by
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro n
  exact jetMap_eq.mp (congrArg (fun M => M i j) (h n) :
    jetMap E (N n) (Z i j) = jetMap E (N n) (W i j)) n (hN n)

private lemma exists_matrix_limit (N : ℕ → ℕ) (hN : ∀ n, n < N n)
    (U : ℕ → Matrix ι ι (PowerSeries E))
    (h : ∀ n m, n ≤ m → (jetMap E (N n)).mapMatrix (U m) =
      (jetMap E (N n)).mapMatrix (U n)) :
    ∃ Z : Matrix ι ι (PowerSeries E), ∀ n,
      (jetMap E (N n)).mapMatrix Z = (jetMap E (N n)).mapMatrix (U n) := by
  refine ⟨Matrix.of fun i j => PowerSeries.mk fun k => coeff k (U k i j), fun n => ?_⟩
  apply Matrix.ext
  intro i j
  apply jetMap_eq.mpr
  intro k hk
  simp only [Matrix.of_apply, coeff_mk]
  have hc (l m : ℕ) (hlm : l ≤ m) (hl : k < N l) :
      coeff k (U m i j) = coeff k (U l i j) :=
    jetMap_eq.mp (congrArg (fun M => M i j) (h l m hlm) :
      jetMap E (N l) (U m i j) = jetMap E (N l) (U l i j)) k hl
  exact (hc k (max k n) (le_max_left _ _) (hN k)).symm.trans
    (hc n (max k n) (le_max_right _ _) hk)

private lemma block_const (q : ℕ) (A : Matrix ι ι E) (a : E) (e : ℕ) (ha : a ^ (q ^ e) = a)
    (n : ℕ) : orbitMatrix q A a (n * e) = orbitMatrix q A a e ^ n := by
  induction n with
  | zero => simp [orbitMatrix]
  | succ n ih => rw [Nat.succ_mul, Nat.add_comm, orbitMatrix_add, ha, ih, pow_succ']

variable {F : Type*} [Field F] [Fintype F] [Algebra F E]

private lemma shifted_frobenius (a : E) (n : ℕ) :
    (X + C a) ^ (Fintype.card F ^ n) =
      (X : PowerSeries E) ^ (Fintype.card F ^ n) + C (a ^ (Fintype.card F ^ n)) := by
  let ψ := FiniteField.frobeniusAlgHom F (PowerSeries E) ^ n
  have h : ⇑ψ = (· ^ (Fintype.card F ^ n)) := by
    rw [show ψ = _ from rfl, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  rw [map_pow]
  simpa only [h] using map_add ψ X (C a)

/-- Let `e` and `r` be positive integers. Let `E` have degree `e` over a finite field `F`
of order `q`, let `A` have entries in `F`, and let `a ∈ E`. If the orbit product of length
`e` at `a` has `r`-th power one, then the orbit products based at `a + X` of lengths `n*r*e`
agree with a single matrix of formal series modulo `X^(q^(n*r*e))`. Its constant matrix is
the identity and it satisfies the orbit equations at all block lengths `d*e`. -/
public theorem exists_orbit_limit [Fintype E] (A : Matrix ι ι F) (a : E) {e r : ℕ}
    (he : 0 < e) (hr : 0 < r) (hc : Fintype.card E = Fintype.card F ^ e)
    (hv : orbitMatrix (Fintype.card F) ((algebraMap F E).mapMatrix A) a e ^ r = 1) :
    let q := Fintype.card F
    let A' := (algebraMap F E).mapMatrix A
    let V := orbitMatrix q A' a e
    let U := orbitMatrix q (C.mapMatrix A') (X + C a)
    ∃ Z : Matrix ι ι (PowerSeries E), constantCoeff.mapMatrix Z = 1 ∧
      (∀ n : ℕ, (jetMap E (q ^ (n * r * e))).mapMatrix Z =
        (jetMap E (q ^ (n * r * e))).mapMatrix (U (n * r * e))) ∧
      ∀ d : ℕ, U (d * e) * Z.map (· ^ (q ^ (d * e))) = C.mapMatrix (V ^ d) * Z := by
  intro q A' V U
  let N := fun n : ℕ => q ^ (n * r * e)
  have hN (n : ℕ) : n < N n := by
    have hn : n ≤ n * r * e := (Nat.le_mul_of_pos_right n hr).trans
      (Nat.le_mul_of_pos_right _ he)
    exact lt_of_le_of_lt hn (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left Fintype.one_lt_card _))
  have ha : a ^ (q ^ e) = a := by rw [show q ^ e = _ from hc.symm, FiniteField.pow_card]
  have trail (n d : ℕ) :
      (jetMap E (N n)).mapMatrix (U (n * r * e + d * e)) =
        (jetMap E (N n)).mapMatrix (U (n * r * e) * C.mapMatrix (V ^ d)) := by
    let π := jetMap E (N n)
    have hx : π ((X + C a) ^ (q ^ (n * r * e))) = π (C a) := by
      rw [shifted_frobenius (F := F), mul_comm (n * r) e, pow_mul, ← hc,
        FiniteField.pow_card_pow, map_add]
      have hn : π (X ^ N n) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton _))
      rw [hc, ← pow_mul, mul_comm e, hn, zero_add]
    unfold U
    rw [orbitMatrix_add, map_mul, map_mul, map_orbitMatrix _ _ _ _ (d * e), hx,
      show V ^ d = _ from (block_const q A' a e ha d).symm]
    simp only [map_orbitMatrix, π]
  have hU (n m : ℕ) (hnm : n ≤ m) :
      (jetMap E (N n)).mapMatrix (U (m * r * e)) = (jetMap E (N n)).mapMatrix (U (n * r * e)) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [add_mul, add_mul, trail, mul_comm l r, pow_mul, show V ^ r = 1 from hv,
      one_pow, map_one, mul_one]
  obtain ⟨Z, hZ⟩ := exists_matrix_limit N hN (fun n => U (n * r * e)) hU
  refine ⟨Z, ?_, hZ, fun d => matrix_jet_ext hN fun n => ?_⟩
  · have h0 := hZ 0
    simp only [zero_mul, U, orbitMatrix, Finset.range_zero, Finset.prod_empty, map_one] at h0
    apply Matrix.ext
    intro i j
    have h' : jetMap E (N 0) (Z i j) = jetMap E (N 0) ((1 : Matrix ι ι (PowerSeries E)) i j) := by
      have hm : (jetMap E (N 0)).mapMatrix Z =
          (jetMap E (N 0)).mapMatrix (1 : Matrix ι ι (PowerSeries E)) := by rw [map_one, h0]
      exact congrArg (fun M => M i j) hm
    have h := jetMap_eq.mp h' 0 (hN 0)
    simpa [Matrix.one_apply, apply_ite] using h
  · let π := jetMap E (N n)
    have hp (A : Matrix ι ι (PowerSeries E)) : π.mapMatrix (A.map (· ^ (q ^ (d * e)))) =
        (π.mapMatrix A).map (· ^ (q ^ (d * e))) := by ext i j; simp
    have hf : (U (n * r * e)).map (· ^ (q ^ (d * e))) =
        orbitMatrix q (C.mapMatrix A') ((X + C a) ^ (q ^ (d * e))) (n * r * e) := by
      let ψ := (FiniteField.frobeniusAlgHom F (PowerSeries E) ^ (d * e)).toRingHom
      have hψ (z : PowerSeries E) : ψ z = z ^ (q ^ (d * e)) := by
        change (FiniteField.frobeniusAlgHom F (PowerSeries E) ^ (d * e)) z = _
        rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
      have hA : ψ.mapMatrix (C.mapMatrix A') = C.mapMatrix A' := by
        apply Matrix.ext
        intro i j
        change ψ (C (algebraMap F E (A i j))) = C (algebraMap F E (A i j))
        rw [hψ, ← map_pow, ← map_pow, FiniteField.pow_card_pow]
      rw [← hψ, ← hA, ← map_orbitMatrix]
      apply Matrix.ext
      intro i j
      exact (hψ _).symm
    have hleft : U (d * e) * (U (n * r * e)).map (· ^ (q ^ (d * e))) =
        U (n * r * e + d * e) := by
      unfold U
      rw [hf, add_comm (n * r * e), orbitMatrix_add]
    have hcomm : U (n * r * e) * C.mapMatrix (V ^ d) = C.mapMatrix (V ^ d) * U (n * r * e) := by
      rw [show V ^ d = _ from (block_const q A' a e ha d).symm, map_orbitMatrix]
      unfold U orbitMatrix
      rw [← map_mul, ← map_mul, mul_comm]
    rw [map_mul, hp, hZ, ← hp, ← map_mul, hleft, trail, hcomm, map_mul, map_mul, hZ]

end MetaMathlibExt.PolynomialCharacter
