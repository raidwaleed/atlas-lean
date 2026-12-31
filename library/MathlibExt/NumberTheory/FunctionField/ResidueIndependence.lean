/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.ResidueOrbit
public import MathlibExt.NumberTheory.FunctionField.ResidueIndicators
import MathlibExt.NumberTheory.FunctionField.ResidueOrder
import MathlibExt.NumberTheory.FunctionField.ResidueMatrixPowers
import MathlibExt.NumberTheory.FunctionField.ResidueAlgebraic
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Separation of short polynomial combinations of orbit indicators

The formal solution is independent over the polynomial ring by reduction at large primes.
The order bound transfers that independence to finite orbit products.
-/

open Polynomial Matrix Finset

namespace MetaMathlibExt.PolynomialCharacter

variable {F E ι : Type*} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] {m : F[X]} [Fintype (AdjoinRoot m)ˣ]

omit [Fintype E] in
private lemma algebraic_entries (q e : ℕ) (hq : 1 < q) (he : 0 < e) (A V : Matrix ι ι E)
    (a : E) (Z : Matrix ι ι (PowerSeries E))
    (h : ∀ d : ℕ, orbitMatrix q (PowerSeries.C.mapMatrix A) (PowerSeries.X + PowerSeries.C a)
      (d * e) * Z.map (· ^ (q ^ (d * e))) = PowerSeries.C.mapMatrix (V ^ d) * Z) :
    ∀ i j, IsAlgebraic E[X] (Z i j) := by
  let f := (taylorAlgHom a).toRingHom
  let U (d : ℕ) := orbitMatrix q (C.mapMatrix A) (X : E[X]) (d * e)
  refine algebraic_of_matrix_powers Z (fun d => f.mapMatrix (U d))
    (fun d => C.mapMatrix (V ^ d)) (fun d => q ^ (d * e))
    (fun _ _ h' => Nat.eq_of_mul_eq_mul_right he (Nat.pow_right_injective hq h')) ?_ ?_
  · intro d
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff f (taylor_injective a)).mpr (orbit_det_ne_zero _ (by omega) _ _)
  intro d
  let ψ := algebraMap E[X] (PowerSeries E)
  have hψ : ψ.comp C = PowerSeries.C := by
    apply RingHom.ext
    intro c
    exact coe_C c
  have hf : f.comp C = C := by ext c; simp [f]
  have hx : ψ (f X) = PowerSeries.X + PowerSeries.C a := by
    change ((taylor a X : E[X]) : PowerSeries E) = _
    rw [taylor_X, Polynomial.coe_add, coe_X, coe_C]
  change ψ.mapMatrix (f.mapMatrix (U d)) * _ = ψ.mapMatrix _ * _
  unfold U
  rw [map_orbitMatrix, map_orbitMatrix, hx]
  change orbitMatrix q ((ψ.comp (f.comp C)).mapMatrix A) _ _ * _ =
    (ψ.comp C).mapMatrix (V ^ d) * _
  rw [hf, hψ]
  exact h d

omit [Fintype E] [Algebra F E] in
private lemma algebraic_indicator (q : ℕ) (A : Matrix ι ι E) (Z : Matrix ι ι (PowerSeries E))
    (hZ : ∀ i j, IsAlgebraic E[X] (Z i j)) :
    IsAlgebraic E[X] (matrixIndicator q (PowerSeries.C.mapMatrix A) Z) := by
  let S := Subalgebra.algebraicClosure E[X] (PowerSeries E)
  change (∏ i, ∏ j, (1 - (Z i j - PowerSeries.C (A i j)) ^ (q - 1))) ∈ S
  refine prod_mem fun i _ => prod_mem fun j _ => sub_mem (one_mem S)
    (pow_mem (sub_mem (show Z i j ∈ S from hZ i j) ?_) _)
  rw [← coe_C]
  exact S.algebraMap_mem (C (A i j))

private lemma formal_independence (hm : m.Monic) (ρ : AdjoinRoot m →ₐ[F] Matrix ι ι F)
    (hρ : Function.Injective ρ) (a : E) (v : (AdjoinRoot m)ˣ) (e : ℕ) (he₀ : 0 < e)
    (he : ∀ u : (AdjoinRoot m)ˣ, u ^ e = u) (hc : Fintype.card E = Fintype.card F ^ e)
    (Z : Matrix ι ι (PowerSeries E)) (hZ : PowerSeries.constantCoeff.mapMatrix Z = 1)
    (horb : ∀ d : ℕ, orbitMatrix (Fintype.card F)
      (PowerSeries.C.mapMatrix ((algebraMap F E).mapMatrix (ρ (AdjoinRoot.root m))))
      (PowerSeries.X + PowerSeries.C a) (d * e) * Z.map (· ^ (Fintype.card F ^ (d * e))) =
      PowerSeries.C.mapMatrix ((algebraMap F E).mapMatrix (ρ ((v : AdjoinRoot m) ^ d))) * Z)
    (p : (AdjoinRoot m)ˣ → E[X])
    (hz : ∑ g : (AdjoinRoot m)ˣ, p g • matrixIndicator (Fintype.card F)
      (PowerSeries.C.mapMatrix ((algebraMap F E).mapMatrix (ρ g))) Z = 0) : p = 0 := by
  let ψ := (Polynomial.coeToPowerSeries.ringHom : E[X] →+* PowerSeries E)
  let f := (ψ.comp (taylorAlgHom a).toRingHom).comp (mapRingHom (algebraMap F E))
  have hf : Function.Injective f := (Polynomial.coe_injective E).comp
    ((taylor_injective a).comp (Polynomial.map_injective (algebraMap F E)
      (algebraMap F E).injective))
  have hX : f X = PowerSeries.X + PowerSeries.C a := by simp [f, ψ]
  have hC : f.comp C = PowerSeries.C.comp (algebraMap F E) := by
    apply RingHom.ext
    intro x
    simp [f, ψ]
  let g := eval₂RingHom PowerSeries.C (f X)
  have hg : g = ψ.comp (taylorAlgHom a).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro x; simp [g, ψ]
    · simp [g, ψ, hX]
  let p' := fun i => taylor (-a) (p i)
  have hp (i) : (p' i).eval₂ PowerSeries.C (f X) = ψ (p i) := by
    change g (p' i) = _
    rw [hg]
    simp [p', taylor_taylor]
  have h := algebraic_orbit_independence hm ρ hρ f hf PowerSeries.C Z
    PowerSeries.constantCoeff hZ v e he₀ he hc (by rw [hX, hC]; exact horb) p' (by
      simp only [hp, hC]
      simp_rw [mul_comm _ (ψ _)]
      exact hz)
  funext i
  have hh := congrFun h i
  rw [hp] at hh
  exact coe_eq_zero_iff.mp hh

/-- For a faithful matrix representation modulo monic `m`, let `a` lie in a field with
`q^e` elements. Suppose `e` is positive and acts by the identity power on units, and the
length `e` orbit product at `a` represents a unit `v` with `v^r = 1`, `r>0`. There is a
constant `K` such that, writing `Q=q^(n*r*e)`, the indicators of unit residues on the
length `n*r*e` orbit at `X+a` have no nonzero relation modulo `X^Q` with polynomial
coefficients of degree at most `L` if `K*(L+1)<Q`. -/
public theorem orbit_jet_independence (hm : m.Monic) (ρ : AdjoinRoot m →ₐ[F] Matrix ι ι F)
    (hρ : Function.Injective ρ) (a : E) (v : (AdjoinRoot m)ˣ) (e r : ℕ)
    (he₀ : 0 < e) (hr : 0 < r) (he : ∀ u : (AdjoinRoot m)ˣ, u ^ e = u)
    (hc : Fintype.card E = Fintype.card F ^ e) (hrv : v ^ r = 1)
    (hv : orbitMatrix (Fintype.card F) ((algebraMap F E).mapMatrix (ρ (AdjoinRoot.root m))) a e =
      (algebraMap F E).mapMatrix (ρ v)) :
    let q := Fintype.card F
    let T := fun x => (algebraMap F E).mapMatrix (ρ x)
    let U := orbitMatrix q (C.mapMatrix (T (AdjoinRoot.root m))) (X + C a)
    ∃ K : ℕ, ∀ n L : ℕ, K * (L + 1) < q ^ (n * r * e) →
      ∀ p : (AdjoinRoot m)ˣ → E[X], (∀ g, (p g).natDegree ≤ L) →
      X ^ (q ^ (n * r * e)) ∣ ∑ g : (AdjoinRoot m)ˣ,
        p g * matrixIndicator q (C.mapMatrix (T g)) (U (n * r * e)) → p = 0 := by
  intro q T U
  have hv' : orbitMatrix q (T (AdjoinRoot.root m)) a e ^ r = 1 := by
    change orbitMatrix _ ((algebraMap F E).mapMatrix _) _ _ ^ _ = _
    rw [hv, ← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hrv, Units.val_one,
      map_one, map_one]
  obtain ⟨Z, hZ, hjet, horb⟩ := exists_orbit_limit (ρ (AdjoinRoot.root m)) a he₀ hr hc hv'
  let V := orbitMatrix q (T (AdjoinRoot.root m)) a e
  let w := fun g : (AdjoinRoot m)ˣ => matrixIndicator q (PowerSeries.C.mapMatrix (T g)) Z
  have hw := algebraic_entries q e Fintype.one_lt_card he₀ (T (AdjoinRoot.root m)) V a Z horb
  obtain ⟨K, hK⟩ := algebraic_order w (fun g => algebraic_indicator q _ _ hw)
  refine ⟨K, fun n L hL p hp hz => ?_⟩
  apply formal_independence hm ρ hρ a v e he₀ he hc Z hZ _ p
  · apply hK L _ hL p hp
    let ψ := (Polynomial.coeToPowerSeries.ringHom : E[X] →+* PowerSeries E)
    let π := jetMap E (q ^ (n * r * e))
    have hπ : π (ψ (X ^ (q ^ (n * r * e)))) = 0 := by
      rw [map_pow, show ψ X = PowerSeries.X from coe_X]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hdiv := map_dvd (π.comp ψ) hz
    rw [RingHom.comp_apply, hπ, zero_dvd_iff] at hdiv
    have hU : ψ.mapMatrix (U (n * r * e)) = orbitMatrix q (PowerSeries.C.mapMatrix
        (T (AdjoinRoot.root m))) (PowerSeries.X + PowerSeries.C a) (n * r * e) := by
      unfold U
      rw [map_orbitMatrix, map_add, show ψ X = PowerSeries.X from coe_X,
        show ψ (C a) = PowerSeries.C a from coe_C a]
      congr 1
      apply Matrix.ext
      intro i j
      exact coe_C _
    have hC (g : (AdjoinRoot m)ˣ) : ψ.mapMatrix (C.mapMatrix (T g)) =
        PowerSeries.C.mapMatrix (T g) := by
      apply Matrix.ext
      intro i j
      exact coe_C _
    change π (∑ g, ψ (p g) * w g) = 0
    change π (ψ _) = 0 at hdiv
    have hj : π.mapMatrix Z = π.mapMatrix (ψ.mapMatrix (U (n * r * e))) := by
      rw [hU]
      exact hjet n
    simp only [map_sum, map_mul, map_matrixIndicator, hC] at hdiv
    simp only [w, map_sum, map_mul, map_matrixIndicator, hj]
    exact hdiv
  · intro d
    specialize horb d
    rw [hv, ← map_pow, ← map_pow] at horb
    exact horb

end MetaMathlibExt.PolynomialCharacter
