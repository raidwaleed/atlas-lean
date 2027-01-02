/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.ResidueIndicators
public import MathlibExt.NumberTheory.FunctionField.ResidueOrbit

/-!
# Specializing an orbit equation

Reduction at a large prime followed by a power of Frobenius fixes the coefficient
polynomials and transforms the unknown matrix by a residue translation.
-/

open Polynomial Matrix

namespace MetaMathlibExt.PolynomialCharacter

variable {F E S B ι : Type*} [Field F] [Fintype F] [Field E] [Fintype E]
    [CommRing S] [CommRing B] [Fintype ι] [DecidableEq ι] {m : F[X]}

omit [Fintype F] in
private lemma large_prime_unit (hm : m.Monic) {P : F[X]} (hi : Irreducible P)
    (hd : m.natDegree < P.natDegree) : IsUnit (AdjoinRoot.mk m P) := by
  obtain ⟨a, b, hab⟩ := hi.coprime_iff_not_dvd.mpr
    (fun h => hd.not_ge (natDegree_le_of_dvd h hm.ne_zero))
  have h := congrArg (AdjoinRoot.mk m) hab
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at h
  exact isUnit_of_dvd_one ⟨_, h.symm.trans (mul_comm _ _)⟩

private lemma frob_maps (φ : F →+* S) (π : S →+* B) (n : ℕ) :
    ∃ τ : S →+* B, ∀ x, τ x = π (x ^ (Fintype.card F ^ n)) := by
  let := φ.toAlgebra
  refine ⟨π.comp (FiniteField.frobeniusAlgHom F S ^ n).toRingHom, fun x => ?_⟩
  change π ((FiniteField.frobeniusAlgHom F S ^ n) x) = _
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

private lemma fixed_coeff (κ : E →+* S) (π τ : S →+* B) {x : S} (hx : τ x = π x)
    {d : ℕ} (hτ : ∀ y, τ y = π (y ^ (Fintype.card E ^ d))) (p : E[X]) :
    τ (p.eval₂ κ x) = π (p.eval₂ κ x) := by
  have hκ : τ.comp κ = π.comp κ := by
    ext a
    rw [RingHom.comp_apply, hτ, ← map_pow, FiniteField.pow_card_pow, RingHom.comp_apply]
  rw [hom_eval₂, hκ, hx, hom_eval₂]

variable [Fintype (AdjoinRoot m)ˣ]

/-- Let `t` be an element of a domain over a finite field, and suppose every nonzero
value in the domain survives reduction modulo `P(t)` for all irreducibles of sufficiently
large degree. Let `ρ` be a faithful representation modulo a monic polynomial, `v` a unit,
and `Z` a matrix specializing to the identity over a nontrivial ring. Suppose a block
length `e` acts by the identity power on units and the coefficient field has `q^e` elements.
If all orbit products of length `d * e` at `t` times the corresponding Frobenius powers of
`Z` equal `ρ(v^d) * Z`, no nonzero family of polynomial values over the coefficient field
annihilates the unit indicators at `Z`. -/
public theorem orbit_indicator_independence [IsDomain S] [Nontrivial B] (hm : m.Monic)
    (ρ : AdjoinRoot m →ₐ[F] Matrix ι ι F) (hρ : Function.Injective ρ)
    (φ : F →+* S) (κ : E →+* S) (t : S) (Z : Matrix ι ι S)
    (ε : S →+* B) (hε : ε.mapMatrix Z = 1) (v : (AdjoinRoot m)ˣ)
    (e : ℕ) (he : ∀ u : (AdjoinRoot m)ˣ, u ^ e = u)
    (hE : Fintype.card E = Fintype.card F ^ e)
    (hred : ∀ W : S, W ≠ 0 → ∃ N : ℕ, ∀ P : F[X], Irreducible P →
      N < P.natDegree → ¬ P.eval₂ φ t ∣ W)
    (horb : ∀ d : ℕ, orbitMatrix (Fintype.card F) (φ.mapMatrix (ρ (AdjoinRoot.root m))) t
        (d * e) * Z.map (· ^ (Fintype.card F ^ (d * e))) =
      φ.mapMatrix (ρ ((v : AdjoinRoot m) ^ d)) * Z)
    (p : (AdjoinRoot m)ˣ → E[X])
    (hz : ∑ g : (AdjoinRoot m)ˣ, matrixIndicator (Fintype.card F) (φ.mapMatrix (ρ g)) Z *
      (p g).eval₂ κ t = 0) : (fun g => (p g).eval₂ κ t) = 0 := by
  let rep := φ.mapMatrix.comp ρ.toRingHom
  refine indicator_independence hm rep Z _ v ρ.toRingHom hρ ε (ε.comp φ) hε (fun _ => rfl) ?_ hz
  intro W hw
  obtain ⟨N, hN⟩ := hred W hw
  refine ⟨max N m.natDegree, fun P hp hi hd => ?_⟩
  let I := Ideal.span {P.eval₂ φ t}
  let π := Ideal.Quotient.mk I
  have hπ : π W ≠ 0 := fun h => hN P hi (max_lt_iff.mp hd).1
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨τ, hτ⟩ := frob_maps φ π (P.natDegree * e)
  have ht : P.eval₂ (π.comp φ) (π t) = 0 := by
    rw [← hom_eval₂]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hτt : τ t = π t := by
    rw [hτ, map_pow, fixed_root _ hi ht]
  refine ⟨I, π, τ, hπ, ?_, ?_, ?_⟩
  · intro y
    ext i j
    change τ (φ (ρ y i j)) = π (φ (ρ y i j))
    rw [hτ, ← map_pow, FiniteField.pow_card_pow]
  · intro g
    apply fixed_coeff κ π τ hτt (d := P.natDegree) _ (p g)
    intro y
    rw [hE, ← pow_mul, mul_comm e, hτ]
  · have hu := large_prime_unit hm hi (max_lt_iff.mp hd).2
    have hv : (AdjoinRoot.mk m P) ^ e = AdjoinRoot.mk m P := by
      exact congrArg Units.val (he hu.unit)
    have hU := orbitMatrix_root ρ (π.comp φ) P hp hi (π t) ht e
    rw [← map_pow, ← map_pow, hv] at hU
    have hZ : π.mapMatrix (Z.map (· ^ (Fintype.card F ^ (P.natDegree * e)))) = τ.mapMatrix Z := by
      ext i j
      exact (hτ _).symm
    have h := congrArg π.mapMatrix (horb P.natDegree)
    rw [map_mul, map_orbitMatrix, hZ] at h
    change orbitMatrix _ ((π.comp φ).mapMatrix _) _ _ * _ = _ at h
    rw [hU] at h
    exact h

end MetaMathlibExt.PolynomialCharacter
