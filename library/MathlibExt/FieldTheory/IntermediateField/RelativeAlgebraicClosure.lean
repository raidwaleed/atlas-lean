/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Intermediate fields and the degree of the relative algebraic closure

For a field extension `L / E`, the intermediate fields of the relative algebraic closure of `E`
in `L` are the intermediate fields of `L / E` that are algebraic over `E`. If `L / E` is finitely
generated, the degree of the relative algebraic closure over `E` is at most the degree of `L` over
`E(T)`, for any transcendence basis `T` of `L / E`, and the latter is finite.
-/

public section

open IntermediateField

namespace algebraicClosure

variable (E L : Type*) [Field E] [Field L] [Algebra E L]

/-- **Intermediate fields inside the relative algebraic closure.** Let `L / E` be a field extension
and let `algebraicClosure E L` be the subfield of the elements of `L` that are algebraic over `E`.
Sending an intermediate field `H` of `algebraicClosure E L / E` to its image in `L` is an order
isomorphism, for inclusion, onto the intermediate fields of `L / E` that are algebraic over `E`.
Its inverse sends such a field `F` to its preimage in `algebraicClosure E L`. -/
theorem exists_orderIso_intermediateField :
    ∃ e : IntermediateField E (algebraicClosure E L) ≃o
        {F : IntermediateField E L // Algebra.IsAlgebraic E F},
      (∀ H, ((e H : IntermediateField E L) : Set L) =
          Subtype.val '' (H : Set (algebraicClosure E L))) ∧
        ∀ F, (e.symm F : Set (algebraicClosure E L)) =
          Subtype.val ⁻¹' ((F : IntermediateField E L) : Set L) := by
  refine ⟨{
    toFun := fun H => ⟨lift H, (le_algebraicClosure_iff E L _).1 (lift_le H)⟩
    invFun := fun F => restrict ((le_algebraicClosure_iff E L _).2 F.2)
    left_inv := fun H => lift_injective _ (lift_restrict _)
    right_inv := fun F => Subtype.ext (lift_restrict _)
    map_rel_iff' := fun {H H'} => ⟨fun h x hx => (mem_lift x).1 (h ((mem_lift x).2 hx)), ?_⟩ },
    fun H => rfl, fun F => ?_⟩
  · rintro h _ ⟨y, hy, rfl⟩
    exact ⟨y, h hy, rfl⟩
  · exact Set.ext fun x => mem_restrict _ x

variable {E L}

/-- If a combination `∑ p_k(T) a_k` with polynomials `p_k` over `E` vanishes, where `T` is
algebraically independent over `E` and the `a_k` are algebraic over `E` and linearly independent
over `E`, then every `p_k` is zero. -/
private theorem eq_zero_of_sum_aeval_mul_eq_zero {T : Set L}
    (hT : AlgebraicIndependent E ((↑) : T → L)) {κ : Type*} {a : κ → algebraicClosure E L}
    (ha : LinearIndependent E a) (s : Finset κ) (p : κ → MvPolynomial T E)
    (h : ∑ k ∈ s, MvPolynomial.aeval ((↑) : T → L) (p k) * (a k : L) = 0) :
    ∀ k ∈ s, p k = 0 := by
  have hT' : AlgebraicIndependent (algebraicClosure E L) ((↑) : T → L) := hT.algebraicClosure
  set P : MvPolynomial T (algebraicClosure E L) :=
    ∑ k ∈ s, MvPolynomial.C (a k) * MvPolynomial.map (algebraMap E (algebraicClosure E L)) (p k)
    with hP
  have hP0 : P = 0 := by
    apply hT'
    rw [map_zero, hP, map_sum, ← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_map_algebraMap, mul_comm]
    rfl
  intro k hk
  ext m
  have hm : ∑ i ∈ s, (p i).coeff m • a i = 0 := by
    have h1 : P.coeff m = (0 : MvPolynomial T (algebraicClosure E L)).coeff m := by rw [hP0]
    rw [hP, MvPolynomial.coeff_sum] at h1
    change _ = (0 : algebraicClosure E L) at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, Algebra.smul_def, mul_comm]
  exact linearIndependent_iff'.1 ha s _ hm k hk

/-- **Independence over a purely transcendental subextension.** Let `T` be a subset of `L` that is
algebraically independent over `E`. Elements of `L` that are algebraic over `E` and linearly
independent over `E` are linearly independent over the subfield `E(T)` as well. -/
theorem linearIndependent_adjoin {T : Set L} (hT : AlgebraicIndependent E ((↑) : T → L))
    {κ : Type*} {a : κ → algebraicClosure E L} (ha : LinearIndependent E a) :
    LinearIndependent (adjoin E T) (fun k => (a k : L)) := by
  classical
  rw [linearIndependent_iff']
  intro s r hr
  -- write each coefficient as a quotient of polynomials in `T` with a nonzero denominator
  have hfrac : ∀ k, ∃ u v : MvPolynomial T E, MvPolynomial.aeval ((↑) : T → L) v ≠ 0 ∧
      (r k : L) = MvPolynomial.aeval ((↑) : T → L) u / MvPolynomial.aeval ((↑) : T → L) v := by
    intro k
    obtain ⟨u, v, huv⟩ := (mem_adjoin_iff E (r k : L)).1 (r k).2
    by_cases hv : MvPolynomial.aeval ((↑) : T → L) v = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [huv, show MvPolynomial.aeval Subtype.val v = (0 : L) from hv, div_zero, map_zero,
        zero_div]
    · exact ⟨u, v, hv, huv⟩
  choose u v hv huv using hfrac
  -- multiply the relation by all denominators
  have hsum : ∑ k ∈ s, MvPolynomial.aeval ((↑) : T → L) (u k * ∏ i ∈ s.erase k, v i) *
      (a k : L) = 0 := by
    calc ∑ k ∈ s, MvPolynomial.aeval ((↑) : T → L) (u k * ∏ i ∈ s.erase k, v i) * (a k : L)
        = (∏ i ∈ s, MvPolynomial.aeval ((↑) : T → L) (v i)) * ∑ k ∈ s, (r k : L) * (a k : L) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [huv k, map_mul, map_prod,
            ← Finset.mul_prod_erase s (fun i => MvPolynomial.aeval ((↑) : T → L) (v i)) hk]
          have := hv k
          field_simp
      _ = 0 := by
          rw [show ∑ k ∈ s, (r k : L) * (a k : L) = 0 from hr, mul_zero]
  intro k hk
  have hprod : ∏ i ∈ s.erase k, v i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ h => hv i (by rw [h, map_zero])
  have huk : u k = 0 :=
    (mul_eq_zero.1 (eq_zero_of_sum_aeval_mul_eq_zero hT ha s _ hsum k hk)).resolve_right hprod
  apply Subtype.ext
  rw [huv k, huk, map_zero, zero_div]
  rfl

/-- **The degree of the relative algebraic closure.** Let `L / E` be a finitely generated field
extension, let `T` be a transcendence basis of `L / E`, possibly empty, and let
`algebraicClosure E L` be the subfield of the elements of `L` that are algebraic over `E`. Elements
of `algebraicClosure E L` that are linearly independent over `E` are linearly independent over
`E(T)`. So the degree of `algebraicClosure E L` over `E` is at most the degree of `L` over `E(T)`,
and the latter is finite. -/
theorem rank_le_rank_adjoin_of_isTranscendenceBasis [Algebra.EssFiniteType E L] {T : Set L}
    (hT : IsTranscendenceBasis E ((↑) : T → L)) :
    (∀ (m : ℕ) (a : Fin m → algebraicClosure E L), LinearIndependent E a →
        LinearIndependent (adjoin E T) fun i => (a i : L)) ∧
      Module.rank E (algebraicClosure E L) ≤ Module.rank (adjoin E T) L ∧
      Module.rank (adjoin E T) L < Cardinal.aleph0 := by
  refine ⟨fun m a ha => linearIndependent_adjoin hT.1 ha, ?_, ?_⟩
  · have hb := (Module.Free.chooseBasis E (algebraicClosure E L)).linearIndependent
    have h := (linearIndependent_adjoin hT.1 hb).cardinal_le_rank
    rwa [(Module.Free.chooseBasis E (algebraicClosure E L)).mk_eq_rank''] at h
  · obtain ⟨z, hz⟩ : (⊤ : IntermediateField E L).FG := fg_top E L
    have halg : Algebra.IsAlgebraic (adjoin E T) L := by
      have := hT.isAlgebraic_field
      rwa [Subtype.range_coe] at this
    have h1 : FiniteDimensional (adjoin E T) (adjoin (adjoin E T) (z : Set L)) :=
      finiteDimensional_adjoin fun y _ => (halg.isAlgebraic y).isIntegral
    have h2 : adjoin (adjoin E T) (z : Set L) = ⊤ := by
      rw [_root_.eq_top_iff]
      intro y _
      have hy : y ∈ adjoin E (z : Set L) := by rw [hz]; exact mem_top
      have hle : adjoin E (z : Set L) ≤ (adjoin (adjoin E T) (z : Set L)).restrictScalars E := by
        rw [adjoin_le_iff]; exact subset_adjoin _ _
      exact hle hy
    rw [h2] at h1
    have h3 : FiniteDimensional (adjoin E T) L :=
      Module.Finite.equiv (topEquiv (F := adjoin E T) (E := L)).toLinearEquiv
    exact Module.rank_lt_aleph0 _ _

end algebraicClosure
