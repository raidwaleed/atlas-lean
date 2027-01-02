/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# Critical values and discriminants of iterated polynomial fibers

Let `ψ` be a polynomial over a field `K`. The critical points of `ψ` in an extension field `L` are
the roots of its derivative, and the critical values are the values of `ψ` at the critical points.
If `L` is algebraically closed and `ψ` is not constant, the fiber `ψ(X) - β` has a multiple root
exactly when `β` is a critical value. If the degree of `ψ` is not zero in `K`, the discriminant of
`ψ(X) - t` in `X` is an explicit constant times the product of the factors `(t - β) ^ M β` over the
critical values `β`, where `M β` is the sum of the multiplicities of the critical points above `β`
as roots of the derivative. The last results apply this to the composition iterates `φ.comp^[n] X`
of a polynomial `φ`.

A polynomial in `X` whose coefficients are polynomials in `t` is an element of `K[X][X]` here: the
outer variable is `X`, and the inner one is `t`. So `ψ(X) - t` is `ψ.map C - C X`.

## Main definitions

* `Polynomial.criticalPoints`, `Polynomial.criticalValues`: the critical points and the critical
  values of a polynomial.
* `Polynomial.criticalValueWeight`: the sum of the multiplicities of the critical points above a
  critical value.
* `Polynomial.iterateFiber`: the polynomial `φ^{∘n}(X) - t`.

## Main results

* `Polynomial.mem_criticalValues_tfae`: the fibers with a multiple root.
* `Polynomial.map_discr_map_C_sub_C_X`: the discriminant of `ψ(X) - t`.
* `Polynomial.criticalValues_iterate_comp_X`: the critical values of an iterate.
* `Polynomial.map_discr_iterateFiber`: the discriminant of `φ^{∘n}(X) - t`.

## References

* W. Aitken, F. Hajir and C. Maire, IMRN 2005, no. 14, 855–880, doi:10.1155/IMRN.2005.855
-/

@[expose] public section

namespace Polynomial

section definitions

variable {K : Type*} [CommSemiring K] (ψ : K[X])

/-- **Critical points of a polynomial.** Let `ψ` be a polynomial over a commutative semiring `K` and
let `L` be a `K`-algebra. The critical points of `ψ` in `L` are the `r` in `L` with `ψ' (r) = 0`,
where `ψ'` is the formal derivative.

Source: W. Aitken, F. Hajir and C. Maire, IMRN 2005, no. 14, 855–880, doi:10.1155/IMRN.2005.855
((1.2), p. 857, and §2.1, pp. 859–860). -/
def criticalPoints (L : Type*) [Semiring L] [Algebra K L] : Set L :=
  {r | aeval r (derivative ψ) = 0}

/-- **Critical values of a polynomial.** Let `ψ` be a polynomial over a commutative semiring `K` and
let `L` be a `K`-algebra. The critical values of `ψ` in `L` are the values `ψ (r)` at the critical
points `r` of `ψ` in `L`. Two critical points with the same value give one critical value.

Source: W. Aitken, F. Hajir and C. Maire, IMRN 2005, no. 14, 855–880, doi:10.1155/IMRN.2005.855
((1.2), p. 857, and §2.1, pp. 859–860). -/
noncomputable def criticalValues (L : Type*) [Semiring L] [Algebra K L] : Set L :=
  (fun r => aeval r ψ) '' ψ.criticalPoints L

/-- **Weight of a critical value.** Let `ψ` be a polynomial over a commutative semiring `K`, let `L`
be a ring that is a `K`-algebra, and let `β` be in `L`. The weight of `β` is the sum, over the
critical points `r` of `ψ` in `L` with `ψ (r) = β`, of the multiplicity of `r` as a root of the
derivative `ψ'` over `L`. If infinitely many such `r` have a nonzero multiplicity, the weight is
`0`; this never happens when `L` is a field.

Source: W. Aitken, F. Hajir and C. Maire, IMRN 2005, no. 14, 855–880, doi:10.1155/IMRN.2005.855
(§2.1, (2.2)–(2.3), p. 860). -/
noncomputable def criticalValueWeight {L : Type*} [Ring L] [Algebra K L] (β : L) : ℕ :=
  ∑ᶠ r ∈ {r ∈ ψ.criticalPoints L | aeval r ψ = β},
    rootMultiplicity r ((derivative ψ).map (algebraMap K L))

/-- **Fiber of a composition iterate.** For a polynomial `φ` over a ring `K`, let `φ^{∘0} = X` and
`φ^{∘(n+1)} = φ ∘ φ^{∘n}`; the superscript denotes repeated substitution, not a power. The fiber is
the polynomial `φ^{∘n}(X) - t` in `X`, whose coefficients are polynomials in `t`. In Lean, `φ^{∘n}`
is `φ.comp^[n] X`.

Source: W. Aitken, F. Hajir and C. Maire, IMRN 2005, no. 14, 855–880, doi:10.1155/IMRN.2005.855
((1.1) and the definition before it, p. 856). -/
noncomputable def iterateFiber {K : Type*} [Ring K] (φ : K[X]) (n : ℕ) : K[X][X] :=
  (φ.comp^[n] X).map C - C X

end definitions

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]

section roots
variable {ψ : K[X]} (h : derivative ψ ≠ 0)
include h

private theorem map_derivative_ne : (derivative ψ).map (algebraMap K L) ≠ 0 := by
  rwa [Ne, Polynomial.map_eq_zero]

private theorem mem_criticalPoints_iff [DecidableEq L] (r : L) :
    r ∈ ψ.criticalPoints L ↔ r ∈ ((derivative ψ).aroots L).toFinset := by
  rw [Multiset.mem_toFinset, mem_aroots]
  exact ⟨fun hr => ⟨h, hr⟩, fun hr => hr.2⟩

private theorem criticalPoints_eq [DecidableEq L] :
    ψ.criticalPoints L = (((derivative ψ).aroots L).toFinset : Set L) :=
  Set.ext fun r => mem_criticalPoints_iff h r

private theorem criticalValues_eq [DecidableEq L] : ψ.criticalValues L =
    ((((derivative ψ).aroots L).map fun r => aeval r ψ).toFinset : Set L) := by
  rw [criticalValues, criticalPoints_eq h]
  ext β
  simp

private theorem weight_eq [DecidableEq L] (β : L) : ψ.criticalValueWeight β =
    (((derivative ψ).aroots L).map fun r => aeval r ψ).count β := by
  have h1 : {r ∈ ψ.criticalPoints L | aeval r ψ = β} =
      ((((derivative ψ).aroots L).filter fun r => β = aeval r ψ).toFinset : Set L) := by
    ext r
    rw [Set.mem_sep_iff, mem_criticalPoints_iff h]
    simp [eq_comm]
  rw [criticalValueWeight, h1, finsum_mem_coe_finset, Multiset.count_map,
    ← Multiset.toFinset_sum_count_eq]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Multiset.count_filter_of_pos (Multiset.of_mem_filter (Multiset.mem_toFinset.1 hr)), aroots,
    count_roots]

/-- The product over the critical values, grouped from the roots of the derivative. -/
private theorem finprod_eq :
    ∏ᶠ β ∈ ψ.criticalValues L, (X - C β : L[X]) ^ ψ.criticalValueWeight β =
      (((derivative ψ).aroots L).map fun r => X - C (aeval r ψ)).prod := by
  classical
  rw [criticalValues_eq h, finprod_mem_coe_finset]
  simp_rw [weight_eq h]
  have := Finset.prod_multiset_map_count (((derivative ψ).aroots L).map fun r => aeval r ψ)
    fun β => (X - C β : L[X])
  rw [← this, Multiset.map_map]
  rfl

end roots

section degree
variable {ψ : K[X]} (h : (ψ.natDegree : K) ≠ 0)
include h

private theorem natDegree_pos : 0 < ψ.natDegree :=
  Nat.pos_of_ne_zero fun h0 => h (by rw [h0, Nat.cast_zero])

private theorem coeff_derivative_ne : (derivative ψ).coeff (ψ.natDegree - 1) ≠ 0 ∧
    (derivative ψ).coeff (ψ.natDegree - 1) = ψ.natDegree * ψ.leadingCoeff := by
  have h1 := Nat.succ_pred_eq_of_pos (natDegree_pos h)
  have h2 : (derivative ψ).coeff (ψ.natDegree - 1) = ψ.natDegree * ψ.leadingCoeff := by
    rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel (natDegree_pos h), mul_comm]
    rfl
  refine ⟨?_, h2⟩
  rw [h2]
  exact mul_ne_zero h
    (leadingCoeff_ne_zero.2 fun h0 => h (by rw [h0, natDegree_zero, Nat.cast_zero]))

private theorem natDegree_derivative' : (derivative ψ).natDegree = ψ.natDegree - 1 :=
  le_antisymm (natDegree_derivative_le ψ) (le_natDegree_of_ne_zero (coeff_derivative_ne h).1)

private theorem leadingCoeff_derivative' :
    (derivative ψ).leadingCoeff = ψ.natDegree * ψ.leadingCoeff := by
  rw [leadingCoeff, natDegree_derivative' h, (coeff_derivative_ne h).2]

private theorem derivative_ne' : derivative ψ ≠ 0 := fun h0 =>
  (coeff_derivative_ne h).1 (by rw [h0, coeff_zero])

/-- **The derivative by its critical points.** Let `ψ` be a polynomial over a field `K` whose degree
is not zero in `K`, with leading coefficient `a`, and let `L` be an algebraically closed extension
field. Then `ψ` has finitely many critical points in `L`, and `ψ'` is `deg ψ * a` times the product
of the factors `(X - r) ^ m r` over these critical points `r`, where `m r` is the multiplicity of
`r` as a root of `ψ'`. -/
theorem finite_criticalPoints_and_map_derivative_eq [IsAlgClosed L] :
    (ψ.criticalPoints L).Finite ∧ (derivative ψ).map (algebraMap K L) =
      C (algebraMap K L (ψ.natDegree * ψ.leadingCoeff)) *
        ∏ᶠ r ∈ ψ.criticalPoints L,
          (X - C r) ^ rootMultiplicity r ((derivative ψ).map (algebraMap K L)) := by
  classical
  refine ⟨by rw [criticalPoints_eq (derivative_ne' h)]; exact Finset.finite_toSet _, ?_⟩
  have h1 := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.splits ((derivative ψ).map (algebraMap K L))).natDegree_eq_card_roots.symm
  rw [criticalPoints_eq (derivative_ne' h), finprod_mem_coe_finset, ← leadingCoeff_derivative' h,
    ← leadingCoeff_map (algebraMap K L)]
  conv_lhs => rw [← h1]
  rw [Finset.prod_multiset_map_count]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [count_roots]

end degree

private theorem natDegree_fiber (ψ : K[X]) (β : L) :
    (ψ.map (algebraMap K L) - C β).natDegree = ψ.natDegree := by
  rw [natDegree_sub_C, natDegree_map]

section criterion
variable [IsAlgClosed L]

/-- The discriminant of a nonconstant polynomial over an algebraically closed field vanishes exactly
at a common root of the polynomial and its derivative. -/
private theorem discr_eq_zero_iff' {f : L[X]} (hf : 0 < f.natDegree) :
    f.discr = 0 ↔ ∃ r : L, f.eval r = 0 ∧ (derivative f).eval r = 0 := by
  have hf0 : f ≠ 0 := fun h => by simp [h] at hf
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf0
  have h1 := resultant_deriv (natDegree_pos_iff_degree_pos.1 hf)
  -- the resultant with the formal degree `n - 1` of the derivative
  have hle : (derivative f).natDegree ≤ f.natDegree - 1 := natDegree_derivative_le f
  have h2 := resultant_add_right_deg (f := f) (g := derivative f) (m := f.natDegree)
    (n := (derivative f).natDegree) (f.natDegree - 1 - (derivative f).natDegree) le_rfl
  rw [Nat.add_sub_cancel' hle] at h2
  have h3 : f.discr = 0 ↔ f.resultant (derivative f) = 0 := by
    constructor
    · intro h
      rw [h, mul_zero] at h1
      rw [h1] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hl)
    · intro h
      rw [h, mul_zero] at h2
      rw [h2] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left
        (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hl)
  rw [h3, resultant_eq_zero_iff]
  constructor
  · rintro ⟨-, h⟩
    by_contra hcon
    push Not at hcon
    exact h ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L _ _).2 fun a => by
      by_cases ha : f.eval a = 0
      · exact Or.inr (by simpa using hcon a ha)
      · exact Or.inl (by simpa using ha))
  · rintro ⟨r, h4, h5⟩
    refine ⟨Or.inl hf0, fun ⟨a, b, hab⟩ => ?_⟩
    have := congrArg (eval r) hab
    simp [h4, h5] at this

/-- **A discriminant vanishes exactly at a repeated root.** Let `ψ` be a nonconstant polynomial over
a field `K`, let `L` be an algebraically closed extension field, and let `β` be in `L`. The
discriminant of `ψ(X) - β` is zero if and only if there is an `r` in `L` with `ψ (r) = β` and
`ψ' (r) = 0`.

Source: W. Aitken, F. Hajir and C. Maire, IMRN 2005, no. 14, 855–880, doi:10.1155/IMRN.2005.855
(§2.1, p. 860). -/
theorem discr_map_sub_C_eq_zero_iff {ψ : K[X]} (hψ : 0 < ψ.natDegree) (β : L) :
    (ψ.map (algebraMap K L) - C β).discr = 0 ↔
      ∃ r : L, aeval r ψ = β ∧ aeval r (derivative ψ) = 0 := by
  rw [discr_eq_zero_iff' (by rwa [natDegree_fiber])]
  simp only [eval_sub, eval_C, sub_eq_zero, derivative_sub, derivative_C, sub_zero, derivative_map,
    eval_map_algebraMap]

end criterion

section fiber
variable (ψ : K[X])

/-- The degree of `ψ(X) - t` in `X`. -/
private theorem natDegree_generic : (ψ.map C - C X : K[X][X]).natDegree = ψ.natDegree := by
  rw [natDegree_sub_C, natDegree_map_eq_of_injective C_injective]

private theorem leadingCoeff_generic {ψ : K[X]} (hψ : 0 < ψ.natDegree) :
    (ψ.map C - C X : K[X][X]).leadingCoeff = C ψ.leadingCoeff := by
  rw [leadingCoeff, natDegree_generic, coeff_sub, coeff_map, coeff_C_of_ne_zero hψ.ne', sub_zero]
  rfl

private theorem derivative_generic :
    derivative (ψ.map C - C X : K[X][X]) = (derivative ψ).map C := by
  rw [derivative_sub, derivative_C, sub_zero, derivative_map]

/-- The relation between resultant and discriminant for `ψ(X) - t`, after a ring homomorphism on the
polynomials in `t`. -/
private theorem resultant_generic {S : Type*} [CommRing S] (g : K[X] →+* S) {ψ : K[X]}
    (hψ : 0 < ψ.natDegree) :
    resultant ((ψ.map C - C X : K[X][X]).map g) (((derivative ψ).map C).map g) ψ.natDegree
        (ψ.natDegree - 1) =
      (-1) ^ (ψ.natDegree * (ψ.natDegree - 1) / 2) * g (C ψ.leadingCoeff) *
        g (ψ.map C - C X : K[X][X]).discr := by
  have h := resultant_deriv (f := (ψ.map C - C X : K[X][X]))
    (natDegree_pos_iff_degree_pos.1 (by rwa [natDegree_generic]))
  rw [natDegree_generic, leadingCoeff_generic hψ, derivative_generic] at h
  rw [resultant_map_map, h]
  simp

/-- The value at `β` of the discriminant in `t` is the discriminant of the fiber over `β`. -/
private theorem aeval_discr_generic {ψ : K[X]} (hψ : 0 < ψ.natDegree) (β : L) :
    aeval β (ψ.map C - C X : K[X][X]).discr = (ψ.map (algebraMap K L) - C β).discr := by
  have hc : (aeval β : K[X] →ₐ[K] L).toRingHom.comp C = algebraMap K L := by ext; simp
  have h1 := resultant_generic (aeval β : K[X] →ₐ[K] L).toRingHom hψ
  have h2 := resultant_deriv (f := ψ.map (algebraMap K L) - C β)
    (natDegree_pos_iff_degree_pos.1 (by rwa [natDegree_fiber ψ β]))
  have h3 : (ψ.map (algebraMap K L) - C β).leadingCoeff = algebraMap K L ψ.leadingCoeff := by
    rw [leadingCoeff, natDegree_fiber ψ β, coeff_sub, coeff_map, coeff_C_of_ne_zero hψ.ne',
      sub_zero]
    rfl
  rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hc, map_C] at h1
  rw [natDegree_fiber ψ β, h3, derivative_sub, derivative_C, sub_zero, derivative_map] at h2
  have h4 : (aeval β : K[X] →ₐ[K] L).toRingHom X = β := by simp
  have h5 : (aeval β : K[X] →ₐ[K] L).toRingHom (C ψ.leadingCoeff) =
      algebraMap K L ψ.leadingCoeff := by simp
  rw [h4, h5, h2] at h1
  have h6 : (algebraMap K L ψ.leadingCoeff) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact leadingCoeff_ne_zero.2 fun h0 => by simp [h0] at hψ
  exact (mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h6) h1).symm

/-- **Which fibers of a polynomial have a repeated root?** Let `ψ` be a nonconstant polynomial over
a field `K`, let `L` be an algebraically closed extension field, and let `β` be in `L`. The
following conditions are equivalent.

1. `β` is a critical value of `ψ`.
2. `ψ(X) - β` has a root in `L` of multiplicity greater than one.
3. There is an `r` in `L` with `ψ (r) = β` and `ψ' (r) = 0`.
4. `β` is a root of the polynomial in `t` given by the discriminant of `ψ(X) - t` in `X`.

Source: W. Aitken, F. Hajir and C. Maire, IMRN 2005, no. 14, 855–880, doi:10.1155/IMRN.2005.855
(§2.1, pp. 859–860). -/
theorem mem_criticalValues_tfae [IsAlgClosed L] {ψ : K[X]} (hψ : 0 < ψ.natDegree) (β : L) :
    List.TFAE [β ∈ ψ.criticalValues L,
      ∃ r : L, 1 < (ψ.map (algebraMap K L) - C β).rootMultiplicity r,
      ∃ r : L, aeval r ψ = β ∧ aeval r (derivative ψ) = 0,
      aeval β (ψ.map C - C X : K[X][X]).discr = 0] := by
  tfae_have 1 ↔ 3 := ⟨fun ⟨r, h1, h2⟩ => ⟨r, h2, h1⟩, fun ⟨r, h1, h2⟩ => ⟨r, h2, h1⟩⟩
  tfae_have 3 ↔ 4 := by rw [aeval_discr_generic hψ, discr_map_sub_C_eq_zero_iff hψ]
  tfae_have 2 ↔ 3 := by
    have h0 : ψ.map (algebraMap K L) - C β ≠ 0 := fun h => by
      have := natDegree_fiber ψ β
      rw [h, natDegree_zero] at this
      omega
    refine exists_congr fun r => ?_
    rw [one_lt_rootMultiplicity_iff_isRoot h0]
    simp [IsRoot, sub_eq_zero]
  tfae_finish

/-- **The discriminant of a polynomial fiber by critical values.** Let `ψ` be a polynomial over a
field `K` whose degree `n` is not zero in `K`, with leading coefficient `a`, and let `L` be an
algebraically closed extension field. The discriminant of `ψ(X) - t` in `X`, as a polynomial in `t`
over `L`, is `(-1) ^ ((n - 1) * (n - 2) / 2) * n ^ n * a ^ (n - 1)` times the product of the factors
`(t - β) ^ M β` over the critical values `β` of `ψ` in `L`, where `M β` is the weight of `β`.

Source: W. Aitken, F. Hajir and C. Maire, IMRN 2005, no. 14, 855–880, doi:10.1155/IMRN.2005.855
(§3, Proposition 3.1, (3.3), p. 865). -/
theorem map_discr_map_C_sub_C_X [IsAlgClosed L] {ψ : K[X]} (h : (ψ.natDegree : K) ≠ 0) :
    (ψ.map C - C X : K[X][X]).discr.map (algebraMap K L) =
      C (algebraMap K L ((-1) ^ ((ψ.natDegree - 1) * (ψ.natDegree - 2) / 2) *
          (ψ.natDegree : K) ^ ψ.natDegree * ψ.leadingCoeff ^ (ψ.natDegree - 1))) *
        ∏ᶠ β ∈ ψ.criticalValues L, (X - C β) ^ ψ.criticalValueWeight β := by
  classical
  have hψ := natDegree_pos h
  set n := ψ.natDegree with hn
  set a := ψ.leadingCoeff with ha
  have ha0 : a ≠ 0 := leadingCoeff_ne_zero.2 fun h0 => by simp [hn, h0] at hψ
  rw [finprod_eq (derivative_ne' h)]
  -- everything takes place over `L[X]`, the variable being `t`
  set F : L[X][X] := (ψ.map (algebraMap K L)).map C - C X with hF
  set G : L[X][X] := ((derivative ψ).map (algebraMap K L)).map C with hG
  have hc : (mapRingHom (algebraMap K L)).comp C = C.comp (algebraMap K L) := by
    ext; simp
  have h1 := resultant_generic (mapRingHom (algebraMap K L)) hψ
  rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hc, map_C, coe_mapRingHom,
    map_X, map_C, ← Polynomial.map_map, ← Polynomial.map_map, ← hF, ← hG, ← hn, ← ha] at h1
  -- the resultant in the other order, by evaluation at the roots of the derivative
  have hGd : G.natDegree = n - 1 := by
    rw [hG, natDegree_map_eq_of_injective C_injective, natDegree_map, natDegree_derivative' h]
  have hGl : G.leadingCoeff = C (algebraMap K L (n * a)) := by
    rw [hG, leadingCoeff_map_of_injective C_injective, leadingCoeff_map, leadingCoeff_derivative' h]
  have hGs : ((derivative ψ).map (algebraMap K L)).Splits := IsAlgClosed.splits _
  have hFd : F.natDegree ≤ n := by
    rw [hF, natDegree_sub_C, natDegree_map_eq_of_injective C_injective, natDegree_map]
  have h2 := resultant_eq_prod_eval G F n hFd (hGs.map C)
  have hroots : G.roots = ((derivative ψ).aroots L).map C := by
    rw [hG, hGs.roots_map C]
  have h3 : (G.roots.map fun x => F.eval x).prod =
      (-1) ^ (n - 1) * (((derivative ψ).aroots L).map fun r => X - C (aeval r ψ)).prod := by
    have hcard : Multiset.card ((derivative ψ).aroots L) = n - 1 := by
      rw [aroots, ← hGs.natDegree_eq_card_roots, natDegree_map, natDegree_derivative' h]
    rw [hroots, Multiset.map_map, ← hcard, ← Multiset.card_map (fun r => X - C (aeval r ψ)),
      ← Multiset.prod_map_neg, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
    simp [hF, eval_map_algebraMap]
  rw [resultant_comm, ← hGd, h2, h3, hGl, hGd] at h1
  have ha' : (C (algebraMap K L a) : L[X]) ≠ 0 := by
    rwa [Ne, C_eq_zero, map_eq_zero]
  refine mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero (n * (n - 1) / 2) (neg_ne_zero.2 (one_ne_zero (α := L[X])))) ha') ?_
  rw [← h1]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hψ.ne'
  rw [hm, Nat.succ_eq_add_one, Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega]
  have e1 : ((-1 : L[X])) ^ ((m + 1) * m) = 1 :=
    Even.neg_one_pow (by rw [mul_comm]; exact Nat.even_mul_succ_self m)
  have e2 : ((-1 : L[X])) ^ ((m + 1) * m / 2) * (-1) ^ (m * (m - 1) / 2) = (-1) ^ m := by
    rw [← pow_add]
    have h4 : (m + 1) * m / 2 + m * (m - 1) / 2 = m * m := by
      have h5 : 2 ∣ (m + 1) * m := by
        rw [mul_comm]; exact (Nat.even_mul_succ_self m).two_dvd
      have h6 : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
      rw [← Nat.add_div_of_dvd_right h5]
      refine Nat.div_eq_of_eq_mul_left two_pos ?_
      rcases m with _ | k
      · rfl
      · rw [Nat.add_sub_cancel]; ring
    rw [h4]
    rcases Nat.even_or_odd m with h5 | h5
    · rw [h5.neg_one_pow, (h5.mul_left m).neg_one_pow]
    · rw [h5.neg_one_pow, (h5.mul h5).neg_one_pow]
  rw [e1, ← e2]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

end fiber

section iterate
variable (φ : K[X])

/-- The value of the composition iterate `φ^{∘n}` at `x` is the `n`-th iterate of `x ↦ φ (x)`. -/
private theorem aeval_iterate_comp_X (n : ℕ) (x : L) :
    aeval x (φ.comp^[n] X) = (fun y => aeval y φ)^[n] x := by
  simp [aeval_def]

/-- At a value `t₀` in an extension field, the roots in `X` of `φ^{∘n}(X) - t` are the solutions of
`φ^{∘n}(x) = t₀`. -/
theorem isRoot_iterateFiber_iff (n : ℕ) (t₀ x : L) :
    ((iterateFiber φ n).map (aeval t₀ : K[X] →ₐ[K] L).toRingHom).IsRoot x ↔
      (fun y => aeval y φ)^[n] x = t₀ := by
  have hc : (aeval t₀ : K[X] →ₐ[K] L).toRingHom.comp C = algebraMap K L := by ext; simp
  rw [IsRoot.def, iterateFiber, Polynomial.map_sub, Polynomial.map_map, hc, map_C, eval_sub, eval_C,
    sub_eq_zero, eval_map_algebraMap, aeval_iterate_comp_X]
  simp

variable {φ}

/-- **Degree and leading coefficient of the iterated map.** Let `φ` be a polynomial over a field, of
degree `d ≥ 2` and with leading coefficient `a`. For every `n`, the composition iterate `φ^{∘n}` has
degree `d ^ n`, the integer `d ^ n - 1` is divisible by `d - 1`, and the leading coefficient of
`φ^{∘n}` is `a ^ ((d ^ n - 1) / (d - 1))`.

Source: W. Aitken, F. Hajir and C. Maire, IMRN 2005, no. 14, 855–880, doi:10.1155/IMRN.2005.855
(§3, proof of Proposition 3.2, p. 866). -/
theorem natDegree_and_leadingCoeff_iterate_comp_X (hφ : 2 ≤ φ.natDegree) (n : ℕ) :
    (φ.comp^[n] X).natDegree = φ.natDegree ^ n ∧ φ.natDegree - 1 ∣ φ.natDegree ^ n - 1 ∧
      (φ.comp^[n] X).leadingCoeff =
        φ.leadingCoeff ^ ((φ.natDegree ^ n - 1) / (φ.natDegree - 1)) := by
  have h1 (n : ℕ) : (φ.comp^[n] X).natDegree = φ.natDegree ^ n := by
    rw [natDegree_iterate_comp, natDegree_X, mul_one]
  refine ⟨h1 n, by simpa using Nat.sub_dvd_pow_sub_pow φ.natDegree 1 n, ?_⟩
  rw [← Nat.geomSum_eq hφ]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', leadingCoeff_comp (by rw [h1]; positivity), ih, ← pow_mul,
      ← pow_succ', geom_sum_succ, mul_comm φ.natDegree]

/-- **Critical values of an iterate as a union of images.** Let `φ` be a nonconstant polynomial over
a field `K` and let `L` be an algebraically closed extension field. The critical values of `φ^{∘n}`
in `L` are the union, for `0 ≤ j < n`, of the images of the critical values of `φ` under the `j`-th
iterate of `x ↦ φ (x)`.

Source: W. Aitken, F. Hajir and C. Maire, IMRN 2005, no. 14, 855–880, doi:10.1155/IMRN.2005.855
(§1, p. 857, after Theorem 1.1). -/
theorem criticalValues_iterate_comp_X [IsAlgClosed L] (hφ : 0 < φ.natDegree) (n : ℕ) :
    (φ.comp^[n] X).criticalValues L =
      ⋃ j ∈ Finset.range n, (fun y => aeval y φ)^[j] '' φ.criticalValues L := by
  have hsurj : Function.Surjective fun y : L => aeval y φ := fun t => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (φ.map (algebraMap K L) - C t) (by
      rw [degree_eq_natDegree fun h => ?_, natDegree_fiber]
      · exact_mod_cast hφ.ne'
      · have := natDegree_fiber φ t
        rw [h, natDegree_zero] at this
        omega)
    exact ⟨x, by simpa [IsRoot, sub_eq_zero] using hx⟩
  induction n with
  | zero => simp [criticalValues, criticalPoints]
  | succ n ih =>
    have h1 : (φ.comp^[n + 1] X).criticalValues L =
        (fun y => aeval y φ) '' (φ.comp^[n] X).criticalValues L ∪ φ.criticalValues L := by
      ext β
      simp only [criticalValues, criticalPoints, Function.iterate_succ_apply', derivative_comp,
        aeval_mul, aeval_comp, mul_eq_zero, Set.mem_image, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨r, h2 | h2, rfl⟩
        · exact Or.inl ⟨_, ⟨r, h2, rfl⟩, rfl⟩
        · exact Or.inr ⟨_, h2, rfl⟩
      · rintro (⟨_, ⟨r, h2, rfl⟩, rfl⟩ | ⟨s, h2, rfl⟩)
        · exact ⟨r, Or.inl h2, rfl⟩
        · obtain ⟨r, hr⟩ := hsurj.iterate n s
          rw [← aeval_iterate_comp_X] at hr
          exact ⟨r, Or.inr (by rwa [hr]), by rw [hr]⟩
    rw [h1, ih, Set.image_iUnion₂]
    ext β
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro (⟨j, hj, h2⟩ | h2)
      · exact ⟨j + 1, by omega, by rwa [Function.iterate_succ', Set.image_comp]⟩
      · exact ⟨0, by omega, by simpa using h2⟩
    · rintro ⟨_ | j, hj, h2⟩
      · exact Or.inr (by simpa using h2)
      · exact Or.inl ⟨j, by omega, by rwa [Function.iterate_succ', Set.image_comp] at h2⟩

/-- **The exact discriminant of an iterated polynomial fiber.** Let `φ` be a polynomial over a field
`K`, of degree `d ≥ 2` that is not zero in `K` and with leading coefficient `a`, and let `L` be an
algebraically closed extension field. For every `n`, the number `(d ^ n - 1) * (d ^ n - 2)` is even,
`(d ^ n - 1) ^ 2` is divisible by `d - 1`, and the discriminant of `φ^{∘n}(X) - t` in `X`, as a
polynomial in `t` over `L`, is
`(-1) ^ ((d ^ n - 1) * (d ^ n - 2) / 2) * d ^ (n * d ^ n) * a ^ ((d ^ n - 1) ^ 2 / (d - 1))` times
the product of the factors `(t - β) ^ M β` over the critical values `β` of `φ^{∘n}` in `L`, where
`M β` is the weight of `β` for `φ^{∘n}`.

Source: W. Aitken, F. Hajir and C. Maire, IMRN 2005, no. 14, 855–880, doi:10.1155/IMRN.2005.855
(§3, Proposition 3.2, (3.5), p. 866). -/
theorem map_discr_iterateFiber [IsAlgClosed L] (hφ : 2 ≤ φ.natDegree) (h : (φ.natDegree : K) ≠ 0)
    (n : ℕ) : 2 ∣ (φ.natDegree ^ n - 1) * (φ.natDegree ^ n - 2) ∧
    φ.natDegree - 1 ∣ (φ.natDegree ^ n - 1) ^ 2 ∧
    (iterateFiber φ n).discr.map (algebraMap K L) =
      C (algebraMap K L ((-1) ^ ((φ.natDegree ^ n - 1) * (φ.natDegree ^ n - 2) / 2) *
          (φ.natDegree : K) ^ (n * φ.natDegree ^ n) *
          φ.leadingCoeff ^ ((φ.natDegree ^ n - 1) ^ 2 / (φ.natDegree - 1)))) *
        ∏ᶠ β ∈ (φ.comp^[n] X).criticalValues L,
          (X - C β) ^ (φ.comp^[n] X).criticalValueWeight β := by
  obtain ⟨h1, h3, h2⟩ := natDegree_and_leadingCoeff_iterate_comp_X hφ n
  have h4 := map_discr_map_C_sub_C_X (L := L) (ψ := φ.comp^[n] X)
    (by rw [h1, Nat.cast_pow]; exact pow_ne_zero n h)
  rw [h1, h2, ← pow_mul, Nat.div_mul_right_comm h3, ← sq, Nat.cast_pow, ← pow_mul] at h4
  refine ⟨?_, dvd_pow h3 two_ne_zero, h4⟩
  rw [show φ.natDegree ^ n - 2 = φ.natDegree ^ n - 1 - 1 by omega]
  exact (Nat.even_mul_pred_self _).two_dvd

end iterate
end Polynomial
