/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Binary Goppa codes

The binary Goppa code of a support `L` of distinct field elements and a Goppa polynomial `g`, the
binary words whose rational syndrome vanishes modulo `g`, and its binary parity-check matrices.

## Main definitions

* `IsBinaryGoppaCode`: a binary linear code is the code of the support `L` and the polynomial `g`
  when its words are exactly those whose rational syndrome vanishes modulo `g`.
* `binaryGoppaCode`: that code, with its parity-check matrices over every `𝔽₂`-basis of the field
  and its dimension bound.

## Implementation notes

The code is the kernel of the `𝔽₂`-linear syndrome map. Because `g` does not vanish on the
support, `X - α` is invertible modulo `g` for each support element `α`. Let `g` be monic of degree
`t`, let `l < t`, and let `p` be the remainder modulo `g` of `X ^ l / (X - α)`. Then
`p * (X - α) - X ^ l` is `g` times the coefficient of degree `t - 1` of `p`, so evaluating at `α`
shows that this coefficient is `-α ^ l / g(α)`. The coefficient of degree `t - 1` of the
remainder of `X ^ l` times the syndrome is therefore the negative of the parity check
`∑ cᵢ αᵢ ^ l / g(αᵢ)`. These coefficients vanish together only on the zero remainder, which gives
the converse.

## References

* [Classic McEliece team, *Classic McEliece: conservative code-based cryptography: cryptosystem
  specification* (§4.2, steps 1 and 2, pp. 6–7)][classicmceliece2022spec]
* [Classic McEliece team, *Classic McEliece: conservative code-based cryptography: guide for
  security reviewers* (§§2.1–2.2, pp. 4–5)][classicmceliece2022guide]
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace Cslib.CodingTheory

-- The code of the support `L` and the polynomial `g`: a word `c` belongs to it exactly when
-- `∑ i, c i / (X - L i) = 0` in `K[X] ⧸ (g)`.
@[nolint docBlame]
def IsBinaryGoppaCode {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (L : Fin n → K) (g : K[X]) (code : LinearCode (ZMod 2) (Fin n)) : Prop :=
  ∀ c : Fin n → ZMod 2, c ∈ code ↔
    ∑ i : Fin n, algebraMap (ZMod 2) (AdjoinRoot g) (c i) *
      Ring.inverse (AdjoinRoot.mk g (X - C (L i))) = 0

-- The code of the support `L` and the polynomial `g`, for an irreducible `g`.
@[nolint docBlame]
def IsIrreducibleBinaryGoppaCode {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (L : Fin n → K) (g : K[X]) (code : LinearCode (ZMod 2) (Fin n)) : Prop :=
  Irreducible g ∧ IsBinaryGoppaCode L g code

namespace BinaryGoppaCode

open AdjoinRoot

variable {K : Type*} [Field K] {g : K[X]}

/-- If `g(a) ≠ 0`, then `X - a` is a unit modulo `g`. -/
private theorem isUnit_mk_X_sub_C {a : K} (ha : g.eval a ≠ 0) : IsUnit (mk g (X - C a)) := by
  refine isUnit_of_mul_isUnit_left (y := mk g (g /ₘ (X - C a))) ?_
  rw [← map_mul, X_sub_C_mul_divByMonic_eq_sub_modByMonic, modByMonic_X_sub_C_eq_C_eval, map_sub,
    mk_self, zero_sub, mk_C]
  exact ((IsUnit.mk0 _ ha).map (of g)).neg

/-- For `g` monic with `g(a) ≠ 0` and `l < deg g`, the coefficient of degree `deg g - 1` of the
remainder modulo `g` of `X ^ l / (X - a)` is `-a ^ l / g(a)`. -/
private theorem coeff_modByMonicHom_X_pow_mul_inverse (hg : g.Monic)
    {a : K} (ha : g.eval a ≠ 0) {l : ℕ} (hl : l < g.natDegree) :
    (modByMonicHom hg (mk g (X ^ l) * Ring.inverse (mk g (X - C a)))).coeff
      (g.natDegree - 1) = -(a ^ l * (g.eval a)⁻¹) := by
  obtain ⟨f, hf⟩ := mk_surjective (mk g (X ^ l) * Ring.inverse (mk g (X - C a)))
  have hdeg := degree_modByMonic_lt f hg
  rw [← mk_leftInverse hg (mk g f), modByMonicHom_mk] at hf
  rw [← hf, modByMonicHom_mk, (modByMonic_eq_self_iff hg).2 hdeg]
  set p := f %ₘ g
  rw [degree_eq_natDegree hg.ne_zero, degree_lt_iff_coeff_zero] at hdeg
  have hzero : p * (X - C a) - X ^ l - C (p.coeff (g.natDegree - 1)) * g = 0 := by
    refine eq_zero_of_dvd_of_degree_lt (p := g) (dvd_sub (mk_eq_mk.1 ?_) (dvd_mul_left ..)) ?_
    · rw [map_mul, hf, mul_assoc, Ring.inverse_mul_cancel _ (isUnit_mk_X_sub_C ha), mul_one]
    · rw [degree_eq_natDegree hg.ne_zero, degree_lt_iff_coeff_zero]
      rintro (_ | k) hk
      · omega
      rw [coeff_sub, coeff_sub, coeff_mul_X_sub_C, coeff_X_pow, coeff_C_mul, hdeg _ hk]
      obtain hk' | hk' := hk.eq_or_lt
      · simp [hk', hk' ▸ hl.ne', hk' ▸ hg.coeff_natDegree]
      · simp [hdeg k (by omega), coeff_eq_zero_of_natDegree_lt hk', (hl.trans hk').ne']
  have heval := congrArg (evalRingHom a) hzero
  simp only [map_sub, map_mul, map_pow, map_zero, coe_evalRingHom, eval_X, eval_C, sub_self,
    mul_zero] at heval
  field_simp
  linear_combination -heval

/-- For `g` monic, an element of `K[X] ⧸ (g)` whose remainders of `X ^ l` times it have zero
coefficient of degree `deg g - 1`, for every `l < deg g`, is zero. -/
private theorem eq_zero_of_forall_coeff (hg : g.Monic) (z : AdjoinRoot g)
    (h : ∀ l < g.natDegree, (modByMonicHom hg (mk g (X ^ l) * z)).coeff (g.natDegree - 1) = 0) :
    z = 0 := by
  obtain ⟨f, rfl⟩ := mk_surjective z
  rw [← mk_leftInverse hg (mk g f), modByMonicHom_mk] at h ⊢
  by_contra hne
  have hp0 : f %ₘ g ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  have hdeg := natDegree_lt_natDegree hp0 (degree_modByMonic_lt f hg)
  obtain ⟨l, hl⟩ : ∃ l, g.natDegree - 1 = (f %ₘ g).natDegree + l :=
    Nat.exists_eq_add_of_le (by omega)
  have hc := h l (by omega)
  rw [← map_mul, modByMonicHom_mk, (modByMonic_eq_self_iff hg).2
    (degree_lt_degree (by rw [natDegree_X_pow_mul _ hp0]; omega)), hl, coeff_X_pow_mul] at hc
  exact hp0 (leadingCoeff_eq_zero.mp hc)

/-- The rational syndrome `∑ i, w i / (X - L i)` vanishes modulo `g` exactly when
`∑ i, w i * L i ^ l / g(L i) = 0` for every `l < deg g`. -/
private theorem sum_mul_inverse_eq_zero_iff (hg : g.Monic) {n : ℕ}
    (L : Fin n → K) (hroot : ∀ i, g.eval (L i) ≠ 0) (w : Fin n → K) :
    ∑ i, of g (w i) * Ring.inverse (mk g (X - C (L i))) = 0 ↔
      ∀ l : Fin g.natDegree, ∑ i, w i * ((L i) ^ (l : ℕ) * (g.eval (L i))⁻¹) = 0 := by
  have hφ : ∀ l < g.natDegree, (modByMonicHom hg (mk g (X ^ l) *
      ∑ i, of g (w i) * Ring.inverse (mk g (X - C (L i))))).coeff (g.natDegree - 1) =
      -∑ i, w i * ((L i) ^ l * (g.eval (L i))⁻¹) := by
    intro l hl
    rw [Finset.mul_sum, map_sum, finsetSum_coeff, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, LinearMap.map_smul,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      coeff_modByMonicHom_X_pow_mul_inverse hg (hroot i) hl]
    ring
  constructor
  · intro h l
    have hl := hφ l l.isLt
    rw [h, mul_zero, map_zero, coeff_zero] at hl
    exact neg_eq_zero.mp hl.symm
  · intro h
    refine eq_zero_of_forall_coeff hg _ fun l hl => ?_
    rw [hφ l hl, h ⟨l, hl⟩, neg_zero]

/-- A word passes the binary parity checks of a basis `b` exactly when
`∑ i, c i * L i ^ l / g(L i) = 0` in `K` for every `l < t`. -/
private theorem mem_ofParityCheck_iff [Algebra (ZMod 2) K] {m n t : ℕ}
    (b : Module.Basis (Fin m) (ZMod 2) K) (L : Fin n → K) (c : Fin n → ZMod 2) :
    c ∈ LinearCode.ofParityCheck (fun (p : Fin t × Fin m) (i : Fin n) =>
        b.repr ((L i) ^ (p.1 : ℕ) * (g.eval (L i))⁻¹) p.2) ↔
      ∀ l : Fin t, ∑ i, algebraMap (ZMod 2) K (c i) * ((L i) ^ (l : ℕ) * (g.eval (L i))⁻¹) =
        0 := by
  change Matrix.mulVec _ c = 0 ↔ _
  simp_rw [← b.repr.map_eq_zero_iff, Finsupp.ext_iff, ← Algebra.smul_def]
  refine (funext_iff.trans Prod.forall).trans (forall_congr' fun l => forall_congr' fun r => ?_)
  simp [Matrix.mulVec, dotProduct, mul_comm]

end BinaryGoppaCode

/-- **Binary Goppa codes as parity-check kernels.** Let `m, t, n : ℕ`, let `K` be a finite field
with `2^m` elements (which forces `m ≥ 1` since a field has at least two elements) equipped with its
`𝔽₂`-algebra structure, let `L : Fin n → K` be any tuple of elements, and let `g : K[X]` be monic of
degree `t` with `g.eval (L i) ≠ 0` for every `i` (the classical setting takes `t ≥ 1`,
`1 ≤ n ≤ 2^m`, and injective `L`; the parity-check kernel and dimension bound hold without those
restrictions).
The binary Goppa code `Γ(L, g)` is the `𝔽₂`-linear subspace
`{c : Fin n → 𝔽₂ | ∑ i, c i / (X - L i) = 0 mod g}`.
Here `𝔽₂ = ZMod 2`, coefficients are mapped by the canonical algebra map, reduction modulo
`g` is represented by `AdjoinRoot g = K[X]/(g)`, and division uses `Ring.inverse` in this
quotient ring. For every `𝔽₂`-basis `b : Module.Basis (Fin m) (ZMod 2) K`, the code equals
`LinearCode.ofParityCheck H`, where the `mt × n` binary matrix has rows indexed by
`Fin t × Fin m` and entries
`H (j, r) i = b.repr ((L i) ^ (j : ℕ) * (g.eval (L i))⁻¹) r`.
Its dimension satisfies `n - m * t ≤ Module.finrank (ZMod 2) code`, where natural-number
subtraction is truncated at zero, giving the lower bound `max(0, n - mt)`.
When `g` is irreducible, this is called an irreducible binary Goppa code,
as recorded by `IsIrreducibleBinaryGoppaCode`.

Source: F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
North-Holland, 1977, Chapter 12, Section 3.

Source: R. Overbeck and N. Sendrier, "Code-based cryptography", in *Post-Quantum Cryptography*,
Springer, 2009, Chapter 4, Section 2, DOI [10.1007/978-3-540-88702-7_4](https://doi.org/10.1007/978-3-540-88702-7_4). -/
noncomputable def binaryGoppaCode (m t n : ℕ) (K : Type*) [Field K] [Fintype K]
    [Algebra (ZMod 2) K] (hcard : Fintype.card K = 2 ^ m)
    (L : Fin n → K) (g : K[X])
    (hmonic : g.Monic) (hdegree : g.natDegree = t) (hroot : ∀ i, g.eval (L i) ≠ 0) :
    {code : LinearCode (ZMod 2) (Fin n) //
      IsBinaryGoppaCode L g code ∧
      (∀ b : Module.Basis (Fin m) (ZMod 2) K,
        code = LinearCode.ofParityCheck
          (fun (p : Fin t × Fin m) (i : Fin n) =>
            b.repr ((L i) ^ (p.1 : ℕ) * (g.eval (L i))⁻¹) p.2)) ∧
      n - m * t ≤ Module.finrank (ZMod 2) code} :=
  ⟨LinearMap.ker (Fintype.linearCombination (ZMod 2)
      fun i => Ring.inverse (AdjoinRoot.mk g (X - C (L i)))), by
    subst hdegree
    have hsyn : ∀ c : Fin n → ZMod 2,
        Fintype.linearCombination (ZMod 2) (fun i => Ring.inverse (AdjoinRoot.mk g (X - C (L i))))
            c = ∑ i : Fin n, algebraMap (ZMod 2) (AdjoinRoot g) (c i) *
              Ring.inverse (AdjoinRoot.mk g (X - C (L i))) := fun c => by
      rw [Fintype.linearCombination_apply]
      simp only [Algebra.smul_def]
    have hmem : ∀ c : Fin n → ZMod 2, c ∈ LinearMap.ker (Fintype.linearCombination (ZMod 2)
        fun i => Ring.inverse (AdjoinRoot.mk g (X - C (L i)))) ↔
          ∀ l : Fin g.natDegree, ∑ i, algebraMap (ZMod 2) K (c i) *
            ((L i) ^ (l : ℕ) * (g.eval (L i))⁻¹) = 0 := fun c => by
      rw [LinearMap.mem_ker, hsyn]
      exact BinaryGoppaCode.sum_mul_inverse_eq_zero_iff hmonic L hroot _
    have hpc : ∀ b : Module.Basis (Fin m) (ZMod 2) K,
        LinearMap.ker (Fintype.linearCombination (ZMod 2)
          fun i => Ring.inverse (AdjoinRoot.mk g (X - C (L i)))) =
        LinearCode.ofParityCheck (fun (p : Fin g.natDegree × Fin m) (i : Fin n) =>
          b.repr ((L i) ^ (p.1 : ℕ) * (g.eval (L i))⁻¹) p.2) := fun b => by
      ext c
      rw [hmem, BinaryGoppaCode.mem_ofParityCheck_iff]
    refine ⟨fun c => by rw [LinearMap.mem_ker, hsyn], hpc, ?_⟩
    have hfin : Module.finrank (ZMod 2) K = m := by
      have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
      rw [hcard, ZMod.card] at h
      exact (Nat.pow_right_injective le_rfl h).symm
    set H : Matrix (Fin g.natDegree × Fin m) (Fin n) (ZMod 2) :=
      fun p i => (Module.finBasisOfFinrankEq (ZMod 2) K hfin).repr
        ((L i) ^ (p.1 : ℕ) * (g.eval (L i))⁻¹) p.2 with hH
    rw [hpc (Module.finBasisOfFinrankEq (ZMod 2) K hfin), ← hH, LinearCode.finrank_ofParityCheck,
      Fintype.card_fin]
    have hrank := Matrix.rank_le_card_height H
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hrank
    rw [mul_comm m]
    omega⟩

end Cslib.CodingTheory
