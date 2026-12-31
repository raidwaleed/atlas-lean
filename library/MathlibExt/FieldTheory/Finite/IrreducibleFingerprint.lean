/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Fingerprinting by random irreducible polynomials: the counting bound

Rabin (*Fingerprinting by random polynomials*, Harvard Aiken Computation Laboratory TR-15-81,
1981) fingerprints a bit string `x₁ … xₙ` by the residue of `a(t) = x₁ t^(n-1) + ⋯ + xₙ` modulo a
randomly chosen irreducible polynomial `p(t)` of degree `k` over `ℤ₂`. A fingerprint collision
`a ≡ b (mod p)` with `a ≠ b` means `p ∣ a - b`. The error analysis of his Theorem 3 rests on one
counting fact (his equation (6)): a nonzero polynomial `H` has at most `deg H / k` distinct monic
irreducible factors of degree `k`, because their product divides `H`.

* `card_filter_dvd_mul_le_natDegree`: for any finite set `S` of monic irreducible polynomials of
  degree at least `k` over a field, or more generally over a domain with unique factorisation,
  `#{f ∈ S | f ∣ H} · k ≤ deg H` for `H ≠ 0`.
* `card_filter_exists_dvd_mul_le_sum_natDegree`: the same for the polynomials dividing some
  nonzero member of a finite family `g i`, with `∑ deg (g i)` on the right. With `g i = a - aᵢ`
  (pattern against the `i`-th text window, `deg ≤ n`) this is Rabin's
  `ℓ k = deg P ≤ deg H ≤ n m` for the number `ℓ` of irreducible `p` that produce an error.

Dividing by the number of monic irreducible polynomials of degree `k` gives the error
probability of Theorem 3. For prime `k` that number is `(2^k - 2)/k` over `ℤ₂` (Rabin's Lemma 1,
`ncard_monic_irreducible_zmod_two_of_prime`), and `(p^k - p)/k` over `ℤ/pℤ`
(`ncard_monic_irreducible_mul_of_prime`). The proof is Rabin's: every `α ∈ GF(p^k) ∖ 𝔽_p` has a
minimal polynomial of degree dividing `k`, hence equal to `k`; every monic irreducible `f` of
degree `k` has a root in `GF(p^k)` (since `𝔽_p[X]/(f)` has `p^k` elements, it is isomorphic to
`GF(p^k)`); and the roots of `f` there are `k` distinct elements, all with minimal polynomial `f`.

The counting bounds hold over every domain with unique factorisation (every field among them),
for every `k` and for polynomials of degree at least `k`; Rabin's bound, over `ℤ₂` and for degree
exactly `k`, is the special case. The irreducible count holds over every prime field, which is more
general than the source's `ℤ₂`.
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Fingerprint

open Polynomial

variable {K : Type*} [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

open Classical in
/-- **At most `deg H / k` irreducible factors of degree at least `k`.** Let `K` be a domain with
unique factorisation, for instance a field, let `S` be a finite set of monic irreducible
polynomials of degree at least `k` over `K` and let `H ≠ 0`. The members of `S` that divide `H`
number at most `deg H / k`, in the form `#{f ∈ S | f ∣ H} · k ≤ deg H`: they are pairwise
non-associated primes of `K[X]`, so their product divides `H` (Rabin, *Fingerprinting by random
polynomials*, TR-15-81, 1981, proof of Theorem 3, equation (6)). Rabin's bound, over `ℤ₂` for
polynomials of degree exactly `k`, is the special case. -/
theorem card_filter_dvd_mul_le_natDegree (S : Finset K[X]) (k : ℕ)
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f ∧ k ≤ f.natDegree) {H : K[X]} (hH : H ≠ 0) :
    (S.filter (· ∣ H)).card * k ≤ H.natDegree := by
  set T := S.filter (· ∣ H) with hT
  have hTS : ∀ f ∈ T, f.Monic ∧ Irreducible f ∧ k ≤ f.natDegree ∧ f ∣ H := fun f hf =>
    ⟨(hS f (Finset.mem_filter.1 hf).1).1, (hS f (Finset.mem_filter.1 hf).1).2.1,
      (hS f (Finset.mem_filter.1 hf).1).2.2, (Finset.mem_filter.1 hf).2⟩
  -- The members of `T` are primes of `K[X]`, no two associated, so their product divides `H`.
  have hprod : ∀ U ⊆ T, (∏ f ∈ U, f) ∣ H := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | insert a U haU ih =>
      intro hsub
      have ha := hTS a (hsub (Finset.mem_insert_self a U))
      have hU := ih ((Finset.subset_insert a U).trans hsub)
      have hprime : Prime a := UniqueFactorizationMonoid.irreducible_iff_prime.mp ha.2.1
      have hndvd : ¬ a ∣ ∏ f ∈ U, f := by
        intro hdvd
        obtain ⟨b, hb, hab⟩ := hprime.exists_mem_finset_dvd hdvd
        have hb' := hTS b (hsub (Finset.mem_insert_of_mem hb))
        have := eq_of_monic_of_associated ha.1 hb'.1 (ha.2.1.associated_of_dvd hb'.2.1 hab)
        exact haU (this ▸ hb)
      obtain ⟨Q, hQ⟩ := hU
      have haQ : a ∣ Q := by
        rcases hprime.dvd_or_dvd (hQ ▸ ha.2.2.2) with h | h
        · exact absurd h hndvd
        · exact h
      obtain ⟨Q', hQ'⟩ := haQ
      rw [Finset.prod_insert haU]
      exact ⟨Q', by rw [hQ, hQ']; ring⟩
  have hdeg : T.card * k ≤ (∏ f ∈ T, f).natDegree := by
    rw [natDegree_prod_of_monic T (fun f => f) fun f hf => (hTS f hf).1]
    calc T.card * k = ∑ _f ∈ T, k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ f ∈ T, f.natDegree := Finset.sum_le_sum fun f hf => (hTS f hf).2.2.1
  exact hdeg.trans (natDegree_le_of_dvd (hprod T le_rfl) hH)

open Classical in
/-- **The fingerprint error count.** Let `K` be a domain with unique factorisation, for instance a
field, let `S` be a finite set of monic irreducible polynomials of degree at least `k` over `K` and
let `g i` (`i ∈ I`) be a finite family of polynomials. The members of `S` that divide some nonzero
`g i` number at most `(∑ deg (g i)) / k`. With `g i = a - aᵢ`, the
difference between the pattern polynomial and the `i`-th text window, these are exactly the
moduli for which the fingerprint algorithm reports a false match, and the bound is Rabin's
`ℓ k = deg P ≤ deg H ≤ n m` (*Fingerprinting by random polynomials*, TR-15-81, 1981, proof of
Theorem 3, equations (5) and (6)). Rabin's bound, over `ℤ₂` for moduli of degree exactly `k`, is
the special case. -/
theorem card_filter_exists_dvd_mul_le_sum_natDegree (S : Finset K[X]) (k : ℕ)
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f ∧ k ≤ f.natDegree) {ι : Type*} (I : Finset ι)
    (g : ι → K[X]) :
    (S.filter fun f => ∃ i ∈ I, g i ≠ 0 ∧ f ∣ g i).card * k ≤ ∑ i ∈ I, (g i).natDegree := by
  set J := I.filter fun i => g i ≠ 0
  set H := ∏ i ∈ J, g i
  have hH : H ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => (Finset.mem_filter.1 hi).2
  have hsub : (S.filter fun f => ∃ i ∈ I, g i ≠ 0 ∧ f ∣ g i) ⊆ S.filter (· ∣ H) := by
    intro f hf
    obtain ⟨hfS, i, hi, hgi, hdvd⟩ := Finset.mem_filter.1 hf
    refine Finset.mem_filter.2 ⟨hfS, hdvd.trans ?_⟩
    exact Finset.dvd_prod_of_mem g (Finset.mem_filter.2 ⟨hi, hgi⟩)
  have hdegH : H.natDegree ≤ ∑ i ∈ I, (g i).natDegree := by
    rw [natDegree_prod _ _ fun i hi => (Finset.mem_filter.1 hi).2]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  calc (S.filter fun f => ∃ i ∈ I, g i ≠ 0 ∧ f ∣ g i).card * k
      ≤ (S.filter (· ∣ H)).card * k := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ H.natDegree := card_filter_dvd_mul_le_natDegree S k hS hH
    _ ≤ ∑ i ∈ I, (g i).natDegree := hdegH

/-- **Monic irreducible polynomials of prime degree over `ℤ/pℤ`.** For primes `p` and `k`, the
number `N` of monic irreducible polynomials of degree `k` over `ℤ/pℤ` satisfies `N k = p^k - p`:
the `p^k - p` elements of `GF(p^k)` outside `ℤ/pℤ` fall into the root sets of these polynomials,
`k` in each. This is the proof of Rabin's Lemma 1 (*Fingerprinting by random polynomials*,
TR-15-81, 1981, Section 2), given there for `p = 2`. -/
theorem ncard_monic_irreducible_mul_of_prime (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k.Prime) :
    Set.ncard {f : (ZMod p)[X] | f.Monic ∧ Irreducible f ∧ f.natDegree = k} * k = p ^ k - p := by
  classical
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p k hk.ne_zero
  have hfin : Module.finrank (ZMod p) K = k := GaloisField.finrank p hk.ne_zero
  have hint : ∀ α : K, IsIntegral (ZMod p) α := fun α => Algebra.IsIntegral.isIntegral α
  -- the degree of a minimal polynomial is `1` or `k`
  have hdeg : ∀ α : K, (minpoly (ZMod p) α).natDegree = 1 ∨ (minpoly (ZMod p) α).natDegree = k := by
    intro α
    rw [← IntermediateField.adjoin.finrank (hint α)]
    apply hk.eq_one_or_self_of_dvd
    have h := Module.finrank_mul_finrank (ZMod p) (IntermediateField.adjoin (ZMod p) {α}) K
    rw [hfin] at h
    exact ⟨_, h.symm⟩
  -- every monic irreducible polynomial of degree `k` has a root in `K`
  have hroot : ∀ f : (ZMod p)[X], f.Monic → Irreducible f → f.natDegree = k →
      ∃ β : K, aeval β f = 0 := by
    intro f hmon hirr hdk
    have : Fact (Irreducible f) := ⟨hirr⟩
    let pb := AdjoinRoot.powerBasis hirr.ne_zero
    have : Module.Finite (ZMod p) (AdjoinRoot f) := pb.finite
    have : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod p)
    let _ : Fintype (AdjoinRoot f) := Fintype.ofFinite _
    have hcA : Fintype.card (AdjoinRoot f) = p ^ k := by
      rw [Module.card_fintype pb.basis, ZMod.card, Fintype.card_fin]
      simp [pb, AdjoinRoot.powerBasis_dim, hdk]
    let e := FiniteField.algEquivOfCardEq p (hcA.trans hcard.symm)
    refine ⟨e (AdjoinRoot.root f), ?_⟩
    rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply]
    simp
  -- the elements outside `ZMod p`
  let A : Finset K := Finset.univ.filter fun α => α ∉ (algebraMap (ZMod p) K).range
  have hrange : (Finset.univ.filter fun α : K => α ∈ (algebraMap (ZMod p) K).range).card = p := by
    have : (Finset.univ.filter fun α : K => α ∈ (algebraMap (ZMod p) K).range) =
        Finset.univ.image (algebraMap (ZMod p) K) := by
      ext α; simp [RingHom.mem_range]
    rw [this, Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective, Finset.card_univ,
      ZMod.card]
  have hA : A.card = p ^ k - p := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
      (fun α => α ∈ (algebraMap (ZMod p) K).range)
    rw [Finset.card_univ, hcard, hrange] at h
    change (Finset.univ.filter fun α : K => α ∉ (algebraMap (ZMod p) K).range).card = p ^ k - p
    omega
  have hk1 : k ≠ 1 := hk.one_lt.ne'
  -- the set of polynomials is the image of `A` under `minpoly`
  have hT : {f : (ZMod p)[X] | f.Monic ∧ Irreducible f ∧ f.natDegree = k} =
      ((A.image fun α => minpoly (ZMod p) α : Finset _) : Set _) := by
    ext f
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, A,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hmon, hirr, hdk⟩
      obtain ⟨β, hβ⟩ := hroot f hmon hirr hdk
      have hmin := minpoly.eq_of_irreducible_of_monic hirr hβ hmon
      refine ⟨β, ?_, hmin.symm⟩
      rw [← minpoly.natDegree_eq_one_iff, ← hmin, hdk]
      exact hk1
    · rintro ⟨α, hα, rfl⟩
      refine ⟨minpoly.monic (hint α), minpoly.irreducible (hint α), ?_⟩
      rcases hdeg α with h | h
      · exact absurd (minpoly.natDegree_eq_one_iff.1 h) hα
      · exact h
  rw [hT, Set.ncard_coe_finset]
  -- each fibre is the root set, of size `k`
  have hfib : ∀ f ∈ A.image (fun α => minpoly (ZMod p) α),
      (A.filter fun α => minpoly (ZMod p) α = f).card = k := by
    intro f hf
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hf
    have hdk : (minpoly (ZMod p) α).natDegree = k := by
      rcases hdeg α with h | h
      · exact absurd (minpoly.natDegree_eq_one_iff.1 h) (Finset.mem_filter.1 hα).2
      · exact h
    have heq : (A.filter fun β => minpoly (ZMod p) β = minpoly (ZMod p) α) =
        ((minpoly (ZMod p) α).rootSet K).toFinset := by
      ext β
      simp only [Finset.mem_filter, A, Finset.mem_univ, true_and, Set.mem_toFinset,
        Polynomial.mem_rootSet]
      constructor
      · rintro ⟨-, h⟩
        rw [← h]
        exact ⟨minpoly.ne_zero (hint β), minpoly.aeval _ _⟩
      · rintro ⟨-, h⟩
        have hmin := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (hint α)) h
          (minpoly.monic (hint α))
        refine ⟨?_, hmin.symm⟩
        rw [← minpoly.natDegree_eq_one_iff, ← hmin, hdk]
        exact hk1
    rw [heq, Set.toFinset_card]
    rw [card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable (ZMod p) α)
      (Normal.splits inferInstance α), hdk]
  rw [← hA, Finset.card_eq_sum_card_image (fun α => minpoly (ZMod p) α) A,
    Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- **Monic irreducible polynomials of prime degree over `ℤ₂`.** For a prime `k`, the number of
monic irreducible polynomials `x^k + a_{k-1} x^(k-1) + ⋯ + a₀ ∈ ℤ₂[x]` is `(2^k - 2)/k` (Rabin,
*Fingerprinting by random polynomials*, TR-15-81, 1981, Section 2, Lemma 1). For example `k = 2`
gives `1` (`x² + x + 1`) and `k = 3` gives `2`. -/
theorem ncard_monic_irreducible_zmod_two_of_prime {k : ℕ} (hk : k.Prime) :
    Set.ncard {f : (ZMod 2)[X] | f.Monic ∧ Irreducible f ∧ f.natDegree = k} = (2 ^ k - 2) / k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← ncard_monic_irreducible_mul_of_prime 2 hk, Nat.mul_div_cancel _ hk.pos]

end MetaMathlibExt.Fingerprint
