/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Lasker
public import MathlibExt.RingTheory.Ideal.SymbolicPower
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Symbolic powers, primary decomposition and flat extension

Let `P` be a prime ideal of a commutative ring. For `n ≥ 1` its `n`th symbolic power is the
component with radical `P` in every irredundant primary decomposition of `P ^ n` with distinct
radicals. So it equals `P ^ n` if and only if `P ^ n` is primary. This holds when `P` is maximal,
but not always. Symbolic powers commute with a flat extension under which `P` stays prime, and those
of a radical ideal are determined by its minimal primes.

## Main results

* `Ideal.symbolicPower_mem_decomposition_and_isLeast`: the symbolic power as a primary component.
* `Ideal.pow_eq_symbolicPower_iff_isPrimary`: when an ordinary power is a symbolic power.
* `Ideal.mk_X_mem_symbolicPower_and_notMem_pow`: an example where it is not.
* `Ideal.map_symbolicPower_of_flat`: flat extensions.
* `Ideal.IsRadical.iInf_comap_map_pow_eq`: symbolic powers of a radical ideal.

## References

* Eloísa Grifo, *Symbolic Powers*, November 2019 notes, PDF of June 4, 2020, pp. 4–6.
* Eloísa Grifo, *Topics in commutative algebra: Symbolic Powers*, May 7–11, 2018, pp. 3–5.
* [Andreas Gathmann, *Commutative Algebra* (Proposition 8.34, p. 78)][gathmann2014commutative]
* [The Stacks Project Authors, *The Stacks Project* (Tags 0313 and 0BC0)][stacks-project]
-/

public section

open Finset

namespace Ideal

variable {R : Type*} [CommRing R]

/-- An element `a` lies in the symbolic power if and only if `s a` lies in `P ^ n` for some `s`
outside `P`. -/
private theorem mem_symbolicPower_iff (P : Ideal R) [P.IsPrime] {n : ℕ} {a : R} :
    a ∈ P.symbolicPower n ↔ ∃ s ∉ P, s * a ∈ P ^ n := by
  rw [symbolicPower, mem_comap, IsLocalization.mem_map_algebraMap_iff P.primeCompl]
  constructor
  · rintro ⟨⟨b, s⟩, h⟩
    rw [← map_mul] at h
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P)).1 h
    refine ⟨c * s, (c * s).2, ?_⟩
    rw [mul_assoc, mul_comm (s : R) a, hc]
    exact mul_mem_left _ _ b.2
  · rintro ⟨s, hs, h⟩
    exact ⟨⟨⟨s * a, h⟩, ⟨s, hs⟩⟩, by rw [← map_mul, mul_comm]⟩

/-- **Recovering symbolic powers of a radical ideal from its minimal primes.** Let `I` be a radical
ideal of a commutative ring `R`, and let `n` be a natural number. In the minimal-prime convention,
the `n`th symbolic power of `I` is the intersection, over the minimal primes `P` of `I`, of the
inverse images in `R` of the ideals that `I ^ n` generates in the localizations of `R` at `P`. It
equals the intersection of the `n`th symbolic powers of the minimal primes of `I`. The ring need not
be Noetherian. If `I` is the whole ring, it has no minimal primes and both sides are the whole ring.

Source: Eloísa Grifo, *Symbolic Powers*, November 2019 notes, PDF of June 4, 2020, Definition 1.15
and Remark 1.17, pp. 4–5 (contraction at the minimal primes). The form without a Noetherian
assumption is derived here. -/
theorem IsRadical.iInf_comap_map_pow_eq {I : Ideal R} (hI : I.IsRadical) (n : ℕ) :
    ⨅ (P : Ideal R) (_ : P.IsPrime) (_ : P ∈ I.minimalPrimes),
        ((I ^ n).map (algebraMap R (Localization.AtPrime P))).comap
          (algebraMap R (Localization.AtPrime P)) =
      ⨅ (P : Ideal R) (_ : P.IsPrime) (_ : P ∈ I.minimalPrimes), P.symbolicPower n := by
  refine iInf_congr fun P => iInf_congr fun hP => iInf_congr fun h => ?_
  have h1 : I.map (algebraMap R (Localization.AtPrime P)) =
      P.map (algebraMap R (Localization.AtPrime P)) := by
    refine le_antisymm (map_mono h.1.2) (map_le_iff_le_comap.2 fun x hx => ?_)
    rw [← hI.radical, IsLocalization.map_radical P.primeCompl, radical_eq_sInf, mem_comap,
      mem_sInf]
    rintro J ⟨hJ, hJP⟩
    have h2 : J.comap (algebraMap R (Localization.AtPrime P)) ≤ P :=
      (comap_mono (IsLocalRing.le_maximalIdeal hJP.ne_top)).trans_eq
        Localization.AtPrime.under_maximalIdeal
    exact h.2 ⟨hJP.comap _, map_le_iff_le_comap.1 hJ⟩ h2 hx
  rw [symbolicPower, Ideal.map_pow, Ideal.map_pow, h1]

/-- The symbolic power lies in every primary ideal with radical `P` that contains `P ^ n`. -/
private theorem symbolicPower_le (P : Ideal R) [P.IsPrime] {n : ℕ} {Q : Ideal R} (hQ : Q.IsPrimary)
    (hr : Q.radical = P) (h : P ^ n ≤ Q) : P.symbolicPower n ≤ Q := by
  intro a ha
  obtain ⟨s, hs, hsa⟩ := (mem_symbolicPower_iff P).1 ha
  exact ((isPrimary_iff.1 hQ).2 (mul_comm s a ▸ h hsa)).resolve_right (by rwa [hr])

/-- **The primary component selected by a symbolic power.** Let `P` be a prime ideal of a
commutative ring, and let `n ≥ 1`.

1. Let `t` be a finite set of primary ideals with intersection `P ^ n`. Let their radicals be
   distinct, and let no ideal of `t` contain the intersection of the others. Then the `n`th symbolic
   power of `P` belongs to `t`, and it is the only ideal of `t` with radical `P`. So this ideal does
   not depend on `t`.
2. The `n`th symbolic power of `P` is the least primary ideal with radical `P` that contains
   `P ^ n`.

The ring need not be Noetherian.

Sources: Eloísa Grifo, *Symbolic Powers*, November 2019 notes, PDF of June 4, 2020, §1.2, Remark
1.16 and Exercise 1.18, pp. 4–5; [Andreas Gathmann, *Commutative Algebra* (2013/14, PDF of April 2,
2026, Proposition 8.34, p. 78)][gathmann2014commutative], for recovery of an isolated component by
contraction; H. Dao, A. De Stefani, E. Grifo, C. Huneke and L. Núñez-Betancourt, *Symbolic powers of
ideals*, arXiv:1708.03010v1, §1, opening paragraph on p. 2 (Noetherian domains). The form without a
Noetherian assumption is derived here. -/
theorem symbolicPower_mem_decomposition_and_isLeast (P : Ideal R) [P.IsPrime] {n : ℕ}
    (hn : n ≠ 0) :
    (∀ t : Finset (Ideal R), (P ^ n).IsMinimalPrimaryDecomposition t →
        P.symbolicPower n ∈ t ∧ ∀ Q ∈ t, Q.radical = P → Q = P.symbolicPower n) ∧
      IsLeast {Q : Ideal R | Q.IsPrimary ∧ Q.radical = P ∧ P ^ n ≤ Q} (P.symbolicPower n) := by
  obtain ⟨h1, -, -, h2, h3, -⟩ := isPrimary_symbolicPower_and_map_eq P hn
  refine ⟨fun t ht => ?_, ⟨h2, h3, h1⟩, fun Q ⟨hQ, hr, h⟩ => symbolicPower_le P hQ hr h⟩
  have hrad (Q : Ideal R) : (Submodule.colon Q Set.univ).radical = Q.radical := by
    rw [Submodule.colon_univ]
  have hle {Q : Ideal R} (hQ : Q ∈ t) : P ^ n ≤ Q := ht.inf_eq ▸ Finset.inf_le hQ
  have huniq (Q : Ideal R) (hQ : Q ∈ t) (hr : Q.radical = P) : Q = P.symbolicPower n := by
    classical
    refine le_antisymm (fun x hx => ?_) (symbolicPower_le P (ht.primary hQ) hr (hle hQ))
    have h4 : ¬ (t.erase Q).inf id ≤ P := by
      rw [IsPrime.inf_le' ‹P.IsPrime›]
      rintro ⟨J, hJ, hJP⟩
      obtain ⟨hne, hJt⟩ := mem_erase.1 hJ
      refine ht.distinct hJt hQ hne ?_
      change (Submodule.colon J Set.univ).radical = (Submodule.colon Q Set.univ).radical
      rw [hrad, hrad, hr]
      refine le_antisymm (IsPrime.radical_le_iff ‹_› |>.2 hJP) ?_
      rw [← ‹P.IsPrime›.radical, ← radical_pow P hn]
      exact radical_mono (hle hJt)
    obtain ⟨s, hs, hsP⟩ := IsConcreteLE.not_le_iff_exists.1 h4
    refine (mem_symbolicPower_iff P).2 ⟨s, hsP, ?_⟩
    rw [← ht.inf_eq, ← insert_erase hQ, inf_insert]
    exact ⟨mul_mem_left _ _ hx, mul_mem_right _ _ hs⟩
  refine ⟨?_, huniq⟩
  have h4 : t.inf (fun Q => Q.radical) = P := by
    have h5 := congrArg radical ht.inf_eq
    rw [radical_pow P hn, ‹P.IsPrime›.radical] at h5
    rw [← h5, ← radicalInfTopHom_apply, map_finset_inf]
    rfl
  obtain ⟨Q, hQ, hQP⟩ :=
    eq_inf_of_isPrime_inf (h4 ▸ ‹P.IsPrime› : (t.inf fun Q => Q.radical).IsPrime)
  exact huniq Q hQ (hQP.trans h4) ▸ hQ

/-- **When an ordinary prime power equals its symbolic power.** Let `P` be a prime ideal of a
commutative ring. For every `n ≥ 1`, the power `P ^ n` equals the `n`th symbolic power of `P` if and
only if `P ^ n` is primary. If `P` is maximal, the two are equal for every natural number `n`. For
`n = 0` both are the whole ring. The ring need not be Noetherian.

Sources: Eloísa Grifo, *Topics in commutative algebra: Symbolic Powers*, May 7–11, 2018, §1.2,
Remark 1.13, p. 3, and Exercise 1.20, p. 5; Eloísa Grifo, *Symbolic Powers*, November 2019 notes,
PDF of June 4, 2020, §1.2, paragraph following Remark 1.16, p. 5; [The Stacks Project Authors, *The
Stacks Project* (Tag 0313)][stacks-project], for the definition with nonnegative exponents. The form
without a Noetherian assumption is derived here. -/
theorem pow_eq_symbolicPower_iff_isPrimary (P : Ideal R) [P.IsPrime] :
    (∀ n ≠ 0, P ^ n = P.symbolicPower n ↔ (P ^ n).IsPrimary) ∧
      (P.IsMaximal → ∀ n, P ^ n = P.symbolicPower n) ∧ P ^ 0 = ⊤ ∧ P.symbolicPower 0 = ⊤ := by
  have h0 : P.symbolicPower 0 = ⊤ := by
    rw [symbolicPower, pow_zero, one_eq_top, map_top, comap_top]
  have h1 (n : ℕ) (hn : n ≠ 0) : P ^ n = P.symbolicPower n ↔ (P ^ n).IsPrimary := by
    obtain ⟨h1, -, -, h2, -⟩ := isPrimary_symbolicPower_and_map_eq P hn
    refine ⟨fun h => h ▸ h2, fun h => le_antisymm h1 (symbolicPower_le P h ?_ le_rfl)⟩
    rw [radical_pow P hn, ‹P.IsPrime›.radical]
  refine ⟨h1, fun hP n => ?_, by rw [pow_zero, one_eq_top], h0⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [h0, pow_zero, one_eq_top]
  · refine (h1 n hn).2 (isPrimary_of_isMaximal_radical ?_)
    rwa [radical_pow P hn, ‹P.IsPrime›.radical]

section Flat

variable {S : Type*} [CommRing S] [Algebra R S]

/-- An element of the extended ideal is a combination of elements of the ideal. -/
private theorem exists_sum_of_mem_map {I : Ideal R} {x : S} (h : x ∈ I.map (algebraMap R S)) :
    ∃ (l : ℕ) (b : Fin l → R) (w : Fin l → S), (∀ i, b i ∈ I) ∧ ∑ i, b i • w i = x := by
  obtain ⟨l, w, g, h⟩ := Submodule.mem_span_set'.1 h
  choose b hb hb' using fun i => (g i).2
  exact ⟨l, b, w, hb, h ▸ sum_congr rfl fun i _ => by
    rw [Algebra.smul_def, hb', smul_eq_mul, mul_comm]⟩

variable [Module.Flat R S]

/-- The equational criterion for flatness, modulo an extended ideal. -/
private theorem exists_relation {ι : Type*} [Fintype ι] {I : Ideal R} {a : ι → R} {y : ι → S}
    (h : ∑ i, a i • y i ∈ I.map (algebraMap R S)) :
    ∃ (k : ℕ) (c : ι → Fin k → R) (z : Fin k → S), (∀ i, y i = ∑ j, c i j • z j) ∧
      ∀ j, ∑ i, a i * c i j ∈ I := by
  obtain ⟨l, b, w, hb, hw⟩ := exists_sum_of_mem_map h
  have h1 : ∑ i : ι ⊕ Fin l, Sum.elim a (fun i => -b i) i • Sum.elim y w i = 0 := by
    rw [Fintype.sum_sum_type]
    simp [hw]
  obtain ⟨k, c, z, hc, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h1
  refine ⟨k, fun i => c (.inl i), z, fun i => hc (.inl i), fun j => ?_⟩
  have h2 := hz j
  rw [Fintype.sum_sum_type] at h2
  simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib] at h2
  rw [add_neg_eq_zero.1 h2]
  exact _root_.sum_mem fun i _ => I.mul_mem_right _ (hb i)

/-- If `s x` lies in `P ^ n S` for some `s` outside `P`, then `x` lies in the extension of the
symbolic power. -/
private theorem mem_map_symbolicPower {P : Ideal R} [P.IsPrime] {n : ℕ} {s : R} (hs : s ∉ P) {x : S}
    (h : s • x ∈ (P ^ n).map (algebraMap R S)) :
    x ∈ (P.symbolicPower n).map (algebraMap R S) := by
  obtain ⟨k, c, z, hc, hz⟩ := exists_relation (ι := Unit) (a := fun _ => s) (y := fun _ => x)
    (by simpa using h)
  rw [show x = ∑ j, c () j • z j from hc ()]
  refine _root_.sum_mem fun j _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem_right _ _ (mem_map_of_mem _
    ((mem_symbolicPower_iff P).2 ⟨s, hs, by simpa using hz j⟩))

/-- If `f x` lies in `P ^ n S` for some `f` outside the prime ideal `P S`, then so does `s x` for
some `s` in `R` outside `P`. -/
private theorem exists_smul_mem_map_pow {P : Ideal R} [P.IsPrime]
    [hQ : (P.map (algebraMap R S)).IsPrime] {f x : S} (hf : f ∉ P.map (algebraMap R S)) (n : ℕ)
    (h : f * x ∈ (P ^ n).map (algebraMap R S)) :
    ∃ s ∉ P, s • x ∈ (P ^ n).map (algebraMap R S) := by
  induction n with
  | zero => exact ⟨1, (ne_top_iff_one P).1 ‹P.IsPrime›.ne_top, by simp [map_top]⟩
  | succ n ih =>
    classical
    obtain ⟨s₀, hs₀, h₀⟩ := ih (map_mono (pow_le_pow_right n.le_succ) h)
    -- A representation of a multiple of `x` modulo the next power, with as few terms as possible.
    have hex : ∃ l : ℕ, ∃ s ∉ P, ∃ (a : Fin l → R) (y : Fin l → S), (∀ i, a i ∈ P ^ n) ∧
        s • x - ∑ i, a i • y i ∈ (P ^ (n + 1)).map (algebraMap R S) := by
      obtain ⟨l, b, w, hb, hw⟩ := exists_sum_of_mem_map h₀
      exact ⟨l, s₀, hs₀, b, w, hb, by rw [hw, sub_self]; exact zero_mem _⟩
    obtain ⟨l, ⟨s, hs, a, y, ha, hy⟩, hmin⟩ : ∃ l : ℕ, (∃ s ∉ P, ∃ (a : Fin l → R) (y : Fin l → S),
        (∀ i, a i ∈ P ^ n) ∧ s • x - ∑ i, a i • y i ∈ (P ^ (n + 1)).map (algebraMap R S)) ∧
        ∀ m < l, ¬ ∃ s ∉ P, ∃ (a : Fin m → R) (y : Fin m → S), (∀ i, a i ∈ P ^ n) ∧
          s • x - ∑ i, a i • y i ∈ (P ^ (n + 1)).map (algebraMap R S) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
    have h1 : ∑ i, a i • (f * y i) ∈ (P ^ (n + 1)).map (algebraMap R S) := by
      have h2 := sub_mem (mul_mem_left _ (algebraMap R S s) h) (mul_mem_left _ f hy)
      have h3 : algebraMap R S s * (f * x) - f * (s • x - ∑ i, a i • y i) =
          ∑ i, a i • (f * y i) := by
        simp only [mul_sub, mul_sum, Algebra.smul_def, mul_left_comm f]
        ring
      rwa [h3] at h2
    obtain ⟨k, c, z, hc, hz⟩ := exists_relation h1
    have h3 (i : Fin l) (j : Fin k) : c i j ∈ P := by
      by_contra hij
      cases l with
      | zero => exact i.elim0
      | succ l =>
        refine hmin l l.lt_succ_self ⟨c i j * s, fun h' =>
          (‹P.IsPrime›.mem_or_mem h').elim hij hs, fun t => a (i.succAbove t),
          fun t => c i j • y (i.succAbove t) - c (i.succAbove t) j • y i,
          fun t => ha _, ?_⟩
        have h4 := add_mem (mul_mem_left _ (algebraMap R S (c i j)) hy)
          (mul_mem_right (y i) _ (mem_map_of_mem (algebraMap R S) (hz j)))
        convert h4 using 1
        rw [Fin.sum_univ_succAbove _ i, Fin.sum_univ_succAbove _ i]
        simp only [Algebra.smul_def, map_mul, map_add, map_sum, mul_sub, sum_sub_distrib]
        have e1 : ∑ t, algebraMap R S (a (i.succAbove t)) *
            (algebraMap R S (c i j) * y (i.succAbove t)) = algebraMap R S (c i j) *
              ∑ t, algebraMap R S (a (i.succAbove t)) * y (i.succAbove t) := by
          rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
        have e2 : ∑ t, algebraMap R S (a (i.succAbove t)) *
            (algebraMap R S (c (i.succAbove t) j) * y i) =
              (∑ t, algebraMap R S (a (i.succAbove t)) * algebraMap R S (c (i.succAbove t) j)) *
                y i := by
          rw [sum_mul]; exact sum_congr rfl fun t _ => by ring
        rw [e1, e2]
        ring
    have h4 (i : Fin l) : y i ∈ P.map (algebraMap R S) := by
      have h5 : f * y i ∈ P.map (algebraMap R S) := by
        rw [hc i]
        exact _root_.sum_mem fun j _ => by
          rw [Algebra.smul_def]
          exact mul_mem_right _ _ (mem_map_of_mem _ (h3 i j))
      exact (hQ.mem_or_mem h5).resolve_left hf
    have h6 : ∑ i, a i • y i ∈ (P ^ (n + 1)).map (algebraMap R S) := _root_.sum_mem fun i _ => by
      rw [Algebra.smul_def, pow_succ, Ideal.map_mul]
      exact mul_mem_mul (mem_map_of_mem _ (ha i)) (h4 i)
    exact ⟨s, hs, by simpa using add_mem hy h6⟩

/-- **Flat extension of symbolic powers when the extended ideal is prime.** Let `S` be a flat
commutative algebra over a commutative ring `R`. Let `P` be a prime ideal of `R` such that the ideal
`P S` that it generates in `S` is prime. For every natural number `n`, the `n`th symbolic power of
`P` generates the `n`th symbolic power of `P S`.

Source: [The Stacks Project Authors, *The Stacks Project* (Tag 0BC0, flat extension of a prime and
its symbolic powers, and Tag 0313, definition for nonnegative exponents)][stacks-project]. -/
theorem map_symbolicPower_of_flat (P : Ideal R) [P.IsPrime] [(P.map (algebraMap R S)).IsPrime]
    (n : ℕ) : (P.symbolicPower n).map (algebraMap R S) =
      (P.map (algebraMap R S)).symbolicPower n := by
  refine le_antisymm (map_le_iff_le_comap.2 fun a ha => ?_) fun x hx => ?_
  · obtain ⟨s, hs, h⟩ := (mem_symbolicPower_iff P).1 ha
    refine (mem_symbolicPower_iff _).2 ⟨algebraMap R S s, fun h1 => ?_, ?_⟩
    · have h2 : (1 : S) ∈ (P.symbolicPower 1).map (algebraMap R S) :=
        mem_map_symbolicPower hs (by rwa [pow_one, Algebra.smul_def, mul_one])
      exact ‹(P.map (algebraMap R S)).IsPrime›.ne_top ((eq_top_iff_one _).2
        (map_mono (isPrimary_symbolicPower_and_map_eq P one_ne_zero).2.1 h2))
    · rw [← map_mul, ← Ideal.map_pow]
      exact mem_map_of_mem _ h
  · obtain ⟨f, hf, h⟩ := (mem_symbolicPower_iff _).1 hx
    rw [← Ideal.map_pow] at h
    obtain ⟨s, hs, h⟩ := exists_smul_mem_map_pow hf n h
    exact mem_map_symbolicPower hs h

end Flat

section Example

open MvPolynomial (X mem_ideal_span_X_image span_X_image_isPrime)

/-- **An ordinary prime power strictly smaller than its symbolic power.** Let `k` be an integral
domain, for example a field, and let `n > 1`. Let `R` be the quotient of the polynomial ring over
`k` in `x = X 0`, `y = X 1` and `z = X 2` by the ideal generated by `x y - z ^ n`, and let `P` be
the ideal of `R` generated by the classes of `x` and `z`. Then `P` is prime. The class of `x` lies
in the `n`th symbolic power of `P` but not in `P ^ n`. So `P ^ n` is strictly smaller than the `n`th
symbolic power of `P`.

Sources: Eloísa Grifo, *Symbolic Powers*, November 2019 notes, PDF of June 4, 2020, Example 1.23, p.
6; Eloísa Grifo, *Topics in commutative algebra: Symbolic Powers*, May 7–11, 2018, Example 1.21, p.
5. The case of an integral domain that is not a field is derived here. -/
theorem mk_X_mem_symbolicPower_and_notMem_pow (k : Type*) [CommRing k] [IsDomain k] {n : ℕ}
    (hn : 1 < n) :
    let q := Ideal.Quotient.mk (span {(X 0 * X 1 - X 2 ^ n : MvPolynomial (Fin 3) k)})
    let P := span {q (X 0), q (X 2)}
    ∃ _ : P.IsPrime, q (X 0) ∈ P.symbolicPower n ∧ q (X 0) ∉ P ^ n ∧ P ^ n < P.symbolicPower n := by
  intro q P
  let F : MvPolynomial (Fin 3) k := X 0 * X 1 - X 2 ^ n
  let I : Ideal (MvPolynomial (Fin 3) k) := span {X 0, X 2}
  have h0 : X 0 ∈ I := subset_span (.inl rfl)
  have h2 : X 2 ∈ I := subset_span (.inr rfl)
  have hPI : P = I.map q := by rw [map_span, Set.image_pair]
  have hI : I = span (X '' {0, 2}) := by rw [Set.image_pair]
  have hprime : I.IsPrime := hI ▸ span_X_image_isPrime {0, 2}
  have hker : RingHom.ker q ≤ I := by
    rw [mk_ker, span_singleton_le_iff_mem]
    exact sub_mem (mul_mem_right _ _ h0) (pow_mem_of_mem _ h2 _ (by omega))
  have hcomap (J : Ideal (MvPolynomial (Fin 3) k)) : (J.map q).comap q = J ⊔ span {F} := by
    rw [comap_map_of_surjective q Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, mk_ker]
  have hP : P.IsPrime := hPI ▸ map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  suffices h : q (X 0) ∈ P.symbolicPower n ∧ q (X 0) ∉ P ^ n from ⟨hP, h.1, h.2,
    (isPrimary_symbolicPower_and_map_eq P (by omega)).1.lt_of_not_ge fun h1 => h.2 (h1 h.1)⟩
  refine ⟨(mem_symbolicPower_iff _).2 ⟨q (X 1), fun h => ?_, ?_⟩, fun h => ?_⟩
  · -- The variable `X 1` is not in `I`.
    have h1 : X 1 ∈ I := by
      have h3 : X 1 ∈ (I.map q).comap q := hPI ▸ h
      rwa [hcomap, sup_eq_left.2 (mk_ker (I := span {F}) ▸ hker)] at h3
    rw [hI, mem_ideal_span_X_image] at h1
    obtain ⟨i, hi, h3⟩ := h1 (Finsupp.single 1 1) (by simp)
    rcases hi with rfl | rfl <;> simp at h3
  · have h1 : q (X 0 * X 1) = q (X 2 ^ n) := Ideal.Quotient.eq.2 (mem_span_singleton_self _)
    have h3 : q (X 2) ∈ P := subset_span (by simp)
    rw [← map_mul, mul_comm (X 1 : MvPolynomial (Fin 3) k) (X 0), h1, map_pow]
    exact pow_mem_pow h3 n
  · -- Every element of `I ^ n` and of `(F)` has order at least two at the origin. `X 0` has not.
    have h1 : X 0 ∈ I ^ n ⊔ span {F} := by
      rw [← hcomap, mem_comap, Ideal.map_pow, ← hPI]
      exact h
    have hX (i : Fin 3) : (X i : MvPolynomial (Fin 3) k) ∈ MvPolynomial.idealOfVars (Fin 3) k :=
      subset_span ⟨i, rfl⟩
    have hIV : I ≤ MvPolynomial.idealOfVars (Fin 3) k :=
      span_le.2 (by rintro _ (rfl | rfl) <;> exact hX _)
    have h3 : I ^ n ⊔ span {F} ≤ MvPolynomial.idealOfVars (Fin 3) k ^ 2 := by
      refine sup_le ((pow_right_mono hIV n).trans (pow_le_pow_right hn)) ?_
      rw [span_singleton_le_iff_mem]
      refine sub_mem ?_ (pow_le_pow_right hn (pow_mem_pow (hX 2) n))
      rw [pow_two]
      exact mul_mem_mul (hX 0) (hX 1)
    have h4 := (MvPolynomial.mem_pow_idealOfVars_iff 2 _).1 (h3 h1) (Finsupp.single 0 1) (by simp)
    simp at h4

end Example

end Ideal
