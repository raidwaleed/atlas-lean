/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Frobenius annihilators and the dimension of a conjugate span

Let `E / F` be a finite extension of a finite field `F` with `q` elements. A polynomial
`f = ∑ fᵢ X ^ i` over `F` acts on `E` through the Frobenius map `y ↦ y ^ q`, sending `x` to
`∑ fᵢ x ^ (q ^ i)`. The polynomials that send a given `x` to zero are the multiples of one monic
polynomial, the *Frobenius annihilator* of `x`, and its degree is the dimension of the span of the
conjugates of `x`.

The polynomials killing `x` form an ideal of the principal ideal domain `F[X]`, and evaluation at
`x` identifies the quotient by this ideal with the span of the conjugates. This part of the proof
works for a vector killed by a nonzero polynomial in any endomorphism of a vector space.

## Main results

* `FiniteField.existsUnique_frobeniusAnnihilator`: the Frobenius annihilator exists and is unique;
  it divides `X ^ n - 1`, where `n` is the degree of the extension; its degree is the dimension of
  the conjugate span; and it is `X ^ n - 1` divided by a linear factor when that span is a
  hyperplane.

## References

* [L. Reis, *Existence results on k-normal elements over finite fields* (arXiv:1612.05931v3, §2.2,
  pp. 4–5)][reis2019knormalv3]
-/

namespace FiniteField

open _root_.Polynomial Module

-- The polynomials in an endomorphism `T` that kill `v`, and the span of the iterates of `v`.
private theorem exists_monic_annihilator {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : End K V) (v : V) {g : K[X]} (hg : g ≠ 0) (hgv : aeval T g v = 0) :
    ∃ m : K[X], m.Monic ∧ (∀ f : K[X], aeval T f v = 0 ↔ m ∣ f) ∧
      finrank K (Submodule.span K (Set.range fun i : ℕ => (T ^ i) v)) = m.natDegree := by
  classical
  let ev : K[X] →ₗ[K] V := (LinearMap.applyₗ (R := K) v).comp (aeval T).toLinearMap
  have hev (f : K[X]) : ev f = aeval T f v := rfl
  let I : Ideal K[X] :=
    { __ := (LinearMap.ker ev).toAddSubmonoid
      smul_mem' := fun p f hf => by
        change aeval T f v = 0 at hf
        change aeval T (p * f) v = 0
        rw [map_mul, mul_apply_eq_comp, hf, map_zero] }
  let u := Submodule.IsPrincipal.generator I
  have hu (f : K[X]) : aeval T f v = 0 ↔ u ∣ f := Submodule.IsPrincipal.mem_iff_generator_dvd I
  have hu0 : u ≠ 0 := fun h => hg (zero_dvd_iff.mp (h ▸ (hu g).mp hgv))
  have hm (f : K[X]) : aeval T f v = 0 ↔ normalize u ∣ f := (hu f).trans normalize_dvd_iff.symm
  refine ⟨normalize u, monic_normalize hu0, hm, ?_⟩
  have hker : LinearMap.ker ev = (Ideal.span {normalize u}).restrictScalars K := by
    ext f
    rw [LinearMap.mem_ker, hev, hm, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
  have hrange : LinearMap.range ev = Submodule.span K (Set.range fun i : ℕ => (T ^ i) v) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      rw [hev, aeval_eq_sum_range, LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨X ^ i, by rw [hev, aeval_X_pow]⟩
  rw [← hrange, ← ev.quotKerEquivRange.finrank_eq, hker]
  exact finrank_quotient_span_eq_natDegree

/-- **The Frobenius annihilator of an element.** Let $F$ be a finite field with $q$ elements, let
$E$ be a finite extension of $F$ of degree $n$, so that $n\ge1$ and $E$ has $q^n$ elements, and let
$x\in E$. For $f=\sum_i f_iX^i\in F[X]$ put $f(\sigma)x=\sum_i f_ix^{q^i}$, where $\sigma$ stands
for the Frobenius map $y\mapsto y^q$ of $E$. There is a unique monic polynomial $m_x\in F[X]$ such
that, for all $f\in F[X]$,

$$f(\sigma)x=0\quad\Longleftrightarrow\quad m_x\mid f.$$

It divides $X^n-1$, and its degree is the dimension over $F$ of the span of the conjugates
$x^{q^i}$ with $0\le i<n$. If $x=0$, then $m_x=1$. If $n\ge2$, this span has codimension one in $E$
exactly when $m_x\,(X-a)=X^n-1$ for some $a\in F^\times$ with $a^n=1$. So $m_x$ is then the quotient
of $X^n-1$ by one copy of $X-a$, also when $a$ is a repeated root of $X^n-1$. The assumption $n\ge2$
is not needed for the last equivalence: for $n=1$ both of its sides say that $x=0$.

The polynomial $m_x$ describes how the Frobenius map acts on the vector $x$. In general it differs
from the minimal polynomial over $F$ of $x$ as an element of the field $E$.

Source: [L. Reis, *Existence results on k-normal elements over finite fields* (arXiv:1612.05931v3,
§2.2, Definition 2.9, p. 4, and Proposition 2.10, p. 5)][reis2019knormalv3], where $m_x$ is called
the $\mathbb F_q$-order of $x$. The criterion for codimension one is not stated in that section; it
follows from the degree of $m_x$. Reis credits the formula for the dimension to S. Huczynska,
G. L. Mullen, D. Panario and D. Thomson, *Existence and properties of k-normal elements over finite
fields*, Finite Fields and Their Applications 24 (2013), 170–183, Theorem 3.2 (not read;
unverified). -/
public theorem existsUnique_frobeniusAnnihilator (F : Type*) {E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] [FiniteDimensional F E] (x : E) :
    let q := Nat.card F
    let n := finrank F E
    let S := Submodule.span F (Set.range fun i : Fin n => x ^ q ^ (i : ℕ))
    (∃! m : F[X], m.Monic ∧ ∀ f : F[X], (f.sum fun i c => c • x ^ q ^ i) = 0 ↔ m ∣ f) ∧
      ∀ m : F[X], m.Monic → (∀ f : F[X], (f.sum fun i c => c • x ^ q ^ i) = 0 ↔ m ∣ f) →
        m ∣ X ^ n - 1 ∧ finrank F S = m.natDegree ∧ (x = 0 → m = 1) ∧
          (2 ≤ n → (finrank F (E ⧸ S) = 1 ↔
            ∃ a : Fˣ, a ^ n = 1 ∧ m * (X - C (a : F)) = X ^ n - 1)) := by
  intro q n S
  let _ := Fintype.ofFinite F
  have : Finite E := Module.finite_of_finite F
  let _ := Fintype.ofFinite E
  let T : End F E := (frobeniusAlgHom F E).toLinearMap
  have hT (i : ℕ) : (T ^ i) x = x ^ q ^ i := by
    rw [pow_apply_eq_iterate]
    change (frobeniusAlgHom F E)^[i] x = _
    rw [coe_frobeniusAlgHom, pow_iterate, ← Nat.card_eq_fintype_card]
  have hact (f : F[X]) : aeval T f x = f.sum fun i c => c • x ^ q ^ i := by
    rw [aeval_eq_sum_range, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, hT]
    exact (f.sum_over_range (f := fun i c => c • x ^ q ^ i) fun _ => zero_smul F _).symm
  have hn : 0 < n := finrank_pos
  have hmon : (X ^ n - 1 : F[X]).Monic := monic_X_pow_sub_one hn.ne'
  have hdeg : (X ^ n - 1 : F[X]).natDegree = n := natDegree_X_pow_sub_C (n := n) (1 : F)
  have hwrap : x ^ q ^ n = x := by
    have hcard : q ^ n = Fintype.card E := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F)]
    rw [hcard, pow_card]
  have hkill : aeval T (X ^ n - 1 : F[X]) x = 0 := by
    rw [map_sub, LinearMap.sub_apply, aeval_X_pow, hT, hwrap, map_one, one_apply_eq_self, sub_self]
  -- The iterates of `x` repeat with period `n`.
  have hS : S = Submodule.span F (Set.range fun i : ℕ => (T ^ i) x) := by
    have hper : Function.IsPeriodicPt (· ^ q) n x := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate]
      exact hwrap
    refine congrArg (Submodule.span F) (Set.ext fun y => ⟨?_, ?_⟩)
    · rintro ⟨i, rfl⟩
      exact ⟨i, hT i⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i % n, Nat.mod_lt i hn⟩, ?_⟩
      simpa only [pow_iterate, hT] using hper.iterate_mod_apply i
  obtain ⟨m₀, hm₀, hann, hdim⟩ := exists_monic_annihilator T x hmon.ne_zero hkill
  simp only [← hact]
  have huniq (m : F[X]) (hm : m.Monic) (h : ∀ f, aeval T f x = 0 ↔ m ∣ f) : m = m₀ :=
    eq_of_monic_of_associated hm hm₀
      (associated_of_dvd_dvd ((h m₀).1 ((hann m₀).2 dvd_rfl)) ((hann m).1 ((h m).2 dvd_rfl)))
  refine ⟨⟨m₀, ⟨hm₀, hann⟩, fun m h => huniq m h.1 h.2⟩, fun m hm h => ?_⟩
  obtain rfl := huniq m hm h
  have hrank : finrank F S = m.natDegree := by rw [hS, hdim]
  have hcodim : finrank F (E ⧸ S) + m.natDegree = n := hrank ▸ S.finrank_quotient_add_finrank
  refine ⟨(hann _).1 hkill, hrank, fun hx => ?_, fun _ => ⟨fun h1 => ?_, ?_⟩⟩
  · apply hm.eq_one_of_isUnit (isUnit_of_dvd_one ((hann 1).1 _))
    rw [map_one, one_apply_eq_self, hx]
  · -- The cofactor of `m` in `X ^ n - 1` is monic of degree one, so it is `X - C a`.
    obtain ⟨d, hd⟩ := (hann _).1 hkill
    have hdm : d.Monic := hm.of_mul_monic_left (hd ▸ hmon)
    have hd1 : d.natDegree = 1 := by
      have := congrArg natDegree hd
      rw [hdeg, hm.natDegree_mul hdm] at this
      omega
    let a := -d.coeff 0
    have hlin : X - C a = d := by rw [hdm.eq_X_add_C hd1]; simp [a]
    have ha : a ^ n = 1 := by
      have := congrArg (eval a) hd
      rwa [← hlin, eval_mul, eval_sub, eval_sub, eval_X, eval_C, sub_self, mul_zero, eval_pow,
        eval_X, eval_one, sub_eq_zero] at this
    refine ⟨Units.ofPowEqOne a n ha hn.ne', Units.pow_ofPowEqOne ha hn.ne', ?_⟩
    rw [Units.val_ofPowEqOne, hlin, ← hd]
  · rintro ⟨a, -, hma⟩
    have := congrArg natDegree hma
    rw [hdeg, hm.natDegree_mul (monic_X_sub_C _), natDegree_X_sub_C] at this
    omega

end FiniteField
