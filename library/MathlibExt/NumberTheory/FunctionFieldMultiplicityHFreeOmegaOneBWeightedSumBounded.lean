/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.Multiplicity
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import MathlibExt.NumberTheory.FunctionFieldMultiplicityIteratedDerivSubIsBigOOfUniformApprox

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import MathlibExt.RingTheory.PowerSeries.BinomialSubstitution

/-!
# Weighted coefficients for h-free polynomials

`MetaMathlibExt.hFreeOmegaOneB` gives the coefficients of the normalized generating series
for monic h-free polynomials, weighted by their number of prime factors of multiplicity one.
For `h ≥ 2` and `σ > 1 / 2`, `MetaMathlibExt.hFreeOmegaOneB_weighted_sum_bounded` bounds
the partial sums of the coefficient norms with weights `q ^ (-σ * a)`, uniformly for `z` in a
bounded disk. Each normalized Euler factor has vanishing linear term.

## References

Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9, Lemma 2.
-/

open scoped Interval
open Filter Polynomial UniqueFactorizationMonoid

namespace MetaMathlibExt

attribute [local instance] Classical.propDecidable

@[expose] public section

/-- **Coefficients of $B_{1,S_h}(u, z)$.** Let $F$ be a finite field with $q$ elements, let $h$
be a natural number and let $z$ be a complex number. Let $S_h$ be the set of $h$-free monic
polynomials over $F$ (those divisible by no $P^h$ with $P$ monic irreducible), and $\omega_1(f)$
the number of distinct monic irreducible factors of $f$ of multiplicity exactly $1$. Write
$C_{1,S_h}(u, z) = \sum_{f \in S_h} z^{\omega_1(f)} u^{\deg f}$ and
$B_{1,S_h}(u, z) = Z_q(u)^{-z} C_{1,S_h}(u, z)$, where $Z_q(u)^{-z} = (1 - qu)^z$ is the power
series with coefficient $q^m (-z)_m / m!$ at $u^m$ and $(x)_m = x(x+1) \cdots (x+m-1)$ is the
rising factorial. For a natural number $n$, $B_z(n)$ is the coefficient of $u^n$ in
$B_{1,S_h}(u, z)$, that is,
$$B_z(n) = \sum_{a=0}^{n} \Bigl(\sum_{f \in S_h,\ \deg f = a} z^{\omega_1(f)}\Bigr)
\frac{q^{n-a} (-z)_{n-a}}{(n-a)!}.$$

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Section 3.1 (definition preceding Lemma 2). -/
public noncomputable def hFreeOmegaOneB (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  ∑ a ∈ Finset.range (n + 1),
    (∑ f ∈ (fixedDegreeMonic F a).filter (· ∈ hFree F h), z ^ omegaMult F 1 f) *
      (Fintype.card F : ℂ) ^ (n - a) * (ascPochhammer ℂ (n - a)).eval (-z) /
        ((n - a).factorial : ℂ)

end

section EulerProduct

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private noncomputable def primes (F : Type*) [Field F] [Fintype F] [DecidableEq F] (N : ℕ) :
    Finset F[X] :=
  (Finset.range (N + 1)).biUnion fun d => (fixedDegreeMonic F d).filter Irreducible

private theorem mem_primes {N : ℕ} {p : F[X]} :
    p ∈ primes F N ↔ p ∈ monicIrreducible F ∧ p.natDegree ≤ N := by
  simp only [primes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_fixedDegreeMonic,
    Nat.lt_succ_iff, mem_monicIrreducible_iff]
  exact ⟨fun ⟨d, hd, ⟨hm, he⟩, hi⟩ => ⟨⟨hm, hi⟩, he ▸ hd⟩,
    fun ⟨⟨hm, hi⟩, hd⟩ => ⟨_, hd, ⟨hm, rfl⟩, hi⟩⟩

private theorem factor_mem_primes {N m : ℕ} (hm : m ≤ N) {f p : F[X]}
    (hf : f ∈ fixedDegreeMonic F m) (hp : p ∈ normalizedFactors f) : p ∈ primes F N := by
  obtain ⟨hmonic, hdeg⟩ := mem_fixedDegreeMonic.mp hf
  have hi := irreducible_of_normalized_factor p hp
  apply mem_primes.mpr
  refine ⟨⟨?_, hi⟩, (natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hp)
    hmonic.ne_zero).trans (hdeg ▸ hm)⟩
  rw [← normalize_normalized_factor p hp]
  exact monic_normalize hi.ne_zero

omit [Fintype F] in
private theorem count_prod_powers (s : Finset F[X])
    (hs : ∀ p ∈ s, p ∈ monicIrreducible F) (e : F[X] → ℕ) (p : F[X]) :
    (normalizedFactors (∏ q ∈ s, q ^ e q)).count p = if p ∈ s then e p else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    have hq' := hs q (Finset.mem_insert_self q s)
    have hs' := fun t ht => hs t (Finset.mem_insert_of_mem ht)
    rw [Finset.prod_insert hq, normalizedFactors_mul (pow_ne_zero _ hq'.2.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun t ht => pow_ne_zero _ (hs' t ht).2.ne_zero),
      hq'.2.normalizedFactors_pow, hq'.1.normalize_eq_self, Multiset.count_add, ih hs']
    by_cases he : p = q
    · subst p
      simp [hq]
    · simp [he, Multiset.mem_replicate]

private theorem coeff_trunc_expand (w : ℕ → ℂ) {d : ℕ} (hd : d ≠ 0) {m N : ℕ}
    (hm : m ≤ N) :
    PowerSeries.coeff m (PowerSeries.expand d hd (PowerSeries.mk w)) =
      PowerSeries.coeff m (∑ k : Fin (N + 1), PowerSeries.monomial (d * (k : ℕ)) (w k)) := by
  classical
  rw [PowerSeries.coeff_expand, map_sum]
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_monomial]
  by_cases h : d ∣ m
  · have he := Nat.mul_div_cancel' h
    let k : Fin (N + 1) := ⟨m / d, Nat.lt_succ_of_le ((Nat.div_le_self m d).trans hm)⟩
    rw [ite_eq_left h, Finset.sum_eq_single k]
    · simp [k, he]
    · intro j _ hj
      apply ite_eq_right
      intro hj'
      apply hj
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) (hj'.symm.trans he.symm)
    · simp
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro k _
    exact ite_eq_right (fun he => h ⟨k, he⟩)

private theorem coeff_mul_congr {m : ℕ} {a b c d : PowerSeries ℂ}
    (hac : ∀ j ≤ m, PowerSeries.coeff j a = PowerSeries.coeff j c)
    (hbd : ∀ j ≤ m, PowerSeries.coeff j b = PowerSeries.coeff j d) :
    PowerSeries.coeff m (a * b) = PowerSeries.coeff m (c * d) := by
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := Finset.mem_antidiagonal.mp hp
  rw [hac _ (by omega), hbd _ (by omega)]

private theorem coeff_prod_congr {ι : Type*} (s : Finset ι) {a b : ι → PowerSeries ℂ} {n : ℕ}
    (h : ∀ i ∈ s, ∀ m ≤ n, PowerSeries.coeff m (a i) = PowerSeries.coeff m (b i)) :
    ∀ m ≤ n, PowerSeries.coeff m (∏ i ∈ s, a i) = PowerSeries.coeff m (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    intro m hm
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact coeff_mul_congr
      (fun j hj => h i (Finset.mem_insert_self i s) j (hj.trans hm))
      (fun j hj => ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) j (hj.trans hm))

private theorem euler_coeff (N m : ℕ) (hm : m ≤ N) (w : ℕ → ℂ) :
    let s := primes F N
    PowerSeries.coeff m (∏ p : s, PowerSeries.expand p.val.natDegree
      (mem_primes.mp p.property).1.2.natDegree_pos.ne' (PowerSeries.mk w)) =
      ∑ f ∈ fixedDegreeMonic F m, ∏ p : s, w ((normalizedFactors f).count p.val) := by
  classical
  dsimp only
  let s := primes F N
  let fprod (e : s → Fin (N + 1)) : F[X] := ∏ p : s, p.val ^ (e p : ℕ)
  let deg (e : s → Fin (N + 1)) := ∑ p : s, p.val.natDegree * (e p : ℕ)
  have hmonic (e : s → Fin (N + 1)) : (fprod e).Monic :=
    monic_prod_of_monic _ _ fun p _ => (mem_primes.mp p.property).1.1.pow _
  have hdeg (e : s → Fin (N + 1)) : (fprod e).natDegree = deg e := by
    dsimp only [fprod]
    rw [natDegree_prod_of_monic Finset.univ _
      (fun p _ => (mem_primes.mp p.property).1.1.pow _)]
    simp [deg, natDegree_pow, Nat.mul_comm]
  have hcount (e : s → Fin (N + 1)) (p : s) :
      (normalizedFactors (fprod e)).count p.val = e p := by
    let g (q : F[X]) := if h : q ∈ s then (e ⟨q, h⟩ : ℕ) else 0
    have he : fprod e = ∏ q ∈ s, q ^ g q := by
      change (∏ q ∈ s.attach, q.val ^ (e q : ℕ)) = _
      rw [← Finset.prod_attach s (fun q => q ^ g q)]
      exact Finset.prod_congr rfl fun q _ => by simp [g, q.property]
    rw [he, count_prod_powers s (fun q hq => (mem_primes.mp hq).1), ite_eq_left p.property]
    simp [g, p.property]
  change PowerSeries.coeff m (∏ p : s, _) = _
  rw [coeff_prod_congr Finset.univ
    (b := fun p : s => ∑ k : Fin (N + 1), PowerSeries.monomial
      (p.val.natDegree * (k : ℕ)) (w k))
    (fun p _ j hj => coeff_trunc_expand w
      (mem_primes.mp p.property).1.2.natDegree_pos.ne' hj) m hm]
  rw [Fintype.prod_sum, map_sum]
  simp only [PowerSeries.prod_monomial, PowerSeries.coeff_monomial]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun e _ => fprod e) ?_ ?_ ?_ ?_
  · intro e he
    exact mem_fixedDegreeMonic.mpr
      ⟨hmonic e, (hdeg e).trans (Finset.mem_filter.mp he).2.symm⟩
  · intro e _ e' _ he
    funext p
    exact Fin.ext ((hcount e p).symm.trans ((congrArg
      (fun f : F[X] => (normalizedFactors f).count p.val) he).trans (hcount e' p)))
  · intro f hf
    have hs : (normalizedFactors f).toFinset ⊆ s := fun p hp =>
      factor_mem_primes hm hf (Multiset.mem_toFinset.mp hp)
    have hmon := (mem_fixedDegreeMonic.mp hf).1
    have hrecon : (∏ p ∈ s, p ^ (normalizedFactors f).count p) = f := by
      rw [← Finset.prod_multiset_count_of_subset _ _ hs,
        prod_normalizedFactors_eq hmon.ne_zero, hmon.normalize_eq_self]
    have hb (p : s) : (normalizedFactors f).count p.val ≤ N := by
      have hdiv : p.val ^ (normalizedFactors f).count p.val ∣ f := by
        exact (Finset.dvd_prod_of_mem
          (fun q => q ^ (normalizedFactors f).count q) p.property).trans (dvd_of_eq hrecon)
      have hd := natDegree_le_of_dvd hdiv hmon.ne_zero
      rw [natDegree_pow, (mem_fixedDegreeMonic.mp hf).2] at hd
      exact (Nat.le_mul_of_pos_right _ (mem_primes.mp p.property).1.2.natDegree_pos).trans
        (hd.trans hm)
    let e (p : s) : Fin (N + 1) := ⟨_, Nat.lt_succ_of_le (hb p)⟩
    have he : fprod e = f := by
      rw [← Finset.prod_attach s (fun q => q ^ (normalizedFactors f).count q)] at hrecon
      exact hrecon
    exact ⟨e, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((hdeg e).symm.trans ((congrArg natDegree he).trans
        (mem_fixedDegreeMonic.mp hf).2)).symm⟩, he⟩
  · intro e _
    exact Finset.prod_congr rfl fun p _ => congrArg w (hcount e p).symm

open PowerSeries (coeff rescale binomialSeries)
local notation "Xₛ" => (PowerSeries.X : PowerSeries ℂ)

private noncomputable def binom (z : ℂ) : PowerSeries ℂ :=
  rescale (-1) (binomialSeries ℂ z)

private theorem coeff_binom (z : ℂ) (k : ℕ) :
    coeff k (binom z) = (ascPochhammer ℂ k).eval (-z) / (k.factorial : ℂ) := by
  have h := Ring.choose_neg' (-z) k
  rw [neg_neg] at h
  rw [binom, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, h,
    Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, ← mul_assoc, ← mul_pow]
  norm_num
  apply eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero k) |>.mpr
  rw [mul_comm, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]

private theorem binom_one : binom 1 = 1 - Xₛ := by
  have h := PowerSeries.binomialSeries_nat (R := ℂ) (A := ℂ) 1
  rw [Nat.cast_one, pow_one] at h
  rw [binom, h, map_add, map_one, PowerSeries.rescale_neg_one_X, sub_eq_add_neg]

private theorem binom_neg_one : binom (-1) = PowerSeries.mk (fun _ => 1) := by
  ext k
  rw [coeff_binom, PowerSeries.coeff_mk, neg_neg, ← Polynomial.ascPochhammer_smeval_eq_eval,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Ring.multichoose_one, nsmul_eq_mul,
    mul_one, div_self (by exact_mod_cast Nat.factorial_ne_zero k)]

private theorem one_sub_mul_geom : (1 - Xₛ) * binom (-1) = 1 := by
  rw [← binom_one, binom, binom, ← map_mul, ← PowerSeries.binomialSeries_add, add_neg_cancel,
    PowerSeries.binomialSeries_zero, map_one]

private noncomputable def localWeight (h : ℕ) (z : ℂ) (k : ℕ) : ℂ :=
  if k < h then if k = 1 then z else 1 else 0

private theorem localWeight_prod {N m h : ℕ} (hm : m ≤ N) (hh : 0 < h)
    {f : F[X]} (hf : f ∈ fixedDegreeMonic F m) (z : ℂ) :
    (∏ p : primes F N, localWeight h z ((normalizedFactors f).count p.val)) =
      if f ∈ hFree F h then z ^ omegaMult F 1 f else 0 := by
  classical
  let s := primes F N
  let M := normalizedFactors f
  have hmon := (mem_fixedDegreeMonic.mp hf).1
  have hs : M.toFinset ⊆ s := fun p hp => factor_mem_primes hm hf (Multiset.mem_toFinset.mp hp)
  have hpow {p : F[X]} (hp : p ∈ monicIrreducible F) :
      p ^ h ∣ f ↔ h ≤ M.count p := by
    rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hp.2 hmon.ne_zero,
      hp.1.normalize_eq_self, ENat.natCast_le_natCast]
  have hcond : f ∈ hFree F h ↔ ∀ p ∈ s, M.count p < h := by
    constructor
    · intro he p hp
      exact lt_of_not_ge fun hc => he.2 p (mem_primes.mp hp).1 ((hpow (mem_primes.mp hp).1).2 hc)
    · intro he
      refine ⟨hmon, fun p hp hd => ?_⟩
      have hc := (hpow hp).1 hd
      have hmem : p ∈ M := Multiset.count_pos.mp (hh.trans_le hc)
      exact (not_lt_of_ge hc) (he p (hs (Multiset.mem_toFinset.mpr hmem)))
  change (∏ p ∈ s.attach, localWeight h z (M.count p.val)) = _
  rw [Finset.prod_attach s (fun p => localWeight h z (M.count p))]
  by_cases he : f ∈ hFree F h
  · rw [ite_eq_left he]
    have hfilt : s.filter (fun p => M.count p = 1) =
        M.toFinset.filter (fun p => M.count p = 1) := by
      ext p
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨_, hc⟩ => ⟨Multiset.mem_toFinset.mpr
        (Multiset.count_pos.mp (by rw [hc]; decide)), hc⟩, fun ⟨hp, hc⟩ => ⟨hs hp, hc⟩⟩
    calc
      _ = ∏ p ∈ s, if M.count p = 1 then z else 1 := by
        exact Finset.prod_congr rfl fun p hp => ite_eq_left ((hcond.mp he) p hp)
      _ = _ := by
        rw [← Finset.prod_filter, Finset.prod_const, hfilt]
        simp only [omegaMult, ite_eq_right hmon.ne_zero]
        refine congrArg (z ^ ·) (congrArg Finset.card ?_)
        ext p
        simp only [Finset.mem_filter, Multiset.mem_toFinset, M]
        congr!
  · rw [ite_eq_right he]
    have hn : ¬ ∀ p ∈ s, M.count p < h := mt hcond.mpr he
    push Not at hn
    obtain ⟨p, hp, hc⟩ := hn
    exact Finset.prod_eq_zero hp (ite_eq_right (not_lt_of_ge hc))

private theorem coeff_subst_congr {D E : PowerSeries ℂ}
    (hD : D.constantCoeff = 0) (hE : E.constantCoeff = 0) {n : ℕ}
    (h : ∀ j ≤ n, coeff j D = coeff j E) (T : PowerSeries ℂ) :
    coeff n (T.subst D) = coeff n (T.subst E) := by
  rw [PowerSeries.coeff_subst' (.of_constantCoeff_zero' hD),
    PowerSeries.coeff_subst' (.of_constantCoeff_zero' hE)]
  have hp (k : ℕ) : ∀ j ≤ n, coeff j (D ^ k) = coeff j (E ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro j hj
      rw [pow_succ, pow_succ]
      exact coeff_mul_congr (fun i hi => ih i (hi.trans hj)) (fun i hi => h i (hi.trans hj))
  exact finsum_congr fun k => by rw [hp k n le_rfl]

private theorem subst_prod_binomial {ι : Type*} (s : Finset ι) (u : ι → PowerSeries ℂ)
    (h : ∀ i ∈ s, (u i).constantCoeff = 1) (z : ℂ) :
    (∏ i ∈ s, (binomialSeries ℂ z).subst (u i - 1)) =
      (binomialSeries ℂ z).subst ((∏ i ∈ s, u i) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PowerSeries.subst_zero_eq_C_constantCoeff]
  | insert i s hi ih =>
    have hs := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ih hs,
      PowerSeries.binomialSeries_subst_mul _ _ (by simp [h i (Finset.mem_insert_self i s)])
        (by rw [map_sub, map_prod, map_one, Finset.prod_eq_one hs, sub_self]) z]
    congr 1
    ring

private theorem expand_binom (d : ℕ) (hd : d ≠ 0) (z : ℂ) :
    PowerSeries.expand d hd (binom z) =
      (binomialSeries ℂ z).subst (PowerSeries.expand d hd (1 - Xₛ) - 1) := by
  rw [binom, PowerSeries.rescale_eq_subst, neg_one_smul, PowerSeries.expand_apply,
    PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)) (PowerSeries.HasSubst.X_pow hd),
    ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.X_pow hd), map_neg,
    PowerSeries.substAlgHom_X, map_sub, map_one, PowerSeries.expand_X]
  congr 1
  ring

private theorem coefficient_product (N m : ℕ) (hm : m ≤ N) (h : ℕ) (hh : 0 < h) (z : ℂ) :
    let s := primes F N
    hFreeOmegaOneB F h z m =
      coeff m (∏ p : s, PowerSeries.expand p.val.natDegree
        (mem_primes.mp p.property).1.2.natDegree_pos.ne'
        (PowerSeries.mk (localWeight h z) * binom z)) := by
  classical
  dsimp only
  let s := primes F N
  let E (p : s) : PowerSeries ℂ →ₐ[ℂ] PowerSeries ℂ := PowerSeries.expand p.val.natDegree
    (mem_primes.mp p.property).1.2.natDegree_pos.ne'
  let q : ℂ := Fintype.card F
  let G := ∏ p : s, E p (binom (-1))
  let U := ∏ p : s, E p (1 - Xₛ)
  let Cₕ := ∏ p : s, E p (PowerSeries.mk (localWeight h z))
  let L := rescale q (1 - Xₛ)
  let Z := rescale q (binom (-1))
  have hGL : Z * L = 1 := by
    dsimp only [Z, L]
    rw [← map_mul, mul_comm, one_sub_mul_geom, map_one]
  have hGU : G * U = 1 := by
    simp only [G, U, ← Finset.prod_mul_distrib, ← map_mul, mul_comm (binom (-1)),
      one_sub_mul_geom, map_one, Finset.prod_const_one]
  have hG (j : ℕ) (hj : j ≤ N) : coeff j G = coeff j Z := by
    dsimp only [G, Z]
    rw [binom_neg_one, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
    change coeff j (∏ p : s, E p (PowerSeries.mk (fun _ => 1))) = q ^ j * 1
    rw [euler_coeff N j hj (fun _ => 1)]
    simp [q, card_fixedDegreeMonic]
  have hUL (j : ℕ) (hj : j ≤ N) : coeff j U = coeff j L := by
    have he : (Z * U) * L = U := by rw [mul_right_comm, hGL, one_mul]
    calc
      coeff j U = coeff j ((Z * U) * L) := congrArg (coeff j) he.symm
      _ = coeff j (1 * L) := coeff_mul_congr (fun k hk =>
        (coeff_mul_congr (fun i hi => (hG i (hi.trans (hk.trans hj))).symm)
          (fun _ _ => rfl)).trans (congrArg (coeff k) hGU)) (fun _ _ => rfl)
      _ = coeff j L := by rw [one_mul]
  have hC (j : ℕ) (hj : j ≤ N) :
      coeff j Cₕ = ∑ f ∈ (fixedDegreeMonic F j).filter (· ∈ hFree F h), z ^ omegaMult F 1 f := by
    change coeff j (∏ p : s, E p (PowerSeries.mk (localWeight h z))) = _
    rw [euler_coeff N j hj (localWeight h z), Finset.sum_filter]
    exact Finset.sum_congr rfl fun f hf => localWeight_prod hj hh hf z
  have hUterm (p : s) : (E p (1 - Xₛ)).constantCoeff = 1 := by
    dsimp only [E]
    rw [PowerSeries.constantCoeff_expand, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero]
  have hU : U.constantCoeff = 1 := by
    dsimp only [U]
    rw [map_prod]
    exact Finset.prod_eq_one fun p _ => hUterm p
  have hBinom (j : ℕ) (hj : j ≤ N) :
      coeff j (∏ p : s, E p (binom z)) = coeff j (rescale q (binom z)) := by
    simp_rw [E, expand_binom]
    rw [subst_prod_binomial _ _ (fun p _ => hUterm p), binom, PowerSeries.rescale_eq_subst (-1),
      neg_one_smul, PowerSeries.rescale_eq_subst q,
      PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)) (PowerSeries.HasSubst.smul_X' q),
      ← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.smul_X' q), map_neg,
      PowerSeries.substAlgHom_X]
    change coeff j ((binomialSeries ℂ z).subst (U - 1)) =
      coeff j ((binomialSeries ℂ z).subst (-(q • Xₛ)))
    have hL : L - 1 = -(q • Xₛ) := by
      dsimp only [L]
      rw [map_sub, map_one, PowerSeries.rescale_X, PowerSeries.smul_eq_C_mul]
      ring
    rw [← hL]
    exact coeff_subst_congr (by rw [map_sub, hU, map_one, sub_self]) (by simp [L]) (fun k hk => by
      simp only [map_sub, hUL k (hk.trans hj)]) _
  change _ = coeff m (∏ p : s, E p (PowerSeries.mk (localWeight h z) * binom z))
  simp_rw [map_mul]
  rw [Finset.prod_mul_distrib, coeff_mul_congr (fun (_ : ℕ) _ => rfl)
    (fun j hj => hBinom j (hj.trans hm)), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hFreeOmegaOneB]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hC a ((Nat.le_of_lt_succ (Finset.mem_range.mp ha)).trans hm),
    PowerSeries.coeff_rescale, coeff_binom]
  ring

private noncomputable def mass (r : ℝ) (n : ℕ) (P : PowerSeries ℂ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ‖coeff k P‖ * r ^ k

private theorem mass_nonneg {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (P : PowerSeries ℂ) :
    0 ≤ mass r n P :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr _)

private theorem mass_one (r : ℝ) (n : ℕ) : mass r n 1 = 1 := by
  simp [mass, PowerSeries.coeff_one, apply_ite, Finset.sum_ite_eq']

private theorem mass_mul {r : ℝ} (hr : 0 ≤ r) (n : ℕ) (P Q : PowerSeries ℂ) :
    mass r n (P * Q) ≤ mass r n P * mass r n Q := by
  let s := Finset.range (n + 1)
  let w (p : ℕ × ℕ) := (‖coeff p.1 P‖ * r ^ p.1) * (‖coeff p.2 Q‖ * r ^ p.2)
  have hn (p : ℕ × ℕ) : 0 ≤ w p := by dsimp [w]; positivity
  calc
    mass r n (P * Q) ≤ ∑ k ∈ s, ∑ p ∈ Finset.antidiagonal k, w p := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [PowerSeries.coeff_mul]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr _)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => le_of_eq ?_
      rw [norm_mul, ← Finset.mem_antidiagonal.mp hp, pow_add]
      dsimp only [w]
      ring
    _ = ∑ p ∈ s.biUnion Finset.antidiagonal, w p := by
      rw [Finset.sum_biUnion]
      intro a _ b _ h
      refine Finset.disjoint_left.mpr fun p ha hb => h ?_
      exact (Finset.mem_antidiagonal.mp ha).symm.trans (Finset.mem_antidiagonal.mp hb)
    _ ≤ ∑ p ∈ s ×ˢ s, w p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hn p
      intro p hp
      obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hp
      have he := Finset.mem_antidiagonal.mp hpk
      have hk' : k < n + 1 := Finset.mem_range.mp hk
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩
    _ = _ := by simp only [Finset.sum_product, w, ← Finset.mul_sum, ← Finset.sum_mul, mass, s]

private theorem mass_prod {ι : Type*} {r : ℝ} (hr : 0 ≤ r) (n : ℕ)
    (s : Finset ι) (P : ι → PowerSeries ℂ) :
    mass r n (∏ i ∈ s, P i) ≤ ∏ i ∈ s, mass r n (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mass_mul hr n _ _).trans (mul_le_mul_of_nonneg_left ih (mass_nonneg hr n _))

private theorem norm_pochhammer_le {z : ℂ} {T : ℝ} (hT : ‖z‖ ≤ T) (k : ℕ) :
    ‖(ascPochhammer ℂ k).eval (-z)‖ ≤ (ascPochhammer ℝ k).eval T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have h : ‖-z + (k : ℂ)‖ ≤ T + (k : ℝ) := by
      calc
        _ ≤ ‖-z‖ + ‖(k : ℂ)‖ := norm_add_le _ _
        _ ≤ _ := by simpa only [norm_neg, Complex.norm_natCast] using add_le_add_left hT (k : ℝ)
    exact mul_le_mul ih h (norm_nonneg _) ((norm_nonneg _).trans ih)

private theorem norm_binom_le {z : ℂ} (L : ℕ) (hz : ‖z‖ ≤ (L : ℝ) + 1) (k : ℕ) :
    ‖coeff k (binom z)‖ ≤ ((k + L).choose L : ℝ) := by
  rw [coeff_binom, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mpr
  apply (norm_pochhammer_le hz k).trans
  apply le_of_eq
  have h := factorial_mul_ascPochhammer ℝ L k
  have h' : ((k + L).choose L : ℝ) * (k.factorial : ℝ) * (L.factorial : ℝ) =
      ((k + L).factorial : ℝ) := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k L
  apply mul_left_cancel₀ (by positivity : (L.factorial : ℝ) ≠ 0)
  calc
    _ = ((L + k).factorial : ℝ) := h
    _ = _ := by rw [Nat.add_comm L k, ← h']; ring

private theorem local_mass_bounded {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (A : ℝ) (h : ℕ) :
    ∃ K ≥ 0, ∀ z : ℂ, ‖z‖ ≤ A → ∀ n,
      mass r n (PowerSeries.mk (localWeight h z) * binom z) ≤ K := by
  obtain ⟨L, hL⟩ := exists_nat_ge A
  let M := max A 1
  let u (k : ℕ) := M * r ^ k
  let v (k : ℕ) := ((k + L).choose L : ℝ) * r ^ k
  have hu : Summable u := (summable_geometric_of_lt_one hr hr').mul_left M
  have hv : Summable v :=
    summable_choose_mul_geometric_of_norm_lt_one L (by rwa [Real.norm_of_nonneg hr])
  have hu₀ (k : ℕ) : 0 ≤ u k := mul_nonneg (zero_le_one.trans (le_max_right A 1)) (pow_nonneg hr _)
  have hv₀ (k : ℕ) : 0 ≤ v k := by dsimp [v]; positivity
  refine ⟨(∑' k, u k) * ∑' k, v k, mul_nonneg (tsum_nonneg hu₀) (tsum_nonneg hv₀), ?_⟩
  intro z hz n
  refine (mass_mul hr n _ _).trans (mul_le_mul ?_ ?_ (mass_nonneg hr n _) (tsum_nonneg hu₀))
  · refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr k)).trans
      (hu.sum_le_tsum _ fun k _ => hu₀ k)
    rw [PowerSeries.coeff_mk, localWeight]
    split_ifs
    · exact hz.trans (le_max_left A 1)
    · rw [norm_one]
      exact le_max_right A 1
    · rw [norm_zero]
      exact zero_le_one.trans (le_max_right A 1)
  · refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr k)).trans
      (hv.sum_le_tsum _ fun k _ => hv₀ k)
    exact norm_binom_le L (hz.trans (hL.trans (le_add_of_nonneg_right zero_le_one))) k

private theorem mass_expand_le {r : ℝ} (hr : 0 ≤ r) (n d : ℕ) (hd : d ≠ 0)
    (P : PowerSeries ℂ) : mass r n (PowerSeries.expand d hd P) ≤ mass (r ^ d) n P := by
  classical
  simp only [mass, PowerSeries.coeff_expand, apply_ite (norm : ℂ → ℝ), norm_zero, ite_mul,
    zero_mul, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_injOn (fun k => k / d) ?_ ?_ ?_ (fun _ _ _ => by positivity)
  · intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact (Nat.mul_div_cancel' ha').symm.trans
      ((congrArg (d * ·) he).trans (Nat.mul_div_cancel' hb'))
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr ((Nat.div_le_self j d).trans_lt
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
  · intro k hk
    rw [← pow_mul, Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2]

private theorem mass_expand_normalized {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {P : PowerSeries ℂ} (h0 : coeff 0 P = 1) (h1 : coeff 1 P = 0) (n d : ℕ) (hd : d ≠ 0) :
    mass r n (PowerSeries.expand d hd P) ≤ 1 + mass r n P / r ^ 2 * r ^ (2 * d) := by
  refine (mass_expand_le hr.le n d hd P).trans ?_
  let c := r ^ (2 * (d - 1))
  have hc : c = r ^ (2 * d) / r ^ 2 := by
    apply (eq_div_iff (pow_ne_zero _ hr.ne')).mpr
    dsimp only [c]
    rw [← pow_add]
    congr 1
    omega
  calc
    mass (r ^ d) n P ≤ ∑ k ∈ Finset.range (n + 1),
        ((if k = 0 then 1 else 0) + c * (‖coeff k P‖ * r ^ k)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : k = 0
      · subst k
        simp only [h0, norm_one, pow_zero, mul_one]
        exact le_add_of_nonneg_right (pow_nonneg hr.le _)
      by_cases hk' : k = 1
      · subst k
        simp [h1]
      rw [ite_eq_right hk, zero_add, mul_left_comm, ← pow_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      dsimp only [c]
      rw [← pow_add]
      apply pow_le_pow_of_le_one hr.le hr'
      have he : (d - 1).succ = d := by omega
      calc
        2 * (d - 1) + k ≤ k * (d - 1) + k := by
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
        _ = d * k := by rw [Nat.mul_comm k, ← Nat.succ_mul, he]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc]
      simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ite_true, mass]
      ring

private theorem normalized_coeff_zero (h : ℕ) (hh : 2 ≤ h) (z : ℂ) :
    coeff 0 (PowerSeries.mk (localWeight h z) * binom z) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_mk, coeff_binom]
  simp [localWeight, (by omega : 0 < h)]

private theorem normalized_coeff_one (h : ℕ) (hh : 2 ≤ h) (z : ℂ) :
    coeff 1 (PowerSeries.mk (localWeight h z) * binom z) = 0 := by
  rw [PowerSeries.coeff_one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [PowerSeries.coeff_mk, coeff_binom, localWeight, Nat.lt_of_lt_of_le (by decide : 1 < 2) hh,
    Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hh)]

private theorem prime_sum_le (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {r : ℝ} (hr : 0 ≤ r) (hrq : (Fintype.card F : ℝ) * r ^ 2 < 1) (N : ℕ) :
    ∑ p ∈ primes F N, r ^ (2 * p.natDegree) ≤
      ∑' k : ℕ, ((Fintype.card F : ℝ) * r ^ 2) ^ k := by
  classical
  rw [primes, Finset.sum_biUnion]
  · have hbase : 0 ≤ (Fintype.card F : ℝ) * r ^ 2 :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr 2)
    have hseries := summable_geometric_of_lt_one hbase hrq
    refine (Finset.sum_le_sum ?_).trans (hseries.sum_le_tsum _ fun k _ => pow_nonneg hbase k)
    intro d _
    calc
      _ = ∑ _p ∈ (fixedDegreeMonic F d).filter Irreducible, (r ^ 2) ^ d := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(mem_fixedDegreeMonic.mp (Finset.mem_filter.mp hp).1).2, pow_mul]
      _ = ((fixedDegreeMonic F d).filter Irreducible).card * (r ^ 2) ^ d := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        rw [mul_pow, ← Nat.cast_pow, ← card_fixedDegreeMonic]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
          (by positivity)
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun p ha hb => hab ?_
    exact (mem_fixedDegreeMonic.mp (Finset.mem_filter.mp ha).1).2.symm.trans
      (mem_fixedDegreeMonic.mp (Finset.mem_filter.mp hb).1).2

end EulerProduct

@[expose] public section

/-- **Weighted coefficient bound for $B_{1,S_h}$.** Let $F$ be a finite field with $q$ elements,
let $h \ge 2$ be a natural number, and let $A$ and $\sigma > 1/2$ be real numbers. Let $S_h$ be
the set of $h$-free monic polynomials over $F$ (those divisible by no $P^h$ with $P$ monic
irreducible) and $\omega_1(f)$ the number of distinct monic irreducible factors of $f$ of
multiplicity exactly $1$. For a complex number $z$ and a natural number $a$ let $B_z(a)$ be the
coefficient of $u^a$ in the formal power series
$$B_{1,S_h}(u, z) = (1 - qu)^z \sum_{f \in S_h} z^{\omega_1(f)} u^{\deg f},$$
where $(1 - qu)^z = \sum_{m \ge 0} \binom{z}{m} (-qu)^m$. Then there is a real constant $c$ such
that for every complex number $z$ with $|z| \le A$ and every natural number $n \ge 2$,
$$\sum_{a=0}^{n} |B_z(a)|\, q^{-\sigma a} \le c.$$

Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Lemma 2 (`integers-2025-A9-lem-2`). -/
public theorem hFreeOmegaOneB_weighted_sum_bounded
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h : ℕ) (hh : 2 ≤ h) (A σ : ℝ)
    (hσ : 1 / 2 < σ) :
    ∃ c : ℝ, ∀ z : ℂ, ‖z‖ ≤ A → ∀ n : ℕ, 2 ≤ n →
      ∑ a ∈ Finset.range (n + 1),
        ‖hFreeOmegaOneB F h z a‖ / (Fintype.card F : ℝ) ^ (σ * a) ≤ c
    := by
  classical
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by
    change 1 < (Fintype.card F : ℝ)
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq₀ : 0 < q := zero_lt_one.trans hq
  let r : ℝ := q ^ (-σ)
  have hr : 0 < r := Real.rpow_pos_of_pos hq₀ _
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hqr : q * r ^ 2 < 1 := by
    have he : r ^ (2 : ℕ) = q ^ (-σ * (2 : ℝ)) := by
      dsimp only [r]
      rw [← Real.rpow_mul_natCast hq₀.le, Nat.cast_ofNat]
    calc
      q * r ^ 2 = q ^ (1 : ℝ) * q ^ (-σ * (2 : ℝ)) := by rw [he, Real.rpow_one]
      _ = q ^ (1 - 2 * σ) := by rw [← Real.rpow_add hq₀]; congr 1; ring
      _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  obtain ⟨K, hK, hbound⟩ := local_mass_bounded hr.le hr' A h
  let C := K / r ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨Real.exp (C * ∑' k : ℕ, (q * r ^ 2) ^ k), ?_⟩
  intro z hz n _
  let s := primes F n
  let P := PowerSeries.mk (localWeight h z) * binom z
  let E (p : s) := PowerSeries.expand p.val.natDegree
    (mem_primes.mp p.property).1.2.natDegree_pos.ne' P
  calc
    _ = mass r n (∏ p : s, E p) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [coefficient_product (F := F) n a (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) h
        (by omega) z]
      change _ / q ^ (σ * a) = _ * r ^ a
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq₀.le, neg_mul, Real.rpow_neg hq₀.le,
        div_eq_mul_inv]
    _ ≤ ∏ p : s, mass r n (E p) := mass_prod hr.le n _ _
    _ ≤ ∏ p : s, (1 + C * r ^ (2 * p.val.natDegree)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => mass_nonneg hr.le _ _) fun p _ => ?_
      have hp := (mem_primes.mp p.property).1.2.natDegree_pos.ne'
      refine (mass_expand_normalized hr hr'.le (normalized_coeff_zero h hh z)
        (normalized_coeff_one h hh z) n _ hp).trans ?_
      have hdiv : mass r n P / r ^ 2 ≤ C :=
        div_le_div_of_nonneg_right (hbound z hz n) (pow_nonneg hr.le 2)
      exact add_le_add_right (mul_le_mul_of_nonneg_right hdiv (pow_nonneg hr.le _)) 1
    _ ≤ _ := by
      refine (Real.prod_one_add_le_exp_sum _ (f := fun p : s => C * r ^ (2 * p.val.natDegree))
        (by intros; positivity)).trans ?_
      rw [← Finset.mul_sum]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hC
      change (∑ p ∈ s.attach, r ^ (2 * p.val.natDegree)) ≤ _
      rw [Finset.sum_attach s (fun p : F[X] => r ^ (2 * p.natDegree))]
      exact prime_sum_le F hr.le hqr n

end

end MetaMathlibExt
