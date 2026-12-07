/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Nat.Digits.Defs
public import MathlibExt.Combinatorics.Enumerative.A005717ZeroDensity
public import MathlibExt.Combinatorics.Enumerative.CentralTrinomialPrimeSymmetry
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModP
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinPrimeSymmetry
public import MathlibExt.Combinatorics.Enumerative.ConstantTermDigitCarry
public import MathlibExt.Combinatorics.Enumerative.RiordanNumber
public import MathlibExt.Data.Set.Density
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinZeroDigitPrimeMinusTwo
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinSmallLastDigit
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinDigitPrimeMinusTwo
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinRecurrence
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPGeneralizedMotzkinDigitPrimeMinusOne
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPGeneralizedMotzkinZeroDensityOne
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPMotzkinZeroDensity
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPA005773ZeroDensity
public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinModPSymmetricConstantTermZeroDensityFormula

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Nat.Count
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.ConstantTermZeroDensity

/-!
# Generalized Motzkin and Riordan densities modulo a prime

Proves the four remaining density theorems from Nadav Kohen,
*Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22:

1. `symmetricConstantTerm_zero_density_one` (Lemma 2, density-one case),
2. `generalizedMotzkin_zero_density_formula` (Theorem 3, zero-density formula),
3. `generalizedMotzkin_nonzero_density` (Theorem 3, equidistribution of nonzero residues),
4. `riordan_zero_density` (Proposition 7, zero density of Riordan numbers).
-/

namespace MetaMathlibExt

open LaurentPolynomial Filter Topology

@[expose] public section

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → LaurentPolynomial ℤ) (j : ℤ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      ih]

/-- **Density one for zeros of shifted combinations of central trinomial coefficients.** Let
$\alpha$ and $\beta$ be integers with $\alpha \neq 0$, and write $a_r$ for the generalized central
trinomial coefficient with parameters $\alpha, \beta$, the constant term of
$(\alpha x^{-1} + \beta + \alpha x)^r$. Let $p$ be a prime, let $h < p$ be a natural number, let
$(c_i)_{i \ge 0}$ be a sequence of integers, and set $b_r = \sum_{i=0}^{h} c_i a_{r+i}$ for
$r \in \mathbb{N}$. If $a_r \equiv 0 \pmod p$ for some $r \in \mathbb{N}$, then the set of
$r \in \mathbb{N}$ with $b_r \equiv 0 \pmod p$ has natural density $1$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers
Modulo p*, INTEGERS 26 (2026), Article A22, Lemma 2. -/
public theorem symmetricConstantTerm_zero_density_one
    (α β : ℤ) (hα : α ≠ 0) (c : ℕ → ℤ) (h p : ℕ)
    (hp : p.Prime) (hph : h < p)
    (hzero : ∃ r : ℕ, centralTrinomial α β r ≡ 0 [ZMOD p]) :
    let b := fun r : ℕ =>
      ∑ i ∈ Finset.range (h + 1), c i * centralTrinomial α β (r + i)
    ({r | b r ≡ 0 [ZMOD p]} : Set ℕ).HasDensity 1 := by
  have _ := hα
  have _ := hph
  intro b
  let e := AddMonoidAlgebra.mapDomainRingEquiv ℤ
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ)).symm
  have hcoeff (F : LaurentPolynomial ℤ) : (e F).coeff 0 = F.coeff 0 := by
    simp [e]
  let P : LaurentPolynomial ℤ := trinomialLaurent α β
  let Q : LaurentPolynomial ℤ := ∑ i ∈ Finset.range (h + 1), C (c i) * P ^ i
  have hb (r : ℕ) : b r = (P ^ r * Q).coeff 0 := by
    dsimp only [b, Q]
    rw [Finset.mul_sum, coeff_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change c i * (P ^ (r + i)).coeff 0 = (P ^ r * (C (c i) * P ^ i)).coeff 0
    rw [← mul_assoc, mul_comm (P ^ r), mul_assoc, ← pow_add, mul_comm (C (c i))]
    change _ = (P ^ (r + i) * AddMonoidAlgebra.single (0 : ℤ) (c i)).coeff 0
    rw [AddMonoidAlgebra.coeff_mul_single_apply, neg_zero, add_zero, mul_comm]
  obtain ⟨r, hr⟩ := hzero
  have hP : ∃ n, (p : ℤ) ∣ (e P ^ n).coeff 0 := by
    refine ⟨r, ?_⟩
    rw [← map_pow, hcoeff]
    exact Int.modEq_zero_iff_dvd.mp hr
  have hdens := (constantTerm_zero_density_mod_prime hp (e P) hP (e Q)).1
  simpa only [← map_pow, ← map_mul, hcoeff, ← hb, ← Int.modEq_zero_iff_dvd] using hdens

/-! ### Helper lemmas for `generalizedMotzkin_zero_density_formula` -/

private theorem centralTrinomial_zero_eq_one (a b : ℤ) :
    centralTrinomial a b 0 = 1 := by
  simp [centralTrinomial]

private theorem centralTrinomial_one_eq_b (a b : ℤ) :
    centralTrinomial a b 1 = b := by
  rw [centralTrinomial, pow_one, trinomialLaurent, ← single_eq_C_mul_T, ← single_eq_C_mul_T,
    ← single_eq_C]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  change (Finsupp.single (-1 : ℤ) a) 0 + (Finsupp.single (0 : ℤ) b) 0 +
    (Finsupp.single (1 : ℤ) a) 0 = b
  simp

private theorem disc_ne_zero_of_centralTrinomial_ne_zero
    (a b : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hnonzero : ∀ r < p, ¬(centralTrinomial a b r ≡ 0 [ZMOD p])) :
    ¬(b ^ 2 - 4 * a ^ 2 ≡ 0 [ZMOD p]) := by
  intro hdisc
  have hsym := centralTrinomial_mod_prime_symmetry a b p 0 hp hp2 (Nat.zero_le _)
  rw [Nat.sub_zero, Nat.sub_zero, centralTrinomial_zero_eq_one, mul_one] at hsym
  have hpow : (b ^ 2 - 4 * a ^ 2) ^ ((p - 1) / 2) ≡ 0 [ZMOD p] := by
    have hpos : 0 < (p - 1) / 2 := by omega
    simpa [zero_pow hpos.ne'] using hdisc.pow ((p - 1) / 2)
  exact hnonzero (p - 1) (by omega) (hsym.trans hpow)

private theorem trinomial_reflection_zmod
    (a b : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) (k : ℕ) (hk : k < p) :
    (centralTrinomial a b (p - 1 - k) : ZMod p) * ((b ^ 2 - 4 * a ^ 2 : ℤ) : ZMod p) ^ k =
      (centralTrinomial a b (p - 1) : ZMod p) * (centralTrinomial a b k : ZMod p) := by
  let h := (p - 1) / 2
  have hpodd := hp.odd_of_ne_two (ne_of_gt hp2)
  have hph : p - 1 = 2 * h := by dsimp [h]; obtain ⟨m, hm⟩ := hpodd; omega
  have ht := centralTrinomial_mod_prime_symmetry a b p 0 hp hp2 (Nat.zero_le _)
  rw [Nat.sub_zero, Nat.sub_zero, centralTrinomial_zero_eq_one, mul_one,
    ← ZMod.intCast_eq_intCast_iff] at ht
  push_cast at ht
  set D : ZMod p := ((b ^ 2 - 4 * a ^ 2 : ℤ) : ZMod p)
  have ht' : (centralTrinomial a b (p - 1) : ZMod p) = D ^ h := by
    simpa [D] using ht
  by_cases hkh : k ≤ h
  · have hs := centralTrinomial_mod_prime_symmetry a b p k hp hp2 hkh
    rw [← ZMod.intCast_eq_intCast_iff] at hs
    push_cast at hs
    have hs' : (centralTrinomial a b (p - 1 - k) : ZMod p) =
        D ^ (h - k) * (centralTrinomial a b k : ZMod p) := by
      simpa [D] using hs
    rw [hs', ht', mul_right_comm, ← pow_add, Nat.sub_add_cancel hkh]
  · let j := p - 1 - k
    have hj : j ≤ h := by dsimp [j]; omega
    have hs := centralTrinomial_mod_prime_symmetry a b p j hp hp2 hj
    have hi : p - 1 - j = k := by dsimp [j]; omega
    rw [hi, ← ZMod.intCast_eq_intCast_iff] at hs
    push_cast at hs
    have hs' : (centralTrinomial a b k : ZMod p) =
        D ^ (h - j) * (centralTrinomial a b j : ZMod p) := by
      simpa [D] using hs
    have he : h + (h - j) = k := by dsimp [j]; omega
    rw [ht', hs', ← mul_assoc, ← pow_add, he, mul_comm]

/-- **Zero density formula for generalized Motzkin numbers modulo a prime.** Let $a, b$ be
integers and let $p > 2$ be a prime with $a \not\equiv 0 \pmod p$. Write $T_r = T^{(a,b)}_r$ for
the generalized central trinomial coefficients and $M_n = M^{(a,b)}_n$ for the generalized Motzkin
numbers, and suppose that $T_r \not\equiv 0 \pmod p$ for every $r < p$. Let $A$ be the number of
$r < p - 2$ with $M_r \equiv 0 \pmod p$, let $B$ be the number of $m < p - 1$ with
$b T_m \equiv T_{p-1} T_{m+1} \pmod p$, and let $C$ be the number of $m < p - 1$ with
$b T_m \equiv T_{m+1} \pmod p$. Then the set of $n \in \mathbb{N}$ with $M_n \equiv 0 \pmod p$ has
natural density
$$D_0 = \frac{A}{p} + \frac{2B}{(p-1)(p+1)} + \frac{2C}{(p-1)p(p+1)}.$$

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Theorem 3. The hypothesis $a \not\equiv 0 \pmod p$ is implicit in
the paper, which cancels $2a^2$. -/
public theorem generalizedMotzkin_zero_density_formula
    (a b : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (ha : ¬(a ≡ 0 [ZMOD p]))
    (hnonzero : ∀ r < p, ¬(centralTrinomial a b r ≡ 0 [ZMOD p])) :
    let D₀ :=
      ((((Finset.range (p - 2)).filter
          (fun r => generalizedMotzkin a b r ≡ 0 [ZMOD p])).card : ℝ) /
          (p : ℝ) +
        2 * (((Finset.range (p - 1)).filter (fun m =>
          b * centralTrinomial a b m ≡
            centralTrinomial a b (p - 1) * centralTrinomial a b (m + 1)
            [ZMOD p])).card : ℝ) /
          (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) +
        2 * (((Finset.range (p - 1)).filter (fun m =>
          b * centralTrinomial a b m ≡ centralTrinomial a b (m + 1)
            [ZMOD p])).card : ℝ) /
          (((p - 1 : ℕ) : ℝ) * (p : ℝ) * (p + 1 : ℝ)))
    ({n | generalizedMotzkin a b n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity D₀ := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have ha0 : a ≠ 0 := fun h => ha (by simp [h, Int.ModEq])
  have hdisc := disc_ne_zero_of_centralTrinomial_ne_zero a b p hp hp2 hnonzero
  have hDne : ((b ^ 2 - 4 * a ^ 2 : ℤ) : ZMod p) ≠ 0 := by
    simpa [← ZMod.intCast_eq_intCast_iff] using hdisc
  have h2a2 : ((2 * a ^ 2 : ℤ) : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
    have ha' : (a : ZMod p) ≠ 0 := by simpa [← ZMod.intCast_eq_intCast_iff] using ha
    push_cast
    exact mul_ne_zero h2 (pow_ne_zero 2 ha')
  have hall : ∀ r : ℕ, ¬(centralTrinomial a b r ≡ 0 [ZMOD p]) :=
    fun r => centralTrinomial_mod_prime_ne_zero a b p r hp hnonzero
  let c : ℕ → ℤ := fun i => if i = 0 then 4 * a ^ 2 - b ^ 2 else if i = 1 then 2 * b else -1
  have hseq (n : ℕ) :
      ∑ i ∈ Finset.range 3, c i * centralTrinomial a b (n + i) =
        2 * a ^ 2 * generalizedMotzkin a b n := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [c, zero_add, add_zero, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one]
    rw [generalizedMotzkin_centralTrinomial_relation]
    ring
  have hiff (n : ℕ) :
      (∑ i ∈ Finset.range 3, c i * centralTrinomial a b (n + i)) ≡ 0 [ZMOD p] ↔
        generalizedMotzkin a b n ≡ 0 [ZMOD p] := by
    rw [hseq, ← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero,
      Int.cast_mul, mul_eq_zero, show ((2 * a ^ 2 : ℤ) : ZMod p) = 0 ↔ False from
        iff_false_intro h2a2, false_or]
  have hmain := symmetricConstantTerm_zero_density_formula a b ha0 c 2 p hp hp2 hall
  dsimp only at hmain
  have hset : ({r | (∑ i ∈ Finset.range 3, c i * centralTrinomial a b (r + i)) ≡ 0 [ZMOD p]} :
      Set ℕ) = {n | generalizedMotzkin a b n ≡ 0 [ZMOD p]} := by
    ext n; exact hiff n
  rw [hset] at hmain
  let T (r : ℕ) : ZMod p := centralTrinomial a b r
  let D : ZMod p := ((b ^ 2 - 4 * a ^ 2 : ℤ) : ZMod p)
  have hTsq : T (p - 1) ^ 2 = 1 := by
    have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
      (centralTrinomial_prime_minus_one_sq a b p hp hdisc)
    simpa [T] using h
  have hTne : T (p - 1) ≠ 0 := by
    intro h; rw [h, zero_pow two_ne_zero] at hTsq; exact zero_ne_one hTsq
  have hrec : ((4 * a ^ 2 - b ^ 2 : ℤ) : ZMod p) * T (p - 2) + 2 * (b : ZMod p) * T (p - 1) =
      (b : ZMod p) * T (p - 1) := by
    have h := congrArg (Int.castRingHom (ZMod p)) (centralTrinomial_recurrence a b (p - 2))
    have hi1 : p - 2 + 1 = p - 1 := by omega
    have hi2 : p - 2 + 2 = p := by omega
    have hc : ((p - 2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub hp2.le, ZMod.natCast_self, zero_sub, Nat.cast_ofNat]
    norm_num [hi1, hi2, hc] at h
    push_cast
    dsimp only [T]
    linear_combination h
  have hS1 : ((∑ i ∈ Finset.range (min 2 (p - (p - 2) - 1) + 1),
      c i * centralTrinomial a b (p - 2 + i) : ℤ) : ZMod p) = (b : ZMod p) * T (p - 1) := by
    have hmin : min 2 (p - (p - 2) - 1) = 1 := by omega
    rw [hmin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [c, zero_add, add_zero, ↓reduceIte, one_ne_zero, show p - 2 + 1 = p - 1 by omega]
    push_cast
    simpa [T] using hrec
  have hS1' : ((∑ i ∈ Finset.Icc (min 2 (p - (p - 2) - 1) + 1) 2,
      c i * centralTrinomial a b (i - (p - (p - 2))) : ℤ) : ZMod p) = -1 := by
    have hmin : min 2 (p - (p - 2) - 1) = 1 := by omega
    rw [hmin, Finset.Icc_self, Finset.sum_singleton]
    simp [c, show 2 - (p - (p - 2)) = 0 by omega, centralTrinomial_zero_eq_one]
  have hS2 : ((∑ i ∈ Finset.range (min 2 (p - (p - 1) - 1) + 1),
      c i * centralTrinomial a b (p - 1 + i) : ℤ) : ZMod p) = -D * T (p - 1) := by
    have hmin : min 2 (p - (p - 1) - 1) = 0 := by omega
    rw [hmin, Finset.sum_range_one]
    simp only [c, add_zero, ↓reduceIte, Int.cast_mul, T, D]
    push_cast
    ring
  have hS2' : ((∑ i ∈ Finset.Icc (min 2 (p - (p - 1) - 1) + 1) 2,
      c i * centralTrinomial a b (i - (p - (p - 1))) : ℤ) : ZMod p) = (b : ZMod p) := by
    have hmin : min 2 (p - (p - 1) - 1) = 0 := by omega
    rw [hmin, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp only [c, one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      show 1 - (p - (p - 1)) = 0 by omega, show 2 - (p - (p - 1)) = 1 by omega,
      centralTrinomial_zero_eq_one, centralTrinomial_one_eq_b]
    push_cast
    ring
  have hIcc : Finset.Icc (p - 2) (p - 1) = {p - 2, p - 1} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hne21 : p - 2 ≠ p - 1 := by omega
  -- Helper to split a boundary filter card into `r = p - 2` and `r = p - 1`.
  have hsplit (P : ℕ × ℕ → Prop) [DecidablePred P] :
      (((Finset.Icc (p - 2) (p - 1)).product (Finset.range (p - 1))).filter P).card =
        ((Finset.range (p - 1)).filter (fun m => P (p - 2, m))).card +
        ((Finset.range (p - 1)).filter (fun m => P (p - 1, m))).card := by
    rw [hIcc, Finset.product_eq_sprod]
    have hdisj : Disjoint
        (({p - 2} : Finset ℕ) ×ˢ (Finset.range (p - 1)))
        (({p - 1} : Finset ℕ) ×ˢ (Finset.range (p - 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_product, Finset.mem_singleton] at hx1 hx2
      exact hne21 (hx1.1.symm.trans hx2.1)
    have hunion : ({p - 2, p - 1} : Finset ℕ) ×ˢ (Finset.range (p - 1)) =
        ({p - 2} : Finset ℕ) ×ˢ (Finset.range (p - 1)) ∪
        ({p - 1} : Finset ℕ) ×ˢ (Finset.range (p - 1)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))]
    congr 1
    · refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hx ⊢
        exact ⟨hx.1.2, by rw [← hx.1.1, Prod.mk.eta]; exact hx.2⟩
      · intro x hx y hy h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hx hy
        exact Prod.ext (hx.1.1.trans hy.1.1.symm) h
      · intro m hm
        simp only [Finset.mem_filter] at hm
        exact ⟨(p - 2, m),
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hm.1⟩, hm.2⟩,
          rfl⟩
    · refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hx ⊢
        exact ⟨hx.1.2, by rw [← hx.1.1, Prod.mk.eta]; exact hx.2⟩
      · intro x hx y hy h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hx hy
        exact Prod.ext (hx.1.1.trans hy.1.1.symm) h
      · intro m hm
        simp only [Finset.mem_filter] at hm
        exact ⟨(p - 1, m),
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hm.1⟩, hm.2⟩,
          rfl⟩
  -- Reflection equivalence on `m < p - 1`: `m ↦ p - 2 - m`.
  have hrefl (e : ZMod p) (he : e ^ 2 = 1) (m : ℕ) (hm : m < p - 1) :
      D * T (p - 1) * T m = (b : ZMod p) * e * T (m + 1) ↔
        (b : ZMod p) * T (p - 2 - m) = e * T (p - 1) * T (p - 2 - m + 1) := by
    have h1 := trinomial_reflection_zmod a b p hp hp2 m (by omega)
    have h2 := trinomial_reflection_zmod a b p hp hp2 (m + 1) (by omega)
    have hi1 : p - 1 - m = p - 2 - m + 1 := by omega
    have hi2 : p - 1 - (m + 1) = p - 2 - m := by omega
    rw [hi1] at h1
    rw [hi2] at h2
    change T (p - 2 - m + 1) * D ^ m = T (p - 1) * T m at h1
    change T (p - 2 - m) * D ^ (m + 1) = T (p - 1) * T (m + 1) at h2
    have hDm : D ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hDne
    have hL : T (p - 1) * (D * T (p - 1) * T m) =
        T (p - 1) * T (p - 2 - m + 1) * D ^ (m + 1) := by
      calc T (p - 1) * (D * T (p - 1) * T m)
          = D * T (p - 1) * (T (p - 1) * T m) := by ring
        _ = D * T (p - 1) * (T (p - 2 - m + 1) * D ^ m) := by rw [← h1]
        _ = T (p - 1) * T (p - 2 - m + 1) * D ^ (m + 1) := by rw [pow_succ]; ring
    have hR : T (p - 1) * ((b : ZMod p) * e * T (m + 1)) =
        (b : ZMod p) * e * T (p - 2 - m) * D ^ (m + 1) := by
      calc T (p - 1) * ((b : ZMod p) * e * T (m + 1))
          = (b : ZMod p) * e * (T (p - 1) * T (m + 1)) := by ring
        _ = (b : ZMod p) * e * (T (p - 2 - m) * D ^ (m + 1)) := by rw [← h2]
        _ = (b : ZMod p) * e * T (p - 2 - m) * D ^ (m + 1) := by ring
    rw [← mul_right_inj' hTne, hL, hR, mul_left_inj' hDm]
    constructor <;> intro h
    · calc (b : ZMod p) * T (p - 2 - m)
          = e * ((b : ZMod p) * e * T (p - 2 - m)) := by
              linear_combination -(b : ZMod p) * T (p - 2 - m) * he
        _ = e * (T (p - 1) * T (p - 2 - m + 1)) := by rw [← h]
        _ = e * T (p - 1) * T (p - 2 - m + 1) := by ring
    · calc T (p - 1) * T (p - 2 - m + 1)
          = e * (e * T (p - 1) * T (p - 2 - m + 1)) := by
              linear_combination -T (p - 1) * T (p - 2 - m + 1) * he
        _ = e * ((b : ZMod p) * T (p - 2 - m)) := by rw [← h]
        _ = (b : ZMod p) * e * T (p - 2 - m) := by ring
  -- Helper for reflection bijection on `Finset.range (p - 1)`.
  have hbij (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
      (hPQ : ∀ m < p - 1, P m ↔ Q (p - 2 - m)) :
      ((Finset.range (p - 1)).filter P).card = ((Finset.range (p - 1)).filter Q).card := by
    refine Finset.card_bij (fun m _ => p - 2 - m) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      exact ⟨by omega, (hPQ m hm.1).mp hm.2⟩
    · intro m hm n hn h
      simp only [Finset.mem_filter, Finset.mem_range] at hm hn
      omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      refine ⟨p - 2 - n,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      exact (hPQ (p - 2 - n) (by omega)).mpr (by simpa [show p - 2 - (p - 2 - n) = n by omega]
        using hn.2)
  -- Identify the three counts in `hmain` with `A`, `2 * B`, and `2 * C`.
  let A := ((Finset.range (p - 2)).filter
    (fun r => generalizedMotzkin a b r ≡ 0 [ZMOD p])).card
  let B := ((Finset.range (p - 1)).filter (fun m =>
    b * centralTrinomial a b m ≡
      centralTrinomial a b (p - 1) * centralTrinomial a b (m + 1) [ZMOD p])).card
  let C := ((Finset.range (p - 1)).filter (fun m =>
    b * centralTrinomial a b m ≡ centralTrinomial a b (m + 1) [ZMOD p])).card
  have hN0 : ((Finset.range (p - 2)).filter (fun r =>
      (∑ i ∈ Finset.range 3, c i * centralTrinomial a b (r + i)) ≡ 0 [ZMOD p])).card = A := by
    dsimp [A]; congr 1; exact Finset.filter_congr fun r _ => hiff r
  have hN1 : (((Finset.Icc (p - 2) (p - 1)).product (Finset.range (p - 1))).filter (fun nm =>
      let r := nm.1
      let m := nm.2
      let C' := min 2 (p - r - 1)
      centralTrinomial a b m *
        (∑ i ∈ Finset.range (C' + 1), c i * centralTrinomial a b (r + i)) ≡
      -(centralTrinomial a b (m + 1) *
        (∑ i ∈ Finset.Icc (C' + 1) 2,
          c i * centralTrinomial a b (i - (p - r)))) [ZMOD p])).card = 2 * B := by
    rw [hsplit]
    have h1 : ((Finset.range (p - 1)).filter (fun m =>
        centralTrinomial a b m *
          (∑ i ∈ Finset.range (min 2 (p - (p - 2) - 1) + 1),
            c i * centralTrinomial a b (p - 2 + i)) ≡
        -(centralTrinomial a b (m + 1) *
          (∑ i ∈ Finset.Icc (min 2 (p - (p - 2) - 1) + 1) 2,
            c i * centralTrinomial a b (i - (p - (p - 2))))) [ZMOD p])).card = B := by
      dsimp [B]; congr 1
      refine Finset.filter_congr fun m _ => ?_
      rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
      push_cast [hS1, hS1']
      change T m * ((b : ZMod p) * T (p - 1)) = -(T (m + 1) * -1) ↔
        (b : ZMod p) * T m = T (p - 1) * T (m + 1)
      constructor <;> intro h
      · calc (b : ZMod p) * T m
            = T (p - 1) * (T m * ((b : ZMod p) * T (p - 1))) := by
                linear_combination -(b : ZMod p) * T m * hTsq
          _ = T (p - 1) * -(T (m + 1) * -1) := by rw [h]
          _ = T (p - 1) * T (m + 1) := by ring
      · calc T m * ((b : ZMod p) * T (p - 1))
            = T (p - 1) * ((b : ZMod p) * T m) := by ring
          _ = T (p - 1) * (T (p - 1) * T (m + 1)) := by rw [h]
          _ = -(T (m + 1) * -1) := by linear_combination T (m + 1) * hTsq
    have h2 : ((Finset.range (p - 1)).filter (fun m =>
        centralTrinomial a b m *
          (∑ i ∈ Finset.range (min 2 (p - (p - 1) - 1) + 1),
            c i * centralTrinomial a b (p - 1 + i)) ≡
        -(centralTrinomial a b (m + 1) *
          (∑ i ∈ Finset.Icc (min 2 (p - (p - 1) - 1) + 1) 2,
            c i * centralTrinomial a b (i - (p - (p - 1))))) [ZMOD p])).card = B := by
      dsimp [B]
      refine hbij _ _ fun m hm => ?_
      rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
      push_cast [hS2, hS2']
      change T m * (-D * T (p - 1)) = -(T (m + 1) * (b : ZMod p)) ↔
        (b : ZMod p) * T (p - 2 - m) = T (p - 1) * T (p - 2 - m + 1)
      have heq : T m * (-D * T (p - 1)) = -(T (m + 1) * (b : ZMod p)) ↔
          D * T (p - 1) * T m = (b : ZMod p) * 1 * T (m + 1) := by
        constructor <;> intro h <;> linear_combination -h
      rw [heq]
      simpa [one_mul] using hrefl 1 (by simp) m hm
    rw [h1, h2, two_mul]
  have hN2 : (((Finset.Icc (p - 2) (p - 1)).product (Finset.range (p - 1))).filter (fun nm =>
      let r := nm.1
      let m := nm.2
      let C' := min 2 (p - r - 1)
      centralTrinomial a b m *
        (∑ i ∈ Finset.range (C' + 1), c i * centralTrinomial a b (r + i)) ≡
      -(centralTrinomial a b (p - 1) * centralTrinomial a b (m + 1) *
        (∑ i ∈ Finset.Icc (C' + 1) 2,
          c i * centralTrinomial a b (i - (p - r)))) [ZMOD p])).card = 2 * C := by
    rw [hsplit]
    have h1 : ((Finset.range (p - 1)).filter (fun m =>
        centralTrinomial a b m *
          (∑ i ∈ Finset.range (min 2 (p - (p - 2) - 1) + 1),
            c i * centralTrinomial a b (p - 2 + i)) ≡
        -(centralTrinomial a b (p - 1) * centralTrinomial a b (m + 1) *
          (∑ i ∈ Finset.Icc (min 2 (p - (p - 2) - 1) + 1) 2,
            c i * centralTrinomial a b (i - (p - (p - 2))))) [ZMOD p])).card = C := by
      dsimp [C]; congr 1
      refine Finset.filter_congr fun m _ => ?_
      rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
      push_cast [hS1, hS1']
      change T m * ((b : ZMod p) * T (p - 1)) = -(T (p - 1) * T (m + 1) * -1) ↔
        (b : ZMod p) * T m = T (m + 1)
      constructor <;> intro h
      · calc (b : ZMod p) * T m
            = T (p - 1) * (T m * ((b : ZMod p) * T (p - 1))) := by
                linear_combination -(b : ZMod p) * T m * hTsq
          _ = T (p - 1) * -(T (p - 1) * T (m + 1) * -1) := by rw [h]
          _ = T (m + 1) := by linear_combination T (m + 1) * hTsq
      · linear_combination T (p - 1) * h
    have h2 : ((Finset.range (p - 1)).filter (fun m =>
        centralTrinomial a b m *
          (∑ i ∈ Finset.range (min 2 (p - (p - 1) - 1) + 1),
            c i * centralTrinomial a b (p - 1 + i)) ≡
        -(centralTrinomial a b (p - 1) * centralTrinomial a b (m + 1) *
          (∑ i ∈ Finset.Icc (min 2 (p - (p - 1) - 1) + 1) 2,
            c i * centralTrinomial a b (i - (p - (p - 1))))) [ZMOD p])).card = C := by
      dsimp [C]
      refine hbij _ _ fun m hm => ?_
      rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
      push_cast [hS2, hS2']
      change T m * (-D * T (p - 1)) = -(T (p - 1) * T (m + 1) * (b : ZMod p)) ↔
        (b : ZMod p) * T (p - 2 - m) = T (p - 2 - m + 1)
      have heq : T m * (-D * T (p - 1)) = -(T (p - 1) * T (m + 1) * (b : ZMod p)) ↔
          D * T (p - 1) * T m = (b : ZMod p) * T (p - 1) * T (m + 1) := by
        constructor <;> intro h <;> linear_combination -h
      rw [heq]
      have hr := hrefl (T (p - 1)) hTsq m hm
      simpa [← sq, hTsq, one_mul] using hr
    rw [h1, h2, two_mul]
  dsimp only at hmain ⊢
  rw [hN0, hN1, hN2] at hmain
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmain

/-! ### Helper lemmas for `riordan_zero_density` -/

/-- The `k`-th Catalan number is the constant term of `(x⁻¹ + 2 + x)^k * (1 - x)`. -/
private theorem catalan_eq_coeff_trinomial (k : ℕ) :
    (catalan k : ℤ) = (trinomialLaurent 1 2 ^ k * (1 - T 1)).coeff 0 := by
  have hbase : trinomialLaurent 1 2 = T (-1) * (1 + T 1) ^ 2 := by
    have hmul : (T (-1) : LaurentPolynomial ℤ) * T 1 = 1 := by
      rw [← T_add]; norm_num
    have hmul2 : (T (-1) : LaurentPolynomial ℤ) * (T 1 * T 1) = T 1 := by
      rw [← mul_assoc, hmul, one_mul]
    simp only [trinomialLaurent, map_one, one_mul, map_ofNat]
    linear_combination -2 * hmul - hmul2
  have hpow : trinomialLaurent 1 2 ^ k = T (-(k : ℤ)) * (1 + T 1) ^ (2 * k) := by
    rw [hbase, mul_pow, ← pow_mul, T_pow]
    ring_nf
  have hbin (m : ℕ) (j : ℤ) : ((1 + T 1 : LaurentPolynomial ℤ) ^ m).coeff j =
      if 0 ≤ j then (m.choose j.toNat : ℤ) else 0 := by
    rw [add_comm, add_pow, coeff_finset_sum]
    have hterm (i : ℕ) :
        ((T 1 : LaurentPolynomial ℤ) ^ i * 1 ^ (m - i) *
          (m.choose i : LaurentPolynomial ℤ)).coeff j =
        if (i : ℤ) = j then (m.choose i : ℤ) else 0 := by
      rw [one_pow, mul_one, T_pow, mul_one, mul_comm, ← map_natCast C, ← single_eq_C_mul_T]
      change (Finsupp.single (i : ℤ) (m.choose i : ℤ)) j = _
      exact Finsupp.single_apply
    simp only [hterm]
    split_ifs with hj
    · by_cases hlt : j.toNat < m + 1
      · rw [Finset.sum_eq_single j.toNat]
        · simp [Int.toNat_of_nonneg hj]
        · intro i _ hi
          have : (i : ℤ) ≠ j := by omega
          simp [this]
        · intro hmem; exact absurd (Finset.mem_range.mpr hlt) hmem
      · rw [Finset.sum_eq_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have : (i : ℤ) ≠ j := by omega
        simp [this]
    · rw [Finset.sum_eq_zero]
      intro i _
      have : (i : ℤ) ≠ j := by omega
      simp [this]
  have hcoeff (j : ℤ) : (trinomialLaurent 1 2 ^ k).coeff j =
      if 0 ≤ j + k then ((2 * k).choose (j + k).toNat : ℤ) else 0 := by
    rw [hpow, mul_comm]
    change ((1 + T 1 : LaurentPolynomial ℤ) ^ (2 * k) *
      AddMonoidAlgebra.single (-(k : ℤ)) 1).coeff j = _
    rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, neg_neg]
    exact hbin (2 * k) (j + k)
  rw [mul_sub, mul_one, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  change (catalan k : ℤ) = (trinomialLaurent 1 2 ^ k).coeff 0 -
      (trinomialLaurent 1 2 ^ k * AddMonoidAlgebra.single (1 : ℤ) 1).coeff 0
  rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, zero_add, hcoeff 0, hcoeff (-1)]
  cases k with
  | zero => simp
  | succ m =>
    have h1 : 0 ≤ (0 : ℤ) + ((m + 1 : ℕ) : ℤ) := by positivity
    have h2 : 0 ≤ (-1 : ℤ) + ((m + 1 : ℕ) : ℤ) := by omega
    simp only [h1, h2, ↓reduceIte]
    have ht1 : ((0 : ℤ) + ((m + 1 : ℕ) : ℤ)).toNat = m + 1 := by omega
    have ht2 : ((-1 : ℤ) + ((m + 1 : ℕ) : ℤ)).toNat = m := by omega
    rw [ht1, ht2]
    have hcat : (m + 2) * catalan (m + 1) = (2 * (m + 1)).choose (m + 1) := by
      rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom (m + 1)),
        Nat.centralBinom_eq_two_mul_choose]
    have hch : (m + 2) * (2 * (m + 1)).choose m = (m + 1) * (2 * (m + 1)).choose (m + 1) := by
      have h := Nat.choose_succ_right_eq (2 * (m + 1)) m
      have he : 2 * (m + 1) - m = m + 2 := by omega
      rw [he, mul_comm] at h
      linarith
    have hcatZ : ((m + 2 : ℕ) : ℤ) * (catalan (m + 1) : ℤ) =
        ((2 * (m + 1)).choose (m + 1) : ℤ) := by exact_mod_cast hcat
    have hchZ : ((m + 2 : ℕ) : ℤ) * ((2 * (m + 1)).choose m : ℤ) =
        ((m + 1 : ℕ) : ℤ) * ((2 * (m + 1)).choose (m + 1) : ℤ) := by exact_mod_cast hch
    have hm2 : ((m + 2 : ℕ) : ℤ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hm2
    push_cast at hcatZ hchZ ⊢
    linarith

/-- Twice the `n`-th Riordan number equals `3 * T_n - T_{n+1}`. -/
private theorem two_mul_riordanNumber (n : ℕ) :
    2 * riordanNumber n = 3 * centralTrinomial 1 1 n - centralTrinomial 1 1 (n + 1) := by
  have hriordan : riordanNumber n = (trinomialLaurent 1 1 ^ n * (1 - T 1)).coeff 0 := by
    rw [riordanNumber_eq_sum]
    have hstep : trinomialLaurent 1 1 = trinomialLaurent 1 2 + C (-1 : ℤ) := by
      simp only [trinomialLaurent, map_one, one_mul, map_ofNat, map_neg]
      ring
    rw [hstep, add_pow, Finset.sum_mul, coeff_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hring :
        trinomialLaurent 1 2 ^ k * C (-1 : ℤ) ^ (n - k) *
            (n.choose k : LaurentPolynomial ℤ) * (1 - T 1) =
          trinomialLaurent 1 2 ^ k * (1 - T 1) *
            AddMonoidAlgebra.single (0 : ℤ) ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) := by
      rw [single_eq_C, map_mul, map_pow, map_natCast]
      ring
    rw [catalan_eq_coeff_trinomial k, hring, AddMonoidAlgebra.coeff_mul_single_apply,
      neg_zero, add_zero]
    ring
  have hsym : (trinomialLaurent 1 1 ^ n).coeff 1 = (trinomialLaurent 1 1 ^ n).coeff (-1) := by
    have hinv : invert (trinomialLaurent 1 1) = trinomialLaurent 1 1 := by
      simp [trinomialLaurent, add_comm, add_left_comm]
    simpa only [map_pow, hinv] using invert_apply (trinomialLaurent 1 1 ^ n) 1
  have hsucc : centralTrinomial 1 1 (n + 1) =
      (trinomialLaurent 1 1 ^ n).coeff 1 + (trinomialLaurent 1 1 ^ n).coeff 0 +
        (trinomialLaurent 1 1 ^ n).coeff (-1) := by
    rw [centralTrinomial, pow_succ]
    nth_rw 2 [trinomialLaurent]
    rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C]
    simp only [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_mul_single_apply]
    norm_num
  rw [hriordan, mul_sub, mul_one, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  change 2 * ((trinomialLaurent 1 1 ^ n).coeff 0 -
      (trinomialLaurent 1 1 ^ n * AddMonoidAlgebra.single (1 : ℤ) 1).coeff 0) = _
  rw [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, zero_add, centralTrinomial, hsucc, hsym]
  ring

/-- **Zero density of Riordan numbers modulo a prime.** Let $p$ be a prime, and write $r_n$ for the
Riordan numbers and $T_m = T^{(1,1)}_m$ for the central trinomial coefficients. If
$T_m \equiv 0 \pmod p$ for some $m < p$, then the set of $n \in \mathbb{N}$ with
$r_n \equiv 0 \pmod p$ has natural density $1$. If instead $T_m \not\equiv 0 \pmod p$ for every
$m < p$ and $p > 2$, let $B$ be the number of $m < p - 1$ with
$3 T_m \equiv T_{p-1} T_{m+1} \pmod p$ and let $C$ be the number of $m < p - 1$ with
$3 T_m \equiv T_{m+1} \pmod p$; then this set has natural density
$$D_0 = \frac{B + pC}{(p-1)(p+1)},$$
and $D_0 \ge \frac{1}{p-1}$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Proposition 7. -/
public theorem riordan_zero_density
    (p : ℕ) (hp : p.Prime) :
    ((∃ r < p, centralTrinomial 1 1 r ≡ 0 [ZMOD p]) →
      ({n | riordanNumber n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity 1) ∧
    ((∀ r < p, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p])) → 2 < p →
      let D₀ :=
        ((((Finset.range (p - 1)).filter (fun m =>
            3 * centralTrinomial 1 1 m ≡
              centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1)
              [ZMOD p])).card : ℝ) +
          p * (((Finset.range (p - 1)).filter (fun m =>
            3 * centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1)
              [ZMOD p])).card : ℝ)) /
          (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))
      ({n | riordanNumber n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity D₀ ∧
        1 / ((p - 1 : ℕ) : ℝ) ≤ D₀) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have h0 : centralTrinomial 1 1 0 = 1 := centralTrinomial_zero_eq_one 1 1
  have h1 : centralTrinomial 1 1 1 = 1 := centralTrinomial_one_eq_b 1 1
  have h2 : centralTrinomial 1 1 2 = 3 := by
    simpa using congrArg (fun l : List ℤ => l[2]!) centralTrinomial_one_one_values
  let c : ℕ → ℤ := fun i => if i = 0 then 3 else -1
  have hseq (n : ℕ) :
      ∑ i ∈ Finset.range 2, c i * centralTrinomial 1 1 (n + i) = 2 * riordanNumber n := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [c, zero_add, add_zero, ↓reduceIte, one_ne_zero]
    rw [two_mul_riordanNumber]
    ring
  constructor
  · rintro ⟨r, hr, hr0⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl <;> simp only [h0, h1] at hr0 <;> exact absurd hr0 (by decide)
    have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
    have hiff (n : ℕ) :
        (∑ i ∈ Finset.range 2, c i * centralTrinomial 1 1 (n + i)) ≡ 0 [ZMOD p] ↔
          riordanNumber n ≡ 0 [ZMOD p] := by
      rw [hseq, ← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero,
        Int.cast_mul, Int.cast_ofNat, mul_eq_zero]
      simp [h2ne]
    have hdens := symmetricConstantTerm_zero_density_one 1 1 one_ne_zero c 1 p hp
      (by have := hp.two_le; omega) ⟨r, hr0⟩
    dsimp only at hdens
    have hset :
        ({r | (∑ i ∈ Finset.range 2, c i * centralTrinomial 1 1 (r + i)) ≡ 0 [ZMOD p]} :
        Set ℕ) = {n | riordanNumber n ≡ 0 [ZMOD p]} := by ext n; exact hiff n
    rwa [hset] at hdens
  · intro hnonzero hp2 D₀
    have h2ne : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
    have hiff (n : ℕ) :
        (∑ i ∈ Finset.range 2, c i * centralTrinomial 1 1 (n + i)) ≡ 0 [ZMOD p] ↔
          riordanNumber n ≡ 0 [ZMOD p] := by
      rw [hseq, ← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff, Int.cast_zero,
        Int.cast_mul, Int.cast_ofNat, mul_eq_zero]
      simp [h2ne]
    have hall : ∀ r : ℕ, ¬(centralTrinomial 1 1 r ≡ 0 [ZMOD p]) :=
      fun r => centralTrinomial_mod_prime_ne_zero 1 1 p r hp hnonzero
    have hdisc := disc_ne_zero_of_centralTrinomial_ne_zero 1 1 p hp hp2 hnonzero
    let T (r : ℕ) : ZMod p := centralTrinomial 1 1 r
    have hTsq : T (p - 1) ^ 2 = 1 := by
      have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
        (centralTrinomial_prime_minus_one_sq 1 1 p hp hdisc)
      simpa [T] using h
    have hmain := symmetricConstantTerm_zero_density_formula 1 1 one_ne_zero c 1 p hp
      (by omega) hall
    dsimp only at hmain
    have hset :
        ({r | (∑ i ∈ Finset.range 2, c i * centralTrinomial 1 1 (r + i)) ≡ 0 [ZMOD p]} :
        Set ℕ) = {n | riordanNumber n ≡ 0 [ZMOD p]} := by ext n; exact hiff n
    rw [hset] at hmain
    let B := ((Finset.range (p - 1)).filter (fun m =>
      3 * centralTrinomial 1 1 m ≡
        centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1) [ZMOD p])).card
    let C := ((Finset.range (p - 1)).filter (fun m =>
      3 * centralTrinomial 1 1 m ≡ centralTrinomial 1 1 (m + 1) [ZMOD p])).card
    have hN0 : ((Finset.range (p - 1)).filter (fun r =>
        (∑ i ∈ Finset.range 2, c i * centralTrinomial 1 1 (r + i)) ≡
          0 [ZMOD p])).card = C := by
      dsimp [C]; congr 1
      refine Finset.filter_congr fun m _ => ?_
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [c, zero_add, add_zero, ↓reduceIte, one_ne_zero, ← ZMod.intCast_eq_intCast_iff]
      push_cast
      constructor <;> intro h <;> linear_combination h
    have hS : ((∑ i ∈ Finset.range (min 1 (p - (p - 1) - 1) + 1),
        c i * centralTrinomial 1 1 (p - 1 + i) : ℤ) : ZMod p) = 3 * T (p - 1) := by
      have hmin : min 1 (p - (p - 1) - 1) = 0 := by omega
      rw [hmin, Finset.sum_range_one]
      simp [c, T]
    have hS' : ((∑ i ∈ Finset.Icc (min 1 (p - (p - 1) - 1) + 1) 1,
        c i * centralTrinomial 1 1 (i - (p - (p - 1))) : ℤ) : ZMod p) = -1 := by
      have hmin : min 1 (p - (p - 1) - 1) = 0 := by omega
      rw [hmin, Finset.Icc_self, Finset.sum_singleton]
      simp [c, show 1 - (p - (p - 1)) = 0 by omega, h0]
    have hsing (P : ℕ × ℕ → Prop) [DecidablePred P] :
        (((Finset.Icc (p - 1) (p - 1)).product (Finset.range (p - 1))).filter P).card =
          ((Finset.range (p - 1)).filter (fun m => P (p - 1, m))).card := by
      rw [Finset.Icc_self, Finset.product_eq_sprod]
      refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hx ⊢
        exact ⟨hx.1.2, by rw [← hx.1.1, Prod.mk.eta]; exact hx.2⟩
      · intro x hx y hy h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hx hy
        exact Prod.ext (hx.1.1.trans hy.1.1.symm) h
      · intro m hm
        simp only [Finset.mem_filter] at hm
        exact ⟨(p - 1, m),
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, hm.1⟩, hm.2⟩,
          rfl⟩
    have hN1 : (((Finset.Icc (p - 1) (p - 1)).product (Finset.range (p - 1))).filter (fun nm =>
        let r := nm.1
        let m := nm.2
        let C' := min 1 (p - r - 1)
        centralTrinomial 1 1 m *
          (∑ i ∈ Finset.range (C' + 1), c i * centralTrinomial 1 1 (r + i)) ≡
        -(centralTrinomial 1 1 (m + 1) *
          (∑ i ∈ Finset.Icc (C' + 1) 1,
            c i * centralTrinomial 1 1 (i - (p - r)))) [ZMOD p])).card = B := by
      rw [hsing]; dsimp [B]; congr 1
      refine Finset.filter_congr fun m _ => ?_
      rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
      push_cast [hS, hS']
      change T m * (3 * T (p - 1)) = -(T (m + 1) * -1) ↔
        3 * T m = T (p - 1) * T (m + 1)
      constructor <;> intro h
      · calc 3 * T m
            = T (p - 1) * (T m * (3 * T (p - 1))) := by linear_combination -3 * T m * hTsq
          _ = T (p - 1) * -(T (m + 1) * -1) := by rw [h]
          _ = T (p - 1) * T (m + 1) := by ring
      · calc T m * (3 * T (p - 1))
            = T (p - 1) * (3 * T m) := by ring
          _ = T (p - 1) * (T (p - 1) * T (m + 1)) := by rw [h]
          _ = -(T (m + 1) * -1) := by linear_combination T (m + 1) * hTsq
    have hN2 : (((Finset.Icc (p - 1) (p - 1)).product (Finset.range (p - 1))).filter (fun nm =>
        let r := nm.1
        let m := nm.2
        let C' := min 1 (p - r - 1)
        centralTrinomial 1 1 m *
          (∑ i ∈ Finset.range (C' + 1), c i * centralTrinomial 1 1 (r + i)) ≡
        -(centralTrinomial 1 1 (p - 1) * centralTrinomial 1 1 (m + 1) *
          (∑ i ∈ Finset.Icc (C' + 1) 1,
            c i * centralTrinomial 1 1 (i - (p - r)))) [ZMOD p])).card = C := by
      rw [hsing]; dsimp [C]; congr 1
      refine Finset.filter_congr fun m _ => ?_
      rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
      push_cast [hS, hS']
      change T m * (3 * T (p - 1)) = -(T (p - 1) * T (m + 1) * -1) ↔ 3 * T m = T (m + 1)
      constructor <;> intro h
      · calc 3 * T m
            = T (p - 1) * (T m * (3 * T (p - 1))) := by linear_combination -3 * T m * hTsq
          _ = T (p - 1) * -(T (p - 1) * T (m + 1) * -1) := by rw [h]
          _ = T (m + 1) := by linear_combination T (m + 1) * hTsq
      · linear_combination T (p - 1) * h
    have hpR : (2 : ℝ) < p := by exact_mod_cast hp2
    have hm : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    have hDeq : (C : ℝ) / p + (B : ℝ) / (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) +
        (C : ℝ) / (((p - 1 : ℕ) : ℝ) * (p : ℝ) * (p + 1 : ℝ)) = D₀ := by
      change _ = ((B : ℝ) + p * C) / (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))
      rw [hm]
      field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) - 1 ≠ 0),
        (by linarith : (p : ℝ) + 1 ≠ 0)]
      ring
    rw [hN0, hN1, hN2, hDeq] at hmain
    refine ⟨hmain, ?_⟩
    -- Lower bound: both `B ≥ 1` and `C ≥ 1`, so `B + p * C ≥ p + 1`.
    have hC1 : 1 ≤ C := by
      dsimp [C]
      refine Finset.card_pos.mpr
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
      simp [h1, h2]
    have hB1 : 1 ≤ B := by
      dsimp [B]
      refine Finset.card_pos.mpr ?_
      rcases sq_eq_one_iff.mp hTsq with hpos | hneg
      · refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        change 3 * T 1 = T (p - 1) * T 2
        rw [hpos, one_mul]
        simp [T, h1, h2]
      · refine ⟨p - 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        change 3 * T (p - 2) = T (p - 1) * T (p - 2 + 1)
        have hstep : p - 2 + 1 = p - 1 := by omega
        rw [hstep]
        have hsym := trinomial_reflection_zmod 1 1 p hp hp2 1 (by omega)
        have hsub : p - 1 - 1 = p - 2 := by omega
        rw [hsub] at hsym
        norm_num at hsym
        change -(T (p - 2) * 3) = T (p - 1) * T 1 at hsym
        have hT1 : T 1 = 1 := by simp [T, h1]
        rw [hT1, mul_one, hneg] at hsym
        rw [hneg]
        linear_combination -hsym
    have hpm1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
    have hCR : (1 : ℝ) ≤ C := by exact_mod_cast hC1
    have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    change 1 / ((p - 1 : ℕ) : ℝ) ≤
      ((B : ℝ) + p * C) / (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ))
    rw [div_le_div_iff₀ hpm1 (by positivity)]
    nlinarith [mul_nonneg hpm1.le (sub_nonneg.mpr hBR),
      mul_nonneg (mul_nonneg hpm1.le (by positivity : (0 : ℝ) ≤ p)) (sub_nonneg.mpr hCR)]

/-! ### Helper lemmas for `generalizedMotzkin_nonzero_density` -/

private theorem density_count_iff (P : ℕ → Prop) [DecidablePred P] (α : ℝ) :
    ({n | P n} : Set ℕ).HasDensity α ↔
      Tendsto (fun N : ℕ => (Nat.count P N : ℝ) / N) atTop (𝓝 α) := by
  rw [Set.hasDensity_nat_iff]
  have hcards (n : ℕ) : ({n | P n} ∩ Set.Iio n).ncard = Nat.count P n := by
    rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [and_comm]
  simp only [hcards]

private theorem partialDensity_mono {S T : Set ℕ} (h : S ⊆ T) (N : ℕ) :
    S.partialDensity Set.univ N ≤ T.partialDensity Set.univ N := by
  unfold Set.partialDensity
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_le_ncard
    (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left _ h))
    ((Set.finite_Iio N).subset Set.inter_subset_right)

private theorem hasDensity_of_squeeze {S : Set ℕ} {α : ℝ}
    (h : ∀ ε > 0, ∃ L U : Set ℕ, ∃ ℓ u : ℝ,
      L ⊆ S ∧ S ⊆ U ∧ L.HasDensity ℓ ∧ U.HasDensity u ∧
      α - ε ≤ ℓ ∧ u ≤ α + ε) :
    S.HasDensity α := by
  rw [Set.HasDensity, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨L, -, ℓ, -, hL, -, hLd, -, hℓ, -⟩ := h ((α - a) / 2) (by linarith)
    filter_upwards [(tendsto_order.mp hLd).1 a (by linarith)] with N hN
    exact hN.trans_le (partialDensity_mono hL N)
  · intro a ha
    obtain ⟨-, U, -, u, -, hU, -, hUd, -, hu⟩ := h ((a - α) / 2) (by linarith)
    filter_upwards [(tendsto_order.mp hUd).2 a (by linarith)] with N hN
    exact (partialDensity_mono hU N).trans_lt hN

private theorem hasDensity_le_of_subset {S T : Set ℕ} {α β : ℝ}
    (hsub : S ⊆ T) (hS : S.HasDensity α) (hT : T.HasDensity β) : α ≤ β :=
  le_of_tendsto_of_tendsto hS hT (Eventually.of_forall fun N => partialDensity_mono hsub N)

private theorem hasDensity_union_disjoint {S T : Set ℕ} {α β : ℝ}
    (hdisj : Disjoint S T) (hS : S.HasDensity α) (hT : T.HasDensity β) :
    (S ∪ T).HasDensity (α + β) := by
  classical
  have hS' := (density_count_iff (fun n => n ∈ S) α).mp hS
  have hT' := (density_count_iff (fun n => n ∈ T) β).mp hT
  refine (density_count_iff (fun n => n ∈ S ∪ T) (α + β)).mpr ?_
  refine (hS'.add hT').congr' (Eventually.of_forall fun N => ?_)
  have hcard : Nat.count (fun n => n ∈ S ∪ T) N =
      Nat.count (fun n => n ∈ S) N + Nat.count (fun n => n ∈ T) N := by
    simp only [Nat.count_eq_card_filter_range, Set.mem_union, Finset.filter_or]
    refine Finset.card_union_of_disjoint ?_
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Set.disjoint_left.mp hdisj (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  dsimp only
  rw [hcard, Nat.cast_add, add_div]

private theorem hasDensity_biUnion_finset {ι : Type*} (s : Finset ι) (f : ι → Set ℕ)
    (d : ι → ℝ) (hdisj : Set.PairwiseDisjoint (s : Set ι) f)
    (hd : ∀ i ∈ s, (f i).HasDensity (d i)) :
    (⋃ i ∈ s, f i).HasDensity (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    rw [Set.hasDensity_nat_iff]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hEq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by
      ext n; simp
    rw [hEq]
    refine hasDensity_union_disjoint ?_ (hd a (Finset.mem_insert_self a s))
      (ih (hdisj.subset (by simp)) fun i hi => hd i (Finset.mem_insert_of_mem hi))
    rw [Set.disjoint_iUnion_right]
    intro i
    rw [Set.disjoint_iUnion_right]
    intro hi
    exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
      (fun h => ha (h ▸ hi))

private theorem hasDensity_mul_add {L r : ℕ} (hL : 0 < L) (hr : r < L)
    (P : ℕ → Prop) {d : ℝ} (hP : ({u | P u} : Set ℕ).HasDensity d) :
    ({n | n % L = r ∧ P (n / L)} : Set ℕ).HasDensity (d / L) := by
  classical
  have hP' := (density_count_iff P d).mp hP
  refine (density_count_iff (fun n => n % L = r ∧ P (n / L)) (d / L)).mpr ?_
  have hcount_lo (N : ℕ) : Nat.count P (N / L) ≤
      Nat.count (fun n => n % L = r ∧ P (n / L)) N := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    refine Finset.card_le_card_of_injOn (fun u => u * L + r) ?_ ?_
    · intro u hu
      have hu' := Finset.mem_filter.mp hu
      have hult := Finset.mem_range.mp hu'.1
      have hmul : u * L + r < N := by
        have h1 : (u + 1) * L ≤ N / L * L := Nat.mul_le_mul_right L hult
        have h2 : N / L * L ≤ N := Nat.div_mul_le_self N L
        rw [add_mul, one_mul] at h1
        omega
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmul, ?_, ?_⟩)
      · dsimp only
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      · dsimp only
        rw [add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hr, zero_add]
        exact hu'.2
    · intro u₁ _ u₂ _ h
      have := congrArg (· / L) h
      dsimp only at this
      simp only [add_comm _ r, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hr, zero_add] at this
      exact this
  have hcount_hi (N : ℕ) : Nat.count (fun n => n % L = r ∧ P (n / L)) N ≤
      Nat.count P (N / L + 1) := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    refine Finset.card_le_card_of_injOn (fun n => n / L) ?_ ?_
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hdiv : n / L ≤ N / L := Nat.div_le_div_right (Finset.mem_range.mp hn'.1).le
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hn'.2.2⟩)
      dsimp only; omega
    · intro n₁ hn₁ n₂ hn₂ h
      dsimp only at h
      have h1 := (Finset.mem_filter.mp hn₁).2.1
      have h2 := (Finset.mem_filter.mp hn₂).2.1
      have e1 := Nat.div_add_mod' n₁ L
      have e2 := Nat.div_add_mod' n₂ L
      rw [h, h1, ← h2] at e1
      exact e1.symm.trans e2
  have hq : Tendsto (fun N : ℕ => N / L) atTop atTop := by
    rw [tendsto_atTop]
    intro k
    filter_upwards [eventually_ge_atTop (k * L)] with N hN
    exact (Nat.le_div_iff_mul_le hL).mpr hN
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hdiv_tendsto :
      Tendsto (fun N : ℕ => ((N / L : ℕ) : ℝ) / N) atTop (𝓝 (1 / (L : ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun N : ℕ => 1 / (L : ℝ) - 1 / (N : ℝ))
      (h := fun _ : ℕ => 1 / (L : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hdiv : (N : ℝ) = (N / L : ℕ) * L + (N % L : ℕ) := by
        exact_mod_cast (Nat.div_add_mod' N L).symm
      have hmod : ((N % L : ℕ) : ℝ) < L := by exact_mod_cast Nat.mod_lt N hL
      rw [sub_le_iff_le_add, div_le_iff₀ hLr]
      field_simp [hNr.ne', hLr.ne']
      nlinarith
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      have hle : ((N / L : ℕ) : ℝ) * L ≤ N := by exact_mod_cast Nat.div_mul_le_self N L
      rw [div_le_div_iff₀ hNr hLr]
      linarith
  have hlo : Tendsto (fun N : ℕ => (Nat.count P (N / L) : ℝ) / N) atTop (𝓝 (d / L)) := by
    have hmul := (hP'.comp hq).mul hdiv_tendsto
    rw [mul_one_div] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop L] with N hN
    have hqpos : (0 : ℝ) < (N / L : ℕ) := by exact_mod_cast Nat.div_pos hN hL
    dsimp [Function.comp_def]
    field_simp [hqpos.ne']
  have hhi : Tendsto (fun N : ℕ => (Nat.count P (N / L + 1) : ℝ) / N) atTop (𝓝 (d / L)) := by
    have hq1 : Tendsto (fun N : ℕ => N / L + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hq
    have hrat :
        Tendsto (fun N : ℕ => (((N / L + 1 : ℕ) : ℝ)) / N) atTop (𝓝 (1 / (L : ℝ))) := by
      have hadd := hdiv_tendsto.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
      simp only [add_zero] at hadd
      refine hadd.congr' (Eventually.of_forall fun N => ?_)
      push_cast; rw [add_div]
    have hmul := (hP'.comp hq1).mul hrat
    rw [mul_one_div] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    have hqpos : (0 : ℝ) < (N / L + 1 : ℕ) := by positivity
    dsimp [Function.comp_def]
    field_simp [hqpos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · exact Eventually.of_forall fun N =>
      div_le_div_of_nonneg_right (by exact_mod_cast hcount_lo N) (Nat.cast_nonneg _)
  · exact Eventually.of_forall fun N =>
      div_le_div_of_nonneg_right (by exact_mod_cast hcount_hi N) (Nat.cast_nonneg _)

private theorem hasDensity_mod_eq {L r : ℕ} (hL : 0 < L) (hr : r < L) :
    ({n | n % L = r} : Set ℕ).HasDensity (1 / L) := by
  have h := hasDensity_mul_add hL hr (fun _ => True) Set.HasDensity.univ
  simpa using h

private theorem centralTrinomial_mul_pow_add_zmod (a b : ℤ) (p : ℕ) (hp : p.Prime)
    (K u v : ℕ) (hv : v < p ^ K) :
    (centralTrinomial a b (u * p ^ K + v) : ZMod p) =
      (centralTrinomial a b u : ZMod p) * (centralTrinomial a b v : ZMod p) := by
  induction K generalizing v with
  | zero =>
    obtain rfl : v = 0 := by simpa using hv
    simp [centralTrinomial_zero_eq_one]
  | succ K ih =>
    have hdiv : v / p < p ^ K := by
      rw [Nat.div_lt_iff_lt_mul hp.pos]
      simpa [pow_succ] using hv
    have hmod : v % p < p := Nat.mod_lt _ hp.pos
    have hv' : v / p * p + v % p = v := Nat.div_add_mod' v p
    have hstep (q d : ℕ) (hd : d < p) :
        (centralTrinomial a b (q * p + d) : ZMod p) =
          (centralTrinomial a b q : ZMod p) * (centralTrinomial a b d : ZMod p) := by
      simpa [← ZMod.intCast_eq_intCast_iff] using centralTrinomial_append_digit a b hp q d hd
    have heq : u * p ^ (K + 1) + v = (u * p ^ K + v / p) * p + v % p := by
      rw [pow_succ]; nth_rw 1 [← hv']; ring
    rw [heq, hstep _ _ hmod, ih _ hdiv, mul_assoc, ← hstep _ _ hmod, hv']

/-- Equidistribution of base-`p` digit products in `(ZMod p)ˣ` when the digits generate the
unit group and `F 0 = 1`. Proved via elementary Doblin contraction on the `m`-step kernel. -/
private theorem unit_digit_product_hasDensity
    (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (F : ℕ → (ZMod p)ˣ) (hF0 : F 0 = 1)
    (hFstep : ∀ q d, d < p → F (q * p + d) = F q * F d)
    (hgen : Subgroup.closure {u : (ZMod p)ˣ | ∃ r < p, u = F r} = ⊤)
    (v : (ZMod p)ˣ) :
    ({u | F u = v} : Set ℕ).HasDensity (1 / ((p - 1 : ℕ) : ℝ)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hFpow (K u w : ℕ) (hw : w < p ^ K) : F (u * p ^ K + w) = F u * F w := by
    induction K generalizing w with
    | zero =>
      obtain rfl : w = 0 := by simpa using hw
      simp [hF0]
    | succ K ih =>
      have hdiv : w / p < p ^ K := by
        rw [Nat.div_lt_iff_lt_mul hp.pos]; simpa [pow_succ] using hw
      have hmod : w % p < p := Nat.mod_lt _ hp.pos
      have hw' : w / p * p + w % p = w := Nat.div_add_mod' w p
      have heq : u * p ^ (K + 1) + w = (u * p ^ K + w / p) * p + w % p := by
        rw [pow_succ]; nth_rw 1 [← hw']; ring
      rw [heq, hFstep _ _ hmod, ih _ hdiv, mul_assoc, ← hFstep _ _ hmod, hw']
  let m : ℕ := Fintype.card (ZMod p)ˣ
  have hm_eq : m = p - 1 := by
    dsimp [m]
    rw [Fintype.card_units, ZMod.card]
  have hm_ge : 2 ≤ m := by omega
  let μ (k : ℕ) (x : (ZMod p)ˣ) : ℝ :=
    (Nat.count (fun u => F u = x) (p ^ k) : ℝ) / (p : ℝ) ^ k
  have hμ_nonneg (k : ℕ) (x : (ZMod p)ˣ) : 0 ≤ μ k x := by dsimp [μ]; positivity
  have hμ_sum (k : ℕ) : ∑ x : (ZMod p)ˣ, μ k x = 1 := by
    dsimp [μ]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hsum : ∑ x : (ZMod p)ˣ, Nat.count (fun u => F u = x) (p ^ k) = p ^ k := by
      simp only [Nat.count_eq_card_filter_range]
      rw [← Finset.card_eq_sum_card_fiberwise (f := F) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _), Finset.card_range]
    have hsumR :
        (∑ x : (ZMod p)ˣ, (Nat.count (fun u => F u = x) (p ^ k) : ℝ)) = (p : ℝ) ^ k := by
      exact_mod_cast hsum
    rw [hsumR, mul_inv_cancel₀ (by positivity)]
  -- Convolution law for `μ`.
  have hμ_conv (k j : ℕ) (x : (ZMod p)ˣ) :
      μ (k + j) x = ∑ w : (ZMod p)ˣ, μ j w * μ k (x * w⁻¹) := by
    dsimp [μ]
    have hcnt : Nat.count (fun u => F u = x) (p ^ (k + j)) =
        ∑ w : (ZMod p)ˣ,
          Nat.count (fun r => F r = w) (p ^ j) * Nat.count (fun q => F q = x * w⁻¹) (p ^ k) := by
      simp only [Nat.count_eq_card_filter_range]
      have hbi : ((Finset.range (p ^ (k + j))).filter (fun u => F u = x)).card =
          (((Finset.range (p ^ k)) ×ˢ (Finset.range (p ^ j))).filter
            (fun qr => F qr.1 * F qr.2 = x)).card := by
        refine Finset.card_bij (fun u _ => (u / p ^ j, u % p ^ j)) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hu ⊢
          have hdiv : u / p ^ j < p ^ k := by
            rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos j), ← pow_add]; exact hu.1
          have hmod : u % p ^ j < p ^ j := Nat.mod_lt u (pow_pos hp.pos j)
          refine ⟨⟨hdiv, hmod⟩, ?_⟩
          rw [← hFpow j _ _ hmod, Nat.div_add_mod' u (p ^ j), hu.2]
        · intro u₁ _ u₂ _ h
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          dsimp only at h1 h2
          have e1 := Nat.div_add_mod' u₁ (p ^ j)
          have e2 := Nat.div_add_mod' u₂ (p ^ j)
          rw [h1, h2] at e1
          exact e1.symm.trans e2
        · intro qr hqr
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hqr
          refine ⟨qr.1 * p ^ j + qr.2, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_range]
            have hlt : qr.1 * p ^ j + qr.2 < p ^ (k + j) := by
              have h1 : (qr.1 + 1) * p ^ j ≤ p ^ k * p ^ j :=
                Nat.mul_le_mul_right _ hqr.1.1
              rw [add_mul, one_mul, ← pow_add] at h1
              omega
            exact ⟨hlt, by rw [hFpow j _ _ hqr.1.2, hqr.2]⟩
          · refine Prod.ext ?_ ?_
            · rw [add_comm, Nat.add_mul_div_right _ _ (pow_pos hp.pos j),
                Nat.div_eq_of_lt hqr.1.2, zero_add]
            · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hqr.1.2]
      rw [hbi]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := ((Finset.range (p ^ k)) ×ˢ (Finset.range (p ^ j))).filter
          (fun qr => F qr.1 * F qr.2 = x))
        (t := (Finset.univ : Finset (ZMod p)ˣ)) (f := fun qr => F qr.2)
        (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mul_comm, ← Finset.card_product]
      congr 1
      ext qr
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hmul⟩, hw⟩
        refine ⟨⟨h1, ?_⟩, ⟨h2, hw⟩⟩
        rw [← hmul, hw, mul_inv_cancel_right]
      · rintro ⟨⟨h1, hq⟩, ⟨h2, hw⟩⟩
        exact ⟨⟨⟨h1, h2⟩, by rw [hq, hw, inv_mul_cancel_right]⟩, hw⟩
    have hcntR : (Nat.count (fun u => F u = x) (p ^ (k + j)) : ℝ) =
        ∑ w : (ZMod p)ˣ,
          (Nat.count (fun r => F r = w) (p ^ j) : ℝ) *
            (Nat.count (fun q => F q = x * w⁻¹) (p ^ k) : ℝ) := by
      exact_mod_cast hcnt
    rw [hcntR, pow_add, mul_comm ((p : ℝ) ^ k), div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  -- Reachability in `m` steps: every `w : (ZMod p)ˣ` is hit by some `u < p ^ m`.
  have hreach (w : (ZMod p)ˣ) : (1 : ℝ) / (p : ℝ) ^ m ≤ μ m w := by
    let S (k : ℕ) : Finset (ZMod p)ˣ := (Finset.range (p ^ k)).image F
    have hS0 : (1 : (ZMod p)ˣ) ∈ S 0 := by
      simp [S, hF0]
    have hSmono (k : ℕ) : S k ⊆ S (k + 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      refine Finset.mem_image.mpr ⟨u * p + 0, Finset.mem_range.mpr ?_, ?_⟩
      · rw [add_zero, pow_succ]; exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hu) hp.pos
      · rw [hFstep u 0 hp.pos, hF0, mul_one]
    have hSstep (k : ℕ) (x : (ZMod p)ˣ) (hx : x ∈ S k) (d : ℕ) (hd : d < p) :
        x * F d ∈ S (k + 1) := by
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      refine Finset.mem_image.mpr ⟨u * p + d, Finset.mem_range.mpr ?_, hFstep u d hd⟩
      have h1 : (u + 1) * p ≤ p ^ k * p := Nat.mul_le_mul_right p (Finset.mem_range.mp hu)
      rw [add_mul, one_mul, ← pow_succ] at h1
      omega
    have hSmono_le (a b : ℕ) (hab : a ≤ b) : S a ⊆ S b := by
      induction b, hab using Nat.le_induction with
      | base => exact Finset.Subset.refl _
      | succ n _ ih => exact ih.trans (hSmono n)
    have h1k (k : ℕ) : (1 : (ZMod p)ˣ) ∈ S k := hSmono_le 0 k (Nat.zero_le k) hS0
    have hstab (k : ℕ) (heq : S (k + 1) = S k) : S k = Finset.univ := by
      let H : Submonoid (ZMod p)ˣ :=
        { carrier := {y | ∀ x ∈ S k, x * y ∈ S k}
          mul_mem' := fun {a b} ha hb x hx => by rw [← mul_assoc]; exact hb _ (ha x hx)
          one_mem' := fun x hx => by simpa using hx }
      let G : Subgroup (ZMod p)ˣ :=
        { H with
          inv_mem' := fun {y} hy => by
            have hord : 0 < orderOf y := orderOf_pos y
            have hinv : y⁻¹ = y ^ (orderOf y - 1) := by
              apply inv_eq_of_mul_eq_one_right
              rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
            rw [hinv]
            exact H.pow_mem hy _ }
      have hGtop : G = ⊤ := by
        rw [eq_top_iff, ← hgen, Subgroup.closure_le]
        rintro y ⟨d, hd, rfl⟩ x hx
        rw [← heq]
        exact hSstep k x hx d hd
      ext y
      simp only [Finset.mem_univ, iff_true]
      have hy : y ∈ G := by rw [hGtop]; trivial
      simpa using hy 1 (h1k k)
    have hSm : S m = Finset.univ := by
      by_contra hne
      have hinc (k : ℕ) (hk : k ≤ m) : k + 1 ≤ (S k).card := by
        induction k with
        | zero =>
          exact Finset.card_pos.mpr ⟨1, hS0⟩
        | succ k ih =>
          have hsub : S k ⊆ S (k + 1) := hSmono k
          have hstrict : S k ≠ S (k + 1) := by
            intro heq
            have huniv := hstab k heq.symm
            have hsubm : S k ⊆ S m := hSmono_le k m (by omega)
            exact hne (Finset.eq_univ_of_forall fun x => hsubm (huniv ▸ Finset.mem_univ x))
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hstrict⟩)
          have := ih (by omega)
          omega
      have hle : (S m).card ≤ m := Finset.card_le_univ (S m)
      have := hinc m le_rfl
      omega
    have hw : w ∈ S m := hSm ▸ Finset.mem_univ w
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    have hpos : 1 ≤ Nat.count (fun n => F n = F u) (p ^ m) := by
      rw [Nat.count_eq_card_filter_range]
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
    dsimp [μ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hpos) (by positivity)
  -- Doblin contraction for `M k = max_x μ k x` and `m_ k = min_x μ k x`.
  have hneU : (Finset.univ : Finset (ZMod p)ˣ).Nonempty := ⟨1, Finset.mem_univ 1⟩
  let M (k : ℕ) : ℝ := (Finset.univ.image (μ k)).max' (hneU.image _)
  let m_ (k : ℕ) : ℝ := (Finset.univ.image (μ k)).min' (hneU.image _)
  have hle_M (k : ℕ) (x : (ZMod p)ˣ) : μ k x ≤ M k :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hm_le (k : ℕ) (x : (ZMod p)ˣ) : m_ k ≤ μ k x :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hM_exists (k : ℕ) : ∃ x : (ZMod p)ˣ, μ k x = M k := by
    rcases Finset.mem_image.mp (Finset.max'_mem _ (hneU.image (μ k))) with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  have hm_exists (k : ℕ) : ∃ x : (ZMod p)ˣ, μ k x = m_ k := by
    rcases Finset.mem_image.mp (Finset.min'_mem _ (hneU.image (μ k))) with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  have havg (k : ℕ) : m_ k ≤ 1 / (m : ℝ) ∧ 1 / (m : ℝ) ≤ M k := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    constructor
    · rw [le_div_iff₀ hmpos]
      calc m_ k * m = ∑ _x : (ZMod p)ˣ, m_ k := by simp [m, mul_comm]
        _ ≤ ∑ x : (ZMod p)ˣ, μ k x := Finset.sum_le_sum fun x _ => hm_le k x
        _ = 1 := hμ_sum k
    · rw [div_le_iff₀ hmpos]
      calc (1 : ℝ) = ∑ x : (ZMod p)ˣ, μ k x := (hμ_sum k).symm
        _ ≤ ∑ _x : (ZMod p)ˣ, M k := Finset.sum_le_sum fun x _ => hle_M k x
        _ = M k * m := by simp [m, mul_comm]
  let δ : ℝ := 1 / (p : ℝ) ^ m
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have h2δ_lt : 2 * δ < 1 := by
    dsimp [δ]
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hpm : (9 : ℝ) ≤ (p : ℝ) ^ m := by
      calc (9 : ℝ) = 3 ^ 2 := by norm_num
        _ ≤ (p : ℝ) ^ 2 := by gcongr
        _ ≤ (p : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm_ge
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  have hcontract (k : ℕ) : M (k + m) - m_ (k + m) ≤ (1 - 2 * δ) * (M k - m_ k) := by
    obtain ⟨xmin, hxmin⟩ := hm_exists k
    obtain ⟨xmax, hxmax⟩ := hM_exists k
    have hup (x : (ZMod p)ˣ) : μ (k + m) x ≤ (1 - δ) * M k + δ * m_ k := by
      rw [hμ_conv k m x]
      let w₀ : (ZMod p)ˣ := xmin⁻¹ * x
      have hw₀ : x * w₀⁻¹ = xmin := by simp [w₀]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀), hw₀, hxmin]
      have hrest : ∑ w ∈ Finset.univ.erase w₀, μ m w * μ k (x * w⁻¹) ≤
          (1 - μ m w₀) * M k := by
        calc ∑ w ∈ Finset.univ.erase w₀, μ m w * μ k (x * w⁻¹)
            ≤ ∑ w ∈ Finset.univ.erase w₀, μ m w * M k :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle_M k _) (hμ_nonneg m w)
          _ = (∑ w ∈ Finset.univ.erase w₀, μ m w) * M k := (Finset.sum_mul _ _ _).symm
          _ = (1 - μ m w₀) * M k := by
              have h := Finset.add_sum_erase Finset.univ (μ m) (Finset.mem_univ w₀)
              rw [hμ_sum m] at h
              congr 1; linarith
      have hδle : δ ≤ μ m w₀ := hreach w₀
      have hmM : m_ k ≤ M k := (hm_le k 1).trans (hle_M k 1)
      nlinarith
    have hlo (x : (ZMod p)ˣ) : (1 - δ) * m_ k + δ * M k ≤ μ (k + m) x := by
      rw [hμ_conv k m x]
      let w₀ : (ZMod p)ˣ := xmax⁻¹ * x
      have hw₀ : x * w₀⁻¹ = xmax := by simp [w₀]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀), hw₀, hxmax]
      have hrest : (1 - μ m w₀) * m_ k ≤
          ∑ w ∈ Finset.univ.erase w₀, μ m w * μ k (x * w⁻¹) := by
        calc (1 - μ m w₀) * m_ k
            = (∑ w ∈ Finset.univ.erase w₀, μ m w) * m_ k := by
              have h := Finset.add_sum_erase Finset.univ (μ m) (Finset.mem_univ w₀)
              rw [hμ_sum m] at h
              congr 1; linarith
          _ = ∑ w ∈ Finset.univ.erase w₀, μ m w * m_ k := Finset.sum_mul _ _ _
          _ ≤ ∑ w ∈ Finset.univ.erase w₀, μ m w * μ k (x * w⁻¹) :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hm_le k _) (hμ_nonneg m w)
      have hδle : δ ≤ μ m w₀ := hreach w₀
      have hmM : m_ k ≤ M k := (hm_le k 1).trans (hle_M k 1)
      nlinarith
    obtain ⟨x₁, hx₁⟩ := hM_exists (k + m)
    obtain ⟨x₂, hx₂⟩ := hm_exists (k + m)
    linarith [hup x₁, hlo x₂]
  have hosc (j : ℕ) : M (j * m) - m_ (j * m) ≤ (1 - 2 * δ) ^ j := by
    induction j with
    | zero =>
      simp only [zero_mul, pow_zero]
      have hM1 : M 0 ≤ 1 := by
        obtain ⟨x, hx⟩ := hM_exists 0
        rw [← hx]
        calc μ 0 x ≤ ∑ y : (ZMod p)ˣ, μ 0 y :=
              Finset.single_le_sum (fun y _ => hμ_nonneg 0 y) (Finset.mem_univ x)
          _ = 1 := hμ_sum 0
      have hm0 : 0 ≤ m_ 0 := by
        obtain ⟨x, hx⟩ := hm_exists 0; rw [← hx]; exact hμ_nonneg 0 x
      linarith
    | succ j ih =>
      rw [add_mul, one_mul, pow_succ']
      exact (hcontract (j * m)).trans (mul_le_mul_of_nonneg_left ih (by linarith))
  -- Block-decomposition convergence for `Nat.count (F · = v) N / N → 1 / (p - 1)`.
  refine (density_count_iff (fun u => F u = v) (1 / ((p - 1 : ℕ) : ℝ))).mpr ?_
  rw [← hm_eq, Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun j : ℕ => (1 - 2 * δ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨j, hj⟩ := ((tendsto_order.mp hpow).2 (ε / 2) (by linarith)).exists
  let k := j * m
  have hosc_k : M k - m_ k < ε / 2 := (hosc j).trans_lt hj
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpkR : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  obtain ⟨N₀, hN₀⟩ := ((tendsto_order.mp
    (tendsto_const_div_atTop_nhds_zero_nat ((p : ℝ) ^ k))).2 (ε / 2)
      (by linarith)).exists_forall_of_atTop
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  let q := N / p ^ k
  have hblock (i : ℕ) :
      m_ k * (p : ℝ) ^ k ≤ (Nat.count (fun w => F (i * p ^ k + w) = v) (p ^ k) : ℝ) ∧
        (Nat.count (fun w => F (i * p ^ k + w) = v) (p ^ k) : ℝ) ≤ M k * (p : ℝ) ^ k := by
    have hcnt : Nat.count (fun w => F (i * p ^ k + w) = v) (p ^ k) =
        Nat.count (fun w => F w = (F i)⁻¹ * v) (p ^ k) := by
      simp only [Nat.count_eq_card_filter_range]
      congr 1
      refine Finset.filter_congr fun w hw => ?_
      rw [hFpow k i w (Finset.mem_range.mp hw), ← eq_inv_mul_iff_mul_eq]
    rw [hcnt]
    have hμeq : (Nat.count (fun w => F w = (F i)⁻¹ * v) (p ^ k) : ℝ) =
        μ k ((F i)⁻¹ * v) * (p : ℝ) ^ k := by
      dsimp [μ]; field_simp [hpkR.ne']
    rw [hμeq]
    exact ⟨mul_le_mul_of_nonneg_right (hm_le k _) hpkR.le,
      mul_le_mul_of_nonneg_right (hle_M k _) hpkR.le⟩
  have hsum_blocks : Nat.count (fun u => F u = v) (q * p ^ k) =
      ∑ i ∈ Finset.range q, Nat.count (fun w => F (i * p ^ k + w) = v) (p ^ k) := by
    induction q with
    | zero => simp
    | succ q' ih => rw [Finset.sum_range_succ, ← ih, add_mul, one_mul, Nat.count_add]
  have hsum_lo : (q : ℝ) * (m_ k * (p : ℝ) ^ k) ≤
      (Nat.count (fun u => F u = v) (q * p ^ k) : ℝ) := by
    rw [hsum_blocks, Nat.cast_sum]
    calc (q : ℝ) * (m_ k * (p : ℝ) ^ k)
        = ∑ _i ∈ Finset.range q, m_ k * (p : ℝ) ^ k := by simp
      _ ≤ ∑ i ∈ Finset.range q, (Nat.count (fun w => F (i * p ^ k + w) = v) (p ^ k) : ℝ) :=
          Finset.sum_le_sum fun i _ => (hblock i).1
  have hsum_hi : (Nat.count (fun u => F u = v) (q * p ^ k) : ℝ) ≤
      (q : ℝ) * (M k * (p : ℝ) ^ k) := by
    rw [hsum_blocks, Nat.cast_sum]
    calc ∑ i ∈ Finset.range q, (Nat.count (fun w => F (i * p ^ k + w) = v) (p ^ k) : ℝ)
        ≤ ∑ _i ∈ Finset.range q, M k * (p : ℝ) ^ k :=
          Finset.sum_le_sum fun i _ => (hblock i).2
      _ = (q : ℝ) * (M k * (p : ℝ) ^ k) := by simp
  have hloN : (Nat.count (fun u => F u = v) (q * p ^ k) : ℝ) ≤
      (Nat.count (fun u => F u = v) N : ℝ) := by
    exact_mod_cast Nat.count_monotone _ (Nat.div_mul_le_self N (p ^ k))
  have hhiN : (Nat.count (fun u => F u = v) N : ℝ) ≤
      (Nat.count (fun u => F u = v) (q * p ^ k) : ℝ) + (p : ℝ) ^ k := by
    have hadd := Nat.count_add (fun u => F u = v) (q * p ^ k) (N % p ^ k)
    rw [Nat.div_add_mod' N (p ^ k)] at hadd
    have hrem : Nat.count (fun w => F (q * p ^ k + w) = v) (N % p ^ k) ≤ p ^ k :=
      (Nat.count_le _).trans (Nat.mod_lt N hpk_pos).le
    have : Nat.count (fun u => F u = v) N ≤
        Nat.count (fun u => F u = v) (q * p ^ k) + p ^ k := by omega
    exact_mod_cast this
  have hqpk_le : (q : ℝ) * (p : ℝ) ^ k ≤ N := by exact_mod_cast Nat.div_mul_le_self N (p ^ k)
  have hqpk_ge : (N : ℝ) - (p : ℝ) ^ k ≤ (q : ℝ) * (p : ℝ) ^ k := by
    have h1 : (N : ℝ) = (q : ℝ) * (p : ℝ) ^ k + (N % p ^ k : ℕ) := by
      exact_mod_cast (Nat.div_add_mod' N (p ^ k)).symm
    have h2 : ((N % p ^ k : ℕ) : ℝ) < (p : ℝ) ^ k := by exact_mod_cast Nat.mod_lt N hpk_pos
    linarith
  have hm0 : 0 ≤ m_ k := by
    obtain ⟨x, hx⟩ := hm_exists k; rw [← hx]; exact hμ_nonneg k x
  have hm1 : m_ k ≤ 1 := by
    have := (havg k).1
    have : (1 : ℝ) / m ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ m by omega)) (by positivity)
    linarith
  have hM0 : 0 ≤ M k := by linarith [(havg k).1, (havg k).2]
  have hsmall : (p : ℝ) ^ k / N < ε / 2 := hN₀ N (le_trans (le_max_left _ _) hN)
  have hsmall' : (p : ℝ) ^ k < (ε / 2) * N := (div_lt_iff₀ hNR).mp hsmall
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hNR]
    have havg1 := (havg k).2
    nlinarith [mul_le_mul_of_nonneg_left hqpk_ge hm0,
      mul_le_mul_of_nonneg_right hm1 hpkR.le]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hNR]
    have havg2 := (havg k).1
    nlinarith [mul_le_mul_of_nonneg_left hqpk_le hM0]

/-- Every `q₀ < p ^ K - 1` can be decomposed by peeling off its trailing `p - 1` digits. -/
private theorem nat_lt_pow_sub_one_decomp (p : ℕ) (hp : 1 < p) :
    ∀ K q₀, q₀ < p ^ K - 1 →
      ∃ v m k, m < p - 1 ∧ k < K ∧ v < p ^ (K - 1 - k) ∧
        q₀ = (v * p + m) * p ^ k + (p ^ k - 1) := by
  intro K
  induction K with
  | zero => intro q₀ hq; simp at hq
  | succ K ih =>
    intro q₀ hq
    have hp0 : 0 < p := by omega
    by_cases hmod : q₀ % p < p - 1
    · refine ⟨q₀ / p, q₀ % p, 0, hmod, Nat.succ_pos K, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel, Nat.sub_zero]
        rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]
        have : 1 ≤ p ^ (K + 1) := Nat.one_le_pow _ _ hp0
        omega
      · simp [Nat.div_add_mod']
    · have hmod_eq : q₀ % p = p - 1 := by
        have := Nat.mod_lt q₀ hp0; omega
      have hdiv : q₀ / p < p ^ K - 1 := by
        have h1 := Nat.div_add_mod' q₀ p
        have h2 : 1 ≤ p ^ K := Nat.one_le_pow _ _ hp0
        have h3 : 1 ≤ p ^ (K + 1) := Nat.one_le_pow _ _ hp0
        rw [pow_succ] at hq h3
        zify [h2, h3, hp.le] at hq hmod_eq ⊢
        have h1z : ((q₀ / p : ℕ) : ℤ) * p + ((q₀ % p : ℕ) : ℤ) = q₀ := by
          exact_mod_cast h1
        nlinarith
      obtain ⟨v, m, k, hm, hk, hv, hdecomp⟩ := ih (q₀ / p) hdiv
      refine ⟨v, m, k + 1, hm, by omega, ?_, ?_⟩
      · have hsub : K + 1 - 1 - (k + 1) = K - 1 - k := by omega
        rwa [hsub]
      · have h1 := Nat.div_add_mod' q₀ p
        have hpk : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp0
        have hpk1 : 1 ≤ p ^ k * p := by
          simpa [pow_succ] using Nat.one_le_pow (k + 1) p hp0
        have h1' : (q₀ / p) * p + (p - 1) = q₀ := by rwa [hmod_eq] at h1
        rw [← h1', hdecomp, pow_succ]
        zify [hpk, hpk1, hp.le]
        ring

/-- Uniform suffix scaling: for every `K ≥ 1` and every `r < p ^ (K + 1) - 2`, there is a constant
`c : ZMod p` such that `M (u * p ^ (K + 1) + r) = T u * c` for all `u : ℕ`. -/
private theorem generalizedMotzkin_suffix_scaling
    (a b : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (ha : ¬(a ≡ 0 [ZMOD p]))
    (hnonzero : ∀ r < p, ¬(centralTrinomial a b r ≡ 0 [ZMOD p]))
    (K r : ℕ) (hr : r < p ^ (K + 1) - 2) :
    ∃ c : ZMod p, ∀ u : ℕ,
      (generalizedMotzkin a b (u * p ^ (K + 1) + r) : ZMod p) =
        (centralTrinomial a b u : ZMod p) * c := by
  let : Fact p.Prime := ⟨hp⟩
  have hdisc := disc_ne_zero_of_centralTrinomial_ne_zero a b p hp hp2 hnonzero
  have h2a2 : ((2 * a ^ 2 : ℤ) : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
    have ha' : (a : ZMod p) ≠ 0 := by simpa [← ZMod.intCast_eq_intCast_iff] using ha
    push_cast
    exact mul_ne_zero h2 (pow_ne_zero 2 ha')
  have hDne : ((b ^ 2 - 4 * a ^ 2 : ℤ) : ZMod p) ≠ 0 := by
    simpa [← ZMod.intCast_eq_intCast_iff] using hdisc
  let q₀ := r / p
  let d := r % p
  have hd : d < p := Nat.mod_lt r hp.pos
  have hr_eq : q₀ * p + d = r := Nat.div_add_mod' r p
  have hq₀_lt : q₀ < p ^ K := by
    rw [Nat.div_lt_iff_lt_mul hp.pos, ← pow_succ]
    have : 2 ≤ p ^ (K + 1) := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (K + 1) := Nat.pow_le_pow_right hp.pos (Nat.succ_pos K)
    omega
  by_cases hd2 : d < p - 2
  · refine ⟨(centralTrinomial a b q₀ : ZMod p) *
        (generalizedMotzkin a b d : ZMod p), fun u => ?_⟩
    have hn : u * p ^ (K + 1) + r = (u * p ^ K + q₀) * p + d := by
      rw [pow_succ, ← hr_eq]; ring
    have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
      (generalizedMotzkin_digit_below_prime_minus_two a b p (u * p ^ K + q₀) d _ hp hp2 hdisc
        hd2 hn)
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul] at h
    have hmul := mul_left_cancel₀ h2a2 (by simpa [mul_assoc] using h)
    rw [hmul, centralTrinomial_mul_pow_add_zmod a b p hp K u q₀ hq₀_lt, mul_assoc]
  · have hq₀_sub : q₀ < p ^ K - 1 := by
      have h1 : 1 ≤ p ^ K := Nat.one_le_pow _ _ hp.pos
      have h2 : 2 ≤ p ^ (K + 1) := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (K + 1) := Nat.pow_le_pow_right hp.pos (Nat.succ_pos K)
      rw [pow_succ] at hr h2
      zify [h1, h2, hp2.le] at hr hd2 ⊢
      have hrz : (q₀ : ℤ) * p + d = r := by exact_mod_cast hr_eq
      nlinarith
    obtain ⟨v, m, k, hm, hk, hv, hdecomp⟩ :=
      nat_lt_pow_sub_one_decomp p hp.one_lt K q₀ hq₀_sub
    have hKsplit : p ^ K = p ^ (K - 1 - k) * p * p ^ k := by
      rw [← pow_succ, ← pow_add, show K - 1 - k + 1 + k = K by omega]
    have hq_form (u : ℕ) :
        u * p ^ K + q₀ = ((u * p ^ (K - 1 - k) + v) * p + m) * p ^ k + (p ^ k - 1) := by
      rw [hdecomp, hKsplit]; ring
    by_cases hdeq : d = p - 2
    · refine ⟨((2 * a ^ 2 : ℤ) : ZMod p)⁻¹ *
        ((centralTrinomial a b v : ZMod p) *
          ((b : ZMod p) * (centralTrinomial a b m : ZMod p) *
              (centralTrinomial a b (p - 1) : ZMod p) ^ (k + 1) -
            (centralTrinomial a b (m + 1) : ZMod p))), fun u => ?_⟩
      have hn : u * p ^ (K + 1) + r =
          (((u * p ^ (K - 1 - k) + v) * p + m) * p ^ k + (p ^ k - 1)) * p + (p - 2) := by
        rw [← hq_form u, pow_succ, ← hr_eq, hdeq]; ring
      have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
        (generalizedMotzkin_digit_prime_minus_two a b p (u * p ^ (K - 1 - k) + v) m k _ hp hp2
          hdisc hm hn)
      push_cast at h
      have h' : ((2 * a ^ 2 : ℤ) : ZMod p) *
          (generalizedMotzkin a b (u * p ^ (K + 1) + r) : ZMod p) =
          (centralTrinomial a b (u * p ^ (K - 1 - k) + v) : ZMod p) *
            ((b : ZMod p) * (centralTrinomial a b m : ZMod p) *
                (centralTrinomial a b (p - 1) : ZMod p) ^ (k + 1) -
              (centralTrinomial a b (m + 1) : ZMod p)) := by
        push_cast; exact h
      rw [centralTrinomial_mul_pow_add_zmod a b p hp (K - 1 - k) u v hv] at h'
      have hinv := congrArg (((2 * a ^ 2 : ℤ) : ZMod p)⁻¹ * ·) h'
      rw [inv_mul_cancel_left₀ h2a2] at hinv
      rw [hinv]; ring
    · have hd1 : d = p - 1 := by omega
      let ℓ := p - 2 - m
      let denom : ZMod p :=
        ((b ^ 2 - 4 * a ^ 2 : ℤ) : ZMod p) ^ ((p - 1) / 2) * ((2 * a ^ 2 : ℤ) : ZMod p)
      have hdenom : denom ≠ 0 := mul_ne_zero (pow_ne_zero _ hDne) h2a2
      refine ⟨denom⁻¹ * (((b ^ 2 - 4 * a ^ 2 : ℤ) : ZMod p) ^ (m + 1) *
        (centralTrinomial a b v : ZMod p) *
          ((b : ZMod p) * (centralTrinomial a b ℓ : ZMod p) -
            (centralTrinomial a b (p - 1) : ZMod p) ^ (k + 1) *
              (centralTrinomial a b (ℓ + 1) : ZMod p))), fun u => ?_⟩
      have hn : u * p ^ (K + 1) + r =
          (((u * p ^ (K - 1 - k) + v) * p + m) * p ^ k + (p ^ k - 1)) * p + (p - 1) := by
        rw [← hq_form u, pow_succ, ← hr_eq, hd1]; ring
      have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
        (generalizedMotzkin_digit_prime_minus_one a b p (u * p ^ (K - 1 - k) + v) m k _ hp hp2
          hdisc hm hn)
      push_cast at h
      have h' : denom * (generalizedMotzkin a b (u * p ^ (K + 1) + r) : ZMod p) =
          ((b ^ 2 - 4 * a ^ 2 : ℤ) : ZMod p) ^ (m + 1) *
            (centralTrinomial a b (u * p ^ (K - 1 - k) + v) : ZMod p) *
            ((b : ZMod p) * (centralTrinomial a b ℓ : ZMod p) -
              (centralTrinomial a b (p - 1) : ZMod p) ^ (k + 1) *
                (centralTrinomial a b (ℓ + 1) : ZMod p)) := by
        dsimp only [denom, ℓ]; push_cast; linear_combination h
      rw [centralTrinomial_mul_pow_add_zmod a b p hp (K - 1 - k) u v hv] at h'
      have hinv := congrArg (denom⁻¹ * ·) h'
      rw [inv_mul_cancel_left₀ hdenom] at hinv
      rw [hinv]; ring

/-- **Density of each nonzero residue among generalized Motzkin numbers modulo $p$.** For integers
$a$, $b$ let $T_r$ and $M_r$ be the constant terms of $(a x^{-1} + b + a x)^r$ and of
$(a x^{-1} + b + a x)^r (1 - x^2)$, the generalized central trinomial coefficients and generalized
Motzkin numbers. Let $p > 2$ be a prime with $a \not\equiv 0 \pmod p$ such that
$T_r \not\equiv 0 \pmod p$ for every $r < p$, and suppose that the residues of $T_0, \dots, T_{p-1}$
generate the unit group $(\mathbb{Z}/p\mathbb{Z})^\times$. Put
$$
D_0 = \frac{N_1}{p} + \frac{2 N_2}{(p - 1)(p + 1)} + \frac{2 N_3}{(p - 1) p (p + 1)},
$$
where $N_1$ is the number of $r < p - 2$ with $M_r \equiv 0 \pmod p$, $N_2$ is the number of
$m < p - 1$ with $b T_m \equiv T_{p-1} T_{m+1} \pmod p$, and $N_3$ is the number of $m < p - 1$
with $b T_m \equiv T_{m+1} \pmod p$. Then for every nonzero residue $z$ modulo $p$, the set of
natural numbers $n$ with $M_n \equiv z \pmod p$ has natural density $(1 - D_0)/(p - 1)$.

The hypothesis $a \not\equiv 0 \pmod p$ is implicit in the source, which cancels $2a^2$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*, INTEGERS 26
(2026), Article A22, Theorem 3. -/
public theorem generalizedMotzkin_nonzero_density
    (a b : ℤ) (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (ha : ¬(a ≡ 0 [ZMOD p]))
    (hnonzero : ∀ r < p, ¬(centralTrinomial a b r ≡ 0 [ZMOD p]))
    (hgenerate : Subgroup.closure
      {u : (ZMod p)ˣ | ∃ r < p,
        (u : ZMod p) = (centralTrinomial a b r : ZMod p)} = ⊤)
    (z : ZMod p) (hz : z ≠ 0) :
    let D₀ :=
      ((((Finset.range (p - 2)).filter
          (fun r => generalizedMotzkin a b r ≡ 0 [ZMOD p])).card : ℝ) /
          (p : ℝ) +
        2 * (((Finset.range (p - 1)).filter (fun m =>
          b * centralTrinomial a b m ≡
            centralTrinomial a b (p - 1) * centralTrinomial a b (m + 1)
            [ZMOD p])).card : ℝ) /
          (((p - 1 : ℕ) : ℝ) * (p + 1 : ℝ)) +
        2 * (((Finset.range (p - 1)).filter (fun m =>
          b * centralTrinomial a b m ≡ centralTrinomial a b (m + 1)
            [ZMOD p])).card : ℝ) /
          (((p - 1 : ℕ) : ℝ) * (p : ℝ) * (p + 1 : ℝ)))
    ({n | (generalizedMotzkin a b n : ZMod p) = z} : Set ℕ).HasDensity
      ((1 - D₀) / ((p - 1 : ℕ) : ℝ)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  intro D₀
  have hD₀ : ({n | generalizedMotzkin a b n ≡ 0 [ZMOD p]} : Set ℕ).HasDensity D₀ :=
    generalizedMotzkin_zero_density_formula a b p hp hp2 ha hnonzero
  have hTne (n : ℕ) : (centralTrinomial a b n : ZMod p) ≠ 0 := by
    simpa [← ZMod.intCast_eq_intCast_iff] using
      centralTrinomial_mod_prime_ne_zero a b p n hp hnonzero
  let F : ℕ → (ZMod p)ˣ := fun n => Units.mk0 (centralTrinomial a b n : ZMod p) (hTne n)
  have hF0 : F 0 = 1 := by
    apply Units.ext; simp [F, centralTrinomial_zero_eq_one]
  have hFstep (q d : ℕ) (hd : d < p) : F (q * p + d) = F q * F d := by
    apply Units.ext
    simpa [F, ← ZMod.intCast_eq_intCast_iff] using centralTrinomial_append_digit a b hp q d hd
  have hgen : Subgroup.closure {u : (ZMod p)ˣ | ∃ r < p, u = F r} = ⊤ := by
    rw [← hgenerate]
    congr 1
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, hru⟩; exact ⟨r, hr, Units.ext hru⟩
  have hequid (v : (ZMod p)ˣ) :
      ({u | F u = v} : Set ℕ).HasDensity (1 / ((p - 1 : ℕ) : ℝ)) :=
    unit_digit_product_hasDensity p hp hp2 F hF0 hFstep hgen v
  have hpm1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
  apply hasDensity_of_squeeze
  intro ε hε
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (4 / (ε * (p : ℝ)))
    (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
  let L := p ^ (K + 1)
  have hLpos : 0 < L := pow_pos hp.pos (K + 1)
  have hLge2 : 2 ≤ L := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (K + 1) := Nat.pow_le_pow_right hp.pos (Nat.succ_pos K)
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  have h2L : 4 / (L : ℝ) < ε := by
    dsimp [L]
    push_cast
    rw [pow_succ]
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity)).mp hK
    linarith
  -- Choose scaling constant `c r` for each `r < L - 2`.
  let c : ℕ → ZMod p := fun r =>
    if hr : r < L - 2 then
      (generalizedMotzkin_suffix_scaling a b p hp hp2 ha hnonzero K r hr).choose
    else 0
  have hc (r : ℕ) (hr : r < L - 2) (u : ℕ) :
      (generalizedMotzkin a b (u * L + r) : ZMod p) =
        (centralTrinomial a b u : ZMod p) * c r := by
    dsimp only [c]
    rw [dite_eq_left hr]
    exact (generalizedMotzkin_suffix_scaling a b p hp hp2 ha hnonzero K r hr).choose_spec u
  let G₀ := (Finset.range (L - 2)).filter (fun r => c r = 0)
  let G₁ := (Finset.range (L - 2)).filter (fun r => c r ≠ 0)
  let Bad : Finset ℕ := {L - 2, L - 1}
  have hBad_card : Bad.card = 2 := by
    rw [Finset.card_pair (by omega)]
  have hGcard : G₀.card + G₁.card = L - 2 := by
    dsimp [G₀, G₁]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  -- Build lower set `Lo` and upper set `Hi = Lo ∪ BadSet`.
  let Lo : Set ℕ := ⋃ r ∈ G₁, {n | n % L = r ∧ (generalizedMotzkin a b n : ZMod p) = z}
  let BadSet : Set ℕ := ⋃ r ∈ Bad, {n | n % L = r}
  have hLo_sub : Lo ⊆ {n | (generalizedMotzkin a b n : ZMod p) = z} := by
    intro n hn
    simp only [Lo, Set.mem_iUnion, Set.mem_ofPred_eq] at hn
    rcases hn with ⟨_, _, _, hz'⟩
    exact hz'
  have hsub_Hi : {n | (generalizedMotzkin a b n : ZMod p) = z} ⊆ Lo ∪ BadSet := by
    intro n hn
    change (generalizedMotzkin a b n : ZMod p) = z at hn
    by_cases hr : n % L < L - 2
    · left
      have hcr : c (n % L) ≠ 0 := by
        intro h0
        have heq := hc (n % L) hr (n / L)
        rw [Nat.div_add_mod' n L, h0, mul_zero] at heq
        exact hz (hn.symm.trans heq)
      simp only [Lo, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨n % L, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hcr⟩, rfl, hn⟩
    · right
      have hmod := Nat.mod_lt n hLpos
      simp only [BadSet, Bad, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨n % L, by omega, rfl⟩
  -- Density of `Lo`.
  have hLo_dens : Lo.HasDensity ((G₁.card : ℝ) / ((L : ℝ) * ((p - 1 : ℕ) : ℝ))) := by
    have hdisj : Set.PairwiseDisjoint (G₁ : Set ℕ)
        (fun r => {n | n % L = r ∧ (generalizedMotzkin a b n : ZMod p) = z}) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro n h1 h2
      exact hne (h1.1.symm.trans h2.1)
    have hterm (r : ℕ) (hr : r ∈ G₁) :
        ({n | n % L = r ∧ (generalizedMotzkin a b n : ZMod p) = z} : Set ℕ).HasDensity
          ((1 / ((p - 1 : ℕ) : ℝ)) / L) := by
      have hrlt : r < L - 2 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hcr : c r ≠ 0 := (Finset.mem_filter.mp hr).2
      let v : (ZMod p)ˣ := Units.mk0 (z * (c r)⁻¹) (mul_ne_zero hz (inv_ne_zero hcr))
      have heqset : ({n | n % L = r ∧ (generalizedMotzkin a b n : ZMod p) = z} : Set ℕ) =
          {n | n % L = r ∧ F (n / L) = v} := by
        ext n
        simp only [Set.mem_ofPred_eq, and_congr_right_iff]
        intro hmod
        have hM := hc r hrlt (n / L)
        have hdiv : n / L * L + r = n := by rw [← hmod]; exact Nat.div_add_mod' n L
        rw [hdiv] at hM
        rw [hM]
        constructor
        · intro h
          apply Units.ext
          change (centralTrinomial a b (n / L) : ZMod p) = z * (c r)⁻¹
          rw [← h, mul_inv_cancel_right₀ hcr]
        · intro h
          have hv' := congrArg Units.val h
          change (centralTrinomial a b (n / L) : ZMod p) = z * (c r)⁻¹ at hv'
          rw [hv', inv_mul_cancel_right₀ hcr]
      rw [heqset]
      exact hasDensity_mul_add hLpos (by omega) (fun u => F u = v) (hequid v)
    have hsum := hasDensity_biUnion_finset G₁ _ _ hdisj hterm
    have hval : (∑ _r ∈ G₁, (1 / ((p - 1 : ℕ) : ℝ)) / L) =
        (G₁.card : ℝ) / ((L : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rwa [hval] at hsum
  -- Density of `BadSet`.
  have hBad_dens : BadSet.HasDensity (2 / (L : ℝ)) := by
    have hdisj : Set.PairwiseDisjoint (Bad : Set ℕ) (fun r => {n | n % L = r}) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]; intro n h1 h2; exact hne (h1.symm.trans h2)
    have hterm (r : ℕ) (hr : r ∈ Bad) : ({n | n % L = r} : Set ℕ).HasDensity (1 / L) := by
      simp only [Bad, Finset.mem_insert, Finset.mem_singleton] at hr
      exact hasDensity_mod_eq hLpos (by omega)
    have hsum := hasDensity_biUnion_finset Bad _ _ hdisj hterm
    have hval : (∑ _r ∈ Bad, (1 : ℝ) / L) = 2 / L := by
      rw [Finset.sum_const, hBad_card, nsmul_eq_mul]; ring
    rwa [hval] at hsum
  -- Compare `G₀.card / L` with `D₀`.
  let ZeroGood : Set ℕ := ⋃ r ∈ G₀, {n | n % L = r}
  have hZG_dens : ZeroGood.HasDensity ((G₀.card : ℝ) / L) := by
    have hdisj : Set.PairwiseDisjoint (G₀ : Set ℕ) (fun r => {n | n % L = r}) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]; intro n h1 h2; exact hne (h1.symm.trans h2)
    have hterm (r : ℕ) (hr : r ∈ G₀) : ({n | n % L = r} : Set ℕ).HasDensity (1 / L) := by
      have hrlt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      exact hasDensity_mod_eq hLpos (by omega)
    have hsum := hasDensity_biUnion_finset G₀ _ _ hdisj hterm
    have hval : (∑ _r ∈ G₀, (1 : ℝ) / L) = (G₀.card : ℝ) / L := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rwa [hval] at hsum
  have hZG_sub : ZeroGood ⊆ {n | generalizedMotzkin a b n ≡ 0 [ZMOD p]} := by
    intro n hn
    simp only [ZeroGood, Set.mem_iUnion, Set.mem_ofPred_eq] at hn
    rcases hn with ⟨r, hr, hmod⟩
    have hrlt : r < L - 2 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hcr : c r = 0 := (Finset.mem_filter.mp hr).2
    have hM := hc r hrlt (n / L)
    have hdiv : n / L * L + r = n := by rw [← hmod]; exact Nat.div_add_mod' n L
    rw [hdiv, hcr, mul_zero] at hM
    simpa [← ZMod.intCast_eq_intCast_iff] using hM
  have hsub_ZGBad : {n | generalizedMotzkin a b n ≡ 0 [ZMOD p]} ⊆ ZeroGood ∪ BadSet := by
    intro n hn
    have hM0 : (generalizedMotzkin a b n : ZMod p) = 0 := by
      simpa [← ZMod.intCast_eq_intCast_iff] using hn
    by_cases hr : n % L < L - 2
    · left
      have hcr : c (n % L) = 0 := by
        have hM := hc (n % L) hr (n / L)
        rw [Nat.div_add_mod' n L, hM0] at hM
        exact (mul_eq_zero.mp hM.symm).resolve_left (hTne (n / L))
      simp only [ZeroGood, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨n % L, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hcr⟩, rfl⟩
    · right
      have hmod := Nat.mod_lt n hLpos
      simp only [BadSet, Bad, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨n % L, by omega, rfl⟩
  have hdisj_ZG_Bad : Disjoint ZeroGood BadSet := by
    rw [Set.disjoint_left]
    intro n h1 h2
    simp only [ZeroGood, BadSet, Bad, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton] at h1 h2
    rcases h1 with ⟨r₁, hr₁, hmod₁⟩
    rcases h2 with ⟨r₂, hr₂, hmod₂⟩
    have := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    omega
  have hdisj_Lo_Bad : Disjoint Lo BadSet := by
    rw [Set.disjoint_left]
    intro n h1 h2
    simp only [Lo, BadSet, Bad, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton] at h1 h2
    rcases h1 with ⟨r₁, hr₁, hmod₁, _⟩
    rcases h2 with ⟨r₂, hr₂, hmod₂⟩
    have := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    omega
  have hD₀_lo : (G₀.card : ℝ) / L ≤ D₀ := hasDensity_le_of_subset hZG_sub hZG_dens hD₀
  have hD₀_hi : D₀ ≤ (G₀.card : ℝ) / L + 2 / L :=
    hasDensity_le_of_subset hsub_ZGBad hD₀
      (hasDensity_union_disjoint hdisj_ZG_Bad hZG_dens hBad_dens)
  have hGcardR : (G₀.card : ℝ) + (G₁.card : ℝ) = (L : ℝ) - 2 := by
    have h : ((G₀.card + G₁.card : ℕ) : ℝ) = ((L - 2 : ℕ) : ℝ) := by
      exact_mod_cast hGcard
    rw [Nat.cast_add, Nat.cast_sub hLge2, Nat.cast_ofNat] at h
    exact h
  have hG₁_eq : (G₁.card : ℝ) / L = 1 - (G₀.card : ℝ) / L - 2 / L := by
    field_simp [hLR.ne']; linarith
  have h2L' : 2 / (L : ℝ) < ε := by
    have : (2 : ℝ) / L < 4 / L := div_lt_div_of_pos_right (by norm_num) hLR
    linarith
  refine ⟨Lo, Lo ∪ BadSet,
    (G₁.card : ℝ) / ((L : ℝ) * ((p - 1 : ℕ) : ℝ)),
    (G₁.card : ℝ) / ((L : ℝ) * ((p - 1 : ℕ) : ℝ)) + 2 / L,
    hLo_sub, hsub_Hi, hLo_dens,
    hasDensity_union_disjoint hdisj_Lo_Bad hLo_dens hBad_dens, ?_, ?_⟩
  · have h1 : (1 - D₀) / ((p - 1 : ℕ) : ℝ) - 2 / ((L : ℝ) * ((p - 1 : ℕ) : ℝ)) ≤
        (G₁.card : ℝ) / ((L : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
      rw [div_mul_eq_div_div, div_mul_eq_div_div, ← sub_div,
        div_le_div_iff_of_pos_right hpm1, hG₁_eq]
      linarith
    have h2 : 2 / ((L : ℝ) * ((p - 1 : ℕ) : ℝ)) ≤ 2 / (L : ℝ) := by
      rw [div_mul_eq_div_div]
      exact div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ p - 1 by omega))
    linarith
  · have h1 : (G₁.card : ℝ) / ((L : ℝ) * ((p - 1 : ℕ) : ℝ)) ≤
        (1 - D₀) / ((p - 1 : ℕ) : ℝ) := by
      rw [div_mul_eq_div_div, div_le_div_iff_of_pos_right hpm1, hG₁_eq]
      linarith
    linarith

end

end MetaMathlibExt
