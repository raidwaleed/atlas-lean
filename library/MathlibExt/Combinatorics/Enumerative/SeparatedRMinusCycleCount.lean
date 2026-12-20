/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp
import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedStirlingEulerianSucc
import MathlibExt.Combinatorics.Enumerative.SeparatedRCyclePermEGF
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Order.Interval.Finset.Fin

/-!
# Separated points and fixed cycle count with bounded cycle lengths

The derivative formula for permutations with at most `r` elements per cycle, exactly `k`
cycles and the first `s` points in distinct cycles, where `1 ≤ r` and `s ≤ k`.
-/

namespace MetaMathlibExt

open Equiv Finset PowerSeries

private abbrev boundedMarked (r s k n : ℕ) (σ : Perm (Fin n)) : Prop :=
  (IsRMinusAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) ∧
    cycleQuotientCount σ = k

-- The deleted orbit is the only class not represented by a label in the complement.
private lemma cycleQuotientCount_eraseOrbit {N b : ℕ} (σ : Perm (Fin N)) (q : Perm (Fin b))
    (z : Fin N) (e : Fin b ↪o Fin N) (hrange : ∀ i, i ∈ Set.range e ↔ ¬σ.SameCycle z i)
    (hrel : ∀ i j, σ.SameCycle (e i) (e j) ↔ q.SameCycle i j) :
    cycleQuotientCount σ = cycleQuotientCount q + 1 := by
  let f : Quotient (Perm.SameCycle.setoid q) → Quotient (Perm.SameCycle.setoid σ) :=
    Quotient.map e (fun i j => (hrel i j).mpr)
  let g := fun a => Option.elim a (Quotient.mk (Perm.SameCycle.setoid σ) z) f
  have hne (i : Fin b) : ¬σ.SameCycle z (e i) := (hrange _).mp ⟨i, rfl⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro (_ | a) (_ | b) h
      · rfl
      · obtain ⟨j, rfl⟩ := Quotient.exists_rep b
        exact (hne j (Quotient.exact h)).elim
      · obtain ⟨i, rfl⟩ := Quotient.exists_rep a
        exact (hne i (Quotient.exact h.symm)).elim
      · obtain ⟨i, rfl⟩ := Quotient.exists_rep a
        obtain ⟨j, rfl⟩ := Quotient.exists_rep b
        exact congrArg some (Quotient.sound ((hrel i j).mp (Quotient.exact h)))
    · intro a
      obtain ⟨i, rfl⟩ := Quotient.exists_rep a
      by_cases h : σ.SameCycle z i
      · exact ⟨none, Quotient.sound h⟩
      · obtain ⟨j, rfl⟩ := (hrange i).mpr h
        exact ⟨some (Quotient.mk _ j), rfl⟩
  unfold cycleQuotientCount
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Finite.card_option]

private lemma boundedMarked_erase {N b r k : ℕ} {B : Finset (Fin N)}
    (hb : Bᶜ.card = b) (z : Fin N) (hmin : ∀ i ∈ B, z ≤ i)
    (σ : Perm (Fin N)) (q : Perm (Fin b)) (hz : univ.filter (σ.SameCycle z) = B)
    (he : ∀ i, (univ.filter (q.SameCycle i)).map (Bᶜ.orderEmbOfFin hb).toEmbedding =
      univ.filter (σ.SameCycle (Bᶜ.orderEmbOfFin hb i))) :
    boundedMarked r (z.val + 1) (k + 1) N σ ↔ B.card ≤ r ∧ boundedMarked r z.val k b q := by
  let e := Bᶜ.orderEmbOfFin hb
  have mem (i : Fin N) : i ∈ B ↔ σ.SameCycle z i := by rw [← hz]; simp
  have hrange (i : Fin N) : i ∈ Set.range e ↔ ¬σ.SameCycle z i := by simp [e, mem]
  have hrel (i j : Fin b) : σ.SameCycle (e i) (e j) ↔ q.SameCycle i j := by
    simpa only [mem_filter, mem_univ, true_and] using
      (show e j ∈ univ.filter (σ.SameCycle (e i)) ↔ j ∈ univ.filter (q.SameCycle i) by
        rw [← he i]; exact mem_map' e.toEmbedding)
  have hsize (i : Fin b) : (univ.filter (σ.SameCycle (e i))).card =
      (univ.filter (q.SameCycle i)).card := by rw [← he i, card_map]
  have hbound : IsRMinusAssociatedCyclePerm r N σ ↔ B.card ≤ r ∧
      IsRMinusAssociatedCyclePerm r b q := by
    rw [isRMinusAssociatedCyclePerm_iff_card_sameCycle_le,
      isRMinusAssociatedCyclePerm_iff_card_sameCycle_le]
    constructor
    · intro h
      exact ⟨hz ▸ h z, fun i => (hsize i) ▸ h (e i)⟩
    · rintro ⟨hB, hq⟩ i
      by_cases h : σ.SameCycle z i
      · have hi : univ.filter (σ.SameCycle i) = B := by
          rw [← hz]
          exact filter_congr fun _ _ => ⟨h.trans, h.symm.trans⟩
        rwa [hi]
      · obtain ⟨j, rfl⟩ := (hrange i).mpr h
        exact (hsize j).trans_le (hq j)
  have hsep : FirstPointsInDistinctCycles (z.val + 1) N σ ↔
      FirstPointsInDistinctCycles z.val b q := by
    have cut := orderEmbOfFin_lt_mark hb z hmin
    have pre (i : Fin N) (hi : i ≤ z) (hne : i ≠ z) : ∃ j, j.val < z.val ∧ e j = i := by
      have hlt := hi.lt_of_ne hne
      obtain ⟨j, hj⟩ := (hrange i).mpr (fun h => hlt.not_ge (hmin i ((mem i).mpr h)))
      exact ⟨j, (cut j).mp (hj.trans_lt hlt), hj⟩
    constructor
    · intro h i j hi hj hij
      exact e.injective (h _ _ (Nat.lt_succ_of_lt ((cut i).mpr hi))
        (Nat.lt_succ_of_lt ((cut j).mpr hj)) ((hrel i j).mpr hij))
    · intro h i j hi hj hij
      have hi' : i ≤ z := Nat.le_of_lt_succ hi
      have hj' : j ≤ z := Nat.le_of_lt_succ hj
      by_cases hiz : i = z
      · subst i
        exact le_antisymm (hmin j ((mem j).mpr hij)) hj'
      by_cases hjz : j = z
      · subst j
        exact le_antisymm hi' (hmin i ((mem i).mpr hij.symm))
      obtain ⟨u, hu, rfl⟩ := pre i hi' hiz
      obtain ⟨v, hv, rfl⟩ := pre j hj' hjz
      exact congrArg e (h u v hu hv ((hrel u v).mp hij))
  rw [boundedMarked, boundedMarked, hbound, hsep,
    cycleQuotientCount_eraseOrbit σ q z e hrange hrel, Nat.add_right_cancel_iff, and_assoc,
    and_assoc, and_assoc]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private noncomputable abbrev boundedCycle (x : R) (r : ℕ) :=
  permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n ≤ r) x 1

-- Choose the unmarked labels in the cycle through the last marked point.
private lemma boundedMarked_step (x : R) (r s k : ℕ) :
    (derivative (R := R))^[s + 1] (permExcedanceCycleEGF (boundedMarked r (s + 1) (k + 1)) x 1) =
      derivative (boundedCycle x r) *
        (derivative (R := R))^[s] (permExcedanceCycleEGF (boundedMarked r s k) x 1) := by
  ext n
  let z : Fin (n + (s + 1)) := ⟨s, by omega⟩
  let labels (σ : Perm (Fin (n + (s + 1)))) := (univ.filter (σ.SameCycle z)).erase z
  have hcard : (Ioi z).card = n := by rw [Fin.card_Ioi]; simp [z]
  have hmap (σ) (hσ : σ ∈ univ.filter (boundedMarked r (s + 1) (k + 1) (n + (s + 1)))) :
      labels σ ∈ (Ioi z).powerset := by
    apply mem_powerset.mpr
    intro i hi
    obtain ⟨hne, hm⟩ := mem_erase.mp hi
    apply mem_Ioi.mpr
    by_contra! hle
    exact hne ((mem_filter.mp hσ).2.1.2 z i (Nat.lt_succ_self s)
      (Nat.lt_succ_of_le hle) (mem_filter.mp hm).2).symm
  rw [coeff_iterate_derivative_permEGF, ← sum_fiberwise_of_maps_to hmap, sum_powerset,
    hcard, Finset.smul_sum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun j hj => ?_
  have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
  have hc := coeff_iterate_derivative_permEGF
    (fun n σ => (0 < n ∧ ∀ i l, σ.SameCycle i l) ∧ n ≤ r) x 1 j
  rw [Function.iterate_one] at hc
  rw [boundedCycle, hc, coeff_iterate_derivative_permEGF,
    inv_factorial_smul_mul_inv_factorial_sub_smul n j hjn, mul_assoc, ← nsmul_eq_mul,
    ← show ((Ioi z).powersetCard j).card = n.choose j by rw [card_powersetCard, hcard],
    ← sum_const]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hsub, ht⟩ := mem_powersetCard.mp ht
  have hn : z ∉ t := fun h => (lt_irrefl z) (mem_Ioi.mp (hsub h))
  have ha : (insert z t).card = j + 1 := by rw [card_insert_of_notMem hn, ht]
  have hb : (insert z t)ᶜ.card = n - j + s := by
    rw [card_compl, Fintype.card_fin, ha]
    omega
  have hmin (i) (hi : i ∈ insert z t) : z ≤ i := by
    rcases mem_insert.mp hi with rfl | h
    · exact le_rfl
    · exact (mem_Ioi.mp (hsub h)).le
  have hz (σ : Perm (Fin (n + (s + 1)))) : z ∈ univ.filter (σ.SameCycle z) :=
    mem_filter.mpr ⟨mem_univ _, Perm.SameCycle.refl _ _⟩
  simp_rw [labels, erase_eq_iff_eq_insert (hz _) hn]
  rw [sum_excedanceCount_fixedOrbit x (insert z t) ha hb (mem_insert_self _ _) _
    (fun q => (insert z t).card ≤ r ∧ boundedMarked r s k (n - j + s) q)
    (boundedMarked_erase hb z hmin)]
  by_cases h : j + 1 ≤ r <;> simp [ha, h]

private lemma firstPoint_trivial (n : ℕ) (σ : Perm (Fin n)) :
    FirstPointsInDistinctCycles 1 n σ := by
  intro i j hi hj _
  exact Fin.ext (by omega)

private lemma boundedCycle_derivative (x : R) (r : ℕ) (hr : 1 ≤ r) (L : PowerSeries R)
    (hL0 : constantCoeff L = 0)
    (hL : subst L (exp R) = permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1) :
    derivative (boundedCycle x r) = derivative L := by
  have h0 : constantCoeff (subst L (exp R)) = 1 :=
    (constantCoeff_subst_of_constantCoeff_zero hL0 (exp R)).trans (by simp)
  have hu : IsUnit (subst L (exp R)) := isUnit_iff_constantCoeff.mpr (by rw [h0]; simp)
  apply hu.mul_right_cancel
  have hd := congrArg (derivative (R := R)) hL
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hL0), derivative_exp, mul_comm] at hd
  rw [hd, hL]
  have h := rMinusAssociatedPermEGF_firstPoints_iterate_derivative x r 1 hr
  rw [← derivative_marked_cycle x r hr, pow_one, Function.iterate_one] at h
  refine h.symm.trans ?_
  congr 2
  funext n σ
  simp [firstPoint_trivial]

private lemma derivative_dividedPower_succ (L : PowerSeries R) (k : ℕ) :
    derivative ((((k + 1).factorial : ℚ)⁻¹) • L ^ (k + 1)) =
      derivative L * (((k.factorial : ℚ)⁻¹) • L ^ k) := by
  rw [map_rat_smul, derivative_pow, Nat.add_sub_cancel, mul_assoc, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, mul_comm (L ^ k), mul_smul_comm]

/-- **Derivative formula for permutations with cycle lengths at most $r$, $k$ cycles and
separated first points.** Let $R$ be a commutative $\mathbb{Q}$-algebra, $x \in R$, and let
$r, s, k$ be natural numbers with $r \ge 1$ and $s \le k$. For a permutation $\sigma$ of
$\{0, \dots, n-1\}$ write $e(\sigma)$ for its number of excedances (indices $i$ with
$\sigma(i) > i$) and $c(\sigma)$ for its number of cycles, fixed points included, and let
$A_j(x) = \sum_{\sigma \in S_j} x^{e(\sigma)}$. Say that the first $s$ points of $\sigma$ are
separated when the points $i < \min(s, n)$ lie in pairwise distinct cycles. Let
$A^{r-}(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} u^n/n! \in R[[u]]$, the inner sum over
the permutations $\sigma$ of $\{0, \dots, n-1\}$ all of whose cycles, fixed points included, have
at most $r$ elements, and let $F(u)$ be the same series with the inner sum restricted to those
$\sigma$ with $c(\sigma) = k$ whose first $s$ points are separated. If $L \in R[[u]]$ has zero
constant term and $\exp(L) = A^{r-}(x,u)$, where $\exp$ of a series with zero constant term is
its substitution into the exponential series, then the $s$-th derivative of $F$ with respect to
$u$ is
$$F^{(s)}(u) = \Big(1 + x \sum_{i=1}^{r-1} \frac{A_i(x)\, u^i}{i!}\Big)^s \frac{L^{k-s}}{(k-s)!}.$$

The hypothesis $r \ge 1$ is needed: for $r = 0$ and $s = k = 1$ the left side is $0$ and the
right side is $1$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 18 (`jis-2025-25.5.7-thm-18`). -/
public theorem rMinusAssociatedPermEGF_firstPoints_cycleCount_iterate_derivative
    {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (r s k : ℕ) (hr : 1 ≤ r) (hk : s ≤ k)
    (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm r) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (IsRMinusAssociatedCyclePerm r n σ ∧ FirstPointsInDistinctCycles s n σ) ∧
            cycleQuotientCount σ = k) x 1) =
      (1 + ∑ i ∈ Finset.Icc 1 (r - 1),
          PowerSeries.C (((i.factorial : ℚ)⁻¹) •
            (x * ∑ σ : Equiv.Perm (Fin i), x ^ excedanceCount i σ)) * PowerSeries.X ^ i) ^ s *
        ((((k - s).factorial : ℚ)⁻¹) • L ^ (k - s)) := by
  rw [← derivative_marked_cycle x r hr]
  change (derivative (R := R))^[s] (permExcedanceCycleEGF (boundedMarked r s k) x 1) =
    derivative (boundedCycle x r) ^ s * _
  have hzero (σ : Perm (Fin 0)) : cycleQuotientCount σ = 0 := by
    rw [cycleQuotientCount, Nat.card_of_isEmpty]
  induction k generalizing s with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simp only [Function.iterate_zero_apply, Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_smul]
    ext n
    rw [coeff_permExcedanceCycleEGF, coeff_one]
    cases n with
    | zero => simp [boundedMarked, hzero, IsRMinusAssociatedCyclePerm, FirstPointsInDistinctCycles,
        excedanceCount, filter_singleton]
    | succ n =>
      have hpos (σ : Perm (Fin (n + 1))) : cycleQuotientCount σ ≠ 0 :=
        (show 0 < Nat.card (Quotient (Perm.SameCycle.setoid σ)) from Finite.card_pos).ne'
      simp [boundedMarked, hpos]
  | succ k ih =>
    cases s with
    | zero =>
      have hmark : permExcedanceCycleEGF (boundedMarked r 0 (k + 1)) x 1 =
          permExcedanceCycleEGF (boundedMarked r 1 (k + 1)) x 1 := by
        congr 1
        funext n σ
        simp only [boundedMarked, firstPoint_trivial, and_true]
        simp [FirstPointsInDistinctCycles]
      have hstep := boundedMarked_step x r 0 k
      rw [← hmark, Function.iterate_one] at hstep
      specialize ih 0 (Nat.zero_le _)
      simp only [Function.iterate_zero_apply, pow_zero, one_mul, Nat.sub_zero] at ih hstep ⊢
      have : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
      apply derivative.ext
      · rw [hstep, ih, boundedCycle_derivative x r hr L hL0 hL, derivative_dividedPower_succ]
      · rw [map_rat_smul, map_pow, hL0, zero_pow (Nat.succ_ne_zero _), smul_zero,
          ← coeff_zero_eq_constantCoeff, coeff_permExcedanceCycleEGF]
        simp [boundedMarked, hzero]
    | succ s =>
      rw [boundedMarked_step, ih s (Nat.le_of_succ_le_succ hk), Nat.succ_sub_succ_eq_sub,
        pow_succ', mul_assoc]

end MetaMathlibExt
