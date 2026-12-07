/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Cycle
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Combinatorics.Enumerative.CircularCompositionGeneratingFunction
public import MathlibExt.Combinatorics.Enumerative.CompositionIndexSets
public import MathlibExt.Combinatorics.Enumerative.CompositionsOddParts
public import MathlibExt.NumberTheory.GeneralizedFibonacciPolynomial
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic, odd-part, and `ν`-colored compositions with congruence conditions

This module proves the remaining five theorems from Bowman's *Compositions with an Odd Number of
Parts, and Other Congruences* (Journal of Integer Sequences 27 (2024), Article 24.3.6):

1. `cyclicCompositionCountMod_eq_sum_logSeriesMod` (Theorem 3, cyclic part): Pólya–Burnside
   enumeration of cyclic compositions with part count congruent to `q` modulo `m`.
2. `cyclicCompositionCountMod_two_eq_sum` (Corollary 6, cyclic part): specialization of Theorem 3
   to modulus `m = 2`.
3. `compositionCountMod_odd_eq` (Theorem 13): Fibonacci/Lucas polynomial roots-of-unity and
   binomial formulas for linear and circular compositions into odd parts.
4. `compositionCountMod_id_eq` (Theorem 17): equivalence between `ν`-colored compositions
   (`μ = id`) and doubled odd-part compositions, together with their binomial formulas.
5. `cyclicCompositionCount_dual_defect_eq` (Theorem 22): the dual defect identity
   `2 d(O; 2n) - d(ℕ_[ν]; n) = d(O; n_O) = (1/n_O) ∑_{k ∣ n_O} φ(k) L_{n_O/k}`.
-/

namespace MetaMathlibExt

@[expose] public section

/-!
## Compositions with a congruence condition on the number of parts

Following Bowman, a multiset of positive integers is given by its multiplicity function
`μ : ℕ → ℕ` (the paper's `ℕ_[μ]`; a set `A` is `setMultiplicity A`, the paper's indicator
`i(A; ·)`). A composition with parts in `ℕ_[μ]` is a composition in which each part `a` carries
one of `μ a` colors. -/

/-- `d(ℕ_[μ], m, q; n)`: the number of cyclic compositions of `n` with parts in `ℕ_[μ]` whose
number of parts is congruent to `q` modulo `m`: classes of nonempty colored compositions
(lists of pairs `(part, color)` with `color < μ part`) under cyclic rotation of the terms.
The paper's convention `d(A; 0) = 0` holds because the empty composition is excluded.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 3 (`jis-2024-24.3.6-thm-3`). -/
public def cyclicCompositionCountMod (μ : ℕ → ℕ) (m q n : ℕ) : ℕ :=
  (((Finset.range n).filter fun k => (k + 1) % m = q % m).biUnion fun k =>
    ((Finset.Nat.antidiagonalTuple (k + 1) n).filter fun c => ∀ i, 0 < c i).biUnion fun c =>
      (Fintype.piFinset fun i => Finset.range (μ (c i))).image fun col =>
        ((List.ofFn fun i => (c i, col i) : List (ℕ × ℕ)) : Cycle (ℕ × ℕ))).card

/-- `b(ℕ; 4) = 2³ = 8` compositions of `4`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 4.3 (`jis-2024-24.3.6-thm-10`). -/
public theorem compositionCountMod_univ_one_zero_four :
    compositionCountMod (setMultiplicity Set.univ) 1 0 4 = 8 := by
  decide

/-- `b(ℕ, 2, 1; 4) = 4`: the compositions `4, 2+1+1, 1+2+1, 1+1+2` have an odd number of parts.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 4.3 (`jis-2024-24.3.6-thm-10`). -/
public theorem compositionCountMod_univ_two_one_four :
    compositionCountMod (setMultiplicity Set.univ) 2 1 4 = 4 := by
  decide

/-- The residue is read modulo `m`: `b(ℕ, 2, 3; 4) = b(ℕ, 2, 1; 4) = 4` since `3 ≡ 1 (mod 2)`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 3 (`jis-2024-24.3.6-thm-3`). -/
public theorem compositionCountMod_univ_two_three_four :
    compositionCountMod (setMultiplicity Set.univ) 2 3 4 = 4 := by
  decide

/-- `c(ℕ; 3) = 2³ - 1 = 7` circular compositions of `3`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 4.3 (`jis-2024-24.3.6-thm-10`). -/
public theorem circularCompositionCountMod_univ_one_zero_three :
    circularCompositionCountMod (setMultiplicity Set.univ) 1 0 3 = 7 := by
  decide

/-- `c(O, 2, 0; 4) = 5`: the circular odd-part compositions of `4` with an even number of
parts are the four rotations of `1+3` and the single `1+1+1+1`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 4.5 (`jis-2024-24.3.6-thm-13`). -/
public theorem circularCompositionCountMod_odd_two_zero_four :
    circularCompositionCountMod (setMultiplicity {a | Odd a}) 2 0 4 = 5 := by
  decide

/-- `d(ℕ; 4) = 5` cyclic compositions of `4`: `4, 3+1, 2+2, 2+1+1, 1+1+1+1`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 4.3 (`jis-2024-24.3.6-thm-10`). -/
public theorem cyclicCompositionCountMod_univ_one_zero_four :
    cyclicCompositionCountMod (setMultiplicity Set.univ) 1 0 4 = 5 := by
  decide

/-- There are `6` cyclic `ν`-color compositions of `3` (`ν(a) = a` colors for a part `a`):
`3₁, 3₂, 3₃, 2₁+1₁, 2₂+1₁, 1₁+1₁+1₁`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Section 5.3 (`jis-2024-24.3.6-thm-22`). -/
public theorem cyclicCompositionCountMod_id_one_zero_three :
    cyclicCompositionCountMod id 1 0 3 = 6 := by
  decide

/-- The series `L_{m,s}(y) = ∑_{r ≥ 1, r ≡ s (mod m)} yʳ / r` (for any natural `s`; only
`s % m` matters). For `s = 0` this is the expansion
`(1/m) log (1/(1 - y^m)) = ∑_{k ≥ 1} y^{km}/(km)`, and for `1 ≤ s ≤ m - 1` the expansion
`∫₀^y u^{s-1}/(1 - u^m) du = ∑_{k ≥ 0} y^{s+km}/(s+km)`, as recorded in the paper's remark
after Theorem 3.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 3 (`jis-2024-24.3.6-thm-3`). -/
public noncomputable def logSeriesMod (m s : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun r => if r ≠ 0 ∧ r % m = s % m then (r : ℚ)⁻¹ else 0

/-- Coefficient of `logSeriesMod`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 3 (`jis-2024-24.3.6-thm-3`). -/
public theorem coeff_logSeriesMod (m s r : ℕ) :
    PowerSeries.coeff r (logSeriesMod m s) = if r ≠ 0 ∧ r % m = s % m then (r : ℚ)⁻¹ else 0 := by
  simp [logSeriesMod]

end

/-! ### Section 1: Power-series coefficients and general linear/circular formulas -/

private theorem constantCoeff_partSeries_zero (μ : ℕ → ℕ) :
    (partSeries μ).constantCoeff = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_partSeries]
  simp

private theorem coeff_pow_partSeries_eq_zero_of_lt (μ : ℕ → ℕ) (n k : ℕ) (hk : n < k) :
    PowerSeries.coeff n (partSeries μ ^ k) = 0 := by
  apply PowerSeries.coeff_of_lt_order
  exact (show (n : ℕ∞) < k by exact_mod_cast hk).trans_le
    (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k (constantCoeff_partSeries_zero μ))

private theorem coeff_pow_partSeries (μ : ℕ → ℕ) (k n : ℕ) :
    PowerSeries.coeff n (partSeries μ ^ k) =
      ∑ v ∈ (Finset.Nat.antidiagonalTuple k n).filter (fun v => ∀ i, 0 < v i),
        ∏ i, (μ (v i) : ℚ) := by
  classical
  rw [PowerSeries.coeff_pow]
  let tuples := Finset.Nat.antidiagonalTuple k n
  calc
    _ = ∑ v ∈ tuples, ∏ i, PowerSeries.coeff (v i) (partSeries μ) := by
      refine Finset.sum_bij (fun l _ (i : Fin k) => l i) ?_ ?_ ?_ ?_
      · intro l hl
        apply Finset.Nat.mem_antidiagonalTuple.mpr
        simpa only [← Finset.sum_range] using (Finset.mem_finsuppAntidiag.mp hl).1
      · intro l hl l' hl' h
        ext i
        by_cases hi : i < k
        · exact congrFun h ⟨i, hi⟩
        · have hz {p : ℕ →₀ ℕ}
              (hp : p ∈ Finset.finsuppAntidiag (Finset.range k) n) : p i = 0 :=
            Finsupp.notMem_support_iff.mp fun hs => hi (Finset.mem_range.mp
              ((Finset.mem_finsuppAntidiag.mp hp).2 hs))
          rw [hz hl, hz hl']
      · intro v hv
        let f (i : ℕ) := if hi : i < k then v ⟨i, hi⟩ else 0
        have hf (i : ℕ) (hi : f i ≠ 0) : i ∈ Finset.range k := by
          apply Finset.mem_range.mpr
          by_contra! h
          simp [f, Nat.not_lt_of_ge h] at hi
        let F : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range k) f hf
        refine ⟨F, Finset.mem_finsuppAntidiag.mpr ⟨?_, Finsupp.support_onFinset_subset⟩, ?_⟩
        · rw [Finset.sum_range]
          simpa [F, f] using Finset.Nat.mem_antidiagonalTuple.mp hv
        · funext i
          simp [F, f, i.isLt]
      · intro l _
        exact Finset.prod_range (fun i => PowerSeries.coeff (l i) (partSeries μ))
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : ∀ i, 0 < v i
      · rw [ite_eq_left h]
        apply Finset.prod_congr rfl
        intro i _
        rw [coeff_partSeries, ite_eq_right (Nat.ne_of_gt (h i))]
      · rw [ite_eq_right h]
        obtain ⟨i, hi⟩ := not_forall.mp h
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [coeff_partSeries, show v i = 0 by omega]

private theorem compositionCountMod_eq_sum_coeff_pow (μ : ℕ → ℕ) (m q n : ℕ) :
    (compositionCountMod μ m q n : ℚ) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % m = q % m),
        PowerSeries.coeff n (partSeries μ ^ k) := by
  rw [compositionCountMod_eq_sum]
  simp only [Nat.cast_sum, Nat.cast_prod, coeff_pow_partSeries]

-- Prefix sum of a tuple `c : Fin r → ℕ` before index `i`.
private def prefixSum {r : ℕ} (c : Fin r → ℕ) (i : Fin r) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin r => j < i), c j

private theorem prefixSum_strictMono {r : ℕ} {c : Fin r → ℕ} (hc : ∀ i, 0 < c i) :
    StrictMono (prefixSum c) := by
  intro i₁ i₂ hlt
  have hsub : Finset.univ.filter (fun j : Fin r => j < i₁) ⊂
      Finset.univ.filter (fun j : Fin r => j < i₂) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hj).2 hlt⟩
  exact Finset.sum_lt_sum_of_subset hsub.subset
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) (by simp) (hc i₁) (fun _ _ _ => Nat.zero_le _)

private theorem prefixSum_add_eq_succ {r : ℕ} (c : Fin r → ℕ) (i : Fin r)
    (hi : i.val + 1 < r) :
    prefixSum c i + c i = prefixSum c ⟨i.val + 1, hi⟩ := by
  have hset : Finset.univ.filter (fun j : Fin r => j < ⟨i.val + 1, hi⟩) =
      insert i (Finset.univ.filter (fun j : Fin r => j < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  rw [prefixSum, prefixSum, hset, Finset.sum_insert (by simp), add_comm]

private theorem prefixSum_add_last {r : ℕ} (c : Fin r → ℕ) (i : Fin r)
    (hi : i.val + 1 = r) :
    prefixSum c i + c i = ∑ j : Fin r, c j := by
  have hset : (Finset.univ : Finset (Fin r)) =
      insert i (Finset.univ.filter (fun j : Fin r => j < i)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.lt_def,
      Fin.ext_iff, true_iff]
    omega
  conv_rhs => rw [hset]
  rw [Finset.sum_insert (by simp), add_comm]
  rfl

private theorem prefixSum_lt_sum {r : ℕ} {c : Fin r → ℕ} (hc : ∀ i, 0 < c i) (i : Fin r) :
    prefixSum c i < ∑ j : Fin r, c j := by
  have hsub : Finset.univ.filter (fun j : Fin r => j < i) ⊆ Finset.univ := Finset.filter_subset _ _
  exact Finset.sum_lt_sum_of_subset hsub (Finset.mem_univ i) (by simp) (hc i)
    (fun _ _ _ => Nat.zero_le _)

private theorem prefixSum_add_le_sum {r : ℕ} (c : Fin r → ℕ) (i : Fin r) :
    prefixSum c i + c i ≤ ∑ j : Fin r, c j := by
  have hsub : insert i (Finset.univ.filter (fun j : Fin r => j < i)) ⊆ Finset.univ :=
    Finset.subset_univ _
  calc
    prefixSum c i + c i =
        ∑ j ∈ insert i (Finset.univ.filter (fun j : Fin r => j < i)), c j := by
      rw [Finset.sum_insert (by simp), add_comm]; rfl
    _ ≤ ∑ j : Fin r, c j := Finset.sum_le_sum_of_subset hsub

private theorem mod_add_cancel_of_lt {n s a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (s + a) % n = (s + b) % n) : a = b := by
  have h1 : (a : ℤ) ≡ (b : ℤ) [ZMOD (n : ℤ)] := by
    have hs : (s : ℤ) + a ≡ (s : ℤ) + b [ZMOD (n : ℤ)] := by
      rw [Int.ModEq]
      exact_mod_cast h
    exact Int.ModEq.add_left_cancel' (s : ℤ) hs
  have hdvd : (n : ℤ) ∣ (b : ℤ) - (a : ℤ) := Int.modEq_iff_dvd.mp h1
  have habs : |(b : ℤ) - (a : ℤ)| < (n : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
  have hzero := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

private theorem circularPartSize_of_least_pos {n s g : ℕ} {S : Finset ℕ}
    (hg₁ : 1 ≤ g) (hg₂ : g ≤ n) (hmem : (s + g) % n ∈ S)
    (hmin : ∀ d, 1 ≤ d → d ≤ n → (s + d) % n ∈ S → g ≤ d) :
    circularPartSize n S s = g := by
  let T := (Finset.Icc 1 n).filter fun d => (s + d) % n ∈ S
  have hg : g ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg₁, hg₂⟩, hmem⟩
  have hm : T.min' ⟨g, hg⟩ = g := by
    apply (Finset.min'_eq_iff T ⟨g, hg⟩ g).mpr
    refine ⟨hg, ?_⟩
    intro d hd
    obtain ⟨⟨h₁, h₂⟩, hs⟩ := (Finset.mem_filter.mp hd).imp Finset.mem_Icc.mp id
    exact hmin d h₁ h₂ hs
  rw [circularPartSize_eq_min]
  change T.min.untopD 0 = g
  rw [← Finset.coe_min' ⟨g, hg⟩, hm]
  rfl

private theorem strictMono_eq_of_image_eq {r : ℕ} {f g : Fin r → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  funext ⟨k, hk⟩
  revert hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hge (f g : Fin r → ℕ) (hf : StrictMono f) (hg : StrictMono g)
        (himg : Finset.univ.image f = Finset.univ.image g)
        (hprev : ∀ m < k, ∀ hm : m < r, f ⟨m, hm⟩ = g ⟨m, hm⟩) :
        g ⟨k, hk⟩ ≤ f ⟨k, hk⟩ := by
      have hmem : f ⟨k, hk⟩ ∈ Finset.univ.image g := by
        rw [← himg]; exact Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have hkj : k ≤ j.val := by
        by_contra! hlt
        have heq := hprev j.val hlt j.isLt
        have h2 : f j < f ⟨k, hk⟩ := hf (by change j.val < k; exact hlt)
        have hfj : f j = g j := heq
        omega
      exact (hg.monotone hkj).trans (le_of_eq hj)
    exact le_antisymm
      (hge g f hg hf himg.symm (fun m hm hm' => (ih m hm hm').symm))
      (hge f g hf hg himg ih)

-- Double counting `(S, s₀)` with `s₀ ∈ S`, `|S| = r` against `(s₀, c)` with `c` a positive
-- `r`-tuple summing to `n`.
private theorem mul_circularCount_card_eq (μ : ℕ → ℕ) {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    r * (∑ S ∈ (Finset.range n).powerset.filter (fun S => S.card = r),
          ∏ s ∈ S, μ (circularPartSize n S s)) =
      n * (∑ c ∈ (Finset.Nat.antidiagonalTuple r n).filter (fun c => ∀ i, 0 < c i),
            ∏ i : Fin r, μ (c i)) := by
  classical
  let LHS := ((Finset.range n).powerset.filter (fun S => S.card = r)).sigma (fun S => S)
  let RHS := (Finset.range n) ×ˢ
    ((Finset.Nat.antidiagonalTuple r n).filter (fun c => ∀ i, 0 < c i))
  have hL : r * (∑ S ∈ (Finset.range n).powerset.filter (fun S => S.card = r),
        ∏ s ∈ S, μ (circularPartSize n S s)) =
      ∑ p ∈ LHS, ∏ s ∈ p.1, μ (circularPartSize n p.1 s) := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = r := (Finset.mem_filter.mp hS).2
    dsimp only
    rw [Finset.sum_const, smul_eq_mul, hcard]
  have hR : n * (∑ c ∈ (Finset.Nat.antidiagonalTuple r n).filter (fun c => ∀ i, 0 < c i),
        ∏ i : Fin r, μ (c i)) =
      ∑ p ∈ RHS, ∏ i : Fin r, μ (p.2 i) := by
    rw [Finset.sum_product]
    dsimp only
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hL, hR]
  symm
  let pos (s₀ : ℕ) (c : Fin r → ℕ) (i : Fin r) : ℕ := (s₀ + prefixSum c i) % n
  have hpos_inj (s₀ : ℕ) {c : Fin r → ℕ} (hsum : ∑ i, c i = n) (hpos : ∀ i, 0 < c i) :
      Function.Injective (pos s₀ c) := by
    intro i₁ i₂ h
    have h1 : prefixSum c i₁ < n := hsum ▸ prefixSum_lt_sum hpos i₁
    have h2 : prefixSum c i₂ < n := hsum ▸ prefixSum_lt_sum hpos i₂
    exact (prefixSum_strictMono hpos).injective (mod_add_cancel_of_lt h1 h2 h)
  have hpos_part (s₀ : ℕ) {c : Fin r → ℕ} (hsum : ∑ i, c i = n) (hpos : ∀ i, 0 < c i)
      (i : Fin r) :
      circularPartSize n (Finset.univ.image (pos s₀ c)) (pos s₀ c i) = c i := by
    have hci_pos : 1 ≤ c i := hpos i
    have hci_le : c i ≤ n := by
      have := prefixSum_add_le_sum c i
      omega
    refine circularPartSize_of_least_pos hci_pos hci_le ?_ ?_
    · by_cases hi : i.val + 1 < r
      · refine Finset.mem_image.mpr ⟨⟨i.val + 1, hi⟩, Finset.mem_univ _, ?_⟩
        simp only [pos, Nat.mod_add_mod, Nat.add_assoc, prefixSum_add_eq_succ c i hi]
      · have hil : i.val + 1 = r := by omega
        refine Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, ?_⟩
        have hp0 : prefixSum c ⟨0, hr⟩ = 0 := by
          simp [prefixSum, Fin.lt_def]
        simp only [pos, hp0, add_zero, Nat.mod_add_mod, Nat.add_assoc,
          prefixSum_add_last c i hil, hsum, Nat.add_mod_right]
    · intro d hd1 hdn hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      simp only [pos, Nat.mod_add_mod, Nat.add_assoc] at hj
      by_contra! hdlt
      have hlt : prefixSum c i + d < n := by
        have hle := prefixSum_add_le_sum c i
        omega
      have hjlt : prefixSum c j < n := hsum ▸ prefixSum_lt_sum hpos j
      have heq := mod_add_cancel_of_lt hjlt hlt hj
      have hji : i < j := by
        by_contra! hle
        have := (prefixSum_strictMono hpos).monotone hle
        omega
      have hsucc : i.val + 1 < r := by
        have := j.isLt
        have : i.val < j.val := hji
        omega
      have hle2 : (⟨i.val + 1, hsucc⟩ : Fin r) ≤ j := by
        change i.val + 1 ≤ j.val
        exact Nat.succ_le_of_lt hji
      have hmono := (prefixSum_strictMono hpos).monotone hle2
      rw [← prefixSum_add_eq_succ c i hsucc] at hmono
      omega
  refine Finset.sum_bij (fun p _ => ⟨Finset.univ.image (pos p.1 p.2), p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hs₀, hc⟩ := Finset.mem_product.mp hp
    obtain ⟨hsum, hpos⟩ := Finset.mem_filter.mp hc
    rw [Finset.Nat.mem_antidiagonalTuple] at hsum
    have hs₀lt : p.1 < n := Finset.mem_range.mp hs₀
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
    · rw [Finset.card_image_of_injective _ (hpos_inj p.1 hsum hpos), Finset.card_univ,
        Fintype.card_fin]
    · refine Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, ?_⟩
      have hp0 : prefixSum p.2 ⟨0, hr⟩ = 0 := by simp [prefixSum, Fin.lt_def]
      simp [pos, hp0, Nat.mod_eq_of_lt hs₀lt]
  · intro p₁ hp₁ p₂ hp₂ heq
    have hsEq : p₁.1 = p₂.1 := by
      have := congrArg Sigma.snd heq
      simpa using this
    have hSEq : Finset.univ.image (pos p₁.1 p₁.2) = Finset.univ.image (pos p₂.1 p₂.2) :=
      congrArg Sigma.fst heq
    obtain ⟨_, hc₁⟩ := Finset.mem_product.mp hp₁
    obtain ⟨_, hc₂⟩ := Finset.mem_product.mp hp₂
    obtain ⟨hsum₁, hpos₁⟩ := Finset.mem_filter.mp hc₁
    obtain ⟨hsum₂, hpos₂⟩ := Finset.mem_filter.mp hc₂
    rw [Finset.Nat.mem_antidiagonalTuple] at hsum₁ hsum₂
    rw [← hsEq] at hSEq
    have hpreImg : Finset.univ.image (prefixSum p₁.2) = Finset.univ.image (prefixSum p₂.2) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have hmem : pos p₁.1 p₁.2 i ∈ Finset.univ.image (pos p₁.1 p₂.2) := by
          rw [← hSEq]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        exact ⟨j, mod_add_cancel_of_lt (hsum₂ ▸ prefixSum_lt_sum hpos₂ j)
          (hsum₁ ▸ prefixSum_lt_sum hpos₁ i) hj⟩
      · rintro ⟨j, rfl⟩
        have hmem : pos p₁.1 p₂.2 j ∈ Finset.univ.image (pos p₁.1 p₁.2) := by
          rw [hSEq]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        exact ⟨i, mod_add_cancel_of_lt (hsum₁ ▸ prefixSum_lt_sum hpos₁ i)
          (hsum₂ ▸ prefixSum_lt_sum hpos₂ j) hi⟩
    have hpreEq : ∀ i : Fin r, prefixSum p₁.2 i = prefixSum p₂.2 i :=
      congrFun (strictMono_eq_of_image_eq (prefixSum_strictMono hpos₁)
        (prefixSum_strictMono hpos₂) hpreImg)
    apply Prod.ext hsEq
    funext i
    by_cases hi : i.val + 1 < r
    · have h1 := prefixSum_add_eq_succ p₁.2 i hi
      have h2 := prefixSum_add_eq_succ p₂.2 i hi
      have hp1 := hpreEq i
      have hp2 := hpreEq ⟨i.val + 1, hi⟩
      omega
    · have hil : i.val + 1 = r := by omega
      have h1 := prefixSum_add_last p₁.2 i hil
      have h2 := prefixSum_add_last p₂.2 i hil
      have hp1 := hpreEq i
      omega
  · rintro ⟨S, s₀⟩ hSs
    obtain ⟨hS, hs₀⟩ := Finset.mem_sigma.mp hSs
    obtain ⟨hSsub, hScard⟩ := Finset.mem_filter.mp hS
    rw [Finset.mem_powerset] at hSsub
    have hs₀lt : s₀ < n := Finset.mem_range.mp (hSsub hs₀)
    let shift (s : ℕ) : ℕ := (s + n - s₀) % n
    let T := S.image shift
    have hshift_inj : Set.InjOn shift (S : Set ℕ) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have h1 : s₁ < n := Finset.mem_range.mp (hSsub hs₁)
      have h2 : s₂ < n := Finset.mem_range.mp (hSsub hs₂)
      have hsub1 : (s₁ + n - s₀) % n = (s₁ + (n - s₀)) % n := by
        congr 1; omega
      have hsub2 : (s₂ + n - s₀) % n = (s₂ + (n - s₀)) % n := by
        congr 1; omega
      dsimp only [shift] at heq
      rw [hsub1, hsub2, add_comm s₁, add_comm s₂] at heq
      exact mod_add_cancel_of_lt h1 h2 heq
    have hTcard : T.card = r := by
      rw [Finset.card_image_of_injOn hshift_inj, hScard]
    let e : Fin r ≃o T := T.orderIsoOfFin hTcard
    have h0T : 0 ∈ T := Finset.mem_image.mpr ⟨s₀, hs₀, by simp [shift]⟩
    have he0 : (e ⟨0, hr⟩ : ℕ) = 0 := by
      have hle : (e ⟨0, hr⟩ : ℕ) ≤ 0 := by
        obtain ⟨k, hk⟩ := e.surjective ⟨0, h0T⟩
        have h0k : (⟨0, hr⟩ : Fin r) ≤ k := by change 0 ≤ k.val; omega
        have := e.monotone h0k
        rw [hk] at this
        exact this
      omega
    have helt (i : Fin r) : (e i : ℕ) < n := by
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (e i).2
      rw [← hs]
      exact Nat.mod_lt _ hn
    let c : Fin r → ℕ := fun i =>
      (if h : i.val + 1 < r then (e ⟨i.val + 1, h⟩ : ℕ) else n) - (e i : ℕ)
    have hcpos : ∀ i : Fin r, 0 < c i := by
      intro i
      dsimp only [c]
      split_ifs with hi
      · have hlt : (e i : ℕ) < (e ⟨i.val + 1, hi⟩ : ℕ) := e.strictMono (by
          change i.val < i.val + 1; omega)
        omega
      · have := helt i
        omega
    have hpre_eq : ∀ i : Fin r, prefixSum c i = (e i : ℕ) := by
      intro i
      obtain ⟨k, hk⟩ := i
      induction k with
      | zero =>
        rw [he0]
        simp [prefixSum, Fin.lt_def]
      | succ k ih =>
        have hk' : k < r := by omega
        have hstep := prefixSum_add_eq_succ c ⟨k, hk'⟩ hk
        rw [← hstep, ih hk']
        dsimp only [c]
        rw [dite_eq_left hk]
        have hle : (e ⟨k, hk'⟩ : ℕ) ≤ (e ⟨k + 1, hk⟩ : ℕ) :=
          e.monotone (by change k ≤ k + 1; omega)
        omega
    have hcsum : ∑ i : Fin r, c i = n := by
      have hlast := prefixSum_add_last c ⟨r - 1, by omega⟩ (by dsimp; omega)
      rw [← hlast, hpre_eq ⟨r - 1, by omega⟩]
      dsimp only [c]
      rw [dite_eq_right (by omega)]
      have := helt ⟨r - 1, by omega⟩
      omega
    refine ⟨(s₀, c), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hs₀lt,
      Finset.mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr hcsum, hcpos⟩⟩, ?_⟩
    refine Sigma.ext ?_ (heq_of_eq rfl)
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, pos, hpre_eq]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp (e i).2
      have hxlt : x < n := Finset.mem_range.mp (hSsub hxS)
      rw [← hx]
      have hmod : (s₀ + (x + n - s₀) % n) % n = x := by
        rw [Nat.add_mod_mod, show s₀ + (x + n - s₀) = x + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hxlt]
      rw [hmod]
      exact hxS
    · intro hs
      have hlt : s < n := Finset.mem_range.mp (hSsub hs)
      have hmT : shift s ∈ T := Finset.mem_image.mpr ⟨s, hs, rfl⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨shift s, hmT⟩
      refine ⟨i, ?_⟩
      have hval : (e i : ℕ) = shift s := congrArg Subtype.val hi
      rw [hval]
      simp only [shift, Nat.add_mod_mod, show s₀ + (s + n - s₀) = s + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · intro p hp
    obtain ⟨_, hc⟩ := Finset.mem_product.mp hp
    obtain ⟨hsum, hpos⟩ := Finset.mem_filter.mp hc
    rw [Finset.Nat.mem_antidiagonalTuple] at hsum
    rw [Finset.prod_image (fun i _ j _ h => hpos_inj p.1 hsum hpos h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hpos_part p.1 hsum hpos i]

private theorem circularCompositionCountMod_eq_sum_coeff_pow (μ : ℕ → ℕ) (m q : ℕ)
    {n : ℕ} (hn : 0 < n) :
    (circularCompositionCountMod μ m q n : ℚ) =
      ∑ r ∈ (Finset.Icc 1 n).filter (fun r => r % m = q % m),
        ((n : ℚ) / r) * PowerSeries.coeff n (partSeries μ ^ r) := by
  classical
  rw [circularCompositionCountMod_eq_sum]
  let P := (Finset.range n).powerset.filter (fun S => S.Nonempty ∧ S.card % m = q % m)
  let R := (Finset.Icc 1 n).filter (fun r => r % m = q % m)
  have hfib : (∑ S ∈ P, (∏ s ∈ S, μ (circularPartSize n S s) : ℚ)) =
      ∑ r ∈ R, ∑ S ∈ P.filter (fun S => S.card = r),
        (∏ s ∈ S, μ (circularPartSize n S s) : ℚ) := by
    rw [Finset.sum_fiberwise_of_maps_to]
    intro S hS
    obtain ⟨hsub, hne, hmod⟩ := Finset.mem_filter.mp hS
    have hcard_le : S.card ≤ n := by
      simpa using Finset.card_le_card (Finset.mem_powerset.mp hsub)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hne, hcard_le⟩, hmod⟩
  rw [Nat.cast_sum]
  simp only [Nat.cast_prod]
  rw [hfib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrpos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
  have hrmod : r % m = q % m := (Finset.mem_filter.mp hr).2
  have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hrpos.ne'
  have hfilt : P.filter (fun S => S.card = r) =
      (Finset.range n).powerset.filter (fun S => S.card = r) := by
    ext S
    simp only [P, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hsub, _, _⟩, hcard⟩; exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨hsub, Finset.card_pos.mp (hcard ▸ hrpos), hcard ▸ hrmod⟩, hcard⟩
  rw [hfilt]
  have hmul := congrArg (Nat.cast (R := ℚ)) (mul_circularCount_card_eq μ hrpos hn)
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_prod] at hmul
  rw [coeff_pow_partSeries]
  rw [div_mul_eq_mul_div, eq_div_iff hrQ, mul_comm _ (r : ℚ)]
  exact hmul

/-! ### Section 2: Burnside enumeration for cyclic compositions (Theorem 3 & Corollary 6) -/

-- Count of `j ∈ Finset.range r` with `r / Nat.gcd j r = k` equals `Nat.totient k` for `k ∣ r`.
private theorem card_range_div_gcd_eq {r k : ℕ} (hr : 0 < r) (hk : k ∣ r) :
    ((Finset.range r).filter (fun j => r / Nat.gcd j r = k)).card = Nat.totient k := by
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk hr
  obtain ⟨d, hd⟩ := hk
  have hdpos : 0 < d := by nlinarith
  rw [Nat.totient_eq_card_coprime]
  symm
  refine Finset.card_bij (fun t _ => t * d) ?_ ?_ ?_
  · intro t ht
    obtain ⟨htlt, hcop⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_range] at htlt
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), ?_⟩
    have hgcd : Nat.gcd (t * d) r = d := by
      rw [hd, Nat.gcd_mul_right, hcop.symm.gcd_eq_one, one_mul]
    rw [hgcd, hd, Nat.mul_div_cancel k hdpos]
  · intro t₁ _ t₂ _ heq
    exact Nat.eq_of_mul_eq_mul_right hdpos heq
  · intro j hj
    obtain ⟨hjlt, hdiv⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hjlt
    have hgcd_pos : 0 < Nat.gcd j r := Nat.gcd_pos_of_pos_right j hr
    have hgcd_dvd : Nat.gcd j r ∣ r := Nat.gcd_dvd_right j r
    have hgcd_eq : Nat.gcd j r = d := by
      have h1 : Nat.gcd j r * k = r := by
        rw [← hdiv, Nat.mul_div_cancel' hgcd_dvd]
      nlinarith
    have hd_dvd_j : d ∣ j := hgcd_eq ▸ Nat.gcd_dvd_left j r
    obtain ⟨t, rfl⟩ := hd_dvd_j
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), ?_⟩, mul_comm t d⟩
    have hcop : Nat.gcd d (t * d) = d := by
      rw [mul_comm t d]; exact Nat.gcd_eq_left (dvd_mul_right d t)
    have h1 : d * Nat.gcd t k = d := by
      calc
        d * Nat.gcd t k = Nat.gcd (d * t) (d * k) := (Nat.gcd_mul_left d t k).symm
        _ = Nat.gcd (d * t) r := by rw [hd, mul_comm k d]
        _ = d := hgcd_eq
    have h2 : Nat.gcd t k = 1 := by nlinarith
    rw [Nat.Coprime, Nat.gcd_comm]
    exact h2

-- Burnside's lemma specialized to cyclic rotations on a `Finset (Fin r → ℕ × ℕ)`.
private theorem burnside_cyclic_card {r : ℕ} (hr : 0 < r) (X : Finset (Fin r → ℕ × ℕ))
    (hrot : ∀ (j : ℕ) (w : Fin r → ℕ × ℕ), w ∈ X →
      (fun i : Fin r => w ⟨(i.val + j) % r, Nat.mod_lt _ hr⟩) ∈ X) :
    (X.image (fun w => (List.ofFn w : Cycle (ℕ × ℕ)))).card * r =
      ∑ j ∈ Finset.range r,
        (X.filter (fun w => ∀ i : Fin r, w ⟨(i.val + j) % r, Nat.mod_lt _ hr⟩ = w i)).card := by
  classical
  have : NeZero r := ⟨hr.ne'⟩
  -- Identify `Fin r` with `ZMod r` via `r = (r - 1) + 1`.
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let rotAct : Multiplicative (ZMod (r' + 1)) → {w // w ∈ X} → {w // w ∈ X} :=
    fun g w =>
      ⟨fun i : Fin (r' + 1) => w.1 ⟨(i.val + (Multiplicative.toAdd g).val) % (r' + 1),
        Nat.mod_lt _ hr⟩, hrot (Multiplicative.toAdd g).val w.1 w.2⟩
  let : MulAction (Multiplicative (ZMod (r' + 1))) {w // w ∈ X} :=
    { smul := rotAct
      one_smul := by
        rintro ⟨w, hw⟩
        refine Subtype.ext (funext fun i => ?_)
        change w ⟨(i.val + (0 : ZMod (r' + 1)).val) % (r' + 1), _⟩ = w i
        simp [Nat.mod_eq_of_lt i.isLt]
      mul_smul := by
        intro g₁ g₂ ⟨w, hw⟩
        refine Subtype.ext (funext fun i => ?_)
        change w ⟨(i.val + (Multiplicative.toAdd (g₁ * g₂)).val) % (r' + 1), _⟩ =
          w ⟨((i.val + (Multiplicative.toAdd g₁).val) % (r' + 1) +
            (Multiplicative.toAdd g₂).val) % (r' + 1), _⟩
        congr 1
        apply Fin.ext
        simp only [toAdd_mul, ZMod.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
        congr 1
        ring }
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Multiplicative (ZMod (r' + 1))) {w // w ∈ X}
  -- Relate the orbit quotient to `X.image (fun w => (List.ofFn w : Cycle (ℕ × ℕ)))`.
  have horb : Fintype.card (MulAction.orbitRel.Quotient
        (Multiplicative (ZMod (r' + 1))) {w // w ∈ X}) =
      (X.image (fun w => (List.ofFn w : Cycle (ℕ × ℕ)))).card := by
    let f : {w // w ∈ X} → {c // c ∈ X.image (fun w => (List.ofFn w : Cycle (ℕ × ℕ)))} :=
      fun w => ⟨(List.ofFn w.1 : Cycle (ℕ × ℕ)), Finset.mem_image.mpr ⟨w.1, w.2, rfl⟩⟩
    have hf_iff (w₁ w₂ : {w // w ∈ X}) :
        f w₁ = f w₂ ↔ (MulAction.orbitRel (Multiplicative (ZMod (r' + 1))) {w // w ∈ X}) w₁ w₂ := by
      simp only [f, Subtype.mk.injEq, Cycle.coe_eq_coe]
      rw [List.isRotated_comm]
      simp only [List.IsRotated]
      constructor
      · rintro ⟨j, hj⟩
        let g : Multiplicative (ZMod (r' + 1)) := Multiplicative.ofAdd (j : ZMod (r' + 1))
        refine ⟨g, Subtype.ext (funext fun i => ?_)⟩
        have hget := congrArg (fun l => l[i.val]?) hj
        simp only [List.getElem?_eq_getElem, List.length_rotate, List.length_ofFn, i.isLt,
          List.getElem_rotate, List.getElem_ofFn, Option.some.injEq] at hget
        change w₂.1 ⟨(i.val + (Multiplicative.toAdd g).val) % (r' + 1), _⟩ = w₁.1 i
        simpa [g, ZMod.val_natCast, Nat.add_mod_mod] using hget
      · rintro ⟨g, hg⟩
        refine ⟨(Multiplicative.toAdd g).val, ?_⟩
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
        simp only [List.length_rotate, List.length_ofFn] at hi₁
        simp only [List.getElem_rotate, List.length_ofFn, List.getElem_ofFn]
        exact congrFun (congrArg Subtype.val hg) ⟨i, hi₁⟩
    let qf : MulAction.orbitRel.Quotient (Multiplicative (ZMod (r' + 1))) {w // w ∈ X} →
        {c // c ∈ X.image (fun w => (List.ofFn w : Cycle (ℕ × ℕ)))} :=
      Quotient.lift f (fun a b hab => (hf_iff a b).mpr hab)
    have hqf_bij : Function.Bijective qf := by
      constructor
      · intro x y hxy
        induction x using Quotient.ind with | _ a =>
        induction y using Quotient.ind with | _ b =>
        exact Quotient.sound ((hf_iff a b).mp hxy)
      · rintro ⟨c, hc⟩
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨Quotient.mk _ ⟨w, hw⟩, rfl⟩
    rw [Fintype.card_of_bijective hqf_bij, Fintype.card_coe]
  have hGcard : Fintype.card (Multiplicative (ZMod (r' + 1))) = r' + 1 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have hmul_eq : (X.image (fun w => (List.ofFn w : Cycle (ℕ × ℕ)))).card * r'.succ =
      ∑ g : Multiplicative (ZMod (r' + 1)), Fintype.card (MulAction.fixedBy {w // w ∈ X} g) :=
    (congrArg₂ (· * ·) horb hGcard).symm.trans hburn.symm
  rw [hmul_eq]
  refine Finset.sum_bij (fun g _ => (Multiplicative.toAdd g).val) ?_ ?_ ?_ ?_
  · intro g _
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  · intro g₁ _ g₂ _ heq
    apply Multiplicative.toAdd.injective
    exact ZMod.val_injective (r' + 1) heq
  · intro j hj
    refine ⟨Multiplicative.ofAdd (j : ZMod (r' + 1)), Finset.mem_univ _, ?_⟩
    simp [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]
  · intro g _
    rw [Fintype.card_subtype]
    have hcard_eq : (Finset.univ.filter (fun w : {w // w ∈ X} =>
          w ∈ MulAction.fixedBy {w // w ∈ X} g)).card =
        (X.filter (fun w => ∀ i : Fin (r' + 1),
          w ⟨(i.val + (Multiplicative.toAdd g).val) % (r' + 1), Nat.mod_lt _ hr⟩ = w i)).card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        have hfix : g • w = w := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨w.2, fun i => ?_⟩
        exact congrFun (congrArg Subtype.val hfix) i
      · intro w₁ _ w₂ _ heq
        exact Subtype.ext heq
      · intro w hw
        obtain ⟨hwX, hfix⟩ := Finset.mem_filter.mp hw
        refine ⟨⟨w, hwX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact Subtype.ext (funext hfix)
    exact hcard_eq

-- A tuple fixed by shift `j` modulo `r` is periodic with period `d = Nat.gcd j r`.
private theorem periodic_iff_gcd {r : ℕ} (hr : 0 < r) (j : ℕ) (w : Fin r → ℕ × ℕ) :
    (∀ i : Fin r, w ⟨(i.val + j) % r, Nat.mod_lt _ hr⟩ = w i) ↔
      (∀ i : Fin r, w i = w ⟨i.val % Nat.gcd j r,
        lt_of_lt_of_le (Nat.mod_lt _ (Nat.gcd_pos_of_pos_right j hr))
          (Nat.le_of_dvd hr (Nat.gcd_dvd_right j r))⟩) := by
  set d := Nat.gcd j r
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right j hr
  have hdr : d ≤ r := Nat.le_of_dvd hr (Nat.gcd_dvd_right j r)
  have hd_dvd_r : d ∣ r := Nat.gcd_dvd_right j r
  have hd_dvd_j : d ∣ j := Nat.gcd_dvd_left j r
  constructor
  · intro hfix
    have hiter (t : ℕ) (i : Fin r) :
        w ⟨(i.val + t * j) % r, Nat.mod_lt _ hr⟩ = w i := by
      induction t with
      | zero => simp [Nat.mod_eq_of_lt i.isLt]
      | succ t ih =>
        have h1 : (⟨(i.val + (t + 1) * j) % r, Nat.mod_lt _ hr⟩ : Fin r) =
            ⟨((i.val + t * j) % r + j) % r, Nat.mod_lt _ hr⟩ :=
          Fin.ext (by dsimp only; rw [Nat.succ_mul, ← add_assoc, Nat.mod_add_mod])
        have hstep := hfix ⟨(i.val + t * j) % r, Nat.mod_lt _ hr⟩
        dsimp only at hstep
        rw [h1, hstep, ih]
    -- Find `t : ℕ` with `t * j ≡ d [MOD r]` via Bézout.
    have hbez : ∃ t : ℕ, (t * j) % r = d % r := by
      let a : ℤ := Nat.gcdA j r
      let b : ℤ := Nat.gcdB j r
      have hab : (d : ℤ) = (j : ℤ) * a + (r : ℤ) * b := Nat.gcd_eq_gcd_ab j r
      let t : ℕ := (a % (r : ℤ)).toNat
      have ht_nonneg : 0 ≤ a % (r : ℤ) := Int.emod_nonneg a (by omega)
      have ht_cast : (t : ℤ) = a % (r : ℤ) := Int.toNat_of_nonneg ht_nonneg
      refine ⟨t, ?_⟩
      have hmodZ : ((t * j : ℕ) : ℤ) % (r : ℤ) = (d : ℤ) % (r : ℤ) := by
        rw [Nat.cast_mul, ht_cast, hab]
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, mul_comm a (j : ℤ),
          Int.add_mul_emod_self_left]
      exact_mod_cast hmodZ
    obtain ⟨t, ht⟩ := hbez
    have hstep_d (i : Fin r) : w ⟨(i.val + d) % r, Nat.mod_lt _ hr⟩ = w i := by
      have h1 : (i.val + d) % r = (i.val + t * j) % r := by
        rw [Nat.add_mod, ← ht, ← Nat.add_mod]
      simpa [h1] using hiter t i
    have hiter_d (q : ℕ) (i : Fin r) :
        w ⟨(i.val + q * d) % r, Nat.mod_lt _ hr⟩ = w i := by
      induction q with
      | zero => simp [Nat.mod_eq_of_lt i.isLt]
      | succ q ih =>
        have h1 : (⟨(i.val + (q + 1) * d) % r, Nat.mod_lt _ hr⟩ : Fin r) =
            ⟨((i.val + q * d) % r + d) % r, Nat.mod_lt _ hr⟩ :=
          Fin.ext (by dsimp only; rw [Nat.succ_mul, ← add_assoc, Nat.mod_add_mod])
        have hstep := hstep_d ⟨(i.val + q * d) % r, Nat.mod_lt _ hr⟩
        dsimp only at hstep
        rw [h1, hstep, ih]
    intro i
    have hdiv : i.val % d + (i.val / d) * d = i.val := by
      rw [mul_comm, Nat.mod_add_div]
    have hlt : i.val % d < r := lt_of_lt_of_le (Nat.mod_lt _ hdpos) hdr
    have h2 := hiter_d (i.val / d) ⟨i.val % d, hlt⟩
    simpa [hdiv, Nat.mod_eq_of_lt i.isLt] using h2
  · intro hper i
    have hmod : ((i.val + j) % r) % d = i.val % d := by
      rw [Nat.mod_mod_of_dvd _ hd_dvd_r]
      obtain ⟨q, hq⟩ := hd_dvd_j
      rw [hq, Nat.add_mul_mod_self_left]
    rw [hper ⟨(i.val + j) % r, Nat.mod_lt _ hr⟩, hper i]
    congr 1
    exact Fin.ext hmod

-- Count of fixed colored `r`-tuples of sum `n` under shift `j` with `r / gcd(j, r) = k`.
private theorem card_fixed_colored_tuples (μ : ℕ → ℕ) {r n j : ℕ} (hr : 0 < r) :
    let X : Finset (Fin r → ℕ × ℕ) :=
      ((Finset.Nat.antidiagonalTuple r n).filter fun c => ∀ i, 0 < c i).biUnion fun c =>
        (Fintype.piFinset fun i => Finset.range (μ (c i))).image fun col =>
          fun i => (c i, col i)
    let k := r / Nat.gcd j r
    ((X.filter (fun w => ∀ i : Fin r, w ⟨(i.val + j) % r, Nat.mod_lt _ hr⟩ = w i)).card : ℚ) =
      if k ∣ n then PowerSeries.coeff (n / k) (partSeries μ ^ (r / k)) else 0 := by
  classical
  intro X k
  set d := Nat.gcd j r
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right j hr
  have hd_dvd_r : d ∣ r := Nat.gcd_dvd_right j r
  have hkd : k * d = r := Nat.div_mul_cancel hd_dvd_r
  have hkpos : 0 < k := by nlinarith
  have hrk : r / k = d := by rw [← hkd, Nat.mul_div_cancel_left d hkpos]
  rw [hrk]
  have hmemX (w : Fin r → ℕ × ℕ) : w ∈ X ↔
      (∑ i : Fin r, (w i).1 = n) ∧ (∀ i : Fin r, 0 < (w i).1) ∧
        (∀ i : Fin r, (w i).2 < μ (w i).1) := by
    simp only [X, Finset.mem_biUnion, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
      Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · rintro ⟨c, ⟨hsum, hpos⟩, col, hcol, rfl⟩
      exact ⟨hsum, hpos, hcol⟩
    · rintro ⟨hsum, hpos, hcol⟩
      exact ⟨fun i => (w i).1, ⟨hsum, hpos⟩, fun i => (w i).2, hcol, by funext i; exact Prod.eta _⟩
  -- For any periodic `w` with period `d`, `∑_{i < r} (w i).1 = k * ∑_{t < d} (w t).1`.
  have hsum_per (w : Fin r → ℕ × ℕ)
      (hper : ∀ i : Fin r, w i = w ⟨i.val % d,
        lt_of_lt_of_le (Nat.mod_lt _ hdpos) (Nat.le_of_dvd hr hd_dvd_r)⟩) :
      ∑ i : Fin r, (w i).1 =
        k * ∑ t : Fin d, (w ⟨t.val, lt_of_lt_of_le t.isLt (Nat.le_of_dvd hr hd_dvd_r)⟩).1 := by
    let e : Fin k × Fin d ≃ Fin r :=
      { toFun := fun p => ⟨p.1.val * d + p.2.val, by
          have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith⟩
        invFun := fun i => (⟨i.val / d, by
          have := i.isLt; exact Nat.div_lt_of_lt_mul (by nlinarith)⟩,
          ⟨i.val % d, Nat.mod_lt _ hdpos⟩)
        left_inv := by
          rintro ⟨a, b⟩
          ext
          · dsimp only
            rw [mul_comm a.val d, Nat.mul_add_div hdpos, Nat.div_eq_of_lt b.isLt, add_zero]
          · simp [Nat.mod_eq_of_lt b.isLt]
        right_inv := by
          intro i
          ext
          dsimp only
          rw [mul_comm, Nat.div_add_mod] }
    rw [← Fintype.sum_equiv e (fun p => (w (e p)).1) (fun i => (w i).1) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hinner (a : Fin k) (b : Fin d) :
        (w (e (a, b))).1 =
          (w ⟨b.val, lt_of_lt_of_le b.isLt (Nat.le_of_dvd hr hd_dvd_r)⟩).1 := by
      have h1 := hper (e (a, b))
      have h2 : (e (a, b)).val % d = b.val := by
        simp [e, Nat.mod_eq_of_lt b.isLt]
      rw [h1]
      congr 2
      exact Fin.ext h2
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  by_cases hkn : k ∣ n
  · rw [ite_eq_left hkn, coeff_pow_partSeries]
    -- Biject fixed `w ∈ X` with pairs `(c, col)` of length `d` and sum `n / k`.
    let Y := ((Finset.Nat.antidiagonalTuple d (n / k)).filter (fun c => ∀ t, 0 < c t)).sigma
      (fun c => Fintype.piFinset fun t => Finset.range (μ (c t)))
    have hYcard : (Y.card : ℚ) =
        ∑ c ∈ (Finset.Nat.antidiagonalTuple d (n / k)).filter (fun c => ∀ t, 0 < c t),
          ∏ t : Fin d, (μ (c t) : ℚ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.card_piFinset, Nat.cast_prod]
      simp [Finset.card_range]
    rw [← hYcard]
    congr 1
    refine Finset.card_bij
      (fun w _ => ⟨fun t : Fin d => (w ⟨t.val, lt_of_lt_of_le t.isLt
        (Nat.le_of_dvd hr hd_dvd_r)⟩).1,
        fun t : Fin d => (w ⟨t.val, lt_of_lt_of_le t.isLt
          (Nat.le_of_dvd hr hd_dvd_r)⟩).2⟩) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hwX, hfix⟩ := Finset.mem_filter.mp hw
      obtain ⟨hsum, hpos, hcol⟩ := (hmemX w).mp hwX
      have hper := (periodic_iff_gcd hr j w).mp hfix
      have hsumd := hsum_per w hper
      have hsd : ∑ t : Fin d, (w ⟨t.val, lt_of_lt_of_le t.isLt
            (Nat.le_of_dvd hr hd_dvd_r)⟩).1 = n / k := by
        rw [hsum] at hsumd
        exact Nat.eq_div_of_mul_eq_right hkpos.ne' hsumd.symm
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.Nat.mem_antidiagonalTuple.mpr hsd, fun t => hpos _⟩,
        Fintype.mem_piFinset.mpr fun t => Finset.mem_range.mpr (hcol _)⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hper₁ := (periodic_iff_gcd hr j w₁).mp (Finset.mem_filter.mp hw₁).2
      have hper₂ := (periodic_iff_gcd hr j w₂).mp (Finset.mem_filter.mp hw₂).2
      have h1 : ∀ t : Fin d, (w₁ ⟨t.val, lt_of_lt_of_le t.isLt
            (Nat.le_of_dvd hr hd_dvd_r)⟩).1 =
          (w₂ ⟨t.val, lt_of_lt_of_le t.isLt (Nat.le_of_dvd hr hd_dvd_r)⟩).1 :=
        congrFun (congrArg Sigma.fst heq)
      have h2 : ∀ t : Fin d, (w₁ ⟨t.val, lt_of_lt_of_le t.isLt
            (Nat.le_of_dvd hr hd_dvd_r)⟩).2 =
          (w₂ ⟨t.val, lt_of_lt_of_le t.isLt (Nat.le_of_dvd hr hd_dvd_r)⟩).2 := by
        have hheq := Sigma.mk.inj_iff.mp heq
        exact congrFun (eq_of_heq hheq.2)
      funext i
      rw [hper₁ i, hper₂ i]
      exact Prod.ext (h1 ⟨i.val % d, Nat.mod_lt _ hdpos⟩) (h2 ⟨i.val % d, Nat.mod_lt _ hdpos⟩)
    · rintro ⟨c, col⟩ hcc
      obtain ⟨hc, hcol⟩ := Finset.mem_sigma.mp hcc
      obtain ⟨hsum, hpos⟩ := Finset.mem_filter.mp hc
      rw [Finset.Nat.mem_antidiagonalTuple] at hsum
      rw [Fintype.mem_piFinset] at hcol
      let w : Fin r → ℕ × ℕ := fun i =>
        (c ⟨i.val % d, Nat.mod_lt _ hdpos⟩, col ⟨i.val % d, Nat.mod_lt _ hdpos⟩)
      have hper : ∀ i : Fin r, w i = w ⟨i.val % d,
          lt_of_lt_of_le (Nat.mod_lt _ hdpos) (Nat.le_of_dvd hr hd_dvd_r)⟩ := by
        intro i
        simp [w]
      have hsumw : ∑ i : Fin r, (w i).1 = n := by
        rw [hsum_per w hper]
        have heq : (∑ t : Fin d, (w ⟨t.val, lt_of_lt_of_le t.isLt
            (Nat.le_of_dvd hr hd_dvd_r)⟩).1) = ∑ t : Fin d, c t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp [w, Nat.mod_eq_of_lt t.isLt]
        rw [heq, hsum, Nat.mul_div_cancel' hkn]
      refine ⟨w, Finset.mem_filter.mpr ⟨(hmemX w).mpr
        ⟨hsumw, fun i => hpos _, fun i => Finset.mem_range.mp (hcol _)⟩,
        (periodic_iff_gcd hr j w).mpr hper⟩, ?_⟩
      refine Sigma.ext (funext fun t => by simp [w, Nat.mod_eq_of_lt t.isLt]) ?_
      exact heq_of_eq (funext fun t => by simp [w, Nat.mod_eq_of_lt t.isLt])
  · rw [ite_eq_right hkn]
    have hempty : X.filter (fun w => ∀ i : Fin r,
        w ⟨(i.val + j) % r, Nat.mod_lt _ hr⟩ = w i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hwX hfix
      have hsum := ((hmemX w).mp hwX).1
      have hper := (periodic_iff_gcd hr j w).mp hfix
      have hsd := hsum_per w hper
      exact hkn ⟨_, by rw [← hsum, hsd]⟩
    simp [hempty]

-- Coefficient of `x^m` in `(logSeriesMod m s).subst (partSeries μ)` as a finite sum.
private theorem coeff_logSeriesMod_subst (μ : ℕ → ℕ) (m s N : ℕ) :
    PowerSeries.coeff N ((logSeriesMod m s).subst (partSeries μ)) =
      ∑ t ∈ (Finset.Icc 1 N).filter (fun t => t % m = s % m),
        ((t : ℚ)⁻¹) * PowerSeries.coeff N (partSeries μ ^ t) := by
  classical
  have hg := PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_partSeries_zero μ)
  rw [PowerSeries.coeff_subst' hg]
  have hsub : Function.support
      (fun t : ℕ => PowerSeries.coeff t (logSeriesMod m s) •
        PowerSeries.coeff N (partSeries μ ^ t)) ⊆ (Finset.Icc 1 N : Set ℕ) := by
    intro t ht
    rw [Finset.coe_Icc, Set.mem_Icc]
    have hne := Function.mem_support.mp ht
    rw [coeff_logSeriesMod] at hne
    by_cases ht0 : t = 0
    · simp [ht0] at hne
    · by_cases hle : t ≤ N
      · exact ⟨Nat.pos_of_ne_zero ht0, hle⟩
      · simp [coeff_pow_partSeries_eq_zero_of_lt μ N t (by omega)] at hne
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht0 : t ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp ht).1
  rw [coeff_logSeriesMod, smul_eq_mul]
  by_cases hmod : t % m = s % m <;> simp [ht0, hmod]

-- General version of Theorem 3 (cyclic part) for arbitrary multiplicity `μ : ℕ → ℕ`.
private theorem cyclicCompositionCountMod_eq_sum_logSeriesMod_general (μ : ℕ → ℕ)
    {m q : ℕ} (hq : q < m) (n : ℕ) :
    (cyclicCompositionCountMod μ m q n : ℚ)
      = ∑ k ∈ n.divisors, ∑ s ∈ (Finset.range m).filter (fun s => k * s % m = q),
          ((Nat.totient k : ℚ) / k)
            * PowerSeries.coeff (n / k) ((logSeriesMod m s).subst (partSeries μ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cyclicCompositionCountMod]
  -- Split `cyclicCompositionCountMod` by length `r = k + 1 ∈ [1, n]`.
  let X (r : ℕ) : Finset (Fin r → ℕ × ℕ) :=
    ((Finset.Nat.antidiagonalTuple r n).filter fun c => ∀ i, 0 < c i).biUnion fun c =>
      (Fintype.piFinset fun i => Finset.range (μ (c i))).image fun col =>
        fun i => (c i, col i)
  let imgs (k : ℕ) : Finset (Cycle (ℕ × ℕ)) :=
    ((Finset.Nat.antidiagonalTuple (k + 1) n).filter fun c => ∀ i, 0 < c i).biUnion fun c =>
      (Fintype.piFinset fun i => Finset.range (μ (c i))).image fun col =>
        ((List.ofFn fun i => (c i, col i) : List (ℕ × ℕ)) : Cycle (ℕ × ℕ))
  have himgs_eq (k : ℕ) : imgs k = (X (k + 1)).image (fun w => (List.ofFn w : Cycle (ℕ × ℕ))) := by
    ext cyc
    simp only [imgs, X, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, col, hcol, rfl⟩
      exact ⟨fun i => (c i, col i), ⟨c, hc, col, hcol, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨c, hc, col, hcol, rfl⟩, rfl⟩
      exact ⟨c, hc, col, hcol, rfl⟩
  have hdisj : Set.PairwiseDisjoint
      (((Finset.range n).filter fun k => (k + 1) % m = q % m) : Set ℕ) imgs := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro cyc hc₁ hc₂
    rw [himgs_eq] at hc₁ hc₂
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨w₂, _, h2⟩ := Finset.mem_image.mp hc₂
    have hlen : (List.ofFn w₁ : Cycle (ℕ × ℕ)).length = (List.ofFn w₂ : Cycle (ℕ × ℕ)).length :=
      congrArg Cycle.length h2.symm
    simp only [Cycle.length_coe, List.length_ofFn] at hlen
    exact hne (by omega)
  have hcard_split : (cyclicCompositionCountMod μ m q n : ℚ) =
      ∑ r ∈ (Finset.Icc 1 n).filter (fun r => r % m = q),
        (((X r).image (fun w => (List.ofFn w : Cycle (ℕ × ℕ)))).card : ℚ) := by
    unfold cyclicCompositionCountMod
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hklt, hmod⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_range] at hklt
      rw [Nat.mod_eq_of_lt hq] at hmod
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmod⟩
    · intro k₁ _ k₂ _ h; omega
    · intro r hr
      obtain ⟨hrIcc, hmod⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hrIcc
      refine ⟨r - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rw [Nat.sub_add_cancel hr1, Nat.mod_eq_of_lt hq, hmod]
    · intro k _
      rw [himgs_eq]
  -- Apply Burnside's lemma to each `r ∈ [1, n]`.
  have hburn_term (r : ℕ) (hr : 0 < r) :
      (((X r).image (fun w => (List.ofFn w : Cycle (ℕ × ℕ)))).card : ℚ) =
        ∑ k ∈ r.divisors, if k ∣ n then
          ((Nat.totient k : ℚ) / r) * PowerSeries.coeff (n / k) (partSeries μ ^ (r / k))
        else 0 := by
    have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hrot (j : ℕ) (w : Fin r → ℕ × ℕ) (hw : w ∈ X r) :
        (fun i : Fin r => w ⟨(i.val + j) % r, Nat.mod_lt _ hr⟩) ∈ X r := by
      simp only [X, Finset.mem_biUnion, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
        Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range] at hw ⊢
      obtain ⟨c, ⟨hsum, hpos⟩, col, hcol, rfl⟩ := hw
      let e : Fin r ≃ Fin r :=
        { toFun := fun i => ⟨(i.val + j) % r, Nat.mod_lt _ hr⟩
          invFun := fun i => ⟨(i.val + (r - j % r)) % r, Nat.mod_lt _ hr⟩
          left_inv := fun i => by
            ext
            dsimp only
            have hj : j % r < r := Nat.mod_lt _ hr
            rw [Nat.mod_add_mod, add_assoc, Nat.add_mod i.val,
              show (j + (r - j % r)) % r = (j % r + (r - j % r)) % r by
                rw [Nat.mod_add_mod],
              show j % r + (r - j % r) = r by omega, Nat.mod_self, add_zero,
              Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
          right_inv := fun i => by
            ext
            dsimp only
            have hj : j % r < r := Nat.mod_lt _ hr
            rw [Nat.mod_add_mod, add_assoc, Nat.add_mod i.val,
              show (r - j % r + j) % r = ((r - j % r) + j % r) % r by
                rw [Nat.add_mod_mod],
              show r - j % r + j % r = r by omega, Nat.mod_self, add_zero,
              Nat.mod_mod, Nat.mod_eq_of_lt i.isLt] }
      refine ⟨fun i => c (e i), ⟨?_, fun i => hpos (e i)⟩,
        fun i => col (e i), fun i => hcol (e i), ?_⟩
      · rw [Fintype.sum_equiv e (fun i => c (e i)) c (fun _ => rfl)]
        exact hsum
      · funext i
        rfl
    have hb := congrArg (Nat.cast (R := ℚ)) (burnside_cyclic_card hr (X r) hrot)
    simp only [Nat.cast_mul, Nat.cast_sum] at hb
    have hfib : (∑ j ∈ Finset.range r,
          (((X r).filter (fun w => ∀ i : Fin r,
            w ⟨(i.val + j) % r, Nat.mod_lt _ hr⟩ = w i)).card : ℚ)) =
        ∑ k ∈ r.divisors, ∑ j ∈ (Finset.range r).filter (fun j => r / Nat.gcd j r = k),
          (((X r).filter (fun w => ∀ i : Fin r,
            w ⟨(i.val + j) % r, Nat.mod_lt _ hr⟩ = w i)).card : ℚ) := by
      rw [Finset.sum_fiberwise_of_maps_to]
      intro j _
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right j r), hr.ne'⟩
    rw [hfib] at hb
    have hinner (k : ℕ) (hk : k ∈ r.divisors) :
        (∑ j ∈ (Finset.range r).filter (fun j => r / Nat.gcd j r = k),
          (((X r).filter (fun w => ∀ i : Fin r,
            w ⟨(i.val + j) % r, Nat.mod_lt _ hr⟩ = w i)).card : ℚ)) =
          if k ∣ n then
            (Nat.totient k : ℚ) * PowerSeries.coeff (n / k) (partSeries μ ^ (r / k))
          else 0 := by
      have hcongr : ∑ j ∈ (Finset.range r).filter (fun j => r / Nat.gcd j r = k),
            (((X r).filter (fun w => ∀ i : Fin r,
              w ⟨(i.val + j) % r, Nat.mod_lt _ hr⟩ = w i)).card : ℚ) =
          ∑ j ∈ (Finset.range r).filter (fun j => r / Nat.gcd j r = k),
            (if k ∣ n then PowerSeries.coeff (n / k) (partSeries μ ^ (r / k)) else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : r / Nat.gcd j r = k := (Finset.mem_filter.mp hj).2
        have hfix := card_fixed_colored_tuples μ (r := r) (n := n) (j := j) hr
        simpa only [hjk] using hfix
      rw [hcongr, Finset.sum_const, nsmul_eq_mul,
        card_range_div_gcd_eq hr (Nat.mem_divisors.mp hk).1]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hinner] at hb
    rw [← eq_div_iff hrQ] at hb
    rw [hb, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hcard_split]
  rw [Finset.sum_congr rfl fun r hr =>
    hburn_term r (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1]
  -- Swap the sums over `r` and `k`, setting `r = k * t`.
  have hrhs : ∑ k ∈ n.divisors, ∑ s ∈ (Finset.range m).filter (fun s => k * s % m = q),
        ((Nat.totient k : ℚ) / k) *
          PowerSeries.coeff (n / k) ((logSeriesMod m s).subst (partSeries μ)) =
      ∑ k ∈ n.divisors, ∑ t ∈ (Finset.Icc 1 (n / k)).filter (fun t => k * t % m = q),
        ((Nat.totient k : ℚ) / (k * t : ℕ)) *
          PowerSeries.coeff (n / k) (partSeries μ ^ t) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [coeff_logSeriesMod_subst, Finset.mul_sum]
    have hfib : ∑ t ∈ (Finset.Icc 1 (n / k)).filter (fun t => k * t % m = q),
          ((Nat.totient k : ℚ) / (k * t : ℕ)) *
            PowerSeries.coeff (n / k) (partSeries μ ^ t) =
        ∑ s ∈ (Finset.range m).filter (fun s => k * s % m = q),
          ∑ t ∈ ((Finset.Icc 1 (n / k)).filter (fun t => k * t % m = q)).filter
            (fun t => t % m = s),
            ((Nat.totient k : ℚ) / (k * t : ℕ)) *
              PowerSeries.coeff (n / k) (partSeries μ ^ t) := by
      rw [Finset.sum_fiberwise_of_maps_to]
      intro t ht
      have hkt := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt t (by omega)), ?_⟩
      rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hfib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hslt : s < m := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hks : k * s % m = q := (Finset.mem_filter.mp hs).2
    have hset : ((Finset.Icc 1 (n / k)).filter (fun t => k * t % m = q)).filter
        (fun t => t % m = s) = (Finset.Icc 1 (n / k)).filter (fun t => t % m = s % m) := by
      ext t
      simp only [Finset.mem_filter, Nat.mod_eq_of_lt hslt]
      constructor
      · rintro ⟨⟨ht, _⟩, htm⟩; exact ⟨ht, htm⟩
      · rintro ⟨ht, htm⟩
        refine ⟨⟨ht, ?_⟩, htm⟩
        rw [Nat.mul_mod, htm, ← Nat.mod_eq_of_lt hslt, ← Nat.mul_mod, hks]
    rw [hset]
    refine Finset.sum_congr rfl fun t _ => ?_
    push_cast
    ring
  rw [hrhs]
  -- Now match both double sums via the bijection `(r, k) ↔ (k, r / k)`.
  let A := ((Finset.Icc 1 n).filter (fun r => r % m = q)).sigma
    (fun r => r.divisors.filter (fun k => k ∣ n))
  let B := n.divisors.sigma
    (fun k => (Finset.Icc 1 (n / k)).filter (fun t => k * t % m = q))
  have hLHS : ∑ r ∈ (Finset.Icc 1 n).filter (fun r => r % m = q),
        ∑ k ∈ r.divisors, (if k ∣ n then
          ((Nat.totient k : ℚ) / r) * PowerSeries.coeff (n / k) (partSeries μ ^ (r / k))
        else 0) =
      ∑ p ∈ A, ((Nat.totient p.2 : ℚ) / p.1) *
        PowerSeries.coeff (n / p.2) (partSeries μ ^ (p.1 / p.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_filter]
  have hRHS : ∑ k ∈ n.divisors, ∑ t ∈ (Finset.Icc 1 (n / k)).filter (fun t => k * t % m = q),
        ((Nat.totient k : ℚ) / (k * t : ℕ)) *
          PowerSeries.coeff (n / k) (partSeries μ ^ t) =
      ∑ p ∈ B, ((Nat.totient p.1 : ℚ) / (p.1 * p.2 : ℕ)) *
        PowerSeries.coeff (n / p.1) (partSeries μ ^ p.2) := by
    rw [Finset.sum_sigma]
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨r, k⟩ hp
    obtain ⟨hr, hk⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hrIcc, hrmod⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hrIcc
    obtain ⟨hkr, hkn⟩ := Finset.mem_filter.mp hk
    have hrpos : 0 < r := hr1
    have hkdvd : k ∣ r := (Nat.mem_divisors.mp hkr).1
    have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkdvd hrpos
    have hmul : k * (r / k) = r := Nat.mul_div_cancel' hkdvd
    refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hkn, hn.ne'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · exact Nat.div_pos (Nat.le_of_dvd hrpos hkdvd) hkpos
    · exact Nat.div_le_div_right hrn
    · rw [hmul, hrmod]
  · rintro ⟨r₁, k₁⟩ hp₁ ⟨r₂, k₂⟩ hp₂ heq
    have hkEq : k₁ = k₂ := congrArg Sigma.fst heq
    have htEq : r₁ / k₁ = r₂ / k₂ := by
      have := Sigma.mk.inj_iff.mp heq
      exact eq_of_heq this.2
    have hkdvd₁ : k₁ ∣ r₁ := (Nat.mem_divisors.mp (Finset.mem_filter.mp
      (Finset.mem_sigma.mp hp₁).2).1).1
    have hkdvd₂ : k₂ ∣ r₂ := (Nat.mem_divisors.mp (Finset.mem_filter.mp
      (Finset.mem_sigma.mp hp₂).2).1).1
    have hrEq : r₁ = r₂ := by
      rw [← Nat.mul_div_cancel' hkdvd₁, ← Nat.mul_div_cancel' hkdvd₂, htEq, hkEq]
    subst hrEq; subst hkEq; rfl
  · rintro ⟨k, t⟩ hp
    obtain ⟨hk, ht⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hkn, _⟩ := Nat.mem_divisors.mp hk
    obtain ⟨htIcc, hktmod⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht1, htn⟩ := Finset.mem_Icc.mp htIcc
    have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkn hn
    have hkt_le : k * t ≤ n := by
      calc k * t ≤ k * (n / k) := Nat.mul_le_mul_left k htn
        _ = n := Nat.mul_div_cancel' hkn
    refine ⟨⟨k * t, k⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hkt_le⟩, hktmod⟩,
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right k t, by nlinarith⟩, hkn⟩⟩, ?_⟩
    simp [Nat.mul_div_cancel_left t hkpos]
  · rintro ⟨r, k⟩ hp
    have hkdvd : k ∣ r := (Nat.mem_divisors.mp (Finset.mem_filter.mp
      (Finset.mem_sigma.mp hp).2).1).1
    simp [Nat.mul_div_cancel' hkdvd]

/-- Theorem 3 (cyclic compositions), coefficient of `xⁿ` in
`h^A_{m,q}(x) = ∑_{k ≥ 1} ∑_{0 ≤ s < m, ks ≡ q (mod m)} (φ(k)/k) L_{m,s}(j^A(x^k))`:
since `L_{m,s}(j^A(x^k))` is `L_{m,s}(j^A(x))` with `x` replaced by `x^k`, its `xⁿ`
coefficient is the `x^{n/k}` coefficient of `L_{m,s}(j^A(x))` when `k ∣ n` and `0` otherwise.
Holds for every `n` (both sides vanish at `n = 0`).

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 3 (`jis-2024-24.3.6-thm-3`). -/
public theorem cyclicCompositionCountMod_eq_sum_logSeriesMod (A : Set ℕ)
    [DecidablePred (· ∈ A)] {m q : ℕ} (hq : q < m) (n : ℕ) :
    (cyclicCompositionCountMod (setMultiplicity A) m q n : ℚ)
      = ∑ k ∈ n.divisors, ∑ s ∈ (Finset.range m).filter (fun s => k * s % m = q),
          ((Nat.totient k : ℚ) / k)
            * PowerSeries.coeff (n / k)
                ((logSeriesMod m s).subst (partSeries (setMultiplicity A))) :=
  cyclicCompositionCountMod_eq_sum_logSeriesMod_general (setMultiplicity A) hq n

/-- Corollary 6 (cyclic part), coefficient of `xⁿ` in
`h^A_{2,0} = (1/2)∑_{k ≥ 1} (φ(k)/k) log (1/(1 - j^A(x^k)²))
  + (1/2)∑_{r ≥ 1} (φ(2r)/(2r)) log ((1 + j^A(x^{2r}))/(1 - j^A(x^{2r})))` and
`h^A_{2,1} = (1/2)∑_{r ≥ 0} (φ(2r+1)/(2r+1)) log ((1 + j^A(x^{2r+1}))/(1 - j^A(x^{2r+1})))`,
writing `log (1/(1 - y²)) = 2 L_{2,0}(y)` and `log ((1 + y)/(1 - y)) = 2 L_{2,1}(y)` and
extracting the `xⁿ` coefficient of a series in `x^k` as in
`cyclicCompositionCountMod_eq_sum_logSeriesMod`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Corollary 6 (`jis-2024-24.3.6-cor-6`). -/
public theorem cyclicCompositionCountMod_two_eq_sum (A : Set ℕ)
    [DecidablePred (· ∈ A)] (n : ℕ) :
    (cyclicCompositionCountMod (setMultiplicity A) 2 0 n : ℚ)
        = (1 / 2 : ℚ) * ∑ k ∈ n.divisors, ((Nat.totient k : ℚ) / k)
            * (2 * PowerSeries.coeff (n / k)
                ((logSeriesMod 2 0).subst (partSeries (setMultiplicity A))))
          + (1 / 2 : ℚ) * ∑ k ∈ n.divisors.filter Even, ((Nat.totient k : ℚ) / k)
            * (2 * PowerSeries.coeff (n / k)
                ((logSeriesMod 2 1).subst (partSeries (setMultiplicity A)))) ∧
      (cyclicCompositionCountMod (setMultiplicity A) 2 1 n : ℚ)
        = (1 / 2 : ℚ) * ∑ k ∈ n.divisors.filter Odd, ((Nat.totient k : ℚ) / k)
            * (2 * PowerSeries.coeff (n / k)
                ((logSeriesMod 2 1).subst (partSeries (setMultiplicity A)))) := by
  have hrange2 : Finset.range 2 = {0, 1} := by decide
  constructor
  · rw [cyclicCompositionCountMod_eq_sum_logSeriesMod A (m := 2) (q := 0) (by decide) n]
    simp_rw [hrange2, Finset.sum_filter, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp only [mul_zero, Nat.zero_mod, ↓reduceIte, mul_one, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have heven : k % 2 = 0 ↔ Even k := Nat.even_iff.symm
      simp only [heven]
      split_ifs <;> ring
  · rw [cyclicCompositionCountMod_eq_sum_logSeriesMod A (m := 2) (q := 1) (by decide) n]
    simp_rw [hrange2, Finset.sum_filter, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp only [mul_zero, Nat.zero_mod, zero_ne_one, ↓reduceIte, zero_add, mul_one]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hodd : k % 2 = 1 ↔ Odd k := Nat.odd_iff.symm
    simp only [hodd]
    split_ifs <;> ring

/-! ### Section 3: Odd-part compositions (Theorem 13) -/

private theorem card_antidiagonalTuple_succ (r k : ℕ) :
    (Finset.Nat.antidiagonalTuple (r + 1) k).card = (k + r).choose r := by
  induction r generalizing k with
  | zero => simp [Finset.Nat.antidiagonalTuple_one]
  | succ r ih =>
    have hcard : (Finset.Nat.antidiagonalTuple (r + 2) k).card =
        ∑ m ∈ Finset.range (k + 1), (Finset.Nat.antidiagonalTuple (r + 1) m).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun v _ => ⟨∑ i : Fin (r + 1), v i.succ, fun i => v i.succ⟩) ?_ ?_ ?_
      · intro v hv
        rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hv
        refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
          Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hv₁ hv₂
        have htail : (fun i : Fin (r + 1) => v₁ i.succ) = (fun i => v₂ i.succ) :=
          eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        have hsum_eq : ∑ i : Fin (r + 1), v₁ i.succ = ∑ i : Fin (r + 1), v₂ i.succ :=
          congrArg Sigma.fst heq
        funext i
        cases i using Fin.cases with
        | zero => omega
        | succ j => exact congrFun htail j
      · rintro ⟨m, u⟩ hmu
        obtain ⟨hm, hu⟩ := Finset.mem_sigma.mp hmu
        rw [Finset.mem_range] at hm
        rw [Finset.Nat.mem_antidiagonalTuple] at hu
        dsimp only at hm hu
        let v : Fin (r + 2) → ℕ := Fin.cons (k - m) u
        refine ⟨v, Finset.Nat.mem_antidiagonalTuple.mpr ?_, ?_⟩
        · rw [Fin.sum_univ_succ]
          simp only [v, Fin.cons_zero, Fin.cons_succ, hu]
          omega
        · refine Sigma.ext (by simp [v, hu]) ?_
          exact heq_of_eq (funext fun i => by simp [v])
    rw [hcard]
    simp_rw [ih]
    clear hcard
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, ihk,
        show k + 1 + (r + 1) = (k + (r + 1)) + 1 by omega,
        show k + 1 + r = k + (r + 1) by omega,
        Nat.choose_succ_succ, add_comm]

private theorem coeff_pow_partSeries_odd {r n : ℕ} (hr : 0 < r) :
    PowerSeries.coeff n (partSeries (setMultiplicity {a | Odd a}) ^ r) =
      if r ≤ n ∧ Even (n - r) then
        ((n - (n - r) / 2 - 1).choose ((n - r) / 2) : ℚ)
      else 0 := by
  classical
  rw [coeff_pow_partSeries]
  have hsum_eq :
      (∑ v ∈ (Finset.Nat.antidiagonalTuple r n).filter (fun v => ∀ i, 0 < v i),
        ∏ i : Fin r, (setMultiplicity {a | Odd a} (v i) : ℚ)) =
      (((Finset.Nat.antidiagonalTuple r n).filter (fun v => ∀ i, Odd (v i))).card : ℚ) := by
    have hprod (v : Fin r → ℕ) :
        (∏ i : Fin r, (setMultiplicity {a | Odd a} (v i) : ℚ)) =
          if ∀ i, Odd (v i) then 1 else 0 := by
      by_cases h : ∀ i, Odd (v i)
      · rw [ite_eq_left h]
        refine Finset.prod_eq_one fun i _ => ?_
        simp [setMultiplicity_eq_ite, h i]
      · rw [ite_eq_right h]
        obtain ⟨i, hi⟩ := not_forall.mp h
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [setMultiplicity_eq_ite, hi]
    simp_rw [hprod]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hv, _⟩, hodd⟩; exact ⟨hv, hodd⟩
    · rintro ⟨hv, hodd⟩
      exact ⟨⟨hv, fun i => by obtain ⟨a, ha⟩ := hodd i; omega⟩, hodd⟩
  rw [hsum_eq]
  by_cases hcond : r ≤ n ∧ Even (n - r)
  · rw [ite_eq_left hcond]
    obtain ⟨hrn, ⟨k, hk⟩⟩ := hcond
    have hk_eq : (n - r) / 2 = k := by omega
    rw [hk_eq]
    have hcard :
        ((Finset.Nat.antidiagonalTuple r n).filter (fun v => ∀ i, Odd (v i))).card =
          (Finset.Nat.antidiagonalTuple r k).card := by
      refine Finset.card_bij (fun v _ i => (v i - 1) / 2) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hsum, hodd⟩ := Finset.mem_filter.mp hv
        rw [Finset.Nat.mem_antidiagonalTuple] at hsum ⊢
        have h2 : ∀ i, 2 * ((v i - 1) / 2) + 1 = v i := by
          intro i; obtain ⟨a, ha⟩ := hodd i; omega
        have htot : 2 * (∑ i : Fin r, (v i - 1) / 2) + r = n := by
          calc
            2 * (∑ i : Fin r, (v i - 1) / 2) + r
                = ∑ i : Fin r, (2 * ((v i - 1) / 2) + 1) := by
                  rw [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
                    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            _ = ∑ i : Fin r, v i := Finset.sum_congr rfl fun i _ => h2 i
            _ = n := hsum
        omega
      · intro v₁ hv₁ v₂ hv₂ heq
        have hodd₁ := (Finset.mem_filter.mp hv₁).2
        have hodd₂ := (Finset.mem_filter.mp hv₂).2
        funext i
        have hi := congrFun heq i
        obtain ⟨a₁, ha₁⟩ := hodd₁ i
        obtain ⟨a₂, ha₂⟩ := hodd₂ i
        omega
      · intro a ha
        rw [Finset.Nat.mem_antidiagonalTuple] at ha
        refine ⟨fun i => 2 * a i + 1, Finset.mem_filter.mpr
          ⟨Finset.Nat.mem_antidiagonalTuple.mpr ?_, fun i => ⟨a i, rfl⟩⟩, ?_⟩
        · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          omega
        · funext i; dsimp only; omega
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [hcard, card_antidiagonalTuple_succ]
    congr 1
    have hnk : k + r' = n - k - 1 := by omega
    rw [hnk, ← Nat.choose_symm (by omega : k ≤ n - k - 1)]
    congr 1
    omega
  · rw [ite_eq_right hcond]
    have hempty : (Finset.Nat.antidiagonalTuple r n).filter (fun v => ∀ i, Odd (v i)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v hv hodd
      rw [Finset.Nat.mem_antidiagonalTuple] at hv
      have hsum_ge : r ≤ ∑ i : Fin r, v i := by
        calc
          r = ∑ _ : Fin r, 1 := by simp
          _ ≤ ∑ i : Fin r, v i := Finset.sum_le_sum fun i _ => by
            obtain ⟨a, ha⟩ := hodd i; omega
      have heven : Even (n - r) := by
        have h2 : ∀ i, 2 * ((v i - 1) / 2) + 1 = v i := by
          intro i; obtain ⟨a, ha⟩ := hodd i; omega
        refine ⟨∑ i : Fin r, (v i - 1) / 2, ?_⟩
        have htot : 2 * (∑ i : Fin r, (v i - 1) / 2) + r = n := by
          calc
            2 * (∑ i : Fin r, (v i - 1) / 2) + r
                = ∑ i : Fin r, (2 * ((v i - 1) / 2) + 1) := by
                  rw [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
                    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            _ = ∑ i : Fin r, v i := Finset.sum_congr rfl fun i _ => h2 i
            _ = n := hv
        omega
      exact hcond ⟨hv ▸ hsum_ge, heven⟩
    simp [hempty]

open Classical in
private theorem compositionCountMod_odd_eq_sum {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    compositionCountMod (setMultiplicity {a | Odd a}) m q n =
      ∑ k ∈ (Finset.range n).filter (fun k => k ∈ compositionHalfIndexSet m n q),
        (n - k - 1).choose k := by
  have hQ : (compositionCountMod (setMultiplicity {a | Odd a}) m q n : ℚ) =
      ∑ k ∈ (Finset.range n).filter (fun k => k ∈ compositionHalfIndexSet m n q),
        ((n - k - 1).choose k : ℚ) := by
    rw [compositionCountMod_eq_sum_coeff_pow]
    have hzero : PowerSeries.coeff n (partSeries (setMultiplicity {a | Odd a}) ^ 0) = 0 := by
      simp [hn.ne']
    have hsplit : ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r % m = q % m),
          PowerSeries.coeff n (partSeries (setMultiplicity {a | Odd a}) ^ r) =
        ∑ r ∈ (Finset.Icc 1 n).filter (fun r => r % m = q ∧ Even (n - r)),
          ((n - (n - r) / 2 - 1).choose ((n - r) / 2) : ℚ) := by
      rw [← Finset.sum_filter_of_ne (p := fun r => 0 < r ∧ Even (n - r))]
      · refine Finset.sum_congr ?_ fun r hr => ?_
        · ext r
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.mod_eq_of_lt hq]
          constructor
          · rintro ⟨⟨hlt, hmod⟩, hpos, hev⟩; exact ⟨⟨hpos, by omega⟩, hmod, hev⟩
          · rintro ⟨⟨hpos, hle⟩, hmod, hev⟩; exact ⟨⟨by omega, hmod⟩, hpos, hev⟩
        · have hr1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
          have hrn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
          have hev := (Finset.mem_filter.mp hr).2.2
          rw [coeff_pow_partSeries_odd hr1, ite_eq_left ⟨hrn, hev⟩]
      · intro r hr hne
        have hrle : r ≤ n := by have := Finset.mem_range.mp (Finset.mem_filter.mp hr).1; omega
        by_cases hr0 : r = 0
        · subst hr0; exact absurd hzero hne
        · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
          rw [coeff_pow_partSeries_odd hrpos] at hne
          by_cases hev : Even (n - r)
          · exact ⟨hrpos, hev⟩
          · simp [hev] at hne
    rw [hsplit]
    refine Finset.sum_bij (fun r _ => (n - r) / 2) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hrIcc, hrmod, hev⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hrIcc
      obtain ⟨k, hk⟩ := hev
      have hk_eq : (n - r) / 2 = k := by omega
      rw [hk_eq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        mem_compositionHalfIndexSet.mpr ⟨?_, by omega⟩⟩
      rw [Int.modEq_iff_dvd]
      have hdvd : (m : ℤ) ∣ (r : ℤ) - (q : ℤ) := by
        rw [← Int.modEq_iff_dvd]
        exact_mod_cast (show q ≡ r [MOD m] by rw [Nat.ModEq, hrmod, Nat.mod_eq_of_lt hq])
      have hsub : (n : ℤ) - (q : ℤ) - 2 * (k : ℤ) = (r : ℤ) - (q : ℤ) := by omega
      rwa [hsub]
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 := (Finset.mem_filter.mp hr₁).2.2
      have h2 := (Finset.mem_filter.mp hr₂).2.2
      have hr1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1).2
      have hr2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).2
      obtain ⟨k₁, hk₁⟩ := h1
      obtain ⟨k₂, hk₂⟩ := h2
      omega
    · intro k hk
      obtain ⟨_, hkmem⟩ := Finset.mem_filter.mp hk
      obtain ⟨hmod, h2k⟩ := mem_compositionHalfIndexSet.mp hkmem
      refine ⟨n - 2 * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ?_, ⟨k, by omega⟩⟩, by omega⟩
      have hdvd : (m : ℤ) ∣ ((n - 2 * k : ℕ) : ℤ) - (q : ℤ) := by
        have h1 := Int.modEq_iff_dvd.mp hmod
        have hsub : ((n - 2 * k : ℕ) : ℤ) - (q : ℤ) = (n : ℤ) - (q : ℤ) - 2 * (k : ℤ) := by omega
        rwa [hsub]
      have hmodN : (n - 2 * k) ≡ q [MOD m] := by
        have := Int.modEq_iff_dvd.mpr hdvd
        exact_mod_cast this.symm
      rw [Nat.ModEq, Nat.mod_eq_of_lt hq] at hmodN
      exact hmodN
    · intro r _; rfl
  exact_mod_cast hQ

open Classical in
private theorem circularCompositionCountMod_odd_eq_sum {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    (circularCompositionCountMod (setMultiplicity {a | Odd a}) m q n : ℚ) =
      ∑ k ∈ (Finset.range n).filter (fun k => k ∈ compositionHalfIndexSet m n q),
        ((n : ℚ) / (n - k : ℕ)) * ((n - k).choose k : ℚ) := by
  rw [circularCompositionCountMod_eq_sum_coeff_pow _ m q hn]
  have hsplit : ∑ r ∈ (Finset.Icc 1 n).filter (fun r => r % m = q % m),
        ((n : ℚ) / r) * PowerSeries.coeff n (partSeries (setMultiplicity {a | Odd a}) ^ r) =
      ∑ r ∈ (Finset.Icc 1 n).filter (fun r => r % m = q ∧ Even (n - r)),
        ((n : ℚ) / r) * ((n - (n - r) / 2 - 1).choose ((n - r) / 2) : ℚ) := by
    rw [← Finset.sum_filter_of_ne (p := fun r => Even (n - r))]
    · refine Finset.sum_congr ?_ fun r hr => ?_
      · ext r
        simp only [Finset.mem_filter, Nat.mod_eq_of_lt hq]
        tauto
      · have hr1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
        have hrn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
        have hev := (Finset.mem_filter.mp hr).2.2
        rw [coeff_pow_partSeries_odd hr1, ite_eq_left ⟨hrn, hev⟩]
    · intro r hr hne
      have hr1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      rw [coeff_pow_partSeries_odd hr1] at hne
      by_cases hev : Even (n - r)
      · exact hev
      · simp [hev] at hne
  rw [hsplit]
  refine Finset.sum_bij (fun r _ => (n - r) / 2) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hrIcc, hrmod, hev⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hrIcc
    obtain ⟨k, hk⟩ := hev
    have hk_eq : (n - r) / 2 = k := by omega
    rw [hk_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      mem_compositionHalfIndexSet.mpr ⟨?_, by omega⟩⟩
    rw [Int.modEq_iff_dvd]
    have hdvd : (m : ℤ) ∣ (r : ℤ) - (q : ℤ) := by
      rw [← Int.modEq_iff_dvd]
      exact_mod_cast (show q ≡ r [MOD m] by rw [Nat.ModEq, hrmod, Nat.mod_eq_of_lt hq])
    have hsub : (n : ℤ) - (q : ℤ) - 2 * (k : ℤ) = (r : ℤ) - (q : ℤ) := by omega
    rwa [hsub]
  · intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨k₁, hk₁⟩ := (Finset.mem_filter.mp hr₁).2.2
    obtain ⟨k₂, hk₂⟩ := (Finset.mem_filter.mp hr₂).2.2
    have hr1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1).2
    have hr2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).2
    omega
  · intro k hk
    obtain ⟨_, hkmem⟩ := Finset.mem_filter.mp hk
    obtain ⟨hmod, h2k⟩ := mem_compositionHalfIndexSet.mp hkmem
    refine ⟨n - 2 * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      ?_, ⟨k, by omega⟩⟩, by omega⟩
    have hdvd : (m : ℤ) ∣ ((n - 2 * k : ℕ) : ℤ) - (q : ℤ) := by
      have h1 := Int.modEq_iff_dvd.mp hmod
      have hsub : ((n - 2 * k : ℕ) : ℤ) - (q : ℤ) = (n : ℤ) - (q : ℤ) - 2 * (k : ℤ) := by omega
      rwa [hsub]
    have hmodN : (n - 2 * k) ≡ q [MOD m] := by
      have := Int.modEq_iff_dvd.mpr hdvd
      exact_mod_cast this.symm
    rw [Nat.ModEq, Nat.mod_eq_of_lt hq] at hmodN
    exact hmodN
  · intro r hr
    obtain ⟨hrIcc, _, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hrIcc
    have hk_eq : (n - r) / 2 = k := by omega
    rw [hk_eq]
    -- Show `(n / r) * C(n - k - 1, k) = (n / (n - k)) * C(n - k, k)`.
    have hr_eq : r = n - 2 * k := by omega
    have hnk_pos : (n - k : ℕ) ≠ 0 := by omega
    have hr_pos : r ≠ 0 := by omega
    have hbinom : (n - k) * (n - k - 1).choose k = r * (n - k).choose k := by
      have h2 := Nat.choose_mul_succ_eq (n - k - 1) k
      rw [show n - k - 1 + 1 = n - k by omega, show n - k - k = r by omega] at h2
      linarith
    have hbinomQ : ((n - k : ℕ) : ℚ) * ((n - k - 1).choose k : ℚ) =
        (r : ℚ) * ((n - k).choose k : ℚ) := by exact_mod_cast hbinom
    have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos
    have hnkQ : ((n - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hnk_pos
    field_simp
    linear_combination hbinomQ

-- Explicit binomial expansion of the Fibonacci polynomial `𝓕_n(z)`.
private theorem aeval_fibPoly (z : ℂ) (n : ℕ) :
    Polynomial.aeval z (generalizedFibonacciPolynomial 0 1 Polynomial.X 1 n) =
      ∑ k ∈ (Finset.range n).filter (fun k => 2 * k < n),
        ((n - k - 1).choose k : ℂ) * z ^ (n - 1 - 2 * k) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [generalizedFibonacciPolynomial_add_two, map_add, map_mul, map_mul, map_one, one_mul,
      Polynomial.aeval_X, ih0, ih1, Finset.mul_sum]
    -- Split `k = 0` and `k ≥ 1` on the RHS.
    let S (m : ℕ) := (Finset.range m).filter (fun k => 2 * k < m)
    have hS0 : 0 ∈ S (n + 2) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    have hS1_0 : 0 ∈ S (n + 1) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    have hshift : ∑ k ∈ S n, ((n - k - 1).choose k : ℂ) * z ^ (n - 1 - 2 * k) =
        ∑ k ∈ (S (n + 2)).erase 0,
          ((n - k).choose (k - 1) : ℂ) * z ^ (n + 1 - 2 * k) := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        obtain ⟨_, h2k⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩
      · intro a _ b _ h; omega
      · intro k hk
        obtain ⟨hk0, hkS⟩ := Finset.mem_erase.mp hk
        obtain ⟨_, h2k⟩ := Finset.mem_filter.mp hkS
        exact ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro k hk
        obtain ⟨_, h2k⟩ := Finset.mem_filter.mp hk
        congr 2
        omega
    have hmul : ∑ k ∈ S (n + 1),
          z * (((n + 1 - k - 1).choose k : ℂ) * z ^ (n + 1 - 1 - 2 * k)) =
        z ^ (n + 1) + ∑ k ∈ (S (n + 2)).erase 0,
          ((n - k).choose k : ℂ) * z ^ (n + 1 - 2 * k) := by
      rw [← Finset.add_sum_erase _ _ hS1_0]
      have hterm0 : z * (((n + 1 - 0 - 1).choose 0 : ℂ) * z ^ (n + 1 - 1 - 2 * 0)) =
          z ^ (n + 1) := by
        simp [pow_succ']
      rw [hterm0]
      congr 1
      have hcongr : ∑ k ∈ (S (n + 1)).erase 0,
            z * (((n + 1 - k - 1).choose k : ℂ) * z ^ (n + 1 - 1 - 2 * k)) =
          ∑ k ∈ (S (n + 1)).erase 0,
            ((n - k).choose k : ℂ) * z ^ (n + 1 - 2 * k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨_, h2k⟩ := Finset.mem_filter.mp (Finset.mem_erase.mp hk).2
        have hpow : z * z ^ (n + 1 - 1 - 2 * k) = z ^ (n + 1 - 2 * k) := by
          rw [← pow_succ']
          congr 1; omega
        rw [mul_left_comm, hpow, show n + 1 - k - 1 = n - k by omega]
      rw [hcongr]
      refine Finset.sum_subset ?_ ?_
      · intro k hk
        obtain ⟨hk0, hkS⟩ := Finset.mem_erase.mp hk
        obtain ⟨_, h2k⟩ := Finset.mem_filter.mp hkS
        exact Finset.mem_erase.mpr ⟨hk0, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩
      · intro k hk hnot
        obtain ⟨hk0, hkS⟩ := Finset.mem_erase.mp hk
        obtain ⟨_, h2k⟩ := Finset.mem_filter.mp hkS
        have hge : n + 1 ≤ 2 * k := by
          by_contra! hlt
          exact hnot (Finset.mem_erase.mpr ⟨hk0, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hlt⟩⟩)
        have hzero : (n - k).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hzero]
    rw [hmul, hshift, add_assoc, ← Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase _ _ hS0]
    have h0 : ((n + 2 - 0 - 1).choose 0 : ℂ) * z ^ (n + 2 - 1 - 2 * 0) = z ^ (n + 1) := by simp
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk0, hkS⟩ := Finset.mem_erase.mp hk
    obtain ⟨_, h2k⟩ := Finset.mem_filter.mp hkS
    have hpas : (n - k).choose k + (n - k).choose (k - 1) = (n + 2 - k - 1).choose k := by
      rw [show n + 2 - k - 1 = (n - k) + 1 by omega]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [Nat.succ_sub_one, Nat.choose_succ_succ, add_comm]
    rw [← add_mul, ← Nat.cast_add, hpas, show n + 2 - 1 - 2 * k = n + 1 - 2 * k by omega]

-- Lucas polynomial relation: `𝓛_n = 𝓕_{n+1} + 𝓕_{n-1}` for `n ≥ 1`.
private theorem lucasPoly_eq_fibPoly_add (n : ℕ) (hn : 0 < n) :
    generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 n =
      generalizedFibonacciPolynomial 0 1 Polynomial.X 1 (n + 1) +
        generalizedFibonacciPolynomial 0 1 Polynomial.X 1 (n - 1) := by
  have haux : ∀ m : ℕ,
      generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 (m + 1) =
        generalizedFibonacciPolynomial 0 1 Polynomial.X 1 (m + 2) +
          generalizedFibonacciPolynomial 0 1 Polynomial.X 1 m := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero =>
      simp only [Nat.zero_add, generalizedFibonacciPolynomial_one,
        generalizedFibonacciPolynomial_add_two 0 1 Polynomial.X 1 0,
        generalizedFibonacciPolynomial_zero]
      ring
    | one =>
      rw [show (1 : ℕ) + 1 = 0 + 2 by rfl, show (1 : ℕ) + 2 = 1 + 2 by rfl]
      simp only [generalizedFibonacciPolynomial_add_two, Nat.zero_add,
        generalizedFibonacciPolynomial_one, generalizedFibonacciPolynomial_zero]
      ring
    | more m ih0 ih1 =>
      rw [show m + 2 + 1 = (m + 1) + 2 by rfl, show m + 2 + 2 = (m + 2) + 2 by rfl,
        generalizedFibonacciPolynomial_add_two 2 Polynomial.X Polynomial.X 1 (m + 1),
        generalizedFibonacciPolynomial_add_two 0 1 Polynomial.X 1 (m + 2),
        ih1, ih0,
        generalizedFibonacciPolynomial_add_two 0 1 Polynomial.X 1 m]
      ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using haux m

private theorem aeval_lucasPoly (z : ℂ) {n : ℕ} (hn : 0 < n) :
    Polynomial.aeval z (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 n) =
      (if Even n then (2 : ℂ) else 0) +
        ∑ k ∈ (Finset.range n).filter (fun k => 2 * k < n),
          ((((n : ℚ) / (n - k : ℕ)) * ((n - k).choose k : ℚ) : ℚ) : ℂ) * z ^ (n - 2 * k) := by
  rw [lucasPoly_eq_fibPoly_add n hn, map_add, aeval_fibPoly, aeval_fibPoly]
  let S (m : ℕ) := (Finset.range m).filter (fun k => 2 * k < m)
  have hS0 : 0 ∈ S n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, by omega⟩
  have hS1_0 : 0 ∈ S (n + 1) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  have hshift : ∑ k ∈ S (n - 1), (((n - 1) - k - 1).choose k : ℂ) * z ^ ((n - 1) - 1 - 2 * k) =
      ∑ k ∈ (S (n + 1)).erase 0, ((n - 1 - k).choose (k - 1) : ℂ) * z ^ (n - 2 * k) := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨_, h2k⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩
    · intro a _ b _ h; omega
    · intro k hk
      obtain ⟨hk0, hkS⟩ := Finset.mem_erase.mp hk
      obtain ⟨_, h2k⟩ := Finset.mem_filter.mp hkS
      exact ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro k hk
      obtain ⟨_, h2k⟩ := Finset.mem_filter.mp hk
      congr 2
      omega
  rw [hshift, ← Finset.add_sum_erase _ _ hS1_0, add_assoc, ← Finset.sum_add_distrib]
  have h0L : (((n + 1) - 0 - 1).choose 0 : ℂ) * z ^ ((n + 1) - 1 - 2 * 0) = z ^ n := by simp
  rw [h0L]
  have hcomb (k : ℕ) (hk0 : k ≠ 0) (h2k : 2 * k < n) :
      (((n + 1) - k - 1).choose k : ℂ) * z ^ ((n + 1) - 1 - 2 * k) +
          ((n - 1 - k).choose (k - 1) : ℂ) * z ^ (n - 2 * k) =
        ((((n : ℚ) / (n - k : ℕ)) * ((n - k).choose k : ℚ) : ℚ) : ℂ) * z ^ (n - 2 * k) := by
    have h1 : (n + 1) - k - 1 = n - k := by omega
    have h2 : (n + 1) - 1 - 2 * k = n - 2 * k := by omega
    rw [h1, h2, ← add_mul]
    congr 1
    have hid : (n - k) * ((n - k).choose k + (n - 1 - k).choose (k - 1)) =
        n * (n - k).choose k := by
      have hmul := Nat.add_one_mul_choose_eq (n - 1 - k) (k - 1)
      rw [show n - 1 - k + 1 = n - k by omega, show k - 1 + 1 = k by omega] at hmul
      -- `hmul : (n - k) * C(n - 1 - k, k - 1) = C(n - k, k) * k`
      have hle : k ≤ n := by omega
      zify [hle] at hmul ⊢
      linarith
    have hidQ : (((n - k).choose k : ℚ) + ((n - 1 - k).choose (k - 1) : ℚ)) =
        ((n : ℚ) / (n - k : ℕ)) * ((n - k).choose k : ℚ) := by
      have hnkQ : ((n - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hidQ' : ((n - k : ℕ) : ℚ) *
            (((n - k).choose k : ℚ) + ((n - 1 - k).choose (k - 1) : ℚ)) =
          (n : ℚ) * ((n - k).choose k : ℚ) := by exact_mod_cast hid
      field_simp
      linarith
    exact_mod_cast hidQ
  have h0R : ((((n : ℚ) / (n - 0 : ℕ)) * ((n - 0).choose 0 : ℚ) : ℚ) : ℂ) * z ^ (n - 2 * 0) =
      z ^ n := by
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [hnQ]
  rcases Nat.even_or_odd n with hev | hodd
  · rw [ite_eq_left hev]
    obtain ⟨t, ht⟩ := hev
    have htpos : 0 < t := by omega
    have hset : (S (n + 1)).erase 0 = insert t ((S n).erase 0) := by
      ext k
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      omega
    have htnot : t ∉ (S n).erase 0 := by
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hset, Finset.sum_insert htnot]
    have htterm : (((n + 1) - t - 1).choose t : ℂ) * z ^ ((n + 1) - 1 - 2 * t) +
        ((n - 1 - t).choose (t - 1) : ℂ) * z ^ (n - 2 * t) = 2 := by
      have h1 : (n + 1) - t - 1 = t := by omega
      have h2 : (n + 1) - 1 - 2 * t = 0 := by omega
      have h3 : n - 1 - t = t - 1 := by omega
      have h4 : n - 2 * t = 0 := by omega
      rw [h1, h2, h3, h4]
      norm_num
    rw [htterm, ← Finset.add_sum_erase _ _ hS0, h0R]
    have hsum : ∑ k ∈ (S n).erase 0,
          ((((n + 1) - k - 1).choose k : ℂ) * z ^ ((n + 1) - 1 - 2 * k) +
            ((n - 1 - k).choose (k - 1) : ℂ) * z ^ (n - 2 * k)) =
        ∑ k ∈ (S n).erase 0,
          ((((n : ℚ) / (n - k : ℕ)) * ((n - k).choose k : ℚ) : ℚ) : ℂ) * z ^ (n - 2 * k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      exact hcomb k (Finset.mem_erase.mp hk).1 (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
    rw [hsum]
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), zero_add]
    have hset : (S (n + 1)).erase 0 = (S n).erase 0 := by
      ext k
      obtain ⟨t, ht⟩ := hodd
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hset, ← Finset.add_sum_erase _ _ hS0, h0R]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    exact hcomb k (Finset.mem_erase.mp hk).1 (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2

private theorem sum_roots_eq_ite_mod {m : ℕ} (hm : 0 < m) (a : ℤ) :
    (1 / (m : ℂ)) * ∑ k ∈ Finset.range m,
      Complex.exp (2 * Real.pi * Complex.I / m) ^ ((k : ℤ) * a) =
        if (m : ℤ) ∣ a then 1 else 0 := by
  set ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hrew : ∑ k ∈ Finset.range m, ζ ^ ((k : ℤ) * a) = ∑ k ∈ Finset.range m, (ζ ^ a) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (k : ℤ) a, zpow_mul, zpow_natCast]
  rw [hrew]
  by_cases ha : (m : ℤ) ∣ a
  · rw [ite_eq_left ha]
    have h1 : ζ ^ a = 1 := (hζ.zpow_eq_one_iff_dvd a).mpr ha
    simp [h1, hmC]
  · rw [ite_eq_right ha]
    have hne : ζ ^ a ≠ 1 := fun h => ha ((hζ.zpow_eq_one_iff_dvd a).mp h)
    rw [geom_sum_eq hne, ← zpow_natCast, ← zpow_mul, mul_comm a, zpow_mul, zpow_natCast,
      hζ.pow_eq_one, one_zpow, sub_self, zero_div, mul_zero]

/-- Theorem 13: for `m ≥ 1`, `ζ = e^{2πi/m}`, `0 ≤ q < m` and `n ≥ 1`, with Fibonacci and
Lucas polynomials `𝓕_n`, `𝓛_n` (`𝓕_0 = 0, 𝓕_1 = 1`, `𝓛_0 = 2, 𝓛_1 = z`,
`P_{n+2} = z P_{n+1} + P_n`) and `S(m, n, q) = {k : 2k ≡ n - q (mod m), 0 ≤ k ≤ ⌊(n-1)/2⌋}`:
`b(O, m, q; n) = (1/m)∑_{k<m} ζ^{k(1-q)} 𝓕_n(ζ^k) = ∑_{k ∈ S(m,n,q)} C(n-k-1, k)` and
`c(O, m, q; n) = -(1 + (-1)ⁿ)0^q + (1/m)∑_{k<m} ζ^{-kq} 𝓛_n(ζ^k)
  = ∑_{k ∈ S(m,n,q)} (n/(n-k)) C(n-k, k)`, where `O` is the set of odd naturals.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 13 (`jis-2024-24.3.6-thm-13`). -/
public theorem compositionCountMod_odd_eq {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    ((compositionCountMod (setMultiplicity {a | Odd a}) m q n : ℂ)
        = (1 / m : ℂ) * ∑ k ∈ Finset.range m,
            Complex.exp (2 * Real.pi * Complex.I / m) ^ ((k : ℤ) * (1 - (q : ℤ)))
              * Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / m) ^ k)
                  (generalizedFibonacciPolynomial 0 1 Polynomial.X 1 n) ∧
      compositionCountMod (setMultiplicity {a | Odd a}) m q n
        = ∑ᶠ k ∈ compositionHalfIndexSet m n q, (n - k - 1).choose k) ∧
    ((circularCompositionCountMod (setMultiplicity {a | Odd a}) m q n : ℂ)
        = -(1 + (-1) ^ n) * (0 : ℂ) ^ q + (1 / m : ℂ) * ∑ k ∈ Finset.range m,
            Complex.exp (2 * Real.pi * Complex.I / m) ^ (-((k : ℤ) * q))
              * Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / m) ^ k)
                  (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 n) ∧
      (circularCompositionCountMod (setMultiplicity {a | Odd a}) m q n : ℚ)
        = ∑ᶠ k ∈ compositionHalfIndexSet m n q,
            ((n : ℚ) / (n - k : ℕ)) * ((n - k).choose k : ℚ)) := by
  have hm : 0 < m := by omega
  classical
  have hS_sub : compositionHalfIndexSet m n q ⊆ (Finset.range n : Set ℕ) := by
    intro k hk
    exact Finset.mem_range.mpr (by have := (mem_compositionHalfIndexSet.mp hk).2; omega)
  have hlin_sum : compositionCountMod (setMultiplicity {a | Odd a}) m q n =
      ∑ᶠ k ∈ compositionHalfIndexSet m n q, (n - k - 1).choose k := by
    rw [compositionCountMod_odd_eq_sum hq hn]
    symm
    rw [finsum_mem_eq_finite_toFinset_sum _ ((Finset.range n).finite_toSet.subset hS_sub)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Set.Finite.mem_toFinset]
    exact ⟨fun hk => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by have := (mem_compositionHalfIndexSet.mp hk).2; omega), hk⟩,
      fun hk => (Finset.mem_filter.mp hk).2⟩
  have hcirc_sum : (circularCompositionCountMod (setMultiplicity {a | Odd a}) m q n : ℚ) =
      ∑ᶠ k ∈ compositionHalfIndexSet m n q,
        ((n : ℚ) / (n - k : ℕ)) * ((n - k).choose k : ℚ) := by
    rw [circularCompositionCountMod_odd_eq_sum hq hn]
    symm
    rw [finsum_mem_eq_finite_toFinset_sum _ ((Finset.range n).finite_toSet.subset hS_sub)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Set.Finite.mem_toFinset]
    exact ⟨fun hk => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by have := (mem_compositionHalfIndexSet.mp hk).2; omega), hk⟩,
      fun hk => (Finset.mem_filter.mp hk).2⟩
  set ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (m : ℂ))
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hfiltS : (Finset.range n).filter (fun k => k ∈ compositionHalfIndexSet m n q) =
      ((Finset.range n).filter (fun k => 2 * k < n)).filter
        (fun k => k ∈ compositionHalfIndexSet m n q) := by
    ext k
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hr, hk⟩ => ⟨⟨hr, (mem_compositionHalfIndexSet.mp hk).2⟩, hk⟩,
      fun ⟨⟨hr, _⟩, hk⟩ => ⟨hr, hk⟩⟩
  refine ⟨⟨?_, hlin_sum⟩, ⟨?_, hcirc_sum⟩⟩
  · -- Linear roots-of-unity formula
    rw [compositionCountMod_odd_eq_sum hq hn, Nat.cast_sum, hfiltS]
    simp_rw [aeval_fibPoly, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨_, h2j⟩ := Finset.mem_filter.mp hj
    have hpow (k : ℕ) :
        ζ ^ ((k : ℤ) * (1 - (q : ℤ))) * (((n - j - 1).choose j : ℂ) * (ζ ^ k) ^ (n - 1 - 2 * j)) =
          ((n - j - 1).choose j : ℂ) * ζ ^ ((k : ℤ) * ((n : ℤ) - (q : ℤ) - 2 * (j : ℤ))) := by
      rw [mul_left_comm, ← pow_mul, ← zpow_natCast ζ (k * (n - 1 - 2 * j)), ← zpow_add₀ hζ0]
      congr 2
      have hsub : ((n - 1 - 2 * j : ℕ) : ℤ) = (n : ℤ) - 1 - 2 * (j : ℤ) := by omega
      push_cast
      rw [hsub]
      ring
    simp_rw [hpow, ← Finset.mul_sum]
    rw [mul_left_comm, sum_roots_eq_ite_mod hm]
    have hdvd : (m : ℤ) ∣ (n : ℤ) - (q : ℤ) - 2 * (j : ℤ) ↔
        j ∈ compositionHalfIndexSet m n q := by
      simp only [mem_compositionHalfIndexSet, h2j, and_true, Int.modEq_iff_dvd]
    simp only [hdvd]
    split_ifs <;> ring
  · -- Circular roots-of-unity formula
    have hcast : (circularCompositionCountMod (setMultiplicity {a | Odd a}) m q n : ℂ) =
        ∑ j ∈ (Finset.range n).filter (fun k => k ∈ compositionHalfIndexSet m n q),
          ((((n : ℚ) / (n - j : ℕ)) * ((n - j).choose j : ℚ) : ℚ) : ℂ) := by
      have := congrArg (Rat.cast (K := ℂ)) (circularCompositionCountMod_odd_eq_sum hq hn)
      simpa only [Rat.cast_natCast, Rat.cast_sum] using this
    rw [hcast, hfiltS]
    simp_rw [aeval_lucasPoly _ hn, mul_add, Finset.sum_add_distrib, mul_add]
    have hconst : (1 / (m : ℂ)) * ∑ k ∈ Finset.range m,
          ζ ^ (-((k : ℤ) * q)) * (if Even n then (2 : ℂ) else 0) =
        (1 + (-1) ^ n) * (0 : ℂ) ^ q := by
      rw [← Finset.sum_mul, mul_comm (∑ k ∈ Finset.range m, ζ ^ (-((k : ℤ) * q))),
        ← mul_assoc, mul_comm (1 / (m : ℂ)), mul_assoc]
      have hsumq : (1 / (m : ℂ)) * ∑ k ∈ Finset.range m, ζ ^ (-((k : ℤ) * q)) = (0 : ℂ) ^ q := by
        have hrew : ∑ k ∈ Finset.range m, ζ ^ (-((k : ℤ) * q)) =
            ∑ k ∈ Finset.range m, ζ ^ ((k : ℤ) * (-(q : ℤ))) := by
          refine Finset.sum_congr rfl fun k _ => by ring_nf
        rw [hrew, sum_roots_eq_ite_mod hm]
        by_cases hq0 : q = 0
        · subst hq0; simp
        · have hndvd : ¬ (m : ℤ) ∣ -(q : ℤ) := by
            intro h
            have h' : (m : ℤ) ∣ (q : ℤ) := dvd_neg.mp h
            have := Int.eq_zero_of_abs_lt_dvd h' (abs_lt.mpr ⟨by omega, by omega⟩)
            omega
          rw [ite_eq_right hndvd, zero_pow hq0]
      rw [hsumq]
      rcases Nat.even_or_odd n with hev | hodd
      · rw [ite_eq_left hev, hev.neg_one_pow]; norm_num
      · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), hodd.neg_one_pow]; norm_num
    rw [hconst, ← add_assoc, neg_mul, neg_add_cancel, zero_add]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨_, h2j⟩ := Finset.mem_filter.mp hj
    have hpow (k : ℕ) :
        ζ ^ (-((k : ℤ) * q)) *
            (((((n : ℚ) / (n - j : ℕ)) * ((n - j).choose j : ℚ) : ℚ) : ℂ) *
              (ζ ^ k) ^ (n - 2 * j)) =
          ((((n : ℚ) / (n - j : ℕ)) * ((n - j).choose j : ℚ) : ℚ) : ℂ) *
            ζ ^ ((k : ℤ) * ((n : ℤ) - (q : ℤ) - 2 * (j : ℤ))) := by
      rw [mul_left_comm, ← pow_mul, ← zpow_natCast ζ (k * (n - 2 * j)), ← zpow_add₀ hζ0]
      congr 2
      have hsub : ((n - 2 * j : ℕ) : ℤ) = (n : ℤ) - 2 * (j : ℤ) := by omega
      push_cast
      rw [hsub]
      ring
    simp_rw [hpow, ← Finset.mul_sum]
    rw [mul_left_comm, sum_roots_eq_ite_mod hm]
    have hdvd : (m : ℤ) ∣ (n : ℤ) - (q : ℤ) - 2 * (j : ℤ) ↔
        j ∈ compositionHalfIndexSet m n q := by
      simp only [mem_compositionHalfIndexSet, h2j, and_true, Int.modEq_iff_dvd]
    simp only [hdvd]
    split_ifs <;> ring

/-! ### Section 4: `ν`-colored compositions (Theorem 17) -/

private theorem partSeries_odd_sq_eq_subst :
    partSeries (setMultiplicity {a | Odd a}) ^ 2 =
      (partSeries id).subst ((PowerSeries.X : PowerSeries ℚ) ^ 2) := by
  have hX2 : PowerSeries.HasSubst ((PowerSeries.X : PowerSeries ℚ) ^ 2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  apply PowerSeries.ext
  intro d
  rw [sq, PowerSeries.coeff_mul, PowerSeries.coeff_subst' hX2]
  have hsub : Function.support (fun k : ℕ =>
      PowerSeries.coeff k (partSeries id) •
        PowerSeries.coeff d (((PowerSeries.X : PowerSeries ℚ) ^ 2) ^ k)) ⊆
      (Finset.range (d + 1) : Set ℕ) := by
    intro k hk
    have hne := Function.mem_support.mp hk
    rw [← pow_mul, PowerSeries.coeff_X_pow] at hne
    by_cases h2k : d = 2 * k
    · exact Finset.mem_range.mpr (by omega)
    · simp [h2k] at hne
  rw [finsum_eq_sum_of_support_subset _ hsub]
  by_cases hd : Even d
  · obtain ⟨k, rfl⟩ := hd
    have hRHS : ∑ t ∈ Finset.range (k + k + 1),
          PowerSeries.coeff t (partSeries id) •
            PowerSeries.coeff (k + k) (((PowerSeries.X : PowerSeries ℚ) ^ 2) ^ t) =
        (k : ℚ) := by
      have hterm (t : ℕ) : PowerSeries.coeff t (partSeries id) •
            PowerSeries.coeff (k + k) (((PowerSeries.X : PowerSeries ℚ) ^ 2) ^ t) =
          if t = k then (k : ℚ) else 0 := by
        rw [← pow_mul, PowerSeries.coeff_X_pow, coeff_partSeries, smul_eq_mul]
        by_cases ht : t = k
        · subst ht
          by_cases hk0 : t = 0
          · subst hk0; simp
          · rw [ite_eq_right hk0, ite_eq_left (by omega), ite_eq_left rfl, mul_one]; rfl
        · rw [ite_eq_right ht, ite_eq_right (by omega : ¬ k + k = 2 * t), mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
    rw [hRHS]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hLHS : ∑ a ∈ Finset.range (k + k + 1),
          PowerSeries.coeff a (partSeries (setMultiplicity {a | Odd a})) *
            PowerSeries.coeff (k + k - a) (partSeries (setMultiplicity {a | Odd a})) =
        (((Finset.range (k + k + 1)).filter Odd).card : ℚ) := by
      have hterm (a : ℕ) (ha : a ∈ Finset.range (k + k + 1)) :
          PowerSeries.coeff a (partSeries (setMultiplicity {a | Odd a})) *
            PowerSeries.coeff (k + k - a) (partSeries (setMultiplicity {a | Odd a})) =
          if Odd a then 1 else 0 := by
        have hal : a ≤ k + k := by have := Finset.mem_range.mp ha; omega
        rw [coeff_partSeries, coeff_partSeries]
        by_cases ho : Odd a
        · have ha0 : a ≠ 0 := by obtain ⟨t, ht⟩ := ho; omega
          have hbo : Odd (k + k - a) := by obtain ⟨t, ht⟩ := ho; exact ⟨k - 1 - t, by omega⟩
          have hb0 : k + k - a ≠ 0 := by obtain ⟨t, ht⟩ := hbo; omega
          simp [ha0, hb0, ho, hbo, setMultiplicity_eq_ite]
        · simp [ho, setMultiplicity_eq_ite]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hLHS]
    congr 1
    have hcard : ((Finset.range (k + k + 1)).filter Odd).card = k := by
      conv_rhs => rw [← Finset.card_range k]
      refine Finset.card_bij (fun a _ => (a - 1) / 2) ?_ ?_ ?_
      · intro a ha
        obtain ⟨halt, ⟨t, ht⟩⟩ := Finset.mem_filter.mp ha
        rw [Finset.mem_range] at halt ⊢
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        obtain ⟨_, ⟨t₁, ht₁⟩⟩ := Finset.mem_filter.mp ha₁
        obtain ⟨_, ⟨t₂, ht₂⟩⟩ := Finset.mem_filter.mp ha₂
        omega
      · intro t ht
        rw [Finset.mem_range] at ht
        exact ⟨2 * t + 1, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), ⟨t, rfl⟩⟩, by omega⟩
    exact hcard
  · have hodd : Odd d := Nat.not_even_iff_odd.mp hd
    have hRHS : ∑ t ∈ Finset.range (d + 1),
          PowerSeries.coeff t (partSeries id) •
            PowerSeries.coeff d (((PowerSeries.X : PowerSeries ℚ) ^ 2) ^ t) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [← pow_mul, PowerSeries.coeff_X_pow, ite_eq_right (by obtain ⟨m, hm⟩ := hodd; omega),
        smul_zero]
    rw [hRHS]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    rw [coeff_partSeries, coeff_partSeries]
    by_cases h1 : Odd p.1
    · have h2 : ¬ Odd p.2 := by
        obtain ⟨m, hm⟩ := hodd
        obtain ⟨a, ha⟩ := h1
        rintro ⟨b, hb⟩; omega
      simp [h2, setMultiplicity_eq_ite]
    · simp [h1, setMultiplicity_eq_ite]

private theorem coeff_pow_partSeries_id (r n : ℕ) :
    PowerSeries.coeff n (partSeries id ^ r) =
      PowerSeries.coeff (2 * n) (partSeries (setMultiplicity {a | Odd a}) ^ (2 * r)) := by
  have hX2 : PowerSeries.HasSubst ((PowerSeries.X : PowerSeries ℚ) ^ 2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hpow : partSeries (setMultiplicity {a | Odd a}) ^ (2 * r) =
      (partSeries id ^ r).subst ((PowerSeries.X : PowerSeries ℚ) ^ 2) := by
    rw [pow_mul, partSeries_odd_sq_eq_subst]
    have h1 := (congrFun (PowerSeries.coe_substAlgHom hX2) (partSeries id)).symm
    have h2 := (congrFun (PowerSeries.coe_substAlgHom hX2) (partSeries id ^ r)).symm
    rw [h1, h2, map_pow]
  rw [hpow, PowerSeries.coeff_subst' hX2]
  have hsub : Function.support (fun k : ℕ =>
      PowerSeries.coeff k (partSeries id ^ r) •
        PowerSeries.coeff (2 * n) (((PowerSeries.X : PowerSeries ℚ) ^ 2) ^ k)) ⊆
      (Finset.range (n + 1) : Set ℕ) := by
    intro k hk
    have hne := Function.mem_support.mp hk
    rw [← pow_mul, PowerSeries.coeff_X_pow] at hne
    by_cases hkn : 2 * n = 2 * k
    · exact Finset.mem_range.mpr (by omega)
    · simp [hkn] at hne
  rw [finsum_eq_sum_of_support_subset _ hsub]
  have hterm (k : ℕ) : PowerSeries.coeff k (partSeries id ^ r) •
        PowerSeries.coeff (2 * n) (((PowerSeries.X : PowerSeries ℚ) ^ 2) ^ k) =
      if k = n then PowerSeries.coeff n (partSeries id ^ r) else 0 := by
    rw [← pow_mul, PowerSeries.coeff_X_pow, smul_eq_mul]
    by_cases hkn : k = n
    · subst hkn; simp
    · rw [ite_eq_right hkn, ite_eq_right (by omega : ¬ 2 * n = 2 * k), mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]

/-- Theorem 17: for `m ≥ 1`, `0 ≤ q < m` and `n ≥ 1`, with `ν(a) = a` colors for a part `a`
(the multiset `ℕ_[ν]`) and `T(m, n, q) = {k : k ≡ n - q (mod m), 0 ≤ k ≤ n - 1}`:
`b(ℕ_[ν], m, q; n) = b(O, 2m, 2q; 2n) = ∑_{k ∈ T(m,n,q)} C(2n-k-1, k)` and
`c(ℕ_[ν], m, q; n) = c(O, 2m, 2q; 2n) = ∑_{k ∈ T(m,n,q)} (2n/(2n-k)) C(2n-k, k)`.

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 17 (`jis-2024-24.3.6-thm-17`). -/
public theorem compositionCountMod_id_eq {m q n : ℕ} (hq : q < m) (hn : 0 < n) :
    (compositionCountMod id m q n
        = compositionCountMod (setMultiplicity {a | Odd a}) (2 * m) (2 * q) (2 * n) ∧
      compositionCountMod id m q n
        = ∑ᶠ k ∈ compositionIndexSet m n q, (2 * n - k - 1).choose k) ∧
    (circularCompositionCountMod id m q n
        = circularCompositionCountMod (setMultiplicity {a | Odd a}) (2 * m) (2 * q) (2 * n) ∧
      (circularCompositionCountMod id m q n : ℚ)
        = ∑ᶠ k ∈ compositionIndexSet m n q,
            ((2 * n : ℚ) / (2 * n - k : ℕ)) * ((2 * n - k).choose k : ℚ)) := by
  have h2q : 2 * q < 2 * m := by omega
  have h2n : 0 < 2 * n := by omega
  have hlin : compositionCountMod id m q n =
      compositionCountMod (setMultiplicity {a | Odd a}) (2 * m) (2 * q) (2 * n) := by
    have hQ : (compositionCountMod id m q n : ℚ) =
        (compositionCountMod (setMultiplicity {a | Odd a}) (2 * m) (2 * q) (2 * n) : ℚ) := by
      rw [compositionCountMod_eq_sum_coeff_pow, compositionCountMod_eq_sum_coeff_pow]
      have hzero_gt (r : ℕ) (hr : 2 * n < r) :
          PowerSeries.coeff (2 * n) (partSeries (setMultiplicity {a | Odd a}) ^ r) = 0 :=
        coeff_pow_partSeries_eq_zero_of_lt _ _ _ hr
      refine Finset.sum_nbij' (fun r => 2 * r) (fun t => t / 2) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hrlt, hrmod⟩ := Finset.mem_filter.mp hr
        rw [Finset.mem_range] at hrlt
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.mod_eq_of_lt hq] at hrmod
        rw [Nat.mod_eq_of_lt h2q, Nat.mul_mod_mul_left, hrmod]
      · intro t ht
        obtain ⟨htlt, htmod⟩ := Finset.mem_filter.mp ht
        rw [Finset.mem_range] at htlt
        rw [Nat.mod_eq_of_lt h2q] at htmod
        have hteven : Even t := by
          have : t % 2 = 0 := by
            rw [← Nat.mod_mod_of_dvd t (dvd_mul_right 2 m), htmod]; omega
          exact Nat.even_iff.mpr this
        obtain ⟨r, hr⟩ := hteven
        have hrmod : r % m = q := by
          have : (2 * r) % (2 * m) = 2 * q := by rw [two_mul, ← hr, htmod]
          rw [Nat.mul_mod_mul_left] at this
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.mod_eq_of_lt hq]
        have : t / 2 = r := by omega
        rwa [this]
      · intro r _; omega
      · intro t ht
        obtain ⟨_, htmod⟩ := Finset.mem_filter.mp ht
        rw [Nat.mod_eq_of_lt h2q] at htmod
        have : t % 2 = 0 := by
          rw [← Nat.mod_mod_of_dvd t (dvd_mul_right 2 m), htmod]; omega
        omega
      · intro r _
        exact coeff_pow_partSeries_id r n
    exact_mod_cast hQ
  have hcirc : circularCompositionCountMod id m q n =
      circularCompositionCountMod (setMultiplicity {a | Odd a}) (2 * m) (2 * q) (2 * n) := by
    have hQ : (circularCompositionCountMod id m q n : ℚ) =
        (circularCompositionCountMod
          (setMultiplicity {a | Odd a}) (2 * m) (2 * q) (2 * n) : ℚ) := by
      rw [circularCompositionCountMod_eq_sum_coeff_pow _ _ _ hn,
        circularCompositionCountMod_eq_sum_coeff_pow _ _ _ h2n]
      refine Finset.sum_nbij' (fun r => 2 * r) (fun t => t / 2) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hrIcc, hrmod⟩ := Finset.mem_filter.mp hr
        obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hrIcc
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [Nat.mod_eq_of_lt hq] at hrmod
        rw [Nat.mod_eq_of_lt h2q, Nat.mul_mod_mul_left, hrmod]
      · intro t ht
        obtain ⟨htIcc, htmod⟩ := Finset.mem_filter.mp ht
        obtain ⟨ht1, htn⟩ := Finset.mem_Icc.mp htIcc
        rw [Nat.mod_eq_of_lt h2q] at htmod
        have ht2 : t % 2 = 0 := by
          rw [← Nat.mod_mod_of_dvd t (dvd_mul_right 2 m), htmod]; omega
        have hteven : Even t := Nat.even_iff.mpr ht2
        obtain ⟨r, hr⟩ := hteven
        have hrmod : r % m = q := by
          have : (2 * r) % (2 * m) = 2 * q := by rw [two_mul, ← hr, htmod]
          rw [Nat.mul_mod_mul_left] at this
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [Nat.mod_eq_of_lt hq]
        have : t / 2 = r := by omega
        rwa [this]
      · intro r _; omega
      · intro t ht
        obtain ⟨_, htmod⟩ := Finset.mem_filter.mp ht
        rw [Nat.mod_eq_of_lt h2q] at htmod
        have : t % 2 = 0 := by
          rw [← Nat.mod_mod_of_dvd t (dvd_mul_right 2 m), htmod]; omega
        omega
      · intro r _
        rw [coeff_pow_partSeries_id r n]
        push_cast
        ring
    exact_mod_cast hQ
  have hodd := compositionCountMod_odd_eq h2q h2n
  rw [compositionHalfIndexSet_double] at hodd
  refine ⟨⟨hlin, hlin.trans hodd.1.2⟩, ⟨hcirc, ?_⟩⟩
  rw [hcirc]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hodd.2.2

/-! ### Section 5: Dual defect identity (Theorem 22) -/

private theorem cyclicCompositionCountMod_one_zero_eq (μ : ℕ → ℕ) {N : ℕ} (hN : 0 < N) :
    (cyclicCompositionCountMod μ 1 0 N : ℚ) =
      (1 / (N : ℚ)) * ∑ k ∈ N.divisors,
        (Nat.totient k : ℚ) * circularCompositionCountMod μ 1 0 (N / k) := by
  rw [cyclicCompositionCountMod_eq_sum_logSeriesMod_general μ (m := 1) (q := 0) (by decide) N]
  have hrange1 : (Finset.range 1).filter (fun s => ∀ _ : Unit, True) = {0} := by decide
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hfilt : (Finset.range 1).filter (fun s => k * s % 1 = 0) = {0} := by
    ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.mod_one,
      and_true]
    omega
  rw [hfilt, Finset.sum_singleton]
  have hkdvd : k ∣ N := (Nat.mem_divisors.mp hk).1
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkdvd hN
  have hdpos : 0 < N / k := Nat.div_pos (Nat.le_of_dvd hN hkdvd) hkpos
  rw [coeff_logSeriesMod_subst, circularCompositionCountMod_eq_sum_coeff_pow μ 1 0 hdpos]
  simp only [Nat.mod_one, Finset.filter_true]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htpos : 0 < t := (Finset.mem_Icc.mp ht).1
  have hmul : (k : ℚ) * ((N / k : ℕ) : ℚ) = (N : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hkdvd
  have hNQ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
  have hdQ : ((N / k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  have htQ : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr htpos.ne'
  rw [← hmul]
  field_simp

private theorem aeval_one_lucasPoly (d : ℕ) :
    Polynomial.aeval (1 : ℂ) (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 d) =
      (lucasNumber d : ℂ) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [lucasNumber, map_ofNat]
  | one => simp [lucasNumber]
  | more d ih0 ih1 =>
    simp only [generalizedFibonacciPolynomial_add_two, map_add, map_mul, Polynomial.aeval_X,
      one_mul, ih0, ih1, lucasNumber, Nat.cast_add]

private theorem aeval_neg_one_lucasPoly_even (d : ℕ) :
    Polynomial.aeval (-1 : ℂ)
        (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 (2 * d)) =
      (lucasNumber (2 * d) : ℂ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [lucasNumber, map_ofNat]
  · rw [aeval_lucasPoly (-1 : ℂ) (by omega), ← aeval_one_lucasPoly (2 * d),
      aeval_lucasPoly (1 : ℂ) (by omega)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hev : Even (2 * d - 2 * k) := ⟨d - k, by omega⟩
    rw [hev.neg_one_pow, one_pow]

private theorem circularCompositionCountMod_odd_one_zero {d : ℕ} (hd : 0 < d) :
    (circularCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 d : ℚ) =
      (lucasNumber d : ℚ) - (if Even d then 2 else 0) := by
  have hC := (compositionCountMod_odd_eq (m := 1) (q := 0) (n := d) (by decide) hd).2.1
  simp only [Nat.cast_one, div_one, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
    mul_zero, neg_zero, zpow_zero, pow_zero, one_mul, aeval_one_lucasPoly] at hC
  have hC' : (circularCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 d : ℂ) =
      (lucasNumber d : ℂ) - (if Even d then 2 else 0) := by
    rcases Nat.even_or_odd d with hev | hodd
    · rw [hev.neg_one_pow] at hC
      rw [ite_eq_left hev]
      linear_combination hC
    · rw [hodd.neg_one_pow] at hC
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
      linear_combination hC
  exact_mod_cast hC'

private theorem circularCompositionCountMod_id_one_zero {d : ℕ} (hd : 0 < d) :
    (circularCompositionCountMod id 1 0 d : ℚ) =
      (circularCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 (2 * d) : ℚ) := by
  have hid := (compositionCountMod_id_eq (m := 1) (q := 0) (n := d) (by decide) hd).2.1
  rw [hid]
  have h2 := (compositionCountMod_odd_eq (m := 2) (q := 0) (n := 2 * d) (by decide) (by omega)).2.1
  have hzeta : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring]
    exact Complex.exp_pi_mul_I
  have hC : (circularCompositionCountMod (setMultiplicity {a | Odd a}) 2 0 (2 * d) : ℂ) =
      (lucasNumber (2 * d) : ℂ) - 2 := by
    rw [h2, hzeta]
    have hev : Even (2 * d) := ⟨d, by omega⟩
    rw [hev.neg_one_pow, pow_zero, mul_one]
    have hrange2 : Finset.range 2 = {0, 1} := by decide
    rw [hrange2, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    simp only [CharP.cast_eq_zero, mul_zero, neg_zero, zpow_zero, pow_zero, one_mul, pow_one,
      aeval_one_lucasPoly, aeval_neg_one_lucasPoly_even]
    ring
  have hQ : (circularCompositionCountMod (setMultiplicity {a | Odd a}) 2 0 (2 * d) : ℚ) =
      (lucasNumber (2 * d) : ℚ) - 2 := by exact_mod_cast hC
  rw [show 2 * 1 = 2 by rfl, show 2 * 0 = 0 by rfl, hQ,
    circularCompositionCountMod_odd_one_zero (by omega), ite_eq_left ⟨d, by omega⟩]

/-- Theorem 22: for `n ≥ 1`, with `n_O` the greatest odd divisor of `n` and
`d*(n) = 2 d(O; 2n) - d(ℕ_[ν]; n)` (the paper's identification of the coefficients of
`h*(x)`), `d*(n) = d(O; n_O) = (1/n_O)∑_{k ∣ n_O} φ(k) L_{n_O/k}` (`L` the Lucas numbers).

Source: Bowman, *Compositions with an Odd Number of Parts, and Other
Congruences*, Journal of Integer Sequences 27 (2024), Article 24.3.6,
Theorem 22 (`jis-2024-24.3.6-thm-22`). -/
public theorem cyclicCompositionCount_dual_defect_eq {n : ℕ} (hn : 0 < n) :
    (2 * cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 (2 * n)
        - cyclicCompositionCountMod id 1 0 n : ℤ)
        = cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0
            (n / 2 ^ n.factorization 2) ∧
      (cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 (n / 2 ^ n.factorization 2)
          : ℚ)
        = (1 / (n / 2 ^ n.factorization 2 : ℕ) : ℚ)
          * ∑ k ∈ (n / 2 ^ n.factorization 2).divisors,
              (Nat.totient k : ℚ) * lucasNumber ((n / 2 ^ n.factorization 2) / k) := by
  set a := n.factorization 2
  set nO := n / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ n := Nat.ordProj_dvd n 2
  have hn_eq : 2 ^ a * nO = n := Nat.mul_div_cancel' h2a_dvd
  have hnO_pos : 0 < nO := Nat.div_pos (Nat.le_of_dvd hn h2a_dvd) (by positivity)
  have hnO_odd : Odd nO := by
    rw [Nat.odd_iff]
    by_contra h
    have h2dvd : 2 ∣ nO := Nat.dvd_of_mod_eq_zero (by omega)
    have h2a1 : 2 ^ (a + 1) ∣ n := by
      rw [pow_succ, ← hn_eq]
      exact mul_dvd_mul_left (2 ^ a) h2dvd
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn.ne').mp h2a1
    omega
  have hsecond : (cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 nO : ℚ) =
      (1 / (nO : ℚ)) * ∑ k ∈ nO.divisors, (Nat.totient k : ℚ) * lucasNumber (nO / k) := by
    rw [cyclicCompositionCountMod_one_zero_eq _ hnO_pos]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkdvd : k ∣ nO := (Nat.mem_divisors.mp hk).1
    have hdpos : 0 < nO / k := Nat.div_pos (Nat.le_of_dvd hnO_pos hkdvd)
      (Nat.pos_of_dvd_of_pos hkdvd hnO_pos)
    have hdodd : Odd (nO / k) := hnO_odd.of_dvd_nat (Nat.div_dvd_of_dvd hkdvd)
    rw [circularCompositionCountMod_odd_one_zero hdpos,
      ite_eq_right (Nat.not_even_iff_odd.mpr hdodd), sub_zero]
  refine ⟨?_, hsecond⟩
  -- Prove the first equality in `ℚ` and cast back to `ℤ`.
  have hfirstQ : (2 * (cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 (2 * n) : ℚ) -
        (cyclicCompositionCountMod id 1 0 n : ℚ)) =
      (cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 nO : ℚ) := by
    rw [cyclicCompositionCountMod_one_zero_eq _ (by omega : 0 < 2 * n),
      cyclicCompositionCountMod_one_zero_eq _ hn,
      cyclicCompositionCountMod_one_zero_eq _ hnO_pos]
    have hsub : n.divisors ⊆ (2 * n).divisors :=
      Nat.divisors_subset_of_dvd (by omega) (dvd_mul_left n 2)
    have h2n_eq : 2 * (1 / ((2 * n : ℕ) : ℚ)) = 1 / (n : ℚ) := by
      push_cast; field_simp
    rw [← mul_assoc, h2n_eq]
    have hid_sum : ∑ k ∈ n.divisors,
          (Nat.totient k : ℚ) * (circularCompositionCountMod id 1 0 (n / k) : ℚ) =
        ∑ k ∈ n.divisors,
          (Nat.totient k : ℚ) *
            (circularCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 (2 * n / k) : ℚ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkdvd : k ∣ n := (Nat.mem_divisors.mp hk).1
      have hdpos : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn hkdvd)
        (Nat.pos_of_dvd_of_pos hkdvd hn)
      rw [circularCompositionCountMod_id_one_zero hdpos, Nat.mul_div_assoc 2 hkdvd]
    rw [hid_sum, ← mul_sub, ← Finset.sum_sdiff_eq_sub hsub]
    -- Biject `(2 * n).divisors \ n.divisors` with `nO.divisors` via `j ↦ 2^(a + 1) * j`.
    have hsdiff : ∑ k ∈ (2 * n).divisors \ n.divisors,
          (Nat.totient k : ℚ) *
            (circularCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 (2 * n / k) : ℚ) =
        ((2 ^ a : ℕ) : ℚ) * ∑ j ∈ nO.divisors,
          (Nat.totient j : ℚ) *
            (circularCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 (nO / j) : ℚ) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun j _ => 2 ^ (a + 1) * j) ?_ ?_ ?_ ?_
      · intro j hj
        have hjdvd : j ∣ nO := (Nat.mem_divisors.mp hj).1
        refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by omega⟩, ?_⟩
        · rw [← hn_eq, show 2 * (2 ^ a * nO) = 2 ^ (a + 1) * nO by rw [pow_succ']; ring]
          exact mul_dvd_mul_left (2 ^ (a + 1)) hjdvd
        · intro hmem
          have hdvd : 2 ^ (a + 1) ∣ n := dvd_trans (dvd_mul_right _ j) (Nat.mem_divisors.mp hmem).1
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn.ne').mp hdvd
          omega
      · intro j₁ _ j₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (a + 1)) heq
      · intro k hk
        obtain ⟨hk2n, hkn⟩ := Finset.mem_sdiff.mp hk
        have hkdvd : k ∣ 2 * n := (Nat.mem_divisors.mp hk2n).1
        have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkdvd (by omega)
        have h2a1_dvd : 2 ^ (a + 1) ∣ k := by
          rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hkpos.ne']
          by_contra! hlt
          have hkle : k.factorization 2 ≤ a := by omega
          apply hkn
          refine Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩
          rw [← Nat.factorization_le_iff_dvd hkpos.ne' hn.ne']
          intro p
          by_cases hp : p = 2
          · subst hp; exact hkle
          · have hle2n :=
              (Nat.factorization_le_iff_dvd hkpos.ne' (by omega : 2 * n ≠ 0)).mpr hkdvd p
            rw [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
              Nat.Prime.factorization Nat.prime_two,
              Finsupp.single_eq_of_ne hp, zero_add] at hle2n
            exact hle2n
        obtain ⟨j, rfl⟩ := h2a1_dvd
        refine ⟨j, Nat.mem_divisors.mpr ⟨?_, hnO_pos.ne'⟩, rfl⟩
        have h1 : 2 ^ (a + 1) * j ∣ 2 ^ (a + 1) * nO := by
          rwa [show 2 ^ (a + 1) * nO = 2 * n by rw [pow_succ', mul_assoc, hn_eq]]
        exact (mul_dvd_mul_iff_left (by positivity : 2 ^ (a + 1) ≠ 0)).mp h1
      · intro j hj
        have hjdvd : j ∣ nO := (Nat.mem_divisors.mp hj).1
        have hjodd : Odd j := hnO_odd.of_dvd_nat hjdvd
        have hcop : Nat.Coprime (2 ^ (a + 1)) j :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by
            intro h2; obtain ⟨t, ht⟩ := hjodd; obtain ⟨s, hs⟩ := h2; omega)).pow_left _
        rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos a)]
        simp only [Nat.succ_sub_one, show 2 - 1 = 1 by rfl, mul_one]
        have hdiv : 2 * n / (2 ^ (a + 1) * j) = nO / j := by
          rw [show 2 * n = 2 ^ (a + 1) * nO by rw [pow_succ', mul_assoc, hn_eq],
            Nat.mul_div_mul_left _ _ (by positivity)]
        rw [hdiv, Nat.cast_mul, mul_assoc]
    rw [hsdiff, ← mul_assoc]
    have hfrac : (1 / (n : ℚ)) * ((2 ^ a : ℕ) : ℚ) = 1 / (nO : ℚ) := by
      have hnQ : (n : ℚ) = ((2 ^ a : ℕ) : ℚ) * (nO : ℚ) := by exact_mod_cast hn_eq.symm
      rw [hnQ]
      have h2aQ : ((2 ^ a : ℕ) : ℚ) ≠ 0 := by positivity
      have hnOQ : (nO : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hnO_pos.ne'
      field_simp
    rw [hfrac]
  exact_mod_cast hfirstQ

end MetaMathlibExt
