/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Combinatorics.Enumerative.FixedPointsKPermutationsDerangementPolynomial
public import MathlibExt.Combinatorics.Enumerative.FixedPointsKPermutationsDistribution
public import MathlibExt.Combinatorics.Enumerative.FixedPointsKPermutationsRecurrence
public import MathlibExt.Combinatorics.Enumerative.NewtonInequalitiesRealRoots
public import MathlibExt.Combinatorics.Enumerative.SchurCompositionRealRoots
public import MathlibExt.Combinatorics.Enumerative.Stirling
public import MathlibExt.Combinatorics.Sequences.NewtonInequalities
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Topology.Algebra.Polynomial

/-!
# Fixed points in permutations with a given number of cycles

Complete formalization of the remaining results from Moussa Benoumhani, *The Distribution of the
Number of Fixed Points in k-Permutations*, INTEGERS 24 (2024), Article A54:

* `sum_kPermFixedPointCount`: $\sum_{j=0}^{k} a(n, k, j) = c(n, k)$ (Proposition 3 (iv)).
* `sum_mul_kPermFixedPointCount`: $\sum_{j=0}^{k} j \, a(n, k, j) = n \, c(n - 1, k - 1)$
  (Proposition 4).
* `kPermFixedPointCount_unimodal`: unimodality of $j \mapsto a(n, k, j)$ with at most two
  consecutive modes (Corollary 2).
* `coeff_tendsto_gaussian_cdf_of_neg_real_roots`: central limit theorem for coefficients of
  real-rooted polynomials with nonpositive zeros (Theorem 5, Harper's theorem).
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Polynomial Topology

/-- **Stirling numbers from fixed-point counts.** For natural numbers $n$, $k$ and $j$, let
$a(n, k, j)$ be the number of permutations of an $n$-element set with exactly $k$ cycles (fixed
points counted as cycles of length one) and exactly $j$ fixed points. Then for all natural
numbers $n$ and $k$,
$$\sum_{j=0}^{k} a(n, k, j) = c(n, k),$$
where $c(n, k)$ is the unsigned Stirling number of the first kind.

The paper assumes $n \ge k \ge 1$; the identity is stated for all $n$ and $k$.

Source: Moussa Benoumhani, *The Distribution of the Number of Fixed Points in k-Permutations*,
INTEGERS 24 (2024), Article A54, Proposition 3 (iv) (`integers-2024-A54-prop-3`). -/
public theorem sum_kPermFixedPointCount (n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), kPermFixedPointCount n k j = Nat.stirlingFirst n k := by
  classical
  rw [← card_perm_cycleCount_eq_stirlingFirst]
  simp only [kPermFixedPointCount, cycleQuotientCount_eq, Fintype.card_subtype]
  symm
  simp_rw [← Finset.filter_filter]
  apply Finset.card_eq_sum_card_fiberwise
  intro σ hσ
  have h := (Finset.mem_filter.mp hσ).2
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans_eq h))

/-- **Total number of fixed points of permutations with a given number of cycles.** For natural
numbers $n$, $k$ and $j$, let $a(n, k, j)$ be the number of permutations of an $n$-element set
with exactly $k$ cycles (fixed points counted as cycles of length one) and exactly $j$ fixed
points, and let $c(n, k)$ be the unsigned Stirling number of the first kind. Then for every
natural number $n$ and every $k \ge 1$,
$$\sum_{j=0}^{k} j \, a(n, k, j) = n \, c(n - 1, k - 1),$$
where the right-hand side is read as $0$ when $n = 0$.

Dividing by $c(n, k)$, the number of permutations of an $n$-element set with $k$ cycles, gives the
mean $\mu_{n,k} = n \, c(n - 1, k - 1) / c(n, k)$ of the number of fixed points of a uniformly
random such permutation when $n \ge k$.

Source: Moussa Benoumhani, *The Distribution of the Number of Fixed Points in k-Permutations*,
INTEGERS 24 (2024), Article A54, Proposition 4 (`integers-2024-A54-prop-4`). -/
public theorem sum_mul_kPermFixedPointCount {n k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1), j * kPermFixedPointCount n k j =
      n * Nat.stirlingFirst (n - 1) (k - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ']
  simp only [zero_mul, add_zero, Nat.add_sub_cancel]
  have hcongr : ∀ j ∈ Finset.range (k + 1),
      (j + 1) * kPermFixedPointCount n (k + 1) (j + 1) =
        n * kPermFixedPointCount (n - 1) k j := by
    intro j hj
    have hjk : j + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    simpa [Nat.add_sub_cancel] using mul_kPermFixedPointCount (n := n) (Nat.succ_pos j) hjk
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_kPermFixedPointCount]

private theorem derangementCount_eq_zero_of_lt {m k : ℕ} (h : m < 2 * k) :
    kPermFixedPointCount m k 0 = 0 := by
  unfold kPermFixedPointCount
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨σ, hk, h0⟩ => ?_⟩
  rw [cycleQuotientCount_eq, h0, add_zero] at hk
  have h2 : Multiset.card σ.cycleType • 2 ≤ σ.cycleType.sum :=
    Multiset.card_nsmul_le_sum fun x hx => Equiv.Perm.two_le_of_mem_cycleType hx
  rw [Equiv.Perm.sum_cycleType, smul_eq_mul] at h2
  have h3 : σ.support.card ≤ m := by simpa using Finset.card_le_univ σ.support
  omega

private theorem derangementCount_succ_zero' (m : ℕ) :
    kPermFixedPointCount (m + 1) 0 0 = 0 := by
  unfold kPermFixedPointCount
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨σ, hk, h0⟩ => ?_⟩
  rw [cycleQuotientCount_eq, h0, add_zero] at hk
  have hsupp : σ.support = ∅ := by
    rw [← Finset.card_eq_zero, ← Equiv.Perm.sum_cycleType, Multiset.card_eq_zero.mp hk]
    simp
  have h1 : σ = 1 := Equiv.Perm.support_eq_empty_iff.mp hsupp
  rw [h1] at h0
  simp at h0

private theorem derangementCount_pos_of_two_mul_le :
    ∀ {k m : ℕ}, 1 ≤ k → 2 * k ≤ m → 0 < kPermFixedPointCount m k 0 := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro m _ hm
    classical
    have hne : Nonempty {σ : Equiv.Perm (Fin m) //
        cycleQuotientCount σ = k + 1 ∧ Fintype.card (Function.fixedPoints σ) = 0} := by
      let fVal : ℕ → ℕ := fun x =>
        if x < 2 * k then
          if x % 2 = 0 then x + 1 else x - 1
        else
          if x + 1 < m then x + 1 else 2 * k
      let gVal : ℕ → ℕ := fun x =>
        if x < 2 * k then
          if x % 2 = 0 then x + 1 else x - 1
        else
          if 2 * k < x then x - 1 else m - 1
      have hfVal_lt : ∀ x < m, fVal x < m := fun x hx => by
        simp only [fVal]; split_ifs <;> omega
      have hgVal_lt : ∀ x < m, gVal x < m := fun x hx => by
        simp only [gVal]; split_ifs <;> omega
      let σ : Equiv.Perm (Fin m) :=
        { toFun := fun x => ⟨fVal x.val, hfVal_lt x.val x.isLt⟩
          invFun := fun x => ⟨gVal x.val, hgVal_lt x.val x.isLt⟩
          left_inv := by
            intro x
            ext
            change gVal (fVal x.val) = x.val
            have hx := x.isLt
            simp only [fVal, gVal]
            split_ifs <;> omega
          right_inv := by
            intro x
            ext
            change fVal (gVal x.val) = x.val
            have hx := x.isLt
            simp only [fVal, gVal]
            split_ifs <;> omega }
      refine ⟨⟨σ, ?_, ?_⟩⟩
      · rw [cycleQuotientCount]
        let toFinVal : ℕ → ℕ := fun x => if x < 2 * k then x / 2 else k
        let toFin : Fin m → Fin (k + 1) := fun x =>
          ⟨toFinVal x.val, by simp only [toFinVal]; split_ifs <;> omega⟩
        have hstep : ∀ x : Fin m, toFin (σ x) = toFin x := by
          intro x
          ext
          change toFinVal (fVal x.val) = toFinVal x.val
          have hx := x.isLt
          simp only [toFinVal, fVal]
          split_ifs <;> omega
        have hinv : ∀ (n : ℤ) (x : Fin m), toFin ((σ ^ n) x) = toFin x := by
          intro n x
          induction n generalizing x with
          | zero => simp
          | succ n ih =>
            rw [zpow_add_one, Equiv.Perm.mul_apply, ih (σ x), hstep x]
          | pred n ih =>
            have hprev : toFin (σ⁻¹ x) = toFin x := by
              have := hstep (σ⁻¹ x)
              simpa using this.symm
            rw [zpow_sub_one, Equiv.Perm.mul_apply, ih (σ⁻¹ x), hprev]
        let φ : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin (k + 1) :=
          Quotient.lift toFin fun a b hab => by
            obtain ⟨n, rfl⟩ := hab
            exact (hinv n a).symm
        have hsurj : Function.Surjective φ := by
          intro c
          refine ⟨Quotient.mk'' ⟨2 * c.val, by omega⟩, ?_⟩
          ext
          change toFinVal (2 * c.val) = c.val
          have hc := c.isLt
          simp only [toFinVal]
          split_ifs <;> omega
        have hinj : Function.Injective φ := by
          intro q1 q2 hq
          induction q1 using Quotient.inductionOn' with | h x =>
          induction q2 using Quotient.inductionOn' with | h y =>
          apply Quotient.sound'
          change ∃ n : ℤ, (σ ^ n) x = y
          have hxyv : toFinVal x.val = toFinVal y.val := congrArg Fin.val hq
          have hxlt := x.isLt
          have hylt := y.isLt
          by_cases hx : x.val < 2 * k
          · have hy : y.val < 2 * k := by
              by_contra hy
              simp only [toFinVal, hx, hy, ↓reduceIte] at hxyv
              omega
            simp only [toFinVal, hx, hy, ↓reduceIte] at hxyv
            by_cases hpar : x.val = y.val
            · exact ⟨0, by simp [Fin.ext hpar]⟩
            · refine ⟨1, ?_⟩
              ext
              change fVal x.val = y.val
              simp only [fVal, hx, ↓reduceIte]
              split_ifs <;> omega
          · have hy : ¬ y.val < 2 * k := by
              intro hy
              simp only [toFinVal, hx, hy, ↓reduceIte] at hxyv
              omega
            have hpow : ∀ t : ℕ, ∀ z : Fin m, 2 * k ≤ z.val → z.val + t < m →
                ((σ ^ (t : ℤ)) z).val = z.val + t := by
              intro t
              induction t with
              | zero => intro z _ _; simp
              | succ t iht =>
                intro z hz hzt
                rw [Nat.cast_succ, add_comm (t : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
                have hz' := iht z hz (by omega)
                change fVal ((σ ^ (t : ℤ)) z).val = z.val + (t + 1)
                simp only [fVal]
                split_ifs <;> omega
            by_cases hle : x.val ≤ y.val
            · refine ⟨(y.val - x.val : ℕ), ?_⟩
              ext
              have := hpow (y.val - x.val) x (by omega) (by omega)
              omega
            · refine ⟨-((x.val - y.val : ℕ) : ℤ), ?_⟩
              have h := hpow (x.val - y.val) y (by omega) (by omega)
              have h' : (σ ^ ((x.val - y.val : ℕ) : ℤ)) y = x := Fin.ext (by omega)
              rw [zpow_neg]
              have h'' : ((σ ^ ((x.val - y.val : ℕ) : ℤ))⁻¹)
                  ((σ ^ ((x.val - y.val : ℕ) : ℤ)) y) = y := by
                rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
              rwa [h'] at h''
        rw [Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩), Nat.card_fin]
      · rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨x, hx⟩ => ?_⟩
        have hxv : fVal x.val = x.val := congrArg Fin.val hx
        have hxlt := x.isLt
        simp only [fVal] at hxv
        split_ifs at hxv <;> omega
    exact Fintype.card_pos_iff.mpr hne

/-- **Unimodality of fixed-point counts for permutations with a given number of cycles.** Write
$a(n, k, j)$ for the number of permutations of an $n$-element set with exactly $k$ cycles (fixed
points counted as cycles of length one) and exactly $j$ fixed points. If $k \le n$, then there is
an $m \le k$ such that $j \mapsto a(n, k, j)$ is weakly increasing on $\{0, \dots, m\}$ and weakly
decreasing on $\{m, \dots, k\}$, and every $i \le k$ with $a(n, k, i) = a(n, k, m)$ is $m$ or
$m + 1$.

The paper's "SLC" conclusion is not stated (the abbreviation is not defined in the extracted
statement).

Source: Moussa Benoumhani, *The Distribution of the Number of Fixed Points in k-Permutations*,
INTEGERS 24 (2024), Article A54, Corollary 2 (`integers-2024-A54-cor-2`). -/
public theorem kPermFixedPointCount_unimodal {n k : ℕ} (hkn : k ≤ n) :
    ∃ m ≤ k, MonotoneOn (kPermFixedPointCount n k ·) (Set.Icc 0 m) ∧
      AntitoneOn (kPermFixedPointCount n k ·) (Set.Icc m k) ∧
      ∀ i ≤ k, kPermFixedPointCount n k i = kPermFixedPointCount n k m →
        i = m ∨ i = m + 1 := by
  by_cases hkeq : k = n
  · subst hkeq
    refine ⟨k, le_rfl, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      rcases hx with ⟨hx1, hx2⟩
      rcases hy with ⟨hy1, hy2⟩
      dsimp only
      by_cases hyk : y = k
      · subst hyk
        rw [kPermFixedPointCount_eq_choose_mul_derangement (le_refl y), Nat.choose_self,
          Nat.sub_self, one_mul, kPermFixedPointCount_zero_zero_zero]
        by_cases hxy' : x = y
        · subst hxy'
          rw [kPermFixedPointCount_eq_choose_mul_derangement (le_refl x), Nat.choose_self,
            Nat.sub_self, one_mul, kPermFixedPointCount_zero_zero_zero]
        · rw [kPermFixedPointCount_eq_choose_mul_derangement hx2,
            derangementCount_eq_zero_of_lt (by omega), mul_zero]
          exact Nat.zero_le 1
      · rw [kPermFixedPointCount_eq_choose_mul_derangement hx2,
          derangementCount_eq_zero_of_lt (by omega), mul_zero]
        exact Nat.zero_le _
    · intro x hx y hy _
      rcases hx with ⟨hx1, hx2⟩
      rcases hy with ⟨hy1, hy2⟩
      have : x = y := by omega
      subst this
      exact le_rfl
    · intro i hi heq
      by_cases hik : i = k
      · exact Or.inl hik
      · rw [kPermFixedPointCount_eq_choose_mul_derangement hi,
          derangementCount_eq_zero_of_lt (by omega), mul_zero,
          kPermFixedPointCount_eq_choose_mul_derangement (le_refl k), Nat.choose_self,
          Nat.sub_self, one_mul, kPermFixedPointCount_zero_zero_zero] at heq
        omega
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨0, le_rfl, ?_, ?_, ?_⟩
    · intro x hx y hy _
      rcases hx with ⟨hx1, hx2⟩
      rcases hy with ⟨hy1, hy2⟩
      have : x = y := by omega
      subst this; exact le_rfl
    · intro x hx y hy _
      rcases hx with ⟨hx1, hx2⟩
      rcases hy with ⟨hy1, hy2⟩
      have : x = y := by omega
      subst this; exact le_rfl
    · intro i hi _; left; omega
  -- Main case: `1 ≤ k < n`.
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hklt : k < n := lt_of_le_of_ne hkn hkeq
  let L := 2 * k - n
  let R := k - 1
  have hLR : L ≤ R := by omega
  let d := R - L
  have ha_zero_lt : ∀ j < L, kPermFixedPointCount n k j = 0 := by
    intro j hj
    rw [kPermFixedPointCount_eq_choose_mul_derangement (by omega),
      derangementCount_eq_zero_of_lt (by omega), mul_zero]
  have ha_zero_k : kPermFixedPointCount n k k = 0 := by
    rw [kPermFixedPointCount_eq_choose_mul_derangement le_rfl, Nat.sub_self]
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
    rw [hm, derangementCount_succ_zero', mul_zero]
  have ha_pos : ∀ j, L ≤ j → j ≤ R → 0 < kPermFixedPointCount n k j := by
    intro j hjL hjR
    rw [kPermFixedPointCount_eq_choose_mul_derangement (by omega)]
    exact Nat.mul_pos (Nat.choose_pos (by omega))
      (derangementCount_pos_of_two_mul_le (by omega) (by omega))
  -- Build the shifted polynomial `Q` of degree `d` whose coefficients are `a(n, k, L + i)`.
  let P : ℝ[X] := ∑ j ∈ Finset.range (k + 1), C (kPermFixedPointCount n k j : ℝ) * X ^ j
  have hPsplit : P.Splits := kPermFixedPointPolynomial_real_roots hk1 hkn
  let Q : ℝ[X] :=
    ∑ i ∈ Finset.range (d + 1), C (kPermFixedPointCount n k (L + i) : ℝ) * X ^ i
  have hQcoeff : ∀ i, Q.coeff i =
      if i ≤ d then (kPermFixedPointCount n k (L + i) : ℝ) else 0 := by
    intro i
    simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
      Nat.lt_succ_iff]
  have hPQ : P = X ^ L * Q := by
    ext j
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
      Nat.lt_succ_iff, coeff_X_pow_mul']
    split_ifs with h1 h2
    · by_cases hjk : j = k
      · subst hjk
        rw [ha_zero_k, hQcoeff, ite_eq_right (by omega), Nat.cast_zero]
      · rw [hQcoeff, ite_eq_left (by omega), Nat.add_sub_of_le h2]
    · by_cases hjk : j = k
      · subst hjk; simp [ha_zero_k]
      · rw [ha_zero_lt j (by omega), Nat.cast_zero]
    · rw [hQcoeff, ite_eq_right (by omega)]
    · rfl
  have hQdeg : Q.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) ?_
    · rw [hQcoeff, ite_eq_right (by omega)]
    · refine le_natDegree_of_ne_zero ?_
      rw [hQcoeff, ite_eq_left le_rfl]
      exact_mod_cast (ha_pos (L + d) (by omega) (by omega)).ne'
  have hQne : Q ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℝ[X] => p.coeff d) h0
    rw [coeff_zero, hQcoeff, ite_eq_left le_rfl] at this
    exact (ha_pos (L + d) (by omega) (by omega)).ne' (by exact_mod_cast this)
  have hPne : P ≠ 0 := by
    rw [hPQ]
    exact mul_ne_zero (pow_ne_zero L X_ne_zero) hQne
  have hQsplit : Q.Splits := hPsplit.of_dvd hPne (hPQ ▸ dvd_mul_left Q (X ^ L))
  let b : ℕ → ℝ := fun i => (kPermFixedPointCount n k (L + i) : ℝ)
  have hbpos : ∀ i ≤ d, 0 < b i := fun i hi => by
    dsimp only [b]
    exact_mod_cast ha_pos (L + i) (by omega) (by omega)
  have hbnewton : ∀ j, 1 ≤ j → j ≤ d - 1 →
      ((j + 1 : ℝ) / j) * (((d : ℝ) - j + 1) / ((d : ℝ) - j)) * (b (j - 1) * b (j + 1)) ≤
        b j ^ 2 := by
    intro j hj1 hjd
    have hd2 : 2 ≤ d := by omega
    have hN := newton_inequality_of_real_roots hd2 hQdeg hQsplit hj1 hjd
    simpa [b, hQcoeff, show j - 1 ≤ d by omega, show j ≤ d by omega, show j + 1 ≤ d by omega]
      using hN
  obtain ⟨m₀, hm₀d, hmono, hanti⟩ := unimodal_of_newton_inequalities hbpos hbnewton
  refine ⟨L + m₀, by omega, ?_, ?_, ?_⟩
  · -- `MonotoneOn` on `[0, L + m₀]`
    intro x hx y hy hxy
    rcases hx with ⟨hx1, hx2⟩
    rcases hy with ⟨hy1, hy2⟩
    dsimp only
    by_cases hxL : x < L
    · rw [ha_zero_lt x hxL]; exact Nat.zero_le _
    · have hx' : x - L ∈ Set.Icc 0 m₀ := ⟨Nat.zero_le _, by omega⟩
      have hy' : y - L ∈ Set.Icc 0 m₀ := ⟨Nat.zero_le _, by omega⟩
      have hle : b (x - L) ≤ b (y - L) := hmono.monotoneOn hx' hy' (by omega)
      dsimp only [b] at hle
      have hle' : kPermFixedPointCount n k (L + (x - L)) ≤
          kPermFixedPointCount n k (L + (y - L)) := by exact_mod_cast hle
      rwa [Nat.add_sub_of_le (by omega), Nat.add_sub_of_le (by omega)] at hle'
  · -- `AntitoneOn` on `[L + m₀, k]`
    intro x hx y hy hxy
    rcases hx with ⟨hx1, hx2⟩
    rcases hy with ⟨hy1, hy2⟩
    dsimp only
    by_cases hyk : y = k
    · subst hyk; rw [ha_zero_k]; exact Nat.zero_le _
    · have hx' : x - L ∈ Set.Icc m₀ d := ⟨by omega, by omega⟩
      have hy' : y - L ∈ Set.Icc m₀ d := ⟨by omega, by omega⟩
      have hge : b (y - L) ≤ b (x - L) := by
        rcases hanti with hstrict | ⟨hm₀lt, heq, hstrict⟩
        · exact hstrict.antitoneOn hx' hy' (by omega)
        · by_cases hxm : x - L = m₀
          · by_cases hym : y - L = m₀
            · rw [hxm, hym]
            · rw [hxm, heq]
              exact hstrict.antitoneOn ⟨le_rfl, by omega⟩ ⟨by omega, hy'.2⟩ (by omega)
          · exact hstrict.antitoneOn ⟨by omega, hx'.2⟩ ⟨by omega, hy'.2⟩ (by omega)
      dsimp only [b] at hge
      have hge' : kPermFixedPointCount n k (L + (y - L)) ≤
          kPermFixedPointCount n k (L + (x - L)) := by exact_mod_cast hge
      rwa [Nat.add_sub_of_le (by omega), Nat.add_sub_of_le (by omega)] at hge'
  · -- Peak uniqueness: `a i = a (L + m₀) → i = L + m₀ ∨ i = L + m₀ + 1`
    intro i hi heq
    have hpos_m : 0 < kPermFixedPointCount n k (L + m₀) := ha_pos (L + m₀) (by omega) (by omega)
    have hiL : L ≤ i := by
      by_contra hlt
      rw [ha_zero_lt i (by omega)] at heq
      omega
    have hiR : i ≤ R := by
      by_contra hgt
      have hik : i = k := by omega
      rw [hik, ha_zero_k] at heq
      omega
    have hbi : b (i - L) = b m₀ := by
      change (kPermFixedPointCount n k (L + (i - L)) : ℝ) = _
      rw [Nat.add_sub_of_le hiL, heq]
    rcases lt_trichotomy (i - L) m₀ with hlt | heq' | hgt
    · exact absurd hbi
        (ne_of_lt (hmono ⟨Nat.zero_le _, hlt.le⟩ ⟨Nat.zero_le _, le_rfl⟩ hlt))
    · left; omega
    · rcases hanti with hstrict | ⟨hm₀lt, _, hstrict⟩
      · exact absurd hbi (ne_of_lt (hstrict ⟨le_rfl, hm₀d⟩ ⟨hgt.le, by omega⟩ hgt))
      · by_cases h1 : i - L = m₀ + 1
        · right; omega
        · have hgt' : m₀ + 1 < i - L := by omega
          have hlt' := hstrict ⟨le_rfl, by omega⟩ ⟨hgt'.le, by omega⟩ hgt'
          linarith

/-! ### Central limit theorem for polynomials with nonpositive real roots -/

private lemma coeff_prod_X_sub_C_nonneg (s : Multiset ℝ) (hs : ∀ r ∈ s, r ≤ 0) (j : ℕ) :
    0 ≤ (s.map fun r => X - C r).prod.coeff j := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> norm_num
  | cons a s ih =>
    have ha : a ≤ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ r ∈ s, r ≤ 0 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul]
    rcases j with _ | j
    · simp only [coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub]
      have h0 := ih hs' 0
      nlinarith
    · simp only [coeff_sub, coeff_X_mul, coeff_C_mul]
      have h1 := ih hs' j
      have h2 := ih hs' (j + 1)
      nlinarith

private lemma eval_one_prod_X_sub_C_pos (s : Multiset ℝ) (hs : ∀ r ∈ s, r ≤ 0) :
    0 < (s.map fun r => X - C r).prod.eval 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≤ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ r ∈ s, r ≤ 0 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos (by linarith) (ih hs')

private lemma eval_one_ne_zero_of_splits_nonpos {p : ℝ[X]} (hp : p.Splits)
    (hnonpos : ∀ r ∈ p.roots, r ≤ 0) (hne : p ≠ 0) : p.eval 1 ≠ 0 := by
  rw [hp.eq_prod_roots, eval_mul, eval_C]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hne) (eval_one_prod_X_sub_C_pos p.roots hnonpos).ne'

private lemma coeff_div_eval_one_nonneg {p : ℝ[X]} (hp : p.Splits)
    (hnonpos : ∀ r ∈ p.roots, r ≤ 0) (hne : p ≠ 0) (j : ℕ) :
    0 ≤ p.coeff j / p.eval 1 := by
  have hfac := hp.eq_prod_roots
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have h1 : p.coeff j = p.leadingCoeff * (p.roots.map fun r => X - C r).prod.coeff j := by
    conv_lhs => rw [hfac]
    rw [coeff_C_mul]
  have h2 : p.eval 1 = p.leadingCoeff * (p.roots.map fun r => X - C r).prod.eval 1 := by
    conv_lhs => rw [hfac]
    rw [eval_mul, eval_C]
  rw [h1, h2, mul_div_mul_left _ _ hlc]
  exact div_nonneg (coeff_prod_X_sub_C_nonneg p.roots hnonpos j)
    (eval_one_prod_X_sub_C_pos p.roots hnonpos).le

private lemma hasDerivAt_sum_inv_one (s : Multiset ℝ) (hx : ∀ z ∈ s, (1 : ℝ) ≠ z) :
    HasDerivAt (fun y => (s.map fun z => (y - z)⁻¹).sum)
      (-(s.map fun z => ((1 - z) ^ 2)⁻¹).sum) 1 := by
  induction s using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const (1 : ℝ) (0 : ℝ)
  | cons a s ih =>
    have h1 : HasDerivAt (fun y => (y - a)⁻¹) (-((1 - a) ^ 2)⁻¹) 1 := by
      have := HasDerivAt.inv (HasDerivAt.sub_const a (hasDerivAt_id (1 : ℝ)))
        (sub_ne_zero.mpr (hx a (by simp)))
      exact this.congr_deriv (by simp [neg_div])
    have h2 := ih (fun z hz => hx z (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (HasDerivAt.add h1 h2).congr_deriv (by ring)

private lemma mean_and_var_of_splits_nonpos {p : ℝ[X]} (hp : p.Splits)
    (hnonpos : ∀ r ∈ p.roots, r ≤ 0) (hne : p ≠ 0) :
    p.derivative.eval 1 / p.eval 1 = (p.roots.map fun r => (1 - r)⁻¹).sum ∧
    p.derivative.eval 1 / p.eval 1 + p.derivative.derivative.eval 1 / p.eval 1 -
        (p.derivative.eval 1 / p.eval 1) ^ 2 =
      (p.roots.map fun r => (1 - r)⁻¹ * (1 - (1 - r)⁻¹)).sum := by
  have hp1 : p.eval 1 ≠ 0 := eval_one_ne_zero_of_splits_nonpos hp hnonpos hne
  have hroot : ∀ z ∈ p.roots, (1 : ℝ) ≠ z := fun z hz => by
    have := hnonpos z hz; linarith
  set S : ℝ → ℝ := fun y => (p.roots.map fun z => (y - z)⁻¹).sum with hS
  have hlog : ∀ᶠ y in 𝓝 (1 : ℝ), (derivative p).eval y = p.eval y * S y := by
    filter_upwards [p.continuous.continuousAt.eventually_ne hp1] with y hy
    simpa only [one_div] using hp.eval_derivative_eq_eval_mul_sum hy
  have hfirst : (derivative p).eval 1 = p.eval 1 * S 1 := hlog.self_of_nhds
  have hμ : p.derivative.eval 1 / p.eval 1 = S 1 := by
    rw [hfirst, mul_div_cancel_left₀ _ hp1]
  have hprod : HasDerivAt (fun y => p.eval y * S y)
      ((derivative p).eval 1 * S 1 +
        p.eval 1 * -(p.roots.map fun z => ((1 - z) ^ 2)⁻¹).sum) 1 :=
    HasDerivAt.mul (p.hasDerivAt 1) (hasDerivAt_sum_inv_one p.roots hroot)
  have hd2 : HasDerivAt (fun y => (derivative p).eval y)
      ((derivative (derivative p)).eval 1) 1 := (derivative p).hasDerivAt 1
  have hsecond : (derivative (derivative p)).eval 1 =
      (derivative p).eval 1 * S 1 +
        p.eval 1 * -(p.roots.map fun z => ((1 - z) ^ 2)⁻¹).sum :=
    hd2.unique (HasDerivAt.congr_of_eventuallyEq hprod hlog)
  refine ⟨hμ, ?_⟩
  have h2 : p.derivative.derivative.eval 1 / p.eval 1 - (p.derivative.eval 1 / p.eval 1) ^ 2 =
      -(p.roots.map fun z => ((1 - z) ^ 2)⁻¹).sum := by
    rw [hsecond, hfirst]
    field_simp [hp1]
    ring
  have hsum : (p.roots.map fun r => (1 - r)⁻¹ * (1 - (1 - r)⁻¹)).sum =
      S 1 - (p.roots.map fun z => ((1 - z) ^ 2)⁻¹).sum := by
    rw [hS]
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      have hsq : ((1 - a) ^ 2)⁻¹ = (1 - a)⁻¹ * (1 - a)⁻¹ := by rw [pow_two, mul_inv]
      rw [hsq]
      ring
  linarith

private lemma norm_multiset_prod_le_one {α : Type*} (s : Multiset α) (f : α → ℂ)
    (hf : ∀ a ∈ s, ‖f a‖ ≤ 1) : ‖(s.map f).prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    have h1 := hf a (Multiset.mem_cons_self a s)
    have h2 := ih fun b hb => hf b (Multiset.mem_cons_of_mem hb)
    nlinarith [norm_nonneg (s.map f).prod]

private lemma norm_multiset_prod_sub_prod_le {α : Type*} (s : Multiset α) (g h : α → ℂ)
    (hg : ∀ a ∈ s, ‖g a‖ ≤ 1) (hh : ∀ a ∈ s, ‖h a‖ ≤ 1) :
    ‖(s.map g).prod - (s.map h).prod‖ ≤ (s.map fun a => ‖g a - h a‖).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.sum_cons]
    have hga : ‖g a‖ ≤ 1 := hg a (Multiset.mem_cons_self a s)
    have hha : ‖h a‖ ≤ 1 := hh a (Multiset.mem_cons_self a s)
    have hgs : ∀ b ∈ s, ‖g b‖ ≤ 1 := fun b hb => hg b (Multiset.mem_cons_of_mem hb)
    have hhs : ∀ b ∈ s, ‖h b‖ ≤ 1 := fun b hb => hh b (Multiset.mem_cons_of_mem hb)
    have hsplit : g a * (s.map g).prod - h a * (s.map h).prod =
        (g a - h a) * (s.map g).prod + h a * ((s.map g).prod - (s.map h).prod) := by ring
    rw [hsplit]
    calc
      ‖(g a - h a) * (s.map g).prod + h a * ((s.map g).prod - (s.map h).prod)‖
          ≤ ‖(g a - h a) * (s.map g).prod‖ + ‖h a * ((s.map g).prod - (s.map h).prod)‖ :=
        norm_add_le _ _
      _ = ‖g a - h a‖ * ‖(s.map g).prod‖ +
          ‖h a‖ * ‖(s.map g).prod - (s.map h).prod‖ := by
        rw [norm_mul, norm_mul]
      _ ≤ ‖g a - h a‖ * 1 + 1 * ‖(s.map g).prod - (s.map h).prod‖ := by
        gcongr
        · exact norm_multiset_prod_le_one s g hgs
      _ ≤ ‖g a - h a‖ + (s.map fun b => ‖g b - h b‖).sum := by
        linarith [ih hgs hhs]

private lemma norm_exp_sub_quad_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 := by
  have h := Complex.exp_bound hz (n := 3) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)) = 1 + z + z ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have hc : ((Nat.succ 3 : ℝ) * ((Nat.factorial 3 : ℝ) * 3)⁻¹) ≤ 1 := by
    norm_num [Nat.factorial]
  exact h.trans (mul_le_of_le_one_right (by positivity) hc)

private lemma norm_exp_sub_lin_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z)‖ ≤ ‖z‖ ^ 2 := by
  have h := Complex.exp_bound hz (n := 2) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, z ^ m / (m.factorial : ℂ)) = 1 + z := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have hc : ((Nat.succ 2 : ℝ) * ((Nat.factorial 2 : ℝ) * 2)⁻¹) ≤ 1 := by
    norm_num [Nat.factorial]
  exact h.trans (mul_le_of_le_one_right (by positivity) hc)

private lemma norm_bernoulliCharFun_sub_exp_le {q θ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hθ : |θ| ≤ 1) :
    ‖((1 - q : ℝ) : ℂ) * Complex.exp (-((q * θ : ℝ) : ℂ) * Complex.I) +
        (q : ℂ) * Complex.exp (((1 - q) * θ : ℝ) * Complex.I) -
        Complex.exp (-((q * (1 - q) * θ ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      q * (1 - q) * (|θ| ^ 3 + θ ^ 4 / 4) := by
  set z₁ : ℂ := -((q * θ : ℝ) : ℂ) * Complex.I
  set z₂ : ℂ := ((1 - q) * θ : ℝ) * Complex.I
  set z₃ : ℂ := -((q * (1 - q) * θ ^ 2 / 2 : ℝ) : ℂ)
  have hz₁ : ‖z₁‖ = q * |θ| := by
    simp only [z₁, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
      mul_one, abs_of_nonneg hq0]
  have hz₂ : ‖z₂‖ = (1 - q) * |θ| := by
    simp only [z₂, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_of_nonneg (sub_nonneg.mpr hq1)]
  have hv_le : q * (1 - q) ≤ 1 := by nlinarith
  have hv_nonneg : 0 ≤ q * (1 - q) := mul_nonneg hq0 (sub_nonneg.mpr hq1)
  have hz₃ : ‖z₃‖ = q * (1 - q) * θ ^ 2 / 2 := by
    simp only [z₃, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  have hz₁_le : ‖z₁‖ ≤ 1 := by rw [hz₁]; nlinarith [abs_nonneg θ]
  have hz₂_le : ‖z₂‖ ≤ 1 := by rw [hz₂]; nlinarith [abs_nonneg θ]
  have hθ2 : θ ^ 2 ≤ 1 := by nlinarith [sq_abs θ, abs_nonneg θ]
  have hz₃_le : ‖z₃‖ ≤ 1 := by rw [hz₃]; nlinarith
  have h1 := norm_exp_sub_quad_le hz₁_le
  have h2 := norm_exp_sub_quad_le hz₂_le
  have h3 := norm_exp_sub_lin_le hz₃_le
  have hcancel :
      ((1 - q : ℝ) : ℂ) * (1 + z₁ + z₁ ^ 2 / 2) + (q : ℂ) * (1 + z₂ + z₂ ^ 2 / 2) =
        1 + z₃ := by
    simp only [z₁, z₂, z₃]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hdecomp :
      ((1 - q : ℝ) : ℂ) * Complex.exp z₁ + (q : ℂ) * Complex.exp z₂ - Complex.exp z₃ =
        ((1 - q : ℝ) : ℂ) * (Complex.exp z₁ - (1 + z₁ + z₁ ^ 2 / 2)) +
          (q : ℂ) * (Complex.exp z₂ - (1 + z₂ + z₂ ^ 2 / 2)) -
          (Complex.exp z₃ - (1 + z₃)) := by
    linear_combination hcancel
  rw [hdecomp]
  have hnorm1 : ‖((1 - q : ℝ) : ℂ)‖ = 1 - q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq1)]
  have hnorm2 : ‖(q : ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
  calc
    ‖((1 - q : ℝ) : ℂ) * (Complex.exp z₁ - (1 + z₁ + z₁ ^ 2 / 2)) +
        (q : ℂ) * (Complex.exp z₂ - (1 + z₂ + z₂ ^ 2 / 2)) -
        (Complex.exp z₃ - (1 + z₃))‖
        ≤ ‖((1 - q : ℝ) : ℂ) * (Complex.exp z₁ - (1 + z₁ + z₁ ^ 2 / 2)) +
            (q : ℂ) * (Complex.exp z₂ - (1 + z₂ + z₂ ^ 2 / 2))‖ +
          ‖Complex.exp z₃ - (1 + z₃)‖ := norm_sub_le _ _
    _ ≤ ‖((1 - q : ℝ) : ℂ)‖ * ‖Complex.exp z₁ - (1 + z₁ + z₁ ^ 2 / 2)‖ +
        ‖(q : ℂ)‖ * ‖Complex.exp z₂ - (1 + z₂ + z₂ ^ 2 / 2)‖ +
        ‖Complex.exp z₃ - (1 + z₃)‖ := by
      have := norm_add_le
        (((1 - q : ℝ) : ℂ) * (Complex.exp z₁ - (1 + z₁ + z₁ ^ 2 / 2)))
        ((q : ℂ) * (Complex.exp z₂ - (1 + z₂ + z₂ ^ 2 / 2)))
      rw [norm_mul, norm_mul] at this
      linarith
    _ ≤ (1 - q) * ‖z₁‖ ^ 3 + q * ‖z₂‖ ^ 3 + ‖z₃‖ ^ 2 := by
      rw [hnorm1, hnorm2]
      have hq1' : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      nlinarith
    _ = q * (1 - q) * (q ^ 2 + (1 - q) ^ 2) * |θ| ^ 3 +
        (q * (1 - q)) ^ 2 * θ ^ 4 / 4 := by
      rw [hz₁, hz₂, hz₃]; ring
    _ ≤ q * (1 - q) * 1 * |θ| ^ 3 + q * (1 - q) * θ ^ 4 / 4 := by
      have hqsq : q ^ 2 + (1 - q) ^ 2 ≤ 1 := by nlinarith
      have hsq : (q * (1 - q)) ^ 2 ≤ q * (1 - q) := by nlinarith
      have hθ3 : 0 ≤ |θ| ^ 3 := by positivity
      have hθ4 : 0 ≤ θ ^ 4 / 4 := by positivity
      nlinarith
    _ = q * (1 - q) * (|θ| ^ 3 + θ ^ 4 / 4) := by ring

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → MeasureTheory.Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma integral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → MeasureTheory.Measure α) (f : α → ℂ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : MeasureTheory.Integrable f (μ a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, MeasureTheory.Integrable f (μ i) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : ∀ t : Finset ι, (∀ i ∈ t, MeasureTheory.Integrable f (μ i)) →
        MeasureTheory.Integrable f (∑ i ∈ t, μ i) := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact (ht b (Finset.mem_insert_self b t)).add_measure
          (iht fun i hi => ht i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, MeasureTheory.integral_add_measure hfa (hsum_int s hfs), ih hfs,
      Finset.sum_insert ha]

private lemma multiset_sum_map_le_sum_map {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (h : ∀ a ∈ s, f a ≤ g a) : (s.map f).sum ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self a s))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

private lemma charFun_polyMeasure_eq {p : ℝ[X]} (hp : p.Splits)
    (hnonpos : ∀ r ∈ p.roots, r ≤ 0) (hne : p ≠ 0) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    let μ := p.derivative.eval 1 / p.eval 1
    let ν : MeasureTheory.Measure ℝ :=
      ∑ j ∈ Finset.range (p.natDegree + 1),
        ENNReal.ofReal (p.coeff j / p.eval 1) •
          MeasureTheory.Measure.dirac ((((j : ℕ) : ℝ) - μ) / σ)
    MeasureTheory.charFun ν t =
      (p.roots.map fun r =>
        ((1 - (1 - r)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-(((1 - r)⁻¹ * (t / σ) : ℝ) : ℂ) * Complex.I) +
          (((1 - r)⁻¹ : ℝ) : ℂ) *
            Complex.exp ((((1 - (1 - r)⁻¹) * (t / σ) : ℝ) : ℂ) * Complex.I)).prod := by
  intro μ ν
  have hp1 : p.eval 1 ≠ 0 := eval_one_ne_zero_of_splits_nonpos hp hnonpos hne
  have hp1C : ((p.eval 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp1
  rw [MeasureTheory.charFun_apply_real]
  -- Evaluate integral against finite sum of scaled Dirac measures.
  have hint : ∀ j ∈ Finset.range (p.natDegree + 1),
      MeasureTheory.Integrable (fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I))
        (ENNReal.ofReal (p.coeff j / p.eval 1) •
          MeasureTheory.Measure.dirac ((((j : ℕ) : ℝ) - μ) / σ)) := by
    intro j _
    exact (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finset_sum_measure' _ _ _ hint]
  have hterm : ∀ j ∈ Finset.range (p.natDegree + 1),
      ∫ x, Complex.exp (↑t * ↑x * Complex.I) ∂(ENNReal.ofReal (p.coeff j / p.eval 1) •
        MeasureTheory.Measure.dirac ((((j : ℕ) : ℝ) - μ) / σ)) =
        Complex.exp (-((t / σ * μ : ℝ) : ℂ) * Complex.I) *
          (((p.coeff j : ℝ) : ℂ) * (Complex.exp (((t / σ : ℝ) : ℂ) * Complex.I)) ^ j) /
            ((p.eval 1 : ℝ) : ℂ) := by
    intro j _
    rw [MeasureTheory.integral_smul_measure,
      ENNReal.toReal_ofReal (coeff_div_eval_one_nonneg hp hnonpos hne j),
      MeasureTheory.integral_dirac' _ _ (by fun_prop), Complex.real_smul]
    rw [← Complex.exp_nat_mul]
    have hexp :
        Complex.exp (↑t * ↑((((j : ℕ) : ℝ) - μ) / σ) * Complex.I) =
          Complex.exp (-((t / σ * μ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (↑j * (((t / σ : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      field_simp [hσC]
      ring
    rw [hexp, Complex.ofReal_div]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.mul_sum]
  set z : ℂ := Complex.exp (((t / σ : ℝ) : ℂ) * Complex.I)
  have hevalC :
      (∑ j ∈ Finset.range (p.natDegree + 1), ((p.coeff j : ℝ) : ℂ) * z ^ j) =
        (p.map (algebraMap ℝ ℂ)).eval z := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le
      (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.coeff_map]
  rw [hevalC]
  have hfac := hp.eq_prod_roots
  have hlc : ((p.leadingCoeff : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hne)
  have hnum : (p.map (algebraMap ℝ ℂ)).eval z =
      ((p.leadingCoeff : ℝ) : ℂ) * (p.roots.map fun r : ℝ => z - (r : ℂ)).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  have hden : ((p.eval 1 : ℝ) : ℂ) =
      ((p.leadingCoeff : ℝ) : ℂ) * (p.roots.map fun r : ℝ => ((1 - r : ℝ) : ℂ)).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map,
      Complex.ofReal_mul]
    congr 1
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Complex.ofReal_mul]
      rw [ih]
      simp
  have hμ : μ = (p.roots.map fun r => (1 - r)⁻¹).sum :=
    (mean_and_var_of_splits_nonpos hp hnonpos hne).1
  have hexp_prod :
      Complex.exp (-((t / σ * μ : ℝ) : ℂ) * Complex.I) =
        (p.roots.map fun r =>
          Complex.exp (-(((1 - r)⁻¹ * (t / σ) : ℝ) : ℂ) * Complex.I)).prod := by
    rw [hμ]
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
      rw [← ih, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  rw [hnum, hden, mul_div_assoc, mul_div_mul_left _ _ hlc, ← mul_div_assoc, hexp_prod]
  -- Combine the multiset products term-by-term.
  have hcombine : ∀ s : Multiset ℝ, (∀ r ∈ s, r ≤ 0) →
      (s.map fun r => Complex.exp (-(((1 - r)⁻¹ * (t / σ) : ℝ) : ℂ) * Complex.I)).prod *
          (s.map fun r : ℝ => z - (r : ℂ)).prod /
          (s.map fun r => ((1 - r : ℝ) : ℂ)).prod =
        (s.map fun r =>
          ((1 - (1 - r)⁻¹ : ℝ) : ℂ) *
              Complex.exp (-(((1 - r)⁻¹ * (t / σ) : ℝ) : ℂ) * Complex.I) +
            (((1 - r)⁻¹ : ℝ) : ℂ) *
              Complex.exp ((((1 - (1 - r)⁻¹) * (t / σ) : ℝ) : ℂ) * Complex.I)).prod := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha : a ≤ 0 := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ r ∈ s, r ≤ 0 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [mul_mul_mul_comm, mul_div_mul_comm, ih hs']
      congr 1
      have h1a : (1 - a : ℝ) ≠ 0 := by linarith
      have h1aC : ((1 - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1a
      have hexp_mul :
          Complex.exp (-(((1 - a)⁻¹ * (t / σ) : ℝ) : ℂ) * Complex.I) * z =
            Complex.exp (((1 - (1 - a)⁻¹) * (t / σ) : ℝ) * Complex.I) := by
        simp only [z]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hneg_a : (1 - (1 - a)⁻¹ : ℝ) = -a / (1 - a) := by
        field_simp [h1a]
        ring
      rw [mul_sub, sub_div, hexp_mul, hneg_a]
      push_cast
      field_simp [h1aC]
      ring
  exact hcombine p.roots hnonpos

/-- **Central limit theorem for polynomials with nonpositive real zeros.** Let $(Q_n)_{n \ge 0}$
be real polynomials such that every $Q_n$ has only real zeros and all of them are $\le 0$. Put
$\mu_n = Q_n'(1) / Q_n(1)$ and $\sigma_n^2 = Q_n'(1) / Q_n(1) + Q_n''(1) / Q_n(1) - \mu_n^2$, and
let $\sigma_n = \sqrt{\sigma_n^2}$. If $\sigma_n^2 \to \infty$ as $n \to \infty$, then for every
real $x$, the sum of the coefficients of $X^j$ in $Q_n$ over the indices $0 \le j \le \deg Q_n$
with $(j - \mu_n) / \sigma_n \le x$, divided by $Q_n(1)$, tends to $\Phi(x)$ as $n \to \infty$,
where $\Phi$ is the distribution function of the standard normal distribution.

The source asks for negative zeros; zeros at $0$ are also allowed here, since $Q_n = X^m R_n$ only
shifts the coefficient distribution by $m$ and leaves $\sigma_n^2$ unchanged. The local limit
theorem that accompanies this result in the source is not stated.

Source: Moussa Benoumhani, *The Distribution of the Number of Fixed Points in k-Permutations*,
INTEGERS 24 (2024), Article A54, Theorem 5 (`integers-2024-A54-thm-5`). -/
public theorem coeff_tendsto_gaussian_cdf_of_neg_real_roots (Q : ℕ → ℝ[X])
    (hsplit : ∀ n, (Q n).Splits) (hnonpos : ∀ n, ∀ r ∈ (Q n).roots, r ≤ 0) :
    let μ : ℕ → ℝ := fun n => (Q n).derivative.eval 1 / (Q n).eval 1
    let σ2 : ℕ → ℝ := fun n =>
      (Q n).derivative.eval 1 / (Q n).eval 1 +
        (Q n).derivative.derivative.eval 1 / (Q n).eval 1 - μ n ^ 2
    Tendsto σ2 atTop atTop → ∀ x : ℝ,
      Tendsto (fun n => (∑ j ∈ Finset.range ((Q n).natDegree + 1) with
          (((j : ℕ) : ℝ) - μ n) / Real.sqrt (σ2 n) ≤ x, (Q n).coeff j) / (Q n).eval 1)
        atTop (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x)) := by
  intro μ σ2 hσ2 x
  classical
  -- Construct the sequence of standardized probability measures `ν n`.
  have hprob : ∀ n, 0 < σ2 n →
      MeasureTheory.IsProbabilityMeasure
        (∑ j ∈ Finset.range ((Q n).natDegree + 1),
          ENNReal.ofReal ((Q n).coeff j / (Q n).eval 1) •
            MeasureTheory.Measure.dirac ((((j : ℕ) : ℝ) - μ n) / Real.sqrt (σ2 n))) := by
    intro n hpos
    have hne : Q n ≠ 0 := by
      intro h0
      simp [σ2, μ, h0] at hpos
    have hp1 : (Q n).eval 1 ≠ 0 :=
      eval_one_ne_zero_of_splits_nonpos (hsplit n) (hnonpos n) hne
    refine ⟨?_⟩
    rw [finset_sum_measure_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      coeff_div_eval_one_nonneg (hsplit n) (hnonpos n) hne j),
      ← Finset.sum_div]
    have hsum : ∑ j ∈ Finset.range ((Q n).natDegree + 1), (Q n).coeff j = (Q n).eval 1 := by
      simpa using (Polynomial.eval_eq_sum_range (p := Q n) (1 : ℝ)).symm
    rw [hsum, div_self hp1, ENNReal.ofReal_one]
  let ν : ℕ → MeasureTheory.ProbabilityMeasure ℝ := fun n =>
    if h : 0 < σ2 n then
      ⟨∑ j ∈ Finset.range ((Q n).natDegree + 1),
        ENNReal.ofReal ((Q n).coeff j / (Q n).eval 1) •
          MeasureTheory.Measure.dirac ((((j : ℕ) : ℝ) - μ n) / Real.sqrt (σ2 n)),
       hprob n h⟩
    else ⟨MeasureTheory.Measure.dirac 0, inferInstance⟩
  let γ : MeasureTheory.ProbabilityMeasure ℝ :=
    ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩
  -- Step 1: weak convergence `ν n → γ` via characteristic functions.
  have hweak : Tendsto ν atTop (𝓝 γ) := by
    rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro t
    have hcharγ : MeasureTheory.charFun (γ : MeasureTheory.Measure ℝ) t =
        Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) := by
      change MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) t = _
      rw [ProbabilityTheory.charFun_gaussianReal]
      simp
    rw [hcharγ]
    -- Bound `‖charFun (ν n) t - exp (-t^2 / 2)‖` by `|t|^3 / √(σ2 n) + t^4 / (4 * σ2 n)`.
    have hsqrt_top : Tendsto (fun n => Real.sqrt (σ2 n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hσ2
    have hbound_lim : Tendsto (fun n => |t| ^ 3 / Real.sqrt (σ2 n) + t ^ 4 / (4 * σ2 n))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => |t| ^ 3 / Real.sqrt (σ2 n)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsqrt_top
      have h2 : Tendsto (fun n => t ^ 4 / (4 * σ2 n)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hσ2.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
      simpa using h1.add h2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ hbound_lim
    have hev_pos : ∀ᶠ n in atTop, 0 < σ2 n := hσ2.eventually_gt_atTop 0
    have hev_t : ∀ᶠ n in atTop, |t| ≤ Real.sqrt (σ2 n) :=
      hsqrt_top.eventually_ge_atTop |t|
    filter_upwards [hev_pos, hev_t] with n hpos ht
    have hne : Q n ≠ 0 := by
      intro h0
      simp [σ2, μ, h0] at hpos
    have hσpos : 0 < Real.sqrt (σ2 n) := Real.sqrt_pos.mpr hpos
    have hνeq : (ν n : MeasureTheory.Measure ℝ) =
        ∑ j ∈ Finset.range ((Q n).natDegree + 1),
          ENNReal.ofReal ((Q n).coeff j / (Q n).eval 1) •
            MeasureTheory.Measure.dirac ((((j : ℕ) : ℝ) - μ n) / Real.sqrt (σ2 n)) := by
      simp [ν, hpos]
    rw [hνeq, charFun_polyMeasure_eq (hsplit n) (hnonpos n) hne hσpos t]
    set θ : ℝ := t / Real.sqrt (σ2 n)
    have hθ_le : |θ| ≤ 1 := by
      rw [abs_div, abs_of_pos hσpos, div_le_one hσpos]
      exact ht
    have hvar : σ2 n =
        ((Q n).roots.map fun r => (1 - r)⁻¹ * (1 - (1 - r)⁻¹)).sum :=
      (mean_and_var_of_splits_nonpos (hsplit n) (hnonpos n) hne).2
    have hexp_eq : Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) =
        ((Q n).roots.map fun r =>
          Complex.exp (-(((1 - r)⁻¹ * (1 - (1 - r)⁻¹) * θ ^ 2 / 2 : ℝ) : ℂ))).prod := by
      have hsum :
          (((Q n).roots.map fun r =>
            -((1 - r)⁻¹ * (1 - (1 - r)⁻¹) * θ ^ 2 / 2 : ℝ) : Multiset ℝ).sum : ℂ) =
          -((t ^ 2 / 2 : ℝ) : ℂ) := by
        have h1 : ((Q n).roots.map fun r =>
            -((1 - r)⁻¹ * (1 - (1 - r)⁻¹) * θ ^ 2 / 2 : ℝ)).sum =
            -(σ2 n * θ ^ 2 / 2) := by
          rw [hvar]
          induction (Q n).roots using Multiset.induction_on with
          | empty => simp
          | cons a s ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            linarith
        rw [h1]
        have hsq : Real.sqrt (σ2 n) ^ 2 = σ2 n := Real.sq_sqrt hpos.le
        have h2 : σ2 n * θ ^ 2 / 2 = t ^ 2 / 2 := by
          simp only [θ, div_pow, hsq]
          field_simp [hpos.ne']
        rw [h2]
        push_cast
        rfl
      rw [← hsum]
      induction (Q n).roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Complex.ofReal_add]
        rw [Complex.exp_add, ih, Complex.ofReal_neg]
    rw [hexp_eq]
    have hq_bounds : ∀ r ∈ (Q n).roots, 0 ≤ (1 - r)⁻¹ ∧ (1 - r)⁻¹ ≤ 1 := by
      intro r hr
      have h1r : 1 ≤ 1 - r := by linarith [hnonpos n r hr]
      exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ h1r⟩
    have hg_le : ∀ r ∈ (Q n).roots,
        ‖((1 - (1 - r)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-(((1 - r)⁻¹ * θ : ℝ) : ℂ) * Complex.I) +
          (((1 - r)⁻¹ : ℝ) : ℂ) *
            Complex.exp ((((1 - (1 - r)⁻¹) * θ : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
      intro r hr
      obtain ⟨hq0, hq1⟩ := hq_bounds r hr
      calc
        ‖((1 - (1 - r)⁻¹ : ℝ) : ℂ) *
              Complex.exp (-(((1 - r)⁻¹ * θ : ℝ) : ℂ) * Complex.I) +
            (((1 - r)⁻¹ : ℝ) : ℂ) *
              Complex.exp ((((1 - (1 - r)⁻¹) * θ : ℝ) : ℂ) * Complex.I)‖
            ≤ ‖((1 - (1 - r)⁻¹ : ℝ) : ℂ) *
                Complex.exp (-(((1 - r)⁻¹ * θ : ℝ) : ℂ) * Complex.I)‖ +
              ‖(((1 - r)⁻¹ : ℝ) : ℂ) *
                Complex.exp ((((1 - (1 - r)⁻¹) * θ : ℝ) : ℂ) * Complex.I)‖ :=
              norm_add_le _ _
        _ = (1 - (1 - r)⁻¹) * 1 + (1 - r)⁻¹ * 1 := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq1), abs_of_nonneg hq0,
            show -(((1 - r)⁻¹ * θ : ℝ) : ℂ) * Complex.I =
              ↑(-((1 - r)⁻¹ * θ)) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
        _ = 1 := by ring
    have hh_le : ∀ r ∈ (Q n).roots,
        ‖Complex.exp
          (-(((1 - r)⁻¹ * (1 - (1 - r)⁻¹) * θ ^ 2 / 2 : ℝ) : ℂ))‖ ≤ 1 := by
      intro r hr
      obtain ⟨hq0, hq1⟩ := hq_bounds r hr
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact Real.exp_le_one_iff.mpr (by
        have : 0 ≤ (1 - r)⁻¹ * (1 - (1 - r)⁻¹) * θ ^ 2 / 2 := by
          have : 0 ≤ 1 - (1 - r)⁻¹ := sub_nonneg.mpr hq1
          positivity
        linarith)
    have hprod := norm_multiset_prod_sub_prod_le (Q n).roots _ _ hg_le hh_le
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc
      ‖_ - _‖ ≤ ((Q n).roots.map fun r =>
          (1 - r)⁻¹ * (1 - (1 - r)⁻¹) * (|θ| ^ 3 + θ ^ 4 / 4)).sum := by
        refine hprod.trans (multiset_sum_map_le_sum_map (Q n).roots _ _ fun r hr => ?_)
        obtain ⟨hq0, hq1⟩ := hq_bounds r hr
        exact norm_bernoulliCharFun_sub_exp_le hq0 hq1 hθ_le
      _ = σ2 n * (|θ| ^ 3 + θ ^ 4 / 4) := by
        rw [hvar]
        induction (Q n).roots using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          linarith
      _ = |t| ^ 3 / Real.sqrt (σ2 n) + t ^ 4 / (4 * σ2 n) := by
        have hsq : Real.sqrt (σ2 n) ^ 2 = σ2 n := Real.sq_sqrt hpos.le
        simp only [θ, abs_div, abs_of_pos hσpos, div_pow]
        have h4 : Real.sqrt (σ2 n) ^ 4 = σ2 n ^ 2 := by
          calc Real.sqrt (σ2 n) ^ 4 = (Real.sqrt (σ2 n) ^ 2) ^ 2 := by ring
            _ = σ2 n ^ 2 := by rw [hsq]
        have h3 : Real.sqrt (σ2 n) ^ 3 = σ2 n * Real.sqrt (σ2 n) := by
          calc Real.sqrt (σ2 n) ^ 3 = Real.sqrt (σ2 n) ^ 2 * Real.sqrt (σ2 n) := by ring
            _ = σ2 n * Real.sqrt (σ2 n) := by rw [hsq]
        rw [h3, h4]
        field_simp [hpos.ne', hσpos.ne']
  -- Step 2: Portmanteau theorem on `Iic x` (boundary `{x}` has Gaussian measure `0`).
  have hbdry : (γ : MeasureTheory.Measure ℝ) (frontier (Set.Iic x)) = 0 := by
    rw [frontier_Iic]
    exact ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero
      (MeasureTheory.measure_singleton x)
  have hIic : Tendsto (fun n => (ν n : MeasureTheory.Measure ℝ) (Set.Iic x)) atTop
      (𝓝 ((γ : MeasureTheory.Measure ℝ) (Set.Iic x))) :=
    MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hbdry
  have hreal : Tendsto (fun n => ((ν n : MeasureTheory.Measure ℝ) (Set.Iic x)).toReal) atTop
      (𝓝 (((γ : MeasureTheory.Measure ℝ) (Set.Iic x)).toReal)) :=
    (ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top _ _)).comp hIic
  have hγ_cdf : ((γ : MeasureTheory.Measure ℝ) (Set.Iic x)).toReal =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by
    change ((ProbabilityTheory.gaussianReal 0 1) (Set.Iic x)).toReal = _
    rw [← ProbabilityTheory.ofReal_cdf,
      ENNReal.toReal_ofReal (ProbabilityTheory.cdf_nonneg _ _)]
  rw [hγ_cdf] at hreal
  refine hreal.congr' ?_
  filter_upwards [hσ2.eventually_gt_atTop 0] with n hpos
  have hne : Q n ≠ 0 := by
    intro h0
    simp [σ2, μ, h0] at hpos
  have hνeq : (ν n : MeasureTheory.Measure ℝ) =
      ∑ j ∈ Finset.range ((Q n).natDegree + 1),
        ENNReal.ofReal ((Q n).coeff j / (Q n).eval 1) •
          MeasureTheory.Measure.dirac ((((j : ℕ) : ℝ) - μ n) / Real.sqrt (σ2 n)) := by
    simp [ν, hpos]
  rw [hνeq, finset_sum_measure_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply,
    MeasureTheory.Measure.dirac_apply' _ measurableSet_Iic, Set.indicator, Set.mem_Iic,
    Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter,
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
      coeff_div_eval_one_nonneg (hsplit n) (hnonpos n) hne j),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ =>
      coeff_div_eval_one_nonneg (hsplit n) (hnonpos n) hne j),
    ← Finset.sum_div]

end

end MetaMathlibExt
