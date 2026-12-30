/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import MathlibExt.NumberTheory.ArithmeticBilliardsRotatedRectangle
public import MathlibExt.NumberTheory.GobelBSequence
public import MathlibExt.NumberTheory.GobelHalfPrimeResidueWalk
public import MathlibExt.NumberTheory.OddMultiplePrimeHalfSets
public import MathlibExt.NumberTheory.GobelSequenceComplete
public import MathlibExt.NumberTheory.GobelNonIntegralityDiagonalIsZigzagBelowGobelResidueWalkOfOdd
public import MathlibExt.NumberTheory.GobelNonIntegralityExistsUniqueGobelASequence
public import MathlibExt.NumberTheory.GobelThreeModFourLocalization
public import MathlibExt.NumberTheory.GobelNonIntegralityGobelResidueWalkEvenChainOfOneModFour

/-!
# Equality of the left and right Göbel boundaries

This module proves `gobel_boundaries_eq_iff_jacobi_symmetries`: for a prime `p ≡ 1 (mod 4)`,
the left boundary `l_L` and the right boundary `l_R` of the even residue walks agree exactly
when the Legendre symbol modulo `p` satisfies the two reflection laws of the sign sequence
`a_{p,l}` for some even `l ≤ p - 3`.

If the reflection laws hold for `l`, the walk started at `l` runs straight down to `0` and the
walk started at `l + 2` runs straight up to `p`, so `l_L = l + 2 = l_R` by the monotonicity of
the even walks. Conversely, if the walk started at `l` ends at `0` and the walk started at
`l + 2` ends at `p`, the reflection `n ↦ p - g̃_l(p - n)` of the first walk is a barrier that
the second walk cannot cross; this forces both walks to be straight lines, which is the pair of
reflection laws.

## References

* Yuh Kobayashi and Shin-ichiro Seki, *A Note on Non-Integrality of the (k, l)-Göbel Sequences*,
  Journal of Integer Sequences **29** (2026), Article 26.3.8, Theorem 15.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

-- The Jacobi symbol modulo a prime is a sign at every integer strictly between `0` and `p`.
private theorem jac_pm (p : ℕ) (hp : p.Prime) (x : ℤ) (hx0 : 0 < x) (hxp : x < p) :
    jacobiSym x p = 1 ∨ jacobiSym x p = -1 := by
  lift x to ℕ using hx0.le
  exact jacobiSym.eq_one_or_neg_one
    (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm

-- For `p ≡ 1 (mod 4)` the Jacobi symbol is invariant under `x ↦ p - x`.
private theorem jac_sub (p x : ℕ) (hmod : p % 4 = 1) (hx : x ≤ p) :
    jacobiSym ((p - x : ℕ) : ℤ) p = jacobiSym (x : ℤ) p := by
  have hodd : Odd p := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hmod)
  have hmod' : ((p : ℤ) - x) % p = (-(x : ℤ)) % p :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by simp)
  rw [Nat.cast_sub hx, jacobiSym.mod_left' hmod', jacobiSym.neg _ hodd,
    ZMod.χ₄_nat_one_mod_four hmod, one_mul]

-- A product of two signs is a sign.
private theorem mul_pm {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

-- One interior step of the walk moves by a sign.
private theorem walk_step (p s n : ℕ) (hp : p.Prime) (hn : 1 ≤ n) (hnp : n < p)
    (h0 : 0 < gobelResidueWalk p s n) (hlt : gobelResidueWalk p s n < p) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      (gobelResidueWalk p s (n + 1) : ℤ) = gobelResidueWalk p s n + e ∧
      jacobiSym (n : ℤ) p * jacobiSym (gobelResidueWalk p s n : ℤ) p = e := by
  have hpm := mul_pm (jac_pm p hp n (by omega) (by omega))
    (jac_pm p hp (gobelResidueWalk p s n) (by omega) (by omega))
  refine ⟨_, hpm, ?_, rfl⟩
  rw [gobelResidueWalk_succ_of_between p s n hn ⟨h0, hlt⟩]
  apply Int.toNat_of_nonneg
  rcases hpm with h | h <;> rw [h] <;> omega

-- Each step of the walk moves by at most one.
private theorem walk_lip1 (p s n : ℕ) (hsp : s < p) (hn : 1 ≤ n) :
    gobelResidueWalk p s (n + 1) ≤ gobelResidueWalk p s n + 1 ∧
      gobelResidueWalk p s n ≤ gobelResidueWalk p s (n + 1) + 1 := by
  by_cases h0 : gobelResidueWalk p s n = 0
  · rw [gobelResidueWalk_succ_of_eq_zero p s n hn h0]
    omega
  by_cases hpe : gobelResidueWalk p s n = p
  · rw [gobelResidueWalk_succ_of_eq_prime p s n hn hpe]
    omega
  have hle := gobelResidueWalk_le p s hsp n
  have h := gobelResidueWalk_succ_of_between p s n hn ⟨by omega, by omega⟩
  rw [h]
  rcases jacobiSym.trichotomy (n : ℤ) p with h1 | h1 | h1 <;>
    rcases jacobiSym.trichotomy (gobelResidueWalk p s n : ℤ) p with h2 | h2 | h2 <;>
    rw [h1, h2] <;> omega

-- Over `k - j` steps the walk moves by at most `k - j`.
private theorem walk_lip (p s j : ℕ) (hsp : s < p) (hj : 1 ≤ j) :
    ∀ k, j ≤ k → gobelResidueWalk p s k ≤ gobelResidueWalk p s j + (k - j) ∧
      gobelResidueWalk p s j ≤ gobelResidueWalk p s k + (k - j) := by
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base => omega
  | succ k hjk ih =>
    have := walk_lip1 p s k hsp (hj.trans hjk)
    omega

-- The value `0` is absorbing.
private theorem walk_zero_of_le (p s j : ℕ) (hj : 1 ≤ j) (h : gobelResidueWalk p s j = 0) :
    ∀ k, j ≤ k → gobelResidueWalk p s k = 0 := by
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k hjk ih => exact gobelResidueWalk_succ_of_eq_zero p s k (hj.trans hjk) ih

-- The value `p` is absorbing.
private theorem walk_prime_of_le (p s j : ℕ) (hj : 1 ≤ j) (h : gobelResidueWalk p s j = p) :
    ∀ k, j ≤ k → gobelResidueWalk p s k = p := by
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k hjk ih => exact gobelResidueWalk_succ_of_eq_prime p s k (hj.trans hjk) ih

-- While the walk stays interior, its parity alternates.
private theorem walk_parity (p s : ℕ) (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) (hnp : n ≤ p)
    (hint : ∀ j, 1 ≤ j → j < n → 0 < gobelResidueWalk p s j ∧ gobelResidueWalk p s j < p) :
    gobelResidueWalk p s n % 2 = (s + n - 1) % 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [gobelResidueWalk_one]
    omega
  | succ n hn ih =>
    have hi := hint n hn (by omega)
    have ih' := ih (by omega) (fun j hj hjn => hint j hj (by omega))
    obtain ⟨e, he, hstep, -⟩ := walk_step p s n hp hn (by omega) hi.1 hi.2
    omega

-- The even walks are monotone in the starting value at time `p`.
private theorem walk_mono (p : ℕ) (hp : p.Prime) (hmod : p % 4 = 1) (l : ℕ) (hl : Even l) :
    ∀ d, l + 2 * d < p → gobelResidueWalk p l p ≤ gobelResidueWalk p (l + 2 * d) p := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    have h1 := ih (by omega)
    have hz := gobelResidueWalk_even_chain_of_one_mod_four p hp hmod (l + 2 * d)
      (hl.add (even_two_mul d)) (by omega)
    have h2 : (gobelResidueWalk p (l + 2 * d) p : ℤ) ≤ gobelResidueWalk p (l + 2 * d + 2) p :=
      hz.le (by have := hp.two_le; omega) le_rfl
    rw [show l + 2 * (d + 1) = l + 2 * d + 2 by ring]
    omega

-- The reflection laws make the walk from `l` descend to `0` and the walk from `l + 2`
-- ascend to `p`.
private theorem ends_of_symm (p l : ℕ) (hp : p.Prime) (hmod : p % 4 = 1) (hl : Even l)
    (hlp : l ≤ p - 3)
    (h1 : ∀ n, 1 ≤ n → n ≤ l / 2 →
      jacobiSym (n : ℤ) p = -jacobiSym (l + 1 - n : ℤ) p)
    (h2 : ∀ n, 1 ≤ n → n ≤ p - l - 2 →
      jacobiSym (n : ℤ) p = jacobiSym (l + 1 + n : ℤ) p) :
    gobelResidueWalk p l p = 0 ∧ gobelResidueWalk p (l + 2) p = p := by
  have hp2 := hp.two_le
  have hp5 : 5 ≤ p := by omega
  have hl2 := Nat.even_iff.mp hl
  have hlineA : ∀ n, 1 ≤ n → n ≤ l + 1 → gobelResidueWalk p l n + n = l + 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      rw [gobelResidueWalk_one]
    | succ n hn ih =>
      intro hnl
      have hAn := ih (by omega)
      have hchi : jacobiSym (n : ℤ) p = -jacobiSym ((l : ℤ) + 1 - n) p := by
        by_cases hn2 : n ≤ l / 2
        · exact h1 n hn hn2
        · have h := h1 (l + 1 - n) (by omega) (by omega)
          have e1 : ((l + 1 - n : ℕ) : ℤ) = (l : ℤ) + 1 - n := by omega
          rw [e1, show (l : ℤ) + 1 - ((l : ℤ) + 1 - n) = n by ring] at h
          linarith
      obtain ⟨e, -, hstep, hprod⟩ := walk_step p l n hp hn (by omega) (by omega) (by omega)
      have hcast : ((gobelResidueWalk p l n : ℕ) : ℤ) = (l : ℤ) + 1 - n := by omega
      rw [hcast, hchi] at hprod
      have hpm := jac_pm p hp ((l : ℤ) + 1 - n) (by omega) (by omega)
      rcases hpm with h | h <;> rw [h] at hprod <;> omega
  have hlineB : ∀ n, 1 ≤ n → n ≤ p - l - 1 → gobelResidueWalk p (l + 2) n = l + 1 + n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _
      rw [gobelResidueWalk_one]
    | succ n hn ih =>
      intro hnl
      have hBn := ih (by omega)
      have hchi := h2 n hn (by omega)
      obtain ⟨e, -, hstep, hprod⟩ :=
        walk_step p (l + 2) n hp hn (by omega) (by omega) (by omega)
      have hcast : ((gobelResidueWalk p (l + 2) n : ℕ) : ℤ) = (l : ℤ) + 1 + n := by omega
      rw [hcast, hchi] at hprod
      have hpm := jac_pm p hp ((l : ℤ) + 1 + n) (by omega) (by omega)
      rcases hpm with h | h <;> rw [h] at hprod <;> omega
  refine ⟨walk_zero_of_le p l (l + 1) (by omega) ?_ p (by omega),
    walk_prime_of_le p (l + 2) (p - l - 1) (by omega) ?_ p (by omega)⟩
  · have := hlineA (l + 1) (by omega) le_rfl
    omega
  · have := hlineB (p - l - 1) (by omega) le_rfl
    omega

-- If the walk from `l` ends at `0` and the walk from `l + 2` ends at `p`, then the
-- reflected first walk is a barrier for the second, which forces both walks to be straight.
private theorem lines_of_ends (p l : ℕ) (hp : p.Prime) (hmod : p % 4 = 1) (hlp : l + 2 < p)
    (hA : gobelResidueWalk p l p = 0) (hB : gobelResidueWalk p (l + 2) p = p) :
    (∀ n, 1 ≤ n → n ≤ l + 1 → gobelResidueWalk p l n + n = l + 1) ∧
      (∀ n, 1 ≤ n → n ≤ p - l - 1 → gobelResidueWalk p (l + 2) n = l + 1 + n) := by
  have hp2 := hp.two_le
  have hodd : p % 2 = 1 := by omega
  have hex : ∃ k, 1 ≤ k ∧ gobelResidueWalk p l k = 0 := ⟨p, by omega, hA⟩
  classical
  obtain ⟨T, ⟨hT1, hAT⟩, hTmin⟩ : ∃ T, (1 ≤ T ∧ gobelResidueWalk p l T = 0) ∧
      ∀ k, 1 ≤ k → k < T → gobelResidueWalk p l k ≠ 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk hkT h => Nat.find_min hex hkT ⟨hk, h⟩⟩
  have hTp : T ≤ p := by
    by_contra hcon
    exact hTmin p (by omega) (by omega) hA
  have hAle : ∀ k, gobelResidueWalk p l k ≤ p := gobelResidueWalk_le p l (by omega)
  have hBle : ∀ k, gobelResidueWalk p (l + 2) k ≤ p := gobelResidueWalk_le p (l + 2) hlp
  have hAint : ∀ k, 1 ≤ k → k < T →
      0 < gobelResidueWalk p l k ∧ gobelResidueWalk p l k < p := by
    intro k hk hkT
    have h0 := hTmin k hk hkT
    have hne : gobelResidueWalk p l k ≠ p := fun h => by
      have := walk_prime_of_le p l k hk h p (by omega)
      omega
    have := hAle k
    omega
  have hTlt : T < p := by
    by_contra hcon
    have hi := hAint (p - 1) (by omega) (by omega)
    obtain ⟨e, -, hstep, hprod⟩ := walk_step p l (p - 1) hp (by omega) (by omega) hi.1 hi.2
    have hc : jacobiSym ((p - 1 : ℕ) : ℤ) p = 1 := by
      rw [jac_sub p 1 hmod (by omega), Nat.cast_one, jacobiSym.one_left]
    rw [show p - 1 + 1 = p by omega, hA] at hstep
    rw [hc, one_mul] at hprod
    have h1 : gobelResidueWalk p l (p - 1) = 1 := by
      rcases jac_pm p hp (gobelResidueWalk p l (p - 1)) (by omega) (by omega) with h | h <;>
        rw [h] at hprod <;> omega
    rw [h1, Nat.cast_one, jacobiSym.one_left] at hprod
    omega
  have hparA := walk_parity p l hp T hT1 hTp hAint
  rw [hAT] at hparA
  have hBne0 : ∀ j, 1 ≤ j → gobelResidueWalk p (l + 2) j ≠ 0 := fun j hj h => by
    rcases le_total j p with hjp | hjp
    · have := walk_zero_of_le p (l + 2) j hj h p hjp
      omega
    · have := walk_prime_of_le p (l + 2) p (by omega) hB j hjp
      omega
  have hBn0 : gobelResidueWalk p (l + 2) (p - T) = p := by
    by_contra hne
    have hBint0 : ∀ j, 1 ≤ j → j < p - T →
        0 < gobelResidueWalk p (l + 2) j ∧ gobelResidueWalk p (l + 2) j < p := by
      intro j hj hjn
      have h0 := hBne0 j hj
      have hnp : gobelResidueWalk p (l + 2) j ≠ p := fun h =>
        hne (walk_prime_of_le p (l + 2) j hj h (p - T) (by omega))
      have := hBle j
      omega
    have hparB := walk_parity p (l + 2) hp (p - T) (by omega) (by omega) hBint0
    have key : ∀ i, i + 1 ≤ T →
        gobelResidueWalk p (l + 2) (p - (T - i)) < p ∧
        (gobelResidueWalk p (l + 2) (p - (T - i)) + (p - gobelResidueWalk p l (T - i))) % 2
          = 0 ∧
        (gobelResidueWalk p (l + 2) (p - (T - i)) + 2 + gobelResidueWalk p l (T - i) ≤ p ∨
          (gobelResidueWalk p (l + 2) (p - (T - i)) + gobelResidueWalk p l (T - i) = p ∧
            jacobiSym ((p - (T - i) : ℕ) : ℤ) p *
              jacobiSym (gobelResidueWalk p (l + 2) (p - (T - i)) : ℤ) p = -1)) := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [Nat.sub_zero, hAT]
        have := hBle (p - T)
        refine ⟨by omega, by omega, Or.inl (by omega)⟩
      | succ i ih =>
        intro hi
        obtain ⟨hlt, hpar, hcase⟩ := ih (by omega)
        rw [show p - (T - (i + 1)) = p - (T - i) + 1 by omega]
        have hn1 : 1 ≤ p - (T - i) := by omega
        have hB0 := hBne0 (p - (T - i)) hn1
        obtain ⟨eB, heB, hstepB, hprodB⟩ :=
          walk_step p (l + 2) (p - (T - i)) hp hn1 (by omega) (Nat.pos_of_ne_zero hB0) hlt
        have hAi := hAint (T - (i + 1)) (by omega) (by omega)
        obtain ⟨eA, heA, hstepA, hprodA⟩ :=
          walk_step p l (T - (i + 1)) hp (by omega) (by omega) hAi.1 hAi.2
        rw [show T - (i + 1) + 1 = T - i by omega] at hstepA
        rw [hprodB] at hcase
        have hAk := hAle (T - i)
        refine ⟨by omega, by omega, ?_⟩
        by_cases heq : gobelResidueWalk p (l + 2) (p - (T - i) + 1) +
            gobelResidueWalk p l (T - (i + 1)) = p
        · refine Or.inr ⟨heq, ?_⟩
          have hBx : gobelResidueWalk p (l + 2) (p - (T - i) + 1) =
              p - gobelResidueWalk p l (T - (i + 1)) := by omega
          rw [hBx, jac_sub p _ hmod (hAle _),
            show p - (T - i) + 1 = p - (T - (i + 1)) by omega,
            jac_sub p _ hmod (by omega), hprodA]
          omega
        · exact Or.inl (by omega)
    have hfin := key (T - 1) (by omega)
    rw [show T - (T - 1) = 1 by omega, gobelResidueWalk_one] at hfin
    obtain ⟨hlt, -, hcase⟩ := hfin
    have hB0 := hBne0 (p - 1) (by omega)
    obtain ⟨eB, heB, hstepB, hprodB⟩ :=
      walk_step p (l + 2) (p - 1) hp (by omega) (by omega) (Nat.pos_of_ne_zero hB0) hlt
    rw [show p - 1 + 1 = p by omega, hB] at hstepB
    rw [hprodB] at hcase
    omega
  have hB1 := (walk_lip p (l + 2) 1 hlp le_rfl (p - T) (by omega)).1
  rw [gobelResidueWalk_one, hBn0] at hB1
  have hA1 := (walk_lip p l 1 (by omega) le_rfl T hT1).2
  rw [gobelResidueWalk_one, hAT] at hA1
  have hTe : T = l + 1 := by omega
  refine ⟨fun n hn1 hn => ?_, fun n hn1 hn => ?_⟩
  · have a := (walk_lip p l n (by omega) hn1 T (by omega)).1
    have b := (walk_lip p l 1 (by omega) le_rfl n hn1).2
    rw [gobelResidueWalk_one] at b
    have a' := (walk_lip p l n (by omega) hn1 T (by omega)).2
    rw [hAT] at a a'
    omega
  · have a := (walk_lip p (l + 2) 1 hlp le_rfl n hn1).1
    rw [gobelResidueWalk_one] at a
    have b := (walk_lip p (l + 2) n hlp hn1 (p - T) (by omega)).1
    rw [hBn0] at b
    omega

-- From a sign relation `a * b = -1` with `b` a sign, deduce `a = -b`.
private theorem eq_neg_of_mul {a b : ℤ} (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (h : a * b = -1) : a = -b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> omega

-- From a sign relation `a * b = 1` with `b` a sign, deduce `a = b`.
private theorem eq_of_mul {a b : ℤ} (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (h : a * b = 1) : a = b := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl <;> omega

end Helpers

/-- **Equality of the left and right boundaries via Legendre symbols.** Let $p$ be a prime with
$p \equiv 1 \pmod 4$ and, for each $l$, let $\tilde g_l$ be the residue walk of $l$ for $p$.
Suppose that $l_0$ is the largest even $l < p$ with $\tilde g_l(p) = 0$, put $l_L = l_0 + 2$, and
suppose that $l_R$ is the smallest even $l < p$ with $\tilde g_l(p) = p$. Then $l_L = l_R$ if and
only if there is an even natural number $l \le p - 3$ such that
$\left(\frac{n}{p}\right) = -\left(\frac{l + 1 - n}{p}\right)$ for all $1 \le n \le l/2$ and
$\left(\frac{n}{p}\right) = \left(\frac{l + 1 + n}{p}\right)$ for all $1 \le n \le p - l - 2$,
where $\left(\frac{\cdot}{p}\right)$ is the Legendre symbol.

Source: Yuh Kobayashi and Shin-ichiro Seki, *A Note on
Non-Integrality of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 29 (2026), Article
26.3.8, Theorem 15. -/
public theorem gobel_boundaries_eq_iff_jacobi_symmetries
    (p lL lR : ℕ) (hp : p.Prime) (hmod : p % 4 = 1)
    (hleft : IsGobelLeftBoundary p lL) (hright : IsGobelRightBoundary p lR) :
    lL = lR ↔
      ∃ l, Even l ∧ l ≤ p - 3 ∧
        (∀ n, 1 ≤ n → n ≤ l / 2 →
          jacobiSym (n : ℤ) p = -jacobiSym (l + 1 - n : ℤ) p) ∧
        (∀ n, 1 ≤ n → n ≤ p - l - 2 →
          jacobiSym (n : ℤ) p = jacobiSym (l + 1 + n : ℤ) p)
    := by
  have hp2 := hp.two_le
  have hp5 : 5 ≤ p := by omega
  obtain ⟨l0, hl0e, hl0p, hA0, hlL, hmax⟩ := hleft
  obtain ⟨hlRe, hlRp, hBR, hmin⟩ := hright
  constructor
  · intro hLR
    have hBl : gobelResidueWalk p (l0 + 2) p = p := by
      rw [← hlL, hLR]
      exact hBR
    obtain ⟨hlineA, hlineB⟩ := lines_of_ends p l0 hp hmod (by omega) hA0 hBl
    refine ⟨l0, hl0e, by omega, fun n hn1 hn => ?_, fun n hn1 hn => ?_⟩
    · have hAn := hlineA n hn1 (by omega)
      have hAn1 := hlineA (n + 1) (by omega) (by omega)
      obtain ⟨e, -, hstep, hprod⟩ := walk_step p l0 n hp hn1 (by omega) (by omega) (by omega)
      have hcast : ((gobelResidueWalk p l0 n : ℕ) : ℤ) = (l0 : ℤ) + 1 - n := by omega
      rw [hcast] at hprod
      have he : e = -1 := by omega
      rw [he] at hprod
      exact eq_neg_of_mul (jacobiSym.trichotomy _ _)
        (jac_pm p hp _ (by omega) (by omega)) hprod
    · have hBn := hlineB n hn1 (by omega)
      have hBn1 := hlineB (n + 1) (by omega) (by omega)
      obtain ⟨e, -, hstep, hprod⟩ :=
        walk_step p (l0 + 2) n hp hn1 (by omega) (by omega) (by omega)
      have hcast : ((gobelResidueWalk p (l0 + 2) n : ℕ) : ℤ) = (l0 : ℤ) + 1 + n := by omega
      rw [hcast] at hprod
      have he : e = 1 := by omega
      rw [he] at hprod
      exact eq_of_mul (jacobiSym.trichotomy _ _)
        (jac_pm p hp _ (by omega) (by omega)) hprod
  · rintro ⟨l, hle, hlp3, h1, h2⟩
    obtain ⟨hA, hB⟩ := ends_of_symm p l hp hmod hle hlp3 h1 h2
    have hl0 : l ≤ l0 := hmax l hle (by omega) hA
    have hR : lR ≤ l + 2 := hmin (l + 2) (hle.add even_two) (by omega) hB
    obtain ⟨a, ha⟩ := hle
    obtain ⟨b, hb⟩ := hl0e
    obtain ⟨c, hc⟩ := hlRe
    have hl0' : l0 ≤ l := by
      by_contra hcon
      have hd : l0 = l + 2 + 2 * ((l0 - l - 2) / 2) := by omega
      have := walk_mono p hp hmod (l + 2) ⟨a + 1, by omega⟩ ((l0 - l - 2) / 2) (by omega)
      rw [← hd, hB, hA0] at this
      omega
    have hR' : l + 2 ≤ lR := by
      by_contra hcon
      have hd : l = lR + 2 * ((l - lR) / 2) := by omega
      have := walk_mono p hp hmod lR ⟨c, hc⟩ ((l - lR) / 2) (by omega)
      rw [← hd, hBR, hA] at this
      omega
    omega

end

end MetaMathlibExt
