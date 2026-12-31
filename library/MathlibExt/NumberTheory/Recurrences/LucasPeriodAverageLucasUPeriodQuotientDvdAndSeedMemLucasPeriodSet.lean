/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
public import MathlibExt.NumberTheory.Recurrences.DegenerateSecondOrder
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
public import MathlibExt.NumberTheory.Recurrences.NondegenerateLucasPair
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageDegenerateSecondOrderSums
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUSumDvdIffOfPEqOne
public import MathlibExt.NumberTheory.Recurrences.LucasDoublingDivisibility
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageTwoAdicSums
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageThree
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodPowersOfTwo
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageSignedGeometric
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageTwoAdicPeriodFour
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodOfQEqOne
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfFourDvd
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetOfPEqNegQSubOne
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodPrimeDvdDiscr
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAverageSetTwoPowOfPTwoModFour
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageMemLucasPeriodSetOfTwoThreeSmooth
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasAllAveragesIntegralOfDvdQ
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodSetIsLeastOfEvenP
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodLcm
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageMulMemLucasPeriodSetOfPrimeFactors
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasPeriodSetEqLucasIndexDivisibleSet
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasPeriodSetEqLucasPeriodOrbitLcm
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageLucasUPeriodOfQEqNegOne
public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageIsLeastLucasAverageSetOfOdd

/-!
# Period quotients and seeds of the Lucas period set

`lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet` bounds the quotient of the
period by the restricted period at primes and establishes the initial period moduli.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private lemma quotient_of_multiple {r s k b : ℕ} (hr : 0 < r) (hs : s = k * r)
    (hk : k ∣ b) : r ∣ s ∧ s / r ∣ b := by
  rw [hs, Nat.mul_div_cancel _ hr]
  exact ⟨dvd_mul_left _ _, hk⟩

private lemma six_mem (params : LucasSequenceParams)
    (h : params.p ≡ 3 [ZMOD 6] ∧ params.q = -1 ∨
      (params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) ∧ params.q = 1) :
    6 ∈ lucasPeriodSet params := by
  refine ⟨by decide, ?_, ?_⟩
  · rcases h with ⟨_, hq⟩ | ⟨_, hq⟩
    · exact ⟨0, -1, by rw [hq]; ring⟩
    · rw [hq]
      exact isCoprime_one_right
  -- The sixth iterate returns to the initial pair in each residue class.
  rw [lucasUPeriod, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  rcases h with ⟨hp, hq⟩ | ⟨hp | hp, hq⟩ <;>
    rw [(ZMod.intCast_eq_intCast_iff _ _ 6).mpr hp, hq] <;> rfl

private lemma two_mem (params : LucasSequenceParams) (ho : Odd params.q)
    (hp : params.p = -params.q - 1) : 2 ∈ lucasPeriodSet params := by
  refine ⟨by decide, by simpa using ho.isCoprime_two.symm,
    (lucasUPeriod_dvd_iff params 2 2).mpr ?_⟩
  obtain ⟨k, hk⟩ := ho
  have h₂ : lucasU params 2 = params.p := by
    simp [lucasU]
  rw [lucasU_add_two params 1, h₂, lucasU_one, hp, hk]
  exact ⟨⟨-k - 1, by ring⟩, ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩⟩

end Helpers

/-- **Period quotients and seeds of $S(U)$.** Let $U = U(P, Q)$ be a nondegenerate Lucas
sequence with $Q = -1$, or $Q = 1$, or $Q$ odd and $P = -Q - 1$. Write $\pi_U(m)$ and
$\rho_U(m)$ for the least period and the least restricted period of $U$ modulo $m$, and $S(U)$
for the set of positive integers $n$ coprime to $Q$ with $\pi_U(n) \mid n$. For every prime
$p \nmid Q$, $\rho_U(p)$ divides $\pi_U(p)$, and the quotient $\pi_U(p) / \rho_U(p)$ divides $4$
if $Q = -1$ and divides $2$ if $Q \ne -1$. Moreover, each of the following numbers $s_0$ lies in
$S(U)$: $s_0 = 1$; $s_0 = 6$ if $P \equiv 3 \pmod 6$ and $Q = -1$, or if $P \equiv \pm 1 \pmod 6$
and $Q = 1$; $s_0 = 24$ if $P \equiv \pm 1 \pmod 6$ and $Q = -1$; $s_0 = 12$ if
$P \equiv 3 \pmod 6$ and $Q = 1$; $s_0 = 2$ if $Q$ is odd and $P = -Q - 1$.

In the paper's notation $W(n + 2) = a W(n + 1) + b W(n)$ one has $a = P$ and $b = -Q$. The
paper also characterizes $S(U)$ by chains $n_0 = s_0$, $n_i = n_{i-1} s_i 2^{\varepsilon(s_i)}$
with primes $s_i \mid D U_{n_{i-1}}$, where $D = P^2 - 4Q$ and
$\varepsilon(s_i) = \max(\nu_2(\pi_U(s_i)) - \nu_2(n_{i-1}), 0)$; that characterization is
false as printed in both directions and is omitted. For $(P, Q) = (-10, 1)$ only $s_0 = 1$ is
admissible and $\pi_U(2) = 2$, so $2 \in S(U)$, but the only chain that could end at $2$ has
$s_1 = 2$, and then $\varepsilon(2) = \nu_2(\pi_U(2)) = 1$ gives $n_1 = 4$. For
$(P, Q) = (-11, 1)$, where $D = 117$, the chain $s_0 = 1$, $s_1 = 13$,
$s_2 = 53 \mid U_{13} = 2862615066961$ gives $\varepsilon(53) = \nu_2(26) = 1$ and
$n_2 = 1378$, while $\pi_U(1378) = 78 \nmid 1378$.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 4.3
(`integers-2024-A36-thm-4-3`). -/
public theorem lucasUPeriod_quotient_dvd_and_seed_mem_lucasPeriodSet
    (params : LucasSequenceParams) (hnd : IsNondegenerateLucasPair params.p params.q)
    (hcase : params.q = -1 ∨ params.q = 1 ∨ (Odd params.q ∧ params.p = -params.q - 1)) :
    (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ params.q →
      lucasURestrictedPeriod params p ∣ lucasUPeriod params p ∧
      (params.q = -1 → lucasUPeriod params p / lucasURestrictedPeriod params p ∣ 4) ∧
      (params.q ≠ -1 → lucasUPeriod params p / lucasURestrictedPeriod params p ∣ 2)) ∧
    (∀ s₀ : ℕ, (s₀ = 1 ∨
        ((params.p ≡ 3 [ZMOD 6] ∧ params.q = -1 ∨
            (params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) ∧ params.q = 1) ∧ s₀ = 6) ∨
        ((params.p ≡ 1 [ZMOD 6] ∨ params.p ≡ -1 [ZMOD 6]) ∧ params.q = -1 ∧ s₀ = 24) ∨
        (params.p ≡ 3 [ZMOD 6] ∧ params.q = 1 ∧ s₀ = 12) ∨
        (Odd params.q ∧ params.p = -params.q - 1 ∧ s₀ = 2)) →
      s₀ ∈ lucasPeriodSet params)
    := by
  constructor
  · intro p hp hq
    have hc : IsCoprime (p : ℤ) params.q :=
      (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hq
    have hr := (lucasUPeriod_isPeriod_of_secondOrder params p hp.pos hc _
      (lucasU_add_two params)).2.1
    by_cases hn : params.q = -1
    · suffices h : lucasURestrictedPeriod params p ∣ lucasUPeriod params p ∧
          lucasUPeriod params p / lucasURestrictedPeriod params p ∣ 4 from
        ⟨h.1, fun _ => h.2, fun h' => (h' hn).elim⟩
      rcases (lucasUPeriod_of_q_eq_neg_one params hn hnd p hp.two_le).1 with h | h | h
      · exact quotient_of_multiple (k := 1) hr (by rw [one_mul, h]) (by decide)
      · exact quotient_of_multiple hr h (by decide)
      · exact quotient_of_multiple hr h (by decide)
    have hperiod : lucasUPeriod params p = lucasURestrictedPeriod params p ∨
        lucasUPeriod params p = 2 * lucasURestrictedPeriod params p := by
      by_cases hu : params.q = 1
      · exact (lucasUPeriod_of_q_eq_one params hu p hp.two_le).1
      have hP := ((hcase.resolve_left hn).resolve_left hu).2
      have hs := (lucasUPeriod_of_p_eq_neg_q_sub_one params hP hu hn hnd).2.2.2 p hp.pos hc
      rcases Nat.even_or_odd (lucasURestrictedPeriod params p) with he | ho
      · exact Or.inl (hs.1 he).1
      · exact Or.inr (hs.2.1 hp.one_lt ho).1
    suffices h : lucasURestrictedPeriod params p ∣ lucasUPeriod params p ∧
        lucasUPeriod params p / lucasURestrictedPeriod params p ∣ 2 from
      ⟨h.1, fun h' => (hn h').elim, fun _ => h.2⟩
    rcases hperiod with h | h
    · exact quotient_of_multiple (k := 1) hr (by rw [one_mul, h]) (by decide)
    · exact quotient_of_multiple hr h (by decide)
  · rintro s (rfl | ⟨h, rfl⟩ | ⟨hp, hq, rfl⟩ | ⟨hp, hq, rfl⟩ | ⟨ho, hp, rfl⟩)
    · refine ⟨by decide, by rw [Nat.cast_one]; exact isCoprime_one_left,
        (lucasUPeriod_dvd_iff params 1 1).mpr ?_⟩
      simp
    · exact six_mem params h
    · have hab : params.p - params.q - 1 ≠ 0 := by
        unfold Int.ModEq at hp
        omega
      exact ((mem_lucasPeriodSet_of_two_three_smooth params hnd hab).1 hp
        (by rw [hq, neg_neg]) 24 (.inr ⟨0, 0, rfl⟩)).1
    · have hab : params.p - params.q - 1 ≠ 0 := by
        unfold Int.ModEq at hp
        omega
      exact ((mem_lucasPeriodSet_of_two_three_smooth params hnd hab).2.2.1 hp
        (by rw [hq]) 12 (.inr ⟨0, 0, rfl⟩)).1
    · exact two_mem params ho hp

end

end MetaMathlibExt
