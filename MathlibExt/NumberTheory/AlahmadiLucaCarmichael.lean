/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CarmichaelNumber
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.Ring

/-!
# Alahmadi–Luca theorem on Carmichael numbers

For every natural number `n` and every odd prime `p`, the integer `2 ^ n * p + 1` is not a
Carmichael number.

When `n = 0`, `p + 1 ≥ 4` is even, so Korselt's criterion (`Nat.isCarmichaelNumber_iff_korselt`)
immediately rules it out via an odd prime divisor. For `n ≥ 1`, Korselt's criterion forces every
prime divisor `q` of `m = 2 ^ n * p + 1` to satisfy `(q - 1) ∣ 2 ^ n * p`, hence either
`q = 2 ^ (2 ^ t) + 1` is a Fermat prime or `q = 2 ^ b * p + 1`. Examining the minimum 2-adic
valuation among the prime factors of `m` shows that both `2 ^ a₀ + 1` and `2 ^ a₀ * p + 1` must
divide `m`. Writing `Q` for the product of the Fermat prime divisors of `m`, we obtain
`(2 ^ a₀ + 1) * p < Q` from `p ∣ Q - 1`, whereas `Q ∣ 2 ^ n * p + 1` implies
`p = Q - 2 ^ k % Q ≥ Q / (2 ^ a₀ + 1)` by an inductive bound on products of Fermat numbers.

## References

* A. Alahmadi and F. Luca, *There are no Carmichael numbers of the form $2^n p + 1$ with $p$
  prime*, C. R. Math. Acad. Sci. Paris 360 (2022), 1177–1181.
-/

@[expose] public section

namespace MetaMathlibExt

private lemma odd_fermatProd (S : Finset ℕ) : Odd (∏ t ∈ S, Nat.fermatNumber t) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    exact (Nat.odd_fermatNumber a).mul ih

private lemma fermatNumber_dvd_two_pow_sub_one {u t : ℕ} (hut : u < t) :
    Nat.fermatNumber u ∣ 2 ^ 2 ^ t - 1 := by
  have h1 : Nat.fermatNumber u ∣ 2 ^ 2 ^ (u + 1) - 1 := by
    refine ⟨2 ^ 2 ^ u - 1, ?_⟩
    have hpow : 2 ^ 2 ^ (u + 1) = (2 ^ 2 ^ u) ^ 2 := by
      rw [pow_succ, pow_mul]
    have hx1 : 1 ≤ 2 ^ 2 ^ u := Nat.one_le_two_pow
    have hxx : 2 ^ 2 ^ u ≤ 2 ^ 2 ^ u * 2 ^ 2 ^ u := Nat.le_mul_self _
    rw [Nat.fermatNumber, hpow, sq, add_mul, one_mul, Nat.mul_sub_left_distrib, mul_one]
    omega
  obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hut)
  have h2 : 2 ^ 2 ^ (u + 1) - 1 ∣ 2 ^ 2 ^ t - 1 := by
    rw [hk, pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (2 ^ 2 ^ (u + 1)) 1 k
  exact h1.trans h2

private lemma fermatProd_dvd_two_pow_sub_one {S : Finset ℕ} {t : ℕ} (ht : ∀ u ∈ S, u < t) :
    (∏ u ∈ S, Nat.fermatNumber u) ∣ 2 ^ 2 ^ t - 1 := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have hcop : Nat.Coprime (Nat.fermatNumber a) (∏ u ∈ s, Nat.fermatNumber u) := by
      refine Nat.Coprime.prod_right fun u hu ↦ Nat.coprime_fermatNumber_fermatNumber ?_
      rintro rfl
      exact ha hu
    exact hcop.mul_dvd_of_dvd_of_dvd
      (fermatNumber_dvd_two_pow_sub_one (ht a (Finset.mem_cons_self a s)))
      (ih fun u hu ↦ ht u (Finset.mem_cons_of_mem hu))

private lemma coprime_fermatProd_fermatNumber {S : Finset ℕ} {t : ℕ} (ht : t ∉ S) :
    Nat.Coprime (∏ u ∈ S, Nat.fermatNumber u) (Nat.fermatNumber t) :=
  Nat.Coprime.prod_left fun _ hu ↦
    Nat.coprime_fermatNumber_fermatNumber (fun h ↦ ht (h ▸ hu))

private lemma fermatProd_two_pow_order {S : Finset ℕ} {t : ℕ} (ht : ∀ u ∈ S, u ≤ t) :
    (∏ u ∈ S, Nat.fermatNumber u) ∣ 2 ^ (2 * 2 ^ t) - 1 := by
  by_cases hmem : t ∈ S
  · let S' := S.erase t
    have hQ : ∏ u ∈ S, Nat.fermatNumber u =
        (∏ u ∈ S', Nat.fermatNumber u) * Nat.fermatNumber t := by
      rw [mul_comm, Finset.mul_prod_erase S Nat.fermatNumber hmem]
    have hcop : Nat.Coprime (∏ u ∈ S', Nat.fermatNumber u) (Nat.fermatNumber t) :=
      coprime_fermatProd_fermatNumber (Finset.notMem_erase t S)
    have hd1 : (∏ u ∈ S', Nat.fermatNumber u) ∣ 2 ^ 2 ^ t - 1 :=
      fermatProd_dvd_two_pow_sub_one fun u hu ↦
        lt_of_le_of_ne (ht u (Finset.mem_of_mem_erase hu)) (Finset.ne_of_mem_erase hu)
    have hd1' : (∏ u ∈ S', Nat.fermatNumber u) ∣ 2 ^ (2 * 2 ^ t) - 1 := by
      refine hd1.trans ?_
      rw [mul_comm 2 (2 ^ t), pow_mul]
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (2 ^ 2 ^ t) 1 2
    have hd2 : Nat.fermatNumber t ∣ 2 ^ (2 * 2 ^ t) - 1 := by
      refine ⟨2 ^ 2 ^ t - 1, ?_⟩
      have hx1 : 1 ≤ 2 ^ 2 ^ t := Nat.one_le_two_pow
      have hxx : 2 ^ 2 ^ t ≤ 2 ^ 2 ^ t * 2 ^ 2 ^ t := Nat.le_mul_self _
      rw [Nat.fermatNumber, mul_comm 2 (2 ^ t), pow_mul, sq, add_mul, one_mul,
        Nat.mul_sub_left_distrib, mul_one]
      omega
    rw [hQ]
    exact hcop.mul_dvd_of_dvd_of_dvd hd1' hd2
  · have hd1 : (∏ u ∈ S, Nat.fermatNumber u) ∣ 2 ^ 2 ^ t - 1 :=
      fermatProd_dvd_two_pow_sub_one fun u hu ↦
        lt_of_le_of_ne (ht u hu) (fun heq ↦ hmem (heq ▸ hu))
    refine hd1.trans ?_
    rw [mul_comm 2 (2 ^ t), pow_mul]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (2 ^ 2 ^ t) 1 2

private lemma fermatProd_mod_bound (N : ℕ) :
    ∀ S : Finset ℕ, S.card = N → ∀ (hS : S.Nonempty) (k : ℕ),
      ∏ u ∈ S, Nat.fermatNumber u ≤
        (∏ u ∈ S, Nat.fermatNumber u - 2 ^ k % ∏ u ∈ S, Nat.fermatNumber u) *
          (2 ^ 2 ^ S.min' hS + 1) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro S hcard hS k
    rcases Nat.lt_or_ge 1 S.card with hlt | hle
    · let t := S.max' hS
      have ht_mem : t ∈ S := S.max'_mem hS
      let S' := S.erase t
      have hS' : S'.Nonempty := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
        by_cases hat : a = t
        · exact ⟨b, Finset.mem_erase.mpr ⟨fun h ↦ hab (hat.trans h.symm), hb⟩⟩
        · exact ⟨a, Finset.mem_erase.mpr ⟨hat, ha⟩⟩
      have hmin : S'.min' hS' = S.min' hS := by
        apply le_antisymm
        · have hm_mem : S.min' hS ∈ S := S.min'_mem hS
          have hne : S.min' hS ≠ t := by
            intro heq
            obtain ⟨x, hx⟩ := hS'
            have hxS : x ∈ S := Finset.mem_of_mem_erase hx
            have h1 : S.min' hS ≤ x := S.min'_le x hxS
            have h2 : x ≤ t := S.le_max' x hxS
            exact Finset.ne_of_mem_erase hx (le_antisymm h2 (heq ▸ h1))
          exact Finset.min'_le S' (S.min' hS) (Finset.mem_erase.mpr ⟨hne, hm_mem⟩)
        · exact Finset.min'_le S (S'.min' hS') (Finset.mem_of_mem_erase (S'.min'_mem hS'))
      let Q := ∏ u ∈ S, Nat.fermatNumber u
      let Q' := ∏ u ∈ S', Nat.fermatNumber u
      let T := 2 ^ t
      let U := 2 ^ T
      have hQ_eq : Q = Q' * (U + 1) := by
        change ∏ u ∈ S, Nat.fermatNumber u = Q' * Nat.fermatNumber t
        rw [mul_comm, Finset.mul_prod_erase S Nat.fermatNumber ht_mem]
      have hQ'_odd : Odd Q' := odd_fermatProd S'
      have hQ'_ge3 : 3 ≤ Q' := by
        obtain ⟨u, hu⟩ := hS'
        exact (Nat.three_le_fermatNumber u).trans
          (Nat.le_of_dvd hQ'_odd.pos (Finset.dvd_prod_of_mem _ hu))
      have hQ_odd : Odd Q := by
        rw [hQ_eq]
        exact hQ'_odd.mul (Nat.odd_fermatNumber t)
      have hQ_pos : 0 < Q := hQ_odd.pos
      have hcop : Nat.Coprime Q' (U + 1) :=
        coprime_fermatProd_fermatNumber (Finset.notMem_erase t S)
      have hT_dvd : Q' ∣ U - 1 :=
        fermatProd_dvd_two_pow_sub_one fun u hu ↦
          lt_of_le_of_ne (S.le_max' u (Finset.mem_of_mem_erase hu)) (Finset.ne_of_mem_erase hu)
      have h2T_dvd : Q ∣ 2 ^ (2 * T) - 1 :=
        fermatProd_two_pow_order fun u hu ↦ S.le_max' u hu
      have h2T_mod : 2 ^ (2 * T) ≡ 1 [MOD Q] :=
        (Nat.modEq_of_dvd' Nat.one_le_two_pow h2T_dvd).symm
      have hT_pos : 0 < 2 * T := Nat.mul_pos (by decide) (Nat.two_pow_pos t)
      let j := k % (2 * T)
      have hj_lt : j < 2 * T := Nat.mod_lt k hT_pos
      have hk_mod : 2 ^ k % Q = 2 ^ j % Q := by
        have hk_eq : k = 2 * T * (k / (2 * T)) + j := (Nat.div_add_mod k (2 * T)).symm
        change 2 ^ k ≡ 2 ^ j [MOD Q]
        conv_lhs => rw [hk_eq, pow_add, pow_mul]
        simpa only [one_pow, one_mul] using (h2T_mod.pow (k / (2 * T))).mul_right (2 ^ j)
      rw [hk_mod]
      by_cases hj : j < T
      · have h2j_lt_U : 2 ^ j < U := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mpr hj
        have h3U_le_Q : 3 * (U + 1) ≤ Q := by
          rw [hQ_eq]
          exact Nat.mul_le_mul_right (U + 1) hQ'_ge3
        have h2j_lt_Q : 2 ^ j < Q := by omega
        rw [Nat.mod_eq_of_lt h2j_lt_Q]
        have hmin3 : 3 ≤ 2 ^ 2 ^ S.min' hS + 1 := Nat.three_le_fermatNumber (S.min' hS)
        calc
          Q ≤ 3 * Q - 3 * 2 ^ j := by omega
          _ = (Q - 2 ^ j) * 3 := by
            rw [← Nat.mul_sub_left_distrib, mul_comm]
          _ ≤ (Q - 2 ^ j) * (2 ^ 2 ^ S.min' hS + 1) :=
            Nat.mul_le_mul_left _ hmin3
      · have hjT : T ≤ j := le_of_not_gt hj
        let k' := j - T
        have hk'_lt : k' < T := by omega
        have hj_eq : j = T + k' := by omega
        let r := 2 ^ k' % Q'
        have hr_lt : r < Q' := Nat.mod_lt _ hQ'_odd.pos
        have hr_ne : r ≠ 0 := by
          intro hr0
          have hdvd : Q' ∣ 2 ^ k' := Nat.dvd_of_mod_eq_zero hr0
          have hcop2 : Nat.Coprime Q' (2 ^ k') := hQ'_odd.coprime_two_right.pow_right k'
          have hQ1 : Q' = 1 := (Nat.gcd_eq_left hdvd).symm.trans hcop2.gcd_eq_one
          omega
        let z := (Q' - r) * (U + 1) + 2 ^ k'
        have h2k'_lt : 2 ^ k' < U := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mpr hk'_lt
        have hz_lt : z < Q := by
          have h1 : Q' - r ≤ Q' - 1 := by omega
          have h2 : (Q' - r) * (U + 1) ≤ (Q' - 1) * (U + 1) :=
            Nat.mul_le_mul_right (U + 1) h1
          have h3 : (Q' - 1) * (U + 1) + (U + 1) = Q' * (U + 1) := by
            rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
          omega
        have hdvd_U : U + 1 ∣ 2 ^ j + z := by
          refine ⟨2 ^ k' + (Q' - r), ?_⟩
          rw [hj_eq, pow_add]
          dsimp [U, z]
          ring
        have hdvd_Q' : Q' ∣ 2 ^ j + z := by
          rw [← Int.natCast_dvd_natCast]
          have hU1 : 1 ≤ U := Nat.one_le_two_pow
          have hr_le : r ≤ 2 ^ k' := Nat.mod_le _ _
          have hU_dvdZ : (Q' : ℤ) ∣ (U : ℤ) - 1 := by
            simpa only [Nat.cast_sub hU1, Nat.cast_one] using
              Int.natCast_dvd_natCast.mpr hT_dvd
          have hr_dvdZ : (Q' : ℤ) ∣ (2 ^ k' : ℤ) - r := by
            have hd : Q' ∣ 2 ^ k' - r :=
              ⟨2 ^ k' / Q', Nat.sub_eq_of_eq_add (Nat.div_add_mod (2 ^ k') Q').symm⟩
            have hcast : ((2 ^ k' - r : ℕ) : ℤ) = (2 ^ k' : ℤ) - r := by
              push_cast [hr_le]
              rfl
            rw [← hcast]
            exact Int.natCast_dvd_natCast.mpr hd
          have hid : ((2 ^ j + z : ℕ) : ℤ) =
              (2 ^ k' : ℤ) * ((U : ℤ) - 1) + (Q' : ℤ) * ((U : ℤ) + 1) -
                (r : ℤ) * ((U : ℤ) - 1) + 2 * ((2 ^ k' : ℤ) - r) := by
            rw [hj_eq, pow_add]
            dsimp [U, z]
            push_cast [hr_lt.le]
            ring
          rw [hid]
          exact (((hU_dvdZ.mul_left _).add (dvd_mul_right (Q' : ℤ) _)).sub
            (hU_dvdZ.mul_left _)).add (hr_dvdZ.mul_left 2)
        have hdvd_Q : Q ∣ 2 ^ j + z := by
          rw [hQ_eq]
          exact hcop.mul_dvd_of_dvd_of_dvd hdvd_Q' hdvd_U
        have hQ_ge3 : 3 ≤ Q := by
          rw [hQ_eq]
          exact hQ'_ge3.trans (Nat.le_mul_of_pos_right Q' (Nat.succ_pos U))
        have h2j_mod_ne : 2 ^ j % Q ≠ 0 := by
          intro h0
          have hcopQ : Nat.Coprime Q (2 ^ j) := hQ_odd.coprime_two_right.pow_right j
          have hdvdQ : Q ∣ 2 ^ j := Nat.dvd_of_mod_eq_zero h0
          have hQ1 : Q = 1 := (Nat.gcd_eq_left hdvdQ).symm.trans hcopQ.gcd_eq_one
          omega
        have hdvd_rem : Q ∣ 2 ^ j % Q + z := by
          have hsub : Q ∣ 2 ^ j - 2 ^ j % Q :=
            ⟨2 ^ j / Q, by have := Nat.div_add_mod (2 ^ j) Q; omega⟩
          rw [← Int.natCast_dvd_natCast] at hdvd_Q hsub ⊢
          have hmod_le : 2 ^ j % Q ≤ 2 ^ j := Nat.mod_le _ _
          have heqZ : ((2 ^ j % Q + z : ℕ) : ℤ) =
              ((2 ^ j + z : ℕ) : ℤ) - ((2 ^ j - 2 ^ j % Q : ℕ) : ℤ) := by
            push_cast [hmod_le]
            ring
          rw [heqZ]
          exact Int.dvd_sub hdvd_Q hsub
        have hrem_eq : 2 ^ j % Q + z = Q := by
          obtain ⟨c, hc⟩ := hdvd_rem
          have hltQ : 2 ^ j % Q < Q := Nat.mod_lt _ hQ_pos
          have hc_pos : 0 < c := by
            rcases eq_or_ne c 0 with rfl | hne
            · simp only [mul_zero] at hc
              exact absurd (Nat.add_eq_zero_iff.mp hc).1 h2j_mod_ne
            · exact Nat.pos_of_ne_zero hne
          have hc_lt : c < 2 := by
            by_contra hge
            have hge2 : 2 ≤ c := by omega
            have hmul_ge : 2 * Q ≤ Q * c := by
              calc
                2 * Q = Q * 2 := mul_comm 2 Q
                _ ≤ Q * c := Nat.mul_le_mul_left Q hge2
            omega
          have hc1 : c = 1 := by omega
          rw [hc, hc1, mul_one]
        have hz_eq : Q - 2 ^ j % Q = z :=
          Nat.sub_eq_of_eq_add ((Nat.add_comm z (2 ^ j % Q)).trans hrem_eq).symm
        have hS'_lt : S'.card < N := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem ht_mem
        have hih := ih S'.card hS'_lt S' rfl hS' k'
        rw [hmin] at hih
        have hmul := Nat.mul_le_mul_right (U + 1) hih
        have hle_z : (Q' - r) * (U + 1) ≤ z := Nat.le_add_right _ _
        calc
          Q = Q' * (U + 1) := hQ_eq
          _ ≤ (Q' - r) * (2 ^ 2 ^ S.min' hS + 1) * (U + 1) := hmul
          _ = (Q' - r) * (U + 1) * (2 ^ 2 ^ S.min' hS + 1) := by ring
          _ ≤ z * (2 ^ 2 ^ S.min' hS + 1) := Nat.mul_le_mul_right _ hle_z
          _ = (Q - 2 ^ j % Q) * (2 ^ 2 ^ S.min' hS + 1) := by rw [hz_eq]
    · have hcard1 : S.card = 1 := by
        have := Finset.card_pos.mpr hS
        omega
      obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hmin_eq : ({t} : Finset ℕ).min' hS = t :=
        Finset.mem_singleton.mp (Finset.min'_mem ({t} : Finset ℕ) hS)
      have hQ_pos : 0 < Nat.fermatNumber t := (Nat.odd_fermatNumber t).pos
      have hmod_lt : 2 ^ k % Nat.fermatNumber t < Nat.fermatNumber t := Nat.mod_lt _ hQ_pos
      have hsub_pos : 1 ≤ Nat.fermatNumber t - 2 ^ k % Nat.fermatNumber t := by omega
      simp only [Finset.prod_singleton, hmin_eq]
      calc
        Nat.fermatNumber t = 1 * (2 ^ 2 ^ t + 1) := by rw [Nat.fermatNumber, one_mul]
        _ ≤ (Nat.fermatNumber t - 2 ^ k % Nat.fermatNumber t) * (2 ^ 2 ^ t + 1) :=
          Nat.mul_le_mul_right _ hsub_pos

/-- **Alahmadi–Luca theorem on Carmichael numbers.** For every natural number $n$ and every odd
prime $p$, the number $2^n p + 1$ is not a Carmichael number.

Source: Takashi Agoh, *A Note on Fermat's Congruence*, INTEGERS 25 (2025), Article A31,
Theorem 3.2, quoting A. Alahmadi and F. Luca, C. R. Math. Acad. Sci. Paris 360 (2022)
(`integers-2025-A31-thm-3-2`). -/
theorem not_isCarmichaelNumber_two_pow_mul_prime_add_one (n : ℕ) {p : ℕ}
    (hp : p.Prime) (hodd : Odd p) : ¬Nat.IsCarmichaelNumber (2 ^ n * p + 1) := by
  intro hCarm
  let m := 2 ^ n * p + 1
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hodd
    have := hp.two_le
    omega
  rcases eq_or_ne n 0 with rfl | hn0
  · have hm_gt : 1 < m := by dsimp only [m]; omega
    obtain ⟨hSF, hDiv, _⟩ := (Nat.isCarmichaelNumber_iff_korselt m hm_gt).mp hCarm
    have hm_even : 2 ∣ m := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by dsimp only [m]; omega⟩
    have hm_ne : m ≠ 0 := by omega
    have h2_mem : 2 ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hm_even, hm_ne⟩
    have h_exists_odd : ∃ q ∈ m.primeFactors, q ≠ 2 := by
      by_contra hnone
      have hsing : m.primeFactors = {2} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨h2_mem, fun q hq ↦ by
          by_contra hq2
          exact hnone ⟨q, hq, hq2⟩⟩
      have hm2 : m = 2 := by
        rw [← Nat.prod_primeFactors_of_squarefree hSF, hsing, Finset.prod_singleton]
      dsimp only [m] at hm2
      omega
    obtain ⟨q, hqmem, hq2⟩ := h_exists_odd
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hqmem
    have hq_odd : Odd q := hq.odd_of_ne_two hq2
    have h2q1 : 2 ∣ q - 1 := by
      obtain ⟨k, hk⟩ := hq_odd
      have := hq.two_le
      exact ⟨k, by omega⟩
    have hq1_dvd : q - 1 ∣ m - 1 := hDiv q hq hqm
    dsimp only [m] at hq1_dvd
    rw [pow_zero, one_mul, Nat.add_sub_cancel] at hq1_dvd
    exact hodd.not_two_dvd_nat (h2q1.trans hq1_dvd)
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have h2n_ge : 2 ≤ 2 ^ n := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hn_pos
    have hm_gt : 1 < m := by
      have h6 : 2 * 3 ≤ 2 ^ n * p := Nat.mul_le_mul h2n_ge hp3
      dsimp only [m]
      omega
    have hm_ne : m ≠ 0 := by omega
    have hm_odd : Odd m := ((even_two.pow_of_ne_zero hn0).mul_right p).add_one
    obtain ⟨hSF, hDiv, hNotPrime⟩ := (Nat.isCarmichaelNumber_iff_korselt m hm_gt).mp hCarm
    have hm_pf_card : 2 ≤ m.primeFactors.card := by
      by_contra hlt
      have hle1 : m.primeFactors.card ≤ 1 := by omega
      obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqm, hm_ne⟩
      have hsing : m.primeFactors = {q} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hqmem, fun x hx ↦ Finset.card_le_one.mp hle1 x hx q hqmem⟩
      have hmq : m = q := by
        rw [← Nat.prod_primeFactors_of_squarefree hSF, hsing, Finset.prod_singleton]
      exact hNotPrime (hmq ▸ hq)
    let v : ℕ → ℕ := fun q ↦ (q - 1).factorization 2
    have hq_classify : ∀ q ∈ m.primeFactors,
        1 ≤ v q ∧ v q ≤ n ∧
          ((¬p ∣ q - 1 → q = 2 ^ v q + 1 ∧ ∃ t, v q = 2 ^ t) ∧
            (p ∣ q - 1 → q = 2 ^ v q * p + 1 ∧ v q < n)) := by
      intro q hqmem
      have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
      have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hqmem
      have hq2 : q ≠ 2 := fun h ↦ hm_odd.not_two_dvd_nat (h ▸ hqm)
      have hq_odd : Odd q := hq.odd_of_ne_two hq2
      have hq3 : 3 ≤ q := by
        obtain ⟨k, hk⟩ := hq_odd
        have := hq.two_le
        omega
      have hq1_ne : q - 1 ≠ 0 := by omega
      have hq1_even : 2 ∣ q - 1 := by
        obtain ⟨k, hk⟩ := hq_odd
        exact ⟨k, by omega⟩
      have hq1_dvd : q - 1 ∣ 2 ^ n * p := by
        simpa only [m, Nat.add_sub_cancel] using hDiv q hq hqm
      let k := v q
      let u := ordCompl[2] (q - 1)
      have hku : 2 ^ k * u = q - 1 := Nat.ordProj_mul_ordCompl_eq_self (q - 1) 2
      have hu_odd : Odd u :=
        Nat.not_even_iff_odd.mp (mt Even.two_dvd (Nat.not_dvd_ordCompl Nat.prime_two hq1_ne))
      have hk_pos : 1 ≤ k :=
        (Nat.prime_two.dvd_iff_one_le_factorization hq1_ne).mp hq1_even
      have hk_le : k ≤ n := by
        have h2k : 2 ^ k ∣ 2 ^ n * p := dvd_trans ⟨u, hku.symm⟩ hq1_dvd
        have hcop : Nat.Coprime (2 ^ k) p := hodd.coprime_two_left.pow_left k
        exact (Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).mp (hcop.dvd_of_dvd_mul_right h2k)
      have hu_dvd : u ∣ p := by
        have hudvd : u ∣ 2 ^ n * p := dvd_trans ⟨2 ^ k, by rw [mul_comm, hku]⟩ hq1_dvd
        have hcop : Nat.Coprime u (2 ^ n) := hu_odd.coprime_two_right.pow_right n
        exact hcop.dvd_of_dvd_mul_left hudvd
      have hu_cases : u = 1 ∨ u = p := hp.eq_one_or_self_of_dvd u hu_dvd
      refine ⟨hk_pos, hk_le, ?_, ?_⟩
      · intro hnp
        have hu1 : u = 1 := by
          rcases hu_cases with hu1 | hup
          · exact hu1
          · exact absurd ⟨2 ^ k, by rw [← hku, hup, mul_comm]⟩ hnp
        have hq_eq : q = 2 ^ k + 1 := by
          rw [hu1, mul_one] at hku
          omega
        have hferm : ∃ t, k = 2 ^ t :=
          Nat.pow_of_pow_add_prime Nat.one_lt_two (by omega : k ≠ 0) (hq_eq ▸ hq)
        exact ⟨hq_eq, hferm⟩
      · intro hp_dvd
        have hup : u = p := by
          rcases hu_cases with hu1 | hup
          · exfalso
            rw [hu1, mul_one] at hku
            have hcop : Nat.Coprime p (2 ^ k) := hodd.coprime_two_right.pow_right k
            have hp1 : p = 1 :=
              (Nat.gcd_eq_left (hku ▸ hp_dvd)).symm.trans hcop.gcd_eq_one
            exact hp.ne_one hp1
          · exact hup
        have hq_eq : q = 2 ^ k * p + 1 := by
          rw [hup] at hku
          omega
        have hk_lt : k < n := by
          refine lt_of_le_of_ne hk_le ?_
          intro hkn
          have hqm_eq : q = m := by
            dsimp only [m]
            rw [hq_eq, hkn]
          exact hNotPrime (hqm_eq ▸ hq)
        exact ⟨hq_eq, hk_lt⟩
    have hpf_ne : m.primeFactors.Nonempty := by
      rw [← Finset.card_pos]
      omega
    let V := m.primeFactors.image v
    have hV_ne : V.Nonempty := hpf_ne.image v
    let a₀ := V.min' hV_ne
    have ha₀_mem : a₀ ∈ V := V.min'_mem hV_ne
    have ha₀_min : ∀ q ∈ m.primeFactors, a₀ ≤ v q :=
      fun q hq ↦ V.min'_le (v q) (Finset.mem_image_of_mem v hq)
    obtain ⟨q₀, hq₀_mem, hq₀_v⟩ := Finset.mem_image.mp ha₀_mem
    have ha₀_ge1 : 1 ≤ a₀ := hq₀_v ▸ (hq_classify q₀ hq₀_mem).1
    have h_both_mem : 2 ^ a₀ + 1 ∈ m.primeFactors ∧ 2 ^ a₀ * p + 1 ∈ m.primeFactors := by
      by_contra hnot
      have h_other_gt : ∀ q ∈ m.primeFactors.erase q₀, a₀ + 1 ≤ v q := by
        intro q hq_er
        have hq_mem : q ∈ m.primeFactors := Finset.mem_of_mem_erase hq_er
        have hq_ne : q ≠ q₀ := Finset.ne_of_mem_erase hq_er
        have hv_ge : a₀ ≤ v q := ha₀_min q hq_mem
        refine Nat.succ_le_of_lt (lt_of_le_of_ne hv_ge ?_)
        intro hv_eq
        have hq_eq : q = 2 ^ a₀ + 1 ∨ q = 2 ^ a₀ * p + 1 := by
          by_cases hpq : p ∣ q - 1
          · exact Or.inr (hv_eq ▸ ((hq_classify q hq_mem).2.2.2 hpq).1)
          · exact Or.inl (hv_eq ▸ ((hq_classify q hq_mem).2.2.1 hpq).1)
        have hq₀_eq : q₀ = 2 ^ a₀ + 1 ∨ q₀ = 2 ^ a₀ * p + 1 := by
          by_cases hpq : p ∣ q₀ - 1
          · exact Or.inr (hq₀_v ▸ ((hq_classify q₀ hq₀_mem).2.2.2 hpq).1)
          · exact Or.inl (hq₀_v ▸ ((hq_classify q₀ hq₀_mem).2.2.1 hpq).1)
        rcases hq_eq with rfl | rfl <;> rcases hq₀_eq with h0 | h0
        · exact hq_ne h0.symm
        · exact hnot ⟨hq_mem, h0 ▸ hq₀_mem⟩
        · exact hnot ⟨h0 ▸ hq₀_mem, hq_mem⟩
        · exact hq_ne h0.symm
      have ha₀_lt_n : a₀ < n := by
        refine lt_of_le_of_ne (hq₀_v ▸ (hq_classify q₀ hq₀_mem).2.1) ?_
        intro ha₀n
        have her_card : 1 ≤ (m.primeFactors.erase q₀).card := by
          rw [Finset.card_erase_of_mem hq₀_mem]
          omega
        obtain ⟨q₁, hq₁_er⟩ := Finset.card_pos.mp her_card
        have h1 : a₀ + 1 ≤ v q₁ := h_other_gt q₁ hq₁_er
        have h2 : v q₁ ≤ n := (hq_classify q₁ (Finset.mem_of_mem_erase hq₁_er)).2.1
        omega
      have hq₀_mod : q₀ ≡ 1 + 2 ^ a₀ [MOD 2 ^ (a₀ + 1)] := by
        have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
        have hq₀2 : q₀ ≠ 2 :=
          fun h ↦ hm_odd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hq₀_mem)
        have hq₀3 : 3 ≤ q₀ := by
          obtain ⟨k, hk⟩ := hq₀_prime.odd_of_ne_two hq₀2
          have := hq₀_prime.two_le
          omega
        have hq₀1_ne : q₀ - 1 ≠ 0 := by omega
        let u₀ := ordCompl[2] (q₀ - 1)
        have hfv : (q₀ - 1).factorization 2 = a₀ := hq₀_v
        have hku₀ : 2 ^ a₀ * u₀ = q₀ - 1 := by
          rw [← hfv]
          exact Nat.ordProj_mul_ordCompl_eq_self (q₀ - 1) 2
        have hu₀_odd : Odd u₀ :=
          Nat.not_even_iff_odd.mp (mt Even.two_dvd (Nat.not_dvd_ordCompl Nat.prime_two hq₀1_ne))
        obtain ⟨c, hc⟩ := hu₀_odd
        have hq₀_sub : q₀ - 1 = 2 ^ a₀ + 2 ^ (a₀ + 1) * c := by
          rw [← hku₀, hc, pow_succ]
          ring
        have hq₀_id : q₀ = 1 + 2 ^ a₀ + 2 ^ (a₀ + 1) * c := by omega
        rw [hq₀_id, Nat.ModEq, Nat.add_mul_mod_self_left]
      have her_mod : (∏ q ∈ m.primeFactors.erase q₀, q) ≡ 1 [MOD 2 ^ (a₀ + 1)] := by
        refine Nat.ModEq.prod_one fun q hq_er ↦ ?_
        have hq_mem : q ∈ m.primeFactors := Finset.mem_of_mem_erase hq_er
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
        have hpow_dvd : 2 ^ (a₀ + 1) ∣ 2 ^ v q := Nat.pow_dvd_pow 2 (h_other_gt q hq_er)
        have hvq_dvd : 2 ^ v q ∣ q - 1 := Nat.ordProj_dvd (q - 1) 2
        exact (Nat.modEq_of_dvd' hq_prime.one_le (hpow_dvd.trans hvq_dvd)).symm
      have hm_mod1 : m ≡ 1 + 2 ^ a₀ [MOD 2 ^ (a₀ + 1)] := by
        have hm_eq : m = q₀ * ∏ q ∈ m.primeFactors.erase q₀, q := by
          conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hSF]
          rw [Finset.mul_prod_erase m.primeFactors (fun q ↦ q) hq₀_mem]
        rw [hm_eq]
        simpa only [mul_one] using hq₀_mod.mul her_mod
      have hm_mod2 : m ≡ 1 [MOD 2 ^ (a₀ + 1)] := by
        have hdvd : 2 ^ (a₀ + 1) ∣ m - 1 := by
          have hpow : 2 ^ (a₀ + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
          exact hpow.trans ⟨p, by simp only [m, Nat.add_sub_cancel]⟩
        exact (Nat.modEq_of_dvd' (by omega) hdvd).symm
      have hcon : 1 + 2 ^ a₀ ≡ 1 [MOD 2 ^ (a₀ + 1)] := hm_mod1.symm.trans hm_mod2
      have hdvd_bad : 2 ^ (a₀ + 1) ∣ 2 ^ a₀ := by
        simpa only [Nat.add_sub_cancel_left] using hcon.symm.dvd'
      have hle_bad := Nat.le_of_dvd (Nat.two_pow_pos a₀) hdvd_bad
      have hlt_bad : 2 ^ a₀ < 2 ^ (a₀ + 1) :=
        (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mpr (Nat.lt_succ_self a₀)
      omega
    let A_primes := m.primeFactors.filter (fun q ↦ ¬p ∣ q - 1)
    let B_primes := m.primeFactors.filter (fun q ↦ p ∣ q - 1)
    let Q := ∏ q ∈ A_primes, q
    let R := ∏ q ∈ B_primes, q
    have hQR_eq : Q * R = m := by
      rw [mul_comm Q R]
      simpa only [Q, R, A_primes, B_primes, Nat.prod_primeFactors_of_squarefree hSF] using
        Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun q ↦ p ∣ q - 1) (fun q ↦ q)
    have hQR_cop : Nat.Coprime Q R := by
      refine Nat.Coprime.prod_left fun q₁ hq₁ ↦ Nat.Coprime.prod_right fun q₂ hq₂ ↦ ?_
      have hq₁' := Finset.mem_filter.mp hq₁
      have hq₂' := Finset.mem_filter.mp hq₂
      have hne : q₁ ≠ q₂ := fun h ↦ hq₁'.2 (h ▸ hq₂'.2)
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq₁'.1)
        (Nat.prime_of_mem_primeFactors hq₂'.1)).mpr hne
    have hA_mem0 : 2 ^ a₀ + 1 ∈ A_primes := by
      refine Finset.mem_filter.mpr ⟨h_both_mem.1, ?_⟩
      rw [Nat.add_sub_cancel]
      intro hp2
      have hcop : Nat.Coprime p (2 ^ a₀) := hodd.coprime_two_right.pow_right a₀
      have hp1 : p = 1 := (Nat.gcd_eq_left hp2).symm.trans hcop.gcd_eq_one
      exact hp.ne_one hp1
    have hB_mem0 : 2 ^ a₀ * p + 1 ∈ B_primes :=
      Finset.mem_filter.mpr ⟨h_both_mem.2, ⟨2 ^ a₀, by rw [Nat.add_sub_cancel, mul_comm]⟩⟩
    have ha₀_ferm : ∃ t₀, a₀ = 2 ^ t₀ := by
      have hp_f : (2 ^ a₀ + 1).Prime := Nat.prime_of_mem_primeFactors h_both_mem.1
      exact Nat.pow_of_pow_add_prime Nat.one_lt_two (by omega) hp_f
    obtain ⟨t₀, ht₀⟩ := ha₀_ferm
    let S_t := (Finset.range (n + 1)).filter (fun t ↦ Nat.fermatNumber t ∈ A_primes)
    have hS_t_image : S_t.image Nat.fermatNumber = A_primes := by
      ext q
      constructor
      · intro hq
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
        exact (Finset.mem_filter.mp ht).2
      · intro hq
        have hq' := Finset.mem_filter.mp hq
        obtain ⟨hq_eq, ⟨t, ht_eq⟩⟩ := (hq_classify q hq'.1).2.2.1 hq'.2
        have h2t_le : 2 ^ t ≤ n := ht_eq ▸ (hq_classify q hq'.1).2.1
        have ht_lt : t < n + 1 := lt_of_lt_of_le (Nat.lt_pow_self Nat.one_lt_two) (by omega)
        have hfq : Nat.fermatNumber t = q := by rw [Nat.fermatNumber, ← ht_eq, ← hq_eq]
        exact Finset.mem_image.mpr
          ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, hfq ▸ hq⟩, hfq⟩
    have hQ_fermat : Q = ∏ t ∈ S_t, Nat.fermatNumber t := by
      dsimp only [Q]
      rw [← hS_t_image, Finset.prod_image Nat.fermatNumber_injective.injOn]
    have ht₀_mem : t₀ ∈ S_t := by
      have h2t₀_le : 2 ^ t₀ ≤ n := ht₀ ▸ (hq₀_v ▸ (hq_classify q₀ hq₀_mem).2.1)
      have ht₀_lt : t₀ < n + 1 := lt_of_lt_of_le (Nat.lt_pow_self Nat.one_lt_two) (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht₀_lt, ?_⟩
      simpa only [Nat.fermatNumber, ← ht₀] using hA_mem0
    have hS_t_ne : S_t.Nonempty := ⟨t₀, ht₀_mem⟩
    have hS_t_min : S_t.min' hS_t_ne = t₀ := by
      apply le_antisymm
      · exact S_t.min'_le t₀ ht₀_mem
      · refine S_t.le_min' hS_t_ne t₀ fun t ht ↦ ?_
        have hft_mem : Nat.fermatNumber t ∈ m.primeFactors :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).1
        have hv_ft : v (Nat.fermatNumber t) = 2 ^ t := by
          simp only [v, Nat.fermatNumber, Nat.add_sub_cancel,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        have hle2 : 2 ^ t₀ ≤ 2 ^ t := by
          rw [← ht₀, ← hv_ft]
          exact ha₀_min (Nat.fermatNumber t) hft_mem
        exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hle2
    have hQ_ge3 : 3 ≤ Q := by
      rw [hQ_fermat]
      exact (Nat.three_le_fermatNumber t₀).trans
        (Nat.le_of_dvd (odd_fermatProd S_t).pos (Finset.dvd_prod_of_mem _ ht₀_mem))
    have hR_mod : R ≡ 1 [MOD p] := by
      refine Nat.ModEq.prod_one fun q hq ↦ ?_
      have hq' := Finset.mem_filter.mp hq
      have hq1 : 1 ≤ q := (Nat.prime_of_mem_primeFactors hq'.1).one_le
      exact (Nat.modEq_of_dvd' hq1 hq'.2).symm
    have hp_dvd_Q1 : p ∣ Q - 1 := by
      have hm_mod : m ≡ 1 [MOD p] :=
        (Nat.modEq_of_dvd' (by omega) ⟨2 ^ n, by simp only [m, Nat.add_sub_cancel,
          mul_comm]⟩).symm
      have hQ_mod : Q ≡ 1 [MOD p] := by
        calc
          Q = Q * 1 := (mul_one Q).symm
          _ ≡ Q * R [MOD p] := hR_mod.symm.mul_left Q
          _ = m := hQR_eq
          _ ≡ 1 [MOD p] := hm_mod
      exact hQ_mod.symm.dvd'
    have hQ_mod2 : Q ≡ 1 + 2 ^ a₀ [MOD 2 ^ (a₀ + 1)] := by
      have hQ_split : Q = Nat.fermatNumber t₀ * ∏ t ∈ S_t.erase t₀, Nat.fermatNumber t := by
        rw [hQ_fermat, Finset.mul_prod_erase S_t Nat.fermatNumber ht₀_mem]
      have htail_mod : (∏ t ∈ S_t.erase t₀, Nat.fermatNumber t) ≡ 1 [MOD 2 ^ (a₀ + 1)] := by
        refine Nat.ModEq.prod_one fun t ht ↦ ?_
        have ht_gt : t₀ < t :=
          lt_of_le_of_ne (hS_t_min ▸ S_t.min'_le t (Finset.mem_of_mem_erase ht))
            (Finset.ne_of_mem_erase ht).symm
        have ha₀1_le : a₀ + 1 ≤ 2 ^ t := by
          have h1 : 2 ^ t₀ + 1 ≤ 2 ^ (t₀ + 1) := by
            have : 1 ≤ 2 ^ t₀ := Nat.one_le_two_pow
            rw [pow_succ]
            omega
          have h2 : 2 ^ (t₀ + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht_gt
          omega
        have hdvd : 2 ^ (a₀ + 1) ∣ Nat.fermatNumber t - 1 := by
          rw [Nat.fermatNumber, Nat.add_sub_cancel]
          exact Nat.pow_dvd_pow 2 ha₀1_le
        exact (Nat.modEq_of_dvd' ((by decide : 1 ≤ 3).trans (Nat.three_le_fermatNumber t))
          hdvd).symm
      rw [hQ_split]
      have hf0 : Nat.fermatNumber t₀ = 1 + 2 ^ a₀ := by
        rw [Nat.fermatNumber, ← ht₀, add_comm]
      rw [hf0]
      simpa only [mul_one] using htail_mod.mul_left (1 + 2 ^ a₀)
    have h2a₀_dvd : 2 ^ a₀ ∣ Q - 1 := by
      have hcon : Q ≡ 1 + 2 ^ a₀ [MOD 2 ^ a₀] :=
        hQ_mod2.of_dvd (Nat.pow_dvd_pow 2 (Nat.le_succ a₀))
      have h1 : 1 + 2 ^ a₀ ≡ 1 [MOD 2 ^ a₀] := by
        rw [Nat.ModEq, Nat.add_mod_right]
      exact (hcon.trans h1).symm.dvd'
    have h2a₀1_ndvd : ¬2 ^ (a₀ + 1) ∣ Q - 1 := by
      intro hdvd
      have hQ1 : Q ≡ 1 [MOD 2 ^ (a₀ + 1)] := (Nat.modEq_of_dvd' (by omega) hdvd).symm
      have hbad : 1 + 2 ^ a₀ ≡ 1 [MOD 2 ^ (a₀ + 1)] := hQ_mod2.symm.trans hQ1
      have hdvd_bad : 2 ^ (a₀ + 1) ∣ 2 ^ a₀ := by
        simpa only [Nat.add_sub_cancel_left] using hbad.symm.dvd'
      have hle_bad := Nat.le_of_dvd (Nat.two_pow_pos a₀) hdvd_bad
      have hlt_bad : 2 ^ a₀ < 2 ^ (a₀ + 1) :=
        (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mpr (Nat.lt_succ_self a₀)
      omega
    have h2a₀p_dvd : 2 ^ a₀ * p ∣ Q - 1 :=
      (hodd.coprime_two_left.pow_left a₀).mul_dvd_of_dvd_of_dvd h2a₀_dvd hp_dvd_Q1
    obtain ⟨x, hx⟩ := h2a₀p_dvd
    have hx_odd : Odd x := by
      rw [← Nat.not_even_iff_odd]
      intro hxeven
      obtain ⟨c, hc⟩ := Even.two_dvd hxeven
      apply h2a₀1_ndvd
      refine ⟨p * c, ?_⟩
      rw [hx, hc, pow_succ]
      ring
    have hx_ne1 : x ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hx
      have hQ_bad : Q = 2 ^ a₀ * p + 1 := by omega
      have hQ_dvd_R : Q ∣ R := hQ_bad ▸ Finset.dvd_prod_of_mem _ hB_mem0
      have hQ1 : Q = 1 := (Nat.gcd_eq_left hQ_dvd_R).symm.trans hQR_cop.gcd_eq_one
      omega
    have hx_ge3 : 3 ≤ x := by
      obtain ⟨c, hc⟩ := hx_odd
      omega
    have hp_bound : (2 ^ a₀ + 1) * p < Q := by
      have h2a₀_ge2 : 2 ≤ 2 ^ a₀ := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) ha₀_ge1
      have h1 : 2 ^ a₀ + 1 < 2 ^ a₀ * x := by
        calc
          2 ^ a₀ + 1 < 3 * 2 ^ a₀ := by omega
          _ ≤ x * 2 ^ a₀ := Nat.mul_le_mul_right _ hx_ge3
          _ = 2 ^ a₀ * x := mul_comm _ _
      have h2 : (2 ^ a₀ + 1) * p < 2 ^ a₀ * x * p :=
        Nat.mul_lt_mul_of_pos_right h1 hp.pos
      have hQ_eq1 : Q = 2 ^ a₀ * x * p + 1 := by
        have hQ1 : 1 ≤ Q := by omega
        rw [← Nat.sub_add_cancel hQ1, hx]
        ring
      omega
    let t_max := S_t.max' hS_t_ne
    let T := 2 ^ t_max
    let k := 2 * T * n - n
    have hT_pos : 1 ≤ T := Nat.one_le_two_pow
    have hnk_eq : n + k = 2 * T * n := by
      have : n ≤ 2 * T * n := Nat.le_mul_of_pos_left n (by omega)
      omega
    have h2T_dvd : Q ∣ 2 ^ (2 * T) - 1 := by
      rw [hQ_fermat]
      exact fermatProd_two_pow_order fun u hu ↦ S_t.le_max' u hu
    have h2nk_dvd : Q ∣ 2 ^ (n + k) - 1 := by
      have hmod : 2 ^ (2 * T) ≡ 1 [MOD Q] :=
        (Nat.modEq_of_dvd' Nat.one_le_two_pow h2T_dvd).symm
      have hpow : 2 ^ (n + k) ≡ 1 [MOD Q] := by
        rw [hnk_eq, pow_mul]
        simpa only [one_pow] using hmod.pow n
      exact hpow.symm.dvd'
    have hQ_dvd_m : Q ∣ 2 ^ n * p + 1 := by
      change Q ∣ m
      rw [← hQR_eq]
      exact dvd_mul_right Q R
    have hQ_dvd_pk : Q ∣ p + 2 ^ k := by
      have hmul : Q ∣ 2 ^ k * (2 ^ n * p + 1) := dvd_mul_of_dvd_right hQ_dvd_m (2 ^ k)
      have heq : 2 ^ k * (2 ^ n * p + 1) = (2 ^ (n + k) - 1) * p + (p + 2 ^ k) := by
        have hpos : 0 < 2 ^ (n + k) := Nat.two_pow_pos (n + k)
        rw [Nat.sub_mul, one_mul, ← add_assoc,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_left p hpos)]
        rw [pow_add]
        ring
      rw [heq] at hmul
      exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h2nk_dvd p)).mp hmul
    let r := 2 ^ k % Q
    have hQ_dvd_pr : Q ∣ p + r := by
      have hsub : Q ∣ 2 ^ k - r := ⟨2 ^ k / Q, by have := Nat.div_add_mod (2 ^ k) Q; omega⟩
      rw [← Int.natCast_dvd_natCast] at hQ_dvd_pk hsub ⊢
      have hr_le : r ≤ 2 ^ k := Nat.mod_le _ _
      have heqZ : ((p + r : ℕ) : ℤ) = ((p + 2 ^ k : ℕ) : ℤ) - ((2 ^ k - r : ℕ) : ℤ) := by
        push_cast [hr_le]
        ring
      rw [heqZ]
      exact Int.dvd_sub hQ_dvd_pk hsub
    have hp_lt_Q : p < Q := by
      calc
        p = 1 * p := (one_mul p).symm
        _ ≤ (2 ^ a₀ + 1) * p := Nat.mul_le_mul_right p (by omega)
        _ < Q := hp_bound
    have hr_lt_Q : r < Q := Nat.mod_lt _ (by omega)
    have hpr_eq : p + r = Q := by
      obtain ⟨c, hc⟩ := hQ_dvd_pr
      have hc_pos : 0 < c := by
        rcases eq_or_ne c 0 with rfl | hne
        · simp only [mul_zero] at hc
          omega
        · exact Nat.pos_of_ne_zero hne
      have hc_lt : c < 2 := by
        by_contra hge
        have hge2 : 2 ≤ c := by omega
        have hmul_ge : 2 * Q ≤ Q * c := by
          calc
            2 * Q = Q * 2 := mul_comm 2 Q
            _ ≤ Q * c := Nat.mul_le_mul_left Q hge2
        omega
      have hc1 : c = 1 := by omega
      rw [hc, hc1, mul_one]
    have hp_eq : p = Q - 2 ^ k % Q := by
      dsimp only [r] at hpr_eq
      omega
    have hbound := fermatProd_mod_bound S_t.card S_t rfl hS_t_ne k
    rw [← hQ_fermat, hS_t_min, ← ht₀, ← hp_eq] at hbound
    rw [mul_comm] at hp_bound
    omega

end MetaMathlibExt
