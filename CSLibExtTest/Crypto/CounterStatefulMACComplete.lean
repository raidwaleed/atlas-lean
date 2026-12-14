/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.CounterStatefulMACComplete
import Mathlib.Tactic.NormNum

/-!
# Tests for `CSLibExt.Crypto.CounterStatefulMACComplete`

Positive nonzero test for `counterStatefulMAC_secure` on a 1-query adversary achieving winning
probability $1/2 > 0$ against a blind-oracle MAC scheme, plus a genuine negative boundary test
dropping only `hQueries : A.QueryBounded 0` where a 1-query adversary learns the secret key and
achieves winning probability $1 > 1/2 = \varepsilon$.
-/

open Cslib.Crypto.Framework
open Cslib.Crypto.CounterStatefulMAC

namespace CslibTest.Crypto.CounterStatefulMACComplete

private lemma fairCoin_apply (b : Bool) : fairCoin b = (2 : ENNReal)⁻¹ := by
  simp [fairCoin, Cslib.Probability.PMF.uniformOfFintype]

private lemma winProb_fairCoin_beq (t : Bool) :
    winProb (fairCoin.map fun k => t == k) = 1 / 2 := by
  rw [winProb, PMF.map_apply, tsum_fintype]
  cases t <;> simp [fairCoin_apply, ENNReal.toReal_inv]

private lemma evalLog_single_pure {X Y α : Type*} (y : Y) (x : X) (g : Y → α) :
    OracleComp.evalLog (fun _ : X => PMF.pure y) (.liftBind x fun t => .pure (g t)) =
      PMF.pure (g y, [(x, y)]) := by
  rw [OracleComp.evalLog_liftBind, PMF.pure_bind, OracleComp.evalLog_pure, PMF.pure_map]

private lemma pmf_unit_eq_pure (μ : PMF Unit) : μ = PMF.pure () := by
  ext u
  cases u
  have h := μ.tsum_coe
  simpa [tsum_fintype] using h

/-- Positive nonzero test: a blind-oracle MAC (`tag _ _ = pure false`, `verify k _ t = (t == k)`
with uniform key `k ← fairCoin`) has `macAdvantage ≤ 1 / 2` for every adversary; a 1-query
stateful forger `A` querying `true` and forging `(false, (0, true))` achieves
`winProb (counterGame S A) = 1 / 2 > 0` and satisfies `winProb (counterGame S A) ≤ 1 / 2`. -/
example :
    let S : MACScheme (Bool × ℕ) Bool Bool :=
      { gen := fairCoin
        tag := fun _ _ => PMF.pure false
        verify := fun k _ t => t == k }
    let A : MACForger Bool (ℕ × Bool) Unit :=
      { coins := PMF.pure ()
        forge := fun _ => .liftBind true fun _ => .pure (false, (0, true)) }
    (0 : ℝ) < winProb (counterGame S A) ∧ winProb (counterGame S A) ≤ 1 / 2 := by
  intro S A
  have hwin : winProb (counterGame S A) = 1 / 2 := by
    have hgame : counterGame S A = fairCoin.map fun k => true == k := by
      unfold counterGame
      dsimp only [S, A, counterQueries]
      simp_rw [PMF.pure_bind, evalLog_single_pure, PMF.pure_map]
      simp only [List.map_cons, List.map_nil, List.mem_singleton, Bool.false_eq_true,
        not_false_eq_true, decide_true, Bool.and_true]
      rfl
    rw [hgame, winProb_fairCoin_beq]
  have hSecure : ∀ B : MACForger (Bool × ℕ) Bool Unit,
      True → B.QueryBounded 1 → NonceRespecting S B → macAdvantage S B ≤ 1 / 2 := by
    intro B _ _ _
    rw [macAdvantage]
    have hle : winProb (macGame S B) ≤ winProb (fairCoin.map fun k => true == k) := by
      rw [winProb, winProb]
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
      have hB : macGame S B =
          (OracleComp.evalLog (S.tag false) (B.forge ())).bind fun p =>
            fairCoin.map fun k =>
              (p.1.2 == k) && decide (p.1.1 ∉ p.2.map Prod.fst) := by
        unfold macGame
        rw [pmf_unit_eq_pure B.coins]
        simp only [S, PMF.pure_bind]
        exact PMF.bind_comm fairCoin (OracleComp.evalLog (fun _ => PMF.pure false) (B.forge ())) _
      rw [hB, PMF.bind_apply]
      have hstep : ∀ p : ((Bool × ℕ) × Bool) × List ((Bool × ℕ) × Bool),
          (fairCoin.map fun k => (p.1.2 == k) && decide (p.1.1 ∉ p.2.map Prod.fst)) true ≤
            (fairCoin.map fun k => true == k) true := by
        intro p
        by_cases hfresh : p.1.1 ∉ p.2.map Prod.fst
        · simp only [hfresh, PMF.map_apply]
          rw [tsum_fintype, tsum_fintype]
          cases p.1.2 <;> simp [fairCoin_apply]
        · simp only [hfresh, decide_false, Bool.and_false, PMF.map_apply]
          simp
      calc (∑' p, OracleComp.evalLog (S.tag false) (B.forge ()) p *
              (fairCoin.map fun k => (p.1.2 == k) && decide (p.1.1 ∉ p.2.map Prod.fst)) true)
          ≤ ∑' p, OracleComp.evalLog (S.tag false) (B.forge ()) p *
              (fairCoin.map fun k => true == k) true := by
            gcongr with p
            exact hstep p
        _ = (∑' p, OracleComp.evalLog (S.tag false) (B.forge ()) p) *
              (fairCoin.map fun k => true == k) true := ENNReal.tsum_mul_right
        _ = (fairCoin.map fun k => true == k) true := by rw [PMF.tsum_coe, one_mul]
    rw [winProb_fairCoin_beq] at hle
    exact hle
  have hQ : A.QueryBounded 1 := fun _ _ => trivial
  exact ⟨by rw [hwin]; norm_num,
    counterStatefulMAC_secure S 1 (1 / 2) (fun _ => True) hSecure A trivial hQ⟩

/-- Genuine negative boundary test: take `S` with uniform key `k ← fairCoin`, `tag k _ = pure k`,
and `verify k _ t = (t == k)`, with `q = 0` and `ε = 1 / 2`. Every `0`-query adversary has
`macAdvantage ≤ 1 / 2` (`hSecure` holds), and `admissible := fun _ => True` (`hAdmissible` holds),
while the 1-query adversary `A` (which violates ONLY `A.QueryBounded 0`) queries `true` to learn
`k` and forges `(false, (0, k))`, achieving `winProb (counterGame S A) = 1 > 1 / 2`. -/
example :
    let S : MACScheme (Bool × ℕ) Bool Bool :=
      { gen := fairCoin
        tag := fun k _ => PMF.pure k
        verify := fun k _ t => t == k }
    let A : MACForger Bool (ℕ × Bool) Unit :=
      { coins := PMF.pure ()
        forge := fun _ => .liftBind true fun it => .pure (false, (0, it.2)) }
    (∀ B : MACForger (Bool × ℕ) Bool Unit,
      True → B.QueryBounded 0 → NonceRespecting S B → macAdvantage S B ≤ 1 / 2) ∧
      ¬ A.QueryBounded 0 ∧
      ¬ (winProb (counterGame S A) ≤ 1 / 2) := by
  intro S A
  refine ⟨?_, ?_, ?_⟩
  · intro B _ hB0 _
    have hpure : ∃ out, B.forge () = .pure out := by
      have h0 := hB0 ()
      cases hforge : B.forge () with
      | pure out => exact ⟨out, rfl⟩
      | liftBind x k => rw [hforge] at h0; exact h0.elim
    obtain ⟨out, hout⟩ := hpure
    have hgame : macGame S B = fairCoin.map fun k => out.2 == k := by
      unfold macGame
      rw [pmf_unit_eq_pure B.coins]
      simp only [S, PMF.pure_bind, hout, OracleComp.evalLog_pure, PMF.pure_map,
        List.map_nil, List.not_mem_nil, not_false_eq_true, decide_true, Bool.and_true]
      rfl
    rw [macAdvantage, hgame, winProb_fairCoin_beq]
  · intro h0
    exact h0 ()
  · have hgame : counterGame S A = PMF.pure true := by
      unfold counterGame
      dsimp only [S, A, counterQueries]
      simp_rw [PMF.pure_bind, evalLog_single_pure, PMF.pure_map]
      simp only [beq_self_eq_true, List.map_cons, List.map_nil, List.mem_singleton,
        Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true]
      exact PMF.bind_const fairCoin (PMF.pure true)
    rw [hgame, winProb, PMF.pure_apply_self, ENNReal.toReal_one]
    norm_num

end CslibTest.Crypto.CounterStatefulMACComplete
